import Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation
import SharpMordellConjecture
import DirectArrow_W12_AllDiscToForms_RemainingPairs
import Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow
import SzpiroConjecture
import DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution
import AbcInequalityRationals
import Mathlib

/-! # Module 93 · Dyadic logarithmic forms and the Buium median

The dyadic stratum theorem quantifies over every extending valuation ring in the
archive tests. Its lower bound uses eight distinct power-basis classes over a
Gauss field. The upper witnesses descend to the original coefficient field.

The quartic obstruction uses a different Gauss parameter, with value lattice
in sixteenths. The root-stack coaction uses the character algebra of the
diagonalizable group scheme, including its nonreduced special fibre.
-/

/-! ## The graded polynomial algebra and the diagonalizable group scheme -/

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Polynomial
open scoped Polynomial
namespace Wave16.M93.RootStack

abbrev Z₂ := ℤ_[2]

theorem graded_degree (q r : ℕ) (hr : r < 8) :
    (2:Z₂)^Wave16.LaneA.wildOrder (8*q+r) = 2^(7*q+r) := by
  congr 1
  apply Nat.le_antisymm
  · apply (Wave16.LaneA.wildOrder_le_iff ..).mpr
    omega
  · have := (Wave16.LaneA.wildOrder_le_iff (8*q+r) _).mp le_rfl
    omega

theorem eighth_image_strict :
    (Ideal.span {(2:Z₂)^Wave16.LaneA.wildOrder 1} : Ideal Z₂)^8 <
      Ideal.span {(2:Z₂)^Wave16.LaneA.wildOrder 8} := by
  apply Wave16.LaneA.wild_strict_ideal_power _ (by norm_num)
  intro h
  have := h.map (PadicInt.toZMod (p := 2))
  rw [map_ofNat, show (2 : ZMod 2) = 0 by decide] at this
  exact not_isUnit_zero this

private abbrev equation {S : Type*} [CommRing S] (v : S) : S[X] := X^8-C v

private def basis8 {S : Type*} [CommRing S] [Nontrivial S] (v : S) :
    Module.Basis (Fin 8) S (AdjoinRoot (equation v)) :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C v (by decide : 8 ≠ 0))).basis.reindex
    (finCongr natDegree_X_pow_sub_C)

private theorem basis8_apply {S : Type*} [CommRing S] [Nontrivial S] (v : S) (i : Fin 8) :
    basis8 v i = AdjoinRoot.root (equation v) ^ (i:ℕ) := by
  rw [basis8, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

private theorem expansion8 {S : Type*} [CommRing S] [Nontrivial S] (v : S)
    (z : AdjoinRoot (equation v)) :
    (∑ i : Fin 8, AdjoinRoot.of _ ((basis8 v).repr z i) * AdjoinRoot.root _ ^ (i:ℕ)) = z := by
  simpa only [Algebra.smul_def, AdjoinRoot.algebraMap_eq, basis8_apply] using (basis8 v).sum_repr z

private theorem root_pow {S : Type*} [CommRing S] (v : S) :
    AdjoinRoot.root (equation v)^8 = AdjoinRoot.of _ v := by
  have h := AdjoinRoot.eval₂_root (equation v)
  exact sub_eq_zero.mp (by simpa [equation] using h)

abbrev O' := AdjoinRoot (X^8 - C (2:Z₂))

def π : O' := AdjoinRoot.root _

abbrev R := AdjoinRoot (X^8 - C (2*(X:Z₂[X])))

def A : R := AdjoinRoot.root _

def C₈ : R := AdjoinRoot.of _ X

theorem relation : A^8 = 2*C₈ := by
  rw [A,root_pow,map_mul,map_ofNat]; rfl
theorem ramification : π^8 = 2 := by rw [π,root_pow,map_ofNat]

private abbrev base : Z₂ →+* O' := AdjoinRoot.of _
private abbrev substC : Z₂[X] →+* O'[X] :=
  ((expand O' 8).toRingHom).comp (mapRingHom base)

def realization : R →+* O'[X] :=
  AdjoinRoot.lift substC (C π * X) (by
    simp [substC, mul_pow, ← C_pow, ramification, map_ofNat])

theorem realization_generators :
    realization A = C π * X ∧ realization C₈ = X^8 := by
  constructor
  · apply AdjoinRoot.lift_root
  · simp [realization,C₈,substC,AdjoinRoot.lift_of]

private theorem realization_term (p : Z₂[X]) (i r : Fin 8) (q : ℕ) :
    (realization (AdjoinRoot.of _ p * A^(i:ℕ))).coeff (8*q+r) =
      if i=r then base (p.coeff q)*π^(i:ℕ) else 0 := by
  rw [map_mul,map_pow,realization_generators.1]
  rw [show realization (AdjoinRoot.of _ p) = substC p from AdjoinRoot.lift_of ..]
  rw [mul_pow, ← mul_assoc, ← C_pow, coeff_mul_X_pow', coeff_mul_C]
  simp only [substC, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coeff_expand (by decide : 0 < 8), coe_mapRingHom, coeff_map]
  split_ifs <;> first | rfl | simp_all | omega

private theorem coeff_free {S : Type*} [CommRing S] [Nontrivial S] (v c : S) (i : Fin 8)
    (e : AdjoinRoot.of (equation v) c * AdjoinRoot.root _ ^ (i:ℕ) = 0) : c = 0 := by
  have h : c • basis8 v i = 0 := by
    simpa only [basis8_apply,Algebra.smul_def,AdjoinRoot.algebraMap_eq] using e
  have E := congrArg (fun z => (basis8 v).repr z i) h
  simpa [Module.Basis.repr_self] using E

private theorem realization_injective : Function.Injective realization := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have e := expansion8 (2*(X:Z₂[X])) z
  change (∑ i : Fin 8, AdjoinRoot.of _ _ * A^(i:ℕ)) = z at e
  apply (basis8 (2*(X:Z₂[X]))).repr.injective
  ext r q
  have h := congrArg (fun w => (realization w).coeff (8*q+(r:ℕ))) e
  simp only [map_sum,finsetSum_coeff,realization_term,hz,coeff_zero] at h
  simp at h
  simpa only [map_zero,Finsupp.coe_zero,Pi.zero_apply,coeff_zero] using coeff_free (2:Z₂) _ r h

/-- The cyclic character algebra is the coordinate algebra of the diagonalizable group μ₈. -/
abbrev Characters := AddMonoidAlgebra O' (ZMod 8)

private abbrev tag (i : ZMod 8) (x : O') : Characters := AddMonoidAlgebra.single i x
private abbrev trivialCoeff : O' →+* Characters := AddMonoidAlgebra.singleZeroRingHom

private def gradeCoeff : O' →+* Characters := AdjoinRoot.lift (trivialCoeff.comp base) (tag 1 π)
  (by
    change eval₂ _ _ (equation (2:Z₂)) = 0
    rw [equation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,AddMonoidAlgebra.single_pow,ramification]
    change AddMonoidAlgebra.single (8 • (1:ZMod 8)) 2 - tag 0 (base 2) = 0
    simp only [show base (2:Z₂) = 2 from map_ofNat _ _, show 8 • (1:ZMod 8) = 0 by decide, sub_self])

def coaction : O'[X] →+* Characters[X] :=
  eval₂RingHom (C.comp gradeCoeff) (C (tag 7 1) * X)

def trivialCoaction : O'[X] →+* Characters[X] := mapRingHom trivialCoeff

def invariants : Subring O'[X] := coaction.eqLocus trivialCoaction

private theorem coeff_coaction (f : O'[X]) (n : ℕ) :
    (coaction f).coeff n = gradeCoeff (f.coeff n) * (tag 7 1)^n := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf,hg,add_mul]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    simp [coaction, mul_pow, ← C_pow, C_mul_X_pow_eq_monomial,
      coeff_monomial, RingHom.comp_apply]
    split_ifs <;> simp_all

private theorem invariant_monomial (f : O'[X]) (hf : f ∈ invariants) (n : ℕ) :
    ∃ b : Z₂, f.coeff n = base b * π^(n%8) := by
  classical
  let r : Fin 8 := ⟨n%8, Nat.mod_lt _ (by decide)⟩
  let x := f.coeff n
  let b := (basis8 (2:Z₂)).repr x
  refine ⟨b r, ?_⟩
  have e := congrArg (fun P : Characters[X] => P.coeff n) (show coaction f = trivialCoaction f from hf)
  rw [coeff_coaction] at e
  rw [trivialCoaction,coe_mapRingHom,coeff_map] at e
  change gradeCoeff x * (tag 7 1)^n = tag 0 x at e
  have h := expansion8 (2:Z₂) x
  change (∑ i : Fin 8, base (b i) * π^(i:ℕ)) = x at h
  conv_lhs at e => rw [← h, map_sum, Finset.sum_mul]
  have coeff_i (i : Fin 8) : gradeCoeff (base (b i) * π^(i:ℕ)) * (tag 7 1)^n =
      tag ((i:ℕ) + n • (7:ZMod 8)) (base (b i) * π^(i:ℕ)) := by
    simp [gradeCoeff,π,AdjoinRoot.lift_of,AdjoinRoot.lift_root,
      AddMonoidAlgebra.single_pow,tag,trivialCoeff,AddMonoidAlgebra.single_mul_single]
  simp_rw [coeff_i] at e
  have z := congrArg (fun p : Characters => p.coeff 0) e
  have test (i : Fin 8) : ((i:ℕ) + n • (7:ZMod 8)) = 0 ↔ i = r := by
    change (i.val : ZMod 8) + n • (-1:ZMod 8) = 0 ↔ i = r
    simp only [nsmul_eq_mul, mul_neg, mul_one, ← sub_eq_add_neg, sub_eq_zero]
    rw [ZMod.natCast_eq_natCast_iff]
    change i.val % 8 = n % 8 ↔ i = r
    rw [Nat.mod_eq_of_lt i.isLt]
    exact (Fin.ext_iff (a := i) (b := r)).symm
  have test' (i : Fin 8) : ((i:ℕ) + (n:ZMod 8)*7) = 0 ↔ i = r := by
    simpa only [nsmul_eq_mul] using test i
  simpa [tag, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,test'] using z.symm

private theorem fixed_generators : realization.range ≤ invariants := by
  rintro _ ⟨z,rfl⟩
  change (coaction.comp realization) z = (trivialCoaction.comp realization) z
  apply DFunLike.congr_fun _ z
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      simp [RingHom.comp_apply,realization,AdjoinRoot.lift_of,substC,coaction,trivialCoaction,
        gradeCoeff,AdjoinRoot.lift_of,trivialCoeff]
    · change coaction (realization C₈) = trivialCoaction (realization C₈)
      rw [realization_generators.2]
      simp [coaction,trivialCoaction, mul_pow, ← C_pow,tag,AddMonoidAlgebra.single_pow, show (8*7:ZMod 8)=0 by decide, show (AddMonoidAlgebra.single 0 1 : Characters) = 1 from rfl]
  · change coaction (realization A) = trivialCoaction (realization A)
    rw [realization_generators.1]
    simp [coaction,trivialCoaction,gradeCoeff,π,tag,AdjoinRoot.lift_root,trivialCoeff,
      ← mul_assoc, ← C_mul,AddMonoidAlgebra.single_mul_single, show (1+7:ZMod 8)=0 by decide]

private theorem range_eq : realization.range = invariants := by
  classical
  apply le_antisymm fixed_generators
  intro f hf
  rw [← f.sum_monomial_eq]
  apply Subring.sum_mem
  intro n _
  obtain ⟨b,h⟩ := invariant_monomial f hf n
  refine ⟨AdjoinRoot.of _ (C b) * A^(n%8) * C₈^(n/8), ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, realization_generators.1,realization_generators.2,← pow_mul, mul_pow, ← C_pow]
  rw [show realization (AdjoinRoot.of _ (C b)) = C (base b) by simp [realization,AdjoinRoot.lift_of,substC]]
  change C (base b) * (C (π^(n%8)) * X^(n%8)) * X^(8*(n/8)) = _
  rw [← mul_assoc,← C_mul,mul_assoc,← pow_add,Nat.mod_add_div, C_mul_X_pow_eq_monomial,h]

/-- The quotient Z₂[C][A]/(A⁸−2C) is exactly the equalizer of the universal coaction. -/
def invariantEquiv : R ≃+* invariants :=
  RingEquiv.ofBijective (realization.codRestrict invariants (fun x => fixed_generators ⟨x,rfl⟩))
    ⟨fun _ _ h => realization_injective (congrArg Subtype.val h), fun z => by
      obtain ⟨r,hr⟩ := range_eq.symm.le z.property
      exact ⟨r,Subtype.ext hr⟩⟩

theorem invariantEquiv_apply (r : R) : (invariantEquiv r : O'[X]) = realization r := rfl


private theorem scalar_nondvd : ¬ (4:R) ∣ 2*C₈^2 := by
  rintro ⟨y,hy⟩
  let sp : R →+* O' := (evalRingHom (1:O')).comp realization
  have hc : sp C₈ = 1 := by simp [sp, realization_generators.2]
  have h : (2:O') = 4 * sp y := by simpa only [map_mul,map_pow,map_ofNat,hc,one_pow,mul_one] using congrArg sp hy
  let b := basis8 (2:Z₂)
  have hb : b (0:Fin 8) = 1 := by simp [b,basis8_apply]
  have hm : (2:Z₂) • b (0:Fin 8) = (4:Z₂) • sp y := by
    simpa only [hb,Algebra.smul_def,map_ofNat,mul_one] using h
  have k := congrArg (fun z => b.repr z (0:Fin 8)) hm
  have h₂ : (2:Z₂) = 4 * b.repr (sp y) 0 := by simpa [Module.Basis.repr_self] using k
  have bad := congrArg (PadicInt.toZModPow (p := 2) 2) h₂
  simp only [map_ofNat,map_mul] at bad
  change (2:ZMod 4) = 4 * _ at bad
  rw [show (4:ZMod 4) = 0 by decide,zero_mul] at bad
  exact (by decide : (2:ZMod 4) ≠ 0) bad

/-- Congruence on the two generators alone obstructs a unital Frobenius lift. -/
theorem no_frobenius_lift : ¬ ∃ φ : R →+* R, ∀ x, (2:R) ∣ φ x - x^2 := by
  rintro ⟨φ,h⟩
  obtain ⟨u,hu⟩ := h A
  obtain ⟨v,hv⟩ := h C₈
  have h₂ : (4:R) ∣ (φ A)^2-(A^2)^2 :=
    ⟨u*(A^2+u), by rw [show φ A = A^2+2*u by linear_combination hu]; ring⟩
  have h₈ := dvd_trans h₂ (sub_dvd_pow_sub_pow ((φ A)^2) ((A^2)^2) 4)
  have a16 : ((A^2)^2)^4 = 4*C₈^2 := by
    calc
      _ = (A^8)^2 := by ring
      _ = _ := by rw [relation]; ring
  have rel := congrArg φ relation
  simp only [map_pow,map_mul,map_ofNat] at rel
  rw [a16, ← pow_mul, show 2*4=8 by decide, rel] at h₈
  obtain ⟨k,hk⟩ := h₈
  exact scalar_nondvd ⟨k+C₈^2-v,by linear_combination hk-2*hv⟩

/-- The Breuil–Kisin lift fixes coefficients and sends u to u². The integral
quotient defining its 2-derivative is uniquely determined. -/
theorem bk_delta (d : Z₂[X]) :
    2*d = expand Z₂ 2 (X^8-2) - (X^8-2)^2 ↔ d = 2*X^8-3 := by
  have E : expand Z₂ 2 (X^8-2) - (X^8-2)^2 = 2*(2*X^8-3) := by
    simp only [map_sub,map_pow,expand_X,map_ofNat]
    ring
  rw [E]
  exact mul_right_inj' (by norm_num : (2:Z₂[X]) ≠ 0)

theorem bk_unit_and_residue :
    IsUnit (2*(PowerSeries.X : PowerSeries Z₂)^8-3) ∧
    (2*(X:Z₂[X])^8-3).map (PadicInt.toZMod (p:=2)) = 1 := by
  constructor
  · apply PowerSeries.isUnit_iff_constantCoeff.mpr
    have E : PowerSeries.constantCoeff (2*(PowerSeries.X : PowerSeries Z₂)^8-3) = -3 := by simp [map_ofNat]
    rw [E]
    apply IsUnit.neg
    by_contra hn
    have hm : (3:Z₂) ∈ IsLocalRing.maximalIdeal Z₂ := hn
    rw [← PadicInt.ker_toZMod,RingHom.mem_ker,map_ofNat] at hm
    exact (by decide : (3:ZMod 2) ≠ 0) hm
  · simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_ofNat]
    change (C (2:ZMod 2)) * X^8-C (3:ZMod 2) = 1
    rw [show (2:ZMod 2)=0 by decide,show (3:ZMod 2)=1 by decide,map_zero,zero_mul,
      zero_sub,map_one]
    exact_mod_cast (show -(1:ZMod 2) = 1 by decide) |> congrArg (C : ZMod 2 →+* (ZMod 2)[X]) |>.trans (map_one C)


/-- The polynomial realization of the integral graded lattice sends A to 2t and C to 2⁷t⁸. -/
private abbrev dilation : Z₂[X] →+* Z₂[X] :=
  eval₂RingHom C (C ((2:Z₂)^7)*X)

private theorem dilation_coeff (f : Z₂[X]) (n : ℕ) :
    (dilation f).coeff n=f.coeff n*((2:Z₂)^7)^n := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,coeff_add,hf,hg,add_mul]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rw [show dilation (C a)=C a by simp [dilation],show dilation X=C ((2:Z₂)^7)*X by simp [dilation],
      mul_pow,←C_pow,←mul_assoc,←C_mul,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial]
    simp only [coeff_monomial]
    split_ifs <;> simp_all

private abbrev gradedC : Z₂[X] →+* Z₂[X] := (expand Z₂ 8).toRingHom.comp dilation

def gradedMap : R →+* Z₂[X] := AdjoinRoot.lift gradedC (C 2*X) (by
  have hX : gradedC X=C ((2:Z₂)^7)*X^8 := by simp [gradedC,dilation]
  have e : gradedC (2*(X:Z₂[X]))=2*(C ((2:Z₂)^7)*X^8) :=
    (map_mul gradedC _ _).trans (congrArg₂ (·*·) (map_ofNat gradedC 2) hX)
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,e,map_pow,map_ofNat]
  ring)

theorem graded_generators : gradedMap A=C 2*X ∧ gradedMap C₈=C ((2:Z₂)^7)*X^8 := by
  exact ⟨AdjoinRoot.lift_root ..,by simp [gradedMap,C₈,AdjoinRoot.lift_of,gradedC,dilation]⟩

private theorem graded_term (p : Z₂[X]) (i r : Fin 8) (q : ℕ) :
    (gradedMap (AdjoinRoot.of _ p * A^(i:ℕ))).coeff (8*q+r) =
      if i=r then p.coeff q*(2:Z₂)^(7*q+(i:ℕ)) else 0 := by
  rw [map_mul,map_pow,graded_generators.1]
  rw [show gradedMap (AdjoinRoot.of _ p)=gradedC p from AdjoinRoot.lift_of ..]
  rw [mul_pow,←mul_assoc,←C_pow,coeff_mul_X_pow',coeff_mul_C]
  simp only [gradedC,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
    coeff_expand (by decide : 0<8),dilation_coeff]
  have hi := i.isLt
  have hr := r.isLt
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp_all [←pow_mul,pow_add,mul_assoc]

private theorem graded_coeff (z : R) (q : ℕ) (r : Fin 8) :
    (gradedMap z).coeff (8*q+r)=((basis8 (2*(X:Z₂[X]))).repr z r).coeff q*2^(7*q+(r:ℕ)) := by
  have e := expansion8 (2*(X:Z₂[X])) z
  change (∑ i : Fin 8, AdjoinRoot.of _ _ * A^(i:ℕ))=z at e
  have h := congrArg (fun w => (gradedMap w).coeff (8*q+(r:ℕ))) e
  simpa only [map_sum,finsetSum_coeff,graded_term,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h.symm

private theorem graded_injective : Function.Injective gradedMap := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  apply (basis8 (2*(X:Z₂[X]))).repr.injective
  ext r q
  have h := graded_coeff z q r
  rw [hz,coeff_zero] at h
  simpa using (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _ (by norm_num))

/-- Membership in the ring image is the coefficient-ideal test in every degree. -/
theorem graded_membership (f : Z₂[X]) :
    f∈gradedMap.range ↔ ∀ m, (2:Z₂)^Wave16.LaneA.wildOrder m ∣ f.coeff m := by
  constructor
  · rintro ⟨z,rfl⟩ m
    let r : Fin 8 := ⟨m%8,Nat.mod_lt _ (by decide)⟩
    have em : 8*(m/8)+(r:ℕ)=m := by dsimp [r];omega
    rw [←em,graded_degree _ _ r.isLt,graded_coeff]
    exact dvd_mul_left _ _
  · intro hf
    rw [←f.sum_monomial_eq]
    apply Subring.sum_mem
    intro m _
    let r : Fin 8 := ⟨m%8,Nat.mod_lt _ (by decide)⟩
    let q := m/8
    have em : 8*q+(r:ℕ)=m := by dsimp [q,r];omega
    obtain ⟨a,ha⟩ := hf m
    rw [←em,graded_degree q _ r.isLt] at ha
    refine ⟨AdjoinRoot.of _ (C a)*A^(r:ℕ)*C₈^q,?_⟩
    have c : gradedMap (AdjoinRoot.of _ (C a))=C a := by simp [gradedMap,AdjoinRoot.lift_of,gradedC,dilation]
    rw [map_mul,map_mul,map_pow,map_pow,c,graded_generators.1,graded_generators.2,
      mul_pow,mul_pow,←pow_mul,←C_pow,←C_pow,←pow_mul]
    rw [show C a*(C (2^(r:ℕ))*X^(r:ℕ))*(C (2^(7*q))*X^(8*q)) =
      C (2^(7*q+(r:ℕ))*a)*X^(8*q+(r:ℕ)) by rw [pow_add,pow_add,map_mul,map_mul];ring,
      C_mul_X_pow_eq_monomial,←ha,em]

def gradedEquiv : R ≃+* gradedMap.range := RingEquiv.ofLeftInverse
  (Function.leftInverse_invFun graded_injective)

theorem gradedEquiv_apply (z : R) : (gradedEquiv z : Z₂[X])=gradedMap z := rfl

/-- The additive carry and the product rule of a 2-derivation would give a Frobenius lift. -/
theorem no_two_derivation :
    ¬ ∃ δ : R → R, δ 0=0 ∧ δ 1=0 ∧
      (∀ x y,δ (x+y)=δ x+δ y-x*y) ∧
      (∀ x y,δ (x*y)=x^2*δ y+y^2*δ x+2*δ x*δ y) := by
  rintro ⟨δ,h0,h1,ha,hm⟩
  let φ : R →+* R := {
    toFun x := x^2+2*δ x
    map_one' := by simp [h1]
    map_zero' := by simp [h0]
    map_add' x y := by rw [ha]; ring
    map_mul' x y := by rw [hm]; ring }
  exact no_frobenius_lift ⟨φ,fun x => ⟨δ x,by change x^2+2*δ x-x^2=2*δ x;ring⟩⟩

end Wave16.M93.RootStack

end
end

/-! ## Orthogonality, Gauss valuations and extension of places -/

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField LaurentSeries NNReal nonZeroDivisors
namespace Wave16.M93.ValuedChart
variable {F L Γ : Type} [Field F] [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
variable (w : Valuation L Γ) (D : Derivation F L L) (s : Γ)

def bounded (x : L) : Prop := w (D x) ≤ s*w x

theorem bounded_mul {x y : L} (hx : bounded w D s x) (hy : bounded w D s y) :
    bounded w D s (x*y) := by
  unfold bounded at *
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_mul]
  apply (w.map_add _ _).trans
  rw [map_mul,map_mul]
  exact max_le ((mul_le_mul_right hy (w x)).trans_eq (by ac_rfl))
    ((mul_le_mul_right hx (w y)).trans_eq (by ac_rfl))

theorem bounded_div {x y : L} (hx : bounded w D s x) (hy : bounded w D s y) :
    bounded w D s (x/y) := by
  rcases eq_or_ne y 0 with rfl|yn
  · simp [bounded]
  unfold bounded at *
  rw [D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_mul,map_pow,map_inv₀,map_div₀]
  have m : w (y*D x-x*D y) ≤ w y * (s*w x) := by
    apply (w.map_sub _ _).trans
    rw [map_mul,map_mul]
    exact max_le (mul_le_mul_right hx _) ((mul_le_mul_right hy _).trans_eq (by ac_rfl))
  exact (mul_le_mul_right m ((w y)⁻¹^2)).trans_eq (by
    have wn := (map_ne_zero w).mpr yn
    rw [pow_two,div_eq_mul_inv]
    calc
      _ = ((w y)⁻¹*w y)*((w y)⁻¹*(s*w x)) := by ac_rfl
      _ = _ := by rw [inv_mul_cancel₀ wn,one_mul]; ac_rfl)

private theorem bounded_pow {x : L} (hx : bounded w D s x) (n : ℕ) : bounded w D s (x^n) := by
  induction n with
  | zero => simp [bounded]
  | succ n ih => rw [pow_succ]; exact bounded_mul w D s ih hx

/-- A sum with pairwise distinct nonzero values has a dominant summand. This also
propagates a derivation estimate without a loss at the addition step. -/
theorem orthogonal_sum {ι : Type*} (I : Finset ι) (f : ι → L)
    (good : ∀ i ∈ I, bounded w D s (f i))
    (sep : ∀ i ∈ I, ∀ j ∈ I, f i ≠ 0 → f j ≠ 0 → w (f i)=w (f j) → i=j) :
    bounded w D s (∑ i ∈ I, f i) ∧ ((∑ i ∈ I, f i) ≠ 0 →
      ∃ i ∈ I, f i ≠ 0 ∧ w (∑ j ∈ I, f j)=w (f i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [bounded]
  | @insert i I hi ih =>
    obtain ⟨b,m⟩ := ih (fun j hj => good j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => sep j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    rw [Finset.sum_insert hi]
    have gi := good i (Finset.mem_insert_self ..)
    rcases eq_or_ne (f i) 0 with fi|fi
    · rw [fi,zero_add]; exact ⟨b,fun hn => by
        obtain ⟨j,hj,hh,e⟩ := m hn; exact ⟨j,Finset.mem_insert_of_mem hj,hh,e⟩⟩
    rcases eq_or_ne (∑ j ∈ I,f j) 0 with sm|sm
    · rw [sm,add_zero]; exact ⟨gi,fun _ => ⟨i,Finset.mem_insert_self ..,fi,rfl⟩⟩
    obtain ⟨j,hj,fj,e⟩ := m sm
    have neq : w (f i) ≠ w (∑ j ∈ I,f j) := fun h =>
      hi ((sep i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj) fi fj (h.trans e)) ▸ hj)
    have h : w (f i + ∑ j ∈ I, f j) = max (w (f i)) (w (∑ j ∈ I,f j)) := by
      rcases lt_or_gt_of_ne neq with h|h
      · rw [w.map_add_eq_of_lt_right h,max_eq_right h.le]
      · rw [w.map_add_eq_of_lt_left h,max_eq_left h.le]
    refine ⟨?_,?_⟩
    · unfold bounded at *
      rw [map_add,h]
      exact (w.map_add _ _).trans (max_le (gi.trans (mul_le_mul_right (le_max_left ..) _))
        (b.trans (mul_le_mul_right (le_max_right ..) _)))
    · intro _
      rcases le_total (w (f i)) (w (∑ j ∈ I,f j)) with lt|gt
      · exact ⟨j,Finset.mem_insert_of_mem hj,fj,h.trans ((max_eq_right lt).trans e)⟩
      · exact ⟨i,Finset.mem_insert_self ..,fi,h.trans (max_eq_left gt)⟩

/-- A layer records the logarithmic bound and the value lattice for subsequent extensions. -/
def layer (q : Γ) (step : ℤ) (S : Subfield L) : Prop :=
  ∀ x ∈ S, bounded w D s x ∧ (x ≠ 0 → ∃ k : ℤ, w x=q^(step*k))

private theorem quotient_grid {q : Γ} (hq : q ≠ 0) (step : ℤ) {x y : L}
    (hx : x ≠ 0 → ∃ k : ℤ, w x=q^(step*k)) (hy : y ≠ 0 → ∃ k : ℤ, w y=q^(step*k))
    (ne : x/y ≠ 0) : ∃ k : ℤ, w (x/y)=q^(step*k) := by
  obtain ⟨i,hi⟩ := hx (div_ne_zero_iff.mp ne).1
  obtain ⟨j,hj⟩ := hy ((div_ne_zero_iff.mp ne).2)
  exact ⟨i-j,by rw [map_div₀,hi,hj,mul_sub,zpow_sub₀ hq]⟩

/-- Monic reduction in a simple extension and separation of power-basis
classes. All field elements, including arbitrary denominators, are covered. -/
theorem adjoin_layer (q : Γ) (qp : 0<q) (ql : q<1) (S : Subfield L)
    (d : ℕ) (step next weight : ℤ)
    (old : layer w D s q step S) (x : L) (gx : bounded w D s x) (wx : w x=q^weight)
    (P : S[X]) (hm : P.Monic) (deg : P.natDegree=d) (dn : 0<d) (rel : aeval x P=0)
    (classes : ∀ i < d, ∀ j < d, ∀ u v : ℤ, step*u+(i:ℤ)*weight=step*v+(j:ℤ)*weight → i=j)
    (grid : ∀ (i : ℕ) (u : ℤ), ∃ k : ℤ, step*u+(i:ℤ)*weight=next*k) :
    layer w D s q next (IntermediateField.adjoin S {x}).toSubfield := by
  classical
  have pn : P ≠ 1 := by intro p; simp [p] at deg; omega
  have poly (f : S[X]) : bounded w D s (aeval x f) ∧
      (aeval x f ≠ 0 → ∃ k : ℤ, w (aeval x f)=q^(next*k)) := by
    let r := f %ₘ P
    have small : r.natDegree < d := deg ▸ natDegree_modByMonic_lt f hm pn
    have eq : aeval x f = ∑ i ∈ r.support, (r.coeff i:L)*x^i := by
      have h := congrArg (aeval x) (modByMonic_add_div f P)
      rw [map_add,map_mul,rel,zero_mul,add_zero] at h
      rw [← h,aeval_eq_sum_range]
      exact (Polynomial.sum_over_range r (f:=fun i a => (algebraMap S L a)*x^i) (by simp)).symm
    let term (i : ℕ) := (r.coeff i:L)*x^i
    have values (i : ℕ) (hi : term i ≠ 0) : ∃ u : ℤ, w (term i)=q^(step*u+(i:ℤ)*weight) := by
      obtain ⟨u,hu⟩ := (old (r.coeff i) (r.coeff i).property).2 (left_ne_zero_of_mul hi)
      exact ⟨u,by dsimp only [term]; rw [map_mul,map_pow,hu,wx,zpow_add₀ qp.ne',mul_comm (i:ℤ),zpow_mul q weight, zpow_natCast]⟩
    obtain ⟨bs,gs⟩ := orthogonal_sum w D s r.support term
      (fun i _ => bounded_mul w D s (old _ (r.coeff i).property).1 (bounded_pow w D s gx i)) (by
        intro i hi j hj ni nj eqv
        obtain ⟨u,eu⟩ := values i ni
        obtain ⟨v,ev⟩ := values j nj
        rw [eu,ev] at eqv
        exact classes i ((le_natDegree_of_mem_supp i hi).trans_lt small)
          j ((le_natDegree_of_mem_supp j hj).trans_lt small) u v ((zpow_right_strictAnti₀ qp ql).injective eqv))
    rw [eq]
    refine ⟨bs,fun hn => ?_⟩
    obtain ⟨i,_,ni,ee⟩ := gs hn
    obtain ⟨u,eu⟩ := values i ni
    obtain ⟨k,ek⟩ := grid i u
    exact ⟨k,ee.trans (ek ▸ eu)⟩
  intro y hy
  obtain ⟨f,g,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff S y).mp hy
  exact ⟨bounded_div w D s (poly f).1 (poly g).1,quotient_grid w qp.ne' next (poly f).2 (poly g).2⟩


theorem extend_place {K M G : Type} [Field K] [Field M] [LinearOrderedCommGroupWithZero G]
    (v : Valuation K G) (j : K →+* M) :
    ∃ O : ValuationSubring M, v.IsEquiv (O.valuation.comap j) := by
  let V := v.valuationSubring
  let f := j.comp V.subtype
  obtain ⟨O,h,i⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨O,Valuation.isEquiv_of_val_le_one (fun a => ?_)⟩
  change v a ≤ 1 ↔ O.valuation (j a) ≤ 1
  rw [O.valuation_le_one_iff]
  refine ⟨fun ha => h (⟨a,ha⟩ : V),fun ha => ?_⟩
  by_contra! H
  have hn : a ≠ 0 := by rintro rfl; simp at H
  have hs : v a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ H
  let b : V := ⟨a⁻¹,hs.le⟩
  let g := f.codRestrict O.toSubring h
  have : IsLocalHom g := i
  have hg : IsUnit (g b) := IsUnit.of_mul_eq_one (⟨j a,ha⟩ : O) (by
    apply Subtype.ext; change j a⁻¹ * j a = 1; simp [hn])
  exact hs.ne (v.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.mpr
    ((V.valuation_eq_one_iff b).mp (IsUnit.of_map g b hg)))

def gaussAt (v : AbsoluteValue F ℝ) (z : L) : Prop :=
  ∀ P Q : F[X], w (aeval z P) ≤ w (aeval z Q) ↔ P.gaussNorm v 1 ≤ Q.gaussNorm v 1

theorem gauss_exists (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v) (z : L)
    (tr : Transcendental F z) :
    ∃ O : ValuationSubring L, gaussAt O.valuation v z := by
  let g : Valuation F[X] ℝ≥0 := {
    toFun p := ⟨p.gaussNorm v 1,p.gaussNorm_nonneg _ zero_le_one⟩
    map_zero' := NNReal.eq (by change Polynomial.gaussNorm v 1 0=0; simp)
    map_one' := NNReal.eq ((gaussNorm_C v (1:ℝ) (1:F)).trans (map_one v))
    map_mul' a b := NNReal.eq (gaussNorm_mul na zero_lt_one a b)
    map_add_le_max' a b := isNonarchimedean_gaussNorm v na zero_le_one a b }
  let K := FractionRing F[X]
  have hS : F[X]⁰ ≤ g.supp.primeCompl := by
    intro p hp
    change g p ≠ 0
    intro h
    have e : p.gaussNorm v 1=0 := congrArg NNReal.toReal h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hp) ((gaussNorm_eq_zero_iff v p
      (fun _ => v.eq_zero.mp) zero_lt_one).mp e)
  let G := g.extendToLocalization hS K
  let j : K →+* L := IsFractionRing.lift (K:=K) (g:=(aeval z : F[X] →ₐ[F] L).toRingHom)
    (transcendental_iff_injective.mp tr)
  obtain ⟨O,H⟩ := extend_place G j
  refine ⟨O,fun p q => ?_⟩
  have e := (H (algebraMap F[X] K p) (algebraMap F[X] K q)).symm
  simp only [Valuation.comap_apply,j,IsFractionRing.lift_algebraMap,G,
    Valuation.extendToLocalization_apply_map_apply] at e
  exact e

theorem gauss_constants {v : AbsoluteValue F ℝ} {z : L} (H : gaussAt w v z) (a b : F) :
    w (algebraMap F L a) ≤ w (algebraMap F L b) ↔ v a ≤ v b := by
  simpa only [aeval_C,gaussNorm_C] using H (C a) (C b)

theorem gauss_unit {v : AbsoluteValue F ℝ} {z : L} (H : gaussAt w v z) : w z = 1 := by
  have h0 : (X:F[X]).gaussNorm v 1=1 := by
    rw [← monomial_one_one_eq_X,gaussNorm_monomial]; simp
  have h := le_antisymm_iff (a := w (aeval z (X:F[X]))) (b := w (aeval z (C (1:F))))
  simpa only [aeval_X,aeval_C,map_one] using h.mpr
    ⟨(H X (C 1)).mpr (by rw [h0,gaussNorm_C,map_one]),(H (C 1) X).mpr (by rw [h0,gaussNorm_C,map_one])⟩

theorem gauss_layer {v : AbsoluteValue F ℝ} {z : L} (na : IsNonarchimedean v) (H : gaussAt w v z)
    (q : Γ) (qp : q ≠ 0) (step : ℤ)
    (coeffs : ∀ a : F, a ≠ 0 → ∃ k : ℤ, w (algebraMap F L a)=q^(step*k))
    (dz : w (D z) ≤ s) : layer w D s q step (F⟮z⟯).toSubfield := by
  have deriv (p : F[X]) : w (aeval z p.derivative) ≤ w (aeval z p) := by
    apply (H _ _).mpr
    obtain ⟨i,e⟩ := p.derivative.exists_eq_gaussNorm v 1
    rw [e,one_pow,mul_one,coeff_derivative,map_mul]
    have hi : v ((i+1:ℕ):F) ≤ 1 := na.apply_natCast_le_one (by simp) (map_one _)
    have hp := p.le_gaussNorm v (c:=1) zero_le_one (i+1)
    simp only [one_pow,mul_one] at hp
    exact (mul_le_of_le_one_right (v.nonneg _) (by simpa using hi)).trans hp
  have poly (p : F[X]) : bounded w D s (aeval z p) ∧
      (aeval z p ≠ 0 → ∃ k : ℤ, w (aeval z p)=q^(step*k)) := by
    constructor
    · unfold bounded
      rw [D.map_aeval,smul_eq_mul,map_mul,mul_comm]
      exact mul_le_mul' dz (deriv p)
    · intro hp
      obtain ⟨i,e⟩ := p.exists_eq_gaussNorm v 1
      simp only [one_pow,mul_one] at e
      have val : w (aeval z p)=w (algebraMap F L (p.coeff i)) := by
        rw [← aeval_C z,le_antisymm_iff]
        exact ⟨(H _ _).mpr (by rw [e,gaussNorm_C]),(H _ _).mpr (by rw [e,gaussNorm_C])⟩
      obtain ⟨k,hk⟩ := coeffs (p.coeff i) (fun hn => by rw [hn,map_zero,map_zero,map_eq_zero] at val; exact hp val)
      exact ⟨k,val.trans hk⟩
  intro y hy
  obtain ⟨f,g,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F y).mp hy
  exact ⟨bounded_div w D s (poly f).1 (poly g).1,quotient_grid w qp step (poly f).2 (poly g).2⟩

theorem quadratic_weight (a b t : L) (r : Γ) (rpos : 0<r)
    (rel : t^2+a*t=b) (small : w a < r) (rhs : w b=r^2) : w t=r := by
  rcases lt_trichotomy (w t) r with lo|eq|hi
  · have le := w.map_add (t^2) (a*t)
    rw [rel,rhs,map_pow,map_mul] at le
    exact False.elim ((not_lt_of_ge le) (max_lt (pow_lt_pow_left₀ lo zero_le (by decide))
      (by rw [pow_two]; exact (mul_le_mul_right lo.le (w a)).trans_lt ((mul_lt_mul_iff_left₀ rpos).mpr small))))
  · exact eq
  · have dom : w (a*t) < w (t^2) := by
      rw [map_mul,map_pow,pow_two]
      exact (mul_lt_mul_iff_left₀ (rpos.trans hi)).mpr (small.trans hi)
    have eq := w.map_add_eq_of_lt_left dom
    rw [rel,rhs,map_pow] at eq
    exact False.elim ((pow_lt_pow_left₀ hi zero_le (by decide : 2≠0)).ne eq)

end Wave16.M93.ValuedChart

end
end

/-! ## Quartic coordinates and the parity-switched even-root chart -/

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open SharpMordellConjecture.Arithmetic
open scoped LaurentSeries
namespace Wave16.M93.Quartic

theorem rational_rejection :
    ¬ MilnorWood.IsIntegralForm 4 Wave10Certification.E0.A
      (8*Wave10Certification.E0.w^4) (Rat.AbsoluteValue.padic 2) := by
  have H := (Wave10Certification.E0.dyadic_iff 4 3).not.mpr (by decide)
  norm_num only [Nat.reduceMul,show (2:ℚ⸨X⸩)^3=8 by norm_num] at H
  exact H


variable {k K : Type} [Field k] [Field K] [CharZero K] [Algebra k K]

theorem rescale (t x y : K) (ht : t^4 = 2) :
    ((t^3*y)^2 = (t^2*x)^3-2*(t^2*x) ↔ y^2=x^3-x) ∧
      ∀ ω : K, 8*(ω/t)^4=4*ω^4 := by
  have tn : t ≠ 0 := by rintro rfl; norm_num at ht
  constructor
  · have e : (t^3*y)^2 - ((t^2*x)^3-2*(t^2*x)) = t^6*(y^2-(x^3-x)) := by
      linear_combination -t^2*x*ht
    rw [← sub_eq_zero,e,mul_eq_zero]
    simp [tn, sub_eq_zero]
  · intro ω
    rw [div_pow,ht]; ring

def c (t : K) := 1+t^2
def d₀ (t : K) := t^2*c t
def slope (t : K) := c t+t
def d (t x : K) := x-c t
def Y (t x y : K) := y-d₀ t-slope t*d t x
def P (t x : K) := 3*(d t x)^2-2*t*d₀ t

theorem quadratic (t x y : K) (ht : t^4=2) (he : y^2=x^3-x) :
    (Y t x y)^2+2*(slope t*d t x+d₀ t)*Y t x y =
      d t x*(P t x-4*t*d₀ t)/3 - 2*c t*t*(d t x)^2 := by
  dsimp [P,Y,d,slope,d₀,c]
  field_simp
  grind

theorem differentials (D : Derivation k K K) (t x y : K) (ht : t^4=2) (hd : D t=0)
    (hx : D x=2*y) (hy : D y=3*x^2-1) :
    D (d t x)=2*y ∧ D (P t x)=12*d t x*y ∧ D (Y t x y)=P t x-4*c t*t*d t x-2*slope t*Y t x y := by
  have d2 : D (2:K)=0 := D.map_natCast 2
  have d3 : D (3:K)=0 := D.map_natCast 3
  have hc : D (c t)=0 := by simp [c, D.leibniz_pow,hd]
  have hd₀ : D (d₀ t)=0 := by simp [d₀,D.leibniz_pow,D.leibniz,hc,hd]
  have hs : D (slope t)=0 := by simp [slope,hc,hd]
  have h : D (d t x)=2*y := by simp [d,hx,hc]
  refine ⟨h,?_,?_⟩
  · simp [P,D.leibniz,D.leibniz_pow,h,hd,hd₀,d2,d3,smul_eq_mul]; ring
  · simp [Y,D.leibniz,h,hy,hd₀,hs,smul_eq_mul]
    dsimp [P,Y,d,slope,d₀,c]
    grind

theorem flex_data (r l : K) (hr : 3*r^4-6*r^2-1=0) (hl : l^2=r^3-r) :
    l ≠ 0 ∧ ((3*r^2-1)/(2*l))^2=3*r ∧ (r^2-1)^2=4/3 := by
  have ln : l ≠ 0 := by rintro rfl; grind
  refine ⟨ln,?_,?_⟩
  · field_simp; grind
  · field_simp; grind

def good (u r l : K) : WeierstrassCurve K :=
  ⟨2*((3*r^2-1)/(2*l))/u,0,2*l/u^3,0,0⟩

theorem good_model (u r l : K) (hu : u^2=2) (hr : 3*r^4-6*r^2-1=0) (hl : l^2=r^3-r) :
    let s := (3*r^2-1)/(2*l)
    (good u r l).Δ=1 ∧
    (∀ X Z : K, (l+s*u^2*X+u^3*Z)^2=(r+u^2*X)^3-(r+u^2*X) ↔
      Z^2+(2*s/u)*X*Z+(2*l/u^3)*Z=X^3) ∧
    ∀ ω : K, 4*(ω/u)^4=ω^4 := by
  have un : u ≠ 0 := by rintro rfl; norm_num at hu
  obtain ⟨ln,ss,_⟩ := flex_data r l hr hl
  let s := (3*r^2-1)/(2*l)
  have sl : 2*l*s=3*r^2-1 := by dsimp [s]; field_simp
  let changeW : WeierstrassCurve.VariableChange K := ⟨Units.mk0 u un,r,s,l⟩
  let old : WeierstrassCurve K := ⟨0,0,0,-1,0⟩
  have isChange : changeW • old = good u r l := by
    ext <;> simp [changeW,old,good,WeierstrassCurve.variableChange_def, ← div_eq_inv_mul,
      s,ss,hl] <;> field_simp <;> grind
  constructor
  · rw [← isChange,WeierstrassCurve.variableChange_Δ]
    have od : old.Δ = 64 := by norm_num [old, WeierstrassCurve.Δ,WeierstrassCurve.b₂,
      WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    change (u⁻¹)^12*old.Δ=1
    rw [od,inv_pow,show u^12=64 by calc
      u^12=(u^2)^6 := by ring
      _=64 := by rw [hu]; norm_num]; norm_num
  refine ⟨?_,?_⟩
  · intro X Z
    change _ ↔ Z^2+(2*s/u)*X*Z+(2*l/u^3)*Z=X^3
    have sc : (l+s*u^2*X+u^3*Z)^2-((r+u^2*X)^3-(r+u^2*X)) =
        u^6*(Z^2+(2*s/u)*X*Z+(2*l/u^3)*Z-X^3) := by
      field_simp
      change s^2=3*r at ss
      grind
    rw [← sub_eq_zero,sc,mul_eq_zero]
    simp [un,sub_eq_zero]
  · intro ω
    rw [div_pow,show u^4=4 by calc
      u^4=(u^2)^2 := by ring
      _=4 := by rw [hu]; norm_num]
    ring

theorem exists_good_model [IsAlgClosed K] :
    ∃ u r l : K, u^2=2 ∧ 3*r^4-6*r^2-1=0 ∧ l^2=r^3-r ∧ (good u r l).Δ=1 := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (2:K) (by decide : 0<2)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (4/3:K) (by decide : 0<2)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (1+v) (by decide : 0<2)
  obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq (r^3-r) (by decide : 0<2)
  have e : 3*r^4-6*r^2-1=0 := by
    field_simp at hv
    grind
  exact ⟨u,r,l,hu,e,hl,(good_model u r l hu e hl).1⟩

end Wave16.M93.Quartic
namespace Wave16.M93.EvenChart
variable {k K : Type} [Field k] [Field K] [CharZero K] [Algebra k K]

def h (e t : K) := 3*t^2+(2-2*e)*t-2*e
def z (e t s : K) := s-t^2-2*t+2*e

/-- The auxiliary translation can be an approximate root. The error is exactly
a³+Ba+C, so the same identities apply to the rational choice a=−C/B. -/
theorem chart (D : Derivation k K K) (B C a x y e : K) (ha : D a=0) (he : D e=0)
    (curve : y^2=x^3+B*x+C) (dx : D x=2*y) (dy : D y=3*x^2+B) (hne : x-a ≠ 0) :
    let q := x-a
    let t := y/q
    let s := 2*q+3*a-t^2
    let E := a^3+B*a+C
    s^2=t^4-6*a*t^2-3*a^2-4*B-4*E/q ∧
    D t=s-E/q^2 ∧ D (h e t)=(6*t+2-2*e)*D t ∧
    D (z e t s) = -2*h e t-6*a*t-2*(t+1)*z e t s+2*E*(1+2*t)/q^2 := by
  let q := x-a
  let t := y/q
  let s := 2*q+3*a-t^2
  let E := a^3+B*a+C
  have d2 : D (2:K)=0 := D.map_natCast 2
  have d3 : D (3:K)=0 := D.map_natCast 3
  have dq : D q=2*y := by simp [q,dx,ha]
  have dt : D t=s-E/q^2 := by
    simp only [t,Derivation.leibniz_div,smul_eq_mul,dy,dq]
    dsimp [s,t,q,E]
    field_simp
    grind
  refine ⟨?_,dt,?_,?_⟩
  · change s^2=_
    dsimp [s,t,q,E]
    field_simp
    grind
  · change D (h e t)=_
    change D (h e t)=(6*t+2-2*e)*D t
    simp [h,D.leibniz_pow,D.leibniz,he,d2,d3,smul_eq_mul]
    ring
  · change D (z e t s)=_
    have ds : D s=4*y-2*t*D t := by
      simp [s,D.leibniz,D.leibniz_pow,dq,ha,d2,d3,smul_eq_mul]; ring
    simp [z,h,D.leibniz,D.leibniz_pow,he,ds,dt,d2,smul_eq_mul]
    dsimp [s,t,q,E]
    field_simp
    grind

theorem rational_center (B C : ℚ) (hb : B≠0) :
    (-C/B)^3+B*(-C/B)+C = -(C^3/B^3) := by field_simp; ring

theorem plus_quadratic (n k t s : K)
    (hs : s^2=t^4-6*(4*n)*t^2-3*(4*n)^2-4*(-1+8*k)) :
    let H := h 1 t
    let Z := z 1 t s
    Z^2+(2*H/3+4*t-8/3)*Z+
      (H*(8*n+4*t/3)-16*t/3+32*k+16*n*(3*n+1))=0 := by
  dsimp [h,z]
  linear_combination hs

theorem minus_quadratic (n k t s : K)
    (hs : s^2=t^4-6*(4*n)*t^2-3*(4*n)^2-4*(3+8*k)) :
    let H := h (-1) t
    let Z := z (-1) t s
    Z^2+(2*H/3+4*t/3+8/3)*Z+
      (H*(8*n+4*t/3+8/9)+16*(1-18*n)*t/9+32*k+16*n*(3*n-1)+128/9)=0 := by
  dsimp [h,z]
  linear_combination hs

theorem parity_defects (n k : ℤ_[2]) :
    (32:ℤ_[2]) ∣ 32*k+16*n*(3*n+1) ∧
    (32:ℤ_[2]) ∣ 9*(32*k+16*n*(3*n-1))+128 := by
  have parity (e : ℤ_[2]) (he : PadicInt.toZMod e=1) : (2:ℤ_[2]) ∣ n*(3*n+e) := by
    apply Ideal.mem_span_singleton.mp
    change n*(3*n+e) ∈ Ideal.span {((2:ℕ):ℤ_[2])}
    rw [← PadicInt.maximalIdeal_eq_span_p,← PadicInt.ker_toZMod,RingHom.mem_ker]
    simp only [map_mul,map_add,map_ofNat,he]
    generalize PadicInt.toZMod n = v
    decide +revert
  obtain ⟨w,hw⟩ := parity 1 (map_one _)
  obtain ⟨v,hv⟩ := parity (-1) (by rw [map_neg,map_one]; decide)
  exact ⟨⟨k+w,by linear_combination 16*hw⟩,⟨9*k+9*v+4,by linear_combination 144*hv⟩⟩
end Wave16.M93.EvenChart

end
end

/-! ## The type III residue disc and its conductor -/

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Wave16.M93.Stratum
open WeierstrassCurve Polynomial SzpiroConjecture.Corollaries.ConductorCount
open scoped Polynomial
abbrev Z₂ := ℤ_[2]
abbrev Q₂ := ℚ_[2]
def short {R : Type*} [CommRing R] (B C : R) : WeierstrassCurve R := ⟨0,0,0,B,C⟩
def translated (B C : Z₂) : WeierstrassCurve Z₂ := ⟨0,3,0,3+B,1+B+C⟩

private theorem unit_residue {x : Z₂} (h : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  contrapose! h
  change x ∈ RingHom.ker PadicInt.toZMod
  rw [PadicInt.ker_toZMod]
  exact h

private theorem val_unit {x : Z₂} (h : IsUnit x) : x.valuation = 0 := by
  obtain ⟨y,hy⟩ := isUnit_iff_dvd_one.mp h
  have hy' : y ≠ 0 := by rintro rfl; simp at hy
  have := congrArg PadicInt.valuation hy
  rw [PadicInt.valuation_one,PadicInt.valuation_mul h.ne_zero hy'] at this
  omega

theorem short_invariants {R : Type*} [CommRing R] (B C : R) :
    (short B C).Δ = -16*(4*B^3+27*C^2) ∧ (short B C).c₄ = -48*B := by
  constructor <;> simp [short,Δ,c₄,b₂,b₄,b₆,b₈] <;> ring

theorem tate_and_ogg (B C : Z₂) (hb : (4:Z₂) ∣ B-3) (hc : (4:Z₂) ∣ C) :
    IsTateForm (translated B C) .typeIII ∧
    (short B C).Δ.valuation = 6 ∧
    5 ∈ oggValues ((short B C).baseChange Q₂) := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,rfl⟩ := hc
  obtain rfl : B = 3+4*b := by linear_combination hb
  let B : Z₂ := 3+4*b
  let C : Z₂ := 4*c
  have hD : IsUnit (-(B^3+108*c^2)) := by
    apply unit_residue
    simp [B,map_ofNat,show (4:ZMod 2)=0 by decide,show (108:ZMod 2)=0 by decide,
      show (3:ZMod 2)=1 by decide]
  have hd : (short B C).Δ.valuation = 6 := by
    rw [(short_invariants B C).1, show -16*(4*B^3+27*C^2) = 2^6 * (-(B^3+108*c^2)) by dsimp [C]; ring]
    rw [show (2:Z₂) = ((2:ℕ):Z₂) from rfl,PadicInt.valuation_p_pow_mul 6 _ hD.ne_zero,val_unit hD]
  have tate : IsTateForm (translated B C) .typeIII := by
    refine ⟨⟨dvd_zero _,⟨3+2*b,by dsimp [translated,B]; ring⟩,⟨2*(1+b+c),by dsimp [translated,B,C]; ring⟩,
      ⟨6,by norm_num [translated,b₂]⟩⟩, ⟨1+b+c,by dsimp [translated,B,C]; ring⟩,?_⟩
    rintro ⟨v,h⟩
    have e : (4:Z₂)*(3+12*c-4*b^2) = 4*(2*v) := by
      calc
        _ = (translated B C).b₈ := by dsimp [translated,B,C,b₈]; ring
        _ = _ := h.trans (by ring)
    have hh := mul_left_cancel₀ (by norm_num : (4:Z₂) ≠ 0) e
    have bad := congrArg (PadicInt.toZMod (p:=2)) hh
    simp [map_ofNat,show (12:ZMod 2)=0 by decide,show (4:ZMod 2)=0 by decide,
      show (2:ZMod 2)=0 by decide,show (3:ZMod 2)=1 by decide] at bad
  have tr : (⟨1,1,0,0⟩ : VariableChange Z₂) • short B C = translated B C := by
    ext <;> simp [translated,short,variableChange_def] <;> ring
  refine ⟨tate,hd,translated B C,.typeIII,⟨(⟨1,1,0,0⟩ : VariableChange Z₂).baseChange Q₂,?_⟩,tate,?_⟩
  · rw [← tr]; exact map_variableChange (short B C) (⟨1,1,0,0⟩ : VariableChange Z₂) (algebraMap Z₂ Q₂)
  · rw [← tr,variableChange_Δ]; simpa [KodairaSymbol.componentCount] using hd

/-- The extended valuation gives infinity on the j=1728 member of the stratum. -/
theorem j_distance (B C : Z₂) (hb : (4:Z₂) ∣ B-3) (hc : (4:Z₂) ∣ C) :
    let E := short (B:Q₂) (C:Q₂)
    ∃ _ : E.IsElliptic, Padic.addValuation (p:=2) (E.j-1728) =
      2 • Padic.addValuation (p:=2) (C:Q₂) + 4 ∧
      8 ≤ Padic.addValuation (p:=2) (E.j-1728) := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,rfl⟩ := hc
  obtain rfl : B = 3+4*b := by linear_combination hb
  let B : Z₂ := 3+4*b
  let C : Z₂ := 4*c
  let D := B^3+108*c^2
  let E := short (B:Q₂) (C:Q₂)
  have du : IsUnit D := by
    apply unit_residue
    simp [D,B,map_ofNat,show (4:ZMod 2)=0 by decide,show (108:ZMod 2)=0 by decide,
      show (3:ZMod 2)=1 by decide]
  have dn : (D:Q₂) ≠ 0 := PadicInt.coe_ne_zero.mpr du.ne_zero
  have disc : E.Δ = -64*(D:Q₂) := by
    rw [(short_invariants ..).1]; dsimp [D,C]; norm_num [show ((108:Z₂):Q₂)=108 from rfl,show ((4:Z₂):Q₂)=4 from rfl]; ring
  let ell : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (disc.trans_ne (mul_ne_zero (by norm_num) dn))⟩
  refine ⟨ell,?_⟩
  have ev : E.j-1728 = 2^4*(C:Q₂)^2*(-729)/(D:Q₂) := by
    rw [j_eq,disc,(short_invariants ..).2]; field_simp
    dsimp [D,C]; norm_num [show ((108:Z₂):Q₂)=108 from rfl,show ((4:Z₂):Q₂)=4 from rfl]; ring
  let v := Padic.addValuation (p:=2)
  have vd : v (D:Q₂) = 0 := by simp [v,Padic.addValuation.apply dn,val_unit du]
  have vodd : v (-729:Q₂) = 0 := by
    have u : IsUnit (-729:Z₂) := unit_residue (by norm_num [map_ofNat]; decide)
    change v ((-729:Z₂):Q₂) = 0
    simp only [v,Padic.addValuation.apply (PadicInt.coe_ne_zero.mpr u.ne_zero),
      PadicInt.valuation_coe,val_unit u, Nat.cast_zero,WithTop.coe_zero]
  have vtwo : v 2 = 1 := by
    change Padic.addValuation ((2:ℕ):Q₂) = _
    rw [Padic.addValuation.apply (by norm_num), Padic.valuation_p]
    rfl
  change v (E.j-1728) = 2 • v (C:Q₂) + 4 ∧ 8 ≤ v (E.j-1728)
  have hcval : 2 ≤ v (C:Q₂) := by
    have hh : v (c:Q₂) ≥ 0 := by
      rcases eq_or_ne c 0 with rfl|hn
      · simp [v]
      rw [show v (c:Q₂) = (c.valuation:WithTop ℤ) by simp [v,Padic.addValuation.apply (PadicInt.coe_ne_zero.mpr hn)]]
      exact_mod_cast Nat.zero_le _
    rw [show (C:Q₂) = 2^2*(c:Q₂) by change (4:Q₂)*_ = _; ring,v.map_mul,v.map_pow,vtwo]
    simpa [add_comm] using add_le_add_left hh (2:WithTop ℤ)
  rw [ev,div_eq_mul_inv,v.map_mul,v.map_mul,v.map_mul,v.map_pow,v.map_pow,vtwo,vodd,
    show v (D:Q₂)⁻¹ = 0 by simp [v,Padic.addValuation.apply (inv_ne_zero dn),Padic.valuation_inv, val_unit du]]
  constructor
  · simp only [nsmul_one, Nat.cast_ofNat,add_zero,add_comm (4:WithTop ℤ)]
  · calc
      8 = 4 • (1:WithTop ℤ) + 2 • (2:WithTop ℤ) + 0 + 0 := by decide
      _ ≤ _ := by gcongr


theorem even_root (B C : Z₂) (hb : (4:Z₂) ∣ B-3) (hc : (4:Z₂) ∣ C) :
    ∃! a : Z₂, (4:Z₂) ∣ a ∧ a^3+B*a+C=0 := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,rfl⟩ := hc
  have bu : IsUnit B := by
    apply unit_residue
    rw [show B=3+4*b by linear_combination hb]
    simp [map_ofNat,show (4:ZMod 2)=0 by decide,show (3:ZMod 2)=1 by decide]
  let P : Z₂[X] := X^3+Polynomial.C B*X+Polynomial.C (4*c)
  have hp (a : Z₂) : P.aeval a = a^3+B*a+4*c := by simp [P]
  have hder : P.derivative.aeval (0:Z₂) = B := by simp [P]
  have norm4 : ‖(4:Z₂)‖ < 1 := by
    rw [show (4:Z₂)=2^2 by norm_num,norm_pow,show ‖(2:Z₂)‖=(2:ℝ)⁻¹ from PadicInt.norm_p]
    norm_num
  have small (k : Z₂) : ‖4*k‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one k)).trans_lt norm4
  obtain ⟨a,ha,ha',_,uniq⟩ := hensels_lemma (F:=P) (a:=(0:Z₂)) (by
    simpa [hp,hder,PadicInt.isUnit_iff.mp bu] using small c)
  simp only [sub_zero,hder,PadicInt.isUnit_iff.mp bu] at ha' uniq
  have zres : PadicInt.toZMod a = 0 := by
    change a ∈ RingHom.ker PadicInt.toZMod
    rw [PadicInt.ker_toZMod]
    exact PadicInt.not_isUnit_iff.mpr ha'
  have au : IsUnit (a^2+B) := by
    apply unit_residue
    simpa [zres] using (bu.map (PadicInt.toZMod (p:=2))).ne_zero
  have da : (4:Z₂) ∣ a := by
    obtain ⟨w,hw⟩ := isUnit_iff_dvd_one.mp au
    refine ⟨-c*w,?_⟩
    linear_combination w*(hp a).symm + w*ha + a*hw
  refine ⟨a,⟨da,(hp a).symm.trans ha⟩,?_⟩
  rintro z ⟨⟨k,rfl⟩,e⟩
  exact uniq _ ((hp _).trans e) (small k)

end Wave16.M93.Stratum

end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Wave16.M93.Stratum
open WeierstrassCurve SzpiroConjecture.Corollaries.ConductorCount

private theorem dvd_val (x : Z₂) (nx : x≠0) (n : ℕ) :
    (2:Z₂)^n∣x ↔ n≤x.valuation :=
  Ideal.mem_span_singleton.symm.trans (PadicInt.mem_span_pow_iff_le_valuation x nx n)

private theorem pow_res (n : ℕ) (x : Z₂) : (2:Z₂)^n∣x ↔ PadicInt.toZModPow n x=0 := by
  change (((2:ℕ):Z₂)^n∣x) ↔ _
  rw [←Ideal.mem_span_singleton,←PadicInt.ker_toZModPow,RingHom.mem_ker]

private theorem orbit_values (B C : Z₂) (hb : (4:Z₂)∣B-3) (hc : (4:Z₂)∣C)
    (W : WeierstrassCurve Z₂) (model : IsModelOf W ((short B C).baseChange Q₂)) :
    W.Δ≠0 ∧ W.c₄≠0 ∧ ∃ k : ℕ,W.Δ.valuation=6+12*k ∧ W.c₄.valuation=4+4*k := by
  obtain ⟨A,hA⟩ := model
  let E := short B C
  have vd := (tate_and_ogg B C hb hc).2.1
  have dn : E.Δ ≠0 := by intro h;change E.Δ.valuation=6 at vd;rw [h,PadicInt.valuation_zero] at vd;contradiction
  have bu : IsUnit (-3*B) := by
    obtain ⟨t,ht⟩ := hb
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [← PadicInt.ker_toZMod,RingHom.mem_ker,show B=3+4*t by linear_combination ht]
    simp [map_ofNat,show (4:ZMod 2)=0 by decide,show (3:ZMod 2)=1 by decide]
  have ce : E.c₄=(2:Z₂)^4*(-3*B) := by rw [(short_invariants ..).2];ring
  have cn : E.c₄ ≠0 := ce.trans_ne (mul_ne_zero (by norm_num) bu.ne_zero)
  have cv : E.c₄.valuation=4 := by
    rw [ce,show (2:Z₂)=((2:ℕ):Z₂) from rfl,PadicInt.valuation_p_pow_mul _ _ bu.ne_zero]
    have e := congrArg PadicInt.valuation bu.unit.val_inv
    change ((bu.unit:Z₂)*(↑(bu.unit⁻¹):Z₂)).valuation=(1:Z₂).valuation at e
    rw [PadicInt.valuation_mul bu.unit.ne_zero bu.unit⁻¹.ne_zero,bu.unit_spec,PadicInt.valuation_one] at e
    omega
  have idD : (W.Δ:Q₂)=((A.u:Q₂)⁻¹)^12*(E.Δ:Q₂) := by
    have h := (congrArg WeierstrassCurve.Δ hA).symm
    simp only [baseChange,map_Δ,variableChange_Δ,Units.val_inv_eq_inv_val] at h; exact h
  have idC : (W.c₄:Q₂)=((A.u:Q₂)⁻¹)^4*(E.c₄:Q₂) := by
    have h := (congrArg WeierstrassCurve.c₄ hA).symm
    simp only [baseChange,map_c₄,variableChange_c₄,Units.val_inv_eq_inv_val] at h; exact h
  have un := inv_ne_zero A.u.ne_zero
  have wd := PadicInt.coe_ne_zero.mp (idD.trans_ne (mul_ne_zero (pow_ne_zero _ un) (PadicInt.coe_ne_zero.mpr dn)))
  have wc := PadicInt.coe_ne_zero.mp (idC.trans_ne (mul_ne_zero (pow_ne_zero _ un) (PadicInt.coe_ne_zero.mpr cn)))
  have D := congrArg Padic.valuation idD
  have V := congrArg Padic.valuation idC
  change E.Δ.valuation=6 at vd
  rw [Padic.valuation_mul (pow_ne_zero _ un) (PadicInt.coe_ne_zero.mpr dn),Padic.valuation_pow,PadicInt.valuation_coe,PadicInt.valuation_coe,vd] at D
  rw [Padic.valuation_mul (pow_ne_zero _ un) (PadicInt.coe_ne_zero.mpr cn),Padic.valuation_pow,PadicInt.valuation_coe,PadicInt.valuation_coe,cv] at V
  exact ⟨wd,wc,((A.u:Q₂)⁻¹).valuation.toNat,by omega,by omega⟩

private theorem weak_star {W : WeierstrassCurve Z₂} {i j k l m : ℕ}
    (h : HasCoefficientOrders W i j k l m) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 2 ≤ k) (hl : 2 ≤ l) (hm : 3 ≤ m) :
    (2:Z₂)^7∣W.Δ := by
  obtain ⟨⟨a,ea⟩,⟨b,eb⟩,⟨c,ec⟩,⟨d,ed⟩,⟨e,ee⟩⟩ :
      (2:Z₂)^1∣W.a₁ ∧ (2:Z₂)^1∣W.a₂ ∧ (2:Z₂)^2∣W.a₃ ∧ (2:Z₂)^2∣W.a₄ ∧ (2:Z₂)^3∣W.a₆ :=
    ⟨(pow_dvd_pow _ hi).trans h.1,(pow_dvd_pow _ hj).trans h.2.1,(pow_dvd_pow _ hk).trans h.2.2.1,
      (pow_dvd_pow _ hl).trans h.2.2.2.1,(pow_dvd_pow _ hm).trans h.2.2.2.2⟩
  let b2 := a^2+2*b
  let b4 := d+a*c
  let b6 := c^2+2*e
  let b8 := 2*a^2*e+4*b*e-2*a*c*d+2*b*c^2-d^2
  have h2 : W.b₂=4*b2 := by simp [b₂,ea,eb,b2];ring
  have h4 : W.b₄=8*b4 := by simp [b₄,ea,ec,ed,b4];ring
  have h6 : W.b₆=16*b6 := by simp [b₆,ec,ee,b6];ring
  have h8 : W.b₈=16*b8 := by simp [b₈,ea,eb,ec,ed,ee,b8];ring
  exact ⟨-2*b2^2*b8-32*b4^3-54*b6^2+36*b2*b4*b6,by rw [Δ,h2,h4,h6,h8];ring⟩

private theorem exclude_IV {W : WeierstrassCurve Z₂} (h : IsTateForm W .typeIV) :
    ¬ (2:Z₂)^5∣W.Δ := by
  obtain ⟨cusp,_,⟨b,hb⟩,hn⟩ := h
  obtain ⟨a,ha⟩ := cusp.1
  obtain ⟨d,hd⟩ := cusp.2.1
  obtain ⟨q,hq⟩ := cusp.2.2.2
  have even : (2:Z₂)∣W.a₁ := by
    have H := congrArg (PadicInt.toZMod (p:=2)) hq
    simp only [b₂,map_add,map_mul,map_pow,map_ofNat] at H
    apply Ideal.mem_span_singleton.mp
    change W.a₁∈Ideal.span {((2:ℕ):Z₂)}
    rw [←PadicInt.maximalIdeal_eq_span_p,←PadicInt.ker_toZMod,RingHom.mem_ker]
    rw [map_natCast] at H
    change (PadicInt.toZMod W.a₁)^2+4*PadicInt.toZMod W.a₂=2*PadicInt.toZMod q at H
    simp only [show (4:ZMod 2)=0 by decide,show (2:ZMod 2)=0 by decide,zero_mul,add_zero] at H
    exact (sq_eq_zero_iff).mp H
  obtain ⟨a1,e1⟩ := even
  let x := a1^2+W.a₂
  let y := d+a1*a
  let z := a^2+W.a₆
  have h2 : W.b₂=4*x := by rw [b₂,e1];dsimp [x];ring
  have h4 : W.b₄=4*y := by rw [b₄,e1,ha,hd];dsimp [y];ring
  have h6 : W.b₆=4*z := by rw [b₆,ha];dsimp [z];ring
  rintro ⟨v,hv⟩
  have eq : z^2 = 2*(-4*x^2*b-16*y^3+18*x*y*z-v-13*z^2) := by rw [Δ,h2,h4,h6,hb] at hv;apply mul_left_cancel₀ (by norm_num : (16:Z₂)≠0);linear_combination -hv
  have ez : (2:Z₂)∣z := by
    apply Ideal.mem_span_singleton.mp
    change z∈Ideal.span {((2:ℕ):Z₂)}
    rw [←PadicInt.maximalIdeal_eq_span_p,←PadicInt.ker_toZMod,RingHom.mem_ker]
    have E := congrArg (PadicInt.toZMod (p:=2)) eq
    simp only [map_pow,map_mul,map_ofNat,show (2:ZMod 2)=0 by decide,zero_mul] at E
    exact sq_eq_zero_iff.mp E
  obtain ⟨u,eu⟩ := ez
  exact hn ⟨u,by rw [h6,eu];ring⟩

private theorem large_star_c4 {W : WeierstrassCurve Z₂} {n : ℕ} (h : HasStarOrders W n) (big : 10≤n) :
    ¬ (2:Z₂)^8∣W.c₄ := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,_⟩ := h.1
  obtain ⟨c',ec⟩ : (2:Z₂)^5∣W.a₃ := (pow_dvd_pow _ (by omega : 5≤(n+4)/2)).trans ⟨c,hc⟩
  obtain ⟨d',ed⟩ : (2:Z₂)^5∣W.a₄ := (pow_dvd_pow _ (by omega : 5≤(n+5)/2)).trans ⟨d,hd⟩
  rintro ⟨v,hv⟩
  let z := a^2+2*b
  have eq : z^2=16*(v+6*(d'+a*c')) := by rw [c₄,b₂,b₄,ha,hb,ec,ed] at hv;dsimp [z];apply mul_left_cancel₀ (by norm_num : (16:Z₂)≠0);linear_combination hv
  have z4 : (2:Z₂)^2∣z := by
    rcases eq_or_ne z 0 with zz|nz
    · rw [zz];exact dvd_zero _
    have E := (dvd_val _ (pow_ne_zero 2 nz) 4).mp ⟨_,eq⟩
    rw [PadicInt.valuation_pow] at E
    exact (dvd_val _ nz 2).mpr (by omega)
  have zz := (pow_res 2 z).mp z4
  simp only [z,map_pow,map_add,map_mul,map_ofNat] at zz
  apply h.2
  apply (pow_res 2 _).mpr
  rw [hb,pow_one,map_mul,map_natCast]
  change 2*PadicInt.toZModPow 2 b=0
  have calc4 (x y : ZMod 4) (e : x^2+2*y=0) : 2*y=0 := by decide +revert
  exact calc4 _ _ zz

theorem conductor_five (B C : Z₂) (hb : (4:Z₂)∣B-3) (hc : (4:Z₂)∣C) :
    conductorExponent ((short B C).baseChange Q₂)=5 := by
  have mem := (tate_and_ogg B C hb hc).2.2
  apply le_antisymm (Nat.sInf_le mem) (le_csInf ⟨5,mem⟩ ?_)
  rintro f ⟨W,t,model,form,eq⟩
  obtain ⟨nd,nc,k,vd,v4⟩ := orbit_values B C hb hc W model
  have large (h : (2:Z₂)^7∣W.Δ) : 18≤W.Δ.valuation := by have := (dvd_val _ nd 7).mp h;omega
  cases t with
  | typeI n =>
    obtain ⟨_,_,h⟩ := form
    rcases h with rfl|no
    · simp [KodairaSymbol.componentCount] at eq;omega
    · exfalso;apply no;simpa using (dvd_val _ nc 1).mpr (by omega)
  | typeII => simp [KodairaSymbol.componentCount] at eq;omega
  | typeIII => simp [KodairaSymbol.componentCount] at eq;omega
  | typeIV => exact False.elim (exclude_IV form ((dvd_val _ nd 5).mpr (by omega)))
  | typeIStar n =>
    cases n with
    | zero =>
      have := large (weak_star form.1 (by decide) (by decide) (by decide) (by decide) (by decide))
      simp [KodairaSymbol.componentCount] at eq;omega
    | succ n =>
      have h := form.1
      have hi := large (weak_star h.1 (by decide) (by decide) (by omega) (by omega) (by omega))
      by_cases big : 10≤n+1
      · exact False.elim (large_star_c4 h big ((dvd_val _ nc 8).mpr (by omega)))
      · simp [KodairaSymbol.componentCount] at eq;omega
  | typeIVStar | typeIIIStar | typeIIStar =>
    have := large (weak_star form.1 (by decide) (by decide) (by decide) (by decide) (by decide))
    simp [KodairaSymbol.componentCount] at eq;omega


/-- The residue calculation after completing the square. The discriminant divided
by sixteen has residue four, and the Tate b₈ test excludes zero modulo eight. -/
private theorem short_residues :
    ∀ r b t d : ZMod 8,
      let c := t^2+4*d
      let a := -3*r
      let D := a^2*(2*b)^2-4*(2*b)^3-4*a^3*c+18*a*(2*b)*c-27*c^2
      D=4 → 4*(a*c-b^2)≠0 →
      2*((2*b-3*r^2)-3)=0 ∧ 2*(c+2*b*r-2*r^3)=0 := by decide

/-- A displayed type III model with minimal discriminant order six has a short
representative in the mod-four disc by an integral change of scale one. -/
theorem short_normal_form (W : WeierstrassCurve Z₂) (tate : IsTateForm W .typeIII)
    (ord : W.Δ.valuation=6) :
    ∃ (B C : Z₂) (T : VariableChange Z₂), T.u=1 ∧ T • W=short B C ∧
      (4:Z₂)∣B-3 ∧ (4:Z₂)∣C := by
  obtain ⟨cusp,h6,h8⟩ := tate
  have d1 : (2:Z₂)∣W.a₁ := by
    obtain ⟨m,hm⟩ := cusp.2.2.2
    have e : (2:Z₂)∣W.a₁^2 := ⟨m-2*W.a₂,by dsimp [b₂] at hm;linear_combination hm⟩
    have P : Prime (2:Z₂) := PadicInt.prime_p
    exact P.dvd_of_dvd_pow e
  obtain ⟨s,hs⟩ := d1
  obtain ⟨t,ht⟩ := cusp.1
  obtain ⟨n,hn⟩ := cusp.2.1
  obtain ⟨d,hd⟩ := h6
  let a := W.a₂+s^2
  let b := n+s*t
  let c := t^2+4*d
  have unit3 : IsUnit (3:Z₂) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [←PadicInt.ker_toZMod,RingHom.mem_ker,map_ofNat]
    decide
  obtain ⟨r,er⟩ := (unit3.dvd : (3:Z₂)∣ -a)
  have ar : a= -3*r := by linear_combination -er
  let B := 2*b-3*r^2
  let C₀ := c+2*b*r-2*r^3
  let T : VariableChange Z₂ := ⟨1,r,-s,-(t+r*s)⟩
  have tr : T • W=short B C₀ := by
    have ae : W.a₂= -3*r-s^2 := by dsimp [a] at ar;linear_combination ar
    ext <;> simp [T,short,variableChange_def,hs,ht,hn,hd,ae,B,C₀,b,c] <;> ring
  have disc : W.Δ=16*(a^2*(2*b)^2-4*(2*b)^3-4*a^3*c+18*a*(2*b)*c-27*c^2) := by
    simp [Δ,b₂,b₄,b₆,b₈,a,b,c,hs,ht,hn,hd];ring
  have be : W.b₈=4*(a*c-b^2) := by simp [b₈,a,b,c,hs,ht,hn,hd];ring
  let D := a^2*(2*b)^2-4*(2*b)^3-4*a^3*c+18*a*(2*b)*c-27*c^2
  have wd : W.Δ≠0 := by intro z;rw [z,PadicInt.valuation_zero] at ord;contradiction
  obtain ⟨k,hk⟩ := (dvd_val W.Δ wd 6).mpr ord.ge
  have dk : D=4*k := by apply mul_left_cancel₀ (by norm_num : (16:Z₂)≠0);linear_combination hk-disc
  have not8 : ¬(2:Z₂)^3∣D := by
    rintro ⟨e,he⟩
    have H : (2:Z₂)^7∣W.Δ := ⟨e,by rw [disc];change 16*D=2^7*e;rw [he];ring⟩
    have := (dvd_val W.Δ wd 7).mp H;omega
  let ρ : Z₂ →+* ZMod 8 := PadicInt.toZModPow 3
  have rz : ρ D≠0 := fun z => not8 ((pow_res 3 D).mpr z)
  have D4 : ρ D=4 := by
    rw [dk,map_mul,map_ofNat] at rz ⊢
    exact (show ∀ k : ZMod 8,4*k≠0 → 4*k=4 by decide) _ rz
  have b8 : ρ (4*(a*c-b^2))≠0 := fun z => h8 ((pow_res 3 _).mpr (be ▸ z))
  have ends := short_residues (ρ r) (ρ b) (ρ t) (ρ d)
  simp only [D,ar,c,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat] at D4 b8
  obtain ⟨eB,eC⟩ := ends D4 b8
  have lift (x : Z₂) (h : ρ (2*x)=0) : (4:Z₂)∣x := by
    obtain ⟨v,hv⟩ := (pow_res 3 _).mpr h
    exact ⟨v,mul_left_cancel₀ (by norm_num : (2:Z₂)≠0) (by linear_combination hv)⟩
  refine ⟨B,C₀,T,rfl,tr,lift _ ?_,lift _ ?_⟩
  · simpa only [B,map_sub,map_mul,map_pow,map_ofNat] using eB
  · simpa only [C₀,c,map_sub,map_add,map_mul,map_pow,map_ofNat] using eC

/-- Ogg's exponent and its wild part after the tame contribution two for type III. -/
theorem conductor_and_wild (B C : Z₂) (hb : (4:Z₂)∣B-3) (hc : (4:Z₂)∣C) :
    let f := conductorExponent ((short B C).baseChange Q₂)
    f=5 ∧ f-2=3 := by
  rw [conductor_five B C hb hc]
  decide

end Wave16.M93.Stratum

end
end

/-! ## The number field and its complete dyadic counterpart -/

section
open scoped Polynomial IntermediateField NNReal
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Wave16.M93.Quartic
open ValuedChart

def rootInClosure : PadicAlgCl 2 := (IsAlgClosed.exists_pow_nat_eq (2:PadicAlgCl 2) (by decide : 0 < 4)).choose
private theorem root_power : rootInClosure^4=2 := (IsAlgClosed.exists_pow_nat_eq (2:PadicAlgCl 2) (by decide : 0 < 4)).choose_spec
abbrev Field₄ := ↥ℚ⟮rootInClosure⟯
def τ : Field₄ := ⟨rootInClosure,IntermediateField.mem_adjoin_simple_self ℚ rootInClosure⟩
theorem fourth_power : τ^4=2 := by
  apply Subtype.ext
  change rootInClosure^4 = (ℚ⟮rootInClosure⟯.val (2:Field₄))
  rw [map_ofNat]; exact root_power
private theorem integral_root : IsIntegral ℚ rootInClosure := by
  refine ⟨X^4-C 2,monic_X_pow_sub_C _ (by decide),?_⟩
  simp [root_power,map_ofNat]
instance : NumberField Field₄ := by
  have := IntermediateField.adjoin.finiteDimensional integral_root
  exact ⟨⟩

def place : AbsoluteValue Field₄ ℝ := NormedField.toAbsoluteValue Field₄

private abbrev clv := (Valued.v : Valuation (PadicAlgCl 2) ℝ≥0)

private theorem norm_rat (a : ℚ) (hn : a ≠ 0) :
    clv (a:PadicAlgCl 2) = (clv 2)^(padicValRat 2 a) := by
  apply NNReal.eq
  rw [NNReal.coe_zpow,PadicAlgCl.valuation_coe,PadicAlgCl.valuation_coe]
  have eq (r : ℚ) : ‖(r:PadicAlgCl 2)‖=‖(r:ℚ_[2])‖ := by
    rw [← PadicAlgCl.norm_extends 2 (r:ℚ_[2]),map_ratCast]
  rw [eq,show ‖(2:PadicAlgCl 2)‖=(2:ℝ)⁻¹ by
    simpa only [map_ofNat,Nat.cast_ofNat] using (PadicAlgCl.norm_extends 2 (2:ℚ_[2])).trans Padic.norm_p]
  rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hn),Padic.valuation_ratCast, inv_zpow']
  norm_num

private theorem in_simple {F L : Type} [Field F] [Field L] [Algebra F L] (x : L)
    (S : Subfield L) (constants : ∀ r : F, algebraMap F L r ∈ S) (hx : x ∈ S) :
    (F⟮x⟯).toSubfield ≤ S := by
  intro y hy
  obtain ⟨f,g,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F y).mp hy
  have mem (p : F[X]) : aeval x p ∈ S := by
    rw [aeval_eq_sum_range]; apply S.sum_mem; intro i _
    rw [Algebra.smul_def]; exact S.mul_mem (constants _) (S.pow_mem hx _)
  exact S.div_mem (mem _) (mem _)

private theorem quartic_grid {F : Type} [Field F] [Algebra F (PadicAlgCl 2)]
    (coeff : ∀ r : F, r≠0 → ∃ k : ℤ, clv (algebraMap F _ r)=(clv 2)^k)
    (a : F⟮rootInClosure⟯) (hn : a≠0) :
    ∃ k : ℤ, ‖(a:PadicAlgCl 2)‖ = ‖rootInClosure‖^k := by
  let q := clv rootInClosure
  have eq : q^4=clv 2 := by rw [← clv.map_pow,root_power]
  have qp : 0<q := clv.pos_iff.mpr (by intro z; have := root_power; rw [z] at this; norm_num at this)
  have ql : q<1 := by
    apply lt_of_not_ge; intro h
    have H := one_le_pow_of_one_le' h 4
    rw [eq,show clv 2=(2:ℝ≥0)⁻¹ from by simpa using PadicAlgCl.valuation_p 2] at H
    have R := NNReal.coe_le_coe.mpr H
    norm_num at R
  let S := (⊥ : IntermediateField F (PadicAlgCl 2)).toSubfield
  let D : Derivation F (PadicAlgCl 2) (PadicAlgCl 2) := 0
  have old : layer clv D 1 q 4 S := by
    intro x hx
    obtain ⟨r,rfl⟩ := (IntermediateField.mem_bot.mp hx)
    refine ⟨by simp [bounded,D],fun h => ?_⟩
    obtain ⟨k,hk⟩ := coeff r (fun z => h (by rw [z,map_zero]))
    exact ⟨k,by rw [hk,zpow_mul,show q^(4:ℤ)=clv 2 from eq]⟩
  let P : S[X] := X^4-C 2
  have new := adjoin_layer clv D 1 q qp ql S 4 4 1 1 old rootInClosure (by simp [bounded,D])
    (by simp [q]) P (monic_X_pow_sub_C _ (by decide)) natDegree_X_pow_sub_C (by decide)
    (by simp [P,root_power,map_ofNat]) (by intros; omega) (fun i u => ⟨4*u+i,by ring⟩)
  have mem : F⟮rootInClosure⟯.toSubfield ≤ (S⟮rootInClosure⟯).toSubfield := by
    apply in_simple (F:=F) rootInClosure (S⟮rootInClosure⟯).toSubfield _ (IntermediateField.mem_adjoin_simple_self S rootInClosure)
    intro r
    exact (S⟮rootInClosure⟯).algebraMap_mem (⟨algebraMap F _ r,(⊥ : IntermediateField F (PadicAlgCl 2)).algebraMap_mem r⟩ : S)
  obtain ⟨k,h⟩ := (new _ (mem a.property)).2 (Subtype.coe_ne_coe.mpr hn)
  refine ⟨k,?_⟩
  have hh := congrArg NNReal.toReal h
  simpa only [q,one_mul,NNReal.coe_zpow,PadicAlgCl.valuation_coe] using hh

theorem place_discrete (a : Field₄) (hn : a ≠ 0) :
    ∃ k : ℤ, place a=(place τ)^k := by
  exact quartic_grid (F:=ℚ) (fun r hn => ⟨padicValRat 2 r,by simpa using norm_rat r hn⟩) a hn

/-- The same uniformizer in the finite extension of the complete dyadic field. -/
abbrev LocalField₄ := ↥ℚ_[2]⟮rootInClosure⟯

def localRoot : LocalField₄ := ⟨rootInClosure,IntermediateField.mem_adjoin_simple_self _ _⟩
def localPlace : AbsoluteValue LocalField₄ ℝ := NormedField.toAbsoluteValue LocalField₄

theorem local_fourth_power : localRoot^4=2 := by
  apply Subtype.ext
  change rootInClosure^4 = (ℚ_[2]⟮rootInClosure⟯.val (2:LocalField₄))
  rw [map_ofNat]; exact root_power

theorem local_place_discrete (a : LocalField₄) (hn : a≠0) :
    ∃ k : ℤ, localPlace a=(localPlace localRoot)^k := by
  apply quartic_grid (F:=ℚ_[2]) _ a hn
  intro r hr
  refine ⟨r.valuation,NNReal.eq ?_⟩
  rw [NNReal.coe_zpow,PadicAlgCl.valuation_coe,PadicAlgCl.valuation_coe,PadicAlgCl.norm_extends]
  rw [Padic.norm_eq_zpow_neg_valuation hr]
  have h : ‖(2:PadicAlgCl 2)‖=(2:ℝ)⁻¹ := by
    simpa only [map_ofNat,Nat.cast_ofNat] using (PadicAlgCl.norm_extends 2 (2:ℚ_[2])).trans Padic.norm_p
  rw [h,inv_zpow']
  norm_num

theorem place_two : place 2 = (2:ℝ)⁻¹ := by
  change ‖(2:PadicAlgCl 2)‖=(2:ℝ)⁻¹
  simpa only [map_ofNat,Nat.cast_ofNat] using (PadicAlgCl.norm_extends 2 (2:ℚ_[2])).trans Padic.norm_p

end Wave16.M93.Quartic

end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Wave16.M93.Quartic
open ValuedChart Polynomial
open scoped Polynomial IntermediateField
variable {F L Γ : Type} [Field F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]

theorem chart_weights (w : Valuation L Γ) (D : Derivation F L L) (t x y : L) (g : Γ)
    (gp : 0<g) (gl : g<1) (v2 : w 2=g^16) (v3 : w 3=1) (ht : t^4=2)
    (curve : y^2=x^3-x) (vw : w (P t x)=g^32)
    (dt : D t=0) (dx : D x=2*y) (dy : D y=3*x^2-1) :
    w (d t x)=g^14 ∧ w (Y t x y)=g^23 ∧ w y=g^8 ∧
    w (D (d t x))=g^24 ∧ w (D (P t x))=g^54 ∧ w (D (Y t x y))=g^32 := by
  have lt {a b : ℕ} (h : a<b) : g^b<g^a := (pow_right_strictAnti₀ gp gl) h
  have vt : w t=g^4 := by
    apply (pow_left_inj₀ zero_le zero_le (by decide : 4 ≠ 0)).mp
    rw [← map_pow,ht,v2,← pow_mul]
  have v4 : w 4=g^32 := by rw [show (4:L)=2*2 by norm_num,map_mul,v2,← pow_add]
  have v12 : w 12=g^32 := by rw [show (12:L)=3*4 by norm_num,map_mul,v3,v4,one_mul]
  have vc : w (c t)=1 := by
    rw [c,w.map_add_eq_of_lt_left, map_one]
    rw [map_pow,vt,← pow_mul,map_one]
    exact (lt (a:=0) (b:=8) (by decide)).trans_eq (pow_zero g)
  have va : w (slope t)=1 := by
    rw [slope,w.map_add_eq_of_lt_left,vc]
    rw [vt,vc]; exact (lt (a:=0) (b:=4) (by decide)).trans_eq (pow_zero g)
  have v0 : w (d₀ t)=g^8 := by rw [d₀,map_mul,map_pow,vt,vc,mul_one,← pow_mul]
  have A : 3*d t x^2=P t x+2*t*d₀ t := by unfold P; ring
  have u0 : w (2*t*d₀ t)=g^28 := by rw [map_mul,map_mul,v2,vt,v0,← pow_add,← pow_add]
  have vd : w (d t x)=g^14 := by
    have h := congrArg w A
    rw [map_mul,v3,one_mul,map_pow,w.map_add_eq_of_lt_right (by rw [vw,u0]; exact lt (by decide)),u0] at h
    apply (pow_left_inj₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
    rwa [← pow_mul]
  have vad : w (slope t*d t x+d₀ t)=g^8 := by
    rw [w.map_add_eq_of_lt_right (by rw [map_mul,va,one_mul,vd,v0]; exact lt (by decide)),v0]
  have a0 : w (4*t*d₀ t)=g^44 := by rw [map_mul,map_mul,v4,vt,v0,← pow_add,← pow_add]
  have sub : w (P t x-4*t*d₀ t)=g^32 := by
    rw [sub_eq_add_neg,w.map_add_eq_of_lt_left (by rw [w.map_neg,vw,a0]; exact lt (by decide)),vw]
  have e1 : w (d t x*(P t x-4*t*d₀ t)/3)=g^46 := by rw [map_div₀,map_mul,v3,div_one,vd,sub,← pow_add]
  have e2 : w (2*c t*t*(d t x)^2)=g^48 := by
    rw [map_mul,map_mul,map_mul,map_pow,v2,vc,vt,vd,mul_one,← pow_add,← pow_mul,← pow_add]
  have vY : w (Y t x y)=g^23 := by
    apply quadratic_weight w _ _ _ _ (pow_pos gp 23) (quadratic t x y ht curve)
    · rw [map_mul,v2,vad,← pow_add]; exact lt (by decide)
    · rw [sub_eq_add_neg,w.map_add_eq_of_lt_left (by rw [w.map_neg,e1,e2]; exact lt (by decide)),e1,← pow_mul]
  have vy : w y=g^8 := by
    rw [show y=Y t x y+(slope t*d t x+d₀ t) by dsimp [Y]; ring,
      w.map_add_eq_of_lt_right (by rw [vY,vad]; exact lt (by decide)),vad]
  obtain ⟨dd,dp,dY⟩ := differentials D t x y ht dt dx dy
  have first : w (4*c t*t*d t x)=g^50 := by
    rw [map_mul,map_mul,map_mul,v4,vc,vt,vd,mul_one,← pow_add,← pow_add]
  have second : w (2*slope t*Y t x y)=g^39 := by rw [map_mul,map_mul,v2,va,vY,mul_one,← pow_add]
  have minor := w.map_add (4*c t*t*d t x) (2*slope t*Y t x y)
  rw [first,second] at minor
  refine ⟨vd,vY,vy,?_,?_,?_⟩
  · rw [dd,map_mul,v2,vy,← pow_add]
  · rw [dp,map_mul,map_mul,v12,vd,vy,← pow_add,← pow_add]
  · rw [dY,sub_sub,sub_eq_add_neg,w.map_add_eq_of_lt_left (by
      rw [w.map_neg,vw]; exact minor.trans_lt (max_lt (lt (by decide)) (lt (by decide)))),vw]

theorem chart_all_functions (w : Valuation L Γ) (D : Derivation F L L) (T : F) (t x y : L)
    (ht0 : algebraMap F L T=t) (g : Γ) (gp : 0<g) (gl : g<1)
    (v2 : w 2=g^16) (v3 : w 3=1) (ht : t^4=2) (curve : y^2=x^3-x)
    (vF : AbsoluteValue F ℝ) (na : IsNonarchimedean vF) (H : gaussAt w vF (P t x/4))
    (co : ∀ a : F, a≠0 → ∃ k : ℤ, w (algebraMap F L a)=g^(4*k))
    (dx : D x=2*y) (dy : D y=3*x^2-1) :
    ∀ f ∈ IntermediateField.adjoin F {x,y}, w (D f/f) ≤ g^9 := by
  let U := P t x/4
  let S := (F⟮U⟯).toSubfield
  have dt : D t=0 := ht0 ▸ D.map_algebraMap _
  have v4 : w 4=g^32 := by rw [show (4:L)=2^2 by norm_num,map_pow,v2,← pow_mul]
  have p4 : P t x=4*U := by dsimp [U]; ring
  have vw : w (P t x)=g^32 := by rw [p4,map_mul,gauss_unit w H,v4,mul_one]
  obtain ⟨vd,vY,_,dd,dp,dY⟩ := chart_weights w D t x y g gp gl v2 v3 ht curve vw dt dx dy
  have dU : w (D U)≤g^9 := by
    have four : D (4:L)=0 := D.map_natCast 4
    have e : D U=D (P t x)/4 := by
      simp [U,D.leibniz_div,smul_eq_mul,four]; ring
    rw [e,map_div₀,dp,v4,div_eq_mul_inv,← pow_sub₀ g gp.ne' (by decide : 32≤54)]
    exact (pow_right_strictAnti₀ gp gl).antitone (by decide)
  have base := gauss_layer w D (g^9) na H g gp.ne' 4 co dU
  have gd : bounded w D (g^9) (d t x) := by
    unfold bounded; rw [dd,vd,← pow_add]; exact (pow_right_strictAnti₀ gp gl).antitone (by decide)
  have gy : bounded w D (g^9) (Y t x y) := by unfold bounded; rw [dY,vY,← pow_add]
  have memC (a : F) : algebraMap F L a ∈ S := (F⟮U⟯).algebraMap_mem a
  have mt : t ∈ S := ht0 ▸ memC T
  have mc : c t ∈ S := S.add_mem S.one_mem (S.pow_mem mt _)
  have md : d₀ t ∈ S := S.mul_mem (S.pow_mem mt _) mc
  have ma : slope t ∈ S := S.add_mem mc mt
  have mP : P t x ∈ S := p4 ▸ S.mul_mem (natCast_mem S 4) (IntermediateField.mem_adjoin_simple_self F U)
  let t₁ := d t x
  let S₁ := (S⟮t₁⟯).toSubfield
  let b : S := ⟨(P t x+2*t*d₀ t)/3,S.div_mem (S.add_mem mP (S.mul_mem (S.mul_mem (natCast_mem S 2) mt) md)) (natCast_mem S 3)⟩
  have eq₁ : aeval t₁ (X^2-C b)=0 := by
    simp only [map_sub,map_pow,aeval_X,aeval_C]; change t₁^2-(P t x+2*t*d₀ t)/3=0
    dsimp [t₁,P]; ring
  have lay₁ := adjoin_layer w D (g^9) g gp gl S 2 4 2 14 base t₁ gd (by simpa using vd) (X^2-C b)
    (monic_X_pow_sub_C _ (by decide)) natDegree_X_pow_sub_C (by decide) eq₁
    (by intros; omega) (fun i u => ⟨2*u+7*i,by ring⟩)
  have up {z : L} (hz : z ∈ S) : z ∈ S₁ := (S⟮t₁⟯).algebraMap_mem ⟨z,hz⟩
  have m₁ : t₁ ∈ S₁ := IntermediateField.mem_adjoin_simple_self S t₁
  let aa : S₁ := ⟨2*(slope t*t₁+d₀ t), S₁.mul_mem (natCast_mem S₁ 2) (S₁.add_mem (S₁.mul_mem (up ma) m₁) (up md))⟩
  let bb : S₁ := ⟨t₁*(P t x-4*t*d₀ t)/3-2*c t*t*t₁^2, S₁.sub_mem
    (S₁.div_mem (S₁.mul_mem m₁ (up (S.sub_mem mP (S.mul_mem (S.mul_mem (natCast_mem S 4) mt) md)))) (natCast_mem S₁ 3))
    (S₁.mul_mem (up (S.mul_mem (S.mul_mem (natCast_mem S 2) mc) mt)) (S₁.pow_mem m₁ _))⟩
  let t₂ := Y t x y
  let S₂ := (S₁⟮t₂⟯).toSubfield
  let pol : S₁[X] := X^2+C aa*X-C bb
  have hm : pol.Monic := by dsimp [pol]; monicity!
  have deg : pol.natDegree=2 := by dsimp [pol]; compute_degree!
  have eq₂ : aeval t₂ pol=0 := by
    simp only [pol,map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C]
    exact sub_eq_zero.mpr (quadratic t x y ht curve)
  have lay₂ := adjoin_layer w D (g^9) g gp gl S₁ 2 2 1 23 lay₁ t₂ gy (by simpa using vY) pol hm deg (by decide)
    eq₂ (by intros; omega) (fun i u => ⟨2*u+23*i,by ring⟩)
  have up₂ {z : L} (hz : z ∈ S₁) : z ∈ S₂ := (S₁⟮t₂⟯).algebraMap_mem ⟨z,hz⟩
  let A : IntermediateField F L := { S₂ with algebraMap_mem' a := up₂ (up (memC a)) }
  have sub : IntermediateField.adjoin F {x,y} ≤ A := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hz|hz
    · subst z
      exact show x ∈ S₂ from (show x=t₁+c t by dsimp [t₁,d]; ring) ▸ up₂ (S₁.add_mem m₁ (up mc))
    have eqz : z=y := Set.mem_singleton_iff.mp hz
    subst z
    exact show y ∈ S₂ from (show y=t₂+(d₀ t+slope t*t₁) by dsimp [t₁,t₂,Y]; ring) ▸
        S₂.add_mem (IntermediateField.mem_adjoin_simple_self S₁ t₂) (up₂ (S₁.add_mem (up md) (S₁.mul_mem (up ma) m₁)))
  intro f hf
  rcases eq_or_ne f 0 with rfl|fn
  · simp
  rw [map_div₀,div_le_iff₀ (w.pos_iff.mpr fn)]
  exact (lay₂ f (sub hf)).1
end Wave16.M93.Quartic

end
end

/-! ## Laurent coefficients and intrinsic tensor powers -/

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Polynomial SharpMordellConjecture.Arithmetic KaehlerDifferential
open scoped Polynomial LaurentSeries IntermediateField TensorProduct
namespace Wave16.M93.Native
open ValuedChart
variable {F L : Type} [Field F] [Field L] [Algebra F L]

abbrev seriesD := SharpMordellP1.seriesDerivation

def ring (x y : F⸨X⸩) : Subalgebra F F⸨X⸩ := Algebra.adjoin F {x,y}
abbrev field (x y : F⸨X⸩) := IntermediateField.adjoin F {x,y}

theorem field_eq (x y : F⸨X⸩) :
    (field x y).toSubfield = Subfield.closure (ring x y : Set F⸨X⸩) := by
  apply le_antisymm
  · let S := Subfield.closure (ring x y : Set F⸨X⸩)
    let T : IntermediateField F F⸨X⸩ := { S with algebraMap_mem' a := Subfield.subset_closure ((ring x y).algebraMap_mem a) }
    exact show field x y ≤ T from IntermediateField.adjoin_le_iff.mpr
      (fun _ hu => Subfield.subset_closure (Algebra.subset_adjoin hu))
  · apply Subfield.closure_le.mpr
    exact show ring x y ≤ (field x y).toSubalgebra from Algebra.adjoin_le (IntermediateField.subset_adjoin ..)

def xFn (x y : F⸨X⸩) : field x y := ⟨x,IntermediateField.subset_adjoin F _ (by simp)⟩
def yFn (x y : F⸨X⸩) : field x y := ⟨y,IntermediateField.subset_adjoin F _ (by simp)⟩
def omega (x y : F⸨X⸩) : Ω[(field x y)⁄F] :=
  (2*yFn x y)⁻¹ • D F (field x y) (xFn x y)
def differential (x y : F⸨X⸩) := (seriesD F x)/(2*y)

/-- Scale the Laurent derivation with the coefficientwise action on its target. -/
def scaleD (a : F⸨X⸩) (D : Derivation F F⸨X⸩ F⸨X⸩) : Derivation F F⸨X⸩ F⸨X⸩ :=
  letI : SMulCommClass F F⸨X⸩ F⸨X⸩ := ⟨fun c u v => by
    change c • (u*v) = u*(c • v)
    rw [← HahnSeries.C_mul_eq_smul,← HahnSeries.C_mul_eq_smul]
    ring⟩
  a • D

abbrev logTest (x y : F⸨X⸩) (m n : ℕ) (v : AbsoluteValue F ℝ) :=
  SmoothCurve.IsLogarithmic ((n : field x y) • SmoothCurve.power F m (omega x y)) v

theorem integral_of_logarithmic (x y : F⸨X⸩) (m n : ℕ) (v : AbsoluteValue F ℝ)
    (h : SmoothCurve.IsLogarithmic ((n : field x y) • SmoothCurve.power F m (omega x y)) v) :
    MilnorWood.IsIntegralForm m (ring x y) ((n:F⸨X⸩)*differential x y^m) v := by
  rw [omega,SharpMordellP1.power_smul F m _ (D F _ (xFn x y))] at h
  have he (a b : field x y) (z : ⨂[field x y]^m Ω[(field x y)⁄F]) :
      a • b • z=(a*b) • z := by exact @smul_smul (↥(field x y)) _ inferInstance (PiTensorProduct.instModule.toMulAction) a b z
  rw [he] at h
  have H := RemainingDiscForms.logarithmic_to_integral (field x y).val (ring x y)
    (fun u => (field_eq x y) ▸ u.property) v _ (xFn x y) m h
  convert H using 1
  change (n:F⸨X⸩)*(seriesD F x / (2*y))^m = (n:F⸨X⸩)*((2*y)⁻¹)^m*(seriesD F x)^m
  rw [div_eq_mul_inv,mul_pow]
  ring

theorem scaled_gauss (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v) (z : L)
    (tr : Transcendental F z) (π : F) (np : π ≠ 0) (sm : v π < 1) (n : ℕ) (hn : 0<n) :
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w (algebraMap F L π)=g^n ∧ gaussAt w v z := by
  obtain ⟨B,H⟩ := gauss_exists v na z tr
  obtain ⟨O,eq⟩ := Wave16.M93.ValuedChart.extend_place B.valuation (algebraMap L (AlgebraicClosure L))
  let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
  have HH : gaussAt w v z := fun p q => (eq _ _).symm.trans (H p q)
  obtain ⟨ρ,hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L (AlgebraicClosure L) (algebraMap F L π)) hn
  have nz : ρ ≠ 0 := by
    rintro rfl; rw [zero_pow hn.ne'] at hρ
    exact (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr np) hρ.symm
  have eqpow : w (algebraMap F L π) = O.valuation ρ^n := by rw [← map_pow,hρ]; rfl
  have lt : w (algebraMap F L π)<1 := by
    by_contra! le
    have h := (gauss_constants w HH 1 π).mp (by simpa using le)
    rw [map_one] at h; exact sm.not_ge h
  exact ⟨O,O.valuation ρ,O.valuation.pos_iff.mpr nz,lt_of_not_ge (fun h => lt.not_ge (eqpow ▸ one_le_pow_of_one_le' h n)),eqpow,HH⟩

theorem negative_order_transcendental {x : F⸨X⸩} (hx : x.order < 0) : Transcendental F x := by
  intro alg
  have xn : x ≠ 0 := by rintro rfl; simp at hx
  apply RemainingDiscForms.not_integral_of_pos_order (s:=x⁻¹) _ alg.isIntegral.inv
  rw [RemainingDiscForms.ord_inv xn]
  omega

/-- The Laurent scalar action on coefficients agrees with multiplication by constants.
This version uses the module structure inferred for an abstract field extension. -/
def algebraD (D : Derivation F F⸨X⸩ F⸨X⸩) :
    letI : Module F F⸨X⸩ := (inferInstance : Algebra F F⸨X⸩).toModule
    Derivation F F⸨X⸩ F⸨X⸩ := by
  let f : F⸨X⸩ → F⸨X⸩ := D
  have scale (c : F) (x : F⸨X⸩) : f (algebraMap F F⸨X⸩ c*x)=algebraMap F F⸨X⸩ c*f x := by
    dsimp [f]; rw [D.leibniz,D.map_algebraMap,smul_zero,add_zero,smul_eq_mul]
  have add (x y) : f (x+y)=f x+f y := D.map_add ..
  have prod (x y) : f (x*y)=x*f y+y*f x := D.leibniz ..
  have one : f 1=0 := D.map_one_eq_zero
  letI : Module F F⸨X⸩ := (inferInstance : Algebra F F⸨X⸩).toModule
  letI : SMul F F⸨X⸩ := (inferInstance : Algebra F F⸨X⸩).toSMul
  exact { toFun := f
          map_add' := add
          map_smul' := scale
          leibniz' := prod
          map_one_eq_zero' := one }

theorem transcendental_of_deriv [CharZero F] (D : Derivation F L L) {u : L}
    (ne : D u ≠ 0) : Transcendental F u := by
  intro h
  have irr := minpoly.irreducible h.isIntegral
  have non := (PerfectField.separable_of_irreducible irr).aeval_derivative_ne_zero (minpoly.aeval F u)
  have eq := congrArg D (minpoly.aeval F u)
  rw [D.map_aeval,smul_eq_mul,map_zero] at eq
  exact (mul_ne_zero non ne) eq

theorem reject [CharZero F] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (x y : F⸨X⸩) (m n : ℕ) (v : AbsoluteValue F ℝ) (w : Valuation F⸨X⸩ Γ)
    (base : ∀ a : F, w (algebraMap F F⸨X⸩ a) ≤ 1 ↔ v a ≤ 1)
    (frame : differential x y ≠ 0) (s : Γ)
    (rates : ∀ f ∈ field x y, w ((scaleD (differential x y)⁻¹ (seriesD F)) f / f) ≤ s)
    (cut : s^m < w (n:F⸨X⸩)) :
    ¬ MilnorWood.IsIntegralForm m (ring x y) ((n:F⸨X⸩)*differential x y^m) v := by
  intro h
  obtain ⟨f,hf,hf'⟩ := h w.valuationSubring base
  rw [← map_pow] at hf'
  have le := (w.isEquiv_valuation_valuationSubring _ _).mpr hf'
  rw [map_mul,map_pow,map_pow] at le
  have hfield : f ∈ (field x y).toSubfield := by rwa [field_eq]
  have H := rates f hfield
  have eq : LaurentSeries.derivative F f/f =
      differential x y * ((scaleD (differential x y)⁻¹ (seriesD F)) f/f) := by
    change seriesD F f/f = differential x y * ((differential x y)⁻¹*seriesD F f/f)
    field_simp
  rw [eq,map_mul,mul_pow,mul_comm (w (n:F⸨X⸩))] at le
  exact cut.not_ge (((mul_le_mul_iff_right₀ (pow_pos (w.pos_iff.mpr frame) _)).mp le).trans (pow_le_pow_left' H _))

end Wave16.M93.Native

end
end

section
noncomputable section
set_option autoImplicit false
namespace Wave16.M93.Quartic
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]

theorem good_integral (w : Valuation K Γ) (dyadic : w 2<1)
    (u r l : K) (hu : u^2=2) (hr : 3*r^4-6*r^2-1=0) (hl : l^2=r^3-r) :
    let E := good u r l
    w E.a₁<1 ∧ w E.a₃=1 ∧ E.Δ=1 := by
  obtain ⟨_,hs,hrr⟩ := flex_data r l hr hl
  let s := (3*r^2-1)/(2*l)
  have u2 : w u^2=w 2 := by rw [←map_pow,hu]
  have u0 := (w.pos_iff.mpr (show u≠0 by rintro rfl; norm_num at hu))
  have v3 : w 3=1 := by
    rw [show (3:K)=1+2 by norm_num,w.map_add_eq_of_lt_left (by rwa [map_one]),map_one]
  have rr : w (r^2-1)=w 2 := by
    apply (pow_left_inj₀ zero_le zero_le (by decide : 2≠0)).mp
    rw [←map_pow,hrr,map_div₀,v3,div_one,←map_pow]; norm_num
  have r1 : w r=1 := by
    apply (pow_left_inj₀ zero_le zero_le (by decide : 2≠0)).mp
    rw [←map_pow,show r^2=1+(r^2-1) by ring,w.map_add_eq_of_lt_left (by rwa [rr,map_one]),map_one,one_pow]
  have l1 : w l=w u := by
    apply (pow_left_inj₀ zero_le zero_le (by decide : 2≠0)).mp
    rw [←map_pow,hl,show r^3-r=r*(r^2-1) by ring,map_mul,r1,one_mul,rr,u2]
  have s1 : w s=1 := by
    apply (pow_left_inj₀ zero_le zero_le (by decide : 2≠0)).mp
    dsimp [s]; rw [←map_pow,hs,map_mul,v3,r1,one_mul,one_pow]
  change w (2*s/u)<1 ∧ w (2*l/u^3)=1 ∧ _
  rw [map_div₀,map_div₀,map_mul,map_mul,s1,l1,mul_one,map_pow,←u2,pow_two,pow_succ]
  refine ⟨?_,?_ ,(good_model u r l hu hr hl).1⟩
  · rw [mul_div_cancel_right₀ _ u0.ne']; exact lt_of_not_ge (fun h => dyadic.not_ge
      (u2 ▸ one_le_pow_of_one_le' h 2))
  · field_simp
end Wave16.M93.Quartic

end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Wave16.M93.Stratum
open scoped LaurentSeries PowerSeries
variable {F : Type} [Field F] [CharZero F]

def radicand (B C : F) : PowerSeries F := PowerSeries.C B*PowerSeries.X^4 + PowerSeries.C C*PowerSeries.X^6
omit [CharZero F] in
private theorem subst_ok (B C : F) : PowerSeries.HasSubst (radicand B C) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [radicand])
def branch (B C : F) := PowerSeries.substAlgHom (R:=F) (subst_ok B C) (PowerSeries.binomialSeries F (1/2:ℚ))

theorem branch_square (B C : F) : branch B C^2=1+radicand B C := by
  have eq : PowerSeries.binomialSeries F (1/2:ℚ)^2=1+PowerSeries.X := by
    rw [pow_two,←PowerSeries.binomialSeries_add,show (1/2:ℚ)+1/2=((1:ℕ):ℚ) by norm_num,PowerSeries.binomialSeries_nat,pow_one]
  rw [branch,←map_pow,eq,map_add,map_one,PowerSeries.substAlgHom_X]

def chartX (F : Type) [Field F] : F⸨X⸩ := HahnSeries.single (-2) 1
def chartY (B C : F) : F⸨X⸩ := -(HahnSeries.single (-3) 1*(branch B C:F⸨X⸩))

theorem laurent_model (B C : F) :
    (chartY B C)^2=(chartX F)^3+algebraMap F F⸨X⸩ B*chartX F+algebraMap F F⸨X⸩ C ∧
    chartY B C≠0 ∧ Native.seriesD F (chartX F)≠0 := by
  have eq := congrArg (fun z : PowerSeries F => (z:F⸨X⸩)) (branch_square B C)
  simp only [PowerSeries.coe_pow,PowerSeries.coe_add,PowerSeries.coe_one,radicand,PowerSeries.coe_mul,
    PowerSeries.coe_C,PowerSeries.coe_X] at eq
  constructor
  · rw [chartY,neg_sq,mul_pow,eq,chartX,LaurentSeries.algebraMap_apply,LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply,HahnSeries.C_apply]
    simp only [HahnSeries.single_pow,one_pow,mul_add,mul_one,HahnSeries.single_mul_single,
      one_mul]; norm_num [add_assoc]
  have nG : branch B C≠0 := by
    intro h;have eq := congrArg PowerSeries.constantCoeff (branch_square B C)
    simp [h,radicand] at eq
  constructor
  · exact neg_ne_zero.mpr (mul_ne_zero (HahnSeries.single_ne_zero one_ne_zero) (fun e => nG (HahnSeries.ofPowerSeries_injective (e.trans (map_zero _).symm))))
  · intro zero
    have eq := congrArg (fun f : F⸨X⸩ => f.coeff (-3)) zero
    change (LaurentSeries.derivative F (chartX F)).coeff (-3)=0 at eq
    rw [RemainingDiscForms.D_coeff] at eq;norm_num [chartX,HahnSeries.coeff_single] at eq

end Wave16.M93.Stratum

end
end

/-! ## The quartic obstruction over both dyadic fields -/

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open scoped LaurentSeries IntermediateField Polynomial
open SharpMordellConjecture.Arithmetic Polynomial
namespace Wave16.M93.Quartic
open ValuedChart Native
variable {L : Type} [Field L] [CharZero L]

theorem place_nonarchimedean : IsNonarchimedean place :=
  fun a b => PadicAlgCl.isNonarchimedean 2 (a:PadicAlgCl 2) (b:PadicAlgCl 2)

theorem quartic_place_over {F : Type} [Field F] [CharZero F] (T : F) (v : AbsoluteValue F ℝ)
    (t4 : T^4=2) (v2 : v 2=(2:ℝ)⁻¹) (na : IsNonarchimedean v)
    (grid : ∀ a : F, a≠0 → ∃ k : ℤ, v a=(v T)^k) [Algebra F L]
    (D : Derivation F L L) (x y : L) (curve : y^2=x^3-x)
    (yn : y≠0) (dx : D x=2*y) (dy : D y=3*x^2-1) :
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^16 ∧ w (algebraMap F L T)=g^4 ∧
      (∀ a, w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      (∀ f ∈ IntermediateField.adjoin F {x,y}, w (D f/f) ≤ g^9) := by
  let t := algebraMap F L T
  have ht : t^4=2 := by rw [← map_ofNat (algebraMap F L) 2,← t4,map_pow]
  have dt : D t=0 := D.map_algebraMap _
  have ds := differentials D t x y ht dt dx dy
  have dn : d t x≠0 := fun e => (mul_ne_zero (by norm_num) yn) (ds.1.symm.trans (e ▸ D.map_zero))
  let U := P t x/4
  have d4 : D (4:L)=0 := D.map_natCast 4
  have ud : D U = 12*d t x*y/4 := by simp [U,D.leibniz_div,smul_eq_mul,d4,ds.2.1]; ring
  have tr := Native.transcendental_of_deriv D (u:=U) (ud.trans_ne (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) dn) yn) (by norm_num)))
  obtain ⟨O,g,gp,gl,v2,H⟩ := scaled_gauss v na U tr 2 (by norm_num)
    (by rw [v2]; norm_num) 16 (by decide)
  let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
  change w (algebraMap F L 2)=g^16 at v2
  rw [map_ofNat] at v2
  have vt : w t=g^4 := by
    apply (pow_left_inj₀ zero_le zero_le (by decide : 4≠0)).mp
    rw [← map_pow,ht,v2,← pow_mul]
  have v3 : w 3=1 := by
    rw [show (3:L)=1+2 by norm_num,w.map_add_eq_of_lt_left,map_one]
    rw [v2,map_one]; exact pow_lt_one₀ zero_le gl (by decide)
  have coeffs (a : F) (h : a≠0) : ∃ k : ℤ, w (algebraMap F L a)=g^(4*k) := by
    obtain ⟨k,hk⟩ := grid a h
    have e : v a=v (T^k) := by rw [map_zpow₀,hk]
    have b := (gauss_constants w H a (T^k)).mpr e.le
    have c := (gauss_constants w H (T^k) a).mpr e.ge
    refine ⟨k,(le_antisymm b c).trans ?_⟩
    rw [map_zpow₀,map_zpow₀,show w (algebraMap F L T)=g^4 from vt,zpow_mul]; rfl
  refine ⟨O,g,gp,gl,v2,vt,fun a => ?_,chart_all_functions w D T t x y rfl g gp gl v2 v3 ht curve
    v na H coeffs dx dy⟩
  simpa only [map_one] using gauss_constants w H a 1

theorem quartic_place [Algebra Field₄ L] (D : Derivation Field₄ L L) (x y : L) (curve : y^2=x^3-x)
    (yn : y≠0) (dx : D x=2*y) (dy : D y=3*x^2-1) :
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^16 ∧ w (algebraMap Field₄ L τ)=g^4 ∧
      (∀ a, w (algebraMap Field₄ L a)≤1 ↔ place a≤1) ∧
      (∀ f ∈ IntermediateField.adjoin Field₄ {x,y}, w (D f/f) ≤ g^9) :=
  quartic_place_over τ place fourth_power place_two place_nonarchimedean place_discrete D x y curve yn dx dy

open Wave10Certification.E0 in
theorem rational_log_rejection :
    ¬ logTest x y 4 8
      (Rat.AbsoluteValue.padic 2) := by
  intro h
  have hh := integral_of_logarithmic x y 4 8 (Rat.AbsoluteValue.padic 2) h
  apply rational_rejection
  intro V base
  obtain ⟨u,hu,le⟩ := hh V base
  refine ⟨u,Subfield.closure_mono (s:=((Native.ring x y):Set ℚ⸨X⸩)) (t:=(A:Set ℚ⸨X⸩)) ?_ hu,?_⟩
  · apply (show Native.ring x y ≤ A from ?_)
    apply Algebra.adjoin_le
    rintro b (rfl|mem)
    · exact ⟨Xc,by simp [embed,pointMap,Xc]⟩
    · obtain rfl : b=y := mem
      exact ⟨Yc,by simp [embed,pointMap,Yc]⟩
  · exact le

abbrev Series := Field₄⸨X⸩
local instance : CharZero Series := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=Field₄)).injective
def x₀ : Series := Wave10Certification.E0.window 2 2
def y₀ : Series := -Wave10Certification.E0.window 3 2

theorem catalan_equation : y₀^2=x₀^3-2*x₀ := by
  open Wave10Certification.E0 in
    have product (i j : ℕ) : (mon (-(i:ℤ)):Series)*window j (2:Field₄)=window (i+j) 2 := by
      simp only [window,mon,←mul_assoc,HahnSeries.single_mul_single]; simp [add_comm]
    have hs := window_square (2:Field₄)
    rw [map_ofNat] at hs
    have hm : (mon (-1):Series)^2=mon (-2) := by simp [mon,HahnSeries.single_pow]
    rw [y₀,show (-(window 3 (2:Field₄)))^2=(window 3 (2:Field₄))^2 by ring,← product 1 2,mul_pow]
    change (mon (-1):Series)^2*x₀^2=x₀^3-2*x₀
    rw [hm]
    change x₀^2=window 4 2+2 at hs
    have ee : x₀^2=mon (-2)*x₀+2 := hs.trans (congrArg (·+2) (product 2 2).symm)
    linear_combination -x₀*ee

variable {F : Type} [Field F] [CharZero F]
local instance instQuarticSeriesCharZero : CharZero F⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=F)).injective

theorem quartic_rejection_over (T : F) (v : AbsoluteValue F ℝ)
    (t4 : T^4=2) (v2 : v 2=(2:ℝ)⁻¹) (na : IsNonarchimedean v)
    (grid : ∀ a : F, a≠0 → ∃ k : ℤ, v a=(v T)^k)
    (x₀ y₀ : F⸨X⸩) (equation : y₀^2=x₀^3-2*x₀)
    (yn : y₀≠0) (deriv : seriesD F x₀≠0) :
    ¬ MilnorWood.IsIntegralForm 4 (Native.ring x₀ y₀) (8*differential x₀ y₀^4) v ∧
    ¬ logTest x₀ y₀ 4 8 v := by
  let t := algebraMap F F⸨X⸩ T
  have ht : t^4=2 := by rw [← map_ofNat (algebraMap F F⸨X⸩) 2,← t4,map_pow]
  have tn : t≠0 := fun h => by rw [h] at ht; norm_num at ht
  let f := differential x₀ y₀
  have fn : f≠0 := div_ne_zero deriv (mul_ne_zero (by norm_num) yn)
  let D₀ : Derivation F F⸨X⸩ F⸨X⸩ := scaleD f⁻¹ (seriesD F)
  have dx₀ : D₀ x₀=2*y₀ := by change f⁻¹*seriesD F x₀=_; dsimp [f,differential]; field_simp
  have d2 : D₀ (2:F⸨X⸩)=0 := D₀.map_natCast 2
  have dy₀ : D₀ y₀=3*x₀^2-2 := by
    have e := congrArg D₀ equation
    simp only [map_sub,D₀.leibniz_pow,D₀.leibniz,d2,smul_eq_mul,mul_zero,
      add_zero,dx₀] at e
    norm_num at e
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:F⸨X⸩)≠0) yn)
    linear_combination e
  let x := x₀/t^2
  let y := y₀/t^3
  let D : Derivation F F⸨X⸩ F⸨X⸩ := scaleD t⁻¹ D₀
  have oldx : t^2*x=x₀ := by dsimp [x]; field_simp
  have oldy : t^3*y=y₀ := by dsimp [y]; field_simp
  have curve := (rescale t x y ht).1.mp (by rw [oldx,oldy,equation])
  have dt (i : ℕ) : D₀ (t^i)=0 := by rw [D₀.leibniz_pow,D₀.map_algebraMap]; simp
  have dx : D x=2*y := by
    change t⁻¹*D₀ (x₀/t^2)=_
    rw [D₀.leibniz_div,dt,dx₀]; simp only [smul_eq_mul,mul_zero,sub_zero]
    dsimp [y]; field_simp
  have dy : D y=3*x^2-1 := by
    change t⁻¹*D₀ (y₀/t^3)=_
    rw [D₀.leibniz_div,dt,dy₀]; simp only [smul_eq_mul,mul_zero,sub_zero]
    dsimp only [x]; field_simp [tn]; linear_combination ht
  obtain ⟨O,g,gp,gl,v2,vt,base,rates⟩ := quartic_place_over T v t4 v2 na grid (L:=F⸨X⸩) (algebraD D) x y curve (div_ne_zero yn (pow_ne_zero _ tn)) dx dy
  let w := O.valuation.comap (algebraMap F⸨X⸩ (AlgebraicClosure F⸨X⸩))
  have inclusion : Native.field x₀ y₀ ≤ IntermediateField.adjoin F {x,y} := by
    let S := IntermediateField.adjoin F {x,y}
    have mt : t ∈ S := S.algebraMap_mem _
    apply IntermediateField.adjoin_le_iff.mpr
    rintro b (rfl|hb)
    · exact oldx ▸ S.mul_mem (S.pow_mem mt 2) (IntermediateField.subset_adjoin _ _ (by simp))
    · obtain rfl : b=y₀ := hb
      exact oldy ▸ S.mul_mem (S.pow_mem mt 3) (IntermediateField.subset_adjoin _ _ (by simp))
  have bound (u : F⸨X⸩) (hu : u ∈ Native.field x₀ y₀) : w (D₀ u/u) ≤ g^13 := by
    have eq : D₀ u/u=t*(D u/u) := by change _=t*(t⁻¹*D₀ u/u); field_simp
    rw [eq,map_mul]; change w t*_ ≤ _
    exact (mul_le_mul_right (rates _ (inclusion hu)) (w t)).trans_eq (by rw [vt,←pow_add])
  have cut : (g^13)^4<w (8:F⸨X⸩) := by
    rw [show (8:F⸨X⸩)=2^3 by norm_num,map_pow,v2,←pow_mul,←pow_mul]
    exact (pow_right_strictAnti₀ gp gl) (by decide)
  have neg := reject x₀ y₀ 4 8 v w base fn (g^13) bound cut
  exact ⟨neg,fun h => neg (integral_of_logarithmic x₀ y₀ 4 8 v h)⟩

theorem quartic_rejection :
    ¬ MilnorWood.IsIntegralForm 4 (Native.ring x₀ y₀) (8*differential x₀ y₀^4) place ∧
    ¬ logTest x₀ y₀ 4 8 place := by
  have yn : y₀≠0 := by
    have ho := (Wave10Certification.E0.window_initial 3 (2:Field₄)).1
    intro he; rw [y₀,neg_eq_zero] at he; rw [he] at ho; norm_num at ho
  have deriv : seriesD Field₄ x₀≠0 := by
    have ord := Wave10Certification.E0.window_initial 2 (2:Field₄)
    have hc : x₀.coeff (-2)=1 := by
      have H := ord.2
      rw [HahnSeries.leadingCoeff_eq,ord.1] at H
      exact H
    intro e
    have E := congrArg (fun u : Series => u.coeff (-3)) e
    change (LaurentSeries.derivative Field₄ x₀).coeff (-3)=0 at E
    rw [RemainingDiscForms.D_coeff] at E
    norm_num [hc] at E
  exact quartic_rejection_over τ place fourth_power place_two place_nonarchimedean place_discrete
    x₀ y₀ catalan_equation yn deriv

theorem complete_quartic_rejection :
    let x := Stratum.chartX LocalField₄
    let y := Stratum.chartY (-2:LocalField₄) 0
    ¬ MilnorWood.IsIntegralForm 4 (Native.ring x y) (8*differential x y^4) localPlace ∧
    ¬ logTest x y 4 8 localPlace := by
  obtain ⟨eq,yn,xn⟩ := Stratum.laurent_model (-2:LocalField₄) 0
  apply quartic_rejection_over localRoot localPlace local_fourth_power (show localPlace 2 = (2:ℝ)⁻¹ from place_two)
    (fun a b => PadicAlgCl.isNonarchimedean 2 (a:PadicAlgCl 2) (b:PadicAlgCl 2)) local_place_discrete _ _ _ yn xn
  simpa only [map_neg,map_ofNat,map_zero,add_zero,neg_mul,←sub_eq_add_neg] using eq

end Wave16.M93.Quartic

end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField LaurentSeries
open SharpMordellConjecture.Arithmetic
namespace Wave16.M93.Quartic

private theorem eisenstein_four {R : Type} [CommRing R] [IsDomain R] (p : R) (hp : Prime p) :
    Irreducible ((X:R[X])^4-C p) := by
  let I := Ideal.span {p}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hm := monic_X_pow_sub_C p (by decide : 4≠0)
  apply irreducible_of_eisenstein_criterion (P:=I) hI (hm.leadingCoeff ▸ hI.one_notMem) _ _ _ hm.isPrimitive
  · intro n hn
    rw [degree_X_pow_sub_C (by decide)] at hn
    have small : n<4 := by exact_mod_cast hn
    rw [coeff_sub,show (X^4:R[X]).coeff n=0 by simp [coeff_X_pow,ne_of_lt small],zero_sub]
    apply I.neg_mem
    rw [coeff_C];split
    · exact Ideal.subset_span (by simp)
    · exact I.zero_mem
  · rw [degree_X_pow_sub_C (by decide)];norm_num
  · rw [coeff_sub,coeff_X_pow,coeff_C_zero];norm_num
    dsimp only [I]
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    intro h
    obtain ⟨w,hw⟩ := h
    apply hp.not_isUnit
    apply isUnit_iff_dvd_one.mpr
    refine ⟨w,mul_left_cancel₀ hp.ne_zero ?_⟩
    linear_combination hw

private theorem degree_of_quartic {F : Type} [Field F] [Algebra F (PadicAlgCl 2)]
    (irr : Irreducible ((X:F[X])^4-C 2)) : Module.finrank F F⟮rootInClosure⟯=4 := by
  have mon := monic_X_pow_sub_C (2:F) (by decide : 4≠0)
  have zero : aeval rootInClosure ((X:F[X])^4-C 2)=0 := by simp [show rootInClosure^4=2 from congrArg (fun a : Field₄ => (a:PadicAlgCl 2)) fourth_power,map_ofNat]
  rw [IntermediateField.adjoin.finrank ⟨_,mon,zero⟩,←minpoly.eq_of_irreducible_of_monic irr zero mon,natDegree_X_pow_sub_C]

/-- Both chosen fields have degree four over their respective ground fields. -/
theorem quartic_degrees : Module.finrank ℚ Field₄=4 ∧ Module.finrank ℚ_[2] LocalField₄=4 := by
  constructor
  · apply degree_of_quartic
    have h := ((monic_X_pow_sub_C (2:ℤ) (by decide : 4≠0)).irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp
      (eisenstein_four 2 (Nat.prime_iff_prime_int.mp Nat.prime_two))
    simpa only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_ofNat,Polynomial.map_ofNat] using h
  · apply degree_of_quartic
    have h := ((monic_X_pow_sub_C (2:ℤ_[2]) (by decide : 4≠0)).irreducible_iff_irreducible_map_fraction_map (K:=ℚ_[2])).mp
      (eisenstein_four 2 (PadicInt.prime_p (p:=2)))
    simpa only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_ofNat,Polynomial.map_ofNat] using h

/-- The same short Laurent chart rejects before the finite good-reduction extension. -/
theorem quartic_standard_rejection :
    let x := Stratum.chartX Field₄
    let y := Stratum.chartY (-2:Field₄) 0
    ¬ MilnorWood.IsIntegralForm 4 (Native.ring x y) (8*Native.differential x y^4) place ∧
    ¬ Native.logTest x y 4 8 place := by
  obtain ⟨eq,yn,xn⟩ := Stratum.laurent_model (-2:Field₄) 0
  apply quartic_rejection_over τ place fourth_power place_two place_nonarchimedean place_discrete _ _ _ yn xn
  simpa only [map_neg,map_ofNat,map_zero,add_zero,neg_mul,←sub_eq_add_neg] using eq

end Wave16.M93.Quartic

end
end

/-! ## The octic lower bound on the type III disc -/

section
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace Wave16.M93.EvenChart
open Polynomial ValuedChart
open scoped Polynomial IntermediateField
variable {L Γ : Type} [Field L] [CharZero L] [LinearOrderedCommGroupWithZero Γ]

/-- After putting r=h/4 and U=4z/h², the second quadratic is linear in t.
The two parity charts have the same shape, including the factor 2 in the error. -/
def numerator {R : Type*} [CommRing R] (U p b k m r : R) : R :=
  9*U^2*r^4+2*((p*r+b)*U*r^2+k*r+m)
def denominator {R : Type*} [CommRing R] (U j b r : R) : R :=
  j*U*r^2+3*r+b

theorem uniformizer (w : Valuation L Γ) (g : Γ) (gp : 0<g) (gl : g<1)
    (v2 : w 2=g^8) (U p b k m j c e a r t : L)
    (vU : w U=1) (vp : w p≤1) (vb : w b≤1) (vk : w k≤1) (vm : w m≤1)
    (vj : w j≤1) (vc : w c=1) (ve : w e=1) (va : w a≤g^16)
    (rel : numerator U p b k m r + denominator U j c r*t=0)
    (quad : 3*t^2+a*t=2*e+4*r) :
    w r=g ∧ w t=g^4 ∧ w (denominator U j c r)=1 := by
  have lt {i j : ℕ} (h : i<j) : g^j<g^i := pow_right_strictAnti₀ gp gl h
  have g1 : g^8<1 := pow_lt_one₀ gp.le gl (by decide)
  have v3 : w 3=1 := by rw [show (3:L)=1+2 by norm_num,w.map_add_eq_of_lt_left (by rwa [map_one,v2]),map_one]
  have v4 : w 4=g^16 := by rw [show (4:L)=2^2 by norm_num,map_pow,v2,←pow_mul]
  have v9 : w 9=1 := by rw [show (9:L)=3^2 by norm_num,map_pow,v3,one_pow]
  let R := w r
  let E := (p*r+b)*U*r^2+k*r+m
  let N := numerator U p b k m r
  let B := denominator U j c r
  have lead : w (9*U^2*r^4)=R^4 := by rw [map_mul,map_mul,map_pow,map_pow,v9,vU]; simp [R]
  have nb : w N=w B*w t := by
    have H : numerator U p b k m r= -(denominator U j c r*t) := eq_neg_of_add_eq_zero_left rel
    rw [show N=_ from H,w.map_neg,map_mul]
  have est (M : Γ) (hM : 1≤M) (hr : R≤M) :
      w E ≤ M^3 ∧ w B ≤ M^2 := by
    have small : w (p*r+b)≤M := (w.map_add _ _).trans (max_le
      (by rw [map_mul]; exact (mul_le_mul' vp hr).trans_eq (one_mul _)) (vb.trans hM))
    have fst : w ((p*r+b)*U*r^2)≤M^3 := by
      rw [map_mul,map_mul,map_pow,vU,mul_one]
      exact (mul_le_mul' small (pow_le_pow_left' hr 2)).trans_eq (pow_succ' M 2).symm
    have mle (n : ℕ) (hn : 0<n) : M≤M^n := by
      simpa only [pow_one] using pow_le_pow_right' hM (show 1≤n by omega)
    have snd : w (k*r)≤M := by rw [map_mul]; exact (mul_le_mul' vk hr).trans_eq (one_mul _)
    refine ⟨(w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le fst (snd.trans (mle 3 (by decide))))) (vm.trans (hM.trans (mle 3 (by decide))))),?_⟩
    apply (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [map_mul,map_mul,vU,mul_one,map_pow]; exact (mul_le_mul' vj (pow_le_pow_left' hr 2)).trans_eq (one_mul _)
    · rw [map_mul,v3,one_mul]; exact hr.trans (mle 2 (by decide))
    · rw [vc]; exact hM.trans (mle 2 (by decide))
  have rl : R<1 := by
    by_contra! hr
    have powM {i j : ℕ} (h : i≤j) : R^i≤R^j := pow_le_pow_right' hr h
    have rpos := zero_lt_one.trans_le hr
    obtain ⟨ef,bd⟩ := est R hr le_rfl
    have err : w (2*E)<R^4 := by
      rw [map_mul,v2]; exact (mul_le_mul_right ef _).trans_lt ((mul_lt_of_lt_one_left (pow_pos rpos _) g1).trans_le (powM (by decide)))
    have nval : w N=R^4 := by
      change w (9*U^2*r^4+2*E)=_; rw [w.map_add_eq_of_lt_left (err.trans_eq lead.symm),lead]
    have rt : R^2 ≤ w t := by
      apply (mul_le_mul_iff_right₀ (pow_pos rpos 2)).mp
      calc
        R^2*R^2=R^4 := (pow_add R 2 2).symm
        _=w B*w t := nval.symm.trans nb
        _≤_ := mul_le_mul_left bd _
    have tpos : 0<w t := (pow_pos rpos _).trans_le rt
    have t1 : 1≤w t := (one_le_pow_of_one_le' hr 2).trans rt
    have al : w a<w t := va.trans_lt ((pow_lt_one₀ gp.le gl (by decide : 16≠0)).trans_le t1)
    have lhs : w (3*t^2+a*t)=w t^2 := by
      rw [w.map_add_eq_of_lt_left,map_mul,v3,one_mul,map_pow]
      rw [map_mul,map_mul,map_pow,v3,one_mul,pow_two]
      exact mul_lt_mul_of_pos_right al tpos
    have rhs := w.map_add (2*e) (4*r)
    rw [← quad,lhs,map_mul,map_mul,v2,v4,ve,mul_one] at rhs
    apply (lt_irrefl (w t^2)) (rhs.trans_lt (max_lt ?_ ?_))
    · exact g1.trans_le (one_le_pow_of_one_le' t1 2)
    · have rr : R≤R^2 := by simpa only [pow_one] using powM (by decide : 1≤2)
      have rle : R≤w t^2 := rr.trans (rt.trans (by simpa using pow_le_pow_right' t1 (by decide : 1≤2)))
      exact (mul_lt_of_lt_one_left rpos (pow_lt_one₀ gp.le gl (by decide))).trans_le rle
  have B1 : w B=1 := by
    change w ((j*U*r^2+3*r)+c)=1
    rw [w.map_add_eq_of_lt_right,vc]
    apply (w.map_add _ _).trans_lt
    rw [map_mul,map_mul,vU,mul_one,map_pow,map_mul,v3,one_mul,vc]
    exact max_lt ((mul_le_of_le_one_left zero_le vj).trans_lt (pow_lt_one₀ zero_le rl (by decide))) rl
  have vt : w t=g^4 := by
    have eq : t^2+(a/3)*t=(2*e+4*r)/3 := by field_simp; linear_combination quad
    apply quadratic_weight w _ _ _ _ (pow_pos gp 4) eq
    · rw [map_div₀,v3,div_one]; exact va.trans_lt (lt (by decide))
    · rw [map_div₀,v3,div_one,w.map_add_eq_of_lt_left,map_mul,v2,ve,mul_one,←pow_mul]
      rw [map_mul,map_mul,v4,v2,ve,mul_one]; exact (mul_le_of_le_one_right zero_le rl.le).trans_lt (lt (by decide))
  have ebd := (est 1 le_rfl rl.le).1
  have err : w (2*E)<g^4 := by rw [map_mul,v2]; exact (mul_le_of_le_one_right zero_le (by simpa using ebd)).trans_lt (lt (by decide))
  have nval : w N=g^4 := by rw [nb,B1,one_mul,vt]
  have h : 9*U^2*r^4=N-2*E := by dsimp [N,E,numerator]; ring
  have wr := congrArg w h
  rw [lead,sub_eq_add_neg,w.map_add_eq_of_lt_left (by rw [w.map_neg,nval]; exact err),nval] at wr
  exact ⟨(pow_left_inj₀ zero_le zero_le (by decide : 4≠0)).mp wr,vt,B1⟩

end Wave16.M93.EvenChart

end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Wave16.M93.EvenChart
open ValuedChart Polynomial
open scoped Polynomial IntermediateField
variable {F L Γ : Type} [Field F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]

/-- Eliminating t gives a true octic. Since r has value 1/8, its first eight
powers have pairwise distinct classes over the unweighted Gauss base. -/
theorem octic_layer (w : Valuation L Γ) (D : Derivation F L L) (g : Γ) (gp : 0<g) (gl : g<1)
    (S : Subfield L) (U p b k m j c e a : S) (r t : L)
    (un : U≠0) (vR : w r=g) (dR : bounded w D (g^7) r) (old : layer w D (g^7) g 8 S)
    (rel : numerator (U:L) p b k m r + denominator (U:L) j c r*t=0)
    (quad : 3*t^2+(a:L)*t=2*(e:L)+4*r) :
    layer w D (g^7) g 1 (S⟮r⟯).toSubfield := by
  let N : S[X] := numerator (C U) (C p) (C b) (C k) (C m) X
  let B : S[X] := denominator (C U) (C j) (C c) X
  let P : S[X] := C 3*N^2-C a*N*B-(C (2*e)+C 4*X)*B^2
  let lc : S := 3*(9*U^2)^2
  have lc0 : lc ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero _ un)))
  have coeff : P.coeff 8=lc := by
    dsimp [P,N,B,lc,numerator,denominator]
    compute_degree!
  have degree : P.natDegree=8 := by
    dsimp [P,N,B,numerator,denominator]
    compute_degree!
  have lead : P.leadingCoeff=lc := by rwa [leadingCoeff,degree]
  let pol := C (lc⁻¹)*P
  have mon : pol.Monic := by change pol.leadingCoeff=1; rw [leadingCoeff_mul,leadingCoeff_C,lead,inv_mul_cancel₀ lc0]
  have deg : pol.natDegree=8 := by rw [natDegree_mul (C_ne_zero.mpr (inv_ne_zero lc0)) (by intro h; simp [h] at degree),natDegree_C,zero_add,degree]
  have nr : aeval r N=numerator (U:L) p b k m r := by simp [N,numerator,map_ofNat]; rfl
  have br : aeval r B=denominator (U:L) j c r := by simp [B,denominator,map_ofNat]; rfl
  have eqp : aeval r P=0 := by
    simp only [P,map_sub,map_add,map_mul,map_pow,aeval_C,aeval_X,nr,br]
    change 3*_^2-(a:L)*_*_-(2*(e:L)+4*r)*_^2=0
    linear_combination (3*(numerator (U:L) p b k m r-denominator (U:L) j c r*t)-(a:L)*denominator (U:L) j c r)*rel+
      (denominator (U:L) j c r)^2*quad
  exact adjoin_layer w D (g^7) g gp gl S 8 8 1 1 old r dR (by simpa using vR)
    pol mon deg (by decide) (by simp [pol,eqp]) (by intros; omega) (fun i u => ⟨8*u+i,by ring⟩)

theorem lower_rates (w : Valuation L Γ) (D : Derivation F L L) (g : Γ) (gp : 0<g) (gl : g<1)
    (v2 : w 2=g^8) (e a t s H Z U r : L) (ve : w e=1) (va : w a≤g^16)
    (sign : e=1 ∨ e= -1) (vU : w U=1) (vR : w r=g) (vt : w t=g^4)
    (hH : H=h e t) (hZ : Z=z e t s) (hr : H=4*r) (hz : Z=4*U*r^2)
    (dh : D H=(6*t+2-2*e)*s)
    (dz : D Z= -2*H-6*a*t-2*(t+1)*Z) :
    w (D H)=g^24 ∧ w (D Z)=g^25 ∧ bounded w D (g^7) r ∧ w (D U)≤g^7 := by
  have lt {i j : ℕ} (h : i<j) : g^j<g^i := pow_right_strictAnti₀ gp gl h
  have v3 : w 3=1 := by
    rw [show (3:L)=1+2 by norm_num,w.map_add_eq_of_lt_left,map_one]
    rw [v2,map_one]; exact pow_lt_one₀ zero_le gl (by decide)
  have v4 : w 4=g^16 := by rw [show (4:L)=2^2 by norm_num,map_pow,v2,←pow_mul]
  have v6 : w 6=g^8 := by rw [show (6:L)=2*3 by norm_num,map_mul,v2,v3,mul_one]
  have vH : w H=g^17 := by rw [hr,map_mul,v4,vR,←pow_succ]
  have vZ : w Z=g^18 := by rw [hz,map_mul,map_mul,map_pow,v4,vU,mul_one,vR,←pow_add]
  have vcoef : w (4+2*e)=g^8 ∧ w (2-2*e)≤g^16 := by
    rcases sign with rfl|rfl <;> norm_num <;> simp [v2,v6,v4]
  have es : 3*s=(4+2*e)*t + (3*Z+H-4*e) := by rw [hH,hZ]; unfold h z; ring
  have minor : w (3*Z+H-4*e)<g^12 := by
    apply (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · rw [map_mul,v3,vZ,one_mul]; exact lt (by decide)
    · rw [vH]; exact lt (by decide)
    · rw [map_mul,ve,v4,mul_one]; exact lt (by decide)
  have vs : w s=g^12 := by
    have E := congrArg w es
    rw [map_mul,v3,one_mul,w.map_add_eq_of_lt_left (by rw [map_mul,vcoef.1,vt,←pow_add];exact minor),map_mul,vcoef.1,vt,←pow_add] at E
    exact E
  have dhv : w (D H)=g^24 := by
    rw [dh,show 6*t+2-2*e=6*t+(2-2*e) by ring,map_mul,w.map_add_eq_of_lt_left (by
      rw [map_mul,v6,vt,←pow_add]; exact vcoef.2.trans_lt (lt (by decide))),map_mul,v6,vt,vs,←pow_add,←pow_add]
  have vta : w (t+1)=1 := by
    rw [w.map_add_eq_of_lt_right,map_one]; rw [vt,map_one]; exact pow_lt_one₀ zero_le gl (by decide)
  have vdz : w (D Z)=g^25 := by
    rw [dz,sub_sub,sub_eq_add_neg,w.map_add_eq_of_lt_left,map_mul,w.map_neg,v2,vH,←pow_add]
    rw [w.map_neg,map_mul,w.map_neg,v2,vH,←pow_add]
    apply (w.map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul,map_mul,v6,vt]
      exact ((mul_le_mul' (mul_le_mul_right va _) le_rfl).trans_eq (by rw [←pow_add,←pow_add])).trans_lt (lt (by decide))
    · rw [map_mul,map_mul,v2,vta,vZ,mul_one,←pow_add]; exact lt (by decide)
  have d4 : D (4:L)=0 := D.map_natCast 4
  have dr : 4*D r=D H := by rw [hr,D.leibniz,d4,smul_eq_mul,smul_zero,add_zero]
  have vr : w (D r)=g^8 := by
    apply (mul_left_cancel₀ (pow_ne_zero 16 gp.ne') (a:=g^16))
    rw [←v4,←map_mul,dr,dhv,v4,←pow_add]
  have bR : bounded w D (g^7) r := by unfold bounded; rw [vr,vR,←pow_succ]
  have bZ : bounded w D (g^7) Z := by unfold bounded; rw [vdz,vZ,←pow_add]
  have b4 : bounded w D (g^7) (4:L) := by simp [bounded,d4]
  have r0 : r≠0 := w.pos_iff.mp (vR ▸ gp)
  have ue : U = Z/(4*(r*r)) := by rw [hz]; field_simp
  refine ⟨dhv,vdz,bR,?_⟩
  have bU : bounded w D (g^7) U := ue ▸ bounded_div w D _ bZ
    (bounded_mul w D _ b4 (bounded_mul w D _ bR bR))
  simpa [bounded,vU] using bU
end Wave16.M93.EvenChart

end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Wave16.M93.EvenChart
open ValuedChart
variable {L : Type} [Field L] [CharZero L]
def sign (plus : Bool) (R : Type*) [Ring R] : R := if plus then 1 else -1
def lin (plus : Bool) (R : Type*) [Ring R] : R := if plus then 9 else 3
def shortB {R : Type*} [Ring R] (plus : Bool) (k : R) : R := (if plus then -1 else 3)+8*k
def shift {R : Type*} [Ring R] (plus : Bool) (n : R) : R := 9*n+(if plus then 0 else 1)
def last {R : Type*} [Ring R] (plus : Bool) (n : R) : R := if plus then -3 else 1-18*n
def constantTerm {R : Type*} [Ring R] (plus : Bool) (n k : R) : R :=
  18*k+9*n*(3*n+sign plus R)+(if plus then 0 else 8)

omit [CharZero L] in
theorem chart_polynomial (p : Bool) (n k m t s E : L) (hm : 2*m=constantTerm p n k)
    (hs : s^2=t^4-6*(4*n)*t^2-3*(4*n)^2-4*shortB p k-4*E) :
    let H := h (sign p L) t
    let Z := z (sign p L) t s
    9*Z^2+(6*H+8*(-3*sign p L)+4*lin p L*t)*Z+
      (8*shift p n*H+32*m+12*H*t+16*last p n*t)+36*E=0 := by
  cases p <;> simp [constantTerm,sign,lin,shortB,shift,last,h,z] at * <;>
    linear_combination 9*hs + 16*hm

theorem octic_relation (p : Bool) (n k m t s U r : L) (hm : 2*m=constantTerm p n k)
    (hs : s^2=t^4-6*(4*n)*t^2-3*(4*n)^2-4*shortB p k)
    (hH : h (sign p L) t=4*r) (hZ : z (sign p L) t s=4*U*r^2) :
    numerator U 3 (-3*sign p L) (shift p n) m r + denominator U (lin p L) (last p n) r*t=0 := by
  have H := chart_polynomial p n k m t s 0 hm (by simpa using hs)
  simp only [hH,hZ,mul_zero,add_zero] at H
  unfold numerator denominator
  linear_combination H/16

theorem integral_parameters (p : Bool) (n k : ℤ_[2]) : ∃ m : ℤ_[2], 2*m=constantTerm p n k := by
  have par : (2:ℤ_[2]) ∣ n*(3*n+sign p ℤ_[2]) := by
    apply Ideal.mem_span_singleton.mp
    change n*(3*n+_) ∈ Ideal.span {((2:ℕ):ℤ_[2])}
    rw [← PadicInt.maximalIdeal_eq_span_p,← PadicInt.ker_toZMod,RingHom.mem_ker]
    have ep : PadicInt.toZMod (sign p ℤ_[2])=1 := by cases p <;> simp [sign]
    simp only [map_mul,map_add,map_ofNat,ep]
    generalize PadicInt.toZMod n=v
    decide +revert
  obtain ⟨b,hb⟩ := par
  cases p <;> simp [constantTerm,sign] at *
  · exact ⟨9*k+9*b+4,by linear_combination -9*hb⟩
  · exact ⟨9*k+9*b,by linear_combination -9*hb⟩

theorem choose_parity (B : ℤ_[2]) (hb : (4:ℤ_[2])∣B-3) :
    ∃ (p : Bool) (k : ℤ_[2]), B=shortB p k := by
  obtain ⟨v,hv⟩ := hb
  have even (u : ℤ_[2]) (h : PadicInt.toZMod u=0) : (2:ℤ_[2])∣u := by
    apply Ideal.mem_span_singleton.mp
    change u ∈ Ideal.span {((2:ℕ):ℤ_[2])}
    rwa [←PadicInt.maximalIdeal_eq_span_p,←PadicInt.ker_toZMod,RingHom.mem_ker]
  by_cases z : PadicInt.toZMod v=0
  · obtain ⟨k,hk⟩ := even v z
    exact ⟨false,k,by dsimp [shortB]; linear_combination hv+4*hk⟩
  · have z1 : PadicInt.toZMod v=1 := by generalize PadicInt.toZMod v=w at *; decide +revert
    obtain ⟨k,hk⟩ := even (v+1) (by rw [map_add,map_one,z1]; decide)
    exact ⟨true,k,by dsimp [shortB]; linear_combination hv+4*hk⟩

end Wave16.M93.EvenChart

end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Wave16.M93.EvenChart
open ValuedChart
variable {L Γ : Type} [Field L] [CharZero L] [LinearOrderedCommGroupWithZero Γ]

omit [CharZero L] in
private theorem small_quad (w : Valuation L Γ) (R : Γ) (x a b : L)
    (eq : x^2+a*x=b) (ha : w a≤R) (hb : w b≤R^2) : w x≤R := by
  by_contra! H
  have xp : 0<w x := zero_le.trans_lt H
  have e := congrArg w eq
  rw [w.map_add_eq_of_lt_left (by rw [map_pow,map_mul,pow_two]; exact mul_lt_mul_of_pos_right (ha.trans_lt H) xp),map_pow] at e
  exact ((pow_lt_pow_left₀ H zero_le (by decide : 2≠0)).not_ge (e ▸ hb))

omit [CharZero L] in
theorem critical_cover (w : Valuation L Γ) (g : Γ) (gp : 0<g) (gl : g<1) (v2 : w 2=g^8)
    (e a t s H Z A B err dH dZ : L) (sign : e=1 ∨ e= -1) (va : w a≤g^16)
    (vt : w t=g^4) (hH : H=h e t) (hZ : Z=z e t s)
    (eq : Z^2+A*Z=B)
    (ha : w A≤ max (g^8*w H) (g^20)) (hb : w B≤ max (w H*g^20) (g^36))
    (herr : w err≤g^48)
    (dh : dH=(6*t+2-2*e)*(s-err))
    (dz : dZ= -2*H-6*a*t-2*(t+1)*Z+2*err*(1+2*t)) :
    (Z≠0 ∧ g^7≤w (dZ/Z)) ∨ (H≠0 ∧ g^7≤w (dH/H)) ∨ (Z=0 ∧ dZ≠0) ∨ (H=0 ∧ dH≠0) := by
  have lt {i j : ℕ} (h : i<j) : g^j<g^i := pow_right_strictAnti₀ gp gl h
  have v3 : w 3=1 := by
    rw [show (3:L)=1+2 by norm_num,w.map_add_eq_of_lt_left,map_one]
    rw [v2,map_one]; exact pow_lt_one₀ zero_le gl (by decide)
  have v4 : w 4=g^16 := by rw [show (4:L)=2^2 by norm_num,map_pow,v2,←pow_mul]
  have v6 : w 6=g^8 := by rw [show (6:L)=2*3 by norm_num,map_mul,v2,v3,mul_one]
  have ve : w e=1 := by rcases sign with rfl|rfl <;> simp
  have vcoef : w (4+2*e)=g^8 ∧ w (2-2*e)≤g^16 := by
    rcases sign with rfl|rfl <;> norm_num <;> simp [v2,v6,v4]
  let M := max (w H) (g^17)
  have hm : w H ≤ M := le_max_left ..
  have gm : g^17≤M := le_max_right ..
  have top : g^20≤g*M := (lt (by decide : 18<20)).le.trans <|
    (show g^18=g*g^17 from pow_succ' g 17) ▸ mul_le_mul_right gm g
  have top2 : g^20≤g^2*M := (lt (by decide : 19<20)).le.trans <|
    (show g^19=g^2*g^17 from pow_add g 2 17) ▸ mul_le_mul_right gm _
  have wz : w Z≤g*M := by
    apply small_quad w _ _ _ _ eq (ha.trans (max_le ?_ top)) (hb.trans (max_le ?_ ?_))
    · exact mul_le_mul' (by simpa only [pow_one] using (lt (by decide : 1<8)).le) hm
    · exact (mul_le_mul' hm top2).trans_eq (by rw [mul_pow,pow_two M]; ac_rfl)
    · have h0 := pow_le_pow_left' (mul_le_mul_right gm g) 2
      rwa [←pow_succ',←pow_mul] at h0
  have t1 : w (t+1)=1 := by
    rw [w.map_add_eq_of_lt_right,map_one]; rw [vt,map_one]; exact pow_lt_one₀ zero_le gl (by decide)
  have u1 : w (1+2*t)=1 := by
    rw [w.map_add_eq_of_lt_left,map_one]; rw [map_mul,v2,vt,←pow_add,map_one]; exact pow_lt_one₀ zero_le gl (by decide)
  rcases le_or_gt (g^17) (w H) with high|low
  · have mH : M=w H := max_eq_left high
    have Hp := (pow_pos gp 17).trans_le high
    have zsmall : w Z<w H := (wz.trans_eq (congrArg (g*·) mH)).trans_lt (mul_lt_of_lt_one_left Hp gl)
    have lead : w (-2*H)=g^8*w H := by rw [map_mul,w.map_neg,v2]
    have low25 : g^25≤g^8*w H := (pow_add g 8 17) ▸ mul_le_mul_right high _
    have aterm : w (6*a*t)<g^8*w H := by
      rw [map_mul,map_mul,v6,vt]
      exact ((mul_le_mul' (mul_le_mul_right va _) le_rfl).trans_eq (by rw [←pow_add,←pow_add])).trans_lt ((lt (by decide : 25<28)).trans_le low25)
    have eterm : w (2*err*(1+2*t))<g^8*w H := by
      rw [map_mul,map_mul,u1,mul_one,v2]
      exact ((mul_le_mul_right herr _).trans_eq (pow_add g 8 48).symm).trans_lt ((lt (by decide : 25<56)).trans_le low25)
    have zterm : w (2*(t+1)*Z)<g^8*w H := by rw [map_mul,map_mul,t1,mul_one,v2]; exact mul_lt_mul_of_pos_left zsmall (pow_pos gp _)
    have d : w dZ=g^8*w H := by
      rw [dz,show -2*H-6*a*t-2*(t+1)*Z+2*err*(1+2*t) =
        -2*H+((2*err*(1+2*t)-6*a*t)-2*(t+1)*Z) by ring,
        w.map_add_eq_of_lt_left,lead]
      exact ((w.map_sub _ _).trans_lt (max_lt ((w.map_sub _ _).trans_lt (max_lt eterm aterm)) zterm)).trans_eq lead.symm
    rcases eq_or_ne Z 0 with z0|zn
    · exact Or.inr (Or.inr (Or.inl ⟨z0,w.pos_iff.mp (d ▸ mul_pos (pow_pos gp _) Hp)⟩))
    left; refine ⟨zn,?_⟩; rw [map_div₀,le_div_iff₀ (w.pos_iff.mpr zn),d]
    exact (mul_le_mul_right (wz.trans_eq (congrArg (g*·) mH)) _).trans_eq (by rw [←mul_assoc,←pow_succ])
  · have mH : M=g^17 := max_eq_right low.le
    have z18 : w Z≤g^18 := (wz.trans_eq (congrArg (g*·) mH)).trans_eq (pow_succ' g 17).symm
    have es : 3*s=(4+2*e)*t+(3*Z+H-4*e) := by rw [hH,hZ]; unfold h z; ring
    have ts : w ((4+2*e)*t)=g^12 := by rw [map_mul,vcoef.1,vt,←pow_add]
    have vs : w s=g^12 := by
      have E := congrArg w es
      rw [map_mul,v3,one_mul,w.map_add_eq_of_lt_left,ts] at E
      · exact E
      · apply (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt ?_ ?_)) ?_)
        · rw [map_mul,v3,one_mul,ts]; exact z18.trans_lt (lt (by decide))
        · rw [ts]; exact low.trans (lt (by decide))
        · rw [map_mul,v4,ve,mul_one,ts]; exact lt (by decide)
    have st : w (s-err)=g^12 := by rw [sub_eq_add_neg,w.map_add_eq_of_lt_left (by rw [w.map_neg,vs]; exact herr.trans_lt (lt (by decide))),vs]
    have dhv : w dH=g^24 := by
      rw [dh,show 6*t+2-2*e=6*t+(2-2*e) by ring,map_mul,w.map_add_eq_of_lt_left (by
        rw [map_mul,v6,vt,←pow_add]; exact vcoef.2.trans_lt (lt (by decide))),map_mul,v6,vt,st,←pow_add,←pow_add]
    rcases eq_or_ne H 0 with h0|hn
    · exact Or.inr (Or.inr (Or.inr ⟨h0,w.pos_iff.mp (dhv ▸ pow_pos gp _)⟩))
    right; left; refine ⟨hn,?_⟩
    rw [map_div₀,le_div_iff₀ (w.pos_iff.mpr hn),dhv]
    exact (mul_le_mul_right low.le _).trans_eq (pow_add g 7 17).symm
end Wave16.M93.EvenChart

end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Wave16.M93.EvenChart
open ValuedChart Polynomial
open scoped Polynomial IntermediateField
variable {F L : Type} [Field F] [Field L] [CharZero L] [Algebra F L]

omit [CharZero L] in
private theorem algDiv {a b : L} (ha : IsAlgebraic F a) (hb : IsAlgebraic F b) : IsAlgebraic F (a/b) :=
  mem_algebraicClosure_iff.mp ((algebraicClosure F L).div_mem (mem_algebraicClosure_iff.mpr ha) (mem_algebraicClosure_iff.mpr hb))

local macro "alg_constants" : tactic => `(tactic| solve_by_elim (maxDepth := 30)
  [IsAlgebraic.mul,IsAlgebraic.add,IsAlgebraic.sub,IsAlgebraic.neg,algDiv,IsAlgebraic.pow,
    isAlgebraic_one,isAlgebraic_natCast])

omit [CharZero L] in
private theorem quadratic_algebraic {x b c : L} (hb : IsAlgebraic F b) (hc : IsAlgebraic F c)
    (h : x^2+b*x+c=0) : IsAlgebraic F x := by
  let S := algebraicClosure F L
  let B : S := ⟨b,mem_algebraicClosure_iff.mpr hb⟩
  let C₀ : S := ⟨c,mem_algebraicClosure_iff.mpr hc⟩
  have A : IsAlgebraic S x := ⟨X^2+C B*X+C C₀,(show (X^2+C B*X+C C₀).Monic by monicity!).ne_zero,by simp only [map_add,map_pow,map_mul,aeval_X,aeval_C]; exact h⟩
  exact A.restrictScalars F

private theorem parameter_transcendental (e a B x t r : L)
    (he : IsAlgebraic F e) (ha : IsAlgebraic F a) (hb : IsAlgebraic F B)
    (tx : Transcendental F x) (Hr : h e t=4*r)
    (eq : (x-a)^2+(3*a-t^2)*(x-a)+(3*a^2+B)=0) : Transcendental F r := by
  intro alg
  have t₀ := quadratic_algebraic (F:=F) (x:=t)
    (b:=(2-2*e)/3) (c:=(-2*e-4*r)/3) (by alg_constants)
    (by alg_constants) (by dsimp [h] at Hr; linear_combination Hr/3)
  have q₀ := quadratic_algebraic (F:=F) (x:=x-a) (b:=3*a-t^2) (c:=3*a^2+B)
    (by alg_constants) (by alg_constants) eq
  exact tx (by simpa only [sub_add_cancel] using q₀.add ha)

private theorem gauss_parameter_transcendental (U p b k m j c e a r t : L)
    (hp : IsAlgebraic F p) (hb : IsAlgebraic F b) (hk : IsAlgebraic F k) (hm : IsAlgebraic F m)
    (hj : IsAlgebraic F j) (hc : IsAlgebraic F c) (he : IsAlgebraic F e) (ha : IsAlgebraic F a)
    (tr : Transcendental F r) (rel : numerator U p b k m r+denominator U j c r*t=0)
    (quad : 3*t^2+a*t=2*e+4*r) : Transcendental F U := by
  intro hu
  let S := algebraicClosure F L
  let u : S := ⟨U,mem_algebraicClosure_iff.mpr hu⟩
  let lift (a : L) (h : IsAlgebraic F a) : S := ⟨a,mem_algebraicClosure_iff.mpr h⟩
  let N : S[X] := numerator (C u) (C (lift p hp)) (C (lift b hb)) (C (lift k hk)) (C (lift m hm)) X
  let B : S[X] := denominator (C u) (C (lift j hj)) (C (lift c hc)) X
  let P : S[X] := C 3*N^2-C (lift a ha)*N*B-(C (2*lift e he)+C 4*X)*B^2
  have nz : P≠0 := by
    rcases eq_or_ne u 0 with z|hn
    · have dg : P.natDegree=3 := by
        dsimp [P,N,B,numerator,denominator]; rw [z]
        simp only [map_zero,zero_pow (by decide : 2≠0),mul_zero,zero_mul,zero_add]
        compute_degree!
      intro bad; rw [bad,natDegree_zero] at dg; contradiction
    · have cc : P.coeff 8=3*(9*u^2)^2 := by dsimp [P,N,B,numerator,denominator]; compute_degree!
      intro bad; rw [bad,coeff_zero] at cc
      exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))) cc.symm
  have nr : aeval r N=numerator U p b k m r := by simp [N,numerator,map_ofNat]; rfl
  have br : aeval r B=denominator U j c r := by simp [B,denominator,map_ofNat]; rfl
  apply tr.algebraicClosure
  refine ⟨P,nz,?_⟩
  simp only [P,map_sub,map_add,map_mul,map_pow,aeval_C,aeval_X,nr,br]
  change 3*_^2-a*_*_-(2*e+4*r)*_^2=0
  linear_combination (3*(numerator U p b k m r-denominator U j c r*t)-a*denominator U j c r)*rel+
    (denominator U j c r)^2*quad

abbrev Q₂ := ℚ_[2]
abbrev Z₂ := ℤ_[2]
def abs₂ := NormedField.toAbsoluteValue Q₂
private theorem norm_two : abs₂ 2=(2:ℝ)⁻¹ := Padic.norm_p

variable {L : Type} [Field L] [CharZero L] [Algebra Q₂ L]

theorem local_lower (B C : Z₂) (bmod : (4:Z₂)∣B-3) (cmod : (4:Z₂)∣C)
    (D : Derivation Q₂ L L) (x y : L) (tx : Transcendental Q₂ x)
    (eq : y^2=x^3+algebraMap Q₂ L (B:Q₂)*x+algebraMap Q₂ L (C:Q₂))
    (dx : D x=2*y) (dy : D y=3*x^2+algebraMap Q₂ L (B:Q₂)) :
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^8 ∧
      (∀ a, w (algebraMap Q₂ L a)≤1 ↔ abs₂ a≤1) ∧
      ∀ f ∈ IntermediateField.adjoin Q₂ {x,y}, w (D f/f)≤g^7 := by
  let ι := algebraMap Q₂ L
  let J := ι.comp (algebraMap Z₂ Q₂)
  obtain ⟨a',⟨⟨n,an⟩,az⟩,_⟩ := Stratum.even_root B C bmod cmod
  obtain ⟨p,k,bk⟩ := choose_parity B bmod
  obtain ⟨m,hm⟩ := integral_parameters p n k
  let e := sign p L
  have je : J (sign p Z₂)=e := by cases p <;> simp [sign,e]
  have jb : J B=shortB p (J k) := by cases p <;> simp [bk,shortB,map_ofNat]
  have jm : 2*J m=constantTerm p (J n) (J k) := by
    have E := congrArg J hm
    cases p <;> simpa only [constantTerm,sign,Bool.false_eq_true,ite_false,ite_true,map_mul,map_add,map_neg,map_one,map_zero,map_ofNat] using E
  let a := J a'
  have an' : a=4*J n := by rw [show a=J a' from rfl,an,map_mul,map_ofNat]
  have a0 : a^3+J B*a+J C=0 := by simpa only [map_add,map_mul,map_pow,map_zero] using congrArg J az
  have isConst (z : Z₂) : IsAlgebraic Q₂ (J z) := isAlgebraic_algebraMap _
  have algA : IsAlgebraic Q₂ a := isConst _
  have algE : IsAlgebraic Q₂ e := je ▸ isConst _
  have qn : x-a≠0 := by intro h; exact tx ((sub_eq_zero.mp h).symm ▸ algA)
  let q := x-a
  let t := y/q
  let s := 2*q+3*a-t^2
  let H := h e t
  let Z := z e t s
  let r := H/4
  have hr : H=4*r := by dsimp [r]; ring
  have qrel : q^2+(3*a-t^2)*q+(3*a^2+J B)=0 := by
    dsimp [t,q]; field_simp [qn]; change y^2=x^3+J B*x+J C at eq; grind
  have tr : Transcendental Q₂ r := parameter_transcendental e a (J B) x t r algE algA (isConst _) tx hr qrel
  have rn : r≠0 := by intro z; exact tr (z ▸ isAlgebraic_zero)
  let U := Z/(4*r^2)
  have hz : Z=4*U*r^2 := by dsimp [U]; field_simp
  have da : D a=0 := D.map_algebraMap _
  have de : D e=0 := je ▸ D.map_algebraMap _
  obtain ⟨hs,dt,dh,dz⟩ := chart D (J B) (J C) a x y e da de eq dx dy qn
  change s^2=t^4-6*a*t^2-3*a^2-4*J B-4*(a^3+J B*a+J C)/q at hs
  rw [a0,mul_zero,zero_div,sub_zero,an',jb] at hs
  change D H=(6*t+2-2*e)*D t at dh
  change D t=s-(a^3+J B*a+J C)/q^2 at dt
  rw [a0,zero_div,sub_zero] at dt
  rw [dt] at dh
  change D Z= -2*H-6*a*t-2*(t+1)*Z+2*(a^3+J B*a+J C)*(1+2*t)/q^2 at dz
  rw [a0,mul_zero,zero_mul,zero_div,add_zero] at dz
  have rel := octic_relation p (J n) (J k) (J m) t s U r jm hs hr hz
  have quad : 3*t^2+(2-2*e)*t=2*e+4*r := by change h e t=4*r at hr; unfold h at hr; linear_combination hr
  have baseN := isConst n
  have Kalg : IsAlgebraic Q₂ (shift p (J n)) := by cases p <;> simp [shift] <;> alg_constants
  have Jalg : IsAlgebraic Q₂ (lin p L) := by cases p <;> simp [lin] <;> alg_constants
  have Calg : IsAlgebraic Q₂ (last p (J n)) := by cases p <;> simp [last] <;> alg_constants
  have Utr := gauss_parameter_transcendental (F:=Q₂) U 3 (-3*e) _ (J m) _ _ e (2-2*e) r t
    (by alg_constants) (by alg_constants) Kalg (isConst _) Jalg Calg algE (by alg_constants) tr rel quad
  have na : IsNonarchimedean abs₂ := Padic.nonarchimedean
  obtain ⟨O,g,gp,gl,v2,G⟩ := Native.scaled_gauss abs₂ na U Utr 2 (by norm_num) (by rw [norm_two]; norm_num) 8 (by decide)
  let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
  change w (ι 2)=g^8 at v2; rw [map_ofNat] at v2
  have base (a : Q₂) : w (ι a)≤1 ↔ abs₂ a≤1 := by simpa only [map_one] using gauss_constants w G a 1
  have ints (a : Z₂) : w (J a)≤1 := (base _).mpr a.property
  have vU : w U=1 := gauss_unit w G
  have v4 : w 4=g^16 := by rw [show (4:L)=2^2 by norm_num,map_pow,v2,←pow_mul]
  have v3 : w 3=1 := by
    rw [show (3:L)=1+2 by norm_num,w.map_add_eq_of_lt_left,map_one]
    rw [v2,map_one]; exact pow_lt_one₀ zero_le gl (by decide)
  have ve : w e=1 := by cases p <;> simp [e,sign]
  have es : e=1 ∨ e= -1 := by cases p <;> simp [e,sign]
  have vk : w (shift p (J n))≤1 := by
    have E : J (shift p n)=shift p (J n) := by cases p <;> simp [shift,map_ofNat]
    exact E ▸ ints _
  have vj : w (lin p L)≤1 := by
    have E : J (lin p Z₂)=lin p L := by cases p <;> simp [lin,map_ofNat]
    exact E ▸ ints _
  have vc : w (last p (J n))=1 := by
    cases p
    · simp only [last,ite_false,Bool.false_eq_true]
      rw [sub_eq_add_neg,w.map_add_eq_of_lt_left,map_one]
      rw [w.map_neg,map_mul,show (18:L)=2*(3^2) by norm_num,map_mul,map_pow,v3,one_pow,mul_one,v2,map_one]
      exact (mul_le_of_le_one_right zero_le (ints _)).trans_lt (pow_lt_one₀ zero_le gl (by decide))
    · simp [last,v3]
  have va : w a≤g^16 := by rw [an',map_mul,v4]; exact mul_le_of_le_one_right zero_le (ints _)
  have vlin : w (2-2*e)≤g^16 := by rcases es with h|h <;> rw [h] <;> norm_num; simp [v4]
  obtain ⟨vr,vt,vden⟩ := uniformizer w g gp gl v2 U 3 (-3*e) _ _ _ _ e _ r t vU v3.le
    (by rw [map_mul,w.map_neg,v3,ve,mul_one]) vk (ints m) vj vc ve vlin rel quad
  obtain ⟨_,_,dR,dU⟩ := lower_rates w D g gp gl v2 e a t s H Z U r ve va es vU vr vt rfl rfl hr hz dh dz
  have coeff (a : Q₂) (an : a≠0) : ∃ k : ℤ,w (ι a)=g^(8*k) := by
    have eqv : abs₂ a=abs₂ ((2:Q₂)^a.valuation) := by
      change ‖a‖=‖(2:Q₂)^a.valuation‖
      rw [Padic.norm_eq_zpow_neg_valuation an,norm_zpow,show ‖(2:Q₂)‖=(2:ℝ)⁻¹ from Padic.norm_p,inv_zpow']; norm_num
    have vv := le_antisymm ((gauss_constants w G _ _).mpr eqv.le) ((gauss_constants w G _ _).mpr eqv.ge)
    exact ⟨a.valuation,vv.trans (by rw [map_zpow₀,map_ofNat,map_zpow₀,v2,zpow_mul]; rfl)⟩
  let S := (Q₂⟮U⟯).toSubfield
  have old := gauss_layer w D (g^7) na G g gp.ne' 8 coeff dU
  let su : S := ⟨U,IntermediateField.mem_adjoin_simple_self Q₂ U⟩
  let sj (a : Z₂) : S := ⟨J a,(Q₂⟮U⟯).algebraMap_mem _⟩
  let se := sign p (↥S)
  have ce : (se:L)=e := by cases p <;> rfl
  have ck : ((shift p (sj n):S):L)=shift p (J n) := by cases p <;> rfl
  have cj : (lin p (↥S):L)=lin p L := by cases p <;> rfl
  have cc : ((last p (sj n):S):L)=last p (J n) := by cases p <;> rfl
  have cs : ((2-2*se: S):L)=2-2*e := by change 2-2*(se:L)=_; rw [ce]
  have bs : ((-3*se : S):L)= -3*e := by change -3*(se:L)=_; rw [ce]
  have lay := octic_layer w D g gp gl S su 3 (-3*se) (shift p (sj n)) (sj m) (lin p S)
    (last p (sj n)) se (2-2*se) r t (by intro zero; have v : U=0 := congrArg Subtype.val zero; rw [v,map_zero] at vU; exact zero_ne_one vU)
    vr dR old (by change numerator U 3 _ _ (J m) r+denominator U _ _ r*t=0; simpa only [bs,ck,cj,cc] using rel)
    (by rwa [cs,ce])
  let T := (S⟮r⟯).toSubfield
  have up (b:S) : (b:L)∈T := (S⟮r⟯).algebraMap_mem b
  have mr : r∈T := IntermediateField.mem_adjoin_simple_self S r
  have mt : t∈T := by
    let v : T := ⟨U,up su⟩
    let R : T := ⟨r,mr⟩
    let upS (b:S) : T := ⟨b,up b⟩
    let N := numerator v 3 (upS (-3*se)) (upS (shift p (sj n))) (upS (sj m)) R
    let B := denominator v (upS (lin p S)) (upS (last p (sj n))) R
    have hN : (N:L)=numerator U 3 (-3*e) (shift p (J n)) (J m) r := by change 9*U^2*r^4+2*((3*r+(-3*(se:L)))*U*r^2+((shift p (sj n):S):L)*r+J m)=_; rw [ce,ck]; rfl
    have hB : (B:L)=denominator U (lin p L) (last p (J n)) r := by change (lin p S:L)*U*r^2+3*r+((last p (sj n):S):L)=_; rw [cj,cc]; rfl
    have bn : (B:L)≠0 := by intro z; rw [←hB,z,map_zero] at vden; exact zero_ne_one vden
    have eqt : t= (-N/B:T).val := by
      change t= -(N:L)/(B:L); apply (eq_div_iff bn).mpr
      rw [hN,hB]; linear_combination rel
    exact eqt ▸ (-N/B).property
  let A : IntermediateField Q₂ L := {T with algebraMap_mem' a := up ⟨ι a,(Q₂⟮U⟯).algebraMap_mem a⟩}
  have ma : a∈T := up (sj a')
  have mZ : Z∈T := hz ▸ T.mul_mem (T.mul_mem (natCast_mem T 4) (up su)) (T.pow_mem mr _)
  have ms : s∈T := by
    have E : s=Z+t^2+2*t-2*e := by dsimp [Z,z]; ring
    exact E ▸ T.sub_mem (T.add_mem (T.add_mem mZ (T.pow_mem mt _)) (T.mul_mem (natCast_mem T 2) mt))
      (T.mul_mem (natCast_mem T 2) (ce ▸ up se))
  have mq : q∈T := by
    have E : q=(s-3*a+t^2)/2 := by dsimp [s]; ring
    exact E ▸ T.div_mem (T.add_mem (T.sub_mem ms (T.mul_mem (natCast_mem T 3) ma)) (T.pow_mem mt _)) (natCast_mem T 2)
  have sub : IntermediateField.adjoin Q₂ {x,y} ≤ A := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro v hv
    rcases hv with hx|hy
    · change v=x at hx; rw [hx]; exact (show x=q+a by dsimp [q];ring) ▸ T.add_mem mq ma
    · change v=y at hy; rw [hy]; exact (show y=t*q from (div_mul_cancel₀ y qn).symm) ▸ T.mul_mem mt mq
  refine ⟨O,g,gp,gl,v2,base,fun f hf => ?_⟩
  rcases eq_or_ne f 0 with rfl|fn
  · simp
  rw [map_div₀,div_le_iff₀ (w.pos_iff.mpr fn)]
  exact (lay f (sub hf)).1
end Wave16.M93.EvenChart

end
end

/-! ## A witness in the original coefficient field at every extending valuation -/

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Wave16.M93.EvenChart
open ValuedChart
variable {F L Γ : Type} [Field F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]

theorem upper_witness (w : Valuation L Γ) (D : Derivation F L L) (g : Γ) (gp : 0<g) (gl : g<1)
    (v2 : w 2=g^8) (p : Bool) (n k m B C a x y : L)
    (beq : B=shortB p k) (aeq : a=4*n) (hm : 2*m=constantTerm p n k)
    (vb : w B=1) (vc : w C≤g^16) (vn : w n≤1) (vm : w m≤1)
    (err : w (a^3+B*a+C)≤g^48) (cf : a∈(⊥ : IntermediateField F L))
    (curve : y^2=x^3+B*x+C) (yn : y≠0) (qn : x-a≠0) (dx : D x=2*y) (dy : D y=3*x^2+B) :
    ∃ f ∈ IntermediateField.adjoin F {x,y}, g^7≤w (D f/f) := by
  let S := IntermediateField.adjoin F {x,y}
  have mx : x∈S := IntermediateField.subset_adjoin _ _ (by simp)
  have my : y∈S := IntermediateField.subset_adjoin _ _ (by simp)
  have lt {i j : ℕ} (h : i<j) : g^j<g^i := pow_right_strictAnti₀ gp gl h
  have small {n : ℕ} (h : n≠0) : g^n<1 := pow_lt_one₀ gp.le gl h
  have v3 : w 3=1 := by rw [show (3:L)=1+2 by norm_num,w.map_add_eq_of_lt_left (by rw [v2,map_one]; exact small (by decide)),map_one]
  have v4 : w 4=g^16 := by rw [show (4:L)=2^2 by norm_num,map_pow,v2,←pow_mul]
  have v6 : w 6=g^8 := by rw [show (6:L)=2*3 by norm_num,map_mul,v2,v3,mul_one]
  have xrate (le : w y≤w (D y)) : ∃ f∈S,g^7≤w (D f/f) := by
    refine ⟨y,my,?_⟩; rw [map_div₀]; exact (small (by decide)).le.trans ((one_le_div₀ (w.pos_iff.mpr yn)).mpr le)
  rcases lt_trichotomy (w x) 1 with lo|xu|hi
  · apply xrate
    rw [dy,w.map_add_eq_of_lt_right (by rw [map_mul,map_pow,v3,one_mul,vb]; exact pow_lt_one₀ zero_le lo (by decide)),vb]
    apply (pow_le_one_iff_of_nonneg zero_le (by decide : 2≠0)).mp
    rw [←map_pow,curve]
    exact (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (by rw [map_pow];exact pow_le_one' lo.le _)
      (by rw [map_mul,vb,one_mul];exact lo.le))) (vc.trans (small (by decide)).le))
  · let q := x-a
    let t := y/q
    let e := sign p L
    let s := 2*q+3*a-t^2
    let H := h e t
    let Z := z e t s
    let E := a^3+B*a+C
    have es : e=1 ∨ e= -1 := by cases p <;> simp [e,sign]
    have me : e∈S := by rcases es with he|he <;> rw [he] <;> simp
    have ma : a∈S := (show (⊥ : IntermediateField F L)≤S from bot_le) cf
    have mq : q∈S := S.sub_mem mx ma
    have mt : t∈S := S.div_mem my mq
    have tn : t≠0 := div_ne_zero yn qn
    have mH : H∈S := S.sub_mem (S.add_mem (S.mul_mem (natCast_mem S 3) (S.toSubfield.pow_mem mt 2))
      (S.mul_mem (S.sub_mem (natCast_mem S 2) (S.mul_mem (natCast_mem S 2) me)) mt)) (S.mul_mem (natCast_mem S 2) me)
    have ms : s∈S := S.sub_mem (S.add_mem (S.mul_mem (natCast_mem S 2) mq) (S.mul_mem (natCast_mem S 3) ma)) (S.toSubfield.pow_mem mt 2)
    have mZ : Z∈S := S.add_mem (S.sub_mem (S.sub_mem ms (S.toSubfield.pow_mem mt 2)) (S.mul_mem (natCast_mem S 2) mt)) (S.mul_mem (natCast_mem S 2) me)
    have va : w a≤g^16 := by rw [aeq,map_mul,v4]; exact mul_le_of_le_one_right zero_le vn
    have vq : w q=1 := by rw [show q=x+ -a from sub_eq_add_neg ..,w.map_add_eq_of_lt_left (by rw [w.map_neg,xu];exact va.trans_lt (small (by decide))),xu]
    have wy : w y≤1 := by
      apply (pow_le_one_iff_of_nonneg zero_le (by decide : 2≠0)).mp
      rw [←map_pow,curve]; apply (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) (vc.trans (small (by decide)).le))
      · rw [map_pow,xu,one_pow]
      · rw [map_mul,vb,xu,one_mul]
    have t1 : w t≤1 := by change w (y/q)≤1; rw [map_div₀,vq,div_one]; exact wy
    obtain ⟨aa,haa⟩ := IntermediateField.mem_bot.mp cf
    have da : D a=0 := haa ▸ D.map_algebraMap _
    have de : D e=0 := by rcases es with ee|ee <;> simp [ee]
    obtain ⟨sq,dt,dh,dz⟩ := chart D B C a x y e da de curve dx dy qn
    change s^2=t^4-6*a*t^2-3*a^2-4*B-4*E/q at sq
    change D t=s-E/q^2 at dt
    change D H=(6*t+2-2*e)*D t at dh
    change D Z= -2*H-6*a*t-2*(t+1)*Z+2*E*(1+2*t)/q^2 at dz
    have verr : w (E/q^2)≤g^48 := by rw [map_div₀,map_pow,vq,one_pow,div_one]; exact err
    have A : w (-6*a*t^2-3*a^2-4*E/q)<g^16 := by
      apply (w.map_sub _ _).trans_lt (max_lt ((w.map_sub _ _).trans_lt (max_lt ?_ ?_)) ?_)
      · rw [map_mul,map_mul,w.map_neg,v6,map_pow]
        exact ((mul_le_of_le_one_right zero_le (pow_le_one' t1 _)).trans ((mul_le_mul_right va _).trans_eq (pow_add g 8 16).symm)).trans_lt (lt (by decide))
      · rw [map_mul,v3,one_mul,map_pow]; exact ((pow_le_pow_left' va 2).trans_eq (pow_mul g 16 2).symm).trans_lt (lt (by decide))
      · rw [map_div₀,vq,div_one,map_mul,v4]; exact ((mul_le_mul_right err _).trans_eq (pow_add g 16 48).symm).trans_lt (lt (by decide))
    let V := -4*B+(-6*a*t^2-3*a^2-4*E/q)
    have Vv : w V=g^16 := by
      change w (-4*B+_)=_; rw [w.map_add_eq_of_lt_left,map_mul,w.map_neg,v4,vb,mul_one]
      rw [map_mul,w.map_neg,v4,vb,mul_one]; exact A
    have sq' : s^2=t^4+V := by dsimp [V]; linear_combination sq
    have valdt (h : g^48<w s) : w (D t)=w s := by rw [dt,sub_eq_add_neg,w.map_add_eq_of_lt_left (by rw [w.map_neg];exact verr.trans_lt h)]
    rcases lt_trichotomy (w t) (g^4) with lo|vt|hi
    · have Wc : w s=g^8 := by
        apply (pow_left_inj₀ zero_le zero_le (by decide : 2≠0)).mp
        rw [←map_pow,sq',w.map_add_eq_of_lt_right (by rw [map_pow,Vv];simpa only [←pow_mul] using pow_lt_pow_left₀ lo zero_le (by decide : 4≠0)),Vv,←pow_mul]
      refine ⟨t,mt,?_⟩; rw [map_div₀,le_div_iff₀ (w.pos_iff.mpr tn),valdt (by rw [Wc];exact lt (by decide)),Wc]
      exact ((mul_le_mul_right lo.le _).trans_eq (pow_add g 7 4).symm).trans (lt (by decide)).le
    · have v8 : w 8=g^24 := by rw [show (8:L)=2^3 by norm_num,map_pow,v2,←pow_mul]
      have v9 : w 9=1 := by rw [show (9:L)=3^2 by norm_num,map_pow,v3,one_pow]
      have v12 : w 12=g^16 := by rw [show (12:L)=4*3 by norm_num,map_mul,v4,v3,mul_one]
      have v16 : w 16=g^32 := by rw [show (16:L)=2^4 by norm_num,map_pow,v2,←pow_mul]
      have v32 : w 32=g^40 := by rw [show (32:L)=2^5 by norm_num,map_pow,v2,←pow_mul]
      have ve : w e=1 := by rcases es with he|he <;> simp [he]
      have vi (i : ℕ) : w (i:L)≤1 := show (i:L)∈w.valuationSubring from natCast_mem w.valuationSubring i
      have vk : w (shift p n)≤1 := by
        apply (w.map_add _ _).trans (max_le ?_ ?_)
        · rw [map_mul,v9,one_mul]; exact vn
        · cases p <;> simp
      have vj : w (lin p L)≤1 := by cases p <;> simp [lin,v3,v9]
      have vl : w (last p n)≤1 := by
        cases p
        · apply (w.map_sub _ _).trans (max_le (map_one w).le ?_); rw [map_mul]; exact (mul_le_of_le_one_left zero_le (vi 18)).trans vn
        · simp [last,v3]
      let A := (6*H+8*(-3*e)+4*lin p L*t)/9
      let B' := -(8*shift p n*H+32*m+12*H*t+16*last p n*t+36*(E/q))/9
      have qpol : Z^2+A*Z=B' := by
        have P := chart_polynomial p n k m t s (E/q) hm (by rw [←aeq,←beq];linear_combination sq)
        change 9*Z^2+_*Z+_+_=0 at P
        dsimp [A,B']; linear_combination P/9
      have hA : w A≤ max (g^8*w H) (g^20) := by
        change w (_/9)≤_; rw [map_div₀,v9,div_one]
        apply (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
        · rw [map_mul,v6]; exact le_max_left ..
        · rw [map_mul,map_mul,w.map_neg,v8,v3,ve,mul_one,mul_one];exact (lt (by decide : 20<24)).le.trans (le_max_right ..)
        · rw [map_mul,map_mul,v4,vt];exact ((mul_le_mul_left (mul_le_of_le_one_right zero_le vj) _).trans_eq (pow_add g 16 4).symm).trans (le_max_right ..)
      have hB : w B'≤ max (w H*g^20) (g^36) := by
        change w (-_/9)≤_; rw [map_div₀,v9,div_one,w.map_neg]
        apply (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)
        · rw [map_mul,map_mul,v8,mul_comm (w H)];exact (mul_le_mul_left ((mul_le_of_le_one_right zero_le vk).trans (lt (by decide : 20<24)).le) _).trans (le_max_left ..)
        · rw [map_mul,v32];exact ((mul_le_of_le_one_right zero_le vm).trans (lt (by decide : 36<40)).le).trans (le_max_right ..)
        · rw [map_mul,map_mul,v12,vt,mul_comm (g^16),mul_assoc,←pow_add]; exact le_max_left ..
        · rw [map_mul,map_mul,v16,vt];exact ((mul_le_mul_left (mul_le_of_le_one_right zero_le vl) _).trans_eq (pow_add g 32 4).symm).trans (le_max_right ..)
        · rw [map_mul,map_div₀,vq,div_one];exact ((mul_le_of_le_one_left zero_le (vi 36)).trans (err.trans (lt (by decide : 36<48)).le)).trans (le_max_right ..)
      have result := critical_cover w g gp gl v2 e a t s H Z A B' (E/q^2) (D H) (D Z) es va vt rfl rfl qpol hA hB verr
        (by rwa [←dt]) (by rw [dz]; ring)
      rcases result with ⟨_,hh⟩|⟨_,hh⟩|⟨hz,non⟩|⟨hz,non⟩
      · exact ⟨Z,mZ,hh⟩
      · exact ⟨H,mH,hh⟩
      · exact False.elim (non (hz ▸ D.map_zero))
      · exact False.elim (non (hz ▸ D.map_zero))
    · have Wc : w s=w t^2 := by
        apply (pow_left_inj₀ zero_le zero_le (by decide : 2≠0)).mp
        rw [←map_pow,sq',w.map_add_eq_of_lt_left (by rw [Vv,map_pow];simpa only [←pow_mul] using pow_lt_pow_left₀ hi zero_le (by decide : 4≠0)),map_pow,←pow_mul]
      have s8 : g^8<w s := by rw [Wc];simpa only [←pow_mul] using pow_lt_pow_left₀ hi zero_le (by decide : 2≠0)
      refine ⟨t,mt,?_⟩; rw [map_div₀,valdt ((lt (by decide)).trans s8),Wc,pow_two,mul_div_cancel_right₀ _ (w.pos_iff.mpr tn).ne']
      exact ((lt (by decide : 4<7)).trans hi).le
  · apply xrate
    have sq : w y^2=w x^3 := by
      rw [←map_pow,curve,add_assoc,w.map_add_eq_of_lt_left,map_pow]
      apply (w.map_add _ _).trans_lt
      rw [map_mul,vb,one_mul,map_pow]
      have x3 : w x<w x^3 := by simpa only [pow_one] using pow_right_strictMono₀ hi (by decide : 1<3)
      exact max_lt x3 ((vc.trans_lt (small (by decide))).trans (hi.trans x3))
    have x2 : 1<w x^2 := one_lt_pow₀ hi (by decide)
    rw [dy,w.map_add_eq_of_lt_left (by rw [map_mul,map_pow,v3,vb,one_mul];exact x2),map_mul,v3,one_mul,map_pow]
    apply (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2≠0)).mp
    rw [sq,←pow_mul]; exact pow_le_pow_right' hi.le (by decide)
end Wave16.M93.EvenChart

end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Wave16.M93.EvenChart
variable {F L Γ : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]

/-- The centre −C/B and every witness descend to the coefficient field. -/
theorem global_upper (j : F →+* ℚ_[2]) (B C : F) (b c : ℤ_[2]) (jb : j B=(b:ℚ_[2])) (jc : j C=(c:ℚ_[2]))
    (bmod : (4:ℤ_[2])∣b-3) (cmod : (4:ℤ_[2])∣c)
    (w : Valuation L Γ) (D : Derivation F L L) (g : Γ) (gp : 0<g) (gl : g<1) (v2 : w 2=g^8)
    (base : ∀ a, w (algebraMap F L a)≤1 ↔ ‖j a‖≤1)
    (x y : L) (tx : Transcendental F x) (yn : y≠0)
    (curve : y^2=x^3+algebraMap F L B*x+algebraMap F L C) (dx : D x=2*y) (dy : D y=3*x^2+algebraMap F L B) :
    ∃ f ∈ IntermediateField.adjoin F {x,y}, g^7≤w (D f/f) := by
  let i := algebraMap F L
  obtain ⟨p,k₂,hk⟩ := choose_parity b bmod
  obtain ⟨c₂,hc⟩ := cmod
  have bu : IsUnit b := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [←PadicInt.ker_toZMod,RingHom.mem_ker,hk]
    cases p <;> simp [shortB,map_ofNat,show (8:ZMod 2)=0 by decide,show (3:ZMod 2)=1 by decide]
  have bn := PadicInt.coe_ne_zero.mpr bu.ne_zero
  have Bn : B≠0 := fun h => by rw [h,map_zero] at jb; exact bn jb.symm
  let n₂ : ℤ_[2] := -c₂*(↑(bu.unit⁻¹):ℤ_[2])
  have nn : (n₂:ℚ_[2])= -(c₂:ℚ_[2])/(b:ℚ_[2]) := by
    have u : (↑(bu.unit⁻¹):ℤ_[2])*b=1 := (congrArg (fun z : ℤ_[2] => (↑(bu.unit⁻¹):ℤ_[2])*z) bu.unit_spec).symm.trans bu.unit.inv_val
    have vv := congrArg (algebraMap ℤ_[2] ℚ_[2]) u
    change _= _ at vv
    rw [map_mul,map_one] at vv
    change ((↑(bu.unit⁻¹):ℤ_[2]):ℚ_[2])*(b:ℚ_[2])=1 at vv
    apply (eq_div_iff bn).mpr
    change (-(c₂:ℚ_[2])*(↑(bu.unit⁻¹):ℤ_[2]))*b=_
    linear_combination -(c₂:ℚ_[2])*vv
  obtain ⟨m₂,hm₂⟩ := integral_parameters p n₂ k₂
  let n := -C/B/4
  let k := (B - (if p then -1 else 3))/8
  let m := constantTerm p n k/2
  let a := 4*n
  have jn : j n=(n₂:ℚ_[2]) := by
    dsimp only [n]; rw [map_div₀,map_div₀,map_neg,map_ofNat,jc,jb,nn,hc]
    change -(4*(c₂:ℚ_[2]))/b/4= _; ring
  have jk : j k=(k₂:ℚ_[2]) := by
    cases p
    · change j ((B-3)/8)=_; rw [map_div₀,map_sub,map_ofNat,map_ofNat,jb,hk]; change (3+8*(k₂:ℚ_[2])-3)/8=_; ring
    · change j ((B-(-1))/8)=_; rw [map_div₀,map_sub,map_neg,map_one,map_ofNat,jb,hk]; change (-1+8*(k₂:ℚ_[2])-(-1))/8=_; ring
  have jm : j m=(m₂:ℚ_[2]) := by
    have E := congrArg (algebraMap ℤ_[2] ℚ_[2]) hm₂
    cases p
    · change 2*(m₂:ℚ_[2])=18*(k₂:ℚ_[2])+9*(n₂:ℚ_[2])*(3*(n₂:ℚ_[2])+ -1)+8 at E
      simp [m,constantTerm,sign,map_ofNat,jn,jk]; linear_combination -E/2
    · change 2*(m₂:ℚ_[2])=18*(k₂:ℚ_[2])+9*(n₂:ℚ_[2])*(3*(n₂:ℚ_[2])+1)+0 at E
      simp [m,constantTerm,sign,map_ofNat,jn,jk]; linear_combination -E/2
  have vB : w (i B)=1 := by
    apply le_antisymm ((base B).mpr (jb ▸ b.property))
    have h := (base B⁻¹).mpr (by rw [map_inv₀,jb,norm_inv,show ‖(b:ℚ_[2])‖=1 from PadicInt.isUnit_iff.mp bu,inv_one])
    rw [map_inv₀,map_inv₀] at h
    exact (inv_le_one₀ (w.pos_iff.mpr ((_root_.map_ne_zero i).mpr Bn))).mp h
  have v4 : w 4=g^16 := by rw [show (4:L)=2^2 by norm_num,map_pow,v2,←pow_mul]
  have vN := (base n).mpr (jn ▸ n₂.property)
  have vM := (base m).mpr (jm ▸ m₂.property)
  have vC : w (i C)≤g^16 := by
    have h := (base (C/4)).mpr (by rw [map_div₀,map_ofNat,jc,hc]; change ‖4*(c₂:ℚ_[2])/4‖≤1; simpa using c₂.property)
    rw [map_div₀,map_ofNat,map_div₀,v4,div_le_iff₀ (pow_pos gp _),one_mul] at h; exact h
  have va : w (i a)≤g^16 := by change w (i (4*n))≤_;rw [map_mul,map_ofNat,map_mul,v4];exact mul_le_of_le_one_right zero_le vN
  have err : (i a)^3+i B*i a+i C=(i a)^3 := by
    have h : a^3+B*a+C=a^3 := by dsimp [a,n]; field_simp; ring
    simpa only [map_add,map_mul,map_pow] using congrArg i h
  apply upper_witness w D g gp gl v2 p (i n) (i k) (i m) (i B) (i C) (i a) x y
  · cases p <;> simp [shortB,k,map_ofNat] <;> ring
  · change i (4*n)=_;rw [map_mul,map_ofNat]
  · cases p <;> simp [m,constantTerm,sign,map_ofNat] <;> ring
  · exact vB
  · exact vC
  · exact vN
  · exact vM
  · rw [err,map_pow];exact (pow_le_pow_left' va 3).trans_eq (pow_mul g 16 3).symm
  · exact (⊥ : IntermediateField F L).algebraMap_mem _
  · exact curve
  · exact yn
  · exact fun h => tx ((sub_eq_zero.mp h).symm ▸ isAlgebraic_algebraMap _)
  · exact dx
  · exact dy
end Wave16.M93.EvenChart

end
end

/-! ## The differential frame and the exact native threshold -/

section
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace Wave16.M93.Native
open scoped LaurentSeries IntermediateField TensorProduct
open KaehlerDifferential SharpMordellConjecture.Arithmetic
variable {F : Type} [Field F] [CharZero F]
local instance : CharZero F⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=F)).injective

theorem normalized (B C : F) (x y : F⸨X⸩) (curve : y^2=x^3+algebraMap F F⸨X⸩ B*x+algebraMap F F⸨X⸩ C)
    (yn : y≠0) (dxn : seriesD F x≠0) :
    let D := scaleD (differential x y)⁻¹ (seriesD F)
    differential x y ≠0 ∧ D x=2*y ∧ D y=3*x^2+algebraMap F F⸨X⸩ B := by
  let D := scaleD (differential x y)⁻¹ (seriesD F)
  have fn : differential x y≠0 := div_ne_zero dxn (mul_ne_zero (by norm_num) yn)
  have dx : D x=2*y := by change (seriesD F x/(2*y))⁻¹*seriesD F x=_;field_simp
  refine ⟨fn,dx,?_⟩
  have E := congrArg D curve
  simp only [map_add,D.leibniz_pow,D.leibniz,D.map_algebraMap,smul_eq_mul,mul_zero,add_zero,dx] at E
  norm_num at E
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:F⸨X⸩)≠0) yn)
  linear_combination E

theorem frame_coefficients (B C : F) (x y : F⸨X⸩) (curve : y^2=x^3+algebraMap F F⸨X⸩ B*x+algebraMap F F⸨X⸩ C)
    (yn : y≠0) (dxn : seriesD F x≠0) (u : field x y) :
    ∃ c : field x y, D F (field x y) u=c • omega x y ∧ seriesD F (u:F⸨X⸩)=(c:F⸨X⸩)*differential x y := by
  let T := field x y
  let X := xFn x y
  let Y := yFn x y
  let η := omega x y
  let δ := D F T
  let f := differential x y
  have yne : Y≠0 := fun h => yn (congrArg Subtype.val h)
  have n2 : (2:T)*Y≠0 := mul_ne_zero (by norm_num) yne
  have hx : δ X=(2*Y) • η := by change _=(2*Y) • (2*Y)⁻¹ • δ X;rw [smul_smul,mul_inv_cancel₀ n2,one_smul]
  have eq : Y^2=X^3+algebraMap F T B*X+algebraMap F T C := by apply Subtype.ext;exact curve
  have hy : δ Y=(3*X^2+algebraMap F T B) • η := by
    have E := congrArg δ eq
    simp only [map_add,δ.leibniz_pow,δ.leibniz,δ.map_algebraMap,smul_zero,add_zero,hx] at E
    have e : (2*Y) • δ Y=(2*Y) • ((3*X^2+algebraMap F T B) • η) := by linear_combination (norm := module) E
    exact (smul_right_injective _ n2) e
  obtain ⟨fn,dx,dy⟩ := normalized B C x y curve yn dxn
  have coeff (a c : F⸨X⸩) (hd : scaleD f⁻¹ (seriesD F) a=c) : seriesD F a=c*f := by
    change f⁻¹*seriesD F a=c at hd; rw [←hd];change f≠0 at fn;field_simp [fn]
  let P (v : F⸨X⸩) (hv : v∈T) := ∃ c : T, δ ⟨v,hv⟩=c • η ∧ seriesD F v=(c:F⸨X⸩)*f
  apply IntermediateField.adjoin_induction F (p:=P) (x:=u.val) (h:=u.property)
  · intro v hv
    rcases hv with eqx|eqy
    · change v=x at eqx;subst v; exact ⟨2*Y,hx,coeff _ _ dx⟩
    · change v=y at eqy;subst v; exact ⟨3*X^2+algebraMap F T B,hy,coeff _ _ dy⟩
  · intro a;exact ⟨0,by change δ (algebraMap F T a)=_;rw [δ.map_algebraMap,zero_smul],
      by rw [(seriesD F).map_algebraMap];change 0=0*f;rw [zero_mul]⟩
  · rintro a b ha hb ⟨c,dc,ec⟩ ⟨v,dv,ev⟩
    exact ⟨c+v,by change δ ((⟨a,ha⟩:T)+⟨b,hb⟩)=_;rw [map_add,dc,dv,add_smul],
      by change seriesD F (a+b)=((c:F⸨X⸩)+(v:F⸨X⸩))*f;rw [map_add,ec,ev,add_mul]⟩
  · rintro a ha ⟨c,dc,ec⟩
    let b : T := ⟨a,ha⟩
    refine ⟨-b⁻¹^2*c,?_,?_⟩
    · change δ b⁻¹=_;rw [δ.leibniz_inv,dc,smul_smul]
    · change seriesD F a⁻¹=(-(a⁻¹^2)*(c:F⸨X⸩))*f
      rw [(seriesD F).leibniz_inv,smul_eq_mul,ec,mul_assoc]
  · rintro a b ha hb ⟨c,dc,ec⟩ ⟨v,dv,ev⟩
    let A : T := ⟨a,ha⟩
    let B : T := ⟨b,hb⟩
    refine ⟨A*v+B*c,?_,?_⟩
    · change δ (A*B)=_;rw [δ.leibniz,dc,dv,smul_smul,smul_smul,add_smul]
    · change seriesD F (a*b)=(a*(v:F⸨X⸩)+b*(c:F⸨X⸩))*f
      rw [(seriesD F).leibniz,smul_eq_mul,smul_eq_mul,ec,ev];ring

theorem logarithmic_of_integral (B C : F) (x y : F⸨X⸩) (curve : y^2=x^3+algebraMap F F⸨X⸩ B*x+algebraMap F F⸨X⸩ C)
    (yn : y≠0) (dxn : seriesD F x≠0) (m n : ℕ) (v : AbsoluteValue F ℝ)
    (h : MilnorWood.IsIntegralForm m (ring x y) ((n:F⸨X⸩)*differential x y^m) v) : logTest x y m n v := by
  intro O base
  let T := field x y
  obtain ⟨V,eq⟩ := ValuedChart.extend_place O.valuation T.val.toRingHom
  have restrict (a : F) : algebraMap F F⸨X⸩ a∈V ↔ v a≤1 := by
    rw [←base,←V.valuation_le_one_iff,←O.valuation_le_one_iff]
    have E := (eq (algebraMap F T a) 1).symm
    simp only [Valuation.comap_apply,map_one] at E
    exact E
  obtain ⟨u,hu,le⟩ := h V restrict
  have mem : u∈T.toSubfield := by rwa [field_eq]
  let b : T := ⟨u,mem⟩
  obtain ⟨c,dc,ec⟩ := frame_coefficients B C x y curve yn dxn b
  let l := b⁻¹*c
  have E : LaurentSeries.derivative F u/u=(l:F⸨X⸩)*differential x y := by
    change seriesD F (b:F⸨X⸩)/(b:F⸨X⸩)=((b:F⸨X⸩)⁻¹*(c:F⸨X⸩))*_;rw [ec];ring
  rw [E,map_mul,map_mul,map_pow,mul_pow] at le
  have pos := V.valuation.pos_iff.mpr (normalized B C x y curve yn dxn).1
  have le' := (mul_le_mul_iff_left₀ (pow_pos pos m)).mp le
  rw [←map_pow] at le'
  have nk : O.valuation (n:T)≤O.valuation (l^m) := (eq _ _).mpr (by change V.valuation (n:F⸨X⸩)≤V.valuation ((l:F⸨X⸩)^m);exact le')
  obtain ⟨a,ea⟩ := (O.valuation_le_iff _ _).mp nk
  refine ⟨a,a.property,b,?_⟩
  have ex : b⁻¹ • D F T b=l • omega x y := by rw [dc,smul_smul]
  have H (z : ⨂[T]^m Ω[T⁄F]) : (a:T) • (l^m) • z=((a:T)*l^m) • z :=
    @smul_smul T _ inferInstance (PiTensorProduct.instModule.toMulAction) _ _ z
  rw [ex,SharpMordellP1.power_smul F m l _,H,ea]
end Wave16.M93.Native

end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Wave16.M93.Stratum
open scoped LaurentSeries IntermediateField
open SharpMordellConjecture.Arithmetic Native ValuedChart
variable {F : Type} [Field F] [CharZero F]
local instance (K : Type) [Field K] [CharZero K] : CharZero K⸨X⸩ :=
  charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=K)).injective

private theorem threshold_upper (j : F →+* Q₂) (v : AbsoluteValue F ℝ) (agree : ∀ a,v a=‖j a‖)
    (B C : F) (b c : Z₂) (jb : j B=b) (jc : j C=c) (hb : (4:Z₂)∣b-3) (hc : (4:Z₂)∣c)
    (x y : F⸨X⸩) (curve : y^2=x^3+algebraMap F F⸨X⸩ B*x+algebraMap F F⸨X⸩ C)
    (yn : y≠0) (xn : seriesD F x≠0) (m k : ℕ) (ok : 7*m≤8*k) :
    MilnorWood.IsIntegralForm m (Native.ring x y) ((2:F⸨X⸩)^k*differential x y^m) v := by
  intro V base
  let L := F⸨X⸩
  let D := scaleD (differential x y)⁻¹ (seriesD F)
  obtain ⟨fn,dx,dy⟩ := normalized B C x y curve yn xn
  obtain ⟨O,ev⟩ := extend_place V.valuation (algebraMap L (AlgebraicClosure L))
  let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
  have restr (a : F) : w (algebraMap F L a)≤1 ↔ ‖j a‖≤1 := by
    rw [←agree,←base,←V.valuation_le_one_iff]
    simpa only [map_one] using (ev (algebraMap F L a) 1).symm
  have small : w 2<1 := by
    have H := restr ((2:F)⁻¹)
    simp only [map_inv₀,map_ofNat,norm_inv,show ‖(2:Q₂)‖=(2:ℝ)⁻¹ from Padic.norm_p,inv_inv] at H
    have inv : 1<(w 2)⁻¹ := lt_of_not_ge (fun h => (by norm_num : ¬ (2:ℝ)≤1) (H.mp h))
    exact (one_lt_inv₀ (w.pos_iff.mpr (by norm_num : (2:L)≠0))).mp inv
  obtain ⟨ρ,er⟩ := IsAlgClosed.exists_pow_nat_eq (2:AlgebraicClosure L) (by decide : 0<8)
  let g := O.valuation ρ
  have v2 : w 2=g^8 := by change O.valuation _=_;rw [map_ofNat,←er,map_pow]
  have gp : 0<g := O.valuation.pos_iff.mpr (by rintro rfl;norm_num at er)
  have gl : g<1 := lt_of_not_ge fun h => small.not_ge (v2 ▸ one_le_pow_of_one_le' h 8)
  have tx := transcendental_of_deriv (algebraD D) (u:=x) (dx.trans_ne (mul_ne_zero (by norm_num) yn))
  obtain ⟨u,hu,h⟩ := EvenChart.global_upper j B C b c jb jc hb hc w (algebraD D) g gp gl v2 restr x y tx yn curve dx dy
  change g^7≤w (D u/u) at h
  have hcoeff : w ((2:L)^k)≤w (D u/u)^m := by
    rw [map_pow,v2,←pow_mul]
    exact ((pow_right_strictAnti₀ gp gl).antitone ok).trans (by simpa only [←pow_mul] using pow_le_pow_left' h m)
  have ed : LaurentSeries.derivative F u/u=D u/u*differential x y := by
    change seriesD F u/u=((differential x y)⁻¹*seriesD F u)/u*differential x y
    field_simp
  refine ⟨u,(field_eq x y) ▸ hu,?_⟩
  rw [←map_pow]
  apply (ev _ _).mpr
  change w (_*_ ^m)≤w ((LaurentSeries.derivative F u/u)^m)
  rw [ed,map_pow,map_mul,map_mul,map_pow,mul_pow]
  rw [map_pow] at hcoeff ⊢
  exact mul_le_mul_left hcoeff _

private theorem threshold_lower (j : F →+* Q₂) (v : AbsoluteValue F ℝ) (agree : ∀ a,v a=‖j a‖)
    (B C : F) (b c : Z₂) (jb : j B=b) (jc : j C=c) (hb : (4:Z₂)∣b-3) (hc : (4:Z₂)∣c)
    (x y : F⸨X⸩) (curve : y^2=x^3+algebraMap F F⸨X⸩ B*x+algebraMap F F⸨X⸩ C)
    (yn : y≠0) (xn : seriesD F x≠0) (m k : ℕ) (bad : 8*k<7*m) :
    ¬ MilnorWood.IsIntegralForm m (Native.ring x y) ((2:F⸨X⸩)^k*differential x y^m) v := by
  let := j.toAlgebra
  let J := RemainingDiscForms.seriesMap j
  have constant (d : F) : J (algebraMap F F⸨X⸩ d)=algebraMap Q₂ Q₂⸨X⸩ (j d) := RemainingDiscForms.mapped_constant d
  have der (u : F⸨X⸩) : seriesD Q₂ (J u)=J (seriesD F u) := RemainingDiscForms.mapped_derivative u
  have eq : (J y)^2=(J x)^3+algebraMap Q₂ Q₂⸨X⸩ (b:Q₂)*J x+algebraMap Q₂ Q₂⸨X⸩ (c:Q₂) := by
    simpa only [map_pow,map_mul,map_add,constant,jb,jc] using congrArg J curve
  let D := scaleD (differential (J x) (J y))⁻¹ (seriesD Q₂)
  obtain ⟨_,dx,dy⟩ := normalized (b:Q₂) (c:Q₂) (J x) (J y) eq ((_root_.map_ne_zero J).mpr yn)
    ((der x).trans_ne ((_root_.map_ne_zero J).mpr xn))
  have tx := transcendental_of_deriv (algebraD D) (u:=J x) (dx.trans_ne (mul_ne_zero (by norm_num) ((_root_.map_ne_zero J).mpr yn)))
  obtain ⟨O,g,gp,gl,v2,res,rates⟩ := EvenChart.local_lower b c hb hc (algebraD D) (J x) (J y) tx eq dx dy
  let W := O.valuation.comap (algebraMap Q₂⸨X⸩ (AlgebraicClosure Q₂⸨X⸩))
  let w := W.comap J
  have restr (a : F) : w (algebraMap F F⸨X⸩ a)≤1 ↔ v a≤1 := by
    change W (J (algebraMap F F⸨X⸩ a))≤1 ↔ _;rw [constant,agree];exact res _
  have jm (u : F⸨X⸩) (h : u∈field x y) : J u∈field (J x) (J y) := by
    let A := field (J x) (J y)
    let T := A.toSubfield.comap J
    let S : IntermediateField F F⸨X⸩ := { T with algebraMap_mem' a := by change J _∈A;rw [constant];exact A.algebraMap_mem _ }
    have sub : field x y≤S := IntermediateField.adjoin_le_iff.mpr (fun u hu => by
      rcases hu with h|h
      · change J u∈A;rw [h];exact IntermediateField.subset_adjoin _ _ (by simp)
      · change u=y at h;change J u∈A;rw [h];exact IntermediateField.subset_adjoin _ _ (by simp))
    exact sub h
  have fd : J (differential x y)=differential (J x) (J y) := by simp only [differential,map_div₀,map_mul,map_ofNat,der]
  have bound (u : F⸨X⸩) (hu : u∈field x y) :
      w (scaleD (differential x y)⁻¹ (seriesD F) u/u)≤g^7 := by
    change W (J ((differential x y)⁻¹*seriesD F u/u))≤_
    rw [map_div₀,map_mul,map_inv₀,fd,←der]; exact rates _ (jm u hu)
  have cut : (g^7)^m<w ((2^k:ℕ):F⸨X⸩) := by
    change _<W (J _);rw [Nat.cast_pow,Nat.cast_ofNat,map_pow,map_ofNat,map_pow,v2,←pow_mul,←pow_mul]
    exact pow_right_strictAnti₀ gp gl bad
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using reject x y m (2^k) v w restr (normalized B C x y curve yn xn).1 (g^7) bound cut

/-- Sharp closed threshold for every tensor degree, at the literal two archive predicates.
The field may be the rationals or the 2-adic completion. -/
theorem universal_threshold (j : F →+* Q₂) (v : AbsoluteValue F ℝ) (agree : ∀ a,v a=‖j a‖)
    (B C : F) (b c : Z₂) (jb : j B=b) (jc : j C=c) (hb : (4:Z₂)∣b-3) (hc : (4:Z₂)∣c)
    (x y : F⸨X⸩) (curve : y^2=x^3+algebraMap F F⸨X⸩ B*x+algebraMap F F⸨X⸩ C)
    (yn : y≠0) (xn : seriesD F x≠0) (m k : ℕ) :
    (MilnorWood.IsIntegralForm m (Native.ring x y) ((2:F⸨X⸩)^k*differential x y^m) v ↔ 7*m≤8*k) ∧
    (logTest x y m (2^k) v ↔ 7*m≤8*k) := by
  have iff : MilnorWood.IsIntegralForm m (Native.ring x y) ((2:F⸨X⸩)^k*differential x y^m) v ↔ 7*m≤8*k :=
    ⟨fun h => le_of_not_gt (fun bad => threshold_lower j v agree B C b c jb jc hb hc x y curve yn xn m k bad h),
     threshold_upper j v agree B C b c jb jc hb hc x y curve yn xn m k⟩
  refine ⟨iff,fun h => iff.mp ?_,fun h => logarithmic_of_integral B C x y curve yn xn m (2^k) v ?_⟩
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using integral_of_logarithmic x y m (2^k) v h
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using iff.mpr h
end Wave16.M93.Stratum

end
end

section
open SharpMordellConjecture.Arithmetic
open scoped LaurentSeries
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace Wave16.M93.Stratum
open Native

/-- Integer short models in both parity classes, in explicit Laurent coordinates. -/
theorem rational_stratum (B C : ℤ) (hb : (4:ℤ)∣B-3) (hc : (4:ℤ)∣C) (m k : ℕ) :
    let x := chartX ℚ
    let y := chartY (B:ℚ) (C:ℚ)
    (MilnorWood.IsIntegralForm m (Native.ring x y) ((2:ℚ⸨X⸩)^k*differential x y^m) (Rat.AbsoluteValue.padic 2) ↔ 7*m≤8*k) ∧
    (logTest x y m (2^k) (Rat.AbsoluteValue.padic 2) ↔ 7*m≤8*k) := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  obtain ⟨eq,yn,xn⟩ := laurent_model (B:ℚ) (C:ℚ)
  exact universal_threshold (algebraMap ℚ Q₂) _ (fun a => by rw [Rat.AbsoluteValue.padic_eq_padicNorm]; exact (Padic.eq_padicNorm a).symm)
    (B:ℚ) (C:ℚ) (B:Z₂) (C:Z₂) (by simp) (by simp) ⟨b,by exact_mod_cast hb⟩ ⟨c,by exact_mod_cast hc⟩ _ _ eq yn xn m k

theorem local_stratum (B C : Z₂) (hb : (4:Z₂)∣B-3) (hc : (4:Z₂)∣C) (m k : ℕ) :
    let x := chartX Q₂
    let y := chartY (B:Q₂) (C:Q₂)
    (MilnorWood.IsIntegralForm m (Native.ring x y) ((2:Q₂⸨X⸩)^k*differential x y^m) EvenChart.abs₂ ↔ 7*m≤8*k) ∧
    (logTest x y m (2^k) EvenChart.abs₂ ↔ 7*m≤8*k) := by
  obtain ⟨eq,yn,xn⟩ := laurent_model (B:Q₂) (C:Q₂)
  exact universal_threshold (RingHom.id Q₂) _ (fun _ => rfl) (B:Q₂) (C:Q₂) B C rfl rfl hb hc _ _ eq yn xn m k

def fourthTests (B C : ℤ) : Prop :=
  let x := chartX ℚ
  let y := chartY (B:ℚ) (C:ℚ)
  let I := fun (n : ℚ⸨X⸩) => MilnorWood.IsIntegralForm 4 (Native.ring x y) (n*differential x y^4) (Rat.AbsoluteValue.padic 2)
  let L := fun n => logTest x y 4 n (Rat.AbsoluteValue.padic 2)
  ¬ I 8 ∧ I 16 ∧ ¬ L 8 ∧ L 16

theorem fourth_threshold (B C : ℤ) (hb : (4:ℤ)∣B-3) (hc : (4:ℤ)∣C) : fourthTests B C := by
  obtain ⟨lo,lo'⟩ := rational_stratum B C hb hc 4 3
  obtain ⟨hi,hi'⟩ := rational_stratum B C hb hc 4 4
  let : CharZero ℚ⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=ℚ)).injective
  exact ⟨by simpa only [show (2:ℚ⸨X⸩)^3=8 by norm_num] using lo.not.mpr (by decide),
    by simpa only [show (2:ℚ⸨X⸩)^4=16 by norm_num] using hi.mpr (by decide),lo'.not.mpr (by decide),hi'.mpr (by decide)⟩

theorem benchmark_curves : fourthTests (-1) 4 ∧ fourthTests (-1) 256 ∧ fourthTests 3 8 :=
  ⟨fourth_threshold _ _ (by decide) (by decide),fourth_threshold _ _ (by decide) (by decide),
    fourth_threshold _ _ (by decide) (by decide)⟩
end Wave16.M93.Stratum

end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open scoped LaurentSeries TensorProduct
open KaehlerDifferential
open SharpMordellConjecture.Arithmetic
namespace Wave16.M93.Stratum
open Native

private theorem scale_integral {F : Type} [Field F] (m : ℕ) (A : Subalgebra F F⸨X⸩)
    (ω : F⸨X⸩) (v : AbsoluteValue F ℝ) (a : F) (ha : v a≤1)
    (h : MilnorWood.IsIntegralForm m A ω v) :
    MilnorWood.IsIntegralForm m A (algebraMap F F⸨X⸩ a*ω) v := by
  intro O base
  obtain ⟨u,hu,e⟩ := h O base
  refine ⟨u,hu,?_⟩
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le ((O.valuation_le_one_iff _).mpr ((base _).mpr ha))).trans e

private theorem tensor_assoc {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ)
    (a b : K) (ω : ⨂[K]^m Ω[K⁄F]) : a • b • ω=(a*b) • ω :=
  @smul_smul K _ inferInstance PiTensorProduct.instModule.toMulAction a b ω

private theorem scale_log {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ)
    (ω : ⨂[K]^m Ω[K⁄F]) (v : AbsoluteValue F ℝ) (a : F) (ha : v a≤1)
    (h : SmoothCurve.IsLogarithmic ω v) :
    SmoothCurve.IsLogarithmic ((algebraMap F K a) • ω) v := by
  intro W base
  obtain ⟨c,hc,u,e⟩ := h W base
  refine ⟨algebraMap F K a*c,W.toSubring.mul_mem ((base _).mpr ha) hc,u,?_⟩
  rw [e]
  exact (@smul_smul K _ _ PiTensorProduct.instModule.toMulAction _ _ _)

/-- For every 2-adic integer coefficient, each native degree-m test cuts out exactly
the coefficient ideal of the graded ring. Units and the zero coefficient are included. -/
theorem local_coefficient_lattice (B C a : Z₂) (hb : (4:Z₂)∣B-3) (hc : (4:Z₂)∣C) (m : ℕ) :
    let x := chartX Q₂
    let y := chartY (B:Q₂) (C:Q₂)
    let K := Native.field x y
    (MilnorWood.IsIntegralForm m (Native.ring x y)
      (algebraMap Q₂ Q₂⸨X⸩ (a:Q₂)*differential x y^m) EvenChart.abs₂ ↔
      (2:Z₂)^Wave16.LaneA.wildOrder m∣a) ∧
    (SmoothCurve.IsLogarithmic (algebraMap Q₂ K (a:Q₂) • SmoothCurve.power Q₂ m (omega x y)) EvenChart.abs₂ ↔
      (2:Z₂)^Wave16.LaneA.wildOrder m∣a) := by
  let x := chartX Q₂
  let y := chartY (B:Q₂) (C:Q₂)
  let K := Native.field x y
  let I (b : Z₂) := MilnorWood.IsIntegralForm m (Native.ring x y)
    (algebraMap Q₂ Q₂⸨X⸩ (b:Q₂)*differential x y^m) EvenChart.abs₂
  let S (b : Z₂) := SmoothCurve.IsLogarithmic (algebraMap Q₂ K (b:Q₂) • SmoothCurve.power Q₂ m (omega x y)) EvenChart.abs₂
  change (I a ↔ _) ∧ (S a ↔ _)
  rcases eq_or_ne a 0 with rfl|ha
  · simp only [dvd_zero,iff_true]
    constructor
    · intro O _
      exact ⟨0,Subfield.zero_mem _,by simp⟩
    · intro W _
      exact ⟨0,W.zero_mem,0,by simp⟩
  let k := a.valuation
  let u := PadicInt.unitCoeff ha
  have e : a=(u:Z₂)*2^k := PadicInt.unitCoeff_spec ha
  have unit_iff (P : Z₂ → Prop) (scale : ∀ b c : Z₂,P b → P (c*b)) :
      P a ↔ P (2^k) := by
    constructor
    · intro h
      have H := scale a (↑u⁻¹) h
      rwa [e,←mul_assoc,Units.inv_mul,one_mul] at H
    · intro h;rw [e];exact scale _ _ h
  have vi := unit_iff I (by
    intro b c h
    have E := scale_integral m (Native.ring x y) _ EvenChart.abs₂ (c:Q₂) (PadicInt.norm_le_one c) h
    simpa only [I,PadicInt.coe_mul,map_mul,mul_assoc] using E)
  have vs := unit_iff S (by
    intro b c h
    have E := scale_log m _ EvenChart.abs₂ (c:Q₂) (PadicInt.norm_le_one c) h
    change SmoothCurve.IsLogarithmic ((algebraMap Q₂ K _) • ((algebraMap Q₂ K _) • SmoothCurve.power Q₂ m (omega x y))) _ at E
    rw [tensor_assoc (F:=Q₂) (K:=K) m] at E
    simpa only [S,PadicInt.coe_mul,map_mul] using E)
  have dvd : (2:Z₂)^Wave16.LaneA.wildOrder m∣a ↔ 7*m≤8*k := by
    change (((2:ℕ):Z₂)^_∣a) ↔ _
    rw [←Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ ha]
    exact Wave16.LaneA.wildOrder_le_iff m k
  obtain ⟨vI,vL⟩ := local_stratum B C hb hc m k
  refine ⟨vi.trans ((Iff.trans ?_ vI).trans dvd.symm),vs.trans ((Iff.trans ?_ vL).trans dvd.symm)⟩
  · simp only [I,PadicInt.coe_pow,show ((2:Z₂):Q₂)=2 from rfl,map_pow,map_ofNat,x,y]
  · simp only [S,logTest,PadicInt.coe_pow,show ((2:Z₂):Q₂)=2 from rfl,map_pow,map_ofNat,Nat.cast_pow,Nat.cast_ofNat,x,y,K]

end Wave16.M93.Stratum

end
end

section
set_option autoImplicit false
noncomputable section
namespace Wave16.M93.Stratum
open Polynomial Native WeierstrassCurve SzpiroConjecture.Corollaries.ConductorCount
open scoped Polynomial LaurentSeries
open SharpMordellConjecture.Arithmetic

/-- The two native coefficient tests define the same polynomial subring over every model in the disc. -/
theorem native_graded_ring (B C : Z₂) (hb : (4:Z₂)∣B-3) (hc : (4:Z₂)∣C) (f : Z₂[X]) :
    let x := chartX Q₂
    let y := chartY (B:Q₂) (C:Q₂)
    let K := Native.field x y
    (f ∈ RootStack.gradedMap.range ↔ ∀ m, MilnorWood.IsIntegralForm m (Native.ring x y)
        (algebraMap Q₂ Q₂⸨X⸩ ((f.coeff m:Z₂):Q₂)*differential x y^m) EvenChart.abs₂) ∧
    (f ∈ RootStack.gradedMap.range ↔ ∀ m, SmoothCurve.IsLogarithmic
        (algebraMap Q₂ K ((f.coeff m:Z₂):Q₂) • SmoothCurve.power Q₂ m (omega x y)) EvenChart.abs₂) := by
  dsimp only
  rw [RootStack.graded_membership]
  exact ⟨forall_congr' (fun m => (local_coefficient_lattice B C _ hb hc m).1.symm),
    forall_congr' (fun m => (local_coefficient_lattice B C _ hb hc m).2.symm)⟩

/-- Scale one preserves the invariant differential in the short chart supplied by classification. -/
theorem tate_stratum (W : WeierstrassCurve Z₂) (h : IsTateForm W .typeIII) (vd : W.Δ.valuation=6) :
    ∃ (B C : Z₂) (T : VariableChange Z₂), T.u=1 ∧ T • W=short B C ∧
      (4:Z₂)∣B-3 ∧ (4:Z₂)∣C ∧ ∀ m k : ℕ,
      let x := chartX Q₂
      let y := chartY (B:Q₂) (C:Q₂)
      (MilnorWood.IsIntegralForm m (Native.ring x y) ((2:Q₂⸨X⸩)^k*differential x y^m) EvenChart.abs₂ ↔ 7*m≤8*k) ∧
      (logTest x y m (2^k) EvenChart.abs₂ ↔ 7*m≤8*k) := by
  obtain ⟨B,C,T,scale,eq,hb,hc⟩ := short_normal_form W h vd
  exact ⟨B,C,T,scale,eq,hb,hc,local_stratum B C hb hc⟩

end Wave16.M93.Stratum

end
end

/-! ## A genuine finite good-reduction extension -/

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Wave16.M93.Quartic
open Native SharpMordellConjecture.Arithmetic
open scoped LaurentSeries IntermediateField
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]

omit [CharZero K] in
/-- In the good chart, X supplies the witness at an integral centre and Z at a pole. -/
theorem good_cover (w : Valuation K Γ) (v2 : w 2<1) (a b X Z : K) (va : w a<1) (vb : w b=1)
    (eq : Z^2+a*X*Z+b*Z=X^3) (xn : X≠0) :
    1≤w ((2*Z+a*X+b)/X) ∨ 1≤w ((3*X^2-a*Z)/Z) := by
  have v3 : w 3=1 := by rw [show (3:K)=1+2 by norm_num,w.map_add_eq_of_lt_left (by rwa [map_one]),map_one]
  have quad : Z^2+(a*X+b)*Z=X^3 := by linear_combination eq
  have bound {R : Γ} (h : w (a*X+b)≤R) (h' : w X^3≤R^2) : w Z≤R := by
    by_contra! H
    have E := congrArg w quad
    rw [w.map_add_eq_of_lt_left (by rw [map_mul,map_pow,pow_two];exact mul_lt_mul_of_pos_right (h.trans_lt H) (zero_le.trans_lt H)),map_pow,map_pow] at E
    exact (pow_lt_pow_left₀ H zero_le (by decide : 2≠0)).not_ge (E ▸ h')
  rcases le_or_gt (w X) 1 with h|h
  · have ax : w (a*X)<1 := by rw [map_mul];exact (mul_le_of_le_one_right zero_le h).trans_lt va
    have z1 := bound (R:=1) ((w.map_add _ _).trans (max_le ax.le vb.le)) (by rw [one_pow];exact pow_le_one' h _)
    left;rw [map_div₀,one_le_div₀ (w.pos_iff.mpr xn),w.map_add_eq_of_lt_right,vb]
    · exact h
    · rw [vb];exact (w.map_add _ _).trans_lt (max_lt (by rw [map_mul];exact (mul_le_of_le_one_right zero_le z1).trans_lt v2) ax)
  · have x2 : w X≤w X^2 := by simpa using pow_le_pow_right' h.le (by decide : 1≤2)
    have z2 := bound (R:=w X^2) ((w.map_add _ _).trans (max_le (by rw [map_mul];exact (mul_le_of_le_one_left zero_le va.le).trans x2)
      (vb.le.trans (h.le.trans x2)))) (by rw [←pow_mul];exact pow_le_pow_right' h.le (by decide))
    have zn : Z≠0 := by rintro rfl; exact xn (by simpa using eq.symm)
    right;rw [map_div₀,one_le_div₀ (w.pos_iff.mpr zn),sub_eq_add_neg,w.map_add_eq_of_lt_left,map_mul,v3,one_mul,map_pow]
    · exact z2
    · rw [w.map_neg,map_mul,map_mul,v3,one_mul,map_pow]
      exact (mul_lt_of_lt_one_left (w.pos_iff.mpr zn) va).trans_le z2

variable {F : Type} [Field F] [CharZero F]
local instance : CharZero F⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=F)).injective

theorem good_reduction_accepts (v : AbsoluteValue F ℝ) (v2 : v 2<1) (t u r l : F)
    (ht : t^4=2) (hu : u^2=2) (hr : 3*r^4-6*r^2-1=0) (hl : l^2=r^3-r)
    (x y : F⸨X⸩) (curve : y^2=x^3-2*x) (yn : y≠0) (dxn : seriesD F x≠0) :
    MilnorWood.IsIntegralForm 4 (Native.ring x y) (8*differential x y^4) v ∧ logTest x y 4 8 v := by
  let L := F⸨X⸩
  let i := algebraMap F L
  let T := i t
  let U := i u
  let R := i r
  let A := i l
  let S := (3*R^2-1)/(2*A)
  have t4 : T^4=2 := by simpa only [map_pow,map_ofNat] using congrArg i ht
  have u2 : U^2=2 := by simpa only [map_pow,map_ofNat] using congrArg i hu
  have r4 : 3*R^4-6*R^2-1=0 := by simpa only [map_pow,map_mul,map_ofNat,map_sub,map_one,map_zero] using congrArg i hr
  have a2 : A^2=R^3-R := by simpa only [map_pow,map_sub] using congrArg i hl
  have tn : T≠0 := by rintro z;rw [z] at t4;norm_num at t4
  have un : U≠0 := by rintro z;rw [z] at u2;norm_num at u2
  let X := (x/T^2-R)/U^2
  let Z := (y/T^3-A-S*U^2*X)/U^3
  let f := differential x y
  let G := T*U*f
  let a := (good U R A).a₁
  let b := (good U R A).a₃
  have oldX : R+U^2*X=x/T^2 := by dsimp only [X]; rw [mul_div_cancel₀ _ (pow_ne_zero _ un)]; ring
  have oldY : A+S*U^2*X+U^3*Z=y/T^3 := by dsimp only [Z]; rw [mul_div_cancel₀ _ (pow_ne_zero _ un)]; ring
  have e1 := (rescale T (x/T^2) (y/T^3) t4).1.mp (by
    rw [show T^3*(y/T^3)=y by field_simp,show T^2*(x/T^2)=x by field_simp,curve])
  have weq : Z^2+a*X*Z+b*Z=X^3 := (good_model U R A u2 r4 a2).2.1 X Z |>.mp (by rw [oldX,oldY,e1])
  have canonical : y^2=x^3+i (-2)*x+i 0 := by simp [map_ofNat,curve];ring
  obtain ⟨fn,dx,_⟩ := normalized (-2:F) 0 x y canonical yn dxn
  let d := scaleD f⁻¹ (seriesD F)
  let D := scaleD (T*U)⁻¹ d
  have dt (n : ℕ) : d (T^n)=0 := by rw [d.leibniz_pow,d.map_algebraMap];simp
  have du (n : ℕ) : d (U^n)=0 := by rw [d.leibniz_pow,d.map_algebraMap];simp
  have dxg : D X=2*Z+a*X+b := by
    change (T*U)⁻¹*d ((x/T^2-R)/U^2)=_
    rw [d.leibniz_div,map_sub,d.leibniz_div,d.map_algebraMap,dt,du]
    change d x=2*y at dx
    rw [dx];simp only [smul_eq_mul,mul_zero,sub_zero];dsimp only [a,b,good,Z,S];field_simp [tn,un];ring
  have den : 2*Z+a*X+b=2*(y/T^3)/U^3 := by dsimp only [Z,a,b,good,S];field_simp [un];ring
  have nz := den.trans_ne (div_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero yn (pow_ne_zero _ tn))) (pow_ne_zero _ un))
  have xn : X≠0 := fun z => nz (dxg.symm.trans (z ▸ D.map_zero))
  have d0a : D a=0 := by
    have e : a=i ((good u r l).a₁) := by simp [a,good,U,R,A,i,map_ofNat]
    rw [e,D.map_algebraMap]
  have d0b : D b=0 := by
    have e : b=i ((good u r l).a₃) := by simp [b,good,U,A,i,map_ofNat]
    rw [e,D.map_algebraMap]
  have dzg : D Z=3*X^2-a*Z := by
    have E := congrArg D weq
    simp only [map_add,D.leibniz,D.leibniz_pow,smul_eq_mul,d0a,d0b,mul_zero,add_zero,dxg] at E
    norm_num at E
    apply mul_left_cancel₀ nz
    linear_combination E
  have g4 : 8*f^4=G^4 := by dsimp [G];rw [mul_pow,mul_pow,t4,show U^4=4 by rw [show U^4=(U^2)^2 by ring,u2];norm_num];ring
  have ok : MilnorWood.IsIntegralForm 4 (Native.ring x y) (8*f^4) v := by
    intro O base
    let w := O.valuation
    have wd : w 2<1 := by
      have H := base ((2:F)⁻¹)
      rw [←O.valuation_le_one_iff,map_inv₀,map_ofNat,map_inv₀,map_inv₀] at H
      have inv : 1<(w 2)⁻¹ := lt_of_not_ge fun h => (one_lt_inv₀ (v.pos (by norm_num))).mpr v2 |>.not_ge (H.mp h)
      exact (one_lt_inv₀ (w.pos_iff.mpr (by norm_num))).mp inv
    obtain ⟨va,vb,_⟩ := good_integral w wd U R A u2 r4 a2
    let K := Native.field x y
    have mem (c : F) : i c∈K := K.algebraMap_mem c
    have mX : X∈K := K.div_mem (K.sub_mem (K.div_mem (xFn x y).property (K.toSubfield.pow_mem (mem t) 2)) (mem r)) (K.toSubfield.pow_mem (mem u) 2)
    have mS : S∈K := K.div_mem (K.sub_mem (K.mul_mem (natCast_mem K 3) (K.toSubfield.pow_mem (mem r) 2)) K.one_mem) (K.mul_mem (natCast_mem K 2) (mem l))
    have mZ : Z∈K := K.div_mem (K.sub_mem (K.sub_mem (K.div_mem (yFn x y).property (K.toSubfield.pow_mem (mem t) 3)) (mem l))
      (K.mul_mem (K.mul_mem mS (K.toSubfield.pow_mem (mem u) 2)) mX)) (K.toSubfield.pow_mem (mem u) 3)
    have take (z : L) (mz : z∈K) (unit : 1≤w (D z/z)) : ∃ z∈Subfield.closure (Native.ring x y:Set L),
        w (8*f^4)≤w (LaurentSeries.derivative F z/z)^4 := by
      have E : LaurentSeries.derivative F z/z=G*(D z/z) := by
        change seriesD F z/z=T*U*f*((T*U)⁻¹*(f⁻¹*seriesD F z)/z)
        change f≠0 at fn;field_simp [fn,tn,un]
      refine ⟨z,(field_eq x y) ▸ mz,?_⟩
      rw [g4,E,map_pow,w.map_mul G (D z/z),mul_pow]
      exact le_mul_of_one_le_right zero_le (one_le_pow_of_one_le' unit 4)
    rcases good_cover w wd a b X Z va vb weq xn with hu|hu
    · apply take X mX; rwa [dxg]
    · apply take Z mZ; rwa [dzg]
  exact ⟨ok,logarithmic_of_integral (-2:F) 0 x y canonical yn dxn 4 8 v ok⟩
end Wave16.M93.Quartic

end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace Wave16.M93.Quartic
open Native SharpMordellConjecture.Arithmetic
open scoped LaurentSeries IntermediateField

theorem fourth_pullback {K : Type} [Field K] [CharZero K] (t u r l X Z dX : K)
    (ht : t^4=2) (hu : u^2=2) :
    let s := (3*r^2-1)/(2*l)
    8*((t^2*u^2*dX)/(2*t^3*(l+s*u^2*X+u^3*Z)))^4 =
      (dX/(2*Z+(2*s/u)*X+(2*l/u^3)))^4 := by
  let s := (3*r^2-1)/(2*l)
  have tn : t≠0 := by intro e;rw [e] at ht;norm_num at ht
  have un : u≠0 := by intro e;rw [e] at hu;norm_num at hu
  let den := 2*Z+(2*s/u)*X+2*l/u^3
  have e : 2*t^3*(l+s*u^2*X+u^3*Z)=t^3*u^3*den := by dsimp [den];field_simp;ring
  change 8*((t^2*u^2*dX)/_)^4=(dX/den)^4
  rw [e]
  have h : t^2*u^2*dX/(t^3*u^3*den)=(dX/den)/(t*u) := by
    rcases eq_or_ne den 0 with z|z
    · rw [z];simp
    · field_simp
  rw [h,div_pow,mul_pow,ht,show u^4=4 by rw [show u^4=(u^2)^2 by ring,hu];norm_num];ring

theorem finite_good_control :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra Field₄ E)
      (v : AbsoluteValue E ℝ) (u r l : E),
      (∀ a : Field₄,v (algebraMap Field₄ E a)=place a) ∧
      u^2=2 ∧ 3*r^4-6*r^2-1=0 ∧ l^2=r^3-r ∧ (good u r l).Δ=1 ∧
      let x := Stratum.chartX E
      let y := Stratum.chartY (-2:E) 0
      MilnorWood.IsIntegralForm 4 (Native.ring x y) (8*differential x y^4) v ∧ logTest x y 4 8 v := by
  classical
  let A := AlgebraicClosure Field₄
  obtain ⟨u,r,l,hu,hr,hl,_⟩ := exists_good_model (K:=A)
  let s : Finset A := {u,r,l}
  let E := IntermediateField.adjoin Field₄ (s:Set A)
  let _ : FiniteDimensional Field₄ E := IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let _ : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ Field₄ E
  let _ : NumberField E := {}
  have mem (a : A) (h : a∈s) : a∈E := IntermediateField.subset_adjoin _ _ h
  let U : E := ⟨u,mem _ (by simp [s])⟩
  let R : E := ⟨r,mem _ (by simp [s])⟩
  let L : E := ⟨l,mem _ (by simp [s])⟩
  have eU : U^2=2 := Subtype.ext hu
  have eR : 3*R^4-6*R^2-1=0 := Subtype.ext hr
  have eL : L^2=R^3-R := Subtype.ext hl
  let ρ : A →ₐ[Field₄] PadicAlgCl 2 := IsAlgClosed.lift
  let j := ρ.comp E.val
  let v := (NormedField.toAbsoluteValue (PadicAlgCl 2)).comp j.toRingHom.injective
  have agree (a : Field₄) : v (algebraMap Field₄ E a)=place a := by
    change ‖j (algebraMap Field₄ E a)‖=‖(a:PadicAlgCl 2)‖
    rw [j.commutes];rfl
  have vt : v 2<1 := by
    have e := agree 2;rw [map_ofNat,place_two] at e;rw [e];norm_num
  have tp : (algebraMap Field₄ E τ)^4=2 := by rw [←map_pow,fourth_power,map_ofNat]
  obtain ⟨eq,yn,xn⟩ := Stratum.laurent_model (-2:E) 0
  refine ⟨E,inferInstance,inferInstance,inferInstance,v,U,R,L,agree,eU,eR,eL,(good_model U R L eU eR eL).1,
    good_reduction_accepts v vt (algebraMap Field₄ E τ) U R L tp eU eR eL _ _ ?_ yn xn⟩
  simpa only [map_neg,map_ofNat,map_zero,add_zero,neg_mul,←sub_eq_add_neg] using eq

end Wave16.M93.Quartic

end
end

/-! ## Integer Wronskians, the median and the archive radical -/

section
set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section
namespace Wave16.M93.Buium

def delta (p : ℕ) (a : ℤ) : ℤ := (a - a ^ p) / (p : ℤ)

def W (p : ℕ) (a b : ℤ) : ℤ := a * delta p b - b * delta p a

/-- The order of zero is infinity, including when two arguments coincide. -/
def ord (p : ℕ) (a : ℤ) : ℕ∞ := emultiplicity (p : ℤ) a

def median (x y z : ℕ∞) : ℕ∞ := max (min x y) (min (max x y) z)

theorem delta_exact {p : ℕ} (hp : p.Prime) (a : ℤ) :
    (p : ℤ) * delta p a = a - a ^ p :=
  Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp (Int.ModEq.pow_prime_eq_self hp a))

theorem wronskian_exact {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    (p : ℤ) * W p a b = a*b*(a^(p-1)-b^(p-1)) := by
  have h (x : ℤ) : x^p = x^(p-1)*x := by
    conv_lhs => rw [← Nat.sub_add_cancel hp.pos, pow_succ]
  unfold W
  linear_combination a * delta_exact hp b - b * delta_exact hp a +
    b * h a - a * h b

private theorem undivided_difference {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (cop : IsCoprime x y) (hit : (p:ℤ) ∣ x*y*(x-y)) :
    ord p (x*y*(x^(p-1)-y^(p-1))) = ord p (x*y*(x-y)) := by
  let P : ℤ := p
  have prime : Prime P := Nat.prime_iff_prime_int.mp hp
  have pos : p-1 ≠ 0 := by have := hp.one_lt; omega
  have hn : ¬ P ∣ ((p-1:ℕ):ℤ) := by
    change ¬ (p:ℤ) ∣ ((p-1:ℕ):ℤ)
    exact_mod_cast Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-1) (by omega : p-1 < p)
  change emultiplicity P _ = emultiplicity P _
  simp only [emultiplicity_mul prime]
  apply congrArg (fun z => emultiplicity P x + emultiplicity P y + z)
  by_cases hd : P ∣ x-y
  · apply emultiplicity_pow_sub_pow_of_prime prime hd _ hn
    intro hx
    exact prime.not_isUnit (cop.isUnit_of_dvd' hx (by simpa using dvd_sub hx hd))
  · have hu : P ∣ x ∨ P ∣ y := prime.dvd_mul.mp ((prime.dvd_mul.mp hit).resolve_right hd)
    have hnot : ¬ P ∣ x^(p-1) - y^(p-1) := by
      intro hh
      rcases hu with hx | hy
      · have hy : P ∣ y^(p-1) := by
          simpa using dvd_sub ((prime.dvd_pow_iff_dvd pos).mpr hx) hh
        exact prime.not_isUnit (cop.isUnit_of_dvd' hx ((prime.dvd_pow_iff_dvd pos).mp hy))
      · have hx : P ∣ x^(p-1) := by
          simpa using dvd_add hh ((prime.dvd_pow_iff_dvd pos).mpr hy)
        exact prime.not_isUnit (cop.isUnit_of_dvd' ((prime.dvd_pow_iff_dvd pos).mp hx) hy)
    rw [emultiplicity_eq_zero.mpr hnot, emultiplicity_eq_zero.mpr hd]

private theorem cancel_prime {p : ℕ} (hp : p.Prime) (w z : ℤ)
    (h : ord p ((p:ℤ)*w) = ord p z) : ord p w = ord p z - 1 := by
  have he : emultiplicity (p:ℤ) (p:ℤ) = 1 := by
    exact (Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp.ne_one, Int.natCast_ne_zero.mpr hp.ne_zero⟩).emultiplicity_self
  rw [← h]
  simp only [ord, emultiplicity_mul (Nat.prime_iff_prime_int.mp hp), he]
  rw [add_comm 1]
  generalize emultiplicity (p:ℤ) w = k
  cases k using ENat.recTopCoe <;> rfl

theorem odd_orders {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {a b c : ℤ}
    (sum : a+b=c) (cop : IsCoprime a b) (hit : (p:ℤ) ∣ a*b*c) :
    ord p (W p a b) = ord p (a*b*c)-1 ∧
    ord p (W p a c) = ord p (a*b*c)-1 ∧ ord p (W p b c) = ord p (a*b*c)-1 := by
  have ev := Nat.Odd.sub_odd (hp.odd_of_ne_two ho) (by decide : Odd (1:ℕ))
  have copAC : IsCoprime a c := by simpa [← sum, add_comm] using cop.add_mul_right_right 1
  have copBC : IsCoprime b c := by simpa [← sum, add_comm] using cop.symm.add_mul_right_right 1
  have eAB : a*(-b)*(a-(-b)) = -(a*b*c) := by rw [← sum]; ring
  have eAC : a*c*(a-c) = -(a*b*c) := by rw [← sum]; ring
  have eBC : b*c*(b-c) = -(a*b*c) := by rw [← sum]; ring
  have hneg (x : ℤ) : ord p (-x) = ord p x := emultiplicity_neg _ _
  have hab := undivided_difference hp cop.neg_right (by rw [eAB]; exact dvd_neg.mpr hit)
  have hac := undivided_difference hp copAC (by rw [eAC]; exact dvd_neg.mpr hit)
  have hbc := undivided_difference hp copBC (by rw [eBC]; exact dvd_neg.mpr hit)
  rw [eAB, ev.neg_pow, mul_neg, neg_mul, hneg, hneg] at hab
  rw [eAC, hneg] at hac
  rw [eBC, hneg] at hbc
  exact ⟨cancel_prime hp _ _ ((congrArg (ord p) (wronskian_exact hp a b)).trans hab),
    cancel_prime hp _ _ ((congrArg (ord p) (wronskian_exact hp a c)).trans hac),
    cancel_prime hp _ _ ((congrArg (ord p) (wronskian_exact hp b c)).trans hbc)⟩

theorem away_divides {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {a b c : ℤ}
    (sum : a+b=c) (away : ¬ (p:ℤ) ∣ a*b*c) : a*b*c ∣ W p a b := by
  have ev := Nat.Odd.sub_odd (hp.odd_of_ne_two ho) (by decide : Odd (1:ℕ))
  have hd := sub_dvd_pow_sub_pow a (-b) (p-1)
  rw [ev.neg_pow, sub_neg_eq_add, sum] at hd
  have co : IsCoprime (a*b*c) (p:ℤ) :=
    (isRelPrime_iff_isCoprime.mp ((Nat.prime_iff_prime_int.mp hp).irreducible.isRelPrime_iff_not_dvd.mpr away)).symm
  apply co.dvd_of_dvd_mul_left
  rw [wronskian_exact hp]
  exact mul_dvd_mul_left _ hd

theorem dyadic_values {a b c : ℤ} (sum : a+b=c) :
    W 2 a b = a*b*(a-b)/2 ∧ W 2 a c = -(a*b*c)/2 ∧ W 2 b c = -(a*b*c)/2 := by
  have h (x y : ℤ) : 2 * W 2 x y = x*y*(x-y) := by simpa using wronskian_exact Nat.prime_two x y
  have l : 2 * W 2 a c = -(a*b*c) := by rw [h, ← sum]; ring
  have r : 2 * W 2 b c = -(a*b*c) := by rw [h, ← sum]; ring
  constructor
  · rw [← h]; omega
  exact ⟨by rw [← l]; omega, by rw [← r]; omega⟩

theorem median_order {p : ℕ} (hp : p.Prime) {a b c : ℤ}
    (sum : a+b=c) (cop : IsCoprime a b) (hit : (p:ℤ) ∣ a*b*c) :
    median (ord p (W p a b)) (ord p (W p a c)) (ord p (W p b c)) = ord p (a*b*c)-1 := by
  by_cases h2 : p = 2
  · subst p
    have pair (x y : ℤ) (e : x*y*(x-y) = -(a*b*c)) :
        ord 2 (W 2 x y) = ord 2 (a*b*c)-1 := by
      apply cancel_prime Nat.prime_two
      change ord 2 ((2:ℤ)*W 2 x y) = _
      rw [show (2:ℤ)*W 2 x y = x*y*(x-y) by simpa using wronskian_exact Nat.prime_two x y, e]
      exact emultiplicity_neg _ _
    have h₁ := pair a c (by rw [← sum]; ring)
    have h₂ := pair b c (by rw [← sum]; ring)
    rw [h₁, h₂, median, min_eq_right (le_max_right ..), max_eq_right (min_le_right ..)]
  · obtain ⟨h₁,h₂,h₃⟩ := odd_orders hp h2 sum cop hit
    simp [median,h₁,h₂,h₃]

/-- On the support of a nonzero primitive triple, each median omits exactly
one prime factor. Multiplying those deficits gives the archive's natural radical. -/
theorem archive_radical {a b c : ℤ} (sum : a+b=c) (cop : IsCoprime a b) (nz : a*b*c≠0) :
    AbcInequalityRationals.AbcStatement.naturalRadical (a*b*c).natAbs =
      ∏ p ∈ (a*b*c).natAbs.primeFactors,
        p ^ (ord p (a*b*c) - median (ord p (W p a b)) (ord p (W p a c)) (ord p (W p b c))).toNat := by
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
  have hit : (p:ℤ)∣a*b*c := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr dvd)
  rw [median_order prime sum cop hit]
  have fin : FiniteMultiplicity (p:ℤ) (a*b*c) := Int.finiteMultiplicity_iff.mpr ⟨by simpa using prime.ne_one,nz⟩
  have pos : 0<ord p (a*b*c) := emultiplicity_pos_of_dvd hit
  obtain ⟨k,ek⟩ : ∃ k : ℕ,(k:ℕ∞)=ord p (a*b*c) := ⟨_,fin.emultiplicity_eq_multiplicity.symm⟩
  rw [←ek] at pos ⊢
  cases k with
  | zero => simp at pos
  | succ k =>
    change p=p^((k+1)-((k+1)-1))
    simp

end Wave16.M93.Buium

end
end
