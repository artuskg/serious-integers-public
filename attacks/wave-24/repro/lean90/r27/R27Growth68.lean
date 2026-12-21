import R27Apply67
import R27Composed67
import R27Transverse67Incidence

/-! Growth on the reached pencil. The geometric supply is isolated in Inputs.
In particular there is no inverse-chart or rationality assumption on the two-mark branch. -/
noncomputable section
namespace R27Growth68
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65 R27Real66
open R27Sector65 R27Sector66 R27Tails67
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.op Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 5000

section Cancellation
open Polynomial
abbrev subAt (f : R) (H : A) := eval₂RingHom (pol f) H

/-- Contract the ordinary fibre ideal to the coefficient polynomial ring.
The inner variable is the parameter, the outer variable is H. -/
theorem contract {f : R} {H : A} {a : L} (pr : Prime (R27Sector66.level f a))
    (free : ∀ c : L, ¬ R27Sector66.level f a ∣ H - MvPolynomial.C c)
    (P : L[X][X]) (h : R27Sector66.level f a ∣ subAt f H P) : C (lin a) ∣ P := by
  let I := Ideal.span ({R27Sector66.level f a} : Set A)
  let π := Ideal.Quotient.mk I
  let ι := π.comp (MvPolynomial.C (σ := Fin 2))
  have test (x : A) : R27Sector66.level f a ∣ x ↔ π x = 0 :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  have e : π (extend L f) = ι a := sub_eq_zero.mp (by
    change π (extend L f) - π (MvPolynomial.C a) = 0
    rw [← map_sub]; exact (test _).mp dvd_rfl)
  have base : π.comp (pol f) = ι.comp (evalRingHom a) := by
    apply Polynomial.ringHom_ext
    · intro c; simp [pol,ι]
    simp only [RingHom.comp_apply,pol,coe_eval₂RingHom,eval₂_X,coe_evalRingHom,eval_X,e]
  have dv : R27Sector66.level f a ∣ eval₂ MvPolynomial.C H (P.map (evalRingHom a)) := by
    apply (test _).mpr
    have k := (test _).mp h
    rw [subAt,coe_eval₂RingHom,R27Pencil59.rebase,base] at k
    rw [R27Pencil59.rebase,eval₂_map]
    exact k
  have zero : P.map (evalRingHom a) = 0 := by
    by_contra bad
    obtain ⟨c,hc⟩ := splitDivisor pr _ _ bad dv
    exact free c hc
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply dvd_iff_isRoot.mpr
  simpa only [coeff_map,coe_evalRingHom,coeff_zero,IsRoot] using
    congrArg (fun p : L[X] => p.coeff i) zero

/-- Strip one occurrence per induction step. The exceptional R27Sector66.level is
retained, even when it occurs repeatedly among the roots. -/
theorem cancelBase (f : R) (b : L) (H Z : A)
    (pr : ∀ a : L, a ≠ b → Prime (R27Sector66.level f a))
    (free : ∀ a : L, a ≠ b → ∀ c : L, ¬R27Sector66.level f a ∣ H - MvPolynomial.C c)
    (q : L[X]) (nq : q ≠ 0) (P : L[X][X])
    (h : eval₂ (pol f) H P = pol f q * Z) :
    ∃ k : ℕ, ∃ Q : L[X][X], eval₂ (pol f) H Q = R27Sector66.level f b ^ k * Z := by
  let E := subAt f H
  have EC (p : L[X]) : E (C p) = pol f p := eval₂_C _ _
  have strip (s : Multiset L) : ∀ Z : A, ∀ U : L[X][X], E U = (s.map (R27Sector66.level f)).prod * Z →
      ∃ k : ℕ, ∃ V : L[X][X], E V = R27Sector66.level f b ^ k * Z := by
    induction s using Multiset.induction_on with
    | empty => intro Z U hu; exact ⟨0,U,by simpa using hu⟩
    | cons a s ih =>
      intro Z U hu
      rw [Multiset.map_cons,Multiset.prod_cons,mul_assoc] at hu
      by_cases eq : a = b
      · subst a
        rw [mul_left_comm] at hu
        obtain ⟨k,V,e⟩ := ih (R27Sector66.level f b * Z) U hu
        exact ⟨k+1,V,by rw [pow_succ,mul_assoc,e]⟩
      obtain ⟨V,hv⟩ := contract (pr a eq) (free a eq) U ⟨_,hu⟩
      rw [hv,map_mul,EC,LaurentChart.polLin] at hu
      exact ih Z V (mul_left_cancel₀ (pr a eq).ne_zero hu)
  have eq : pol f q = MvPolynomial.C q.leadingCoeff * (q.roots.map (R27Sector66.level f)).prod := by
    conv_lhs => rw [(IsAlgClosed.splits q).eq_prod_roots]
    rw [map_mul,map_multiset_prod,Multiset.map_map]
    simp [pol,R27Sector66.level,Function.comp_def]
  change E P = _ at h
  rw [eq,mul_assoc] at h
  apply strip q.roots Z (C (C q.leadingCoeff⁻¹) * P)
  rw [map_mul,EC,h,← mul_assoc,show pol f (C q.leadingCoeff⁻¹) = MvPolynomial.C q.leadingCoeff⁻¹
    from eval₂_C _ _,← map_mul,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr nq),map_one,one_mul]
end Cancellation

section Monomial
open LaurentPolynomial
variable {f : R} (D : LaurentChart f) (V W : A)
abbrev ci := algebraMap (Polynomial L) Kt

def Form (p : A) : Prop :=
  ∃ (i j : ℕ) (d : Kt), d ≠ 0 ∧ D.φ p = C d * D.φ (V^i * W^j)

theorem formMul {p q : A} (h : Form D V W p) (k : Form D V W q) : Form D V W (p*q) := by
  obtain ⟨i,j,d,nd,a⟩ := h
  obtain ⟨u,v,c,nc,b⟩ := k
  refine ⟨i+u,j+v,d*c,mul_ne_zero nd nc,?_⟩
  rw [map_mul,a,b,mul_mul_mul_comm,← map_mul,← map_mul,pow_add,pow_add,
    mul_mul_mul_comm (V^i) (V^u)]

theorem formBase {p : Polynomial L} (n : p ≠ 0) : Form D V W (pol f p) := by
  refine ⟨0,0,ci p,RatFunc.algebraMap_ne_zero n,?_⟩
  rw [pow_zero,pow_zero,one_mul,map_one,mul_one,D.base]

theorem formUnit {p : A} (u : IsUnit p) : Form D V W p := by
  obtain ⟨a,ha,e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u
  rw [e,show MvPolynomial.C a = pol f (Polynomial.C a) from (Polynomial.eval₂_C _ _).symm]
  exact formBase D V W (Polynomial.C_ne_zero.mpr ha.ne_zero)

theorem formAssoc {p q : A} (h : Form D V W p) (a : Associated p q) : Form D V W q := by
  obtain ⟨u,e⟩ := a
  rw [← e]
  exact formMul D V W h (formUnit D V W u.isUnit)

/-- The clearings of both a unit and its inverse force every prime factor
of the numerator onto a fibre. No squarefreeness is used. -/
theorem axisParameter {b c : L} {m n : ℕ} (hc : c ≠ 0)
    (eq : R27Sector66.level f b = MvPolynomial.C c * V^m * W^n)
    (pv : Prime V) (pw : Prime W)
    (away : ∀ a : L, a ≠ b → Prime (R27Sector66.level f a)) :
    ∃ (i j : ℕ) (d : Kt), d ≠ 0 ∧ D.φ (V^i * W^j) = C d * T 1 := by
  obtain ⟨P,p,np,hp⟩ := D.clear (T 1)
  obtain ⟨Q,q,nq,hq⟩ := D.clear (T (-1))
  have cross : P*Q = pol f (p*q) := D.inj (by
    rw [map_mul,hp,hq,mul_mul_mul_comm,← T_add,add_neg_cancel,T_zero,one_mul,map_mul,map_mul])
  have form (U : A) (dv : U ∣ pol f (p*q)) : Form D V W U := by
    induction U using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      have z := zero_dvd_iff.mp dv
      exact ((D.baseUnit (mul_ne_zero np nq)).ne_zero (by rw [z,map_zero])).elim
    | h₂ u hu => exact formUnit D V W hu
    | h₃ u r _ hr ih =>
      have dr := dvd_trans (dvd_mul_right r u) dv
      refine formMul D V W ?_ (ih (dvd_trans (dvd_mul_left u r) dv))
      obtain ⟨a,ha⟩ := splitDivisor hr (extend L f) (p*q) (mul_ne_zero np nq) dr
      change r ∣ R27Sector66.level f a at ha
      by_cases e : a = b
      · rw [e,eq] at ha
        rcases hr.dvd_or_dvd ha with s|s
        · have h := (hr.dvd_or_dvd s).resolve_left (fun h =>
            hr.not_isUnit (isUnit_of_dvd_unit h ((isUnit_iff_ne_zero.mpr hc).map _)))
          exact formAssoc D V W ⟨1,0,1,one_ne_zero,by simp⟩
            (hr.associated_of_dvd pv (hr.dvd_of_dvd_pow h)).symm
        exact formAssoc D V W ⟨0,1,1,one_ne_zero,by simp⟩
          (hr.associated_of_dvd pw (hr.dvd_of_dvd_pow s)).symm
      have g := formBase D V W (Polynomial.X_sub_C_ne_zero a)
      change Form D V W (pol f (lin a)) at g
      rw [LaurentChart.polLin] at g
      exact formAssoc D V W g (hr.associated_of_dvd (away a e) ha).symm
  obtain ⟨i,j,d,nd,h⟩ := form P ⟨Q,cross.symm⟩
  refine ⟨i,j,d⁻¹ * ci p,mul_ne_zero (inv_ne_zero nd) (RatFunc.algebraMap_ne_zero np),?_⟩
  apply ((isUnit_iff_ne_zero.mpr nd).map C).mul_left_cancel
  rw [← h,hp,D.base,← mul_assoc,← map_mul,mul_inv_cancel_left₀ nd,mul_comm]

theorem shifts (d : Kt) (z : ℤ) (k : ℕ) :
    (C d * T z)^k = C (d^k) * T ((k:ℤ)*z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,pow_succ,Nat.cast_succ,add_mul,one_mul,T_add,map_mul,mul_mul_mul_comm]

theorem unequal {b c : L} {m n i j : ℕ} (hc : c ≠ 0) (hn : 0 < n)
    (eq : R27Sector66.level f b = MvPolynomial.C c * V^m * W^n)
    {d : Kt} (nd : d ≠ 0) (par : D.φ (V^i * W^j) = C d * T 1) : i*n ≠ m*j := by
  intro h
  let u := ci (Polynomial.C c)
  let s := ci (lin b)
  have nu : u ≠ 0 := RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)
  have ns : s ≠ 0 := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero b)
  have rel : MvPolynomial.C c ^ j * (V^i * W^j)^n = R27Sector66.level f b ^ j := by
    rw [eq,mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,h,Nat.mul_comm j n,
      mul_assoc]
  have e := congrArg D.φ rel
  rw [map_mul,map_pow,map_pow,par,shifts,map_pow D.φ,← LaurentChart.polLin,
    show MvPolynomial.C c = pol f (Polynomial.C c) from (Polynomial.eval₂_C _ _).symm,
    D.base,D.base,← map_pow (C (R := Kt)),← map_pow (C (R := Kt)),← mul_assoc,
    ← map_mul (C (R := Kt)),mul_one] at e
  have deg := congrArg LaurentPolynomial.degree e
  rw [degree_C_mul_T _ _ (mul_ne_zero (pow_ne_zero _ nu) (pow_ne_zero _ nd)),
    degree_C (pow_ne_zero _ ns)] at deg
  have : (n:ℤ) = 0 := by exact_mod_cast deg
  omega

/-- Every Laurent polynomial clears into a polynomial in f and the new
parameter H, with only H and nonzero base polynomials in the denominator. -/
theorem expand (H : A) {d : Kt} (nd : d ≠ 0) (par : D.φ H = C d * T 1) (w : LP) :
    ∃ (k : ℕ) (q : Polynomial L) (P : Polynomial (Polynomial L)), q ≠ 0 ∧
      D.φ (subAt f H P) = w * (D.φ H ^ k * D.φ (pol f q)) := by
  let E := subAt f H
  have base (p : Polynomial L) : E (Polynomial.C p) = pol f p := Polynomial.eval₂_C _ _
  have gen : E Polynomial.X = H := Polynomial.eval₂_X _ _
  have frac (a : Kt) : D.φ (pol f a.num) = C a * D.φ (pol f a.denom) := by
    rw [D.base,D.base,← map_mul]
    exact congrArg C ((div_eq_iff (RatFunc.algebraMap_ne_zero a.denom_ne_zero)).mp a.num_div_denom)
  induction w using LaurentPolynomial.induction_on with
  | h_C a =>
    refine ⟨0,a.denom,Polynomial.C a.num,a.denom_ne_zero,?_⟩
    rw [pow_zero,one_mul,show subAt f H (Polynomial.C a.num) = _ from base _,frac]
  | h_add u v =>
    obtain ⟨k,p,P,np,hp⟩ := u
    obtain ⟨l,q,Q,nq,hq⟩ := v
    refine ⟨k+l,p*q,P * (Polynomial.X^l * Polynomial.C q) + Q * (Polynomial.X^k * Polynomial.C p),
      mul_ne_zero np nq,?_⟩
    change D.φ (E _) = _
    change D.φ (E P) = _ at hp
    change D.φ (E Q) = _ at hq
    simp only [map_add,map_mul,map_pow,gen,base,hp,hq,pow_add]
    ring
  | h_C_mul_T n a h =>
    obtain ⟨k,p,P,np,hp⟩ := h
    let u := d⁻¹
    refine ⟨k,p*u.denom,P * (Polynomial.X * Polynomial.C u.num),mul_ne_zero np u.denom_ne_zero,?_⟩
    change D.φ (E _) = _
    change D.φ (E P) = _ at hp
    have t : D.φ H * C u = T 1 := by
      rw [par,mul_right_comm,← map_mul,mul_inv_cancel₀ nd,map_one,one_mul]
    rw [map_mul E,map_mul E,gen,base,map_mul D.φ,hp,map_mul D.φ,frac,← mul_assoc (D.φ H),t,
      map_mul (pol f),map_mul,T_add]
    ring
  | h_C_mul_T_Z n a h =>
    obtain ⟨k,p,P,np,hp⟩ := h
    refine ⟨k+1,p*d.denom,P * Polynomial.C d.num,mul_ne_zero np d.denom_ne_zero,?_⟩
    change D.φ (E _) = _
    change D.φ (E P) = _ at hp
    have t : (T (-1) : LP) * D.φ H = C d := by
      rw [par,mul_left_comm,← T_add,neg_add_cancel,T_zero,mul_one]
    rw [map_mul,base,map_mul,hp,frac,map_mul (pol f),map_mul,pow_succ,sub_eq_add_neg,T_add,← t]
    ring
end Monomial

section Residue
open Polynomial R27Transverse67.Omitted

theorem noConstant {f : R} {b c : L} {V W : A} {m n i j : ℕ}
    (hm : 0 < m) (hn : 0 < n) (pv : Prime V) (pw : Prime W) (hc : c ≠ 0)
    (eq : R27Sector66.level f b = MvPolynomial.C c * V^m * W^n)
    (det : i*n ≠ m*j) (a : L) (ha : a ≠ b) (pr : Prime (R27Sector66.level f a)) (x : L) :
    ¬ R27Sector66.level f a ∣ V^i * W^j - MvPolynomial.C x := by
  intro dv
  let I := Ideal.span ({R27Sector66.level f a} : Set A)
  let π := Ideal.Quotient.mk I
  let u := π.comp (MvPolynomial.C (σ := Fin 2))
  have test (Q : A) : R27Sector66.level f a ∣ Q ↔ π Q = 0 :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  have val : π (V^i * W^j) = u x := sub_eq_zero.mp (by
    change π _ - π (MvPolynomial.C x) = 0
    rw [← map_sub]; exact (test _).mp dv)
  have atB : π (R27Sector66.level f b) = u (a-b) := by
    have l := (test _).mp (dvd_refl (R27Sector66.level f a))
    rw [R27Sector66.level,map_sub,sub_eq_zero] at l
    rw [R27Sector66.level,map_sub,l,map_sub]; rfl
  let p := C (c^j * x^n) * X^(m*j) - C ((a-b)^j) * X^(i*n)
  have nz : p ≠ 0 := by
    intro zero
    have coeff := congrArg (fun P : L[X] => P.coeff (i*n)) (sub_eq_zero.mp zero)
    simp only [coeff_C_mul_X_pow,ite_eq_right det] at coeff
    exact (pow_ne_zero _ (sub_ne_zero.mpr ha)) coeff.symm
  have d : R27Sector66.level f a ∣ eval₂ MvPolynomial.C V p := by
    apply (test _).mpr
    rw [R27Pencil59.rebase]
    change eval₂ u (π V) p = 0
    unfold p
    rw [eval₂_sub,eval₂_mul,eval₂_mul,eval₂_C,eval₂_C,
      eval₂_pow,eval₂_pow,eval₂_X,map_mul,map_pow,map_pow,map_pow,← val,← atB,
      eq,map_mul,map_mul,map_pow,map_pow,map_mul,map_pow,map_pow,
      show u c = π (MvPolynomial.C c) from rfl,pow_mul,pow_mul]
    ring
  obtain ⟨s,ds⟩ := splitDivisor pr V p nz d
  have ns : V - MvPolynomial.C s ≠ 0 := fun h => by
    have pos := degreePos pv
    rw [sub_eq_zero.mp h,MvPolynomial.totalDegree_C] at pos
    omega
  have ub := leDegree ds ns
  rw [shiftDegree (degreePos pv)] at ub
  have nb : R27Sector66.level f b ≠ 0 := by
    rw [eq]
    exact mul_ne_zero (mul_ne_zero ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C).ne_zero
      (pow_ne_zero _ pv.ne_zero)) (pow_ne_zero _ pw.ne_zero)
  have lo := leDegree (show V*W ∣ R27Sector66.level f b by
    rw [eq]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (dvd_pow_self _ hm.ne') _) (dvd_pow_self _ hn.ne')) nb
  rw [MvPolynomial.totalDegree_mul_of_isDomain pv.ne_zero pw.ne_zero] at lo
  have pos := degreePos pw
  have deg : 0 < (extend L f).totalDegree := by
    apply lt_of_lt_of_le (show 0 < (R27Sector66.level f b).totalDegree by omega)
    rw [R27Sector66.level,sub_eq_add_neg,← map_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
  rw [R27Sector66.level,shiftDegree deg] at lo ub
  omega
end Residue

section Projection
open Polynomial
local notation "extL" => R27Pencil59.extend R27Sector65.L
variable {f v w : R}

/-- Project the entire polynomial identity linearly. Only factors defined
over the smaller field are taken outside the projection. -/
theorem descend (H Z : R) (hf : f ∈ (atPair v w).range) (hh : H ∈ (atPair v w).range)
    (Q : L[X][X]) (h : subAt f (extL H) Q = extL Z) : Z ∈ (atPair v w).range := by
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ L)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ L).injective)
  have re (a : ℚ) : r (algebraMap ℚ L a) = a := LinearMap.congr_fun hr a
  let pr (P : A) : R := ∑ d ∈ P.support, MvPolynomial.monomial d (r (P.coeff d))
  have co (P : A) (n : Fin 2 →₀ ℕ) : (pr P).coeff n = r (P.coeff n) := by
    unfold pr
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial,Finset.sum_ite_eq']
    split
    · rfl
    next hn => rw [not_ne_iff.mp (mt MvPolynomial.mem_support_iff.mpr hn),map_zero]
  have add (P Q : A) : pr (P+Q) = pr P + pr Q := by
    ext n
    rw [co,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add,AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply,co,co]
  have mul (P : A) (z : R) : pr (P * extL z) = pr P * z := by
    have scale (b : ℚ) (x : L) : r (algebraMap ℚ L b * x) = b * r x := by
      rw [← Algebra.smul_def,map_smul,smul_eq_mul]
    rw [mul_comm,mul_comm (pr P)]
    apply MvPolynomial.ext
    intro n
    simp only [co,extend,MvPolynomial.coeff_mul,MvPolynomial.coeff_map,map_sum,scale]
  let B := (atPair v w).range
  have base (p : L[X]) : pr (pol f p) ∈ B := by
    induction p using Polynomial.induction_on' with
    | add p q a b => rw [map_add,add]; exact B.add_mem a b
    | monomial i c =>
      have e : pr (MvPolynomial.C c) = MvPolynomial.C (r c) := by
        apply MvPolynomial.ext
        intro n
        simp only [co,MvPolynomial.coeff_C,apply_ite r,map_zero]
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,
        show pol f (C c) = MvPolynomial.C c from eval₂_C _ _,
        show pol f X = extL f from eval₂_X _ _,← map_pow,mul,e]
      exact B.mul_mem ⟨C (C (r c)),by simp⟩ (B.pow_mem hf _)
  have ret : pr (extL Z) = Z := by
    apply MvPolynomial.ext
    intro n
    rw [co,extend,MvPolynomial.coeff_map,re]
  rw [← ret,← h]
  clear h
  induction Q using Polynomial.induction_on' with
  | add p q a b => rw [map_add,add]; exact B.add_mem a b
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,
      show subAt f (extL H) (C c) = pol f c from eval₂_C _ _,
      show subAt f (extL H) X = extL H from eval₂_X _ _,← map_pow,mul]
    exact B.mul_mem (base _) (B.pow_mem hh _)

theorem inverse (f : R) (mult : Multiplicative f) : Torus f := by
  intro v w β c m n hm hn hc eq pv pw sep
  obtain ⟨D⟩ := chartOfGeneric mult
  let V := extL v
  let W := extL w
  let b := algebraMap ℚ L β
  let d := algebraMap ℚ L c
  have nd : d ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr hc
  have fact : R27Sector66.level f b = MvPolynomial.C d * V^m * W^n := by
    simp only [R27Sector66.level,eq,product,V,W,extend,map_add,map_mul,map_pow,MvPolynomial.map_C,b,d,
      add_sub_cancel_left]
  obtain ⟨a,_,_,_,_,_,_,away⟩ := D.classified
  have dbl : doubleSupport f b m n := by
    obtain ⟨u,hu⟩ := (isUnit_iff_ne_zero.mpr nd).map (MvPolynomial.C (σ := Fin 2))
    refine ⟨V,W,pv,pw,sep,u,?_⟩
    change _ * u.val = R27Sector66.level f b
    rw [hu,fact]; ring
  have ab := uniqueValue hm hn away dbl
  have pr (a : L) (ha : a ≠ b) : Prime (R27Sector66.level f a) := away a (fun h => ha (h.trans ab.symm))
  obtain ⟨i,j,u,nu,par⟩ := axisParameter D V W nd fact pv pw pr
  have det := unequal D V W nd hn fact nu par
  let H := v^i*w^j
  have image : extL H = V^i*W^j := by rw [show H = v^i*w^j from rfl,map_mul,map_pow,map_pow]
  have free (a : L) (ha : a ≠ b) (x : L) : ¬R27Sector66.level f a ∣ extL H - MvPolynomial.C x := by
    rw [image]
    exact noConstant hm hn pv pw nd fact det a ha (pr a ha) x
  let B := (atPair v w).range
  have vB : v ∈ B := ⟨C X,by simp⟩
  have wB : w ∈ B := ⟨X,by simp⟩
  have hB : H ∈ B := B.mul_mem (B.pow_mem vB _) (B.pow_mem wB _)
  have fB : f ∈ B := by
    rw [eq,product]
    exact B.add_mem ⟨C (C β),by simp⟩ (B.mul_mem
      (B.mul_mem ⟨C (C c),by simp⟩ (B.pow_mem vB _)) (B.pow_mem wB _))
  have single (z : R) : ∃ l : ℕ, (v*w)^l * z ∈ B := by
    obtain ⟨k,q,P,nq,hp⟩ := expand D (extL H) nu (by rw [image,par]) (D.φ (extL z))
    have e : subAt f (extL H) P = pol f q * extL (H^k * z) := by
      apply D.inj
      rw [hp,map_mul D.φ,map_mul extL _ z,map_pow extL H,map_mul D.φ _ (extL z),map_pow D.φ]
      ring
    obtain ⟨l,Q,hQ⟩ := cancelBase f b (extL H) _ pr free q nq P e
    let Z := (MvPolynomial.C c * v^m * w^n)^l * (H^k * z)
    have r : Z ∈ B := by
      apply descend H Z fB hB Q
      change eval₂ (pol f) (extL H) Q = _
      rw [hQ,fact]
      simp only [Z,V,W,extend,d,map_mul,map_pow,MvPolynomial.map_C]
    let s := m*l+i*k
    let t := n*l+j*k
    have zz : Z = MvPolynomial.C (c^l) * v^s * w^t * z := by
      unfold Z H s t
      rw [map_pow,pow_add,pow_add,pow_mul,pow_mul,pow_mul,pow_mul,mul_pow,mul_pow,mul_pow]
      ring
    refine ⟨s+t,?_⟩
    have aux := B.mul_mem (show MvPolynomial.C ((c^l)⁻¹) ∈ B from ⟨C (C ((c^l)⁻¹)),by simp⟩)
      (B.mul_mem (B.mul_mem (B.pow_mem vB t) (B.pow_mem wB s)) r)
    rw [zz] at aux
    have cc : MvPolynomial.C ((c^l)⁻¹) * MvPolynomial.C (c^l) = (1:R) := by
      rw [← map_mul,inv_mul_cancel₀ (pow_ne_zero l hc),map_one]
    convert aux using 1
    rw [mul_pow,pow_add,pow_add]
    linear_combination -(v^s*v^t*w^s*w^t*z) * cc
  choose l hl using fun r : Fin 2 => single (MvPolynomial.X r)
  refine ⟨Finset.univ.sup l,fun r => ?_⟩
  have le : l r ≤ Finset.univ.sup l := Finset.le_sup (Finset.mem_univ r)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
  rw [hk,pow_add,mul_comm _ ((v*w)^k),mul_assoc]
  exact B.mul_mem (B.pow_mem (B.mul_mem vB wB) k) (hl r)
end Projection

theorem noMultiplicative {f : R} (op : OpenPencil f) (np : ¬ParityLevels f) :
    ¬ Multiplicative f := fun h => R27Tails67.noTorus op np h (inverse f h)


/-- The same pencil, with only the index of the ambient fixed data changed. -/
def onMeeting {f : R} {T : Tower f} (z : Reached T) (t : Trace z.y) (m : Meeting z t)
    (P : Extension z.fixed) : Extension (Meeting.A z t m) :=
  ⟨P.T,P.π,P.sep,P.chart,P.op,P.g,P.triangle,P.agree⟩

def AdjSection {f : R} (y : State f) : Prop :=
  ∃ s : Γ(tensor (R27Canonical64.K y) y.L,⊤), s ≠ 0

/-- Affine parameter on good rational leaves. Its slope may vary with the point. -/
def Leaves (f : R) : Prop :=
  ∃ B : R, B ≠ 0 ∧ ∀ z : ℚ × ℚ, evaluation B z ≠ 0 →
    ∃ (p q : Polynomial ℚ) (b u v : ℚ), p.eval b = z.1 ∧ q.eval b = z.2 ∧ u ≠ 0 ∧
      ∀ a : ℚ, evaluation f (p.eval a,q.eval a) = u*a + v

def Surface {f : R} {Y : Seat59.Fixed f} (P : Extension Y) : Prop :=
  ∀ p : R27Transverse67.Pair Y, ∃ I : R27Transverse67.Intersection p,
    (∀ x, R27Transverse67.PrincipalPair p I.frame x) →
    ∃ S : R27Transverse67.Stein P I, S.ComparesPoints ∧
      (S.self = 0 → S.logDegree = 0 → S.genus = 0 → S.hits = 1 → S.infinity = 1 → Leaves f)

def Inputs (tails : Tails) : Prop :=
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
      AdjSection z.y ∨ R27Composed67.Alternatives (Meeting.A z t m) ∧ Composed (Meeting.A z t m) ∨
      R27Composed67.OneMark f ∨ R27Composed67.SplitMarks f ∨
      R27Composed67.QuadraticModel Kt (R27Sector66.generic f) ∨
      (GenericPair (Meeting.A z t m) ∧ Surface (onMeeting z t m P))

def WithoutInverse (tails : Tails) : Prop :=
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
      SectionAtGrid f ∨ Ruled f ∨ Multiplicative f

section OnSurface
open Seat58 Seat59 EndCharts64 R27Line65
variable {f : R}

/-- Split exactness at a stalk. The second map is the given ordered pair. -/
theorem syzygy {B : Type} [CommRing B] (a b : B) (u : IsUnit a ∨ IsUnit b) :
    Function.Surjective (fun p : B × B => p.1*a+p.2*b) ∧
    ∀ p : B × B, p.1*a+p.2*b = 0 ↔ ∃! d : B, p = (-d*b,d*a) := by
  have span : ∃ r s : B, r*a+s*b=1 := by
    rcases u with h|h
    · exact ⟨Ring.inverse a,0,by rw [Ring.inverse_mul_cancel _ h,zero_mul,add_zero]⟩
    exact ⟨0,Ring.inverse b,by rw [Ring.inverse_mul_cancel _ h,zero_mul,zero_add]⟩
  obtain ⟨r,s,e⟩ := span
  refine ⟨fun z => ⟨(z*r,z*s),?_⟩,fun ⟨x,y⟩ => ?_⟩
  · dsimp; linear_combination z*e
  change x*a+y*b=0 ↔ ∃! d : B, (x,y) = (-d*b,d*a)
  constructor
  · intro h
    refine ⟨r*y-s*x,Prod.ext ?_ ?_,?_⟩
    · dsimp; linear_combination r*h - x*e
    · dsimp; linear_combination s*h - y*e
    intro d hd
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hd
    linear_combination -d*e
  rintro ⟨d,hd,_⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hd
  ring

theorem terminal {f : R} {T : Tower f} (z : Reached T) (t : Trace z.y) (m : Meeting z t) :
    Glued z.y target (pencil target z).g ∧
    Nonempty ((Meeting.A z t m).bundle ≅ R27Line65.fixed z.y) ∧
    ∀ x : z.y.G.X, ∃ e : stalk z.y.L x ≃ₗ[O x] O x,
      let a := e (R27Smooth62.val z.y x false)
      let b := e (R27Smooth62.val z.y x true)
      Function.Surjective (fun p : O x × O x => p.1*a+p.2*b) ∧
      ∀ p : O x × O x, p.1*a+p.2*b = 0 ↔ ∃! d : O x, p = (-d*b,d*a) := by
  refine ⟨onPatches target z,levelIso z.y z.free t m.r m.regular m.h,fun x => ?_⟩
  obtain ⟨e,h⟩ := unitPair z.y z.free x
  exact ⟨e,syzygy _ _ h⟩

/-- Insert the actual reduced wall section between the canonical and pencil
factors. In every boundary DVR the image is in the maximal ideal. -/
theorem addWall (y : State f) (sec : AdjSection y) :
    let M := tensorPow (R27Line65.fixed y) 1
    ∃ (b : StalkCoordinates M) (s : Γ(M,⊤)), s ≠ 0 ∧
      ∀ i : Branch y, ¬IsUnit (b (eta y i) (germ M s (eta y i) trivial)) := by
  obtain ⟨s,ns⟩ := sec
  let K := R27Canonical64.K y
  let W := wallLine y
  obtain ⟨lw,w,hw⟩ := wallIsLine y
  choose a ha using hw
  obtain ⟨F,_⟩ := Frames.localFrames K (R27Canonical64.canonical y).1
  obtain ⟨G,_⟩ := Frames.localFrames y.L y.line
  obtain ⟨D⟩ := lawsOfLine y.L y.line
  obtain ⟨E⟩ := lawsOfLine (tensor W y.L) (tensorLine lw y.line)
  let c := D.step F.basis G.basis
  let b := E.step F.basis (D.step a G.basis)
  let k (x : y.G.X) := a x (germ W w x trivial)
  let z := fun x : ↥(⊤ : y.G.X.Opens) => (b x.val).symm
    (k x.val * c x.val (germ (tensor K y.L) s x.val trivial))
  have patch : ∃ u : Γ(R27Line65.fixed y,⊤), ∀ x (h : x ∈ (⊤ : y.G.X.Opens)),
      germ (R27Line65.fixed y) u x h = z ⟨x,h⟩ := by
    apply realizeByGerms _ z
    rintro ⟨x,hx⟩
    obtain ⟨V,i,hv,A,B,e⟩ := splitNear (M := K) y.line ⊤ s x hx
    refine ⟨V,i,hv,pairSec K (tensor W y.L) A
      (pairSec W y.L (cutM W i w) B),fun v p => ?_⟩
    apply (b v).injective
    unfold z
    dsimp only
    rw [LinearEquiv.apply_symm_apply,← e v p]
    unfold b c k
    rw [E.pairFormula,D.pairFormula,D.pairFormula,gcut]
    ring
  obtain ⟨u,hu⟩ := patch
  have eq (x : y.G.X) : b x (germ _ u x trivial) = k x * c x (germ _ s x trivial) :=
    (b x).eq_symm_apply.mp (hu x trivial)
  have nu : u ≠ 0 := by
    intro zero
    apply ns
    apply germ_ext _
    intro x hx
    have nz : k x ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (ha x).2
    apply (c x).injective
    apply mul_left_cancel₀ nz
    rw [← eq,zero]
    simp [germ]
  obtain ⟨laws⟩ := lawsOfLine _ (fixedLine y)
  obtain ⟨B⟩ := laws.powers b 1
  refine ⟨B.β,powerSec _ u 1,?_,fun i => ?_⟩
  · intro zero
    apply nu
    apply germ_ext _
    intro x hx
    apply (b x).injective
    have q := B.pure ⊤ u x hx
    rw [zero,pow_one] at q
    simpa [germ] using q.symm
  erw [B.pure ⊤ u _ trivial,pow_one,eq]
  have non : k (eta y i) ∈ IsLocalRing.maximalIdeal (O (eta y i)) := by
    rw [← genericIdeal y i,(ha _).1]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact fun u => non (isUnit_of_mul_isUnit_left u)

/-- Read the *same* section in the propagated model. The comparison uses
the inverse of the chosen power isomorphism on each open, including the base. -/
theorem strictRead {y : State f} {hd : 0 < f.totalDegree} (N : ModelData y hd)
    (t : Trace y) (p : Powers y N.C (R27Line65.fixed y)) (sec : AdjSection y) :
    ∃ Q : R, Q ≠ 0 ∧ ∀ i, 0 < ((boundary y t).v i).v (Seat58.inc Q * N.a t i) := by
  obtain ⟨b,s,ns,van⟩ := addWall y sec
  let M := tensorPow (R27Line65.fixed y) 1
  let D := N.C.pow 1
  let e : M ≅ D.L := p 1
  let S := e.hom.app ⊤ s
  let Q := EndCharts64.read y N.C N.inside 1 S
  let _ := globals y.G.π M
  have nq : Q ≠ 0 := fun z => ns ((N.charts t p).inject 1
    ((show (N.charts t p).read 1 s = 0 from z).trans (map_zero _).symm))
  refine ⟨Q,nq,fun i => ?_⟩
  let x := eta y i
  let j : D.I := indexAt y N.C x
  let U := D.U j
  have hx : x ∈ U := index_mem y N.C x
  have ne : Nonempty U := ⟨⟨x,hx⟩⟩
  obtain ⟨r,hr⟩ := (D.bij j (le_refl U)).surjective (Seat59.cut D.L U S)
  have coeffEq := restriction y N.C N.inside 1 S ne
  rw [← hr] at coeffEq
  have val : atField y x (atO U x hx r) = Seat58.inc Q * N.a t i := by
    rw [atRead]
    erw [coeff_times y N.C 1 j ne le_rfl r] at coeffEq
    change readRing y U ne r * wt y N.C j ^ 1 / wt y N.C N.C.o ^ 1 = Seat58.inc Q at coeffEq
    rw [pow_one,pow_one,div_eq_iff (base_ne y N.C N.inside)] at coeffEq
    change _ = Seat58.inc Q * (wt y N.C N.C.o / wt y N.C j)
    rw [← mul_div_assoc,eq_div_iff (weight_ne y N.C j (inside y ne))]
    exact coeffEq
  have nz := mul_ne_zero (inc_ne nq) (N.nz t i)
  rw [← val] at nz ⊢
  apply (posIff _ _ (atField_inj y x) (alignment y t i).1 _ nz).mpr
  have inv : e.inv.app ⊤ S = s :=
    ConcreteCategory.congr_hom ((SheafOfModules.evaluation _ (Opposite.op ⊤)).mapIso e).hom_inv_id s
  have res : cutM M (le_top : U ≤ ⊤) s = r • e.inv.app U (D.base j) := by
    erw [← Scheme.Modules.Hom.app_smul,show r • D.base j = D.times j le_rfl r from
      D.baseTimes j le_rfl r,hr]
    exact (congrArg (cutM M (le_top : U ≤ ⊤)) inv).symm.trans
      (Net.comm e.inv (le_top : U ≤ ⊤) S).symm
  intro unit
  have gen := (coordUnit b _ x hx).mp (splitGen D e j x hx)
  apply van i
  change IsUnit (b x (germ M s x trivial))
  rw [← gcut M (le_top : U ≤ ⊤) x hx s,res,gsmul,map_smul,smul_eq_mul]
  exact unit.mul gen

theorem sectionBound {f : R} {T : Tower f} (z : Reached T) (t : Trace z.y)
    (hd : 0 < f.totalDegree) (path : Origin62.Successor.valid f hd z.y) (m : Meeting z t)
    (sec : AdjSection z.y) :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ,
      (letI := globals z.y.G.π (tensorPow (R27Line65.fixed z.y) (c*(2*n)))
       ∃ F : Seat58.Box n →ₗ[ℚ] Γ(tensorPow (R27Line65.fixed z.y) (c*(2*n)),⊤),
         Function.Injective F) ∧
      (n+1)^2 ≤ dimensionOfSections z.y.G.π (tensorPow (R27Line65.fixed z.y) (c*(2*n))) ∧
      (n+1)^2 ≤ Module.finrank ℚ ((Meeting.A z t m).adj.W (c*(2*n))) := by
  let y := z.y
  let N := (realized y hd path).choose
  let M := R27Line65.fixed y
  obtain ⟨a⟩ := (diagramIff M N.C (fixedLine y)).mp
    ((localTestIff y M (fixedLine y) N.C).mp (propagate67 N.built))
  obtain ⟨F,_⟩ := Frames.localFrames M (fixedLine y)
  let p := (linkOfIso (A := N) a F.basis).powers (Classical.choice (lawsOfLine M (fixedLine y)))
  obtain ⟨Q,nq,sl⟩ := strictRead N t p sec
  let B := boundary y t
  let E := (N.charts t p).adjoint f m.r ((family y z.free t).2 m.r m.regular).2.1
    (N.nz t B.old) y.dim
  let h (v : B.I × Fin 2) := (-(B.v v.1).v (Seat58.inc (MvPolynomial.X v.2))).toNat
  let _ := B.fin
  obtain ⟨d,high⟩ := (Set.finite_range h).bddAbove
  let c := d+1
  have pos : 0 < c := Nat.succ_pos _
  have q : Q^c ∈ E.W c := by
    apply (E.regular _ _).mpr
    intro i
    rw [map_pow,← mul_pow]
    exact pow_mem (((B.v i).regular _).mpr (.inr (sl i).le)) c
  have x (k : Fin 2) : Q^c * MvPolynomial.X k ∈ E.W c := by
    apply (E.regular _ _).mpr
    intro i
    change Seat58.inc _ * N.a t i ^ c ∈ (B.v i).R
    rw [map_mul,map_pow,mul_right_comm,← mul_pow]
    apply ((B.v i).regular _).mpr
    have nz := mul_ne_zero (inc_ne nq) (N.nz t i)
    right
    rw [(B.v i).product (pow_ne_zero c nz) (inc_ne (MvPolynomial.X_ne_zero k)),(B.v i).power nz]
    have ub : (-(B.v i).v (Seat58.inc (MvPolynomial.X k))).toNat ≤ d :=
      high (Set.mem_range_self (i,k))
    have lo : 1 ≤ (B.v i).v (Seat58.inc Q * N.a t i) := sl i
    have := mul_le_mul_of_nonneg_left lo (Int.natCast_nonneg c)
    unfold c at *
    omega
  refine ⟨c,pos,fun n => ?_⟩
  let j := c*(2*n)
  let U := (LinearMap.mulLeft ℚ ((Q^c)^(2*n))).comp (Box n).subtype
  let S := U.codRestrict (E.W j) (fun P => E.block q x n P.property)
  have inj : Function.Injective S := by
    intro P P' e
    exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ nq))
      (show (Q^c)^(2*n) * P.val = (Q^c)^(2*n) * P'.val from congrArg Subtype.val e))
  let _ := globals y.G.π (tensorPow M j)
  let _ := boxFinite (E.D*j)
  let _ := Module.Finite.of_injective (Submodule.inclusion (E.limit j))
    (Submodule.inclusion_injective _)
  have lb := LinearMap.finrank_le_finrank_of_injective inj
  rw [boxRank,← E.rank] at lb
  refine ⟨⟨(E.extend j).toLinearMap.comp S,(E.extend j).injective.comp inj⟩,lb,?_⟩
  rw [rankAt z t hd m]
  exact lb
end OnSurface

section Geometry
open Polynomial
/-- A generating element cannot be algebraic. Otherwise the actual generic
affine ring is a field, contrary to its nonzero prime. No degree cutoff. -/
theorem oneMark (f : R) (reg : R27Classification58.Regular f) (h : R27Composed67.OneMark f) :
    Nonempty (FibreRing f ≃ₐ[E f] Polynomial (E f)) := by
  obtain ⟨x,g⟩ := h
  let B := Algebra.adjoin (E f) {x}
  have plane (P : R) : j f P ∈ B := by
    induction P using MvPolynomial.induction_on with
    | C c => rw [← baseC f c,← commute]; exact B.algebraMap_mem _
    | add p q a b => rw [map_add]; exact B.add_mem a b
    | mul_X p i a => rw [map_mul]; exact B.mul_mem a (g i)
  have sur : Function.Surjective (aeval (R := E f) x) := by
    intro y
    obtain ⟨⟨P,d⟩,eq⟩ := IsLocalization.surj (S f) y
    obtain ⟨b,n⟩ := memS.mp d.property
    let a := baseMap f ⟨_,b⟩
    have ne : a ≠ 0 := fun z => n (inc_injective
      ((show inc d.val = 0 from congrArg Subtype.val z).trans (map_zero inc).symm))
    change y*j f d.val = j f P at eq
    have t : j f P * scalar f a⁻¹ ∈ B := B.mul_mem (plane _) (B.algebraMap_mem _)
    rw [← eq,← show scalar f a = j f d.val from scalar_base f ⟨_,b⟩,mul_assoc,← map_mul,
      mul_inv_cancel₀ ne,map_one,mul_one] at t
    rw [show B = _ from Algebra.adjoin_singleton_eq_range_aeval (E f) x] at t
    exact t
  have tr : Transcendental (E f) x := by
    intro alg
    have mem := relativelyClosed reg _ (alg.algHom (toField f))
    let a : E f := ⟨_,mem⟩
    have eq : x = scalar f a := (toField_injective f) ((toField f).commutes a).symm
    obtain ⟨I,ne,prime⟩ := R27Marked61.Extension.nonzeroPrime (nonconstant reg.1)
    apply ne
    apply bot_unique
    intro z hz
    obtain ⟨p,rfl⟩ := sur z
    rw [eq] at hz ⊢
    change aeval (algebraMap (E f) (FibreRing f) a) p ∈ I at hz
    change aeval (algebraMap (E f) (FibreRing f) a) p ∈ (⊥ : Ideal (FibreRing f))
    rw [aeval_algebraMap_apply] at hz ⊢
    by_cases w : aeval a p = 0
    · rw [w,map_zero]; exact Ideal.zero_mem _
    exact (prime.ne_top (I.eq_top_of_isUnit_mem hz ((isUnit_iff_ne_zero.mpr w).map _))).elim
  exact ⟨(AlgEquiv.ofBijective _ ⟨transcendental_iff_injective.mp tr,sur⟩).symm⟩

theorem anchor {f : R} (leaves : Leaves f) : SectionAtGrid f := by
  obtain ⟨B,nb,charts⟩ := leaves
  have good : ∃ z : Plane, integerEvaluation B z ≠ 0 := by
    by_contra! no
    apply nb
    let S := Set.range (fun n : ℤ => (n:ℚ))
    have inf : S.Infinite := by
      apply Set.infinite_of_forall_exists_gt
      intro a
      obtain ⟨n,hn⟩ := exists_int_gt a
      exact ⟨(n:ℚ),⟨n,rfl⟩,hn⟩
    apply MvPolynomial.funext_set (fun _ => S) (fun _ => inf)
    intro x hx
    obtain ⟨i,hi⟩ := hx 0 (Set.mem_univ _)
    obtain ⟨j,hj⟩ := hx 1 (Set.mem_univ _)
    have e : ![(i:ℚ),(j:ℚ)] = x := by funext k; fin_cases k <;> simp [hi,hj]
    have a := no (i,j)
    change MvPolynomial.eval ![(i:ℚ),(j:ℚ)] B = 0 at a
    rw [e] at a
    exact a.trans (map_zero _).symm
  obtain ⟨z,hz⟩ := good
  obtain ⟨p,q,b,u,v,hp,hq,nu,h⟩ := charts ((z.1:ℚ),(z.2:ℚ)) hz
  let t := C u⁻¹ * (X - C v)
  have e (x : ℚ) : t.eval x = u⁻¹*(x-v) := by simp [t]
  have eb : t.eval (u*b+v) = b := by rw [e,add_sub_cancel_right,inv_mul_cancel_left₀ nu]
  refine ⟨p.comp t,q.comp t,u*b+v,z,by rw [eval_comp,eb]; exact hp,
    by rw [eval_comp,eb]; exact hq,fun x => ?_⟩
  rw [eval_comp,eval_comp,h,e,mul_inv_cancel_left₀ nu,sub_add_cancel]

theorem many {f : R} {Y : Seat59.Fixed f} (P : Extension Y) (hd : 0 < f.totalDegree)
    (reg : R27Classification58.Regular f) (order : ∃ i, FixedOrder Y i)
    (gp : GenericPair Y) (work : Surface P) : SectionAtGrid f := by
  have neg := (fixedIffSmall Y hd).mp order
  have small : Small Y := fun m _ => ceiling Y neg m
  have nc : ¬ Composed Y := fun h => rankOneOfComposed Y h gp
  have res := residualCase Y hd ((lowTest Y reg hd).mp ((lowIff Y).mpr neg))
  obtain ⟨rigid,⟨p⟩⟩ := R27Transverse67.extractPair Y hd reg res nc
  obtain ⟨I,g⟩ := work p
  obtain ⟨S,cmp,h⟩ := g (I.free small)
  obtain ⟨sq,l,gen,alt⟩ := S.numbers reg small
  obtain ⟨one,two⟩ := alt.resolve_right fun no => (S.hit hd rigid cmp).ne' no.1
  exact anchor (h sq l gen one two)
end Geometry

theorem supply (tails : Tails) (work : Inputs tails) : WithoutInverse tails := by
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm hd t neg low
  obtain ⟨m,use⟩ := work cap f hf ns ng np nb nm cl gi cmp sm neg low
  refine ⟨m,fun order => ?_⟩
  have reg := domainRegular f _ ns
  let A := Meeting.A z t m
  have one (h : R27Composed67.OneMark f) : Ruled f := Or.inl (oneMark f reg h)
  have two (h : R27Composed67.SplitMarks f) : Multiplicative f := R27Composed67.splitLaurent h
  rcases use order with sec|⟨cases,comp⟩|line|pair|quad|⟨gp,surface⟩
  · obtain ⟨c,hc,box⟩ := sectionBound z t hd z.valid m sec
    let n := 2*A.adj.D*c+1
    have upper := ceiling A ((fixedIffSmall A hd).mp order) (c*(2*n))
    have bound := (box n).2.2.trans upper
    have lt : 2*A.adj.D*c < n := Nat.lt_succ_self _
    have pos : 0 < n := Nat.succ_pos _
    exfalso
    nlinarith [Nat.mul_lt_mul_of_pos_right lt pos]
  · rcases cases with ⟨move,pos⟩|line|pair|quad
    · exact (R27Composed67.noPositive A hd comp move pos).elim
    · exact .inr (.inl (one line))
    · exact .inr (.inr (two pair))
    exact (R27Composed67.noQuadraticOpen f quad).elim
  · exact .inr (.inl (one line))
  · exact .inr (.inr (two pair))
  · exact (R27Composed67.noQuadraticOpen f quad).elim
  exact .inl (many (onMeeting z t m P) hd reg order gp surface)

theorem reduce (tails : Tails) (work : WithoutInverse tails) : Alternatives tails := by
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm hd t neg low
  obtain ⟨m,use⟩ := work cap f hf ns ng np nb nm cl gi cmp sm neg low
  exact ⟨m,fun order => (use order).imp_right fun h =>
    h.imp_right fun mult => ⟨mult,inverse f mult⟩⟩

theorem alternatives (tails : Tails) (work : Inputs tails) : Alternatives tails :=
  reduce tails (supply tails work)

theorem escape (tails : Tails) (work : Inputs tails) : Escape tails :=
  escapeOfAlternatives tails (alternatives tails work)

theorem degrees (tails : Tails) (work : Inputs tails) : Degrees tails :=
  (cofinal tails).mp (escape tails work)

theorem application (work : Inputs R27Tails67.tails67) (tv : TVSpec)
    (h : Frontier R27Tails67.tails67) (l : Lists R27Tails67.tails67) :
    Escape R27Tails67.tails67 ∧ Degrees R27Tails67.tails67 ∧ PolynomialValues.Statement :=
  let esc := escape R27Tails67.tails67 work
  ⟨esc,(cofinal R27Tails67.tails67).mp esc,consumer R27Tails67.tails67 esc tv h l⟩

end R27Growth68
end
