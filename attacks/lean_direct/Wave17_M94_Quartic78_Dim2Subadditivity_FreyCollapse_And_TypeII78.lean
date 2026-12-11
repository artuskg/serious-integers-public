import Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian
import SharpMordellConjecture
import SzpiroConjectureSharp
import LangSilvermanConjecture
import BombieriLangHeights
import Mathlib

/-! # Module 94 · Dyadic logarithmic lattices

Valuations in the archive are multiplicative. Thus an upper bound on a
logarithmic cost gives a lower bound on the value of a logarithmic coefficient.
The curve thresholds compare the Laurent and intrinsic tensor predicates. The
surface proof uses both coordinate differences and a two-variable Gauss place.
-/

/-! ## Finite additive orders in arbitrary-rank valuations -/

section
set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section
namespace Wave17.M94
namespace Order
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- Finite additive order, normalized with the usual sign. Only used on nonzero elements. -/
def ord (w : Valuation K Γ) (x : K) : Additive Γˣ := by
  classical
  exact if h : x = 0 then 0 else -Additive.ofMul (Units.mk0 (w x) ((map_ne_zero w).mpr h))

theorem le_iff (w : Valuation K Γ) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ord w a ≤ ord w b ↔ w b ≤ w a := by
  simp only [ord, dite_eq_right ha, dite_eq_right hb, neg_le_neg_iff]
  rfl

theorem lt_iff (w : Valuation K Γ) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ord w a < ord w b ↔ w b < w a := by
  simp only [ord, dite_eq_right ha, dite_eq_right hb, neg_lt_neg_iff]
  rfl

theorem mul (w : Valuation K Γ) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ord w (a*b) = ord w a + ord w b := by
  simp only [ord,dite_eq_right ha,dite_eq_right hb,dite_eq_right (mul_ne_zero ha hb),← neg_add]
  congr 1
  exact congrArg Additive.ofMul (Units.ext (map_mul w a b))

theorem one (w : Valuation K Γ) : ord w 1=0 := by
  simp [ord]

theorem neg (w : Valuation K Γ) (a : K) : ord w (-a)=ord w a := by
  by_cases ha : a=0
  · simp [ha]
  simp only [ord,dite_eq_right ha,dite_eq_right (neg_ne_zero.mpr ha)]
  congr 2
  exact Units.ext (w.map_neg a)

theorem pow (w : Valuation K Γ) {a : K} (ha : a≠0) (n : ℕ) :
    ord w (a^n) = n • ord w a := by
  induction n with
  | zero => simp [one]
  | succ n ih => rw [pow_succ,mul w (pow_ne_zero _ ha) ha,ih,succ_nsmul]

/-- Tropicalization of a three-term relation, including the cancellation case. -/
theorem triangle (w : Valuation K Γ) {a b c : K} (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (e : a+b=c) :
    (ord w a=ord w b ∧ ord w b≤ord w c) ∨
    (ord w a=ord w c ∧ ord w c≤ord w b) ∨
    (ord w b=ord w c ∧ ord w c≤ord w a) := by
  rcases lt_trichotomy (w a) (w b) with h|h|h
  · have eq := (congrArg w e).symm.trans (w.map_add_eq_of_lt_right h)
    exact Or.inr (Or.inr ⟨le_antisymm ((le_iff w hb hc).2 eq.le) ((le_iff w hc hb).2 eq.ge),(le_iff w hc ha).2 (h.le.trans_eq eq.symm)⟩)
  · have le := w.map_add a b
    rw [e,h,max_self] at le
    exact Or.inl ⟨le_antisymm ((le_iff w ha hb).2 h.ge) ((le_iff w hb ha).2 h.le),(le_iff w hb hc).2 le⟩
  · have eq := (congrArg w e).symm.trans (w.map_add_eq_of_lt_left h)
    exact Or.inr (Or.inl ⟨le_antisymm ((le_iff w ha hc).2 eq.le) ((le_iff w hc ha).2 eq.ge),(le_iff w hc hb).2 (h.le.trans_eq eq.symm)⟩)

theorem div (w : Valuation K Γ) {a b : K} (ha : a≠0) (hb : b≠0) :
    ord w (a/b)=ord w a-ord w b := by
  have h := mul w (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ _ hb] at h
  exact eq_sub_of_add_eq h.symm

/-- A nonzero term of a vanishing sum cannot be the unique term of least order. -/
theorem competing (w : Valuation K Γ) {a : K} (ha : a≠0) (l : List K)
    (hn : ∀ b ∈ l, b≠0) (eq : a+l.sum=0) : ∃ b ∈ l, ord w b ≤ ord w a := by
  by_contra! h
  have small (l : List K) (h : ∀ b ∈ l, w b < w a) : w l.sum < w a := by
    induction l with
    | nil => simpa using w.pos_iff.mpr ha
    | cons b t ih =>
      exact (w.map_add b t.sum).trans_lt (max_lt (h b (by simp)) (ih (fun c hc => h c (by simp [hc]))))
  have e : l.sum = -a := eq_neg_of_add_eq_zero_right eq
  have H := small l fun b hb => (lt_iff w ha (hn _ hb)).1 (h b hb)
  rw [e,w.map_neg] at H
  exact H.false

theorem three (w : Valuation K Γ) [CharZero K] (small : w 2<1) : ord w (3:K)=0 := by
  have h : w (3:K)=1 := by
    rw [show (3:K)=1+2 by norm_num,w.map_add_eq_of_lt_left (by simpa using small),map_one]
  rw [← one w]
  exact le_antisymm ((le_iff w (by norm_num) one_ne_zero).2 (by simp [h])) ((le_iff w one_ne_zero (by norm_num)).2 (by simp [h]))

/-- With a distinguished term removed, another term has no larger order. -/
def tiesAux {G : Type*} [LE G] (prev : List G) : List G → Prop
  | [] => True
  | a::t => (∃ b ∈ prev ++ t, b ≤ a) ∧ tiesAux (a::prev) t

def Tied {G : Type*} [LE G] (l : List G) : Prop := tiesAux [] l

theorem tropical (w : Valuation K Γ) (l : List K) (hn : ∀ a∈l, a≠0)
    (eq : l.sum=0) : Tied (l.map (ord w)) := by
  have aux (p t : List K) (hn : ∀ a∈p++t, a≠0) (eq : p.sum+t.sum=0) :
      tiesAux (p.map (ord w)) (t.map (ord w)) := by
    induction t generalizing p with
    | nil => trivial
    | cons a t ih =>
      change (_ ∧ _)
      constructor
      · obtain ⟨b,hb,lt⟩ := competing w (hn a (by simp)) (p++t)
          (fun b hb => hn b (by simpa using (show b∈p ∨ b=a ∨ b∈t from
            (List.mem_append.mp hb).imp_right Or.inr)))
          (by simpa only [List.sum_append,List.sum_cons,add_left_comm,add_assoc,add_comm] using eq)
        exact ⟨ord w b,by rw [←List.map_append];exact List.mem_map_of_mem hb,lt⟩
      · apply ih (a::p)
        · intro c hc
          apply hn
          simp only [List.mem_append,List.mem_cons] at hc ⊢
          tauto
        · simpa only [List.sum_cons,add_left_comm,add_assoc,add_comm] using eq
  exact aux [] l (by simpa using hn) (by simpa using eq)

theorem exists_compete {G : Type*} [LE G] (x a : G) (l : List G) :
    (∃ b ∈ a::l, b≤x) ↔ a≤x ∨ ∃ b ∈ l, b≤x := by
  simp [or_and_right,exists_or]

end Order
end Wave17.M94
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Wave17.M94
open Polynomial
open scoped Polynomial IntermediateField
variable {F L : Type*} [Field F] [Field L] [Algebra F L]
theorem polynomial_ne {x : L} (tx : Transcendental F x) {p : F[X]} (pn : p≠0) :
    aeval x p≠0 := fun e => pn ((transcendental_iff_injective.mp tx) (e.trans (map_zero _).symm))

/-- A short Weierstrass equation has odd cubic degree, so no nonzero affine-linear
expression in its ordinate vanishes in the generic function field. -/
theorem affine_ne {x y : L} (tx : Transcendental F x) (A B : F)
    (curve : y^2=x^3+algebraMap F L A*x+algebraMap F L B) (p q : F[X])
    (nonzero : p≠0 ∨ q≠0) : aeval x p+aeval x q*y≠0 := by
  by_cases qn : q=0
  · subst q
    simpa using polynomial_ne tx (nonzero.resolve_right (by simp))
  let Cb : F[X] := X^3+C A*X+C B
  have deg : Cb.natDegree=3 := by dsimp [Cb];compute_degree!
  have cn : Cb ≠ 0 := by intro h;rw [h,natDegree_zero] at deg;omega
  have irr : p^2-q^2*Cb ≠0 := by
    intro e
    have E := congrArg natDegree (sub_eq_zero.mp e)
    rw [natDegree_pow,natDegree_mul (pow_ne_zero 2 qn) cn,natDegree_pow,deg] at E
    omega
  intro hz
  apply polynomial_ne tx irr
  simp only [map_sub,map_pow,map_mul,Cb,map_add,aeval_X,aeval_C,←curve]
  linear_combination (aeval x p-aeval x q*y)*hz

theorem ordinary {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ) (n : ℕ) : w (n:L)≤1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w.map_add ..).trans (by simp [ih])

end Wave17.M94
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94
open Wave16.M93.ValuedChart
variable {F L Γ : Type} [Field F] [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]

theorem gauss_parameter {x u : L} (tx : Transcendental F x)
    (p : F⟮u⟯[X]) (pn : p≠0) (rel : aeval x p=0) : Transcendental F u := by
  intro alg
  let :=  IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  exact tx ((show IsAlgebraic F⟮u⟯ x from ⟨p,pn,rel⟩).restrictScalars F)

theorem gauss_grid (w : Valuation L Γ) (v : AbsoluteValue F ℝ) (u : L) (H : gaussAt w v u)
    (T : F) (g : Γ) (step : ℕ) (vt : w (algebraMap F L T)=g^step)
    (grid : ∀ a:F,a≠0 → ∃ n:ℤ,v a=(v T)^n) :
    ∀ a:F,a≠0 → ∃ n:ℤ,w (algebraMap F L a)=g^((step:ℤ)*n) := by
  intro a ha
  obtain ⟨n,e⟩ := grid a ha
  rw [←map_zpow₀] at e
  refine ⟨n,(le_antisymm ((gauss_constants w H a _).2 e.le) ((gauss_constants w H _ a).2 e.ge)).trans ?_⟩
  rw [map_zpow₀,map_zpow₀,vt,zpow_mul,zpow_natCast]

theorem bounded_pow (w : Valuation L Γ) (D : Derivation F L L) (r : Γ) {a:L}
    (h : bounded w D r a) (n : ℕ) : bounded w D r (a^n) := by
  induction n with
  | zero => simp [bounded]
  | succ n ih => rw [pow_succ];exact bounded_mul w D r ih h

theorem log_bound (w : Valuation L Γ) (D : Derivation F L L) (r : Γ) {a:L}
    (h : bounded w D r a) : w (D a/a)≤r := by
  rcases eq_or_ne a 0 with rfl|an
  · simp
  rw [map_div₀,div_le_iff₀ (w.pos_iff.mpr an)];exact h

theorem weight_of_order [CharZero L] (w : Valuation L Γ) (g : Γ) {n m : ℕ} (npos : n≠0)
    (v2 : w 2=g^n) {x:L} (xn : x≠0) (eq : n • Order.ord w x=m • Order.ord w 2) :
    w x=g^m := by
  rw [←Order.pow w xn,←Order.pow w (by norm_num : (2:L)≠0)] at eq
  have e := le_antisymm ((Order.le_iff w (pow_ne_zero _ (by norm_num : (2:L)≠0)) (pow_ne_zero _ xn)).1 eq.ge)
    ((Order.le_iff w (pow_ne_zero _ xn) (pow_ne_zero _ (by norm_num : (2:L)≠0))).1 eq.le)
  rw [map_pow,map_pow,v2,←pow_mul,mul_comm,pow_mul] at e
  exact (pow_left_inj₀ zero_le zero_le npos).1 e

theorem ord_unit (w : Valuation L Γ) {a:L} (an:a≠0) (val : w a=1) : Order.ord w a=0 := by
  rw [←Order.one w]
  exact le_antisymm ((Order.le_iff w an one_ne_zero).2 (by simp [val])) ((Order.le_iff w one_ne_zero an).2 (by simp [val]))

end Wave17.M94
end
end

/-! ## Quadratic extension and differential estimates -/

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94
open Wave16.M93.ValuedChart
variable {F L Γ : Type} [Field F] [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]

/-- If a linear expression loses its leading term, its quadratic conjugate
has full norm. The product belongs to the base, so the quotient rule recovers
the same bound even at a split residual polynomial. -/
theorem etale_quadratic (w : Valuation L Γ) (D : Derivation F L L) (rate : Γ)
    (S : Subfield L) (base : ∀ a∈S, bounded w D rate a)
    (b c z : L) (mb : b∈S) (mc : c∈S) (eq : z^2+b*z+c=0)
    (zi : w z≤1) (bi : w b≤1) (sep : w (2*z+b)=1)
    (dz : w (D z)≤rate) :
    ∀ f∈(S⟮z⟯).toSubfield, bounded w D rate f := by
  let z' := -b-z
  have zi' : w z'≤1 := (w.map_sub _ _).trans (max_le (by simpa using bi) zi)
  have dz' : w (D z')≤rate := by
    have db := base b mb
    change w (D (-b-z))≤rate
    rw [map_sub,map_neg]
    exact (w.map_sub _ _).trans (max_le (by rw [w.map_neg];exact db.trans (mul_le_of_le_one_right' bi)) dz)
  have direct (u v h : L) (mu : u∈S) (mv : v∈S) (hi : w h≤1) (dh : w (D h)≤rate)
      (full : max (w u) (w v) ≤ w (u+v*h)) : bounded w D rate (u+v*h) := by
    have du := base u mu
    have dv := base v mv
    unfold bounded
    rw [map_add,D.leibniz,smul_eq_mul,smul_eq_mul]
    apply (w.map_add _ _).trans
    apply max_le (du.trans (mul_le_mul_right ((le_max_left ..).trans full) _))
    apply (w.map_add _ _).trans
    rw [map_mul,map_mul]
    have hR : rate*w v≤rate*w (u+v*h) := mul_le_mul_right ((le_max_right ..).trans full) _
    exact max_le ((mul_le_mul_right dh _).trans ((mul_comm ..).le.trans hR))
      ((mul_le_of_le_one_left (by exact zero_le) hi).trans (dv.trans hR))
  have linear (u v : L) (mu : u∈S) (mv : v∈S) : bounded w D rate (u+v*z) := by
    by_cases full : max (w u) (w v) ≤ w (u+v*z)
    · exact direct u v z mu mv zi dz full
    have u_le : w u ≤ w v := by
      by_contra! h
      have e := w.map_add_eq_of_lt_left (x:=u) (y:=v*z)
        ((by rw [map_mul];exact mul_le_of_le_one_right' zi : w (v*z) ≤ w v).trans_lt h)
      exact full (by rw [e,max_eq_left h.le])
    have loss := lt_of_not_ge full
    rw [max_eq_right u_le] at loss
    have delta : w ((u+v*z')-(u+v*z))=w v := by
      rw [show (u+v*z')-(u+v*z)=-(v*(2*z+b)) by dsimp [z'];ring,w.map_neg,map_mul,sep,mul_one]
    have away : w (u+v*z')=w v := by
      rw [show u+v*z'=((u+v*z')-(u+v*z))+(u+v*z) by ring,
        w.map_add_eq_of_lt_left (delta ▸ loss),delta]
    have an : u+v*z'≠0 := w.pos_iff.mp (away ▸ (zero_le.trans_lt loss))
    have prod : (u+v*z)*(u+v*z')=u^2-u*v*b+v^2*c := by
      dsimp [z'];linear_combination -v^2*eq
    have mn : u^2-u*v*b+v^2*c ∈ S := S.add_mem (S.sub_mem (S.pow_mem mu _) (S.mul_mem (S.mul_mem mu mv) mb))
      (S.mul_mem (S.pow_mem mv _) mc)
    have pair := bounded_div w D rate (base _ mn)
      (direct u v z' mu mv zi' dz' (by rw [away,max_eq_right u_le]))
    rwa [←prod,mul_div_cancel_right₀ _ an] at pair
  let P : S[X] := X^2 + C (⟨b,mb⟩:S)*X+C (⟨c,mc⟩:S)
  have mon : P.Monic := by dsimp [P];monicity!
  have deg : P.natDegree=2 := by dsimp [P];compute_degree!
  have rel : aeval z P=0 := by simp only [P,map_add,map_pow,aeval_X,map_mul,aeval_C];exact eq
  have poly (p:S[X]) : bounded w D rate (aeval z p) := by
    let r := p %ₘ P
    have small : r.natDegree<2 := by
      rw [←deg];exact Polynomial.natDegree_modByMonic_lt _ mon (by intro h;simp [h] at deg)
    have e : r=C (r.coeff 0)+C (r.coeff 1)*X := by
      ext n
      rcases n with _|_|n
      · simp
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show r.natDegree<n+2 by omega)]
    have ev := Polynomial.aeval_modByMonic_eq_self_of_root (p:=p) rel
    change aeval z r=_ at ev
    rw [←ev,e]
    simp only [map_add,map_mul,aeval_C,aeval_X]
    exact linear (r.coeff 0) (r.coeff 1) (r.coeff 0).property (r.coeff 1).property
  intro f hf
  obtain ⟨a,b,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff S f).1 hf
  exact bounded_div w D rate (poly a) (poly b)
end Wave17.M94
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Wave17.M94
variable {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
namespace Residue
def Near (w : Valuation L Γ) (a b:L) : Prop := w (a-b)<1

theorem refl (w:Valuation L Γ) (a:L) : Near w a a := by simp [Near]
theorem symm (w:Valuation L Γ) {a b:L} (h:Near w a b) : Near w b a := by
  unfold Near;rw [←neg_sub a b,w.map_neg];exact h
theorem trans (w:Valuation L Γ) {a b c:L} (ab:Near w a b) (bc:Near w b c) : Near w a c := by
  unfold Near;rw [show a-c=(a-b)+(b-c) by ring];exact w.map_add_lt ab bc
theorem add (w:Valuation L Γ) {a b c d:L} (ab:Near w a b) (cd:Near w c d) : Near w (a+c) (b+d) := by
  unfold Near;rw [show a+c-(b+d)=(a-b)+(c-d) by ring];exact w.map_add_lt ab cd
theorem mul (w:Valuation L Γ) {a b c d:L} (ab:Near w a b) (cd:Near w c d) (bi:w b≤1) (ci:w c≤1) :
    Near w (a*c) (b*d) := by
  unfold Near;rw [show a*c-b*d=(a-b)*c+b*(c-d) by ring]
  apply w.map_add_lt
  · rw [map_mul];exact (mul_le_of_le_one_right' ci).trans_lt ab
  · rw [map_mul];exact (mul_le_of_le_one_left' bi).trans_lt cd
theorem red_eq (w:Valuation L Γ) (a b:w.valuationSubring) :
    IsLocalRing.residue _ a=IsLocalRing.residue _ b ↔ Near w (a:L) (b:L) := by
  rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff]
  have e := not_congr (w.isEquiv_valuation_valuationSubring 1 ((a:L)-(b:L)))
  change w.valuationSubring.valuation ((a:L)-(b:L))<1 ↔ w ((a:L)-(b:L))<1
  simpa only [map_one,not_le] using e.symm
theorem norm (w:Valuation L Γ) {a b:L} (h:Near w a b) (hb:w b=1) : w a=1 := by
  rw [show a=b+(a-b) by ring,w.map_add_eq_of_lt_left (hb ▸ h),hb]
end Residue
end Wave17.M94
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94
namespace Residue
variable {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
theorem term_mul (w:Valuation L Γ) (g:Γ) {a b:L} {i j:ℕ} (u:w a≤g^i) (v:w b≤g^j) : w (a*b)≤g^(i+j) := by rw [map_mul,pow_add];exact mul_le_mul' u v
theorem term_pow (w:Valuation L Γ) (g:Γ) {a:L} {i:ℕ} (u:w a≤g^i) (n:ℕ) : w (a^n)≤g^(i*n) := by rw [map_pow,pow_mul];exact pow_le_pow_left' u n
theorem term_int (w:Valuation L Γ) (g:Γ) (n:ℕ) : w (n:L)≤g^0 := by simpa using ordinary w n
end Residue
end Wave17.M94
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ]

/-- Leading unit in a totally ramified simple extension, with explicit
polynomial reduction and the dominant basis index. -/
theorem ramified_unit (w:Valuation L Γ) (q:Γ) (qp:0<q) (ql:q<1)
    (S:Subfield L) (z:L) (P:S[X]) (mon:P.Monic) (deg:P.natDegree=8) (rel:aeval z P=0)
    (wz:w z=q^(13:ℤ)) (grid:∀ a∈S,a≠0 → ∃ n:ℤ,w a=q^(8*n))
    (f:L) (hf:f∈(S⟮z⟯).toSubfield) (unit:w f=1) : ∃ a:S, w (a:L)=1 ∧ Residue.Near w f (a:L) := by
  classical
  have int : IsIntegral S z := ⟨P,mon,rel⟩
  change f∈(S⟮z⟯).toSubalgebra at hf
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic int.isAlgebraic,Algebra.adjoin_singleton_eq_range_aeval] at hf
  obtain ⟨p,ef⟩ := hf
  let r:=p%ₘP
  have small : r.natDegree<8 := by rw [←deg];exact natDegree_modByMonic_lt _ mon (by intro e;simp [e] at deg)
  let term (i:ℕ) := (r.coeff i:L)*z^i
  have e : f=∑ i∈r.support,term i := by
    rw [←ef];change aeval z p=_
    rw [←aeval_modByMonic_eq_self_of_root (p:=p) rel];change aeval z r=_
    rw [aeval_eq_sum_range];exact (Polynomial.sum_over_range r (f:=fun i a => (a:L)*z^i) (by simp)).symm
  have weights (i:ℕ) (hi:i∈r.support) : ∃ n:ℤ,w (term i)=q^(8*n+13*(i:ℤ)) := by
    obtain ⟨n,en⟩ := grid _ (r.coeff i).property (by simpa using (Polynomial.mem_support_iff.mp hi))
    refine ⟨n,?_⟩;dsimp [term];rw [map_mul,map_pow,wz,en,zpow_add₀ qp.ne',zpow_mul q 13,zpow_natCast]
  have hne:r.support.Nonempty := by
    by_contra! h;rw [e,h,Finset.sum_empty,map_zero] at unit;exact zero_ne_one unit
  obtain ⟨i,hi,maxi⟩:=Finset.exists_max_image r.support (fun n => w (term n)) hne
  have strict (j:ℕ) (hj:j∈r.support) (ne:j≠i) : w (term j)<w (term i) := by
    apply lt_of_le_of_ne (maxi j hj);intro eq
    obtain ⟨a,ea⟩:=weights i hi;obtain ⟨b,eb⟩:=weights j hj
    rw [ea,eb] at eq
    have := (zpow_right_strictAnti₀ qp ql).injective eq
    have ii:=Polynomial.le_natDegree_of_mem_supp _ hi;have jj:=Polynomial.le_natDegree_of_mem_supp _ hj
    omega
  have ei:w f=w (term i) := by rw [e];apply w.map_sum_eq_of_lt hi;intro j hj;exact strict j (Finset.mem_sdiff.mp hj).1 (by simpa using (Finset.mem_sdiff.mp hj).2)
  obtain ⟨a,ea⟩:=weights i hi
  have zz : q^(8*a+13*(i:ℤ))=q^(0:ℤ) := by rw [←ea,←ei,unit,zpow_zero]
  have := (zpow_right_strictAnti₀ qp ql).injective zz
  have := Polynomial.le_natDegree_of_mem_supp _ hi
  have iz:i=0 := by omega
  subst i
  have c : term 0=(r.coeff 0:L) := by simp [term]
  refine ⟨r.coeff 0,c ▸ ei.symm.trans unit,?_⟩
  unfold Residue.Near
  rw [←c,e,←Finset.sum_erase_add _ _ hi,add_sub_cancel_right]
  apply w.map_sum_lt one_ne_zero
  intro i hi';rw [←unit,ei]
  exact strict i (Finset.mem_of_mem_erase hi') (Finset.ne_of_mem_erase hi')

end Wave17.M94
end
end

/-! ## Leading coefficients of logarithmic derivatives -/

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.TypeII
open Wave16.M93.ValuedChart
variable {F L Γ:Type} [Field F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]

omit [CharZero L] in
private theorem unit_rep (w:Valuation L Γ) (v:AbsoluteValue F ℝ) (U b:L) (H:gaussAt w v U)
    (mem:b∈F⟮U⟯) (unit:w b=1) : ∃ p q:F[X], (∀ i,w (algebraMap F L (p.coeff i))≤1 ∧ w (algebraMap F L (q.coeff i))≤1) ∧
    w (aeval U p)=1 ∧ w (aeval U q)=1 ∧ b=aeval U p/aeval U q := by
  obtain ⟨P,Q,e⟩:=(IntermediateField.mem_adjoin_simple_iff F b).mp mem
  have bn:b≠0:=w.pos_iff.mp (unit ▸ zero_lt_one)
  have nz:=div_ne_zero_iff.mp (e ▸ bn)
  have same:w (aeval U P)=w (aeval U Q):=by rw [e,map_div₀,div_eq_one_iff_eq ((w.pos_iff.mpr nz.2).ne')] at unit;exact unit
  obtain ⟨i,lead⟩:=Q.exists_eq_gaussNorm v 1
  simp only [one_pow,mul_one] at lead
  let c:=Q.coeff i
  have wc:w (algebraMap F L c)=w (aeval U Q):=by rw [←aeval_C U,le_antisymm_iff];constructor <;> apply (H _ _).2 <;> rw [gaussNorm_C,lead]
  have cn:c≠0:=by intro z;rw [z,map_zero,map_zero] at wc;exact (w.pos_iff.mpr nz.2).ne' wc.symm
  have divU (A:F[X]):aeval U (C c⁻¹*A)=aeval U A/(algebraMap F L c):=by simp [div_eq_mul_inv,mul_comm]
  have good (A:F[X]) (vA:w (aeval U A)=w (aeval U Q)) (j:ℕ):w (algebraMap F L ((C c⁻¹*A).coeff j))≤1:=by
    rw [Polynomial.coeff_C_mul,map_mul,map_inv₀,map_mul,map_inv₀,inv_mul_le_one₀ (w.pos_iff.mpr ((_root_.map_ne_zero (algebraMap F L)).2 cn)),wc,←vA,←aeval_C U]
    apply (H _ _).2;rw [gaussNorm_C];simpa using A.le_gaussNorm v (c:=1) zero_le_one j
  refine ⟨C c⁻¹*P,C c⁻¹*Q,fun j=>⟨good P same j,good Q rfl j⟩,?_,?_,?_⟩
  · rw [divU,map_div₀,wc,same,div_self ((w.pos_iff.mpr nz.2).ne')]
  · rw [divU,map_div₀,wc,div_self ((w.pos_iff.mpr nz.2).ne')]
  · rw [divU,divU,e];field_simp [(_root_.map_ne_zero (algebraMap F L)).2 cn,nz.2]

omit [CharZero L] in
private theorem near_log (w:Valuation L Γ) (D:Derivation F L L) {σ a b:L}
    (sn:σ≠0) (ua:w a=1) (ub:w b=1) (ab:Residue.Near w a b)
    (ba:bounded w D (w σ) (a-b)) (bb:bounded w D (w σ) b) :
    Residue.Near w (D a/(a*σ)) (D b/(b*σ)) := by
  have an:=w.pos_iff.mp (ua ▸ zero_lt_one);have bn:=w.pos_iff.mp (ub ▸ zero_lt_one)
  unfold Residue.Near
  rw [show D a/(a*σ)-D b/(b*σ)=(D (a-b)/σ)/a-(D b/(b*σ))*((a-b)/a) by rw [map_sub];field_simp [an,bn,sn];ring]
  apply (w.map_sub ..).trans_lt;apply max_lt
  · rw [map_div₀,map_div₀,ua,div_one,div_lt_one₀ (w.pos_iff.mpr sn)]
    exact ba.trans_lt (mul_lt_of_lt_one_right (w.pos_iff.mpr sn) ab)
  · rw [map_mul,map_div₀,map_div₀,map_mul,ua,ub,one_mul,div_one]
    have le:w (D b)/w σ≤1:=by rw [div_le_one₀ (w.pos_iff.mpr sn)];simpa only [bounded,ub,mul_one] using bb
    exact (mul_le_of_le_one_left' le).trans_lt ab

/-- For every rational function, P and Q reduce to nonzero residue polynomials.
Their formal derivatives compute the logarithmic derivative of R=P/Q. -/
theorem leading (w:Valuation L Γ) (v:AbsoluteValue F ℝ) (na:IsNonarchimedean v) (D:Derivation F L L)
    (M:Subfield L) (U π σ:L) (mπ:π∈M) (H:gaussAt w v U) (g:Γ) (gp:0<g) (gl:g<1)
    (v2:w 2=g^8) (vπ:w π=g) (vσ:w σ=g^7) (dU:Residue.Near w (D U/σ) (U^2))
    (dπ:Residue.Near w (D π/(π*σ)) (U^2)) (base:∀ a∈(F⟮U⟯).toSubfield,a∈M)
    (bounds:∀ a∈M,bounded w D (g^7) a ∧ (a≠0 → ∃ n:ℤ,w a=g^n))
    (descend:∀ b∈M,w b=1 → ∃ a∈F⟮U⟯, w a=1 ∧ Residue.Near w b a) (f:L) (mf:f∈M) (nf:f≠0) :
    ∃ (n:ℤ) (p q:F[X]), w f=g^n ∧
      (∀ i,w (algebraMap F L (p.coeff i))≤1 ∧ w (algebraMap F L (q.coeff i))≤1) ∧
      w (aeval U p)=1 ∧ w (aeval U q)=1 ∧ Residue.Near w (f/π^n) (aeval U p/aeval U q) ∧
      Residue.Near w (D f/(f*σ)) (U^2*((n%2:ℤ)+aeval U p.derivative/aeval U p-aeval U q.derivative/aeval U q)) := by
  obtain ⟨n,vf⟩:=(bounds f mf).2 nf
  let b:=f/π^n
  have pn:=w.pos_iff.mp (vπ ▸ gp);have sn:=w.pos_iff.mp (vσ ▸ pow_pos gp 7)
  have mb:b∈M:=M.div_mem mf (M.zpow_mem mπ n)
  have ub:w b=1:=by dsimp [b];rw [map_div₀,map_zpow₀,vπ,vf,div_self (zpow_ne_zero _ gp.ne')]
  obtain ⟨a,ma,ua,near⟩:=descend b mb ub
  obtain ⟨p,q,ints,up,uq,eq⟩:=unit_rep w v U a H ma ua
  refine ⟨n,p,q,vf,ints,up,uq,eq ▸ near,?_⟩
  let l:=aeval U p.derivative/aeval U p-aeval U q.derivative/aeval U q
  have pn':=w.pos_iff.mp (up ▸ zero_lt_one);have qn:=w.pos_iff.mp (uq ▸ zero_lt_one)
  have diff (P:F[X]):w (aeval U P.derivative)≤w (aeval U P):=by
    apply (H _ _).2;obtain ⟨i,e⟩:=P.derivative.exists_eq_gaussNorm v 1
    rw [e,one_pow,mul_one,coeff_derivative,map_mul]
    have hi : v ((i+1:ℕ):F)≤1:=na.apply_natCast_le_one (by simp) (map_one v)
    exact (mul_le_of_le_one_right (v.nonneg _) (by simpa only [Nat.cast_add,Nat.cast_one] using hi)).trans (by simpa using P.le_gaussNorm v (c:=1) zero_le_one (i+1))
  have li:w l≤1:=by apply (w.map_sub ..).trans;apply max_le <;> rw [map_div₀,div_le_one₀ (w.pos_iff.mpr (by assumption))] <;> exact diff _
  have db:=near_log w D sn ub ua near (by rw [vσ];exact (bounds _ (M.sub_mem mb (base a ma))).1) (by rw [vσ];exact (bounds a (base a ma)).1)
  have algebra:D a/(a*σ)=(D U/σ)*l:=by rw [eq,D.leibniz_div,D.map_aeval,D.map_aeval];simp only [smul_eq_mul,l];field_simp [pn',qn,sn]
  rw [algebra] at db
  have da:=Residue.trans w db (Residue.mul w dU (Residue.refl w l) (by simp [gauss_unit w H]) li)
  have const (i:ℤ):w (i:L)≤1:=by cases i with
    | ofNat m => change w (((m:ℤ):L))≤1;rw [Int.cast_natCast];exact ordinary w m
    | negSucc m => simpa only [Int.cast_negSucc,w.map_neg,Nat.cast_add,Nat.cast_one] using ordinary w (m+1)
  have parity:Residue.Near w (n:L) ((n%2:ℤ):L):=by
    unfold Residue.Near;rw [show (n:L)-((n%2:ℤ):L)=2*((n/2:ℤ):L) by exact_mod_cast (show n-n%2=2*(n/2) by omega),map_mul]
    exact (mul_le_of_le_one_right' (const _)).trans_lt (v2 ▸ pow_lt_one₀ gp.le gl (by decide))
  have dp:=Residue.mul w parity dπ (const _) (by rw [show w (D π/(π*σ))=1 from Residue.norm w dπ (by simp [gauss_unit w H])])
  have bn:=w.pos_iff.mp (ub ▸ zero_lt_one)
  have prod:D f/(f*σ)=(n:L)*(D π/(π*σ))+D b/(b*σ):=by
    have ef:f=π^n*b:=by dsimp [b];field_simp [pn]
    conv_lhs=>rw [ef,D.leibniz,D.leibniz_zpow]
    simp only [smul_eq_mul,zsmul_eq_mul,zpow_sub₀ pn,zpow_one]
    field_simp [pn,bn,sn];ring
  rw [prod];convert Residue.add w dp da using 1 ; dsimp [l] ; ring
end Wave17.M94.TypeII
end
end

/-! ## The Artin–Schreier residue -/

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94
namespace Quartic
variable {L Γ : Type} [Field L] [CharZero L] [LinearOrderedCommGroupWithZero Γ]
/-- Reduction on the extremal quartic chart. The unit Gauss parameter is d π⁵/H. -/
theorem artin_schreier (w:Valuation L Γ) (g:Γ) (gp:0<g) (gl:g<1) (t d h z:L)
    (ht:t^4=2) (hh:3*d^2-h-2*t*(t^2*(1+t^2))=0)
    (hz:3*z^2+6*((1+t^2+t)*d+t^2*(1+t^2))*z-d*(h-4*t*(t^2*(1+t^2)))+6*(1+t^2)*t*d^2=0)
    (v2:w 2=g^8) (vt':w t=g^2) (vd':w d=g^7) (vh':w h=g^17) (vz:w z≤g^12) :
    Residue.Near w ((z/t^6)^2+z/t^6) (1+1/(d*t^5/h)) := by
  have vt:=vt'.le;have vd:=vd'.le;have vh:=vh'.le
  have tn:=w.pos_iff.mp (vt' ▸ pow_pos gp 2);have dn:=w.pos_iff.mp (vd' ▸ pow_pos gp 7);have hn:=w.pos_iff.mp (vh' ▸ pow_pos gp 17)
  have v3:w (3:L)=1:=by rw [show (3:L)=1+2 by norm_num,w.map_add_eq_of_lt_left (by rw [map_one,v2];exact pow_lt_one₀ gp.le gl (by decide)),map_one]
  have den:w (9*d*t^12)=g^31:=by rw [show (9:L)=3^2 by norm_num,map_mul,map_mul,map_pow,map_pow,v3,vd',vt',one_pow,one_mul,←pow_mul,←pow_add]
  exact show Residue.Near w _ _ from by
    unfold Residue.Near
    have id₁ : (z/t^6)^2+z/t^6-(1+1/(d*t^5/h))=(-9*d*t^12+9*d*t^6*z+9*d*z^2-9*h*t^7)/(9*d*t^12) := by field_simp [tn,dn,hn];ring
    have id₂ : (-9*d*t^12+9*d*t^6*z+9*d*z^2-9*h*t^7:L)=-(9*2^2*z*d)+-(9*2^2*z*t^3)+-(3*2*z*t^2*h)+-(3*2^3*z*t^2)+-(3*2*z*t*h)+-(3*2^4*z*t)+-(3*2*z*h)+-(3*2^3*z)+-(3*2*d*t^3*h)+-(3*2^4*d*t^2)+-(3*2*d*t*h)+-(9*2^4*d)+-(5*2^2*t^3*h)+-(3*2^4*t^2)+-(2^2*t*h)+h^2+-(2^6) := by linear_combination (3*d)*hz+(-6*d*t^3-6*d*t+h-4*t^5-4*t^3-6*t^2*z-6*t*z-6*z)*hh+(-9*d*t^8-30*d*t^4+9*d*t^2*z-24*d*t^2-18*d*z-72*d-9*h*t^3-2*h*t-8*t^6-16*t^4-12*t^3*z-12*t^2*z-24*t^2-24*t*z-12*z-32)*(sub_eq_zero.mpr ht)
    rw [id₁,id₂,map_div₀,den,div_lt_one₀ (pow_pos gp 31)]
    repeat' apply w.map_add_lt
    · exact ((show w (-(9*2^2*z*d))≤g^35 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 9) (Residue.term_pow w g v2.le 2)) vz) vd))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 31<35))
    · exact ((show w (-(9*2^2*z*t^3))≤g^34 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 9) (Residue.term_pow w g v2.le 2)) vz) (Residue.term_pow w g vt 3)))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 31<34))
    · exact ((show w (-(3*2*z*t^2*h))≤g^41 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 3) v2.le) vz) (Residue.term_pow w g vt 2)) vh))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 31<41))
    · exact ((show w (-(3*2^3*z*t^2))≤g^40 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 3) (Residue.term_pow w g v2.le 3)) vz) (Residue.term_pow w g vt 2)))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 31<40))
    · exact ((show w (-(3*2*z*t*h))≤g^39 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 3) v2.le) vz) vt) vh))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 31<39))
    · exact ((show w (-(3*2^4*z*t))≤g^46 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 3) (Residue.term_pow w g v2.le 4)) vz) vt))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 31<46))
    · exact ((show w (-(3*2*z*h))≤g^37 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 3) v2.le) vz) vh))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 31<37))
    · exact ((show w (-(3*2^3*z))≤g^36 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 3) (Residue.term_pow w g v2.le 3)) vz))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 31<36))
    · exact ((show w (-(3*2*d*t^3*h))≤g^38 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 3) v2.le) vd) (Residue.term_pow w g vt 3)) vh))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 31<38))
    · exact ((show w (-(3*2^4*d*t^2))≤g^43 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 3) (Residue.term_pow w g v2.le 4)) vd) (Residue.term_pow w g vt 2)))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 31<43))
    · exact ((show w (-(3*2*d*t*h))≤g^34 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 3) v2.le) vd) vt) vh))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 31<34))
    · exact ((show w (-(9*2^4*d))≤g^39 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 9) (Residue.term_pow w g v2.le 4)) vd))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 31<39))
    · exact ((show w (-(5*2^2*t^3*h))≤g^39 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 5) (Residue.term_pow w g v2.le 2)) (Residue.term_pow w g vt 3)) vh))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 31<39))
    · exact ((show w (-(3*2^4*t^2))≤g^36 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 3) (Residue.term_pow w g v2.le 4)) (Residue.term_pow w g vt 2)))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 31<36))
    · exact ((show w (-(2^2*t*h))≤g^35 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 2) vt) vh))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 31<35))
    · exact ((Residue.term_pow w g vh 2)).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 31<34))
    · exact ((show w (-(2^6))≤g^48 by rw [w.map_neg];exact (Residue.term_pow w g v2.le 6))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 31<48))
end Quartic
end Wave17.M94
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94
namespace TypeII
variable {F L Γ : Type} [Field F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
/-- The reduced equations and the two generator values of the scaled derivation. -/
theorem residue_coordinates (w:Valuation L Γ) (g:Γ) (gp:0<g) (gl:g<1) (D:Derivation F L L) (x z k:L)
    (eq:z^2+2*x*z-(x-3)*k-6*x-8=0) (key:x^2+2*x+2-k=0)
    (dx:D x=2*(x+z)) (dz:D z=3*x^2+2-2*(x+z)) (dk:D k=4*(x+1)*(x+z))
    (v2:w 2=g^8) (vx':w x=g^4) (vz':w z=g^6) (vk':w k=g^13) :
    let T:=k^8/8192;let X:=64*x/k^4;let Z:=512*z/k^6
    let U:=4*x*z/k^2;let π:=k^5/256;let σ:=k^3/16
    Residue.Near w (T*X^2) 1 ∧ Residue.Near w (Z^2) (X^3) ∧
    Residue.Near w (U^2) X ∧ Residue.Near w (8*z/(x*k^2)) U ∧
    Residue.Near w (D U/σ) (U^2) ∧ Residue.Near w (D π/(π*σ)) (U^2) := by
  have vx:=vx'.le;have vz:=vz'.le;have vk:=vk'.le
  have xn:=w.pos_iff.mp (vx' ▸ pow_pos gp 4);have kn:=w.pos_iff.mp (vk' ▸ pow_pos gp 13)
  have dc (n:ℕ):D (n:L)=0:=D.map_natCast n
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  ·
    unfold Residue.Near
    have id₁ : k^8/8192*(64*x/k^4)^2-1=(x^2-2)/(2) := by field_simp [kn,xn];ring
    have id₂ : (x^2-2:L)=-(2*x)+k+-(2^2) := by linear_combination (1)*key
    rw [id₁,id₂,map_div₀,show w (2:L)=g^8 by rw [v2],div_lt_one₀ (pow_pos gp 8)]
    repeat' apply w.map_add_lt
    · exact ((show w (-(2*x))≤g^12 by rw [w.map_neg];exact (Residue.term_mul w g v2.le vx))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 8<12))
    · exact (vk).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 8<13))
    · exact ((show w (-(2^2))≤g^16 by rw [w.map_neg];exact (Residue.term_pow w g v2.le 2))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 8<16))
  ·
    unfold Residue.Near
    have id₁ : (512*z/k^6)^2-(64*x/k^4)^3=(-262144*x^3+262144*z^2)/(k^12) := by field_simp [kn,xn];ring
    have id₂ : (-262144*x^3+262144*z^2:L)=-(2^19*z*x)+2^20*x+-(2^18*k)+2^20 := by linear_combination (262144)*eq+(524288-262144*x)*key
    rw [id₁,id₂,map_div₀,show w (k^12:L)=g^156 by rw [map_pow,vk',←pow_mul],div_lt_one₀ (pow_pos gp 156)]
    repeat' apply w.map_add_lt
    · exact ((show w (-(2^19*z*x))≤g^162 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 19) vz) vx))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 156<162))
    · exact ((Residue.term_mul w g (Residue.term_pow w g v2.le 20) vx)).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 156<164))
    · exact ((show w (-(2^18*k))≤g^157 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_pow w g v2.le 18) vk))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 156<157))
    · exact ((Residue.term_pow w g v2.le 20)).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 156<160))
  ·
    unfold Residue.Near
    have id₁ : (4*x*z/k^2)^2-64*x/k^4=(16*x^2*z^2-64*x)/(k^4) := by field_simp [kn,xn];ring
    have id₂ : (16*x^2*z^2-64*x:L)=-(2^5*z*x*k)+-(2^6*z*x)+2^6*z*k+-(2^7*z)+2^4*x*k^2+7*2^5*x*k+-(2^7*x)+-(5*2^4*k^2)+3*2^5*k+2^7 := by linear_combination (16*x^2)*eq+(16*k*x-80*k-32*x*z+96*x+64*z-64)*key
    rw [id₁,id₂,map_div₀,show w (k^4:L)=g^52 by rw [map_pow,vk',←pow_mul],div_lt_one₀ (pow_pos gp 52)]
    repeat' apply w.map_add_lt
    · exact ((show w (-(2^5*z*x*k))≤g^63 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 5) vz) vx) vk))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<63))
    · exact ((show w (-(2^6*z*x))≤g^58 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 6) vz) vx))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<58))
    · exact ((Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 6) vz) vk)).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<67))
    · exact ((show w (-(2^7*z))≤g^62 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_pow w g v2.le 7) vz))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<62))
    · exact ((Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 4) vx) (Residue.term_pow w g vk 2))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<62))
    · exact ((Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 7) (Residue.term_pow w g v2.le 5)) vx) vk)).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<57))
    · exact ((show w (-(2^7*x))≤g^60 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_pow w g v2.le 7) vx))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<60))
    · exact ((show w (-(5*2^4*k^2))≤g^58 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 5) (Residue.term_pow w g v2.le 4)) (Residue.term_pow w g vk 2)))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<58))
    · exact ((Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 3) (Residue.term_pow w g v2.le 5)) vk)).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<53))
    · exact ((Residue.term_pow w g v2.le 7)).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<56))
  ·
    unfold Residue.Near
    have id₁ : 8*z/(x*k^2)-4*x*z/k^2=(-4*x^2*z+8*z)/(k^2*x) := by field_simp [kn,xn];ring
    have id₂ : (-4*x^2*z+8*z:L)=2^3*z*x+-(2^2*z*k)+2^4*z := by linear_combination (-4*z)*key
    rw [id₁,id₂,map_div₀,show w (k^2*x:L)=g^30 by simp only [map_mul,map_pow,vk',vx',←pow_mul,←pow_add],div_lt_one₀ (pow_pos gp 30)]
    repeat' apply w.map_add_lt
    · exact ((Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 3) vz) vx)).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 30<34))
    · exact ((show w (-(2^2*z*k))≤g^35 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 2) vz) vk))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 30<35))
    · exact ((Residue.term_mul w g (Residue.term_pow w g v2.le 4) vz)).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 30<38))
  ·
    unfold Residue.Near
    have id₁ : D (4*x*z/k^2)/(k^3/16)-(4*x*z/k^2)^2=(-16*k^2*x^2*z^2+192*k*x^3-128*k*x^2+128*k*x+128*k*z^2-512*x^3*z-512*x^2*z^2-512*x^2*z-512*x*z^2)/(k^6) := by simp only [D.leibniz_div,D.leibniz_pow,D.leibniz,show D (4:L)=0 from dc 4,dx,dz,dk,smul_eq_mul,nsmul_eq_mul];field_simp [kn,xn];ring
    have id₂ : (-16*k^2*x^2*z^2+192*k*x^3-128*k*x^2+128*k*x+128*k*z^2-512*x^3*z-512*x^2*z^2-512*x^2*z-512*x*z^2:L)=2^5*z*x*k^3+2^6*z*x*k^2+2^8*z*x*k+-(2^6*z*k^3)+2^7*z*k^2+-(2^9*z*k)+2^10*z+-(2^4*x*k^4)+-(7*2^5*x*k^3)+-(2^7*x*k^2)+-(3*2^10*x*k)+2^12*x+5*2^4*k^4+-(3*2^5*k^3)+2^10*k^2+-(3*2^10*k)+2^11 := by linear_combination (-16*k^2*x^2+128*k-512*x^2-512*x)*eq+(-16*k^3*x+80*k^3+32*k^2*x*z-96*k^2*x-64*k^2*z+64*k^2-320*k*x+1536*k+512*x*z-3072*x-512*z-1024)*key
    rw [id₁,id₂,map_div₀,show w (k^6:L)=g^78 by rw [map_pow,vk',←pow_mul],div_lt_one₀ (pow_pos gp 78)]
    repeat' apply w.map_add_lt
    · exact ((Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 5) vz) vx) (Residue.term_pow w g vk 3))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 78<89))
    · exact ((Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 6) vz) vx) (Residue.term_pow w g vk 2))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 78<84))
    · exact ((Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 8) vz) vx) vk)).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 78<87))
    · exact ((show w (-(2^6*z*k^3))≤g^93 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 6) vz) (Residue.term_pow w g vk 3)))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 78<93))
    · exact ((Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 7) vz) (Residue.term_pow w g vk 2))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 78<88))
    · exact ((show w (-(2^9*z*k))≤g^91 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 9) vz) vk))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 78<91))
    · exact ((Residue.term_mul w g (Residue.term_pow w g v2.le 10) vz)).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 78<86))
    · exact ((show w (-(2^4*x*k^4))≤g^88 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 4) vx) (Residue.term_pow w g vk 4)))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 78<88))
    · exact ((show w (-(7*2^5*x*k^3))≤g^83 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 7) (Residue.term_pow w g v2.le 5)) vx) (Residue.term_pow w g vk 3)))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 78<83))
    · exact ((show w (-(2^7*x*k^2))≤g^86 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 7) vx) (Residue.term_pow w g vk 2)))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 78<86))
    · exact ((show w (-(3*2^10*x*k))≤g^97 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 3) (Residue.term_pow w g v2.le 10)) vx) vk))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 78<97))
    · exact ((Residue.term_mul w g (Residue.term_pow w g v2.le 12) vx)).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 78<100))
    · exact ((Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 5) (Residue.term_pow w g v2.le 4)) (Residue.term_pow w g vk 4))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 78<84))
    · exact ((show w (-(3*2^5*k^3))≤g^79 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 3) (Residue.term_pow w g v2.le 5)) (Residue.term_pow w g vk 3)))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 78<79))
    · exact ((Residue.term_mul w g (Residue.term_pow w g v2.le 10) (Residue.term_pow w g vk 2))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 78<106))
    · exact ((show w (-(3*2^10*k))≤g^93 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 3) (Residue.term_pow w g v2.le 10)) vk))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 78<93))
    · exact ((Residue.term_pow w g v2.le 11)).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 78<88))
  ·
    unfold Residue.Near
    have id₁ : D (k^5/256)/(k^5/256*(k^3/16))-(4*x*z/k^2)^2=(-16*x^2*z^2+320*x^2+320*x*z+320*x+320*z)/(k^4) := by simp only [D.leibniz_div,D.leibniz_pow,show D (256:L)=0 from dc 256,dk,smul_eq_mul,nsmul_eq_mul];field_simp [kn,xn];ring
    have id₂ : (-16*x^2*z^2+320*x^2+320*x*z+320*x+320*z:L)=2^5*z*x*k+3*2^7*z*x+-(2^6*z*k)+7*2^6*z+-(2^4*x*k^2)+-(7*2^5*x*k)+-(2^8*x)+5*2^4*k^2+7*2^5*k+-(3*2^8) := by linear_combination (-16*x^2)*eq+(-16*k*x+80*k+32*x*z-96*x-64*z+384)*key
    rw [id₁,id₂,map_div₀,show w (k^4:L)=g^52 by rw [map_pow,vk',←pow_mul],div_lt_one₀ (pow_pos gp 52)]
    repeat' apply w.map_add_lt
    · exact ((Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 5) vz) vx) vk)).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<63))
    · exact ((Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 3) (Residue.term_pow w g v2.le 7)) vz) vx)).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<66))
    · exact ((show w (-(2^6*z*k))≤g^67 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 6) vz) vk))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<67))
    · exact ((Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 7) (Residue.term_pow w g v2.le 6)) vz)).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<54))
    · exact ((show w (-(2^4*x*k^2))≤g^62 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_pow w g v2.le 4) vx) (Residue.term_pow w g vk 2)))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<62))
    · exact ((show w (-(7*2^5*x*k))≤g^57 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 7) (Residue.term_pow w g v2.le 5)) vx) vk))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<57))
    · exact ((show w (-(2^8*x))≤g^68 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_pow w g v2.le 8) vx))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<68))
    · exact ((Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 5) (Residue.term_pow w g v2.le 4)) (Residue.term_pow w g vk 2))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<58))
    · exact ((Residue.term_mul w g (Residue.term_mul w g (Residue.term_int w g 7) (Residue.term_pow w g v2.le 5)) vk)).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<53))
    · exact ((show w (-(3*2^8))≤g^64 by rw [w.map_neg];exact (Residue.term_mul w g (Residue.term_int w g 3) (Residue.term_pow w g v2.le 8)))).trans_lt (pow_right_strictAnti₀ gp gl (by decide : 52<64))
end TypeII
end Wave17.M94
end
end

/-! ## The finite witness covers -/

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Wave17.M94
attribute [local simp] Order.one Order.mul Order.neg Order.pow
namespace Quartic

private theorem ordered {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (A p C E a B Y L : G) (pos : 0<A) (vt : 4 • p=A) (vc : C=0) (ve : E=0)
    (h1 : Order.Tied [A+3 • p+C+a, A+2 • p+C+B, A+p+C+2 • a, A+E+a+B, 3 • a, 2 • B])
    (h2 : Order.Tied [A+3 • p+C, 2 • A+p+C+a, A+E+B, 2 • a, L])
    (h3 : Order.Tied [4 • p+2 • C, A+2 • p+a, C+2 • a, 3 • a, 3 • A+a, 2 • Y])
    : 8 • (A+Y-a) ≤ 5 • A ∨ 8 • (L-B) ≤ 5 • A := by
  simp only [Order.Tied, Order.tiesAux, List.cons_append, List.nil_append, Order.exists_compete, List.not_mem_nil, false_and, exists_false, or_false, and_true] at h1 h2 h3
  by_cases side : 8 • a < 7 • A
  · right
    have bz : 2 • B=3 • a := by clear h2 h3; grind (splits := 64)
    have db : L=2 • a := by clear h1 h3; grind (splits := 64)
    clear h1 h2 h3; grind (splits := 64)
  · left
    have yy : 2 • Y=A := by clear h1 h2; grind (splits := 64)
    clear h1 h2 h3; grind (splits := 64)

theorem bounds {K Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (small : w 2<1) (t c e d z y b : K)
    (nt : t≠0) (nc : c≠0) (ne : e≠0) (nd : d≠0) (nz : z≠0) (ny : y≠0) (nb : b≠0)
    (ht : t^4=2) (hc : Order.ord w c=0) (he : Order.ord w e=0)
    (e1 : 2*t^3*c*d + 2*t^2*c*z + 2*t*c*d^2 + 2*e*d*z + -(d^3) + z^2 = 0)
    (e2 : 2*t^3*c + 2^2*t*c*d + 2*e*z + -(3*d^2) + b = 0)
    (e3 : -(t^4*c^2) + -(2*3*t^2*d) + -(3*c*d^2) + -(d^3) + -(2^3*d) + y^2 = 0)
    : 8 • (Order.ord w (2:K)+Order.ord w y-Order.ord w d) ≤ 5 • Order.ord w (2:K) ∨ 8 • (Order.ord w b-Order.ord w z) ≤ 5 • Order.ord w (2:K) := by
  have v3 := Order.three w small
  have pos : 0 < Order.ord w (2:K) := by
    rw [← Order.one w]; exact (Order.lt_iff w one_ne_zero (by norm_num)).2 (by simpa using small)
  have vt := congrArg (Order.ord w) ht
  rw [Order.pow w nt] at vt
  have vc := hc
  have ve := he
  apply ordered _ _ _ _ _ _ _ _ pos vt vc ve
  · have h := Order.tropical w ([2*t^3*c*d, 2*t^2*c*z, 2*t*c*d^2, 2*e*d*z, -(d^3), z^2] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e1)
    simpa [*] using h
  · have h := Order.tropical w ([2*t^3*c, 2^2*t*c*d, 2*e*z, -(3*d^2), b] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e2)
    simpa [*] using h
  · have h := Order.tropical w ([-(t^4*c^2), -(2*3*t^2*d), -(3*c*d^2), -(d^3), -(2^3*d), y^2] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e3)
    simpa [*] using h

end Quartic

end Wave17.M94
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Wave17.M94
attribute [local simp] Order.one Order.mul Order.neg Order.pow
namespace Target

private theorem ordered {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (A a C B b f : G) (pos : 0<A) 
    (h1 : Order.Tied [a, C, A])
    (h2 : Order.Tied [2 • a+C, 2 • A+C+B, 2 • B])
    (h3 : Order.Tied [2 • A+C, A+B, b])
    (h4 : Order.Tied [2 • a, 2 • A+a, 2 • A+B, f])
    : 4 • (b-a) ≤ 5 • A ∨ 4 • (f-B) ≤ 5 • A := by
  simp only [Order.Tied, Order.tiesAux, List.cons_append, List.nil_append, Order.exists_compete, List.not_mem_nil, false_and, exists_false, or_false, and_true] at h1 h2 h3 h4
  rcases lt_trichotomy a A with lo|eq|hi
  · right
    have qc : C=a := by clear h2 h3 h4; grind (splits := 64)
    have bz : 2 • B=3 • a := by clear h1 h3 h4; grind (splits := 64)
    have dz : f=2 • a := by clear h1 h2 h3; grind (splits := 64)
    clear h1 h2 h3 h4; grind (splits := 64)
  · right
    have qc : A≤C := by clear h2 h3 h4; grind (splits := 64)
    have bz : 2 • B=2 • A+C := by clear h1 h3 h4; grind (splits := 64)
    have dz : f=2 • A := by clear h1 h2 h3; grind (splits := 64)
    clear h1 h2 h3 h4; grind (splits := 64)
  · have qc : C=A := by clear h2 h3 h4; grind (splits := 64)
    by_cases cut : 4 • a≤7 • A
    · right
      have bz : 2 • B=2 • a+A := by clear h1 h3 h4; grind (splits := 64)
      have dz : f=2 • a := by clear h1 h2 h3; grind (splits := 64)
      clear h1 h2 h3 h4; grind (splits := 64)
    · left
      have zb : 4 • B>8 • A := by clear h1 h3 h4; grind (splits := 64)
      have db : b=3 • A := by clear h1 h2 h4; grind (splits := 64)
      clear h1 h2 h3 h4; grind (splits := 64)

theorem bounds {K Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (small : w 2<1) (d q z b f : K)
    (nd : d≠0) (nq : q≠0) (nz : z≠0) (nb : b≠0) (nf : f≠0)
    
    (e1 : -(d) + q + -(2) = 0)
    (e2 : -(d^2*q) + 2^2*q*z + z^2 = 0)
    (e3 : -(2^2*q) + -(2*z) + b = 0)
    (e4 : -(3*d^2) + -(2^2*d) + 2^2*z + f = 0)
    : 4 • (Order.ord w b-Order.ord w d) ≤ 5 • Order.ord w (2:K) ∨ 4 • (Order.ord w f-Order.ord w z) ≤ 5 • Order.ord w (2:K) := by
  have v3 := Order.three w small
  have pos : 0 < Order.ord w (2:K) := by
    rw [← Order.one w]; exact (Order.lt_iff w one_ne_zero (by norm_num)).2 (by simpa using small)
  apply ordered _ _ _ _ _ _ pos
  · have h := Order.tropical w ([-(d), q, -(2)] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e1)
    simpa [*] using h
  · have h := Order.tropical w ([-(d^2*q), 2^2*q*z, z^2] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e2)
    simpa [*] using h
  · have h := Order.tropical w ([-(2^2*q), -(2*z), b] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e3)
    simpa [*] using h
  · have h := Order.tropical w ([-(3*d^2), -(2^2*d), 2^2*z, f] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e4)
    simpa [*] using h

end Target

end Wave17.M94
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Wave17.M94
attribute [local simp] Order.one Order.mul Order.neg Order.pow
namespace TypeII

private theorem ordered {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (A a Y B C b f j l : G) (pos : 0<A) 
    (h1 : Order.Tied [3 • a, A+a, 2 • Y, A])
    (h2 : Order.Tied [2 • a, f, A])
    (h3 : Order.Tied [a, b, 0])
    (h4 : Order.Tied [a, l, 0])
    (h5 : Order.Tied [A+a+B, A+a, 2 • B, C+b, 3 • A])
    (h6 : Order.Tied [3 • A+a, A+B, C, j, 2 • A])
    (h7 : Order.Tied [2 • a, A+a, C, A])
    : 8 • (f-Y) ≤ 7 • A ∨ 8 • (j-B) ≤ 7 • A ∨ 8 • (2 • A+l+Y-C) ≤ 7 • A := by
  simp only [Order.Tied, Order.tiesAux, List.cons_append, List.nil_append, Order.exists_compete, List.not_mem_nil, false_and, exists_false, or_false, and_true] at h1 h2 h3 h4 h5 h6 h7
  rcases lt_trichotomy (2 • a) A with lo|eq|hi
  · left
    have df : f=2 • a := by clear h1 h3 h4 h5 h6 h7; grind (splits := 64)
    clear h2 h3 h4 h5 h6 h7; grind (splits := 64)
  · have yy : 2 • Y=A := by clear h2 h3 h4 h5 h6 h7; grind (splits := 64)
    have bb : b=0 := by clear h1 h2 h4 h5 h6 h7; grind (splits := 64)
    have ll : l=0 := by clear h1 h2 h3 h5 h6 h7; grind (splits := 64)
    by_cases big : 13 • A ≤ 8 • C
    · right;right;clear h1 h2 h3 h4 h5 h6 h7; grind (splits := 64)
    · right;left
      have cmin : A≤C := by clear h1 h2 h3 h4 h5 h6; grind (splits := 64)
      have low : C≤2 • B ∨ 3 • A≤4 • B := by clear h1 h2 h3 h4 h6 h7; grind (splits := 64)
      have dz : j=C := by clear h1 h2 h3 h4 h5 h7; grind (splits := 64)
      clear h1 h2 h3 h4 h5 h6 h7; grind (splits := 64)
  · left
    have df : f=A := by clear h1 h3 h4 h5 h6 h7; grind (splits := 64)
    have yy : 2 • Y=A := by clear h2 h3 h4 h5 h6 h7; grind (splits := 64)
    clear h1 h2 h3 h4 h5 h6 h7; grind (splits := 64)

theorem bounds {K Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (small : w 2<1) (x y z k b f j l : K)
    (nx : x≠0) (ny : y≠0) (nz : z≠0) (nk : k≠0) (nb : b≠0) (nf : f≠0) (nj : j≠0) (nl : l≠0)
    
    (e1 : -(x^3) + -(2*x) + y^2 + -(2) = 0)
    (e2 : -(3*x^2) + f + -(2) = 0)
    (e3 : -(x) + b + 3 = 0)
    (e4 : -(x) + l + -(1) = 0)
    (e5 : 2*x*z + -(2*3*x) + z^2 + -(k*b) + -(2^3) = 0)
    (e6 : 2^3*x + 2*z + -(3*k) + j + 2^2 = 0)
    (e7 : -(x^2) + -(2*x) + k + -(2) = 0)
    : 8 • (Order.ord w f-Order.ord w y) ≤ 7 • Order.ord w (2:K) ∨ 8 • (Order.ord w j-Order.ord w z) ≤ 7 • Order.ord w (2:K) ∨ 8 • (2 • Order.ord w (2:K)+Order.ord w l+Order.ord w y-Order.ord w k) ≤ 7 • Order.ord w (2:K) := by
  have v3 := Order.three w small
  have pos : 0 < Order.ord w (2:K) := by
    rw [← Order.one w]; exact (Order.lt_iff w one_ne_zero (by norm_num)).2 (by simpa using small)
  apply ordered _ _ _ _ _ _ _ _ _ pos
  · have h := Order.tropical w ([-(x^3), -(2*x), y^2, -(2)] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e1)
    simpa [*] using h
  · have h := Order.tropical w ([-(3*x^2), f, -(2)] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e2)
    simpa [*] using h
  · have h := Order.tropical w ([-(x), b, 3] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e3)
    simpa [*] using h
  · have h := Order.tropical w ([-(x), l, -(1)] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e4)
    simpa [*] using h
  · have h := Order.tropical w ([2*x*z, -(2*3*x), z^2, -(k*b), -(2^3)] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e5)
    simpa [*] using h
  · have h := Order.tropical w ([2^3*x, 2*z, -(3*k), j, 2^2] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e6)
    simpa [*] using h
  · have h := Order.tropical w ([-(x^2), -(2*x), k, -(2)] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e7)
    simpa [*] using h

end TypeII

end Wave17.M94
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Wave17.M94
open Polynomial
open scoped Polynomial IntermediateField
variable {F L Γ : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]
  [LinearOrderedCommGroupWithZero Γ]
namespace Quartic
theorem cover (w : Valuation L Γ) (small : w 2<1) (D : Derivation F L L) (T:F) (root : T^4=2) (x y : L)
    (tx : Transcendental F x) (curve : y^2=x^3+(-1)*x+(0))
    (dx : D x=2*y) (dy : D y=3*x^2+(-1)) :
    ∃ u ∈ ({-(algebraMap F L T)^2 + x - 1, -(algebraMap F L T)^2*((algebraMap F L T)^2 + 1) + y - (-(algebraMap F L T)^2 + x - 1)*((algebraMap F L T)^2 + (algebraMap F L T) + 1)} : Set L), w (2:L)^5 ≤ w (D u/u)^8 := by
  have d2 := D.map_natCast 2
  have d3 := D.map_natCast 3
  have d4 := D.map_natCast 4
  change D (2:L)=0 at d2
  change D (3:L)=0 at d3
  change D (4:L)=0 at d4
  have eq : y^2=x^3+algebraMap F L (-1:F)*x+algebraMap F L (0:F) := by norm_num [map_ofNat] at *; assumption
  let t : L := (algebraMap F L T)
  let c : L := (algebraMap F L T)^2 + 1
  let e : L := (algebraMap F L T)^2 + (algebraMap F L T) + 1
  let d : L := -(algebraMap F L T)^2 + x - 1
  let z : L := -(algebraMap F L T)^2*((algebraMap F L T)^2 + 1) + y - (-(algebraMap F L T)^2 + x - 1)*((algebraMap F L T)^2 + (algebraMap F L T) + 1)
  let b : L := -2*(algebraMap F L T)^3*((algebraMap F L T)^2 + 1) - (algebraMap F L T)*(4*(algebraMap F L T)^2 + 4)*(-(algebraMap F L T)^2 + x - 1) + 3*(-(algebraMap F L T)^2 + x - 1)^2 - (2*(algebraMap F L T)^2 + 2*(algebraMap F L T) + 2)*(-(algebraMap F L T)^2*((algebraMap F L T)^2 + 1) + y - (-(algebraMap F L T)^2 + x - 1)*((algebraMap F L T)^2 + (algebraMap F L T) + 1))
  have ht : t^4=2 := by change (algebraMap F L T)^4=_; rw [←map_pow,root,map_ofNat]
  have mapped : (algebraMap F L T)^4=2 := ht
  have nt : t≠0 := by rintro h;rw [h] at ht;norm_num at ht
  have low : w t<1 := by
    by_contra! hn;exact small.not_ge (ht ▸ (by rw [map_pow];exact one_le_pow_of_one_le' hn 4))
  have vc : w c=1 := by
    change w (t^2+1)=1
    rw [w.map_add_eq_of_lt_right (by rw [map_pow,map_one];exact pow_lt_one₀ zero_le low (by decide)),map_one]
  have ve : w e=1 := by
    change w (t^2+t+1)=1
    rw [w.map_add_eq_of_lt_right (by
      apply (w.map_add _ _).trans_lt
      rw [map_pow,map_one];exact max_lt (pow_lt_one₀ zero_le low (by decide)) low),map_one]
  have nc : c≠0 := fun h => by simp [h] at vc
  have ne : e≠0 := fun h => by simp [h] at ve
  have unit (a:L) (n:a≠0) (v:w a=1) : Order.ord w a=0 := by
    rw [←Order.one w];exact le_antisymm ((Order.le_iff w n one_ne_zero).2 (by simp [v])) ((Order.le_iff w one_ne_zero n).2 (by simp [v]))
  have nd : d≠0 := by
    have h := affine_ne tx (-1:F) (0:F) eq (-C T^2 + X - 1) (0) (by left; intro h; have g := congrArg (fun P : F[X] => P.eval 7 - P.eval 1) h; norm_num at g ; ring_nf at g ; norm_num at g)
    convert h using 1 ; simp +zetaDelta
  have nz : z≠0 := by
    have h := affine_ne tx (-1:F) (0:F) eq (C T^3 - C T^2*X + C T^2 - C T*X + C T - X + 1) (1) (by right; norm_num)
    convert h using 1 ; simp +zetaDelta ; ring
  have ny : y≠0 := by
    have h := affine_ne tx (-1:F) (0:F) eq (0) (1) (by right; norm_num)
    convert h using 1 ; simp +zetaDelta
  have nb : b≠0 := by
    have h := affine_ne tx (-1:F) (0:F) eq (2*C T^4*X - C T^4 + 3*X^2 - 4*X + 1) (-2*C T^2 - 2*C T - 2) (by left; intro h; have g := congrArg (fun P : F[X] => P.eval 2-2*P.eval 1+P.eval 0) h; norm_num at g; ring_nf at g; norm_num at g)
    convert h using 1 ; simp +zetaDelta [map_ofNat] ; ring
  have h := bounds w small t c e d z y b nt nc ne nd nz ny nb ht (unit c nc vc) (unit e ne ve)
    (by dsimp +zetaDelta; linear_combination (1)*curve + (-x^2 + x)*mapped)
    (by dsimp +zetaDelta; ring)
    (by dsimp +zetaDelta; linear_combination (1)*curve + (-(algebraMap F L T)^4 - 4*(algebraMap F L T)^2 + 3*x - 3)*mapped)
  rcases h with h|h
  · have dd : D d=2*y := by
      simp +zetaDelta [D.leibniz_pow,dx,smul_eq_mul]
    have dn : 2*y≠0 := by exact mul_ne_zero (by norm_num) ny
    refine ⟨d,by simp +zetaDelta,?_⟩
    rw [dd,←map_pow,←map_pow]
    apply (Order.le_iff w (pow_ne_zero _ (div_ne_zero dn nd)) (pow_ne_zero _ (by norm_num : (2:L)≠0))).mp
    rw [Order.pow w (div_ne_zero dn nd),Order.pow w (by norm_num : (2:L)≠0),Order.div w dn nd]
    rw [Order.mul w (by norm_num) ny];exact h
  · have dd : D z=b := by
      simp +zetaDelta [D.leibniz_pow,D.leibniz,dx,dy,smul_eq_mul] ; linear_combination (1 - 2*x)*mapped
    have dn : b≠0 := by exact nb
    refine ⟨z,by simp +zetaDelta,?_⟩
    rw [dd,←map_pow,←map_pow]
    apply (Order.le_iff w (pow_ne_zero _ (div_ne_zero dn nz)) (pow_ne_zero _ (by norm_num : (2:L)≠0))).mp
    rw [Order.pow w (div_ne_zero dn nz),Order.pow w (by norm_num : (2:L)≠0),Order.div w dn nz]
    exact h
end Quartic
end Wave17.M94
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Wave17.M94
open Polynomial
open scoped Polynomial IntermediateField
variable {F L Γ : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]
  [LinearOrderedCommGroupWithZero Γ]
namespace Target
theorem cover (w : Valuation L Γ) (small : w 2<1) (D : Derivation F L L) (x y : L)
    (tx : Transcendental F x) (curve : y^2=x^3+(4)*x+(0))
    (dx : D x=2*y) (dy : D y=3*x^2+(4)) :
    ∃ u ∈ ({x - 2, -2*x + y} : Set L), w (2:L)^5 ≤ w (D u/u)^4 := by
  have d2 := D.map_natCast 2
  have d3 := D.map_natCast 3
  have d4 := D.map_natCast 4
  change D (2:L)=0 at d2
  change D (3:L)=0 at d3
  change D (4:L)=0 at d4
  have eq : y^2=x^3+algebraMap F L (4:F)*x+algebraMap F L (0:F) := by norm_num [map_ofNat] at *; assumption
  let d : L := x - 2
  let q : L := x
  let z : L := -2*x + y
  let b : L := 2*y
  let f : L := 3*x^2 - 4*y + 4
  have nd : d≠0 := by
    have h := affine_ne tx (4:F) (0:F) eq (X - 2) (0) (by left; intro h; have g := congrArg (fun P : F[X] => P.eval 7 - P.eval 1) h; norm_num at g)
    convert h using 1 ; simp +zetaDelta [map_ofNat]
  have nq : q≠0 := by
    have h := affine_ne tx (4:F) (0:F) eq (X) (0) (by left; intro h; have g := congrArg (fun P : F[X] => P.eval 7 - P.eval 1) h; norm_num at g)
    convert h using 1 ; simp +zetaDelta
  have nz : z≠0 := by
    have h := affine_ne tx (4:F) (0:F) eq (-2*X) (1) (by right; norm_num)
    convert h using 1 ; simp +zetaDelta [map_ofNat]
  have nb : b≠0 := by
    have h := affine_ne tx (4:F) (0:F) eq (0) (2) (by right; norm_num)
    convert h using 1 ; simp +zetaDelta [map_ofNat]
  have nf : f≠0 := by
    have h := affine_ne tx (4:F) (0:F) eq (3*X^2 + 4) (-4) (by right; norm_num)
    convert h using 1 ; simp +zetaDelta [map_ofNat] ; ring
  have h := bounds w small d q z b f nd nq nz nb nf
    (by dsimp +zetaDelta; ring)
    (by dsimp +zetaDelta; linear_combination curve)
    (by dsimp +zetaDelta; ring)
    (by dsimp +zetaDelta; ring)
  rcases h with h|h
  · have dd : D d=b := by
      simp +zetaDelta [dx,d2]
    have dn : b≠0 := by exact nb
    refine ⟨d,by simp +zetaDelta,?_⟩
    rw [dd,←map_pow,←map_pow]
    apply (Order.le_iff w (pow_ne_zero _ (div_ne_zero dn nd)) (pow_ne_zero _ (by norm_num : (2:L)≠0))).mp
    rw [Order.pow w (div_ne_zero dn nd),Order.pow w (by norm_num : (2:L)≠0),Order.div w dn nd]
    exact h
  · have dd : D z=f := by
      simp +zetaDelta [D.leibniz,dx,dy,smul_eq_mul,d2] ; ring
    have dn : f≠0 := by exact nf
    refine ⟨z,by simp +zetaDelta,?_⟩
    rw [dd,←map_pow,←map_pow]
    apply (Order.le_iff w (pow_ne_zero _ (div_ne_zero dn nz)) (pow_ne_zero _ (by norm_num : (2:L)≠0))).mp
    rw [Order.pow w (div_ne_zero dn nz),Order.pow w (by norm_num : (2:L)≠0),Order.div w dn nz]
    exact h
end Target
end Wave17.M94
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Wave17.M94
open Polynomial
open scoped Polynomial IntermediateField
variable {F L Γ : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]
  [LinearOrderedCommGroupWithZero Γ]
namespace TypeII
theorem cover (w : Valuation L Γ) (small : w 2<1) (D : Derivation F L L) (x y : L)
    (tx : Transcendental F x) (curve : y^2=x^3+(2)*x+(2))
    (dx : D x=2*y) (dy : D y=3*x^2+(2)) :
    ∃ u ∈ ({y, -x + y, x^2 + 2*x + 2} : Set L), w (2:L)^7 ≤ w (D u/u)^8 := by
  have d2 := D.map_natCast 2
  have d3 := D.map_natCast 3
  have d4 := D.map_natCast 4
  change D (2:L)=0 at d2
  change D (3:L)=0 at d3
  change D (4:L)=0 at d4
  have eq : y^2=x^3+algebraMap F L (2:F)*x+algebraMap F L (2:F) := by norm_num [map_ofNat] at *; assumption
  let z : L := -x + y
  let k : L := x^2 + 2*x + 2
  let b : L := x - 3
  let f : L := 3*x^2 + 2
  let j : L := 3*x^2 - 2*y + 2
  let l : L := x + 1
  have nx : x≠0 := by
    have h := affine_ne tx (2:F) (2:F) eq (X) (0) (by left; intro h; have g := congrArg (fun P : F[X] => P.eval 7 - P.eval 1) h; norm_num at g)
    convert h using 1 ; simp +zetaDelta
  have ny : y≠0 := by
    have h := affine_ne tx (2:F) (2:F) eq (0) (1) (by right; norm_num)
    convert h using 1 ; simp +zetaDelta
  have nz : z≠0 := by
    have h := affine_ne tx (2:F) (2:F) eq (-X) (1) (by right; norm_num)
    convert h using 1 ; simp +zetaDelta
  have nk : k≠0 := by
    have h := affine_ne tx (2:F) (2:F) eq (X^2 + 2*X + 2) (0) (by left; intro h; have g := congrArg (fun P : F[X] => P.eval 7 - P.eval 1) h; norm_num at g)
    convert h using 1 ; simp +zetaDelta [map_ofNat]
  have nb : b≠0 := by
    have h := affine_ne tx (2:F) (2:F) eq (X - 3) (0) (by left; intro h; have g := congrArg (fun P : F[X] => P.eval 7 - P.eval 1) h; norm_num at g)
    convert h using 1 ; simp +zetaDelta [map_ofNat]
  have nf : f≠0 := by
    have h := affine_ne tx (2:F) (2:F) eq (3*X^2 + 2) (0) (by left; intro h; have g := congrArg (fun P : F[X] => P.eval 7 - P.eval 1) h; norm_num at g)
    convert h using 1 ; simp +zetaDelta [map_ofNat]
  have nj : j≠0 := by
    have h := affine_ne tx (2:F) (2:F) eq (3*X^2 + 2) (-2) (by right; norm_num)
    convert h using 1 ; simp +zetaDelta [map_ofNat] ; ring
  have nl : l≠0 := by
    have h := affine_ne tx (2:F) (2:F) eq (X + 1) (0) (by left; intro h; have g := congrArg (fun P : F[X] => P.eval 7 - P.eval 1) h; norm_num at g)
    convert h using 1 ; simp +zetaDelta
  have h := bounds w small x y z k b f j l nx ny nz nk nb nf nj nl
    (by linear_combination curve)
    (by dsimp +zetaDelta; ring)
    (by dsimp +zetaDelta; ring)
    (by dsimp +zetaDelta; ring)
    (by dsimp +zetaDelta; linear_combination curve)
    (by dsimp +zetaDelta; ring)
    (by dsimp +zetaDelta; ring)
  rcases h with h|h|h
  · have dd : D y=f := by
      simp +zetaDelta [dy]
    have dn : f≠0 := by exact nf
    refine ⟨y,by simp +zetaDelta,?_⟩
    rw [dd,←map_pow,←map_pow]
    apply (Order.le_iff w (pow_ne_zero _ (div_ne_zero dn ny)) (pow_ne_zero _ (by norm_num : (2:L)≠0))).mp
    rw [Order.pow w (div_ne_zero dn ny),Order.pow w (by norm_num : (2:L)≠0),Order.div w dn ny]
    exact h
  · have dd : D z=j := by
      simp +zetaDelta [dx,dy] ; ring
    have dn : j≠0 := by exact nj
    refine ⟨z,by simp +zetaDelta,?_⟩
    rw [dd,←map_pow,←map_pow]
    apply (Order.le_iff w (pow_ne_zero _ (div_ne_zero dn nz)) (pow_ne_zero _ (by norm_num : (2:L)≠0))).mp
    rw [Order.pow w (div_ne_zero dn nz),Order.pow w (by norm_num : (2:L)≠0),Order.div w dn nz]
    exact h
  · have dd : D k=4*l*y := by
      simp +zetaDelta [D.leibniz_pow,D.leibniz,dx,smul_eq_mul,d2] ; ring
    have dn : 4*l*y≠0 := by exact mul_ne_zero (mul_ne_zero (by norm_num) nl) ny
    refine ⟨k,by simp +zetaDelta,?_⟩
    rw [dd,←map_pow,←map_pow]
    apply (Order.le_iff w (pow_ne_zero _ (div_ne_zero dn nk)) (pow_ne_zero _ (by norm_num : (2:L)≠0))).mp
    rw [Order.pow w (div_ne_zero dn nk),Order.pow w (by norm_num : (2:L)≠0),Order.div w dn nk]
    rw [Order.mul w (mul_ne_zero (by norm_num) nl) ny,Order.mul w (by norm_num) nl,show (4:L)=2^2 by norm_num,Order.pow w (by norm_num : (2:L)≠0)];exact h
end TypeII
end Wave17.M94
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Wave17.M94
attribute [local simp] Order.one Order.mul Order.neg Order.pow
namespace Target

private theorem critical_orders {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (A a C B b f : G) (pos : 0<A) 
    (h1 : Order.Tied [a, C, A])
    (h2 : Order.Tied [2 • a+C, 2 • A+C+B, 2 • B])
    (h3 : Order.Tied [2 • A+C, A+B, b])
    (h4 : Order.Tied [2 • a, 2 • A+a, 2 • A+B, f])
    (unit : 3 • A+B=3 • a) : 4 • a=7 • A ∧ 4 • B=9 • A ∧ b=3 • A ∧ 2 • f=7 • A := by
  simp only [Order.Tied, Order.tiesAux, List.cons_append, List.nil_append, Order.exists_compete, List.not_mem_nil, false_and, exists_false, or_false, and_true] at h1 h2 h3 h4
  have qc : C=A := by clear h3 h4;grind (splits := 64)
  have da : 4 • a=7 • A := by clear h3 h4;grind (splits := 64)
  have bz : 4 • B=9 • A := by grind only
  have db : b=3 • A := by clear h1 h2 h4;grind (splits := 64)
  have dz : 2 • f=7 • A := by clear h1 h2 h3;grind (splits := 64)
  exact ⟨da,bz,db,dz⟩

theorem critical {K Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (small : w 2<1) (d q z b f : K)
    (nd : d≠0) (nq : q≠0) (nz : z≠0) (nb : b≠0) (nf : f≠0)
    
    (e1 : -(d) + q + -(2) = 0)
    (e2 : -(d^2*q) + 2^2*q*z + z^2 = 0)
    (e3 : -(2^2*q) + -(2*z) + b = 0)
    (e4 : -(3*d^2) + -(2^2*d) + 2^2*z + f = 0)
    (unit : 3 • Order.ord w (2:K)+Order.ord w z=3 • Order.ord w d) : 4 • Order.ord w d=7 • Order.ord w (2:K) ∧ 4 • Order.ord w z=9 • Order.ord w (2:K) ∧ Order.ord w b=3 • Order.ord w (2:K) ∧ 2 • Order.ord w f=7 • Order.ord w (2:K) := by
  have v3 := Order.three w small
  have pos : 0 < Order.ord w (2:K) := by
    rw [← Order.one w]; exact (Order.lt_iff w one_ne_zero (by norm_num)).2 (by simpa using small)
  apply critical_orders _ _ _ _ _ _ pos
  · have h := Order.tropical w ([-(d), q, -(2)] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e1)
    simpa [*] using h
  · have h := Order.tropical w ([-(d^2*q), 2^2*q*z, z^2] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e2)
    simpa [*] using h
  · have h := Order.tropical w ([-(2^2*q), -(2*z), b] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e3)
    simpa [*] using h
  · have h := Order.tropical w ([-(3*d^2), -(2^2*d), 2^2*z, f] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e4)
    simpa [*] using h
  · exact unit
end Target
end Wave17.M94
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Wave17.M94
attribute [local simp] Order.one Order.mul Order.neg Order.pow
namespace TypeII

private theorem critical_orders {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (A a Y B C b f j l : G) (pos : 0<A) 
    (h1 : Order.Tied [3 • a, A+a, 2 • Y, A])
    (_h2 : Order.Tied [2 • a, f, A])
    (h3 : Order.Tied [a, b, 0])
    (h4 : Order.Tied [a, l, 0])
    (h5 : Order.Tied [A+a+B, A+a, 2 • B, C+b, 3 • A])
    (h6 : Order.Tied [3 • A+a, A+B, C, j, 2 • A])
    (h7 : Order.Tied [2 • a, A+a, C, A])
    (h8 : Order.Tied [B,a,Y]) (unit : 2 • A+a+B=2 • C) : 2 • a=A ∧ 2 • Y=A ∧ 4 • B=3 • A ∧ 8 • C=13 • A ∧ j=C ∧ l=0 := by
  simp only [Order.Tied, Order.tiesAux, List.cons_append, List.nil_append, Order.exists_compete, List.not_mem_nil, false_and, exists_false, or_false, and_true] at h1 _h2 h3 h4 h5 h6 h7 h8
  have da : 2 • a=A := by
    clear _h2 h3 h4 h5 h6
    by_contra! ne
    rcases lt_or_gt_of_ne ne with lo|hi
    · have k0 : C=2 • a := by clear h1 h8;grind (splits := 64)
      have yy : Y=B := by clear h1 h7;grind (splits := 64)
      clear h7 h8;grind (splits := 64)
    · have k0 : C=A := by clear h1 h8;grind (splits := 64)
      have yy : 2 • Y=A := by clear h7 h8;grind (splits := 64)
      clear h1 h7;grind (splits := 64)
  have yy : 2 • Y=A := by clear _h2 h3 h4 h5 h6 h7 h8;grind (splits := 64)
  have bb : b=0 := by clear h1 _h2 h4 h5 h6 h7 h8;grind (splits := 64)
  have ll : l=0 := by clear h1 _h2 h3 h5 h6 h7 h8;grind (splits := 64)
  have bz : 4 • B=3 • A := by clear h1 _h2 h3 h4 h6 h7 h8;grind (splits := 64)
  have kk : 8 • C=13 • A := by grind only
  have dz : j=C := by clear h1 _h2 h3 h4 h5 h7 h8;grind (splits := 64)
  exact ⟨da,yy,bz,kk,dz,ll⟩

theorem critical {K Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (small : w 2<1) (x y z k b f j l : K)
    (nx : x≠0) (ny : y≠0) (nz : z≠0) (nk : k≠0) (nb : b≠0) (nf : f≠0) (nj : j≠0) (nl : l≠0)
    
    (e1 : -(x^3) + -(2*x) + y^2 + -(2) = 0)
    (e2 : -(3*x^2) + f + -(2) = 0)
    (e3 : -(x) + b + 3 = 0)
    (e4 : -(x) + l + -(1) = 0)
    (e5 : 2*x*z + -(2*3*x) + z^2 + -(k*b) + -(2^3) = 0)
    (e6 : 2^3*x + 2*z + -(3*k) + j + 2^2 = 0)
    (e7 : -(x^2) + -(2*x) + k + -(2) = 0)
    (e8 : z+x-y=0) (unit : 2 • Order.ord w (2:K)+Order.ord w x+Order.ord w z=2 • Order.ord w k) : 2 • Order.ord w x=Order.ord w (2:K) ∧ 2 • Order.ord w y=Order.ord w (2:K) ∧ 4 • Order.ord w z=3 • Order.ord w (2:K) ∧ 8 • Order.ord w k=13 • Order.ord w (2:K) ∧ Order.ord w j=Order.ord w k ∧ Order.ord w l=0 := by
  have v3 := Order.three w small
  have pos : 0 < Order.ord w (2:K) := by
    rw [← Order.one w]; exact (Order.lt_iff w one_ne_zero (by norm_num)).2 (by simpa using small)
  apply critical_orders _ _ _ _ _ _ _ _ _ pos
  · have h := Order.tropical w ([-(x^3), -(2*x), y^2, -(2)] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e1)
    simpa [*] using h
  · have h := Order.tropical w ([-(3*x^2), f, -(2)] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e2)
    simpa [*] using h
  · have h := Order.tropical w ([-(x), b, 3] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e3)
    simpa [*] using h
  · have h := Order.tropical w ([-(x), l, -(1)] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e4)
    simpa [*] using h
  · have h := Order.tropical w ([2*x*z, -(2*3*x), z^2, -(k*b), -(2^3)] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e5)
    simpa [*] using h
  · have h := Order.tropical w ([2^3*x, 2*z, -(3*k), j, 2^2] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e6)
    simpa [*] using h
  · have h := Order.tropical w ([-(x^2), -(2*x), k, -(2)] : List K)
        (by simp [*]) (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using e7)
    simpa [*] using h
  · have h := Order.tropical w ([z,x,-y] : List K) (by simp [*]) (by simpa [sub_eq_add_neg,add_assoc] using e8)
    simpa [*] using h
  · exact unit
end TypeII
end Wave17.M94
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.Surface
open Wave16.M93.ValuedChart
variable {F L Γ : Type} [Field F] [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]

theorem linear_pair (S : Subfield L) (z:L) (P:S[X]) (mon:P.Monic) (deg:P.natDegree=2) (rel:aeval z P=0)
    (f:L) (hf:f∈(S⟮z⟯).toSubfield) : ∃ a b:S, f=(a:L)+b*z := by
  have int : IsIntegral S z := ⟨P,mon,rel⟩
  change f∈(S⟮z⟯).toSubalgebra at hf
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic int.isAlgebraic,Algebra.adjoin_singleton_eq_range_aeval] at hf
  obtain ⟨p,rfl⟩ := hf
  let r := p %ₘ P
  have small : r.natDegree<2 := by rw [←deg];exact natDegree_modByMonic_lt _ mon (by intro e;simp [e] at deg)
  have de : r=C (r.coeff 0)+C (r.coeff 1)*X := by
    ext n;rcases n with _|_|n
    · simp
    · simp
    · simp [coeff_eq_zero_of_natDegree_lt (show r.natDegree<n+2 by omega)]
  refine ⟨r.coeff 0,r.coeff 1,?_⟩
  have e := aeval_modByMonic_eq_self_of_root (p:=p) rel
  change aeval z p=_
  change aeval z r=_ at e;rw [←e,de];simp;rfl

/-- A ramified quadratic with two distinct weight cosets preserves the residue
field. In a unit a+bz the first coefficient supplies the entire residue. -/
theorem unit_descends (w : Valuation L Γ) (S : Subfield L) (z:L) (P:S[X])
    (mon:P.Monic) (deg:P.natDegree=2) (rel:aeval z P=0)
    (apart : ∀ a b:S, b≠0 → w (a:L)≠w ((b:L)*z))
    (f:L) (hf:f∈(S⟮z⟯).toSubfield) (fu:w f=1) : ∃ a:S, w (a:L)=1 ∧ w (f-a)<1 := by
  obtain ⟨a,b,eq⟩ := linear_pair S z P mon deg rel f hf
  by_cases bn : b=0
  · subst b;simp only [ZeroMemClass.coe_zero,zero_mul,add_zero] at eq
    exact ⟨a,eq ▸ fu,by simp [eq]⟩
  have ne := apart a b bn
  rcases ne.lt_or_gt with h|h
  · have v := w.map_add_eq_of_lt_right h
    rw [←eq,fu] at v
    exact False.elim (apart (1:S) b bn (by simpa using v))
  · have v := w.map_add_eq_of_lt_left h
    rw [←eq,fu] at v
    exact ⟨a,v.symm,by rw [eq,add_sub_cancel_left];exact h.trans_eq v.symm⟩

theorem disjoint_weights (w : Valuation L Γ) (q:Γ) (qp:0<q) (ql:q<1)
    (S:Subfield L) (step weight:ℤ) (z:L) (wz:w z=q^weight)
    (grid:∀ a∈S, a≠0 → ∃ k:ℤ,w a=q^(step*k))
    (distinct:∀ m n:ℤ,step*m≠step*n+weight) :
    ∀ a b:S, b≠0 → w (a:L)≠w ((b:L)*z) := by
  intro a b bn
  have bn' : (b:L)≠0 := by simpa using bn
  obtain ⟨n,en⟩ := grid _ b.property bn'
  rw [map_mul,en,wz,←zpow_add₀ qp.ne']
  by_cases an : (a:L)=0
  · rw [an,map_zero];exact (zpow_ne_zero _ qp.ne').symm
  obtain ⟨m,em⟩ := grid _ a.property an
  rw [em];exact fun e => distinct m n ((zpow_right_strictAnti₀ qp ql).injective e)

/-- An integral quadratic with a residue generator outside the old residue
field has an orthogonal two-element basis. -/
theorem residue_layer (w : Valuation L Γ) (D : Derivation F L L) (rate : Γ)
    (S:Subfield L) (z:L) (P:S[X]) (mon:P.Monic) (deg:P.natDegree=2) (rel:aeval z P=0)
    (unit:w z=1) (indep : ∀ a:S, ¬ w (z-a)<1)
    (base:∀ f∈S,bounded w D rate f) (dz:bounded w D rate z) :
    ∀ f∈(S⟮z⟯).toSubfield,bounded w D rate f := by
  intro f hf
  obtain ⟨a,b,eq⟩ := linear_pair S z P mon deg rel f hf
  by_cases bn : b=0
  · subst b;simp at eq;rw [eq];exact base _ a.property
  have bn' : (b:L)≠0 := by simpa using bn
  have wb := w.pos_iff.mpr bn'
  have full : max (w (a:L)) (w ((b:L)*z))≤w f := by
    by_contra! loss
    have vb : w ((b:L)*z)=w (b:L) := by rw [map_mul,unit,mul_one]
    by_cases less : w ((b:L)*z)<w (a:L)
    · rw [eq,w.map_add_eq_of_lt_left less,max_eq_left less.le] at loss;exact loss.false
    rw [max_eq_right (le_of_not_gt less),vb] at loss
    apply indep (-a/b)
    change w (z-(-(a:L)/(b:L)))<1
    rw [show z-(-(a:L)/(b:L))=f/(b:L) by rw [eq];field_simp;ring,map_div₀,div_lt_one₀ wb]
    exact loss
  unfold bounded;rw [eq,map_add]
  exact (w.map_add _ _).trans (max_le
    ((base _ a.property).trans (mul_le_mul_right ((le_max_left ..).trans (eq ▸ full)) _))
    ((bounded_mul w D rate (base _ b.property) dz).trans (mul_le_mul_right ((le_max_right ..).trans (eq ▸ full)) _)))

theorem residue_grid (w:Valuation L Γ) (q:Γ) (S:Subfield L) (z:L) (P:S[X])
    (mon:P.Monic) (deg:P.natDegree=2) (rel:aeval z P=0)
    (unit:w z=1) (indep:∀ a:S,¬w (z-a)<1)
    (grid:∀ a∈S,a≠0 → ∃ n:ℤ,w a=q^n) (f:L) (hf:f∈(S⟮z⟯).toSubfield) (fn:f≠0) :
    ∃ n:ℤ,w f=q^n := by
  obtain ⟨a,b,e⟩ := linear_pair S z P mon deg rel f hf
  by_cases bn : b=0
  · subst b;simp at e;exact e ▸ grid _ a.property (e ▸ fn)
  have bn' : (b:L)≠0 := by simpa using bn
  have vb : w ((b:L)*z)=w (b:L) := by rw [map_mul,unit,mul_one]
  rcases lt_trichotomy (w (a:L)) (w (b:L)) with lt|tie|gt
  · rw [e,w.map_add_eq_of_lt_right (vb.symm ▸ lt),vb];exact grid _ b.property bn'
  · have le : w f≤w (b:L) := by rw [e];exact (w.map_add ..).trans (by rw [vb,tie,max_self])
    have eq : w f=w (b:L) := le_antisymm le (le_of_not_gt fun loss => indep (-a/b) (by
      change w (z-(-(a:L)/(b:L)))<1
      rw [show z-(-(a:L)/(b:L))=f/b by rw [e];field_simp;ring,map_div₀,div_lt_one₀ (w.pos_iff.mpr bn')]
      exact loss))
    rw [eq];exact grid _ b.property bn'
  · rw [e,w.map_add_eq_of_lt_left (vb.symm ▸ gt)];exact grid _ a.property (w.pos_iff.mp (zero_le.trans_lt gt))

end Wave17.M94.Surface
end
end

/-! ## Construction of the three extremal curve valuations -/

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.Quartic
open Wave16.M93 Wave16.M93.ValuedChart
variable {F L : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]

omit [CharZero L] in
/-- An étale quadratic retains the base value grid even if one linear combination cancels. -/
private theorem etale_grid {Γ:Type} [LinearOrderedCommGroupWithZero Γ] (w:Valuation L Γ) (g:Γ) (gp:0<g) (S:Subfield L) (z b c:L)
    (mb:b∈S) (mc:c∈S) (eq:z^2+b*z+c=0) (zi:w z≤1) (sep:w (2*z+b)=1)
    (grid:∀ f∈S,f≠0 → ∃ n:ℤ,w f=g^n) : ∀ f∈(S⟮z⟯).toSubfield,f≠0 → ∃ n:ℤ,w f=g^n := by
  let P:S[X]:=X^2+C (⟨b,mb⟩:S)*X+C (⟨c,mc⟩:S)
  have rel:aeval z P=0:=by simp only [P,map_add,map_mul,map_pow,aeval_X,aeval_C];exact eq
  intro f hf nf
  obtain ⟨u,v,e⟩:=Surface.linear_pair S z P (by dsimp [P];monicity!) (by dsimp [P];compute_degree!) rel f hf
  have cap:w f ≤ max (w (u:L)) (w (v:L)):=by rw [e];apply (w.map_add ..).trans;rw [map_mul];exact max_le_max_left _ (mul_le_of_le_one_right' zi)
  rcases cap.eq_or_lt with full|loss
  · rcases le_total (w (u:L)) (w (v:L)) with h|h
    · rw [max_eq_right h] at full;rw [full];exact grid _ v.property (w.pos_iff.mp (full ▸ w.pos_iff.mpr nf))
    · rw [max_eq_left h] at full;rw [full];exact grid _ u.property (w.pos_iff.mp (full ▸ w.pos_iff.mpr nf))
  have le:w (u:L)≤w (v:L):=by
    by_contra! h;rw [e,max_eq_left h.le,w.map_add_eq_of_lt_left (by rw [map_mul];exact (mul_le_of_le_one_right' zi).trans_lt h)] at loss;exact loss.false
  rw [max_eq_right le] at loss
  let Z:=-b-z;let f':=(u:L)+v*Z
  have diff:w (f'-f)=w (v:L):=by rw [show f'-f= -(v*(2*z+b)) by dsimp [f',Z];rw [e];ring,w.map_neg,map_mul,sep,mul_one]
  have val:w f'=w (v:L):=by rw [show f'=(f'-f)+f by ring,w.map_add_eq_of_lt_left (diff ▸ loss),diff]
  have vn:=w.pos_iff.mp (zero_le.trans_lt loss);have fn:=w.pos_iff.mp (val ▸ zero_le.trans_lt loss)
  have prod:f*f'=(u:L)^2-u*v*b+v^2*c:=by dsimp [f',Z];rw [e];linear_combination -(v:L)^2*eq
  have mem:f*f'∈S:=prod ▸ S.add_mem (S.sub_mem (S.pow_mem u.property 2) (S.mul_mem (S.mul_mem u.property v.property) mb)) (S.mul_mem (S.pow_mem v.property 2) mc)
  obtain ⟨i,vi⟩:=grid _ mem (mul_ne_zero nf fn);obtain ⟨j,vj⟩:=grid _ v.property vn
  exact ⟨i-j,by rw [zpow_sub₀ gp.ne',←vi,←vj,←val,map_mul,mul_div_cancel_right₀ _ (w.pos_iff.mpr fn).ne']⟩

/-- The rational Gauss coordinate is d π⁵/H. The ramified quadratic is followed
by the normalized Artin–Schreier quadratic in z/π⁶. -/
theorem divisor_data (T : F) (v : AbsoluteValue F ℝ) (root : T^4=2) (v2 : v 2=2⁻¹)
    (na : IsNonarchimedean v) (grid : ∀ a:F,a≠0 → ∃ n:ℤ,v a=(v T)^n)
    (D : Derivation F L L) (x y : L) (curve : y^2=x^3-x) (yn : y≠0)
    (dx : D x=2*y) (dy : D y=3*x^2-1) :
    let t := algebraMap F L T
    let d := Wave16.M93.Quartic.d t x
    let H := Wave16.M93.Quartic.P t x
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^8 ∧ w H=g^17 ∧ w d=g^7 ∧ w (D d/d)=g^5 ∧
      (∀ a, w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      (∀ f∈IntermediateField.adjoin F {x,y}, w (D f/f)≤g^5) ∧
      gaussAt w v (d*t^5/H) ∧
      Residue.Near w ((Wave16.M93.Quartic.Y t x y/t^6)^2+Wave16.M93.Quartic.Y t x y/t^6) (1+1/(d*t^5/H)) ∧
      (∀ f∈IntermediateField.adjoin F {x,y}, f≠0 → ∃ n:ℤ,w f=g^n) := by
  let t := algebraMap F L T
  let d := Wave16.M93.Quartic.d t x
  let H := Wave16.M93.Quartic.P t x
  let c := Wave16.M93.Quartic.c t
  let B := Wave16.M93.Quartic.d₀ t
  let e := Wave16.M93.Quartic.slope t
  let z := Wave16.M93.Quartic.Y t x y
  have ht : t^4=2 := by change (algebraMap F L T)^4=2;rw [←map_pow,root,map_ofNat]
  have tn : t≠0 := by rintro h;rw [h] at ht;norm_num at ht
  have derv := Wave16.M93.Quartic.differentials D t x y ht (D.map_algebraMap T) dx dy
  change D d=2*y ∧ D H=12*d*y ∧ D z=H-4*c*t*d-2*e*z at derv
  obtain ⟨dd,dh,dz⟩ := derv
  have td := Native.transcendental_of_deriv D (dd.trans_ne (mul_ne_zero (by norm_num) yn))
  have dn : d≠0 := by rintro h;rw [h,map_zero] at dd;exact (mul_ne_zero (by norm_num) yn) dd.symm
  have hn : H≠0 := by rintro h;rw [h,map_zero] at dh;exact (mul_ne_zero (mul_ne_zero (by norm_num) dn) yn) dh.symm
  let U := d*t^5/H
  have un : U≠0 := div_ne_zero (mul_ne_zero dn (pow_ne_zero _ tn)) hn
  have Urel : H=d*t^5/U := by dsimp [U];field_simp
  let S := (F⟮U⟯).toSubfield
  have memC (a:F) : algebraMap F L a∈S := (F⟮U⟯).algebraMap_mem a
  have mU : U∈S := IntermediateField.mem_adjoin_simple_self F U
  have mt : t∈S := memC T
  have mC : c∈S := S.add_mem S.one_mem (S.pow_mem mt 2)
  have mB : B∈S := S.mul_mem (S.pow_mem mt 2) mC
  have me : e∈S := S.add_mem mC mt
  let aa : S := ⟨-(t^5/(3*U)),S.neg_mem (S.div_mem (S.pow_mem mt 5) (S.mul_mem (natCast_mem S 3) mU))⟩
  let bb : S := ⟨2*t*B/3,S.div_mem (S.mul_mem (S.mul_mem (natCast_mem S 2) mt) mB) (natCast_mem S 3)⟩
  let P : S[X] := X^2+C aa*X-C bb
  have mon : P.Monic := by dsimp [P];monicity!
  have deg : P.natDegree=2 := by dsimp [P];compute_degree!
  have rel : aeval d P=0 := by
    simp only [P,map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C]
    change d^2+(-(t^5/(3*U)))*d-2*t*B/3=0
    have E : H=3*d^2-2*t*B := rfl
    field_simp [un] at Urel ⊢
    linear_combination Urel - U*E
  have tu : Transcendental F U := gauss_parameter td P mon.ne_zero rel
  obtain ⟨O,g,gp,gl,vTwo,ga⟩ := Native.scaled_gauss v na U tu (2:F) (by norm_num)
    (by rw [v2];norm_num) 8 (by decide)
  let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
  change w (algebraMap F L 2)=g^8 at vTwo
  rw [map_ofNat] at vTwo
  have lt {n m : ℕ} (h : n < m) : g^m<g^n := pow_right_strictAnti₀ gp gl h
  have gt (n:ℕ) (h:0<n) : g^n<1 := pow_lt_one₀ gp.le gl h.ne'
  have vt : w t=g^2 := by
    apply (pow_left_inj₀ zero_le zero_le (by decide : 4≠0)).1
    rw [←map_pow,ht,vTwo,←pow_mul]
  have vU := gauss_unit w ga
  have vc : w c=1 := by
    change w (1+t^2)=1;rw [w.map_add_eq_of_lt_left,map_one]
    rw [map_pow,vt,←pow_mul,map_one];exact gt _ (by decide)
  have ve : w e=1 := by
    change w (c+t)=1;rw [w.map_add_eq_of_lt_left (by rw [vc,vt];exact gt _ (by decide)),vc]
  have vB : w B=g^4 := by change w (t^2*c)=_;rw [map_mul,map_pow,vt,vc,mul_one,←pow_mul]
  have v3 : w (3:L)=1 := by
    rw [show (3:L)=1+2 by norm_num,w.map_add_eq_of_lt_left (by rw [map_one,vTwo];exact gt _ (by decide)),map_one]
  have v4 : w (4:L)=g^16 := by rw [show (4:L)=2^2 by norm_num,map_pow,vTwo,←pow_mul]
  have va : w (aa:L)=g^10 := by change w (-(t^5/(3*U)))=_;rw [w.map_neg,map_div₀,map_mul,map_pow,vt,v3,vU,one_mul,div_one,←pow_mul]
  have vb : w (bb:L)=g^14 := by change w (2*t*B/3)=_;rw [map_div₀,map_mul,map_mul,vTwo,vt,vB,v3,div_one,←pow_add,←pow_add]
  have vd : w d=g^7 := by
    apply quadratic_weight w (aa:L) (bb:L) d _ (pow_pos gp 7)
    · apply sub_eq_zero.mp
      simp only [P,map_sub,map_add,map_mul,map_pow,aeval_C,aeval_X] at rel
      exact rel
    · rw [va];exact lt (by decide)
    · rw [vb,←pow_mul]
  have vh : w H=g^17 := by rw [Urel,map_div₀,map_mul,map_pow,vd,vt,vU,div_one,←pow_mul,←pow_add]
  have vad : w (e*d+B)=g^4 := by
    rw [w.map_add_eq_of_lt_right (by rw [map_mul,ve,vd,vB,one_mul];exact lt (by decide)),vB]
  let Z := z/t^6
  let A := 2*(e*d+B)/t^6
  let C₀ := -(d*(H-4*t*B)/3-2*c*t*d^2)/t^12
  have zrel : Z^2+A*Z+C₀=0 := by
    have h := Wave16.M93.Quartic.quadratic t x y ht curve
    change z^2+2*(e*d+B)*z=d*(H-4*t*B)/3-2*c*t*d^2 at h
    dsimp [Z,A,C₀];rw [div_pow];field_simp [tn];linear_combination 3*h
  have vA : w A=1 := by
    change w (2*(e*d+B)/t^6)=_;rw [map_div₀,map_mul,map_pow,vTwo,vad,vt,←pow_add,←pow_mul,div_self (pow_pos gp 12).ne']
  have csmall : w C₀≤1 := by
    have vterm : w (4*t*B)=g^22 := by rw [map_mul,map_mul,v4,vt,vB,←pow_add,←pow_add]
    have vsub : w (H-4*t*B)=g^17 := by rw [sub_eq_add_neg,w.map_add_eq_of_lt_left (by rw [w.map_neg,vterm,vh];exact lt (by decide)),vh]
    have a : w (d*(H-4*t*B)/3)=g^24 := by rw [map_div₀,map_mul,vd,vsub,v3,div_one,←pow_add]
    have b : w (2*c*t*d^2)=g^24 := by rw [map_mul,map_mul,map_mul,map_pow,vTwo,vc,vt,vd,mul_one,←pow_add,←pow_mul,←pow_add]
    change w (_/t^12)≤1
    rw [map_div₀,w.map_neg,map_pow,vt,←pow_mul,div_le_one₀ (pow_pos gp 24)]
    exact (w.map_sub _ _).trans (by rw [a,b,max_self])
  have zi : w Z≤1 := by
    by_contra! big
    have larger : w (A*Z)<w (Z^2) := by rw [map_mul,map_pow,vA,one_mul,pow_two];exact lt_mul_self big
    have dom := w.map_add_eq_of_lt_left larger
    have eq : Z^2+A*Z = -C₀ := eq_neg_of_add_eq_zero_left zrel
    rw [eq,w.map_neg,map_pow] at dom
    exact (one_lt_pow₀ big (by decide : 2≠0)).not_ge (dom ▸ csmall)
  have vzle : w z≤g^12 := by
    have e : z=Z*t^6 := by dsimp [Z];field_simp
    rw [e,map_mul,map_pow,vt,←pow_mul]
    exact mul_le_of_le_one_left zero_le zi
  have vy : w y=g^4 := by
    have eq : y=z+(e*d+B) := by dsimp [z,Wave16.M93.Quartic.Y,e,d,B];ring
    rw [eq,w.map_add_eq_of_lt_right (by rw [vad];exact vzle.trans_lt (lt (by decide))),vad]
  have gd : bounded w D (g^5) d := by unfold bounded;rw [dd,map_mul,vTwo,vy,vd,←pow_add,←pow_add]
  have gh : bounded w D (g^5) H := by
    unfold bounded;rw [dh,show (12:L)=3*4 by norm_num,map_mul,map_mul,map_mul,v3,v4,vd,vy,vh,one_mul,←pow_add,←pow_add,←pow_add]
    exact (pow_right_strictAnti₀ gp gl).antitone (by decide)
  have dt : D t=0 := D.map_algebraMap T
  have bt : bounded w D (g^5) t := by simp [bounded,dt]
  have gu := bounded_div w D (g^5) (bounded_mul w D (g^5) gd (bounded_pow w D (g^5) bt 5)) gh
  change bounded w D (g^5) U at gu
  have lay := gauss_layer w D (g^5) na ga g gp.ne' 2 (gauss_grid w v U ga T g 2 vt grid)
    (by simpa only [bounded,vU,mul_one] using gu)
  have layer1 := adjoin_layer w D (g^5) g gp gl S 2 2 1 7 lay d gd (by simpa using vd)
    P mon deg (by decide) rel (by intros;omega) (fun i n => ⟨2*n+i*7,by ring⟩)
  let S₁ := (S⟮d⟯).toSubfield
  have inc {a:L} (h:a∈S) : a∈S₁ := (S⟮d⟯).algebraMap_mem ⟨a,h⟩
  have md : d∈S₁ := IntermediateField.mem_adjoin_simple_self S d
  have mh : H∈S₁ := by rw [Urel];exact S₁.div_mem (S₁.mul_mem md (inc (S.pow_mem mt 5))) (inc mU)
  have mA : A∈S₁ := S₁.div_mem (S₁.mul_mem (natCast_mem S₁ 2) (S₁.add_mem (S₁.mul_mem (inc me) md) (inc mB))) (inc (S.pow_mem mt 6))
  have mC₀ : C₀∈S₁ := by
    dsimp only [C₀]
    exact S₁.div_mem (S₁.neg_mem (S₁.sub_mem (S₁.div_mem (S₁.mul_mem md
      (S₁.sub_mem mh (inc (S.mul_mem (S.mul_mem (natCast_mem S 4) mt) mB)))) (natCast_mem S₁ 3))
      (S₁.mul_mem (inc (S.mul_mem (S.mul_mem (natCast_mem S 2) mC) mt)) (S₁.pow_mem md 2)))) (inc (S.pow_mem mt 12))
  have sep : w (2*Z+A)=1 := by
    rw [w.map_add_eq_of_lt_right (by rw [map_mul,vA];exact (mul_le_of_le_one_right' zi).trans_lt (vTwo ▸ gt _ (by decide))),vA]
  have boundZ : w (D Z)≤g^5 := by
    have hD : w (D z)≤g^17 := by
      have m₁ : w (4*c*t*d)≤g^17 := by rw [map_mul,map_mul,map_mul,v4,vc,vt,vd,mul_one,←pow_add,←pow_add];exact (lt (by decide)).le
      have m₂ : w (2*e*z)≤g^17 := by rw [map_mul,map_mul,vTwo,ve,mul_one];exact (mul_le_mul_right vzle _).trans ((pow_add g 8 12) ▸ (lt (by decide : 17<20)).le)
      rw [dz];exact (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le vh.le m₁)) m₂)
    have der : D Z=D z/t^6 := by simp [Z,D.leibniz_div,D.leibniz_pow,dt,smul_eq_mul];field_simp [tn]
    rw [der,map_div₀,map_pow,vt,←pow_mul,div_le_iff₀ (pow_pos gp 12),←pow_add];exact hD
  have all := etale_quadratic w D (g^5) S₁ (fun a ha => (layer1 a ha).1) A C₀ Z mA mC₀ zrel zi vA.le sep boundZ
  let S₂ := (S₁⟮Z⟯).toSubfield
  have up {a:L} (h:a∈S₁) : a∈S₂ := (S₁⟮Z⟯).algebraMap_mem ⟨a,h⟩
  let M : IntermediateField F L := { S₂ with algebraMap_mem' a := up (inc (memC a)) }
  have sub : IntermediateField.adjoin F {x,y} ≤ M := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    rcases Set.mem_insert_iff.mp ha with hx|hy
    · subst a;exact show x∈S₂ from (show x=d+c by dsimp [d,c,Wave16.M93.Quartic.d];ring) ▸ up (S₁.add_mem md (inc mC))
    have hyEq : a=y := Set.mem_singleton_iff.mp hy
    subst a
    have ey : y=Z*t^6+(e*d+B) := by dsimp [Z,z,Wave16.M93.Quartic.Y,d,B,e];field_simp [tn];ring
    exact show y∈S₂ from ey ▸ S₂.add_mem (S₂.mul_mem (IntermediateField.mem_adjoin_simple_self S₁ Z) (up (inc (S.pow_mem mt 6)))) (up (S₁.add_mem (S₁.mul_mem (inc me) md) (inc mB)))
  have residues:=artin_schreier w g gp gl t d H z ht (by dsimp [H,Wave16.M93.Quartic.P,B,Wave16.M93.Quartic.d₀,Wave16.M93.Quartic.c,d];ring)
    (by have e₀:=Wave16.M93.Quartic.quadratic t x y ht curve;change z^2+2*(e*d+B)*z=d*(H-4*t*B)/3-2*c*t*d^2 at e₀;dsimp [e,B,c,Wave16.M93.Quartic.slope,Wave16.M93.Quartic.d₀,Wave16.M93.Quartic.c] at e₀;linear_combination 3*e₀)
    vTwo vt vd vh vzle
  have grids:=etale_grid w g gp S₁ Z A C₀ mA mC₀ zrel zi sep (fun f hf nf=>by simpa only [one_mul] using (layer1 f hf).2 nf)
  refine ⟨O,g,gp,gl,vTwo,vh,vd,?_,fun a => ?_,fun f hf => log_bound w D _ (all f (sub hf)),ga,residues,fun f hf => grids f (sub hf)⟩
  · rw [dd,map_div₀,map_mul,vTwo,vy,vd,←pow_add,div_eq_iff (pow_pos gp 7).ne',←pow_add]
  · simpa only [map_one] using gauss_constants w ga a 1
theorem divisor (T : F) (v : AbsoluteValue F ℝ) (root : T^4=2) (v2 : v 2=2⁻¹)
    (na : IsNonarchimedean v) (grid : ∀ a:F,a≠0 → ∃ n:ℤ,v a=(v T)^n)
    (D : Derivation F L L) (x y : L) (curve : y^2=x^3-x) (yn : y≠0)
    (dx : D x=2*y) (dy : D y=3*x^2-1) :
    let t := algebraMap F L T
    let d := Wave16.M93.Quartic.d t x
    let H := Wave16.M93.Quartic.P t x
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^8 ∧ w H=g^17 ∧ w d=g^7 ∧ w (D d/d)=g^5 ∧
      (∀ a, w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      (∀ f∈IntermediateField.adjoin F {x,y}, w (D f/f)≤g^5) := by
  obtain ⟨O,g,gp,gl,vv,vh,vd,dd,base,all,_⟩:=divisor_data T v root v2 na grid D x y curve yn dx dy
  exact ⟨O,g,gp,gl,vv,vh,vd,dd,base,all⟩
end Wave17.M94.Quartic
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.Target
open Wave16.M93 Wave16.M93.ValuedChart
variable {F L : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]
theorem divisor (v : AbsoluteValue F ℝ) (v2 : v 2=2⁻¹) (na : IsNonarchimedean v)
    (grid : ∀ a:F,a≠0 → ∃ n:ℤ,v a=(v 2)^n) (D : Derivation F L L) (x y : L)
    (tx : Transcendental F x) (curve : y^2=x^3+(4)*x+(0))
    (dx : D x=2*y) (dy : D y=3*x^2+(4)) :
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^4 ∧ w (x-2)=g^7 ∧
      (∀ a, w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      (∀ f ∈ IntermediateField.adjoin F {x,y}, w (D f/f)≤g^5) := by
  have d2 := D.map_natCast 2
  have d3 := D.map_natCast 3
  have d4 := D.map_natCast 4
  change D (2:L)=0 at d2
  change D (3:L)=0 at d3
  change D (4:L)=0 at d4
  have eq : y^2=x^3+algebraMap F L (4:F)*x+algebraMap F L (0:F) := by norm_num [map_ofNat] at *; assumption
  let d : L := x - 2
  let q : L := x
  let z : L := -2*x + y
  let b : L := 2*y
  let f : L := 3*x^2 - 4*y + 4
  have nd : d≠0 := by
    have h := affine_ne tx (4:F) (0:F) eq (X - 2) (0) (by left; intro h; have g := congrArg (fun P : F[X] => P.eval 7 - P.eval 1) h; norm_num at g)
    convert h using 1 ; simp +zetaDelta [map_ofNat]
  have nq : q≠0 := by
    have h := affine_ne tx (4:F) (0:F) eq (X) (0) (by left; intro h; have g := congrArg (fun P : F[X] => P.eval 7 - P.eval 1) h; norm_num at g)
    convert h using 1 ; simp +zetaDelta
  have nz : z≠0 := by
    have h := affine_ne tx (4:F) (0:F) eq (-2*X) (1) (by right; norm_num)
    convert h using 1 ; simp +zetaDelta [map_ofNat]
  have nb : b≠0 := by
    have h := affine_ne tx (4:F) (0:F) eq (0) (2) (by right; norm_num)
    convert h using 1 ; simp +zetaDelta [map_ofNat]
  have nf : f≠0 := by
    have h := affine_ne tx (4:F) (0:F) eq (3*X^2 + 4) (-4) (by right; norm_num)
    convert h using 1 ; simp +zetaDelta [map_ofNat] ; ring
  let U := 8*z/d^3
  have un : U≠0 := div_ne_zero (mul_ne_zero (by norm_num) nz) (pow_ne_zero _ nd)
  have dd : D d=b := by simp [d,b,dx,d2]
  have dz : D z=f := by simp [z,f,D.leibniz,dx,dy,d2,smul_eq_mul];ring
  have tr := Native.transcendental_of_deriv D (dd.trans_ne nb)
  let S := (F⟮U⟯).toSubfield
  let u : S := ⟨U,IntermediateField.mem_adjoin_simple_self F U⟩
  have mu : U∈S := u.property
  have memC (a:F) : algebraMap F L a∈S := (F⟮U⟯).algebraMap_mem a
  let P : S[X] := X^4+C (32/u)*X^2+C ((64*u-64)/u^2)*X-C (128/u^2)
  have rel : aeval d P=0 := by
    simp only [P,map_sub,map_add,map_mul,map_pow,aeval_C,aeval_X]
    change d^4+32/U*d^2+((64*U-64)/U^2)*d-128/U^2=0
    field_simp [un]
    dsimp [U];field_simp [nd]
    dsimp [z,d];linear_combination 64*(x-2)^4*curve
  have mon : P.Monic := by dsimp [P];monicity!
  have deg : P.natDegree=4 := by dsimp [P];compute_degree!
  have tu : Transcendental F U := gauss_parameter tr P mon.ne_zero rel
  obtain ⟨O,g,gp,gl,vTwo,H⟩ := Native.scaled_gauss v na U tu (2:F) (by norm_num)
    (by rw [v2];norm_num) 4 (by decide)
  let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
  change w (algebraMap F L 2)=g^4 at vTwo
  rw [map_ofNat] at vTwo
  have small : w 2<1 := vTwo ▸ pow_lt_one₀ gp.le gl (by decide)
  have vU := gauss_unit w H
  have ou := ord_unit w un vU
  change Order.ord w (8*z/d^3)=0 at ou
  rw [Order.div w (mul_ne_zero (by norm_num) nz) (pow_ne_zero _ nd),Order.mul w (by norm_num) nz,
    show (8:L)=2^3 by norm_num,Order.pow w (by norm_num : (2:L)≠0),Order.pow w nd] at ou
  obtain ⟨od,oz,ob,of₁⟩ := critical w small d q z b f nd nq nz nb nf
    (by dsimp +zetaDelta; ring)
    (by dsimp +zetaDelta; linear_combination curve)
    (by dsimp +zetaDelta; ring)
    (by dsimp +zetaDelta; ring)
    (sub_eq_zero.mp ou)
  have vd := weight_of_order w g (by decide : 4≠0) vTwo nd od
  have vz := weight_of_order w g (by decide : 4≠0) vTwo nz oz
  have vb : w b=g^12 := weight_of_order w g (by decide : 4≠0) vTwo nb (by grind)
  have vf : w f=g^14 := weight_of_order w g (by decide : 4≠0) vTwo nf (by grind)
  have bd : bounded w D (g^5) d := by unfold bounded;rw [dd,vb,vd,←pow_add]
  have bz : bounded w D (g^5) z := by unfold bounded;rw [dz,vf,vz,←pow_add]
  have b8 : bounded w D (g^5) (8:L) := by simp [bounded,show D (8:L)=0 from D.map_natCast 8]
  have gu := bounded_div w D _ (bounded_mul w D _ b8 bz) (bounded_pow w D _ bd 3)
  change bounded w D (g^5) U at gu
  have lay := gauss_layer w D (g^5) na H g gp.ne' 4 (gauss_grid w v U H 2 g 4 (by simpa only [map_ofNat] using vTwo) grid) (by simpa only [bounded,vU,mul_one] using gu)
  have final := adjoin_layer w D (g^5) g gp gl S 4 4 1 7 lay d bd (by simpa using vd) P mon deg (by decide) rel (by intros;omega) (fun i n => ⟨4*n+i*7,by ring⟩)
  let S₁ := (S⟮d⟯).toSubfield
  have inc {a:L} (ha:a∈S) : a∈S₁ := (S⟮d⟯).algebraMap_mem ⟨a,ha⟩
  have md : d∈S₁ := IntermediateField.mem_adjoin_simple_self S d
  have mx : x∈S₁ := (show x=d+2 by dsimp [d];ring) ▸ S₁.add_mem md (natCast_mem S₁ 2)
  have mz : z∈S₁ := (show z=U*d^3/8 by dsimp [U];field_simp) ▸ S₁.div_mem (S₁.mul_mem (inc mu) (S₁.pow_mem md 3)) (natCast_mem S₁ 8)
  have my : y∈S₁ := (show y=z+2*x by dsimp [z];ring) ▸ S₁.add_mem mz (S₁.mul_mem (natCast_mem S₁ 2) mx)
  let M : IntermediateField F L := { S₁ with algebraMap_mem' a := inc (memC a) }
  have sub : IntermediateField.adjoin F {x,y} ≤ M := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    rcases Set.mem_insert_iff.mp ha with h|h
    · exact h ▸ mx
    exact (Set.mem_singleton_iff.mp h) ▸ my
  refine ⟨O,g,gp,gl,vTwo,vd,fun a => ?_,fun f hf => log_bound w D _ (final f (sub hf)).1⟩
  simpa only [map_one] using gauss_constants w H a 1
end Wave17.M94.Target
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.TypeII
open Wave16.M93 Wave16.M93.ValuedChart
variable {F L : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]
theorem divisor_data (v : AbsoluteValue F ℝ) (v2 : v 2=2⁻¹) (na : IsNonarchimedean v)
    (grid : ∀ a:F,a≠0 → ∃ n:ℤ,v a=(v 2)^n) (D : Derivation F L L) (x y : L)
    (tx : Transcendental F x) (curve : y^2=x^3+(2)*x+(2))
    (dx : D x=2*y) (dy : D y=3*x^2+(2)) :
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^8 ∧ w (x^2+2*x+2)=g^13 ∧
      (∀ a, w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      (∀ f ∈ IntermediateField.adjoin F {x,y}, w (D f/f)≤g^7) ∧
      (let k:=x^2+2*x+2;let z:=y-x;let U:=4*x*z/k^2;let π:=k^5/256;let σ:=k^3/16
       let T:=k^8/8192;let X₀:=64*x/k^4;let Z:=512*z/k^6
       gaussAt w v U ∧ w π=g ∧ w σ=g^7 ∧ Residue.Near w (T*X₀^2) 1 ∧ Residue.Near w (Z^2) (X₀^3) ∧
       Residue.Near w (U^2) X₀ ∧ Residue.Near w (8*z/(x*k^2)) U ∧
       ∀ f∈IntermediateField.adjoin F {x,y},f≠0 → ∃ (n:ℤ) (p q:F[X]),w f=g^n ∧
         (∀ i,w (algebraMap F L (p.coeff i))≤1 ∧ w (algebraMap F L (q.coeff i))≤1) ∧
         w (aeval U p)=1 ∧ w (aeval U q)=1 ∧ Residue.Near w (f/π^n) (aeval U p/aeval U q) ∧
         Residue.Near w (D f/(f*σ)) (U^2*((n%2:ℤ)+aeval U p.derivative/aeval U p-aeval U q.derivative/aeval U q))) := by
  have d2 := D.map_natCast 2
  have d3 := D.map_natCast 3
  have d4 := D.map_natCast 4
  change D (2:L)=0 at d2
  change D (3:L)=0 at d3
  change D (4:L)=0 at d4
  have eq : y^2=x^3+algebraMap F L (2:F)*x+algebraMap F L (2:F) := by norm_num [map_ofNat] at *; assumption
  let z : L := -x + y
  let k : L := x^2 + 2*x + 2
  let b : L := x - 3
  let f : L := 3*x^2 + 2
  let j : L := 3*x^2 - 2*y + 2
  let l : L := x + 1
  have nx : x≠0 := by
    have h := affine_ne tx (2:F) (2:F) eq (X) (0) (by left; intro h; have g := congrArg (fun P : F[X] => P.eval 7 - P.eval 1) h; norm_num at g)
    convert h using 1 ; simp +zetaDelta
  have ny : y≠0 := by
    have h := affine_ne tx (2:F) (2:F) eq (0) (1) (by right; norm_num)
    convert h using 1 ; simp +zetaDelta
  have nz : z≠0 := by
    have h := affine_ne tx (2:F) (2:F) eq (-X) (1) (by right; norm_num)
    convert h using 1 ; simp +zetaDelta
  have nk : k≠0 := by
    have h := affine_ne tx (2:F) (2:F) eq (X^2 + 2*X + 2) (0) (by left; intro h; have g := congrArg (fun P : F[X] => P.eval 7 - P.eval 1) h; norm_num at g)
    convert h using 1 ; simp +zetaDelta [map_ofNat]
  have nb : b≠0 := by
    have h := affine_ne tx (2:F) (2:F) eq (X - 3) (0) (by left; intro h; have g := congrArg (fun P : F[X] => P.eval 7 - P.eval 1) h; norm_num at g)
    convert h using 1 ; simp +zetaDelta [map_ofNat]
  have nf : f≠0 := by
    have h := affine_ne tx (2:F) (2:F) eq (3*X^2 + 2) (0) (by left; intro h; have g := congrArg (fun P : F[X] => P.eval 7 - P.eval 1) h; norm_num at g)
    convert h using 1 ; simp +zetaDelta [map_ofNat]
  have nj : j≠0 := by
    have h := affine_ne tx (2:F) (2:F) eq (3*X^2 + 2) (-2) (by right; norm_num)
    convert h using 1 ; simp +zetaDelta [map_ofNat] ; ring
  have nl : l≠0 := by
    have h := affine_ne tx (2:F) (2:F) eq (X + 1) (0) (by left; intro h; have g := congrArg (fun P : F[X] => P.eval 7 - P.eval 1) h; norm_num at g)
    convert h using 1 ; simp +zetaDelta
  let U := 4*x*z/k^2
  have un : U≠0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nx) nz) (pow_ne_zero _ nk)
  have dk : D k=4*l*y := by simp [k,l,D.leibniz_pow,D.leibniz,dx,d2,smul_eq_mul];ring
  have dz : D z=j := by simp [z,j,dx,dy];ring
  have tr := Native.transcendental_of_deriv D (dk.trans_ne (mul_ne_zero (mul_ne_zero (by norm_num) nl) ny))
  let S := (F⟮U⟯).toSubfield
  let u : S := ⟨U,IntermediateField.mem_adjoin_simple_self F U⟩
  have mu : U∈S := u.property
  have memC (a:F) : algebraMap F L a∈S := (F⟮U⟯).algebraMap_mem a
  let a := k^4*U^2+8*k^3*U-16*k^2*U+80*k^2-96*k-128
  let b₁ := -16*k^2*U-16*k^2-224*k+64
  have rel₁ : a+b₁*x=0 := by
    dsimp [a,b₁,U];field_simp [nk]
    dsimp [k,z];linear_combination 16*x^2*curve
  let P : S[X] := X^8+C (16/u)*X^7+C (256/u^2)*X^6+
    C (256*(4*u-1)/u^4)*X^5-C (128*(u^2+36*u-18)/u^4)*X^4+
    C (2048*(3*u-8)/u^4)*X^3-C (1024*(2*u-55)/u^4)*X^2-C (81920/u^4)*X+C (40960/u^4)
  have rel : aeval k P=0 := by
    simp only [P,map_sub,map_add,map_mul,map_pow,aeval_C,aeval_X]
    change k^8+16/U*k^7+256/U^2*k^6+256*(4*U-1)/U^4*k^5-
      128*(U^2+36*U-18)/U^4*k^4+2048*(3*U-8)/U^4*k^3-
      1024*(2*U-55)/U^4*k^2-81920/U^4*k+40960/U^4=0
    have E : x^2+2*x+2-k=0 := by dsimp [k];ring
    field_simp [un]
    linear_combination (norm := (dsimp [a,b₁];ring)) (a+b₁*(-2-x))*rel₁+b₁^2*E
  have mon : P.Monic := by dsimp [P];monicity!
  have deg : P.natDegree=8 := by dsimp [P];compute_degree!
  have tu : Transcendental F U := gauss_parameter tr P mon.ne_zero rel
  obtain ⟨O,g,gp,gl,vTwo,H⟩ := Native.scaled_gauss v na U tu (2:F) (by norm_num)
    (by rw [v2];norm_num) 8 (by decide)
  let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
  change w (algebraMap F L 2)=g^8 at vTwo
  rw [map_ofNat] at vTwo
  have small : w 2<1 := vTwo ▸ pow_lt_one₀ gp.le gl (by decide)
  have vU := gauss_unit w H
  have ou := ord_unit w un vU
  change Order.ord w (4*x*z/k^2)=0 at ou
  rw [Order.div w (mul_ne_zero (mul_ne_zero (by norm_num) nx) nz) (pow_ne_zero _ nk),
    Order.mul w (mul_ne_zero (by norm_num) nx) nz,Order.mul w (by norm_num) nx,
    show (4:L)=2^2 by norm_num,Order.pow w (by norm_num : (2:L)≠0),Order.pow w nk] at ou
  obtain ⟨ox,oy,oz,ok,oj,ol⟩ := critical w small x y z k b f j l nx ny nz nk nb nf nj nl
    (by linear_combination curve)
    (by dsimp +zetaDelta; ring)
    (by dsimp +zetaDelta; ring)
    (by dsimp +zetaDelta; ring)
    (by dsimp +zetaDelta; linear_combination curve)
    (by dsimp +zetaDelta; ring)
    (by dsimp +zetaDelta; ring)
    (by dsimp [z];ring)
    (sub_eq_zero.mp ou)
  have vx : w x=g^4 := weight_of_order w g (by decide : 8≠0) vTwo nx (by grind)
  have vy : w y=g^4 := weight_of_order w g (by decide : 8≠0) vTwo ny (by grind)
  have vz : w z=g^6 := weight_of_order w g (by decide : 8≠0) vTwo nz (by grind)
  have vk := weight_of_order w g (by decide : 8≠0) vTwo nk ok
  have vj : w j=g^13 := weight_of_order w g (by decide : 8≠0) vTwo nj (by grind)
  have vl : w l=1 := by simpa using weight_of_order w g (m:=0) (by decide : 8≠0) vTwo nl (by simp [ol])
  have v4 : w (4:L)=g^16 := by rw [show (4:L)=2^2 by norm_num,map_pow,vTwo,←pow_mul]
  have bk : bounded w D (g^7) k := by unfold bounded;rw [dk,map_mul,map_mul,v4,vl,vy,vk,mul_one,←pow_add,←pow_add]
  have bz : bounded w D (g^7) z := by unfold bounded;rw [dz,vj,vz,←pow_add]
  have bx : bounded w D (g^7) x := by unfold bounded;rw [dx,map_mul,vTwo,vy,vx,←pow_add,←pow_add];exact (pow_right_strictAnti₀ gp gl).antitone (by decide)
  have bb4 : bounded w D (g^7) (4:L) := by simp [bounded,d4]
  have gu := bounded_div w D _ (bounded_mul w D _ (bounded_mul w D _ bb4 bx) bz) (bounded_pow w D _ bk 2)
  change bounded w D (g^7) U at gu
  have lay := gauss_layer w D (g^7) na H g gp.ne' 8 (gauss_grid w v U H 2 g 8 (by simpa only [map_ofNat] using vTwo) grid) (by simpa only [bounded,vU,mul_one] using gu)
  have final := adjoin_layer w D (g^7) g gp gl S 8 8 1 13 lay k bk (by simpa using vk) P mon deg (by decide) rel (by intros;omega) (fun i n => ⟨8*n+i*13,by ring⟩)
  let S₁ := (S⟮k⟯).toSubfield
  have inc {a:L} (ha:a∈S) : a∈S₁ := (S⟮k⟯).algebraMap_mem ⟨a,ha⟩
  have mk : k∈S₁ := IntermediateField.mem_adjoin_simple_self S k
  have bn : b₁≠0 := by
    intro zero
    have de : 64=16*k^2*U+16*k^2+224*k := by dsimp [b₁] at zero;linear_combination zero
    have oo (n:ℕ) (h:n≠0) : g^n<1 := pow_lt_one₀ gp.le gl h
    have vp (n:ℕ) : w ((2:L)^n)=g^(8*n) := by rw [map_pow,vTwo,←pow_mul]
    have v16 : w (16:L)=g^32 := by simpa only [show (16:L)=2^4 by norm_num] using vp 4
    have v64 : w (64:L)=g^48 := by simpa only [show (64:L)=2^6 by norm_num] using vp 6
    have t1 : w (16*k^2)<g^48 := by rw [map_mul,map_pow,v16,vk,←pow_mul,←pow_add];exact pow_right_strictAnti₀ gp gl (by decide)
    have t2 : w (224*k)<g^48 := by
      rw [show (224:L)=7*2^5 by norm_num,map_mul,map_mul,vp,vk,mul_assoc,←pow_add]
      exact (mul_le_of_le_one_left zero_le (ordinary w 7)).trans_lt (pow_right_strictAnti₀ gp gl (by decide))
    have t3 : w (16*k^2*U)<g^48 := by rw [map_mul,vU,mul_one];exact t1
    have bad := w.map_add_lt (w.map_add_lt t3 t1) t2
    rw [←de,v64] at bad;exact bad.false
  have mu₁ := inc mu
  have ma : a∈S₁ := by
    dsimp only [a];repeat first | exact mk | exact mu₁ | apply S₁.add_mem | apply S₁.sub_mem | apply S₁.mul_mem | apply S₁.pow_mem | apply S₁.neg_mem | exact natCast_mem S₁ _
  have mb : b₁∈S₁ := by
    dsimp only [b₁];repeat first | exact mk | exact mu₁ | apply S₁.add_mem | apply S₁.sub_mem | apply S₁.mul_mem | apply S₁.pow_mem | apply S₁.neg_mem | exact natCast_mem S₁ _
  have mx : x∈S₁ := (show x=(-a)/b₁ by field_simp [bn];linear_combination rel₁) ▸ S₁.div_mem (S₁.neg_mem ma) mb
  have mz : z∈S₁ := (show z=U*k^2/(4*x) by dsimp [U];field_simp) ▸ S₁.div_mem (S₁.mul_mem (inc mu) (S₁.pow_mem mk 2)) (S₁.mul_mem (natCast_mem S₁ 4) mx)
  have my : y∈S₁ := (show y=z+x by dsimp [z];ring) ▸ S₁.add_mem mz mx
  let M : IntermediateField F L := { S₁ with algebraMap_mem' a := inc (memC a) }
  have sub : IntermediateField.adjoin F {x,y} ≤ M := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    rcases Set.mem_insert_iff.mp ha with h|h
    · exact h ▸ mx
    exact (Set.mem_singleton_iff.mp h) ▸ my
  let π:=k^5/256;let σ:=k^3/16
  have vp:w π=g:=by change w (k^5/256)=_;rw [show (256:L)=2^8 by norm_num,map_div₀,map_pow,map_pow,vk,vTwo,←pow_mul,←pow_mul,div_eq_iff (pow_pos gp 64).ne',←pow_succ']
  have vs:w σ=g^7:=by change w (k^3/16)=_;rw [show (16:L)=2^4 by norm_num,map_div₀,map_pow,map_pow,vk,vTwo,←pow_mul,←pow_mul,div_eq_iff (pow_pos gp 32).ne',←pow_add]
  have ee:z^2+2*x*z-(x-3)*k-6*x-8=0:=by dsimp [z,k];linear_combination curve
  have kkey:x^2+2*x+2-k=0:=by dsimp [k];ring
  have zz:x+z=y:=by dsimp [z];ring
  obtain ⟨eqX,eqZ,eqU,eqV,derU,derπ⟩:=residue_coordinates w g gp gl D x z k ee kkey (zz ▸ dx)
    (by dsimp only [z];rw [map_add,map_neg,dy,dx];ring) (by simpa only [zz,l] using dk) vTwo vx vz vk
  have mp:π∈S₁:=S₁.div_mem (S₁.pow_mem mk 5) (natCast_mem S₁ 256)
  have leading' := leading w v na D S₁ U π σ mp H g gp gl vTwo vp vs derU derπ (fun _ ha=>inc ha)
    (fun f hf=>⟨(final f hf).1,by simpa only [one_mul] using (final f hf).2⟩)
    (fun f hf ef=>by
      obtain ⟨a,ua,aa⟩:=ramified_unit w g gp gl S k P mon deg rel (by simpa using vk) (fun f hf=> (lay f hf).2) f hf ef
      exact ⟨(a:L),a.property,ua,aa⟩)
  refine ⟨O,g,gp,gl,vTwo,vk,fun a => ?_,fun f hf => log_bound w D _ (final f (sub hf)).1,?_⟩
  · simpa only [map_one] using gauss_constants w H a 1
  · dsimp only
    change gaussAt w v (4*x*(y-x)/k^2) ∧ _
    have zz':y-x=z:=by dsimp [z];ring
    simpa only [zz'] using (show gaussAt w v U ∧ w π=g ∧ w σ=g^7 ∧ _ from ⟨H,vp,vs,eqX,eqZ,eqU,eqV,fun f (hf:f∈IntermediateField.adjoin F {x,y}) nf=>leading' f (sub hf) nf⟩)

theorem divisor (v : AbsoluteValue F ℝ) (v2 : v 2=2⁻¹) (na : IsNonarchimedean v)
    (grid : ∀ a:F,a≠0 → ∃ n:ℤ,v a=(v 2)^n) (D : Derivation F L L) (x y : L)
    (tx : Transcendental F x) (curve : y^2=x^3+(2)*x+(2))
    (dx : D x=2*y) (dy : D y=3*x^2+(2)) :
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^8 ∧ w (x^2+2*x+2)=g^13 ∧
      (∀ a, w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      (∀ f ∈ IntermediateField.adjoin F {x,y}, w (D f/f)≤g^7) := by
  obtain ⟨O,g,gp,gl,vv,vk,base,all,_⟩:=divisor_data v v2 na grid D x y tx curve dx dy
  exact ⟨O,g,gp,gl,vv,vk,base,all⟩
end Wave17.M94.TypeII
end
end

/-! ## The archive predicates on curve charts -/

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open scoped LaurentSeries IntermediateField TensorProduct
namespace Wave17.M94.Native
open Wave16.M93 Wave16.M93.Native SharpMordellConjecture.Arithmetic KaehlerDifferential
variable {F : Type} [Field F] [CharZero F]
local instance : CharZero F⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=F)).injective
theorem integral_of_logarithmic (x y : F⸨X⸩) (m : ℕ) (n : F) (v : AbsoluteValue F ℝ)
    (h : SmoothCurve.IsLogarithmic ((algebraMap F (field x y) n) • SmoothCurve.power F m (omega x y)) v) :
    MilnorWood.IsIntegralForm m (ring x y) ((algebraMap F F⸨X⸩ n)*differential x y^m) v := by
  rw [omega,SharpMordellP1.power_smul F m _ (D F _ (xFn x y))] at h
  have he (a b : field x y) (z : ⨂[field x y]^m Ω[(field x y)⁄F]) :
      a • b • z=(a*b) • z := by exact @smul_smul (↥(field x y)) _ inferInstance (PiTensorProduct.instModule.toMulAction) a b z
  rw [he] at h
  have H := RemainingDiscForms.logarithmic_to_integral (field x y).val (ring x y)
    (fun u => (field_eq x y) ▸ u.property) v _ (xFn x y) m h
  convert H using 1
  change (algebraMap F F⸨X⸩ n)*(seriesD F x / (2*y))^m = (algebraMap F F⸨X⸩ n)*((2*y)⁻¹)^m*(seriesD F x)^m
  rw [div_eq_mul_inv,mul_pow]
  ring

theorem logarithmic_of_integral (B C : F) (x y : F⸨X⸩) (curve : y^2=x^3+algebraMap F F⸨X⸩ B*x+algebraMap F F⸨X⸩ C)
    (yn : y≠0) (dxn : seriesD F x≠0) (m : ℕ) (n : F) (v : AbsoluteValue F ℝ)
    (h : MilnorWood.IsIntegralForm m (ring x y) ((algebraMap F F⸨X⸩ n)*differential x y^m) v) : SmoothCurve.IsLogarithmic ((algebraMap F (field x y) n) • SmoothCurve.power F m (omega x y)) v := by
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
  have nk : O.valuation (algebraMap F T n)≤O.valuation (l^m) := (eq _ _).mpr (by change V.valuation (algebraMap F F⸨X⸩ n)≤V.valuation ((l:F⸨X⸩)^m);exact le')
  obtain ⟨a,ea⟩ := (O.valuation_le_iff _ _).mp nk
  refine ⟨a,a.property,b,?_⟩
  have ex : b⁻¹ • D F T b=l • omega x y := by rw [dc,smul_smul]
  have H (z : ⨂[T]^m Ω[T⁄F]) : (a:T) • (l^m) • z=((a:T)*l^m) • z :=
    @smul_smul T _ inferInstance (PiTensorProduct.instModule.toMulAction) _ _ z
  rw [ex,SharpMordellP1.power_smul F m l _,H,ea]
omit [CharZero F] in
theorem reject {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (x y : F⸨X⸩) (m : ℕ) (n : F⸨X⸩) (v : AbsoluteValue F ℝ) (w : Valuation F⸨X⸩ Γ)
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

theorem small_two (v : AbsoluteValue F ℝ) (v2 : v 2<1) (O : ValuationSubring F⸨X⸩)
    (base : ∀ a:F,algebraMap F F⸨X⸩ a∈O ↔ v a≤1) : O.valuation 2<1 := by
  by_contra! ge
  have h := (base ((2:F)⁻¹)).1 (by
    rw [←O.valuation_le_one_iff,map_inv₀,map_ofNat,map_inv₀];exact inv_le_one_of_one_le₀ ge)
  rw [map_inv₀,inv_le_one₀ (v.pos (by norm_num))] at h
  exact v2.not_ge h

omit [CharZero F] in
theorem witness (v : AbsoluteValue F ℝ) (x y : F⸨X⸩) (m : ℕ) (n : F) (fn : differential x y≠0)
    (cover : ∀ O : ValuationSubring F⸨X⸩, (∀ a:F,algebraMap F F⸨X⸩ a∈O ↔ v a≤1) →
      ∃ u∈field x y, O.valuation (algebraMap F F⸨X⸩ n) ≤
        O.valuation (scaleD (differential x y)⁻¹ (seriesD F) u/u)^m) :
    MilnorWood.IsIntegralForm m (ring x y) (algebraMap F F⸨X⸩ n*differential x y^m) v := by
  intro O base
  obtain ⟨u,hu,le⟩ := cover O base
  have E : LaurentSeries.derivative F u/u=
      scaleD (differential x y)⁻¹ (seriesD F) u/u*differential x y := by
    change seriesD F u/u=(differential x y)⁻¹*seriesD F u/u*differential x y
    field_simp
  refine ⟨u,(field_eq x y) ▸ hu,?_⟩
  rw [E,map_mul,map_pow,map_mul,mul_pow]
  exact mul_le_mul_left le _

theorem powers {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {t j : Γ} (small : t≤1)
    {a b m k : ℕ} (bn : b≠0) (cover : t^a≤j^b) (cut : a*m≤b*k) :
    t^k≤j^m := by
  apply (pow_le_pow_iff_left₀ zero_le zero_le bn).mp
  rw [←pow_mul,mul_comm k b,←pow_mul,mul_comm m b]
  exact (pow_le_pow_of_le_one zero_le small cut).trans (by simpa only [←pow_mul] using pow_le_pow_left' cover m)

end Wave17.M94.Native
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Wave17.M94.Quartic
open Wave16.M93.Native Wave16.M93.Quartic SharpMordellConjecture.Arithmetic
open scoped LaurentSeries IntermediateField TensorProduct
variable {F : Type} [Field F] [CharZero F]
local instance : CharZero F⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=F)).injective

theorem threshold (T : F) (v : AbsoluteValue F ℝ)
    (t4 : T^4=2) (v2 : v 2=(2:ℝ)⁻¹) (na : IsNonarchimedean v)
    (grid : ∀ a : F, a≠0 → ∃ k : ℤ, v a=(v T)^k)
    (x₀ y₀ : F⸨X⸩) (equation : y₀^2=x₀^3-2*x₀)
    (yn : y₀≠0) (deriv : seriesD F x₀≠0) (m k : ℕ) :
    (MilnorWood.IsIntegralForm m (ring x₀ y₀) (algebraMap F F⸨X⸩ (T^k)*differential x₀ y₀^m) v ↔ 7*m≤2*k) ∧
    (SmoothCurve.IsLogarithmic ((algebraMap F (field x₀ y₀) (T^k)) • SmoothCurve.power F m (omega x₀ y₀)) v ↔ 7*m≤2*k) := by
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
  have eq₀ : y₀^2=x₀^3+algebraMap F F⸨X⸩ (-2:F)*x₀+algebraMap F F⸨X⸩ 0 := by simpa [map_ofNat,sub_eq_add_neg] using equation
  have tx := Wave16.M93.Native.transcendental_of_deriv (algebraD D) (u:=x)
    (dx.trans_ne (mul_ne_zero (by norm_num) (div_ne_zero yn (pow_ne_zero _ tn))))
  have mt : t∈field x₀ y₀ := (field x₀ y₀).algebraMap_mem T
  have mx : x∈field x₀ y₀ := (field x₀ y₀).div_mem (IntermediateField.subset_adjoin F _ (by simp)) ((field x₀ y₀).pow_mem mt 2)
  have my : y∈field x₀ y₀ := (field x₀ y₀).div_mem (IntermediateField.subset_adjoin F _ (by simp)) ((field x₀ y₀).pow_mem mt 3)
  have rate (u:F⸨X⸩) : D₀ u/u=t*(D u/u) := by change _=t*(t⁻¹*D₀ u/u);field_simp
  have I : MilnorWood.IsIntegralForm m (ring x₀ y₀) (algebraMap F F⸨X⸩ (T^k)*f^m) v ↔ 7*m≤2*k := by
    constructor
    · intro test
      by_contra! bad
      obtain ⟨O,g,gp,gl,vTwo,_,_,_,base,rates⟩ := divisor T v t4 v2 na grid (L:=F⸨X⸩) (algebraD D) x y curve (div_ne_zero yn (pow_ne_zero _ tn)) dx dy
      let w := O.valuation.comap (algebraMap F⸨X⸩ (AlgebraicClosure F⸨X⸩))
      have vt : w t=g^2 := by
        apply (pow_left_inj₀ zero_le zero_le (by decide : 4≠0)).1
        rw [←map_pow,ht,vTwo,←pow_mul]
      have inclusion : field x₀ y₀ ≤ IntermediateField.adjoin F {x,y} := by
        let S := IntermediateField.adjoin F {x,y}
        have mt : t ∈ S := S.algebraMap_mem _
        apply IntermediateField.adjoin_le_iff.mpr
        rintro b (rfl|hb)
        · exact oldx ▸ S.mul_mem (S.pow_mem mt 2) (IntermediateField.subset_adjoin _ _ (by simp))
        · obtain rfl : b=y₀ := hb
          exact oldy ▸ S.mul_mem (S.pow_mem mt 3) (IntermediateField.subset_adjoin _ _ (by simp))
      have bound (u : F⸨X⸩) (hu : u ∈ field x₀ y₀) : w (D₀ u/u) ≤ g^7 := by
        have eq : D₀ u/u=t*(D u/u) := by change _=t*(t⁻¹*D₀ u/u); field_simp
        rw [eq,map_mul]; change w t*_ ≤ _
        exact (mul_le_mul_right (rates _ (inclusion hu)) (w t)).trans_eq (by rw [vt,←pow_add])
      apply Native.reject x₀ y₀ m _ v w base fn (g^7) bound _ test
      rw [map_pow,map_pow,←pow_mul,show w (algebraMap F F⸨X⸩ T)=g^2 from vt,←pow_mul]
      exact pow_right_strictAnti₀ gp gl bad
    · intro ok
      apply Native.witness v x₀ y₀ m (T^k) fn
      intro O base
      let w := O.valuation
      have small := Native.small_two v (by rw [v2];norm_num) O base
      obtain ⟨u,hu,uc⟩ := cover w small (algebraD D) T t4 x y tx (by linear_combination curve) dx (show D y=3*x^2+(-1) by linear_combination dy)
      have mem : u ∈ field x₀ y₀ := by
        let E := field x₀ y₀
        have one : (1:F⸨X⸩)∈E := E.one_mem
        have c : t^2+1∈E := E.add_mem (E.pow_mem mt 2) one
        have e : t^2+t+1∈E := E.add_mem (E.add_mem (E.pow_mem mt 2) mt) one
        have d : -t^2+x-1∈E := E.sub_mem (E.add_mem (E.neg_mem (E.pow_mem mt 2)) mx) one
        rcases Set.mem_insert_iff.mp hu with h|h
        · exact h ▸ d
        exact (Set.mem_singleton_iff.mp h) ▸ E.sub_mem (E.add_mem (E.mul_mem (E.neg_mem (E.pow_mem mt 2)) c) my) (E.mul_mem d e)
      have tt : w t≤1 := le_of_not_gt fun h => (one_lt_pow₀ h (by decide : 4≠0)).not_ge (by rw [←map_pow,ht];exact small.le)
      have gain : w t^28≤w (D₀ u/u)^8 := by
        have vt : w t^4=w 2 := by rw [←map_pow,ht]
        rw [rate,map_mul,mul_pow,show 28=8+4*5 by decide,pow_add,pow_mul,vt]
        exact mul_le_mul_right uc _
      refine ⟨u,mem,?_⟩
      rw [map_pow,map_pow];apply Native.powers tt (by decide : 8≠0) gain;omega
  exact ⟨I,⟨fun h => I.1 (Native.integral_of_logarithmic x₀ y₀ m _ v h),
    fun h => Native.logarithmic_of_integral (-2) 0 x₀ y₀ eq₀ yn deriv m _ v (I.2 h)⟩⟩

theorem local_threshold (m k : ℕ) :
    let x := Wave16.M93.Stratum.chartX LocalField₄
    let y := Wave16.M93.Stratum.chartY (-2:LocalField₄) 0
    (MilnorWood.IsIntegralForm m (ring x y) (algebraMap _ _ (localRoot^k)*differential x y^m) localPlace ↔ 7*m≤2*k) ∧
    (SmoothCurve.IsLogarithmic ((algebraMap LocalField₄ (field x y) (localRoot^k)) •
      SmoothCurve.power LocalField₄ m (omega x y)) localPlace ↔ 7*m≤2*k) := by
  obtain ⟨eq,yn,xn⟩ := Wave16.M93.Stratum.laurent_model (-2:LocalField₄) 0
  apply threshold localRoot localPlace local_fourth_power (show localPlace 2=2⁻¹ from place_two)
    (fun a b => PadicAlgCl.isNonarchimedean 2 (a:PadicAlgCl 2) (b:PadicAlgCl 2))
    local_place_discrete _ _ _ yn xn
  simpa only [map_neg,map_ofNat,map_zero,add_zero,neg_mul,←sub_eq_add_neg] using eq

theorem fourth_cutoff :
    let x := Wave16.M93.Stratum.chartX LocalField₄
    let y := Wave16.M93.Stratum.chartY (-2:LocalField₄) 0
    localRoot^12=8 ∧ localRoot^14=8*localRoot^2 ∧
    ¬ MilnorWood.IsIntegralForm 4 (ring x y) (8*differential x y^4) localPlace ∧
    MilnorWood.IsIntegralForm 4 (ring x y) (algebraMap _ _ (localRoot^14)*differential x y^4) localPlace ∧
    SmoothCurve.IsLogarithmic ((algebraMap LocalField₄ (field x y) (localRoot^14)) •
      SmoothCurve.power LocalField₄ 4 (omega x y)) localPlace := by
  have p : localRoot^12=8 := by rw [show 12=4*3 by decide,pow_mul,local_fourth_power];norm_num
  exact ⟨p,by rw [show 14=12+2 by decide,pow_add,p],complete_quartic_rejection.1,
    (local_threshold 4 14).1.2 (by decide),(local_threshold 4 14).2.2 (by decide)⟩
end Wave17.M94.Quartic
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped LaurentSeries IntermediateField
namespace Wave17.M94.Target
open Wave16.M93.Native SharpMordellConjecture.Arithmetic
abbrev Q₂ := ℚ_[2]

theorem threshold (m k : ℕ) :
    let x := Wave16.M93.Stratum.chartX Q₂
    let y := Wave16.M93.Stratum.chartY (4:Q₂) 0
    let v := NormedField.toAbsoluteValue Q₂
    (MilnorWood.IsIntegralForm m (ring x y) ((2:Q₂⸨X⸩)^k*differential x y^m) v ↔ 5*m≤4*k) ∧
    (logTest x y m (2^k) v ↔ 5*m≤4*k) := by
  let x := Wave16.M93.Stratum.chartX Q₂
  let y := Wave16.M93.Stratum.chartY (4:Q₂) 0
  let v := NormedField.toAbsoluteValue Q₂
  let : CharZero Q₂⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=Q₂)).injective
  obtain ⟨eq,yn,xn⟩ := Wave16.M93.Stratum.laurent_model (4:Q₂) 0
  change y^2=x^3+algebraMap Q₂ Q₂⸨X⸩ 4*x+algebraMap Q₂ Q₂⸨X⸩ 0 at eq
  let D := scaleD (differential x y)⁻¹ (seriesD Q₂)
  obtain ⟨fn,dx,dy⟩ := normalized (4:Q₂) 0 x y eq yn xn
  have tx := transcendental_of_deriv (algebraD D) (u:=x) (dx.trans_ne (mul_ne_zero (by norm_num) yn))
  have cr : y^2=x^3+4*x+0 := by simpa only [map_ofNat,map_zero] using eq
  have dy' : D y=3*x^2+4 := by simpa only [map_ofNat] using dy
  have v2 : v 2=2⁻¹ := Padic.norm_p
  have na : IsNonarchimedean v := fun a b => Padic.nonarchimedean a b
  have grid (a:Q₂) (an:a≠0) : ∃ n:ℤ,v a=(v 2)^n := by
    refine ⟨a.valuation,?_⟩
    change ‖a‖=‖(2:Q₂)‖^a.valuation
    rw [Padic.norm_eq_zpow_neg_valuation an,show ‖(2:Q₂)‖=2⁻¹ from Padic.norm_p,inv_zpow'];norm_num [zpow_neg]
  have I : MilnorWood.IsIntegralForm m (ring x y) ((2:Q₂⸨X⸩)^k*differential x y^m) v ↔ 5*m≤4*k := by
    constructor
    · intro test;by_contra! bad
      obtain ⟨O,g,gp,gl,vv,_,restrict,rates⟩ := divisor v v2 na grid (L:=Q₂⸨X⸩) (algebraD D) x y tx cr dx dy'
      let w := O.valuation.comap (algebraMap Q₂⸨X⸩ (AlgebraicClosure Q₂⸨X⸩))
      apply Native.reject x y m _ v w restrict fn (g^5) rates _ test
      change (g^5)^m < w ((2:Q₂⸨X⸩)^k)
      rw [map_pow,vv,←pow_mul,←pow_mul];exact pow_right_strictAnti₀ gp gl bad
    · intro ok
      have proof := Native.witness v x y m ((2:Q₂)^k) fn
      simp only [map_pow,map_ofNat] at proof
      apply proof;intro O base
      have small := Native.small_two v (by rw [v2];norm_num) O base
      obtain ⟨a,ha,le⟩ := cover O.valuation small (algebraD D) x y tx cr dx dy'
      let S := field x y
      have mx : x∈S := IntermediateField.subset_adjoin _ _ (by simp)
      have my : y∈S := IntermediateField.subset_adjoin _ _ (by simp)
      have mem : a∈S := by
        rcases Set.mem_insert_iff.mp ha with h|h
        · exact h ▸ S.sub_mem mx (natCast_mem S 2)
        exact (Set.mem_singleton_iff.mp h) ▸ S.add_mem (S.mul_mem (S.neg_mem (natCast_mem S 2)) mx) my
      exact ⟨a,mem,by exact Native.powers small.le (by decide) le ok⟩
  exact ⟨I,⟨fun h => I.1 (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using Wave16.M93.Native.integral_of_logarithmic x y m (2^k) v h),
    fun h => Wave16.M93.Native.logarithmic_of_integral 4 0 x y eq yn xn m (2^k) v (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using I.2 h)⟩⟩
end Wave17.M94.Target
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped LaurentSeries IntermediateField
namespace Wave17.M94.TypeII
open Wave16.M93.Native SharpMordellConjecture.Arithmetic
abbrev Q₂ := ℚ_[2]

theorem threshold (m k : ℕ) :
    let x := Wave16.M93.Stratum.chartX Q₂
    let y := Wave16.M93.Stratum.chartY (2:Q₂) 2
    let v := NormedField.toAbsoluteValue Q₂
    (MilnorWood.IsIntegralForm m (ring x y) ((2:Q₂⸨X⸩)^k*differential x y^m) v ↔ 7*m≤8*k) ∧
    (logTest x y m (2^k) v ↔ 7*m≤8*k) := by
  let x := Wave16.M93.Stratum.chartX Q₂
  let y := Wave16.M93.Stratum.chartY (2:Q₂) 2
  let v := NormedField.toAbsoluteValue Q₂
  let : CharZero Q₂⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=Q₂)).injective
  obtain ⟨eq,yn,xn⟩ := Wave16.M93.Stratum.laurent_model (2:Q₂) 2
  change y^2=x^3+algebraMap Q₂ Q₂⸨X⸩ 2*x+algebraMap Q₂ Q₂⸨X⸩ 2 at eq
  let D := scaleD (differential x y)⁻¹ (seriesD Q₂)
  obtain ⟨fn,dx,dy⟩ := normalized (2:Q₂) 2 x y eq yn xn
  have tx := transcendental_of_deriv (algebraD D) (u:=x) (dx.trans_ne (mul_ne_zero (by norm_num) yn))
  have cr : y^2=x^3+2*x+2 := by simpa only [map_ofNat,map_zero] using eq
  have dy' : D y=3*x^2+2 := by simpa only [map_ofNat] using dy
  have v2 : v 2=2⁻¹ := Padic.norm_p
  have na : IsNonarchimedean v := fun a b => Padic.nonarchimedean a b
  have grid (a:Q₂) (an:a≠0) : ∃ n:ℤ,v a=(v 2)^n := by
    refine ⟨a.valuation,?_⟩
    change ‖a‖=‖(2:Q₂)‖^a.valuation
    rw [Padic.norm_eq_zpow_neg_valuation an,show ‖(2:Q₂)‖=2⁻¹ from Padic.norm_p,inv_zpow'];norm_num [zpow_neg]
  have I : MilnorWood.IsIntegralForm m (ring x y) ((2:Q₂⸨X⸩)^k*differential x y^m) v ↔ 7*m≤8*k := by
    constructor
    · intro test;by_contra! bad
      obtain ⟨O,g,gp,gl,vv,_,restrict,rates⟩ := divisor v v2 na grid (L:=Q₂⸨X⸩) (algebraD D) x y tx cr dx dy'
      let w := O.valuation.comap (algebraMap Q₂⸨X⸩ (AlgebraicClosure Q₂⸨X⸩))
      apply Native.reject x y m _ v w restrict fn (g^7) rates _ test
      change (g^7)^m < w ((2:Q₂⸨X⸩)^k)
      rw [map_pow,vv,←pow_mul,←pow_mul];exact pow_right_strictAnti₀ gp gl bad
    · intro ok
      have proof := Native.witness v x y m ((2:Q₂)^k) fn
      simp only [map_pow,map_ofNat] at proof
      apply proof;intro O base
      have small := Native.small_two v (by rw [v2];norm_num) O base
      obtain ⟨a,ha,le⟩ := cover O.valuation small (algebraD D) x y tx cr dx dy'
      let S := field x y
      have mx : x∈S := IntermediateField.subset_adjoin _ _ (by simp)
      have my : y∈S := IntermediateField.subset_adjoin _ _ (by simp)
      have mem : a∈S := by
        rcases Set.mem_insert_iff.mp ha with h|h
        · exact h ▸ my
        rcases Set.mem_insert_iff.mp h with h|h
        · exact h ▸ S.add_mem (S.neg_mem mx) my
        exact (Set.mem_singleton_iff.mp h) ▸ S.add_mem (S.add_mem (S.pow_mem mx 2) (S.mul_mem (natCast_mem S 2) mx)) (natCast_mem S 2)
      exact ⟨a,mem,by exact Native.powers small.le (by decide) le ok⟩
  exact ⟨I,⟨fun h => I.1 (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using Wave16.M93.Native.integral_of_logarithmic x y m (2^k) v h),
    fun h => Wave16.M93.Native.logarithmic_of_integral 2 2 x y eq yn xn m (2^k) v (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using I.2 h)⟩⟩
end Wave17.M94.TypeII
end
end

/-! ## Every semistable Frey equation -/

section
set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section
namespace Wave17.M94.Frey
variable {F K Γ : Type*} [Field F] [Field K] [Algebra F K]
  [LinearOrderedCommGroupWithZero Γ]

/-- The two invariant logarithmic derivatives cover every vertical valuation. -/
theorem cover (w : Valuation K Γ) (v2 : w 2 < 1) (a₂ a₄ x y : K)
    (h₂ : w a₂ ≤ 1) (h₄ : w a₄ ≤ 1) (xn : x ≠ 0) (yn : y ≠ 0)
    (curve : y^2+x*y=x^3+a₂*x^2+a₄*x) :
    1 ≤ w ((2*y+x)/x) ∨ 1 ≤ w ((3*x^2+2*a₂*x+a₄-y)/y) := by
  let q := y/x
  have qn : q≠0 := div_ne_zero yn xn
  have eq : q^2+q=x+a₂+a₄/x := by dsimp [q]; field_simp; linear_combination curve
  have dx : (2*y+x)/x=1+2*q := by dsimp [q];field_simp;ring
  have dy : (3*x^2+2*a₂*x+a₄-y)/y=q+(2*x+a₂)/q := by
    dsimp [q];field_simp;linear_combination -curve
  rw [dx,dy]
  by_contra! bad
  have qw : w ((2:K)*q)=1 := by
    rcases lt_trichotomy (w ((2:K)*q)) 1 with l|e|h
    · rw [w.map_add_eq_of_lt_left (by simpa using l),map_one] at bad;exact False.elim (lt_irrefl _ bad.1)
    · exact e
    · rw [w.map_add_eq_of_lt_right (by simpa using h)] at bad;exact False.elim ((lt_asymm h bad.1))
  rw [map_mul] at qw
  have qbig : 1<w q := lt_of_not_ge fun le =>
    v2.not_ge (qw ▸ (mul_le_of_le_one_right' le : w 2*w q ≤ w 2))
  have qa : w ((2*x+a₂)/q)=w q := by
    apply le_antisymm <;> apply le_of_not_gt
    · intro gt;rw [w.map_add_eq_of_lt_right gt] at bad;exact (gt.trans bad.2).not_ge qbig.le
    · intro lt;rw [w.map_add_eq_of_lt_left lt] at bad;exact (lt_asymm qbig bad.2)
  rw [map_div₀,div_eq_iff (w.pos_iff.mpr qn).ne'] at qa
  have sq : 1<w q*w q := one_lt_mul_of_lt_of_le qbig qbig.le
  have two_x : w (2*x)=w q*w q := by
    have bound := (qa ▸ w.map_add (2*x) a₂)
    have ha : w a₂ < w (2*x) := lt_of_not_ge fun le =>
      sq.not_ge (bound.trans ((max_le (le.trans h₂) h₂)))
    rwa [w.map_add_eq_of_lt_left ha] at qa
  rw [map_mul] at two_x
  have qx : w q*w q < w x := two_x ▸ (mul_lt_of_lt_one_left (w.pos_iff.mpr xn) v2)
  have xb : 1<w x := sq.trans qx
  have ax : w (a₄/x) < w x := by
    rw [map_div₀];exact (div_le_one_of_le₀ (h₄.trans xb.le) zero_le).trans_lt xb
  have right : w (x+a₂+a₄/x)=w x := by
    have J := w.map_add_eq_of_lt_left (h₂.trans_lt xb)
    rw [w.map_add_eq_of_lt_left (J ▸ ax),J]
  have left := w.map_add (q^2) q
  rw [eq,right,map_pow,pow_two,max_eq_left (le_mul_of_one_le_left' qbig.le)] at left
  exact qx.not_ge left

theorem logarithmic (w : Valuation K Γ) (v2 : w 2<1) (δ : Derivation F K K)
    (a₂ a₄ x y : K) (h₂ : w a₂ ≤ 1) (h₄ : w a₄ ≤ 1) (xn : x≠0) (yn : y≠0)
    (curve : y^2+x*y=x^3+a₂*x^2+a₄*x)
    (dx : δ x=2*y+x) (dy : δ y=3*x^2+2*a₂*x+a₄-y) :
    ∃ u ∈ ({x,y} : Set K), 1≤w (δ u/u) := by
  rcases cover w v2 a₂ a₄ x y h₂ h₄ xn yn curve with h|h
  · exact ⟨x,by simp,dx ▸ h⟩
  · exact ⟨y,by simp,dy ▸ h⟩

end Wave17.M94.Frey
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Wave17.M94.Frey
open Wave16.M93.ValuedChart SharpMordellConjecture.Arithmetic KaehlerDifferential
open scoped IntermediateField TensorProduct Polynomial
variable {F K : Type} [Field F] [Field K] [Algebra F K]
theorem divisor (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v) (v2 : v 2<1)
    (δ : Derivation F K K) (a₂ a₄ : F) (x y : K) (tx : Transcendental F x)
    (i₂ : v a₂≤1) (i₄ : v a₄≤1)
    (curve : y^2+x*y=x^3+algebraMap F K a₂*x^2+algebraMap F K a₄*x)
    (dx : δ x=2*y+x) (dy : δ y=3*x^2+2*algebraMap F K a₂*x+algebraMap F K a₄-y) :
    ∃ O : ValuationSubring K,
      (∀ a:F, algebraMap F K a∈O ↔ v a≤1) ∧
      (∀ f∈IntermediateField.adjoin F {x,y}, O.valuation (δ f/f)≤1) := by
  obtain ⟨O,H⟩ := gauss_exists v na x tx
  let w := O.valuation
  have base (a:F) : w (algebraMap F K a)≤1 ↔ v a≤1 := by simpa only [map_one] using gauss_constants w H a 1
  have small : w 2<1 := by
    by_contra! ge
    have h := (base ((2:F)⁻¹)).mp (by rw [map_inv₀,map_ofNat,map_inv₀];exact inv_le_one_of_one_le₀ ge)
    have n : (2:F)≠0 := fun e => by rw [←map_ofNat (algebraMap F K),e,map_zero,map_zero] at ge;exact zero_lt_one.not_ge ge
    rw [map_inv₀,inv_le_one₀ (v.pos n)] at h;exact v2.not_ge h
  have vx := gauss_unit w H
  let C := -(x^3+algebraMap F K a₂*x^2+algebraMap F K a₄*x)
  have ci : w C≤1 := by
    dsimp only [C];rw [w.map_neg]
    apply (w.map_add _ _).trans
    apply max_le ((w.map_add _ _).trans (max_le _ _)) _ <;>
      simp only [map_pow,map_mul,vx,one_pow,mul_one] <;> first | exact le_rfl | exact (base _).2 i₂ | exact (base _).2 i₄
  have yi : w y≤1 := by
    by_contra! h
    have dom := w.map_add_eq_of_lt_left (x:=y^2) (y:=x*y) (by rw [map_mul,map_pow,vx,one_mul,pow_two];exact lt_mul_self h)
    rw [curve,map_pow] at dom
    dsimp only [C] at ci;rw [w.map_neg,dom] at ci;exact (one_lt_pow₀ h (by decide : 2≠0)).not_ge ci
  have sep : w (2*y+x)=1 := by
    rw [w.map_add_eq_of_lt_right (by rw [map_mul,vx];exact (mul_le_of_le_one_right' yi).trans_lt small),vx]
  have dd : w (δ y)≤1 := by
    rw [dy]
    have w2 : w (2:K)≤1 := small.le
    have w3 : w (3:K)≤1 := ordinary w 3
    apply (w.map_sub _ _).trans (max_le _ yi)
    apply (w.map_add _ _).trans (max_le _ ((base _).2 i₄))
    apply (w.map_add _ _).trans (max_le _ _) <;> rw [map_mul]
    · simpa only [map_pow,vx,one_pow,mul_one] using w3
    · rw [map_mul,vx,mul_one];exact mul_le_one' w2 ((base _).2 i₂)
  have dbase (p:F[X]) : bounded w δ 1 (Polynomial.aeval x p) := by
    unfold bounded
    rw [δ.map_aeval,smul_eq_mul,map_mul,dx,sep,mul_one,one_mul]
    apply (H _ _).2
    obtain ⟨i,e⟩ := p.derivative.exists_eq_gaussNorm v 1
    rw [e,one_pow,mul_one,Polynomial.coeff_derivative,map_mul]
    have hp := p.le_gaussNorm v (c:=1) zero_le_one (i+1)
    simp only [one_pow,mul_one] at hp
    have hi : v ((i+1:ℕ):F)≤1 := na.apply_natCast_le_one (by simp) (map_one v)
    exact (mul_le_of_le_one_right (v.nonneg _) (by simpa using hi)).trans hp
  let S := (F⟮x⟯).toSubfield
  have Sb (a:K) (ha:a∈S) : bounded w δ 1 a := by
    obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F a).1 ha
    exact bounded_div w δ 1 (dbase p) (dbase q)
  have mx : x∈S := IntermediateField.mem_adjoin_simple_self F x
  have const (a:F) : algebraMap F K a∈S := (F⟮x⟯).algebraMap_mem a
  have cS : C∈S := S.neg_mem (S.add_mem (S.add_mem (S.pow_mem mx 3) (S.mul_mem (const a₂) (S.pow_mem mx 2))) (S.mul_mem (const a₄) mx))
  have all := etale_quadratic w δ 1 S Sb x C y mx cS (by dsimp [C];linear_combination curve) yi vx.le sep dd
  let T := (S⟮y⟯).toSubfield
  have inc {a:K} (ha:a∈S) : a∈T := (S⟮y⟯).algebraMap_mem ⟨a,ha⟩
  let E : IntermediateField F K := { T with algebraMap_mem' a := inc (const a) }
  have incl : IntermediateField.adjoin F {x,y} ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    rcases Set.mem_insert_iff.mp ha with h|h
    · exact h ▸ (inc mx)
    exact (Set.mem_singleton_iff.mp h) ▸ IntermediateField.mem_adjoin_simple_self S y
  exact ⟨O,fun a => (O.valuation_le_one_iff _).symm.trans (base a),fun f hf => log_bound w δ 1 (all f (incl hf))⟩

theorem scalar_iff (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v) (v2 : v 2<1)
    (δ : Derivation F K K) (a₂ a₄ : F) (x y : K) (tx : Transcendental F x) (yn : y≠0)
    (i₂ : v a₂≤1) (i₄ : v a₄≤1)
    (curve : y^2+x*y=x^3+algebraMap F K a₂*x^2+algebraMap F K a₄*x)
    (dx : δ x=2*y+x) (dy : δ y=3*x^2+2*algebraMap F K a₂*x+algebraMap F K a₄-y)
    (a : F) (m : ℕ) :
    (∀ O : ValuationSubring K, (∀ b:F, algebraMap F K b∈O ↔ v b≤1) →
      ∃ f∈IntermediateField.adjoin F {x,y}, O.valuation (algebraMap F K a)≤O.valuation (δ f/f)^m)
      ↔ v a≤1 := by
  have xn : x≠0 := by rintro h;exact tx (h ▸ isAlgebraic_zero)
  constructor
  · intro test
    obtain ⟨O,base,all⟩ := divisor v na v2 δ a₂ a₄ x y tx i₂ i₄ curve dx dy
    obtain ⟨f,hf,le⟩ := test O base
    exact (base _).1 ((O.valuation_le_one_iff _).mp (le.trans (pow_le_one₀ zero_le (all f hf))))
  · intro scalar O base
    have vsmall : O.valuation 2<1 := by
      by_contra! ge
      have h := (base ((2:F)⁻¹)).1 (by rw [←O.valuation_le_one_iff,map_inv₀,map_ofNat,map_inv₀];exact inv_le_one_of_one_le₀ ge)
      have n : (2:F)≠0 := fun e => by rw [←map_ofNat (algebraMap F K),e,map_zero,map_zero] at ge;exact zero_lt_one.not_ge ge
      rw [map_inv₀,inv_le_one₀ (v.pos n)] at h;exact v2.not_ge h
    have integ (b:F) (hb:v b≤1) := (O.valuation_le_one_iff _).2 ((base b).2 hb)
    obtain ⟨u,hu,good⟩ := logarithmic O.valuation vsmall δ _ _ x y (integ a₂ i₂) (integ a₄ i₄) xn yn curve dx dy
    exact ⟨u,IntermediateField.subset_adjoin F _ hu,(integ a scalar).trans (one_le_pow_of_one_le' good m)⟩

end Wave17.M94.Frey
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped LaurentSeries IntermediateField TensorProduct
namespace Wave17.M94.Frey
open Wave16.M93.Native Wave16.M93.Stratum SharpMordellConjecture.Arithmetic
variable {F : Type} [Field F] [CharZero F]

def shift (a₂ : F) := (a₂+1/4)/3
def shortB (a₂ a₄ : F) := a₄-3*(shift a₂)^2
def shortC (a₂ a₄ : F) := 2*(shift a₂)^3-a₄*shift a₂

private theorem transform {L : Type} [Field L] [CharZero L] [Algebra F L] (Δ : Derivation F L L)
    (a₂ a₄:F) (x y:L) (dx:Δ x=2*y) (dy:Δ y=3*x^2+algebraMap F L (shortB a₂ a₄)) :
    let X := x-algebraMap F L (shift a₂)
    let Y := y-X/2
    Δ X=2*Y+X ∧ Δ Y=3*X^2+2*algebraMap F L a₂*X+algebraMap F L a₄-Y := by
  dsimp only
  have dX : Δ (x-algebraMap F L (shift a₂))=2*y := by rw [map_sub,Δ.map_algebraMap,sub_zero,dx]
  have d2 : Δ (2:L)=0 := Δ.map_natCast 2
  have e : 3*algebraMap F L (shift a₂)=algebraMap F L a₂+1/4 := by simp only [shift,map_div₀,map_add,map_one,map_ofNat];ring
  refine ⟨by rw [dX];ring,?_⟩
  rw [map_sub,Δ.leibniz_div,d2,dX,dy]
  simp only [smul_eq_mul,mul_zero,sub_zero,shortB,map_sub,map_mul,map_pow,map_ofNat]
  linear_combination 2*(x-algebraMap F L (shift a₂))*e

/-- Complete the square and translate the abscissa. The invariant differential
on this chart is dX/(2Y+X), since x=X+shift and 2y=2Y+X. -/
theorem archive_threshold (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v) (v2 : v 2<1)
    (a₂ a₄ : F) (i₂ : v a₂≤1) (i₄ : v a₄≤1) (a : F) (m : ℕ) :
    let x := chartX F
    let y := chartY (shortB a₂ a₄) (shortC a₂ a₄)
    (MilnorWood.IsIntegralForm m (ring x y)
      (algebraMap F F⸨X⸩ a*differential x y^m) v ↔ v a≤1) ∧
    (SmoothCurve.IsLogarithmic ((algebraMap F (field x y) a) •
      SmoothCurve.power F m (omega x y)) v ↔ v a≤1) := by
  let : CharZero F⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=F)).injective
  let B := shortB a₂ a₄
  let C := shortC a₂ a₄
  let x := chartX F
  let y := chartY B C
  obtain ⟨eq,yn,xn⟩ := laurent_model B C
  let f := differential x y
  let δ := scaleD f⁻¹ (seriesD F)
  obtain ⟨fn,dx,dy⟩ := normalized B C x y eq yn xn
  let i := algebraMap F F⸨X⸩
  let X₀ := x-i (shift a₂)
  let Y₀ := y-X₀/2
  have shift₀ : 3*i (shift a₂)=i a₂+1/4 := by simp only [shift,map_div₀,map_add,map_one,map_ofNat];ring
  have curve : Y₀^2+X₀*Y₀=X₀^3+i a₂*X₀^2+i a₄*X₀ := by
    change y^2=x^3+i B*x+i C at eq
    simp only [B,C,shortB,shortC,map_sub,map_mul,map_pow,map_ofNat] at eq
    dsimp only [Y₀,X₀]
    linear_combination eq+(x-i (shift a₂))^2*shift₀
  have trans : Transcendental F X₀ := by
    have hx := transcendental_of_deriv (algebraD δ) (u:=x) (dx.trans_ne (mul_ne_zero (by norm_num) yn))
    intro h
    exact hx ((show X₀+i (shift a₂)=x by dsimp [X₀];ring) ▸ h.add (isAlgebraic_algebraMap _))
  have ny : Y₀≠0 := by
    intro zero
    let P := Polynomial.X^3+Polynomial.C a₂*Polynomial.X^2+Polynomial.C a₄*Polynomial.X
    have deg : P.natDegree=3 := by dsimp [P];compute_degree!
    apply polynomial_ne trans (p:=P) (by intro e;rw [e,Polynomial.natDegree_zero] at deg;omega)
    simp only [P,map_add,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
    rw [zero] at curve
    linear_combination -curve
  obtain ⟨Xd,Yd⟩ := transform (algebraD δ) a₂ a₄ x y dx dy
  let S := field x y
  let T := field X₀ Y₀
  have sub {K : IntermediateField F F⸨X⸩} {x' y' : F⸨X⸩} (hx:x'∈K) (hy:y'∈K) :
      field x' y'≤K := IntermediateField.adjoin_le_iff.mpr (by
        intro u hu;rcases Set.mem_insert_iff.mp hu with h|h
        · exact h ▸ hx
        exact (Set.mem_singleton_iff.mp h) ▸ hy)
  have mx : x∈S := IntermediateField.subset_adjoin _ _ (by simp)
  have my : y∈S := IntermediateField.subset_adjoin _ _ (by simp)
  have mX : X₀∈T := IntermediateField.subset_adjoin _ _ (by simp)
  have mY : Y₀∈T := IntermediateField.subset_adjoin _ _ (by simp)
  have Xs : X₀∈S := S.sub_mem mx (S.algebraMap_mem _)
  have eqF : T=S := le_antisymm (sub Xs (S.sub_mem my (S.div_mem Xs (natCast_mem S 2))))
    (sub ((show x=X₀+i (shift a₂) by dsimp [X₀];ring) ▸ T.add_mem mX (T.algebraMap_mem _))
      ((show y=Y₀+X₀/2 by dsimp [Y₀];ring) ▸ T.add_mem mY (T.div_mem mX (natCast_mem T 2))))
  have scalar := scalar_iff v na v2 (algebraD δ) a₂ a₄ X₀ Y₀ trans ny i₂ i₄ curve Xd Yd a m
  have I : MilnorWood.IsIntegralForm m (ring x y) (i a*f^m) v ↔ v a≤1 := by
    constructor
    · intro test
      apply scalar.mp;intro O base
      obtain ⟨u,hu,le⟩ := test O base
      have mu : u∈S.toSubfield := (field_eq x y).symm ▸ hu
      refine ⟨u,(show u∈T by rw [eqF];exact mu),?_⟩
      have E : LaurentSeries.derivative F u/u=δ u/u*f := by change seriesD F u/u=(f⁻¹*seriesD F u)/u*f;field_simp [show f≠0 from fn]
      rw [E,map_mul,map_mul,map_pow,mul_pow] at le
      exact (mul_le_mul_iff_left₀ (pow_pos (O.valuation.pos_iff.mpr fn) m)).mp le
    · intro ha;apply Native.witness v x y m a fn
      intro O base;obtain ⟨u,hu,le⟩ := scalar.mpr ha O base
      exact ⟨u,(show u∈S by rw [←eqF];exact hu),le⟩
  exact ⟨I,⟨fun h => I.1 (Native.integral_of_logarithmic x y m a v h),
    fun h => Native.logarithmic_of_integral B C x y eq yn xn m a v (I.2 h)⟩⟩
end Wave17.M94.Frey
end
end

/-! ## Tate models and the degree-two map -/

section
set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section
namespace Wave17.M94.Models
open WeierstrassCurve SzpiroConjectureSharp.Corollaries.ConductorCount
abbrev Z₂ := ℤ_[2]
abbrev Q₂ := ℚ_[2]
def star : WeierstrassCurve Z₂ := ⟨0,0,0,2,2⟩
def target : WeierstrassCurve Z₂ := ⟨0,0,0,4,0⟩
def translated : WeierstrassCurve Z₂ := ⟨0,6,8,16,0⟩
def control : WeierstrassCurve Z₂ := ⟨2,2,0,4,2⟩

private theorem odd_not_even (a : ℤ) (odd : (a : ZMod 2) ≠ 0) : ¬ (2:Z₂) ∣ (a:Z₂) := by
  rintro ⟨b,h⟩
  have e := congrArg (PadicInt.toZMod (p:=2)) h
  simp only [map_intCast,map_mul,map_ofNat,show (2:ZMod 2)=0 by decide,zero_mul] at e
  exact odd e

private theorem exact_order (n : ℕ) (a : ℤ) (odd : (a:ZMod 2)≠0) :
    ((2:Z₂)^n*(a:Z₂)).valuation=n := by
  have hn := odd_not_even a odd
  have anz : (a:Z₂)≠0 := by rintro h;exact hn (h ▸ dvd_zero _)
  have h : (a:Z₂).valuation=0 := by
    by_contra! h
    have mem := (PadicInt.mem_span_pow_iff_le_valuation (a:Z₂) anz 1).2 (by omega)
    exact hn (by simpa [Ideal.mem_span_singleton] using mem)
  rw [show (2:Z₂)=((2:ℕ):Z₂) from rfl,PadicInt.valuation_p_pow_mul n _ anz,h,add_zero]

private theorem next_nondvd (n : ℕ) (a : ℤ) (odd : (a:ZMod 2)≠0) :
    ¬ (2:Z₂)^(n+1) ∣ (2:Z₂)^n*(a:Z₂) := by
  rintro ⟨b,h⟩
  rw [pow_succ,mul_assoc] at h
  exact odd_not_even a odd ⟨b,mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h⟩

theorem star_tate : IsTateForm star .typeII ∧ star.Δ=(-2240:Z₂) ∧
    star.Δ.valuation=6 ∧ 6 ∈ oggValues (star.baseChange Q₂) := by
  have t : IsTateForm star .typeII := by
    refine ⟨⟨dvd_zero _,dvd_refl _,dvd_refl _,?_⟩,?_⟩
    · norm_num [star,b₂]
    · simpa [star] using next_nondvd 1 1 (by decide)
  have d : star.Δ=-2240 := by norm_num [star,Δ,b₂,b₄,b₆,b₈]
  have vd : star.Δ.valuation=6 := by
    rw [d,show (-2240:Z₂)=2^6*(-35:ℤ) by norm_num]
    exact exact_order 6 (-35) (by decide)
  exact ⟨t,d,vd,star,.typeII,⟨1,one_smul ..⟩,t,by simp [KodairaSymbol.componentCount,vd]⟩

theorem target_tate : IsTateForm translated (.typeIStar 3) ∧
    target.Δ=(-4096:Z₂) ∧ target.Δ.valuation=12 ∧ 5 ∈ oggValues (target.baseChange Q₂) := by
  have t : IsTateForm translated (.typeIStar 3) := by
    refine ⟨⟨⟨dvd_zero _,⟨3,by norm_num [translated]⟩,⟨1,by norm_num [translated]⟩,
      ⟨1,by norm_num [translated]⟩,dvd_zero _⟩,?_⟩,?_⟩
    · convert next_nondvd 1 3 (by decide) using 1; norm_num [translated]
    · change if Odd 3 then _ else _
      rw [ite_eq_left (by decide : Odd 3)]
      convert next_nondvd 6 1 (by decide) using 1; norm_num [translated,b₆]
  have d : target.Δ=-4096 := by norm_num [target,Δ,b₂,b₄,b₆,b₈]
  have vd : target.Δ.valuation=12 := by
    rw [d,show (-4096:Z₂)=2^12*(-1:ℤ) by norm_num]
    exact exact_order 12 (-1) (by decide)
  let change : VariableChange Z₂ := ⟨1,2,0,4⟩
  have tr : change • target=translated := by ext <;> norm_num [change,target,translated,variableChange_def]
  refine ⟨t,d,vd,translated,.typeIStar 3,⟨change.baseChange Q₂,?_⟩,t,?_⟩
  · rw [←tr];exact map_variableChange target change (algebraMap Z₂ Q₂)
  · rw [←tr,variableChange_Δ];simpa [change,KodairaSymbol.componentCount] using vd

theorem control_tate : IsTateForm control .typeII ∧ control.Δ.valuation=6 := by
  constructor
  · refine ⟨⟨dvd_zero _,⟨2,by norm_num [control]⟩,dvd_refl _,⟨6,by norm_num [control,b₂]⟩⟩,?_⟩
    simpa [control] using next_nondvd 1 1 (by decide)
  · rw [show control.Δ=2^6*(-1:ℤ) by norm_num [control,Δ,b₂,b₄,b₆,b₈]]
    exact exact_order 6 (-1) (by decide)

theorem excesses : (7/8:ℚ)-5/6=1/24 ∧ (7/8:ℚ)-6/12=3/8 ∧
    (5/4:ℚ)-12/12=1/4 ∧ (3/8:ℚ)≠1/4 := by norm_num

end Wave17.M94.Models
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Wave17.M94.Models
open WeierstrassCurve SzpiroConjectureSharp.Corollaries.ConductorCount
open Wave16.M93.Stratum (short short_invariants short_normal_form)
private theorem dvd_val (x : Z₂) (nx : x≠0) (n : ℕ) :
    (2:Z₂)^n∣x ↔ n≤x.valuation :=
  Ideal.mem_span_singleton.symm.trans (PadicInt.mem_span_pow_iff_le_valuation x nx n)

private theorem pow_res (n : ℕ) (x : Z₂) : (2:Z₂)^n∣x ↔ PadicInt.toZModPow n x=0 := by
  change (((2:ℕ):Z₂)^n∣x) ↔ _
  rw [←Ideal.mem_span_singleton,←PadicInt.ker_toZModPow,RingHom.mem_ker]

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


private theorem odd_residue (a : ℤ) (odd : (a : ZMod 2) ≠ 0) : ¬ (2:Z₂) ∣ (a:Z₂) := by
  rintro ⟨b,h⟩
  have e := congrArg (PadicInt.toZMod (p:=2)) h
  simp only [map_intCast,map_mul,map_ofNat,show (2:ZMod 2)=0 by decide,zero_mul] at e
  exact odd e

private theorem concrete_order (n : ℕ) (a : ℤ) (odd : (a:ZMod 2)≠0) :
    ((2:Z₂)^n*(a:Z₂)).valuation=n := by
  have hn := odd_residue a odd
  have anz : (a:Z₂)≠0 := by rintro h;exact hn (h ▸ dvd_zero _)
  have h : (a:Z₂).valuation=0 := by
    by_contra! h
    have mem := (PadicInt.mem_span_pow_iff_le_valuation (a:Z₂) anz 1).2 (by omega)
    exact hn (by simpa [Ideal.mem_span_singleton] using mem)
  rw [show (2:Z₂)=((2:ℕ):Z₂) from rfl,PadicInt.valuation_p_pow_mul n _ anz,h,add_zero]


private theorem orbit (E W:WeierstrassCurve Z₂) (dn:E.Δ≠0) (cn:E.c₄≠0) (model:IsModelOf W (E.baseChange Q₂)) :
    ∃ a:Q₂, a≠0 ∧ W.Δ≠0 ∧ W.c₄≠0 ∧ (W.c₄:Q₂)=a^4*(E.c₄:Q₂) ∧
      (W.Δ.valuation:ℤ)=E.Δ.valuation+12*a.valuation ∧ (W.c₄.valuation:ℤ)=E.c₄.valuation+4*a.valuation := by
  obtain ⟨A,eq⟩:=model
  let a:Q₂:=(A.u:Q₂)⁻¹
  have an:a≠0:=inv_ne_zero A.u.ne_zero
  have ed:(W.Δ:Q₂)=a^12*(E.Δ:Q₂):=by have h:=(congrArg WeierstrassCurve.Δ eq).symm;simp only [baseChange,map_Δ,variableChange_Δ,Units.val_inv_eq_inv_val] at h;exact h
  have ec:(W.c₄:Q₂)=a^4*(E.c₄:Q₂):=by have h:=(congrArg WeierstrassCurve.c₄ eq).symm;simp only [baseChange,map_c₄,variableChange_c₄,Units.val_inv_eq_inv_val] at h;exact h
  have wd:=PadicInt.coe_ne_zero.mp (ed.trans_ne (mul_ne_zero (pow_ne_zero _ an) (PadicInt.coe_ne_zero.mpr dn)))
  have wc:=PadicInt.coe_ne_zero.mp (ec.trans_ne (mul_ne_zero (pow_ne_zero _ an) (PadicInt.coe_ne_zero.mpr cn)))
  have D:=congrArg Padic.valuation ed;have C:=congrArg Padic.valuation ec
  rw [Padic.valuation_mul (pow_ne_zero _ an) (PadicInt.coe_ne_zero.mpr dn),Padic.valuation_pow,PadicInt.valuation_coe,PadicInt.valuation_coe] at D
  rw [Padic.valuation_mul (pow_ne_zero _ an) (PadicInt.coe_ne_zero.mpr cn),Padic.valuation_pow,PadicInt.valuation_coe,PadicInt.valuation_coe] at C
  exact ⟨a,an,wd,wc,ec,by omega,by omega⟩

private theorem large_star {W:WeierstrassCurve Z₂} {n:ℕ} (h:HasStarOrders W n) (big:4≤n) : ¬(2:Z₂)^7∣W.c₄ ∧ W.c₆≠0 := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,h3,h4,h6⟩:=h.1
  obtain ⟨c,hc⟩: (2:Z₂)^4∣W.a₃ := (pow_dvd_pow _ (by omega : 4≤(n+4)/2)).trans h3
  obtain ⟨d,hd⟩: (2:Z₂)^4∣W.a₄ := (pow_dvd_pow _ (by omega : 4≤(n+5)/2)).trans h4
  obtain ⟨e,he⟩: (2:Z₂)^7∣W.a₆ := (pow_dvd_pow _ (by omega : 7≤n+3)).trans h6
  let u:=a^2+2*b;let v:=a*c+d;let z:=c^2+2*e
  have b2:W.b₂=4*u:=by simp [b₂,u,ha,hb];ring
  have b4:W.b₄=32*v:=by simp [b₄,v,ha,hc,hd];ring
  have b6:W.b₆=256*z:=by simp [b₆,z,hc,he];ring
  have no:¬(2:Z₂)∣b:=by rintro ⟨j,ej⟩;apply h.2;exact ⟨j,by rw [hb,ej];ring⟩
  have odd (k:ℕ) : PadicInt.toZModPow (k+1) ((2:Z₂)^k*b)≠0:=by
    intro zero;obtain ⟨j,ej⟩:=(pow_res _ _).2 zero;apply no;refine ⟨j,mul_left_cancel₀ (pow_ne_zero k (by norm_num : (2:Z₂)≠0)) ?_⟩;rw [pow_succ] at ej;linear_combination ej
  constructor
  · rintro ⟨j,ej⟩
    have sub:u^2=8*(j+6*v):=by apply mul_left_cancel₀ (by norm_num : (16:Z₂)≠0);rw [c₄,b2,b4] at ej;linear_combination ej
    let ρ:Z₂→+*ZMod 8:=PadicInt.toZModPow 3;have eq:= congrArg ρ sub
    simp only [u,map_mul,map_pow,map_add,map_ofNat,show (8:ZMod 8)=0 by decide,zero_mul] at eq
    have test : ∀ a b:ZMod 8,(a^2+2*b)^2=0 → 2^2*b=0:=by decide
    apply odd 2;change ρ _=0;simpa only [map_mul,map_pow,map_ofNat] using test (ρ a) (ρ b) eq
  · intro zero
    have sub:u^3=72*u*v-864*z:=by apply mul_left_cancel₀ (by norm_num : (64:Z₂)≠0);rw [c₆,b2,b4,b6] at zero;linear_combination -zero
    let ρ:Z₂→+*ZMod 16:=PadicInt.toZModPow 4;have eq:=congrArg ρ sub
    simp only [u,map_mul,map_pow,map_add,map_sub,map_ofNat,show (864:ZMod 16)=0 by decide,zero_mul,sub_zero] at eq
    have test : ∀ a b v:ZMod 16,(a^2+2*b)^3=72*(a^2+2*b)*v → 2^3*b=0:=by decide
    apply odd 3;change ρ _=0;simpa only [map_mul,map_pow,map_ofNat] using test (ρ a) (ρ b) (ρ v) eq

private theorem c4_gap (W:WeierstrassCurve Z₂) (nz:W.c₄≠0) : W.c₄.valuation≠2 := by
  intro v;obtain ⟨u,hu⟩:=(dvd_val _ nz 2).2 v.ge
  let ρ:Z₂→+*ZMod 8:=PadicInt.toZModPow 3;have eq:=congrArg ρ hu
  simp only [c₄,b₂,b₄,map_sub,map_add,map_mul,map_pow,map_ofNat] at eq
  have test:∀ a b u:ZMod 8,(a^2+4*b)^2=2^2*u → 2^2*u=0:=by decide
  have e:ρ W.c₄=0:=by rw [hu,map_mul,map_pow,map_ofNat];apply test (ρ W.a₁) (ρ W.a₂);simpa only [show (24:ZMod 8)=0 by decide,zero_mul,sub_zero] using eq
  have :=(dvd_val _ nz 3).1 ((pow_res _ _).2 e);omega

private theorem ii_star_gap {W:WeierstrassCurve Z₂} (f:IsTateForm W .typeIIStar) (nz:W.c₄≠0) : W.c₄.valuation≠6 := by
  rintro v;obtain ⟨a,ha⟩:=f.1.1;obtain ⟨b,hb⟩:=f.1.2.1;obtain ⟨c,hc⟩:=f.1.2.2.1;obtain ⟨d,hd⟩:=f.1.2.2.2.1
  obtain ⟨u,hu⟩:=(dvd_val _ nz 6).2 v.ge
  have eq:(a^2+4*b)^2-24*(a*c+2*d)=4*u:=by apply mul_left_cancel₀ (by norm_num : (16:Z₂)≠0);simp only [c₄,b₂,b₄,ha,hb,hc,hd] at hu;linear_combination hu
  let ρ:Z₂→+*ZMod 8:=PadicInt.toZModPow 3;have red:=congrArg ρ eq
  simp only [map_sub,map_mul,map_add,map_pow,map_ofNat,show (24:ZMod 8)=0 by decide,zero_mul,sub_zero] at red
  have test:∀ a b u:ZMod 8,(a^2+4*b)^2=4*u → 4*u=0:=by decide
  obtain ⟨j,hj⟩:=(pow_res 3 (4*u)).2 (by change ρ _=0;simpa only [map_mul,map_ofNat] using test (ρ a) (ρ b) (ρ u) red)
  have even:u=2*j:=mul_left_cancel₀ (by norm_num : (4:Z₂)≠0) (by linear_combination hj)
  have :=(dvd_val _ nz 7).1 ⟨j,by rw [hu,even];ring⟩;omega

private theorem short_conductor (B C:Z₂) (choices : B=1 ∨ B= -3 ∨ B=2)
    (vD:(short B C).Δ.valuation=6) (vC:4≤(short B C).c₄.valuation) (mem:6∈oggValues ((short B C).baseChange Q₂)) :
    conductorExponent ((short B C).baseChange Q₂)=6 := by
  apply le_antisymm (Nat.sInf_le mem) (le_csInf ⟨6,mem⟩ ?_)
  rintro f ⟨W,t,model,form,eq⟩
  have nd:(short B C).Δ≠0:=by intro z;rw [z,PadicInt.valuation_zero] at vD;contradiction
  have nc:(short B C).c₄≠0:=by intro z;rw [z,PadicInt.valuation_zero] at vC;omega
  obtain ⟨a,an,wd,wc,c4,vd,vc⟩:=orbit _ _ nd nc model;rw [vD] at vd
  have pos:0≤a.valuation:=by omega
  have big (h:(2:Z₂)^7∣W.Δ):18≤W.Δ.valuation:=by have :=(dvd_val _ wd 7).1 h;omega
  cases t with
  | typeI n =>
    obtain ⟨_,_,rfl|bad⟩:=form
    · simp [KodairaSymbol.componentCount] at eq;omega
    · exact False.elim (bad (by simpa using (dvd_val _ wc 1).2 (by omega)))
  | typeII => simp [KodairaSymbol.componentCount] at eq;omega
  | typeIII =>
    simp [KodairaSymbol.componentCount] at eq
    by_contra! bad;have six:W.Δ.valuation=6:=by omega
    obtain ⟨b,c,T,u,tr,⟨d,ed⟩,_⟩:=short_normal_form W form six
    have cv:W.c₄= -48*b:=by have h:=congrArg WeierstrassCurve.c₄ tr;rw [variableChange_c₄,u] at h;simpa only [inv_one,Units.val_one,one_pow,one_mul,(short_invariants b c).2] using h
    let j:Z₂:=⟨a,by rw [Padic.norm_eq_zpow_neg_valuation an];exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)⟩
    have eb:b=j^4*B:=by apply Subtype.ext;rw [cv,(short_invariants B C).2] at c4;push_cast at c4 ⊢;change (b:Q₂)=a^4*(B:Q₂);change -(48:Q₂)*b=a^4*(-48*B) at c4;linear_combination -c4/48
    let ρ:Z₂→+*ZMod 4:=PadicInt.toZModPow 2;have E:=congrArg ρ ed
    rw [eb] at E;rcases choices with rfl|rfl|rfl <;> simp only [map_mul,map_pow,map_sub,map_neg,map_one,map_ofNat,show (4:ZMod 4)=0 by decide,zero_mul] at E <;> revert E <;> generalize ρ j=q <;> revert q <;> decide
  | typeIV => exact False.elim (exclude_IV form ((dvd_val _ wd 5).2 (by omega)))
  | typeIStar n =>
    cases n with
    | zero => have :=big (weak_star form.1 (by decide) (by decide) (by decide) (by decide) (by decide));simp [KodairaSymbol.componentCount] at eq;omega
    | succ n =>
      have hi:=big (weak_star form.1.1 (by decide) (by decide) (by omega) (by omega) (by omega))
      by_cases h:4≤n+1
      · exact False.elim ((large_star form.1 h).1 ((dvd_val _ wc 7).2 (by omega)))
      · simp [KodairaSymbol.componentCount] at eq;omega
  | typeIVStar | typeIIIStar | typeIIStar => have :=big (weak_star form.1 (by decide) (by decide) (by decide) (by decide) (by decide));simp [KodairaSymbol.componentCount] at eq;omega

theorem target_conductor : conductorExponent (target.baseChange Q₂)=5 ∧ conductorExponent (target.baseChange Q₂)-2=3 := by
  suffices h:conductorExponent (target.baseChange Q₂)=5 from ⟨h,by omega⟩
  apply le_antisymm (Nat.sInf_le target_tate.2.2.2) (le_csInf ⟨5,target_tate.2.2.2⟩ ?_)
  rintro f ⟨W,t,model,form,eq⟩
  have nd:target.Δ≠0:=target_tate.2.1.trans_ne (by norm_num)
  have cc:target.c₄=2^6*(-3):=by norm_num [target,c₄,b₂,b₄]
  have nc:target.c₄≠0:=cc.trans_ne (by norm_num)
  have vC:target.c₄.valuation=6:=by rw [cc];exact concrete_order 6 (-3) (by decide)
  obtain ⟨a,an,wd,wc,_,vd,vc⟩:=orbit _ _ nd nc model;rw [target_tate.2.2.1] at vd;rw [vC] at vc
  have gap:=c4_gap W wc
  have pos:0≤a.valuation:=by omega
  have zero:W.c₆=0:=by obtain ⟨A,e⟩:=model;have h:=(congrArg WeierstrassCurve.c₆ e).symm;simp only [baseChange,map_c₆,variableChange_c₆,show target.c₆=0 by norm_num [target,c₆,b₂,b₄,b₆],map_zero,mul_zero] at h;exact PadicInt.coe_eq_zero.mp h
  cases t with
  | typeI n =>
    obtain ⟨_,_,rfl|bad⟩:=form
    · simp [KodairaSymbol.componentCount] at eq;omega
    · exact False.elim (bad (by simpa using (dvd_val _ wc 1).2 (by omega)))
  | typeIStar n => cases n with
    | zero => simp [KodairaSymbol.componentCount] at eq;omega
    | succ n =>
      by_cases h:4≤n+1
      · exact False.elim ((large_star form.1 h).2 zero)
      · simp [KodairaSymbol.componentCount] at eq;omega
  | typeIIStar => have :=ii_star_gap form wc;simp [KodairaSymbol.componentCount] at eq;omega
  | typeII | typeIII | typeIV | typeIVStar | typeIIIStar => simp [KodairaSymbol.componentCount] at eq;omega

theorem star_conductor : conductorExponent (star.baseChange Q₂)=6 ∧ conductorExponent (star.baseChange Q₂)-2=4 := by
  suffices h:conductorExponent (star.baseChange Q₂)=6 from ⟨h,by omega⟩
  apply short_conductor 2 2 (by simp) star_tate.2.2.1 _ star_tate.2.2.2
  have v:(short (2:Z₂) 2).c₄.valuation=5:=by rw [(short_invariants ..).2,show (-48:Z₂)*2=2^5*(-3:ℤ) by norm_num];exact concrete_order 5 (-3) (by decide)
  omega

theorem control_symbol (B C:Z₂) (model:(B=1 ∧ C=0) ∨ (B= -3 ∧ C=4)) :
    let A:VariableChange Z₂:=⟨1,1,0,0⟩
    IsTateForm (A • short B C) .typeII := by
  let E:=short B C;let A:VariableChange Z₂:=⟨1,1,0,0⟩;let W:=A • E
  have ts:IsTateForm W .typeII:=by
    have body:W.a₃=0 ∧ W.a₄=3+B ∧ W.a₆=2 ∧ W.b₂=12:=by rcases model with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [W,A,E,short,variableChange_def,b₂]
    obtain ⟨e3,e4,e6,e2⟩:=body
    change (2∣W.a₃ ∧ 2∣W.a₄ ∧ 2∣W.a₆ ∧ 2∣W.b₂) ∧ ¬(2:Z₂)^2∣W.a₆
    rw [e3,e4,e6,e2];refine ⟨⟨dvd_zero _,?_,dvd_refl _,⟨6,by norm_num⟩⟩,?_⟩
    · rcases model with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact ⟨2,by norm_num⟩;exact ⟨0,by norm_num⟩
    · intro h;have H:=(pow_res 2 2).1 h;exact (by decide : (2:ZMod 4)≠0) (by simpa only [map_ofNat] using H)
  exact ts

theorem control_conductor (B C:Z₂) (model:(B=1 ∧ C=0) ∨ (B= -3 ∧ C=4)) :
    (short B C).Δ.valuation=6 ∧ conductorExponent ((short B C).baseChange Q₂)=6 ∧ conductorExponent ((short B C).baseChange Q₂)-2=4 := by
  let E:=short B C;let A:VariableChange Z₂:=⟨1,1,0,0⟩;let W:=A • E
  have vd:E.Δ.valuation=6:=by
    rcases model with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [show E.Δ=2^6*(-1:ℤ) by norm_num [E,(short_invariants ..).1,(short_invariants ..).2]];exact concrete_order 6 (-1) (by decide)
    · rw [show E.Δ=2^6*(-81:ℤ) by norm_num [E,(short_invariants ..).1,(short_invariants ..).2]];exact concrete_order 6 (-81) (by decide)
  have vc:4≤E.c₄.valuation:=by
    rcases model with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [show E.c₄=2^4*(-3:ℤ) by norm_num [E,(short_invariants ..).1,(short_invariants ..).2],concrete_order 4 (-3) (by decide)]
    · rw [show E.c₄=2^4*(9:ℤ) by norm_num [E,(short_invariants ..).1,(short_invariants ..).2],concrete_order 4 9 (by decide)]
  have ts:IsTateForm W .typeII:=control_symbol B C model
  have ogg:6∈oggValues (E.baseChange Q₂):=by
    refine ⟨W,.typeII,⟨A.baseChange Q₂,map_variableChange E A (algebraMap Z₂ Q₂)⟩,ts,?_⟩
    simp [W,variableChange_Δ,A,vd,KodairaSymbol.componentCount]
  have ch:B=1 ∨ B= -3 ∨ B=2:=by rcases model with h|h;exact Or.inl h.1;exact Or.inr (Or.inl h.1)
  have h:=short_conductor B C ch vd vc ogg
  exact ⟨vd,h,by omega⟩
theorem minimal_models :
    (∀ W:WeierstrassCurve Z₂,IsModelOf W (star.baseChange Q₂) → 6≤W.Δ.valuation) ∧
    (∀ W:WeierstrassCurve Z₂,IsModelOf W (target.baseChange Q₂) → 12≤W.Δ.valuation) := by
  constructor
  · intro W hw
    obtain ⟨a,_,_,_,_,vd,_⟩:=orbit star W (star_tate.2.1.trans_ne (by norm_num))
      (show star.c₄≠0 by norm_num [star,c₄,b₂,b₄]) hw
    rw [star_tate.2.2.1] at vd;omega
  · intro W hw
    have cc:target.c₄=2^6*(-3):=by norm_num [target,c₄,b₂,b₄]
    obtain ⟨a,_,_,wc,_,vd,vc⟩:=orbit target W (target_tate.2.1.trans_ne (by norm_num)) (cc.trans_ne (by norm_num)) hw
    have gap:=c4_gap W wc
    have vC:target.c₄.valuation=6:=by rw [cc];exact concrete_order 6 (-3) (by decide)
    rw [target_tate.2.2.1] at vd;rw [vC] at vc;omega

end Wave17.M94.Models
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open scoped LaurentSeries IntermediateField Polynomial
namespace Wave17.M94.Isogeny
open Wave16.M93.Native Wave16.M93.Stratum SharpMordellConjecture.Arithmetic Polynomial

def Xcoord {L : Type*} [Field L] (x : L) := x-1/x
def Ycoord {L : Type*} [Field L] (x y : L) := y*(1+1/x^2)

theorem pullback {F L : Type*} [Field F] [Field L] [CharZero L] [Algebra F L]
    (δ : Derivation F L L) (x y : L) (xn : x≠0) (eq : y^2=x^3-x)
    (dx : δ x=2*y) (dy : δ y=3*x^2-1) :
    (Ycoord x y)^2=(Xcoord x)^3+4*(Xcoord x) ∧
    δ (Xcoord x)=2*Ycoord x y ∧ δ (Ycoord x y)=3*(Xcoord x)^2+4 := by
  have e2 := δ.map_natCast 2
  constructor
  · unfold Xcoord Ycoord;field_simp;linear_combination (x^2+1)^2*eq
  constructor
  · simp [Xcoord,Ycoord,one_div,δ.leibniz_inv,dx,smul_eq_mul];field_simp

  · simp [Xcoord,Ycoord,one_div,δ.leibniz_inv,δ.leibniz_pow,δ.leibniz,dx,dy,smul_eq_mul]
    field_simp
    linear_combination -4*eq

abbrev Series := Q₂⸨X⸩
abbrev x := chartX Q₂
abbrev y := chartY (-1:Q₂) 0
abbrev targetField := field (Xcoord x) (Ycoord x y)

private theorem source_test (m k : ℕ) :
    (MilnorWood.IsIntegralForm m (ring x y) ((2:Series)^k*differential x y^m) (NormedField.toAbsoluteValue Q₂) ↔ 7*m≤8*k) ∧
    (logTest x y m (2^k) (NormedField.toAbsoluteValue Q₂) ↔ 7*m≤8*k) := by
  obtain ⟨curve,yn,xn⟩ := laurent_model (-1:Q₂) 0
  apply universal_threshold (RingHom.id Q₂) _ (fun _ => rfl) (-1) 0 (-1) 0 (by simp) (by simp) ⟨-1,by norm_num⟩ (dvd_zero _) _ _ curve yn xn

theorem source_threshold (m k : ℕ) :
    (MilnorWood.IsIntegralForm m (ring x y) ((2:Series)^k*differential x y^m) (NormedField.toAbsoluteValue Q₂) ↔ 7*m≤8*k) ∧
    (logTest x y m (2^k) (NormedField.toAbsoluteValue Q₂) ↔ 7*m≤8*k) := by exact source_test m k

private theorem generic :
    let δ := scaleD (differential x y)⁻¹ (seriesD Q₂)
    let X := Xcoord x
    let Y := Ycoord x y
    x≠0 ∧ 1+1/x^2≠0 ∧ Transcendental Q₂ X ∧ Y^2=X^3+4*X ∧ δ X=2*Y ∧ δ Y=3*X^2+4 := by
  let : CharZero Series := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=Q₂)).injective
  obtain ⟨eq,yn,der⟩ := laurent_model (-1:Q₂) 0
  obtain ⟨_,dx,dy⟩ := normalized (-1:Q₂) 0 x y eq yn der
  let δ := scaleD (differential x y)⁻¹ (seriesD Q₂)
  have tx := transcendental_of_deriv (algebraD δ) (u:=x) (dx.trans_ne (mul_ne_zero (by norm_num) yn))
  have xn : x≠0 := by rintro h;exact tx (h ▸ isAlgebraic_zero)
  have k : 1+1/x^2≠0 := by
    intro h
    have E := polynomial_ne tx (p:=Polynomial.X^2+1) (by intro h;have v:=congrArg (Polynomial.eval 1) h;norm_num at v)
    apply E
    simp only [map_add,map_pow,aeval_X,map_one]
    field_simp at h;linear_combination h
  have eq' : y^2=x^3-x := by simpa [sub_eq_add_neg] using eq
  have dy₀ : δ y=3*x^2-1 := by simpa only [sub_eq_add_neg,map_neg,map_one] using dy
  obtain ⟨e,dx',dy'⟩ := pullback (F:=Q₂) (algebraD δ) x y xn eq' dx dy₀
  exact ⟨xn,k,transcendental_of_deriv (algebraD δ) (dx'.trans_ne (mul_ne_zero (by norm_num) (mul_ne_zero yn k))),e,dx',dy'⟩

/-- Restricting the available logarithmic witnesses to the isogeny's image
changes the degree-one native test. This also proves the inclusion is proper. -/
theorem proper_image : ¬ field x y ≤ targetField := by
  let : CharZero Series := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=Q₂)).injective
  let δ := scaleD (differential x y)⁻¹ (seriesD Q₂)
  let v := NormedField.toAbsoluteValue Q₂
  obtain ⟨_,_,tr,cr,dx,dy⟩ := generic
  have v2 : v 2=2⁻¹ := Padic.norm_p
  have grid (a:Q₂) (an:a≠0) : ∃ n:ℤ,v a=(v 2)^n := by
    refine ⟨a.valuation,?_⟩
    change ‖a‖=‖(2:Q₂)‖^a.valuation
    rw [Padic.norm_eq_zpow_neg_valuation an,show ‖(2:Q₂)‖=2⁻¹ from Padic.norm_p,inv_zpow'];norm_num [zpow_neg]
  obtain ⟨O,g,gp,gl,vTwo,_,base,lower⟩ := Target.divisor v v2 (fun a b => Padic.nonarchimedean a b) grid
    (algebraD δ) (Xcoord x) (Ycoord x y) tr (by simpa using cr) dx dy
  let w := O.valuation.comap (algebraMap Series (AlgebraicClosure Series))
  intro incl
  obtain ⟨_,yn,der⟩ := laurent_model (-1:Q₂) 0
  have fn : differential x y≠0 := div_ne_zero der (mul_ne_zero (by norm_num) yn)
  have reject := Native.reject x y 1 (2:Series) v w base fn (g^5) (fun f hf => lower f (incl hf))
    (by rw [pow_one,vTwo];exact pow_right_strictAnti₀ gp gl (by decide))
  apply reject
  simpa using (source_threshold 1 1).1.2 (by decide)

theorem degree_two :
    let S := targetField
    let E := (S⟮x⟯).toSubfield
    E=(field x y).toSubfield ∧ Module.finrank S S⟮x⟯=2 := by
  let S := targetField
  let E := (S⟮x⟯).toSubfield
  obtain ⟨xn,k,_,_,_,_⟩ := generic
  have mX : Xcoord x∈S := IntermediateField.subset_adjoin _ _ (by simp)
  have mY : Ycoord x y∈S := IntermediateField.subset_adjoin _ _ (by simp)
  have inc (a:Series) (h:a∈S) : a∈E := (S⟮x⟯).algebraMap_mem ⟨a,h⟩
  have mx : x∈E := IntermediateField.mem_adjoin_simple_self S x
  have recover : y=Ycoord x y/(1+1/x^2) := by unfold Ycoord;rw [mul_div_cancel_right₀ _ k]
  have my : y∈E := recover ▸ E.div_mem (inc _ mY) (E.add_mem E.one_mem (E.div_mem E.one_mem (E.pow_mem mx 2)))
  let M : IntermediateField Q₂ Series := {E with algebraMap_mem' a := inc _ (S.algebraMap_mem a)}
  let T := field x y
  have subset {K : IntermediateField Q₂ Series} {a b : Series} (ha:a∈K) (hb:b∈K) :
      field a b ≤ K := IntermediateField.adjoin_le_iff.mpr (by
        intro v h;rcases Set.mem_insert_iff.mp h with h|h
        · exact h ▸ ha
        exact (Set.mem_singleton_iff.mp h) ▸ hb)
  have tsub := subset (K:=M) mx my
  have tx : x∈T := IntermediateField.subset_adjoin _ _ (by simp)
  have ty : y∈T := IntermediateField.subset_adjoin _ _ (by simp)
  have sub : S≤T := subset (T.sub_mem tx (T.div_mem T.one_mem tx)) (T.mul_mem ty (T.add_mem T.one_mem (T.div_mem T.one_mem (T.pow_mem tx 2))))
  let N : IntermediateField S Series := {T.toSubfield with algebraMap_mem' a := sub a.property}
  have esub : S⟮x⟯≤N := IntermediateField.adjoin_simple_le_iff.mpr tx
  have fieldEq : E=T.toSubfield := le_antisymm esub tsub
  let P : S[X] := Polynomial.X^2-C (⟨Xcoord x,mX⟩:S)*Polynomial.X-1
  have mon : P.Monic := by dsimp [P];monicity!
  have deg : P.natDegree=2 := by dsimp [P];compute_degree!
  have rel : aeval x P=0 := by
    simp only [P,map_sub,map_pow,aeval_X,map_mul,aeval_C,map_one]
    change x^2-(x-1/x)*x-1=0;field_simp;ring
  have alg : IsIntegral S x := ⟨P,mon,rel⟩
  have le := minpoly.min S x mon rel
  have le' := natDegree_le_natDegree le
  rw [deg,←IntermediateField.adjoin.finrank alg] at le'
  have ne : Module.finrank S S⟮x⟯≠1 := by
    intro one
    have bot := IntermediateField.finrank_adjoin_eq_one_iff.mp one
    have xx : x∈(⊥:IntermediateField S Series) := bot (Set.mem_singleton x)
    obtain ⟨a,ea⟩ := (IntermediateField.mem_bot.mp xx)
    have mxS : x∈S := ea ▸ a.property
    have myS : y∈S := recover ▸ S.div_mem mY (S.add_mem S.one_mem (S.div_mem S.one_mem (S.pow_mem mxS 2)))
    exact proper_image (subset mxS myS)
  have pos := (minpoly.natDegree_pos alg)
  rw [←IntermediateField.adjoin.finrank alg] at pos
  refine ⟨fieldEq,?_⟩
  change Module.finrank S S⟮x⟯=2
  omega
end Wave17.M94.Isogeny
end
end

/-! ## The surface logarithmic wedge and its lattice -/

section
set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section
namespace Wave17.M94.Surface
open LangSilvermanConjecture.Arithmetic.AbelianHeights KaehlerDifferential
open scoped TensorProduct
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def jac (A B : Derivation k K K) (f g : K) := A f * B g - B f * A g
def coeff (A B : Derivation k K K) (u : Fin 2 → Kˣ) : K :=
  jac A B (u 0) (u 1) / ((u 0 : K)*(u 1 : K))

theorem wedge (A B : Derivation k K K) (ω₁ ω₂ : Ω[K⁄k])
    (frame : ∀ f, D k K f = A f • ω₁ + B f • ω₂) (u : Fin 2 → Kˣ) :
    exteriorPower.ιMulti K 2 (fun i => ((u i:K)⁻¹) • D k K (u i)) =
      coeff A B u • exteriorPower.ιMulti K 2 ![ω₁,ω₂] := by
  let T := exteriorPower.ιMulti K 2 (M:=Ω[K⁄k])
  let f := (u 0:K)
  let g := (u 1:K)
  have e : (fun i => (u i:K)⁻¹ • D k K (u i)) = ![f⁻¹ • D k K f,g⁻¹ • D k K g] := by
    funext i;fin_cases i <;> rfl
  have diag (v : Ω[K⁄k]) : T ![v,v]=0 := T.map_eq_zero_of_eq _ (i:=0) (j:=1) rfl (by decide)
  have swap : T ![ω₂,ω₁] = -T ![ω₁,ω₂] := by
    have h := T.map_swap ![ω₁,ω₂] (i:=0) (j:=1) (by decide)
    convert h using 1
    congr 1;funext i;fin_cases i <;> rfl
  rw [e,frame,frame,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
  change (T.curryLeft _) ![_] = _
  simp only [map_add,map_smul,AlternatingMap.add_apply,AlternatingMap.smul_apply,
    AlternatingMap.map_vecCons_add,AlternatingMap.map_vecCons_smul,AlternatingMap.curryLeft_apply_apply]
  simp only [diag,swap,smul_zero,zero_add,add_zero,smul_smul,smul_neg]
  change _ = ( (A f*B g-B f*A g)/(f*g)) • T ![ω₁,ω₂]
  module

/-- Literal fixed-ring archive membership equals the existence of one field-unit pair. -/
theorem lattice_iff (O : ValuationSubring K) (A B : Derivation k K K) (ω₁ ω₂ : Ω[K⁄k])
    (frame : ∀ f, D k K f = A f • ω₁ + B f • ω₂)
    (nonzero : exteriorPower.ιMulti K 2 ![ω₁,ω₂]≠0) (a : K) :
    InLogLattice O 1 (a • exteriorPower.ιMulti K 2 ![ω₁,ω₂]) ↔
      ∃ u : Fin 2 → Kˣ, O.valuation a ≤ O.valuation (coeff A B u) := by
  let Ω := exteriorPower.ιMulti K 2 ![ω₁,ω₂]
  constructor
  · rintro ⟨n,b,u,mem,eq⟩
    simp_rw [wedge A B ω₁ ω₂ frame,smul_smul] at eq
    rw [one_smul,←Finset.sum_smul] at eq
    have val : a=∑ i,b i*coeff A B (u i) := (smul_left_injective K nonzero) eq
    by_contra! bad
    have pos := zero_le.trans_lt (bad (fun _ => 1))
    have sumlt (I : Finset (Fin n)) : O.valuation (∑ i∈I,b i*coeff A B (u i)) < O.valuation a := by
      induction I using Finset.induction_on with
      | empty => simpa using pos
      | @insert i I ni ih =>
        rw [Finset.sum_insert ni]
        apply (O.valuation.map_add _ _).trans_lt
        apply max_lt _ ih
        rw [map_mul]
        exact (mul_le_of_le_one_left (by exact zero_le) ((O.valuation_le_one_iff _).2 (mem i))).trans_lt (bad (u i))
    exact (sumlt Finset.univ).ne (congrArg O.valuation val.symm)
  · rintro ⟨u,le⟩
    obtain ⟨b,eq⟩ := (O.valuation_le_iff _ _).1 le
    refine ⟨1,fun _ => b,fun _ => u,fun _ => b.property,?_⟩
    simp [wedge A B ω₁ ω₂ frame,smul_smul,eq]

def order (m : ℕ) := (5*m+3)/4
theorem order_le (m k : ℕ) : order m≤k ↔ 5*m≤4*k := by unfold order;omega

theorem tensor_jump :
    (Ideal.span {(2:ℤ_[2])^order 1} : Ideal ℤ_[2])^2 = Ideal.span {16} ∧
    (Ideal.span {(2:ℤ_[2])^order 2} : Ideal ℤ_[2]) = Ideal.span {8} ∧
    (Ideal.span {(16:ℤ_[2])} : Ideal ℤ_[2]) < Ideal.span {8} := by
  refine ⟨?_,?_,?_⟩
  · rw [Ideal.span_singleton_pow];norm_num [order]
  · norm_num [order]
  · rw [lt_iff_le_and_ne]
    refine ⟨Ideal.span_singleton_le_span_singleton.mpr ⟨2,by norm_num⟩,?_⟩
    intro eq
    obtain ⟨c,hc⟩ := Ideal.span_singleton_le_span_singleton.mp eq.ge
    have eq' : (8:ℤ_[2])*1=8*(2*c) := by linear_combination hc
    have bad := congrArg (PadicInt.toZMod (p:=2)) (mul_left_cancel₀ (by norm_num : (8:ℤ_[2])≠0) eq')
    simp only [map_one,map_mul,map_ofNat,show (2:ZMod 2)=0 by decide,zero_mul] at bad
    exact one_ne_zero bad


theorem strict_cost : (5/4:ℚ)<7/8+7/8 ∧ (7/8:ℚ)+7/8=7/4 := by norm_num

end Wave17.M94.Surface
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Wave17.M94.Surface
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- The single-factor chart data used in the product. Each polynomial relation
is expressed by a minimum attained at least twice. -/
structure CurveOrders (A a b c y j h v : G) : Prop where
  curve : Order.Tied [2 • b,A+a+b,3 • a,2 • A+2 • a,A+a]
  keyval : Order.Tied [c,2 • a,3 • A+a,A]
  refined : Order.Tied [2 • b,A+a+b,a+c,2 • A+2 • a,2 • A+a]
  ordinate : Order.Tied [y,a,b]
  dz : Order.Tied [j,c,A+b]
  factor : Order.Tied [v,a,2 • A]
  dh : h = 2 • A+v+y

theorem factor_bounds {A a b c y j h v : G} (pos : 0<A) (H : CurveOrders A a b c y j h v) :
    let R := min (j-b) (h-c)
    8 • R ≤ 7 • A ∧ (2 • a≠A → 4 • R≤A) ∧
    (2 • a=A → 2 • y=A ∧ A≤c ∧ (c≤2 • A → 4 • R≤2 • c-A) ∧
      (2 • A<c → 4 • b=5 • A ∧ 2 • A<j)) := by
  rcases H with ⟨p,q,s,o,d,m,dh⟩
  simp only [Order.Tied,Order.tiesAux,List.nil_append,List.cons_append,Order.exists_compete,
    List.not_mem_nil,false_and,exists_false,or_false,and_true] at p q s o d m
  let R := min (j-b) (h-c)
  have jle : R≤j-b := min_le_left .. 
  have hle : R≤h-c := min_le_right ..
  change 8 • R≤_ ∧ _
  rcases lt_trichotomy (2 • a) A with lo|eq|hi
  · have k0 : c=2 • a := by clear p s o d m;grind (splits := 60)
    have zz : 2 • b=3 • a := by clear q s o d m;grind (splits := 60)
    have jj : j=c := by clear p q s o m;grind (splits := 60)
    clear p q s o d m
    grind only
  · have k0 : A≤c := by clear p s o d m;grind (splits := 60)
    have vv : v=a := by clear p q s o d;grind (splits := 60)
    have yy : y=a := by
      have bb : a<b := by clear q s o d m;grind (splits := 60)
      clear p q s d m;grind (splits := 60)
    have S₀ : c≤2 • A → 4 • R≤2 • c-A := by
      intro cc
      have bz : 2 • b≥a+c := by clear p q o d m;grind (splits := 60)
      have dz : j=c := by clear p q s o m;grind (splits := 60)
      clear p q s o d m;grind only
    have S₁ : 2 • A<c → 4 • b=5 • A ∧ 2 • A<j := by
      intro big
      have bz : 4 • b=5 • A := by clear p q o d m;grind (splits := 60)
      refine ⟨bz,?_⟩
      clear p q s o m;grind (splits := 60)
    refine ⟨?_,by simp [eq],fun _ => ⟨by grind only,k0,S₀,S₁⟩⟩
    rcases le_or_gt c (2 • A) with low|big
    · have := S₀ low;clear p q s o d m;grind only
    · obtain ⟨zb,_⟩ := S₁ big
      by_cases cr : 8 • c ≤ 17 • A
      · have dz : j=c := by clear p q s o m;grind (splits := 60)
        clear p q s o d m;grind only
      · clear p q s o d m;grind only
  · have k0 : c=A := by clear p s o d m;grind (splits := 60)
    have zz : 2 • b=A+a := by clear q s o d m;grind (splits := 60)
    have jj : j=c := by clear p q s o m;grind (splits := 60)
    clear p q s o d m
    grind only

end Wave17.M94.Surface
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Wave17.M94.Surface
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
/-- Removing the diagonal from the coordinate differences leaves two independent
directions. W is the order of the mixed logarithmic Jacobian. -/
theorem mixed_bound {A a₁ b₁ c₁ y₁ j₁ h₁ v₁ a₂ b₂ c₂ y₂ j₂ h₂ v₂ r s J : G}
    (pos : 0<A) (H₁ : CurveOrders A a₁ b₁ c₁ y₁ j₁ h₁ v₁)
    (H₂ : CurveOrders A a₂ b₂ c₂ y₂ j₂ h₂ v₂)
    (diff : Order.Tied [c₂,c₁,A+a₁+r,3 • A+r,2 • r])
    (quad : Order.Tied [2 • s,A+y₁+s,A+r+s,j₁+r,a₁+2 • r,2 • A+2 • r,3 • r])
    (jac : Order.Tied [J,A+y₁+2 • r,2 • A+y₁+a₁+r,4 • A+y₁+r,
      2 • A+y₁+s,A+r+j₁,A+s+j₁]) :
    let R₁ := min (j₁-b₁) (h₁-c₁)
    let R₂ := min (j₂-b₂) (h₂-c₂)
    4 • (R₁+R₂)≤5 • A ∨ 4 • (R₁+A+y₂-r)≤5 • A ∨ 4 • (R₂+A+y₁-r)≤5 • A ∨
      4 • (J-r-s)≤5 • A := by
  obtain ⟨u₁,n₁,e₁⟩ := factor_bounds pos H₁
  obtain ⟨u₂,n₂,e₂⟩ := factor_bounds pos H₂
  by_cases eq₁ : 2 • a₁=A
  · by_cases eq₂ : 2 • a₂=A
    · obtain ⟨y1,_,lo1,hi1⟩ := e₁ eq₁
      obtain ⟨y2,_,lo2,hi2⟩ := e₂ eq₂
      simp only [Order.Tied,Order.tiesAux,List.nil_append,List.cons_append,Order.exists_compete,
        List.not_mem_nil,false_and,exists_false,or_false,and_true] at diff quad jac
      by_cases rbig : 9 • A≤8 • r
      · right;left;clear * - u₁ y2 rbig;grind only
      · have t1 : 2 • r≥c₁ ∨ 2 • r≥c₂ := by have H := diff.2.2.2.2;clear * - H pos eq₁ rbig;grind only
        by_cases low : min c₁ c₂≤2 • A
        · rcases le_total c₁ c₂ with h|h
          · rw [min_eq_left h] at low;have := lo1 low;right;left;clear * - this t1 h y2;grind only
          · rw [min_eq_right h] at low;have := lo2 low;right;right;left;clear * - this t1 h y1;grind only
        · have high : 2 • A<c₁ ∧ 2 • A<c₂ := by simpa using lt_of_not_ge low
          obtain ⟨_,dj⟩ := hi1 high.1
          have rr : A<r := by clear * - t1 high;grind only
          have vs : 4 • s=A+4 • r := by have h₀ := quad.1;have h₄ := quad.2.2.2.2.1;clear * - h₀ h₄ pos y1 eq₁ rr rbig dj;grind only
          have vj : J=A+y₁+2 • r := by have h₀ := jac.1;have h₁ := jac.2.1;clear * - h₀ h₁ pos y1 eq₁ rr rbig dj vs;grind only
          right;right;right;clear * - vj vs y1;grind only
    · have := n₂ eq₂;left;clear * - this u₁ pos;grind only
  · have := n₁ eq₁;left;clear * - this u₂ pos;grind only

end Wave17.M94.Surface
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.Surface
variable {F L Γ : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]

def d {L : Type*} [Field L] (x:L) := x+1
def z {L : Type*} [Field L] (x y:L) := y-d x
def h {L : Type*} [Field L] (x:L) := 3*(d x)^2-8*d x+2
def j {L : Type*} [Field L] (x y:L) := h x-2*z x y
def l {L : Type*} [Field L] (x:L) := 3*d x-4

theorem facts (x y:L) (tx : Transcendental F x) (eq : y^2=x^3-x) :
    d x≠0 ∧ z x y≠0 ∧ h x≠0 ∧ y≠0 ∧ j x y≠0 ∧ l x≠0 := by
  have E : y^2=x^3+algebraMap F L (-1)*x+algebraMap F L 0 := by simpa [sub_eq_add_neg] using eq
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have H := affine_ne tx (-1) 0 E (X+1) (0) (by left;intro H;have HH:=congrArg (Polynomial.eval 7) H;norm_num at HH)
    convert H using 1 ; simp [d]
  · have H := affine_ne tx (-1) 0 E (-X-1) (1) (by right;norm_num)
    convert H using 1 ; simp [d,z] ; ring
  · have H := affine_ne tx (-1) 0 E (3*X^2-2*X-3) (0) (by left;intro H;have HH:=congrArg (Polynomial.eval 7) H;norm_num at HH)
    convert H using 1 ; simp [d,h,map_ofNat] ; ring
  · have H := affine_ne tx (-1) 0 E (0) (1) (by right;norm_num)
    convert H using 1 ; simp
  · have H := affine_ne tx (-1) 0 E (3*X^2-1) (-2) (by right;norm_num)
    convert H using 1 ; simp [d,z,h,j,map_ofNat] ; ring
  · have H := affine_ne tx (-1) 0 E (3*X-1) (0) (by left;intro H;have HH:=congrArg (Polynomial.eval 7) H;norm_num at HH)
    convert H using 1 ; simp [d,l,map_ofNat] ; ring

theorem curve_orders (w : Valuation L Γ) (small : w 2<1) (x y:L)
    (tx : Transcendental F x) (eq : y^2=x^3-x) :
    CurveOrders (Order.ord w 2) (Order.ord w (d x)) (Order.ord w (z x y))
      (Order.ord w (h x)) (Order.ord w y) (Order.ord w (j x y))
      (Order.ord w (4*l x*y)) (Order.ord w (l x)) := by
  obtain ⟨nd,nz,nh,ny,nj,nl⟩ := facts x y tx eq
  have v3 := Order.three w small
  have n2 : (2:L)≠0 := by norm_num
  have n3 : (3:L)≠0 := by norm_num
  constructor
  · have H := Order.tropical w ([(z x y)^2, 2*d x*z x y, -((d x)^3), 2^2*(d x)^2, -(2*d x)] : List L) (by simp [*])
      (by simp only [List.sum_cons,List.sum_nil,add_zero];dsimp [d,z,h,j,l];linear_combination eq)
    simpa [nd,nz,nh,ny,nj,nl,n2,n3,Order.neg,Order.pow,Order.mul,v3] using H
  · have H := Order.tropical w ([h x, -(3*(d x)^2), 2^3*d x, -(2:L)] : List L) (by simp [*])
      (by simp only [List.sum_cons,List.sum_nil,add_zero];dsimp [d,z,h,j,l];ring)
    simpa [nd,nz,nh,ny,nj,nl,n2,n3,Order.neg,Order.pow,Order.mul,v3] using H
  · have H := Order.tropical w ([3*(z x y)^2, 3*2*d x*z x y, -(d x*h x), 2^2*(d x)^2, -(2^2*d x)] : List L) (by simp [*])
      (by simp only [List.sum_cons,List.sum_nil,add_zero];dsimp [d,z,h,j,l];linear_combination 3*eq)
    simpa [nd,nz,nh,ny,nj,nl,n2,n3,Order.neg,Order.pow,Order.mul,v3] using H
  · have H := Order.tropical w ([y, -(d x), -(z x y)] : List L) (by simp [*])
      (by simp only [List.sum_cons,List.sum_nil,add_zero];dsimp [d,z,h,j,l];ring)
    simpa [nd,nz,nh,ny,nj,nl,n2,n3,Order.neg,Order.pow,Order.mul,v3] using H
  · have H := Order.tropical w ([j x y, -(h x), 2*z x y] : List L) (by simp [*])
      (by simp only [List.sum_cons,List.sum_nil,add_zero];dsimp [d,z,h,j,l];ring)
    simpa [nd,nz,nh,ny,nj,nl,n2,n3,Order.neg,Order.pow,Order.mul,v3] using H
  · have H := Order.tropical w ([l x, -(3*d x), 2^2] : List L) (by simp [*])
      (by simp only [List.sum_cons,List.sum_nil,add_zero];dsimp [d,z,h,j,l];ring)
    simpa [nd,nz,nh,ny,nj,nl,n2,n3,Order.neg,Order.pow,Order.mul,v3] using H
  · rw [show (4:L)=2^2 by norm_num,Order.mul w (mul_ne_zero (pow_ne_zero _ n2) nl) ny,
      Order.mul w (pow_ne_zero _ n2) nl,Order.pow w n2]

omit [CharZero F] [CharZero L] in
theorem differentials (D : Derivation F L L) (x y:L) (dx : D x=2*y) (dy : D y=3*x^2-1) :
    D (d x)=2*y ∧ D (z x y)=j x y ∧ D (h x)=4*l x*y := by
  have d3 : D (3:L)=0 := D.map_natCast 3
  have d8 : D (8:L)=0 := D.map_natCast 8
  have d2 : D (2:L)=0 := D.map_natCast 2
  simp [d,z,j,h,l,dx,dy,D.leibniz_pow,D.leibniz,smul_eq_mul,d3,d8,d2]
  constructor <;> ring

end Wave17.M94.Surface
end
end

/-! ## Mixed witnesses on the square -/

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.Surface
variable {F L Γ : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]

private theorem along (w : Valuation L Γ) (D E : Derivation F L L) (x y:L)
    (tx : Transcendental F x) (eq : y^2=x^3-x) (dx : D x=2*y) (dy : D y=3*x^2-1)
    (ex : E x=0) (ey : E y=0) :
    ∃ f:L, f∈({z x y,h x}:Set L) ∧ f≠0 ∧ D f≠0 ∧ E f=0 ∧
    Order.ord w (D f/f)=min (Order.ord w (j x y)-Order.ord w (z x y))
      (Order.ord w (4*l x*y)-Order.ord w (h x)) := by
  obtain ⟨_,nz,nh,ny,nj,nl⟩ := facts x y tx eq
  obtain ⟨_,dz,dh⟩ := differentials D x y dx dy
  have hn := mul_ne_zero (mul_ne_zero (by norm_num : (4:L)≠0) nl) ny
  have e2 : E (2:L)=0 := E.map_natCast 2
  have e3 : E (3:L)=0 := E.map_natCast 3
  have e8 : E (8:L)=0 := E.map_natCast 8
  rcases le_total (Order.ord w (j x y)-Order.ord w (z x y)) (Order.ord w (4*l x*y)-Order.ord w (h x)) with a|b
  · exact ⟨_,by simp,nz,dz ▸ nj,by simp [z,d,ex,ey],by rw [dz,Order.div w nj nz,min_eq_left a]⟩
  · exact ⟨_,by simp,nh,dh ▸ hn,by simp [h,d,E.leibniz,E.leibniz_pow,ex,e2,e3,e8],by rw [dh,Order.div w hn nh,min_eq_right b]⟩

/-- The logarithmic Jacobian is computed on the product of the two indicated
short Weierstrass function fields. Independence is expressed by transcendence
of the second abscissa over the first function field. -/
theorem upper (w : Valuation L Γ) (small : w 2<1) (D₁ D₂ : Derivation F L L)
    (x₁ y₁ x₂ y₂:L) (t₁:Transcendental F x₁) (t₂:Transcendental F x₂)
    (indep : Transcendental (IntermediateField.adjoin F {x₁,y₁}) x₂)
    (C₁ : y₁^2=x₁^3-x₁) (C₂ : y₂^2=x₂^3-x₂)
    (dx₁ : D₁ x₁=2*y₁) (dy₁ : D₁ y₁=3*x₁^2-1) (dx₂ : D₂ x₂=2*y₂) (dy₂ : D₂ y₂=3*x₂^2-1)
    (cx₁ : D₂ x₁=0) (cy₁ : D₂ y₁=0) (cx₂ : D₁ x₂=0) (cy₂ : D₁ y₂=0) :
    let r := d x₂-d x₁
    let s := z x₂ y₂-z x₁ y₁
    ∃ f g:L, f∈({z x₁ y₁,h x₁,z x₂ y₂,h x₂,r}:Set L) ∧
      g∈({z x₂ y₂,h x₂,r,s}:Set L) ∧ f≠0 ∧ g≠0 ∧
      w 2^5 ≤ w (jac D₁ D₂ f g/(f*g))^4 := by
  let r := d x₂-d x₁
  let s := z x₂ y₂-z x₁ y₁
  let J := jac D₁ D₂ r s
  obtain ⟨n1,z1,h1,y1,j1,l1⟩ := facts x₁ y₁ t₁ C₁
  obtain ⟨n2,z2,h2,y2,j2,l2⟩ := facts x₂ y₂ t₂ C₂
  obtain ⟨dd1,dz1,_⟩ := differentials D₁ x₁ y₁ dx₁ dy₁
  obtain ⟨dd2,dz2,_⟩ := differentials D₂ x₂ y₂ dx₂ dy₂
  have dr1 : D₁ r= -(2*y₁) := by simp [r,d,dx₁,cx₂]
  have dr2 : D₂ r=2*y₂ := by simp [r,d,dx₂,cx₁]
  have ds1 : D₁ s= -j x₁ y₁ := by rw [show D₁ s=D₁ (z x₂ y₂)-D₁ (z x₁ y₁) from map_sub ..,dz1];simp [z,d,cx₂,cy₂]
  have ds2 : D₂ s=j x₂ y₂ := by rw [show D₂ s=D₂ (z x₂ y₂)-D₂ (z x₁ y₁) from map_sub ..,dz2];simp [z,d,cx₁,cy₁]
  have rn : r≠0 := fun h => (mul_ne_zero (by norm_num) y2) (dr2.symm.trans (h ▸ map_zero D₂))
  have sn : s≠0 := fun h => j2 (ds2.symm.trans (h ▸ map_zero D₂))
  have jej : J=2*(y₂*j x₁ y₁-y₁*j x₂ y₂) := by change D₁ r*D₂ s-D₂ r*D₁ s=_;rw [dr1,dr2,ds1,ds2];ring
  let S := IntermediateField.adjoin F {x₁,y₁}
  let u : S := ⟨x₁,IntermediateField.subset_adjoin F _ (by simp)⟩
  let v : S := ⟨y₁,IntermediateField.subset_adjoin F _ (by simp)⟩
  have js : J≠0 := by
    have eq : y₂^2=x₂^3+algebraMap S L (-1)*x₂+algebraMap S L 0 := by simpa [sub_eq_add_neg] using C₂
    have c : 3*u^2-1≠0 := by
      intro he;apply polynomial_ne t₁ (p:=3*Polynomial.X^2-1) (by intro e;have H:=congrArg (Polynomial.eval 0) e;norm_num at H)
      simpa only [map_sub,map_mul,map_ofNat,map_pow,map_one,map_zero,aeval_X,show S.val.toRingHom u=x₁ from rfl] using congrArg S.val.toRingHom he
    have H := affine_ne indep (-1) 0 eq (C v*(1-3*Polynomial.X^2)) (C (3*u^2-1)) (Or.inr (Polynomial.C_ne_zero.mpr c))
    intro zero;apply H
    simp only [map_mul,aeval_C,map_sub,map_one,map_ofNat,map_pow,aeval_X]
    change y₁*(1-3*x₂^2)+(3*x₁^2-1)*y₂=0
    rw [jej] at zero;dsimp [j,h,z,d] at zero
    linear_combination zero/2
  have nTwo : (2:L)≠0 := by norm_num
  have nThree : (3:L)≠0 := by norm_num
  have three := Order.three w small
  have pos : 0<Order.ord w (2:L) := by rw [←Order.one w];exact (Order.lt_iff w one_ne_zero nTwo).2 (by simpa using small)
  have e := mixed_bound (r:=Order.ord w r) (s:=Order.ord w s) (J:=Order.ord w J) pos
    (curve_orders w small x₁ y₁ t₁ C₁) (curve_orders w small x₂ y₂ t₂ C₂)
    (by have T := Order.tropical w ([h x₂, -(h x₁), -(2*3*d x₁*r), 2^3*r, -(3*r^2)] : List L) (by simp [n1,h1,h2,nTwo,nThree,rn])
          (by simp only [List.sum_cons,List.sum_nil,add_zero];dsimp [h,r,d];ring)
        simpa [Order.neg,Order.mul,Order.pow, *] using T)
    (by have T := Order.tropical w ([s^2, 2*y₁*s, 2*r*s, -(j x₁ y₁*r), -(3*d x₁*r^2), 2^2*r^2, -(r^3)] : List L) (by simp [n1,y1,j1,nTwo,nThree,rn,sn])
          (by simp only [List.sum_cons,List.sum_nil,add_zero];dsimp [s,r,j,h,z,d];linear_combination C₂-C₁)
        simpa [Order.neg,Order.mul,Order.pow, *] using T)
    (by have T := Order.tropical w ([J, 2*3*y₁*r^2, 2^2*3*y₁*d x₁*r, -(2^4*y₁*r), -(2^2*y₁*s), -(2*r*j x₁ y₁), -(2*s*j x₁ y₁)] : List L) (by simp [js,nThree,nTwo,y1,rn,sn,j1,n1])
          (by simp only [List.sum_cons,List.sum_nil,add_zero];rw [jej];dsimp [r,s,j,h,z,d];ring)
        simpa [Order.neg,Order.mul,Order.pow, *] using T)

  obtain ⟨f,hf,fn,dfn,ef,vf⟩ := along w D₁ D₂ x₁ y₁ t₁ C₁ dx₁ dy₁ cx₁ cy₁
  obtain ⟨g,hg,gn,dgn,eg,vg⟩ := along w D₂ D₁ x₂ y₂ t₂ C₂ dx₂ dy₂ cx₂ cy₂
  dsimp only at e
  rw [←vf,←vg] at e
  have finish {a:L} (an:a≠0) (H:4 • Order.ord w a≤5 • Order.ord w (2:L)) :
      w 2^5≤w a^4 := by
    rw [←map_pow,←map_pow]
    apply (Order.le_iff w (pow_ne_zero _ an) (pow_ne_zero _ nTwo)).1
    simpa only [Order.pow w an,Order.pow w nTwo] using H
  have vtwo (q:L) (qn:q≠0) := Order.mul w nTwo qn
  have cross (f g:L) (a b c e:L) (eq:jac D₁ D₂ f g/(f*g)=a*b)
      (an:a≠0) (bn:b≠0) (va:Order.ord w a=Order.ord w c) (vb:Order.ord w b=Order.ord w e)
      (H:4 • (Order.ord w c+Order.ord w e)≤5 • Order.ord w (2:L)) :
      w 2^5≤w (jac D₁ D₂ f g/(f*g))^4 := by
    rw [eq];apply finish (mul_ne_zero an bn);rwa [Order.mul w an bn,va,vb]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf hg ⊢
  rcases e with h|h|h|h
  · refine ⟨f,g,by tauto,by tauto,fn,gn,?_⟩
    apply cross f g (D₁ f/f) (D₂ g/g) _ _ _ (div_ne_zero dfn fn) (div_ne_zero dgn gn) rfl rfl h
    simp [jac,ef,eg];ring
  · refine ⟨f,r,by tauto,by tauto,fn,rn,?_⟩
    have db := div_ne_zero (mul_ne_zero nTwo y2) rn
    have k := Order.div w (mul_ne_zero nTwo y2) rn
    rw [vtwo y₂ y2] at k
    apply cross f r (D₁ f/f) (2*y₂/r) _ _ _ (div_ne_zero dfn fn) db rfl rfl
    · rw [k];convert h using 1 ; abel
    · simp [jac,ef,dr2];ring_nf
  · refine ⟨g,r,by tauto,by tauto,gn,rn,?_⟩
    have db := div_ne_zero (mul_ne_zero nTwo y1) rn
    have k := Order.div w (mul_ne_zero nTwo y1) rn
    rw [vtwo y₁ y1] at k
    apply cross g r (D₂ g/g) (2*y₁/r) _ _ _ (div_ne_zero dgn gn) db rfl rfl
    · rw [k];convert h using 1 ; abel
    · simp [jac,eg,dr1];ring_nf
  · refine ⟨r,s,by tauto,by tauto,rn,sn,?_⟩
    apply finish (div_ne_zero js (mul_ne_zero rn sn))
    rw [Order.div w js (mul_ne_zero rn sn),Order.mul w rn sn]
    convert h using 1 ; abel
end Wave17.M94.Surface
end
end

/-! ## Two Gauss parameters and residue independence -/

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField NNReal nonZeroDivisors
namespace Wave17.M94.Surface
open Wave16.M93.ValuedChart
variable {F L Γ : Type} [Field F] [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]

/-- The real Gauss absolute value on the rational first parameter. -/
theorem real_gauss (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v) (u : L) (tu : Transcendental F u) :
    ∃ a : AbsoluteValue F⟮u⟯ ℝ, IsNonarchimedean a ∧
      ∀ p:F[X], a (aeval (IntermediateField.AdjoinSimple.gen F u) p)=p.gaussNorm v 1 := by
  let g : Valuation F[X] ℝ≥0 := {
    toFun p := ⟨p.gaussNorm v 1,p.gaussNorm_nonneg _ zero_le_one⟩
    map_zero' := NNReal.eq (by change Polynomial.gaussNorm v 1 0=0;simp)
    map_one' := NNReal.eq ((gaussNorm_C v (1:ℝ) (1:F)).trans (map_one v))
    map_mul' a b := NNReal.eq (gaussNorm_mul na zero_lt_one a b)
    map_add_le_max' a b := isNonarchimedean_gaussNorm v na zero_le_one a b }
  have hS : F[X]⁰ ≤ g.supp.primeCompl := by
    intro p hp;change g p≠0;intro h
    have e : p.gaussNorm v 1=0 := congrArg NNReal.toReal h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hp) ((gaussNorm_eq_zero_iff v p (fun _ => v.eq_zero.mp) zero_lt_one).mp e)
  let G := g.extendToLocalization hS (RatFunc F)
  let e := RatFunc.algEquivOfTranscendental u tu
  let w := G.comap e.symm.toRingHom
  let a : AbsoluteValue F⟮u⟯ ℝ := {
    toFun x := (w x:ℝ)
    map_mul' x y := by simp
    nonneg' x := (w x).property
    eq_zero' x := by simp
    add_le' x y := (show (w (x+y):ℝ)≤ max (w x:ℝ) (w y:ℝ) from by exact_mod_cast w.map_add x y).trans
      (max_le (le_add_of_nonneg_right (w y).property) (le_add_of_nonneg_left (w x).property)) }
  refine ⟨a,fun x y => ?_,fun p => ?_⟩
  · change (w (x+y):ℝ)≤ max (w x:ℝ) (w y:ℝ);exact_mod_cast w.map_add x y
  · change (G (e.symm (aeval _ p)):ℝ)=_
    rw [RatFunc.algEquivOfTranscendental_symm_aeval]
    exact congrArg NNReal.toReal (g.extendToLocalization_apply_map_apply hS (RatFunc F) p)

theorem two_gauss (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v) (u t:L)
    (tu : Transcendental F u) (tt : Transcendental F⟮u⟯ t) (v2 : v 2<1) (n2 : (2:F)≠0) :
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup) (a : AbsoluteValue F⟮u⟯ ℝ),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^4 ∧ gaussAt w v u ∧ gaussAt w a t ∧ IsNonarchimedean a := by
  obtain ⟨a,an,ga⟩ := real_gauss v na u tu
  have vconst (c:F) : a (algebraMap F F⟮u⟯ c)=v c := by simpa using ga (C c)
  have small : a 2<1 := by rw [←map_ofNat (algebraMap F F⟮u⟯) 2,vconst];exact v2
  obtain ⟨O,g,gp,gl,vv,T⟩ := Wave16.M93.Native.scaled_gauss a an t tt 2
    (by rw [←map_ofNat (algebraMap F F⟮u⟯) 2];exact (_root_.map_ne_zero _).mpr n2) small 4 (by decide)
  refine ⟨O,g,a,gp,gl,by simpa only [map_ofNat] using vv,?_,T,an⟩
  intro p q
  have b := gauss_constants _ T (aeval (IntermediateField.AdjoinSimple.gen F u) p)
    (aeval (IntermediateField.AdjoinSimple.gen F u) q)
  rw [ga,ga] at b
  simp only [←Polynomial.aeval_algebraMap_apply] at b
  exact b

/-- Gauss coefficients can themselves vary along a base derivation. -/
theorem gauss_bounds {k : Type} [Field k] [Algebra k L] (w : Valuation L Γ)
    (D : Derivation k L L) (s : Γ) (v : AbsoluteValue F ℝ) (x:L) (H : gaussAt w v x)
    (base : ∀ a:F, bounded w D s (algebraMap F L a)) (dx : bounded w D s x) :
    ∀ f∈(F⟮x⟯).toSubfield, bounded w D s f := by
  classical
  have vx := gauss_unit w H
  have poly (p:F[X]) : bounded w D s (aeval x p) := by
    let m (i:ℕ) := algebraMap F L (p.coeff i)*x^i
    have term (i:ℕ) : w (m i)≤w (aeval x p) := by
      change w (_*x^i)≤_;rw [map_mul,map_pow,vx,one_pow,mul_one,←aeval_C x]
      apply (H _ _).mpr
      simpa only [gaussNorm_C,one_pow,mul_one] using p.le_gaussNorm v (c:=1) zero_le_one i
    have bh (i:ℕ) : bounded w D s (m i) := bounded_mul w D s (base _) (bounded_pow w D s dx i)
    have e : aeval x p=∑ i∈p.support,m i := by
      rw [aeval_eq_sum_range];simp only [Algebra.smul_def];exact (Polynomial.sum_over_range p (f:=fun i a => algebraMap F L a*x^i) (by simp)).symm
    unfold bounded;conv_lhs => rw [e,map_sum]
    induction p.support using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [Finset.sum_insert hi]
      exact (w.map_add _ _).trans (max_le ((bh i).trans (mul_le_mul_right (term i) s)) ih)
  intro f hf
  obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F f).1 hf
  exact bounded_div w D s (poly p) (poly q)

/-- An odd-order pole prevents the indicated square even modulo the maximal
ideal. The contracted formal derivative gives a proof at the Gauss valuation. -/
theorem nonsquare (w : Valuation L Γ) (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v)
    (t:L) (H : gaussAt w v t) (two : w 2<1) (b:L) (hb:b∈(F⟮t⟯).toSubfield)
    (unit : w b=1) : ¬w ((t+1)*b^2-1)<1 := by
  have derivative (p:F[X]) : w (aeval t p.derivative)≤w (aeval t p) := by
    apply (H _ _).2
    obtain ⟨i,e⟩ := p.derivative.exists_eq_gaussNorm v 1
    rw [e,one_pow,mul_one,coeff_derivative,map_mul]
    have hi : v ((i+1:ℕ):F)≤1 := na.apply_natCast_le_one (by simp) (map_one v)
    have hh := p.le_gaussNorm v (c:=1) zero_le_one (i+1)
    simp only [one_pow,mul_one] at hh
    exact (mul_le_of_le_one_right (v.nonneg _) (by simpa using hi)).trans hh
  obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F b).1 hb
  let a := aeval t p
  let b := aeval t q
  have nz : b≠0 := by intro eq;change w (a/b)=1 at unit;rw [eq,div_zero,map_zero] at unit;exact zero_ne_one unit
  have bp := w.pos_iff.mpr nz
  have ab : w a=w b := by change w (a/b)=1 at unit;rw [map_div₀,div_eq_one_iff_eq bp.ne'] at unit;exact unit
  have tv : w (t+1)≤1 := (w.map_add ..).trans (by simp [gauss_unit w H])
  let P := (X+1)*p^2-q^2
  have rel : aeval t P=(t+1)*a^2-b^2 := by simp [P,a,b]
  have drel : aeval t P.derivative=a^2+2*((t+1)*a*aeval t p.derivative-b*aeval t q.derivative) := by
    simp [P,a,b,Polynomial.derivative_mul,Polynomial.derivative_pow,map_ofNat];ring
  have tight : w (aeval t P.derivative)=w b^2 := by
    rw [drel,w.map_add_eq_of_lt_left,map_pow,ab]
    rw [map_mul,map_pow,ab]
    have dp := derivative p
    have dq := derivative q
    change _≤w a at dp;change _≤w b at dq
    rw [ab] at dp
    have a₁ : w ((t+1)*a*aeval t p.derivative)≤w b^2 := by
      rw [map_mul,map_mul,ab,pow_two];exact mul_le_mul' (mul_le_of_le_one_left zero_le tv) dp
    have a₂ : w (b*aeval t q.derivative)≤w b^2 := by rw [map_mul,pow_two];exact mul_le_mul_right dq _
    exact (mul_le_mul_right ((w.map_sub ..).trans (max_le a₁ a₂)) _).trans_lt (mul_lt_of_lt_one_left (pow_pos bp _) two)
  intro loss
  change w ((t+1)*(a/b)^2-1)<1 at loss
  have e : aeval t P=((t+1)*(a/b)^2-1)*b^2 := by rw [rel];field_simp
  have lower := derivative P
  rw [tight,e,map_mul,map_pow] at lower
  exact (mul_lt_of_lt_one_left (pow_pos bp _) loss).not_ge lower
end Wave17.M94.Surface
end
end

/-! ## The extremal surface divisor -/

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Wave17.M94.Surface
open Wave16.M93.ValuedChart
variable {L Γ : Type} [Field L] [CharZero L] [LinearOrderedCommGroupWithZero Γ]

/-- The two unit ratios record the actual residues of the quadratic equations
at the surface divisor. Multiplication by T+1 clears a residue-unit denominator. -/
theorem critical_weights (w:Valuation L Γ) (g:Γ) (gp:0<g) (gl:g<1) (v2:w 2=g^4)
    (x y X Y:L) (C₁:y^2=x^3-x) (C₂:Y^2=X^3-X)
    (T U:L) (defT:h x=4*T) (defU:d X-d x=2*U) (uT:w T=1) (uP:w (T+1)=1) (uU:w U=1) :
    let r:=d X-d x
    let s:=z X Y-z x y
    w (d x)=g^2 ∧ w (z x y)=g^5 ∧ w y=g^2 ∧ w Y=g^2 ∧ w r=g^4 ∧ w s=g^5 ∧
    w (j x y)=g^8 ∧ w (j X Y)≤g^8 ∧ w (l x)=g^2 ∧
    Residue.Near w ((s/z x y)^2*(T+1)) (U^2) := by
  let r:=d X-d x
  let s:=z X Y-z x y
  let b:=z x y
  have lt {i j:ℕ} (H:i<j) : g^j<g^i := pow_right_strictAnti₀ gp gl H
  have sm {n:ℕ} (H:n≠0) : g^n<1 := pow_lt_one₀ gp.le gl H
  have v3 : w (3:L)=1 := by rw [show (3:L)=1+2 by norm_num,w.map_add_eq_of_lt_left (by rw [v2,map_one];exact sm (by decide)),map_one]
  have v4 : w (4:L)=g^8 := by rw [show (4:L)=2^2 by norm_num,map_pow,v2,←pow_mul]
  have v8 : w (8:L)=g^12 := by rw [show (8:L)=2^3 by norm_num,map_pow,v2,←pow_mul]
  have vr : w r=g^4 := by change w (d X-d x)=_;rw [defU,map_mul,v2,uU,mul_one]
  have q : (d x)^2+(-8/3)*d x=(4*T-2)/3 := by dsimp [h] at defT;linear_combination defT/3
  have vd : w (d x)=g^2 := by
    apply quadratic_weight w (-8/3) _ (d x) _ (pow_pos gp 2) q
    · rw [map_div₀,w.map_neg,v8,v3,div_one];exact lt (by decide)
    · rw [map_div₀,sub_eq_add_neg,w.map_add_eq_of_lt_right (by rw [map_mul,v4,uT,mul_one,w.map_neg,v2];exact lt (by decide)),w.map_neg,v2,v3,div_one,←pow_mul]
  have vplus : w (T+1-d x)=1 := by
    rw [sub_eq_add_neg,w.map_add_eq_of_lt_left (by rw [w.map_neg,vd,uP];exact sm (by decide)),uP]
  have zrel : b^2+2*d x*b=4*d x*(T+1-d x)/3 := by
    dsimp [h,d] at defT;dsimp [b,z,d];linear_combination C₁+(x+1)*defT/3
  have vz : w b=g^5 := by
    apply quadratic_weight w (2*d x) _ b _ (pow_pos gp 5) zrel
    · rw [map_mul,v2,vd,←pow_add];exact lt (by decide)
    · rw [map_div₀,map_mul,map_mul,v4,vd,vplus,v3,div_one,mul_one,←pow_add,←pow_mul]
  have vy : w y=g^2 := by
    rw [show y=d x+b by dsimp [b,z];ring,w.map_add_eq_of_lt_left (by rw [vd,vz];exact lt (by decide)),vd]
  have vh : w (h x)=g^8 := by rw [defT,map_mul,v4,uT,mul_one]
  have vj : w (j x y)=g^8 := by
    change w (h x-2*b)=_;rw [sub_eq_add_neg,w.map_add_eq_of_lt_left (by rw [w.map_neg,map_mul,v2,vz,vh,←pow_add];exact lt (by decide)),vh]
  have vl : w (l x)=g^2 := by
    unfold l;rw [sub_eq_add_neg,w.map_add_eq_of_lt_left (by rw [w.map_neg,map_mul,v3,vd,v4,one_mul];exact lt (by decide)),map_mul,v3,vd,one_mul]
  have vYr : w (y+r)=g^2 := by rw [w.map_add_eq_of_lt_left (by rw [vy,vr];exact lt (by decide)),vy]
  have srel : s^2+2*(y+r)*s=j x y*r+l x*r^2+r^3 := by dsimp [s,r,j,h,l,z,d];linear_combination C₂-C₁
  have jr : w (j x y*r)=g^12 := by rw [map_mul,vj,vr,←pow_add]
  have cub : w (r^3)=g^12 := by rw [map_pow,vr,←pow_mul]
  have lr : w (l x*r^2)=g^10 := by rw [map_mul,map_pow,vl,vr,←pow_mul,←pow_add]
  have vs : w s=g^5 := by
    apply quadratic_weight w (2*(y+r)) _ s _ (pow_pos gp 5) srel
    · rw [map_mul,v2,vYr,←pow_add];exact lt (by decide)
    · rw [w.map_add_eq_of_lt_left (by rw [cub,w.map_add_eq_of_lt_right (by rw [jr,lr];exact lt (by decide)),lr];exact lt (by decide)),w.map_add_eq_of_lt_right (by rw [jr,lr];exact lt (by decide)),lr,←pow_mul]
  have vY : w Y=g^2 := by
    rw [show Y=(y+r)+s by dsimp [s,r,z,d];ring,w.map_add_eq_of_lt_left (by rw [vYr,vs];exact lt (by decide)),vYr]
  have vj₂ : w (j X Y)≤g^8 := by
    have E : j X Y=j x y+(6*d x-8)*r+3*r^2-2*s := by dsimp [r,s,j,h,z,d];ring
    have c : w (6*d x-8)≤g^6 := by
      apply (w.map_sub _ _).trans;rw [show (6:L)=2*3 by norm_num,map_mul,map_mul,v2,v3,vd,v8,mul_one,←pow_add];exact max_le le_rfl (lt (by decide)).le
    rw [E];apply (w.map_sub ..).trans;apply max_le _ (by rw [map_mul,v2,vs,←pow_add];exact (lt (by decide)).le)
    apply (w.map_add ..).trans;apply max_le _ (by rw [map_mul,map_pow,v3,vr,one_mul,←pow_mul])
    apply (w.map_add ..).trans;rw [vj,map_mul,vr];apply max_le le_rfl;calc
      _ ≤ g^6*g^4 := mul_le_mul_left c _
      _ = g^(6+4) := (pow_add ..).symm
      _ ≤ g^8 := (lt (show 8<6+4 by decide)).le
  refine ⟨vd,vz,vy,vY,vr,vs,vj,vj₂,vl,?_⟩
  let q₀:=4*d x/3
  have vq : w q₀=g^10 := by change w (4*d x/3)=_;rw [map_div₀,map_mul,v4,vd,v3,div_one,←pow_add]
  have qn : q₀≠0 := w.pos_iff.mp (vq ▸ pow_pos gp 10)
  have dn : d x≠0 := w.pos_iff.mp (vd ▸ pow_pos gp 2)
  have bn : b≠0 := w.pos_iff.mp (vz ▸ pow_pos gp 5)
  have zline : Residue.Near w (b^2/q₀) (T+1) := by
    unfold Residue.Near
    rw [show b^2/q₀-(T+1)= -d x-3*b/2 by dsimp [q₀];field_simp [dn];linear_combination 6*zrel]
    apply (w.map_sub ..).trans_lt;rw [w.map_neg,vd,map_div₀,map_mul,v3,vz,v2,one_mul]
    exact max_lt (sm (by decide)) ((div_lt_one₀ (pow_pos gp 4)).2 (lt (by decide)))
  have loss : w (j x y*r-4*r^2+r^3-2*(y+r)*s)<g^10 := by
    apply (w.map_sub ..).trans_lt;apply max_lt
    · apply (w.map_add ..).trans_lt;apply max_lt
      · apply (w.map_sub ..).trans_lt;rw [jr,map_mul,map_pow,v4,vr,←pow_mul,←pow_add];exact max_lt (lt (by decide)) (lt (by decide))
      · rw [cub];exact lt (by decide)
    · rw [map_mul,map_mul,v2,vYr,vs,←pow_add,←pow_add];exact lt (by decide)
  have sline : Residue.Near w (s^2/q₀) (9*U^2) := by
    unfold Residue.Near
    rw [show s^2/q₀-9*U^2=(j x y*r-4*r^2+r^3-2*(y+r)*s)/q₀ by
      have ee : r=2*U:=defU
      field_simp [qn];dsimp only [q₀,l] at *;linear_combination srel+3*d x*(r+2*U)*ee]
    rwa [map_div₀,vq,div_lt_one₀ (pow_pos gp 10)]
  have Uline : Residue.Near w (9*U^2) (U^2) := by
    unfold Residue.Near;rw [show 9*U^2-U^2=8*U^2 by ring,map_mul,map_pow,v8,uU,one_pow,mul_one];exact sm (by decide)
  have unit : w ((s/b)^2)=1 := by rw [map_pow,map_div₀,vs,vz,div_self (pow_pos gp 5).ne',one_pow]
  have e := Residue.mul w (Residue.refl w ((s/b)^2)) (Residue.symm w zline) unit.le uP.le
  have id : (s/b)^2*(b^2/q₀)=s^2/q₀ := by field_simp [bn]
  rw [id] at e
  exact Residue.trans w e (Residue.trans w sline Uline)
end Wave17.M94.Surface
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.Surface
open Wave16.M93.ValuedChart
variable {F L Γ : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]

abbrev productField (F : Type) {L : Type} [Field F] [Field L] [Algebra F L] (x y X Y:L) :=
  IntermediateField.adjoin F ({x,y,X,Y}:Set L)

omit [CharZero F] in
/-- Orthogonality in the two ramified layers and the remaining quadratic
propagates the bounds to all rational functions. -/
theorem tower_bound (w:Valuation L Γ) (g:Γ) (gp:0<g) (gl:g<1) (v2:w 2=g^4)
    (x y X Y T U:L) (C₁:y^2=x^3-x) (C₂:Y^2=X^3-X)
    (defT:h x=4*T) (defU:d X-d x=2*U)
    (v:AbsoluteValue F ℝ) (na:IsNonarchimedean v)
    (vU:AbsoluteValue F⟮U⟯ ℝ) (naU:IsNonarchimedean vU)
    (HU:gaussAt w v U) (HT:gaussAt w vU T)
    (grid:∀ a:F,a≠0 → ∃ n:ℤ,v a=(v 2)^n)
    (uP:w (T+1)=1)
    (δ:Derivation F L L) (rate:Γ)
    (bU:bounded w δ rate U) (bT:bounded w δ rate T) (bd:bounded w δ rate (d x))
    (bz:bounded w δ rate (z x y)) (bs:bounded w δ rate (z X Y-z x y)) :
    ∀ f∈productField F x y X Y, bounded w δ rate f ∧ (f≠0 → ∃ n:ℤ,w f=g^n) := by
  let d₁:=d x
  let z₁:=z x y
  let r:=d X-d x
  let s:=z X Y-z x y
  let Z:=s/z₁
  have uU:=gauss_unit w HU
  have uT:=gauss_unit w HT
  obtain ⟨vd,vz,_,_,vr,vs,_,_,_,zres⟩ := critical_weights w g gp gl v2 x y X Y C₁ C₂ T U defT defU uT uP uU
  have zn : z₁≠0 := w.pos_iff.mp (vz ▸ pow_pos gp 5)
  have un : U≠0 := w.pos_iff.mp (uU ▸ zero_lt_one)
  have vzU : w Z=1 := by change w (s/z₁)=_;rw [map_div₀,vs,vz,div_self (pow_pos gp 5).ne']
  let K := F⟮U⟯
  let S := (K⟮T⟯).toSubfield
  have mU : U∈S := (K⟮T⟯).algebraMap_mem ⟨U,IntermediateField.mem_adjoin_simple_self F U⟩
  have mT : T∈S := IntermediateField.mem_adjoin_simple_self K T
  have gridK := gauss_layer w (0:Derivation F L L) 1 na HU g gp.ne' 4
    (gauss_grid w v U HU 2 g 4 (by simpa only [map_ofNat] using v2) grid) (by simp)
  have gridS := gauss_layer w (0:Derivation K L L) 1 naU HT g gp.ne' 4
    (fun a h => (gridK (a:L) a.property).2 (by simpa using h)) (by simp)
  have Ub := gauss_bounds w δ rate v U HU (by intro a;simp [bounded,δ.map_algebraMap]) bU
  have tb := gauss_bounds w δ rate vU T HT (fun a => Ub (a:L) a.property) bT
  have base : layer w δ rate g 4 S := fun a ha => ⟨tb a ha,(gridS a ha).2⟩
  let p:S[X] := Polynomial.X^2-C (8/3:S)*Polynomial.X+C ((2-4*(⟨T,mT⟩:S))/3)
  have pm : p.Monic := by dsimp [p];monicity!
  have pd : p.natDegree=2 := by dsimp [p];compute_degree!
  have pr : aeval d₁ p=0 := by
    simp only [p,map_add,map_sub,map_mul,map_pow,aeval_C,aeval_X]
    change (d x)^2-(8/3)*d x+(2-4*T)/3=0
    dsimp [h] at defT;linear_combination defT/3
  let S₁ := (S⟮d₁⟯).toSubfield
  have old₁ := adjoin_layer w δ rate g gp gl S 2 4 2 2 base d₁ bd (by simpa using vd)
    p pm pd (by decide) pr (by intros;omega) (fun i n => ⟨2*n+i,by ring⟩)
  have apart₁ := disjoint_weights w g gp gl S 4 2 d₁ (by simpa using vd) (fun a ha => (base a ha).2) (by intros;omega)
  have down₁ := unit_descends w S d₁ p pm pd pr apart₁
  have inc₁ {a:L} (m:a∈S) : a∈S₁ := (S⟮d₁⟯).algebraMap_mem ⟨a,m⟩
  let b:S₁ := ⟨d₁,IntermediateField.mem_adjoin_simple_self S d₁⟩
  let t:S₁ := ⟨T,inc₁ mT⟩
  let q:S₁[X] := Polynomial.X^2+C (2*b)*Polynomial.X-C (4*b*(t+1-b)/3)
  have qm : q.Monic := by dsimp [q];monicity!
  have qd : q.natDegree=2 := by dsimp [q];compute_degree!
  have qr : aeval z₁ q=0 := by
    simp only [q,map_sub,map_add,map_pow,map_mul,aeval_X,aeval_C]
    change (z x y)^2+2*d x*z x y-4*d x*(T+1-d x)/3=0
    dsimp [h,d] at defT;dsimp [z,d];linear_combination C₁+(x+1)*defT/3
  let S₂ := (S₁⟮z₁⟯).toSubfield
  have old₂ := adjoin_layer w δ rate g gp gl S₁ 2 2 1 5 old₁ z₁ bz (by simpa using vz)
    q qm qd (by decide) qr (by intros;omega) (fun i n => ⟨2*n+i*5,by ring⟩)
  have apart₂ := disjoint_weights w g gp gl S₁ 2 5 z₁ (by simpa using vz) (fun a ha => (old₁ a ha).2) (by intros;omega)
  have down₂ := unit_descends w S₁ z₁ q qm qd qr apart₂
  have non : ∀ a:S₂, ¬w (Z-a)<1 := by
    intro a ha
    have h₀ : Residue.Near w Z (a:L) := ha
    have va:=Residue.norm w (Residue.symm w h₀) vzU
    obtain ⟨b,vb,hb⟩ := down₂ _ a.property va
    obtain ⟨c,vc,hc⟩ := down₁ _ b.property vb
    have same := Residue.trans w (Residue.trans w h₀ hb) hc
    have square := Residue.mul w same same vc.le vzU.le
    have eq := Residue.mul w square (Residue.refl w (T+1)) (by rw [map_mul,vc,one_mul]) uP.le
    have E := Residue.trans w (Residue.symm w eq) (show Residue.Near w (Z*Z*(T+1)) (U^2) by simpa only [←sq] using zres)
    have ui : w (U⁻¹^2)=1 := by rw [map_pow,map_inv₀,uU,inv_one,one_pow]
    have G := Residue.mul w E (Residue.refl w (U⁻¹^2)) (by rw [map_pow,uU,one_pow]) ui.le
    have id₁ : (c:L)*c*(T+1)*U⁻¹^2=(T+1)*(c/U)^2 := by ring
    have id₂ : U^2*U⁻¹^2=1 := by field_simp
    rw [id₁,id₂] at G
    exact nonsquare w vU naU T HT (v2 ▸ pow_lt_one₀ gp.le gl (by decide)) (c/U) (S.div_mem c.property mU)
      (by rw [map_div₀,vc,uU,div_one]) G
  have inc₂ {a:L} (ha:a∈S₁) : a∈S₂ := (S₁⟮z₁⟯).algebraMap_mem ⟨a,ha⟩
  have mz : z₁∈S₂ := IntermediateField.mem_adjoin_simple_self S₁ z₁
  have md : d₁∈S₂ := inc₂ b.property
  have mr : r∈S₂ := (show r=2*U from defU) ▸ S₂.mul_mem (natCast_mem _ 2) (inc₂ (inc₁ mU))
  have mx : x∈S₂ := (show x=d₁-1 by dsimp [d₁,d];ring) ▸ S₂.sub_mem md S₂.one_mem
  have my : y∈S₂ := (show y=z₁+d₁ by dsimp [z₁,d₁,z];ring) ▸ S₂.add_mem mz md
  have md' : d X∈S₂ := (show d X=d₁+r by dsimp [r,d₁];ring) ▸ S₂.add_mem md mr
  have mX : X∈S₂ := (show X=d X-1 by dsimp [d];ring) ▸ S₂.sub_mem md' S₂.one_mem
  have mj : j x y∈S₂ := S₂.sub_mem (S₂.add_mem (S₂.sub_mem (S₂.mul_mem (natCast_mem _ 3) (S₂.pow_mem md 2)) (S₂.mul_mem (natCast_mem _ 8) md)) (natCast_mem _ 2)) (S₂.mul_mem (natCast_mem _ 2) mz)
  have ml : l x∈S₂ := S₂.sub_mem (S₂.mul_mem (natCast_mem _ 3) md) (natCast_mem _ 4)
  let A:S₂:=⟨2*(y+r)/z₁,S₂.div_mem (S₂.mul_mem (natCast_mem _ 2) (S₂.add_mem my mr)) mz⟩
  let B:S₂:=⟨(j x y*r+l x*r^2+r^3)/z₁^2,S₂.div_mem (S₂.add_mem (S₂.add_mem (S₂.mul_mem mj mr) (S₂.mul_mem ml (S₂.pow_mem mr 2))) (S₂.pow_mem mr 3)) (S₂.pow_mem mz 2)⟩
  let R:S₂[X] := Polynomial.X^2+C A*Polynomial.X-C B
  have Rm : R.Monic := by dsimp [R];monicity!
  have Rd : R.natDegree=2 := by dsimp [R];compute_degree!
  have Rr : aeval Z R=0 := by
    simp only [R,map_sub,map_add,map_pow,map_mul,aeval_X,aeval_C]
    change (s/z₁)^2+(2*(y+r)/z₁)*(s/z₁)-(j x y*r+l x*r^2+r^3)/z₁^2=0
    field_simp [zn]
    dsimp [s,r,j,h,l,z,d];linear_combination C₂-C₁
  have all := residue_layer w δ rate S₂ Z R Rm Rd Rr vzU non (fun a ha => (old₂ a ha).1) (bounded_div w δ rate bs bz)
  let S₃ := (S₂⟮Z⟯).toSubfield
  have inc₃ {a:L} (m:a∈S₂) : a∈S₃ := (S₂⟮Z⟯).algebraMap_mem ⟨a,m⟩
  have mZ : Z∈S₃ := IntermediateField.mem_adjoin_simple_self S₂ Z
  have ms : s∈S₃ := (show s=Z*z₁ by dsimp [Z];field_simp) ▸ S₃.mul_mem mZ (inc₃ mz)
  have mY : Y∈S₃ := (show Y=s+z₁+d X by dsimp [s,z₁,z];ring) ▸ S₃.add_mem (S₃.add_mem ms (inc₃ mz)) (inc₃ md')
  let N : IntermediateField F L := { S₃ with algebraMap_mem' a := inc₃ (inc₂ (inc₁ ((K⟮T⟯).algebraMap_mem (algebraMap F K a)))) }
  have sub : productField F x y X Y ≤ N := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact inc₃ mx
    · exact inc₃ my
    · exact inc₃ mX
    · exact mY
  exact fun f hf => ⟨all f (sub hf),residue_grid w g S₂ Z R Rm Rd Rr vzU non (fun a ha hn => by simpa using (old₂ a ha).2 hn) f (sub hf)⟩
end Wave17.M94.Surface
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.Surface
open Wave16.M93.ValuedChart
variable {F L : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]

omit [CharZero F] [CharZero L] in
private def overParameter (D:Derivation F L L) (u:L) (du:D u=0) : Derivation F⟮u⟯ L L where
  toFun := D
  map_add' := map_add D
  map_smul' c x := by
    have zer (p:F[X]) : D (aeval u p)=0 := by rw [D.map_aeval,du,smul_zero]
    obtain ⟨p,q,e⟩ := (IntermediateField.mem_adjoin_simple_iff F (c:L)).1 c.property
    have dc : D (c:L)=0 := by rw [e,D.leibniz_div,zer,zer,smul_zero,smul_zero,sub_self,smul_zero]
    change D ((c:L)*x)=(c:L)*D x
    rw [D.leibniz,dc,smul_zero,add_zero,smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

/-- The restriction to the product has cyclic value group generated in quarter
units. The logarithmic Jacobian bound quantifies over both rational functions. -/
theorem divisor_data (v:AbsoluteValue F ℝ) (na:IsNonarchimedean v) (small:v 2<1)
    (grid:∀ a:F,a≠0 → ∃ n:ℤ,v a=(v 2)^n) (D₁ D₂:Derivation F L L)
    (x y X Y:L) (tx:Transcendental F x) (tX:Transcendental F X)
    (C₁:y^2=x^3-x) (C₂:Y^2=X^3-X)
    (dx:D₁ x=2*y) (dy:D₁ y=3*x^2-1) (dX:D₂ X=2*Y) (dY:D₂ Y=3*X^2-1)
    (cx:D₂ x=0) (cy:D₂ y=0) (cX:D₁ X=0) (cY:D₁ Y=0) :
    let r:=d X-d x
    let s:=z X Y-z x y
    let T:=h x/4
    let U:=r/2
    ∃ (O:ValuationSubring (AlgebraicClosure L)) (g:O.ValueGroup),
      let w:=O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^4 ∧ w (h x)=g^8 ∧ w r=g^4 ∧
      Residue.Near w ((s/z x y)^2*(T+1)) (U^2) ∧
      (∀ a:F,w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      (∀ f∈productField F x y X Y, f≠0 → ∃ n:ℤ, w f=g^n) ∧
      (∀ f∈productField F x y X Y, ∀ b∈productField F x y X Y, w (jac D₁ D₂ f b/(f*b))≤g^5) ∧
      (∃ a:AbsoluteValue F⟮U⟯ ℝ,gaussAt w v U ∧ gaussAt w a T ∧ IsNonarchimedean a) ∧
      w U=1 ∧ w T=1 ∧ w (T+1)=1 ∧ w (z x y)=g^5 ∧ w s=g^5 ∧ w (z x y/r)=g := by
  let r:=d X-d x
  let s:=z X Y-z x y
  let T:=h x/4
  let U:=r/2
  let c:=y/Y
  let A:=D₁+c • D₂
  obtain ⟨_,_,_,yn,_,ln⟩ := facts x y tx C₁
  obtain ⟨_,_,_,Yn,_,_⟩ := facts X Y tX C₂
  have adx : A x=2*y := by simp [A,dx,cx]
  have ady : A y=3*x^2-1 := by simp [A,dy,cy]
  have adX : A X=2*y := by simp [A,c,cX,dX,smul_eq_mul];field_simp
  obtain ⟨add,adz,adh⟩ := differentials A x y adx ady
  obtain ⟨_,dZ,_⟩ := differentials D₂ X Y dX dY
  have adU : A U=0 := by
    change A ((d X-d x)/2)=0
    rw [A.leibniz_div_const _ _ (show A (2:L)=0 from A.map_natCast 2),map_sub,add];simp [d,adX]
  have adT : A T=l x*y := by
    change A (h x/4)=_;rw [A.leibniz_div_const _ _ (show A (4:L)=0 from A.map_natCast 4),adh,smul_eq_mul];ring
  have bdU : D₂ U=Y := by
    change D₂ ((d X-d x)/2)=_;rw [D₂.leibniz_div_const _ _ (show D₂ (2:L)=0 from D₂.map_natCast 2)]
    simp [d,dX,cx,smul_eq_mul]
  have tU := Wave16.M93.Native.transcendental_of_deriv D₂ (bdU.trans_ne Yn)
  have tT := Wave16.M93.Native.transcendental_of_deriv (overParameter A U adU) (u:=T)
    (show A T≠0 from adT.trans_ne (mul_ne_zero ln yn))
  obtain ⟨O,g,vU,gp,gl,v2,HU,HT,nu⟩ := two_gauss v na U T tU tT small (by norm_num)
  let w:=O.valuation.comap (algebraMap L (AlgebraicClosure L))
  have ug:=gauss_unit w HU
  have tg:=gauss_unit w HT
  have plus : w (T+1)=1 := by
    have e := HT (Polynomial.X+1) (1:(F⟮U⟯)[X])
    have E := HT (1:(F⟮U⟯)[X]) (Polynomial.X+1)
    have one : (Polynomial.X+1:(F⟮U⟯)[X]).gaussNorm vU 1=1 := by
      apply le_antisymm
      · apply (Polynomial.isNonarchimedean_gaussNorm vU nu zero_le_one _ _).trans
        rw [←Polynomial.monomial_one_one_eq_X,gaussNorm_monomial,←Polynomial.C_1,gaussNorm_C,map_one,one_pow,mul_one,max_self]
      · have cc : (Polynomial.X+1:(F⟮U⟯)[X]).coeff 0=1 := by simp
        calc
          1 = vU ((Polynomial.X+1:(F⟮U⟯)[X]).coeff 0)*(1:ℝ)^0 := by rw [cc,map_one];norm_num
          _ ≤ _ := (Polynomial.X+1:(F⟮U⟯)[X]).le_gaussNorm vU (c:=1) zero_le_one 0
    have n : (1:(F⟮U⟯)[X]).gaussNorm vU 1=1 := by rw [←Polynomial.C_1,gaussNorm_C,map_one]
    simpa only [map_add,aeval_X,map_one] using le_antisymm (e.2 (one.trans n.symm).le) (E.2 (n.trans one.symm).le)
  have ht : h x=4*T := by dsimp [T];ring
  have hr : d X-d x=2*U := by dsimp [U,r];ring
  obtain ⟨vd,vz,vy,vY,vr,vs,vj,vJ,vl,res⟩ := critical_weights w g gp gl v2 x y X Y C₁ C₂ T U ht hr tg plus ug
  have v4 : w (4:L)=g^8 := by rw [show (4:L)=2^2 by norm_num,map_pow,v2,←pow_mul]
  have vh : w (h x)=g^8 := by rw [ht,map_mul,v4,tg,mul_one]
  have vc : w c=1 := by change w (y/Y)=_;rw [map_div₀,vy,vY,div_self (pow_pos gp 2).ne']
  have tad := tower_bound w g gp gl v2 x y X Y T U C₁ C₂ ht hr v na vU nu HU HT grid plus
  have aXz : A (z X Y)=c*j X Y := by
    have zero : D₁ (z X Y)=0 := by simp [z,d,cX,cY]
    change D₁ (z X Y)+c*D₂ (z X Y)=_;rw [zero,dZ,zero_add]
  have as' : A s=c*j X Y-j x y := by change A (z X Y-z x y)=_;rw [map_sub,aXz,adz]
  have Aall := tad A (g^3) (by simp [bounded,adU]) (by
    unfold bounded;rw [adT,map_mul,vl,vy,tg,mul_one,←pow_add];exact (pow_right_strictAnti₀ gp gl).antitone (by decide))
    (by unfold bounded;rw [add,map_mul,v2,vy,vd,←pow_add,←pow_add];exact (pow_right_strictAnti₀ gp gl).antitone (by decide))
    (by unfold bounded;rw [adz,vj,vz,←pow_add]) (by
      change w (A s)≤g^3*w s;rw [as',vs,←pow_add];apply (w.map_sub ..).trans
      rw [map_mul,vc,one_mul,vj];exact max_le vJ le_rfl)
  have bz : D₂ (z x y)=0 := by simp [z,d,cx,cy]
  have bT : D₂ T=0 := by
    change D₂ (h x/4)=_;rw [D₂.leibniz_div_const _ _ (show D₂ (4:L)=0 from D₂.map_natCast 4)]
    have d3 : D₂ (3:L)=0 := D₂.map_natCast 3
    have d2 : D₂ (2:L)=0 := D₂.map_natCast 2
    have d8 : D₂ (8:L)=0 := D₂.map_natCast 8
    simp [h,d,D₂.leibniz,D₂.leibniz_pow,cx,d3,d2,d8]
  have BAll := tad D₂ (g^2) (by unfold bounded;rw [bdU,vY,ug,mul_one]) (by simp [bounded,bT])
    (by simp [bounded,d,cx]) (by simp [bounded,bz]) (by
      change w (D₂ (z X Y-z x y))≤g^2*w s;rw [map_sub,dZ,bz,sub_zero,vs,←pow_add]
      exact vJ.trans ((pow_right_strictAnti₀ gp gl).antitone (by decide)))
  refine ⟨O,g,gp,gl,v2,vh,vr,res,fun a => ?_,fun f hf => (Aall f hf).2,?_,⟨vU,HU,HT,nu⟩,ug,tg,plus,vz,vs,?_⟩
  · simpa only [map_one] using gauss_constants w HU a 1
  · intro f hf b hb
    have eq : jac D₁ D₂ f b/(f*b)=(A f/f)*(D₂ b/b)-(A b/b)*(D₂ f/f) := by
      simp [jac,A,smul_eq_mul];ring
    rw [eq,show g^5=g^3*g^2 from pow_add g 3 2]
    apply (w.map_sub ..).trans;rw [map_mul,map_mul]
    exact max_le (mul_le_mul' (log_bound w A _ (Aall f hf).1) (log_bound w D₂ _ (BAll b hb).1))
      (mul_le_mul' (log_bound w A _ (Aall b hb).1) (log_bound w D₂ _ (BAll f hf).1))
  · rw [map_div₀,vz,vr,div_eq_iff (pow_pos gp 4).ne',←pow_succ']

theorem divisor (v:AbsoluteValue F ℝ) (na:IsNonarchimedean v) (small:v 2<1)
    (grid:∀ a:F,a≠0 → ∃ n:ℤ,v a=(v 2)^n) (D₁ D₂:Derivation F L L)
    (x y X Y:L) (tx:Transcendental F x) (tX:Transcendental F X)
    (C₁:y^2=x^3-x) (C₂:Y^2=X^3-X)
    (dx:D₁ x=2*y) (dy:D₁ y=3*x^2-1) (dX:D₂ X=2*Y) (dY:D₂ Y=3*X^2-1)
    (cx:D₂ x=0) (cy:D₂ y=0) (cX:D₁ X=0) (cY:D₁ Y=0) :
    let r:=d X-d x
    let s:=z X Y-z x y
    let T:=h x/4
    let U:=r/2
    ∃ (O:ValuationSubring (AlgebraicClosure L)) (g:O.ValueGroup),
      let w:=O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^4 ∧ w (h x)=g^8 ∧ w r=g^4 ∧
      Residue.Near w ((s/z x y)^2*(T+1)) (U^2) ∧
      (∀ a:F,w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      (∀ f∈productField F x y X Y, f≠0 → ∃ n:ℤ, w f=g^n) ∧
      (∀ f∈productField F x y X Y, ∀ b∈productField F x y X Y, w (jac D₁ D₂ f b/(f*b))≤g^5) := by
  obtain ⟨O,g,gp,gl,vv,vh,vr,res,base,grid',all,_⟩:=divisor_data v na small grid D₁ D₂ x y X Y tx tX C₁ C₂ dx dy dX dY cx cy cX cY
  exact ⟨O,g,gp,gl,vv,vh,vr,res,base,grid',all⟩
end Wave17.M94.Surface
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open scoped IntermediateField TensorProduct
namespace Wave17.M94.Surface
open LangSilvermanConjecture.Arithmetic.AbelianHeights KaehlerDifferential
abbrev Q₂ := ℚ_[2]
variable {K : Type} [Field K] [CharZero K] [Algebra Q₂ K]

/-- A differential-coordinate presentation of the generic product, including
generation and geometric independence of the two abscissas. -/
structure Square (K:Type) [Field K] [Algebra Q₂ K] where
  x₁ : K
  y₁ : K
  x₂ : K
  y₂ : K
  D₁ : Derivation Q₂ K K
  D₂ : Derivation Q₂ K K
  tr₁ : Transcendental Q₂ x₁
  tr₂ : Transcendental Q₂ x₂
  independent : Transcendental (IntermediateField.adjoin Q₂ {x₁,y₁}) x₂
  curve₁ : y₁^2=x₁^3-x₁
  curve₂ : y₂^2=x₂^3-x₂
  dx₁ : D₁ x₁=2*y₁
  dy₁ : D₁ y₁=3*x₁^2-1
  dx₂ : D₂ x₂=2*y₂
  dy₂ : D₂ y₂=3*x₂^2-1
  cx₁ : D₂ x₁=0
  cy₁ : D₂ y₁=0
  cx₂ : D₁ x₂=0
  cy₂ : D₁ y₂=0
  generate : productField Q₂ x₁ y₁ x₂ y₂=⊤

def scalarTest (P:Square K) (m:ℕ) (a:Q₂) : Prop :=
  ∀ O:ValuationSubring K, (∀ b:Q₂,algebraMap Q₂ K b∈O ↔ ‖b‖≤1) →
    ∃ u:Fin 2 → Kˣ, O.valuation (algebraMap Q₂ K a)≤O.valuation (coeff P.D₁ P.D₂ u)^m

omit [CharZero K] in
private theorem constants {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (w:Valuation K Γ) (base:∀ b:Q₂,w (algebraMap Q₂ K b)≤1 ↔ ‖b‖≤1) (a b:Q₂) (bn:b≠0) :
    w (algebraMap Q₂ K a)≤w (algebraMap Q₂ K b) ↔ ‖a‖≤‖b‖ := by
  have E:=base (a/b)
  rw [map_div₀,map_div₀,div_le_one₀ (w.pos_iff.mpr ((map_ne_zero _).2 bn)),norm_div,div_le_one₀ (norm_pos_iff.mpr bn)] at E
  exact E

theorem exact (P:Square K) (m:ℕ) (a:Q₂) :
    scalarTest P m a ↔ ‖a‖^4≤‖(2:Q₂)‖^(5*m) := by
  let v:=NormedField.toAbsoluteValue Q₂
  have v2:v 2=2⁻¹ := Padic.norm_p
  have vsmall:v 2<1 := by rw [v2];norm_num
  have grid (a:Q₂) (an:a≠0) : ∃ n:ℤ,v a=(v 2)^n := by
    refine ⟨a.valuation,?_⟩
    change ‖a‖=‖(2:Q₂)‖^a.valuation
    rw [Padic.norm_eq_zpow_neg_valuation an,show ‖(2:Q₂)‖=2⁻¹ from Padic.norm_p,inv_zpow'];norm_num [zpow_neg]
  constructor
  · intro test
    obtain ⟨O,g,gp,gl,vv,_,_,_,base,_,all⟩ := divisor v (fun b c => Padic.nonarchimedean b c) vsmall grid
      P.D₁ P.D₂ P.x₁ P.y₁ P.x₂ P.y₂ P.tr₁ P.tr₂ P.curve₁ P.curve₂ P.dx₁ P.dy₁ P.dx₂ P.dy₂ P.cx₁ P.cy₁ P.cx₂ P.cy₂
    let w:=O.valuation.comap (algebraMap K (AlgebraicClosure K))
    obtain ⟨u,le⟩ := test w.valuationSubring base
    rw [←map_pow] at le
    have same := (w.isEquiv_valuation_valuationSubring _ _).2 le
    rw [map_pow] at same
    have mem (f:K) : f∈productField Q₂ P.x₁ P.y₁ P.x₂ P.y₂ := P.generate ▸ IntermediateField.mem_top
    have bound := all (u 0) (mem _) (u 1) (mem _)
    change w (coeff P.D₁ P.D₂ u)≤g^5 at bound
    have le' := pow_le_pow_left' (same.trans (pow_le_pow_left' bound m)) 4
    have transfer := constants w base (a^4) ((2:Q₂)^(5*m)) (pow_ne_zero _ (by norm_num))
    rw [map_pow,map_pow,map_pow,map_ofNat,map_pow,vv,←pow_mul,norm_pow,norm_pow] at transfer
    apply transfer.1
    convert le' using 1;simp only [←pow_mul];congr 1;omega
  · intro ok O base
    have k (b:Q₂) := (O.valuation_le_one_iff _).trans (base b)
    have tiny : O.valuation 2<1 := by
      have eb := constants O.valuation k (1:Q₂) 2 (by norm_num)
      simp only [map_one,map_ofNat,norm_one] at eb
      exact lt_of_not_ge fun ge => vsmall.not_ge (eb.1 ge)
    obtain ⟨f,b,_,_,fn,bn,good⟩ := upper O.valuation tiny P.D₁ P.D₂ P.x₁ P.y₁ P.x₂ P.y₂ P.tr₁ P.tr₂
      P.independent P.curve₁ P.curve₂ P.dx₁ P.dy₁ P.dx₂ P.dy₂ P.cx₁ P.cy₁ P.cx₂ P.cy₂
    refine ⟨![Units.mk0 f fn,Units.mk0 b bn],?_⟩
    change O.valuation (algebraMap Q₂ K a)≤O.valuation (jac P.D₁ P.D₂ f b/(f*b))^m
    apply (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 4≠0)).mp
    have transfer := (constants O.valuation k (a^4) ((2:Q₂)^(5*m)) (pow_ne_zero _ (by norm_num))).2
    simp only [map_pow,map_ofNat,norm_pow] at transfer
    exact (transfer ok).trans (by simpa only [←pow_mul,mul_comm m 4] using pow_le_pow_left' good m)

omit [CharZero K] in
/-- Finite products of unrelated wedges give the same scalar line as powers:
in a finite sum, some nonzero factor has at least as large a value as needed. -/
theorem finite_span (P:Square K) (O:ValuationSubring K) (m:ℕ) (a:K) :
    a∈Submodule.span O (Set.range fun u:Fin m → (Fin 2 → Kˣ) => ∏ i,coeff P.D₁ P.D₂ (u i)) ↔
      ∃ u:Fin 2 → Kˣ, O.valuation a≤O.valuation (coeff P.D₁ P.D₂ u)^m := by
  let good (a:K) := ∃ u:Fin 2 → Kˣ,O.valuation a≤O.valuation (coeff P.D₁ P.D₂ u)^m
  constructor
  · intro H
    induction H using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u,rfl⟩ := hx
      by_cases hm:m=0
      · subst m;exact ⟨fun _ => 1,by simp⟩
      have inst : Nonempty (Fin m) := ⟨⟨0,Nat.pos_of_ne_zero hm⟩⟩
      obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (coeff P.D₁ P.D₂ (u i))) Finset.univ_nonempty
      refine ⟨u j,?_⟩;rw [map_prod]
      exact (Finset.prod_le_prod fun i hi => hj i hi).trans_eq (by simp)
    | zero => exact ⟨fun _ => 1,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨u,hu⟩ := hx;obtain ⟨v,hv⟩ := hy
      rcases le_total (O.valuation x) (O.valuation y) with xy|yx
      · exact ⟨v,(O.valuation.map_add ..).trans ((max_eq_right xy).le.trans hv)⟩
      · exact ⟨u,(O.valuation.map_add ..).trans ((max_eq_left yx).le.trans hu)⟩
    | smul c x _ ih =>
      obtain ⟨u,hu⟩:=ih;refine ⟨u,?_⟩
      change O.valuation ((c:K)*x)≤_;rw [map_mul];exact (mul_le_of_le_one_left zero_le ((O.valuation_le_one_iff _).2 c.property)).trans hu
  · rintro ⟨u,le⟩
    rw [←map_pow] at le
    obtain ⟨c,e⟩ := (O.valuation_le_iff ..).1 le
    rw [←e]
    apply Submodule.smul_mem _ c
    apply Submodule.subset_span
    exact ⟨fun _ => u,by simp⟩

theorem dyadic_powers (P:Square K) (m k:ℕ) : scalarTest P m (2^k) ↔ order m≤k := by
  rw [exact,order_le,norm_pow,←pow_mul]
  exact ⟨fun h => by have := (pow_right_strictAnti₀ (norm_pos_iff.mpr (by norm_num : (2:Q₂)≠0))
    (show ‖(2:Q₂)‖<1 by rw [show ‖(2:Q₂)‖=2⁻¹ from Padic.norm_p];norm_num)).le_iff_ge.mp h;omega,
    fun h => pow_le_pow_of_le_one (norm_nonneg _) (show ‖(2:Q₂)‖≤1 by rw [show ‖(2:Q₂)‖=2⁻¹ from Padic.norm_p];norm_num) (by omega)⟩

theorem native_degree_one (P:Square K) (ω₁ ω₂:Ω[K⁄Q₂])
    (frame:∀ f,D Q₂ K f=P.D₁ f • ω₁+P.D₂ f • ω₂)
    (nz:exteriorPower.ιMulti K 2 ![ω₁,ω₂]≠0) (a:Q₂) :
    (∀ O:ValuationSubring K,(∀ b:Q₂, algebraMap Q₂ K b∈O ↔ ‖b‖≤1) →
      InLogLattice O 1 (algebraMap Q₂ K a • exteriorPower.ιMulti K 2 ![ω₁,ω₂])) ↔ ‖a‖^4≤‖(2:Q₂)‖^5 := by
  simpa only [scalarTest,pow_one,mul_one,←lattice_iff _ _ _ _ _ frame nz] using exact P 1 a
end Wave17.M94.Surface
end
end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open scoped LaurentSeries IntermediateField
namespace Wave17.M94.Surface
open Wave16.M93 Wave16.M93.Native
variable {F L : Type} [Field F] [Field L] [Algebra F L]

private def stableField (A:Derivation F L L) (S:Set L)
    (gens:∀ a∈S,A a∈IntermediateField.adjoin F S) : Derivation F (IntermediateField.adjoin F S) (IntermediateField.adjoin F S) := by
  let T:=IntermediateField.adjoin F S
  have stable (a:L) (ha:a∈T) : A a∈T := by
    induction ha using IntermediateField.adjoin_induction with
    | mem a h => exact gens a h
    | algebraMap a => rw [A.map_algebraMap];exact T.zero_mem
    | add x y _ _ ih jh => rw [map_add];exact T.add_mem ih jh
    | inv x hx ih => rw [A.leibniz_inv,smul_eq_mul];exact T.mul_mem (by apply T.neg_mem;exact T.toSubfield.pow_mem (T.inv_mem hx) 2) ih
    | mul x y hx hy ih jh => rw [A.leibniz,smul_eq_mul,smul_eq_mul];exact T.add_mem (T.mul_mem hx jh) (T.mul_mem hy ih)
  exact { toFun := fun a => ⟨A a,stable a a.property⟩
          map_add' := fun a b => Subtype.ext (A.map_add ..)
          map_smul' := fun a b => Subtype.ext (A.map_smul ..)
          map_one_eq_zero' := Subtype.ext A.map_one_eq_zero
          leibniz' := fun a b => Subtype.ext (A.leibniz ..) }

private def kernelField (A:Derivation F L L) : IntermediateField F L where
  carrier := {a | A a=0}
  zero_mem' := A.map_zero
  one_mem' := A.map_one_eq_zero
  add_mem' := by intro a b ha hb;change A (a+b)=0;rw [map_add,ha,hb,add_zero]
  mul_mem' := by intro a b ha hb;change A (a*b)=0;rw [A.leibniz,ha,hb,smul_zero,smul_zero,add_zero]
  inv_mem' := by intro a ha;change A a⁻¹=0;rw [A.leibniz_inv,ha,smul_zero]
  algebraMap_mem' := A.map_algebraMap

private def overField (A:Derivation F L L) (B:IntermediateField F L) (h:B≤kernelField A) : Derivation B L L where
  toFun := A
  map_add' := A.map_add
  map_smul' c a := by
    change A ((c:L)*a)=(c:L)*A a
    rw [A.leibniz,show A (c:L)=0 from h c.property,smul_zero,add_zero,smul_eq_mul]
  map_one_eq_zero' := A.map_one_eq_zero
  leibniz' := A.leibniz

private theorem makeSquare {M : Type} [Field M] [CharZero M] [Algebra Q₂ M]
    (A B:Derivation Q₂ M M) (x y X Y:M) (ny:y≠0) (nY:Y≠0)
    (c:y^2=x^3-x) (C:Y^2=X^3-X) (dx:A x=2*y) (dy:A y=3*x^2-1)
    (dX:B X=2*Y) (dY:B Y=3*X^2-1) (zx:B x=0) (zy:B y=0) (zX:A X=0) (zY:A Y=0) :
    Nonempty (Square (productField Q₂ x y X Y)) := by
  let S: Set M := {x,y,X,Y}
  let K:=IntermediateField.adjoin Q₂ S
  have mx:x∈K:=IntermediateField.subset_adjoin _ _ (by simp [S])
  have my:y∈K:=IntermediateField.subset_adjoin _ _ (by simp [S])
  have mX:X∈K:=IntermediateField.subset_adjoin _ _ (by simp [S])
  have mY:Y∈K:=IntermediateField.subset_adjoin _ _ (by simp [S])
  let u:K:=⟨x,mx⟩;let b:K:=⟨y,my⟩;let v:K:=⟨X,mX⟩;let e:K:=⟨Y,mY⟩
  have closed (f:Derivation Q₂ M M) (fx:f x∈K) (fy:f y∈K) (fX:f X∈K) (fY:f Y∈K) : ∀ a∈S,f a∈K := by
    intro a ha;rcases ha with h|h|h|h <;> first | exact h ▸ fx | exact h ▸ fy | exact h ▸ fX | exact (Set.mem_singleton_iff.mp h) ▸ fY
  let U:=stableField A S (closed A (dx ▸ K.mul_mem (natCast_mem K _) my) (dy ▸ K.sub_mem (K.mul_mem (natCast_mem K _) (K.toSubfield.pow_mem mx 2)) K.one_mem) (zX ▸ K.zero_mem) (zY ▸ K.zero_mem))
  let V:=stableField B S (closed B (zx ▸ K.zero_mem) (zy ▸ K.zero_mem) (dX ▸ K.mul_mem (natCast_mem K _) mY) (dY ▸ K.sub_mem (K.mul_mem (natCast_mem K _) (K.toSubfield.pow_mem mX 2)) K.one_mem))
  have du:U u=2*b:=Subtype.ext dx;have dv:V v=2*e:=Subtype.ext dX
  have nv:V v≠0:=dv.trans_ne (mul_ne_zero (by norm_num) (fun h => nY (congrArg Subtype.val h)))
  have van : IntermediateField.adjoin Q₂ {u,b}≤kernelField V := by
    apply IntermediateField.adjoin_le_iff.mpr;intro a ha;rcases ha with h|h
    · exact h ▸ (show V u=0 from Subtype.ext zx)
    · exact (Set.mem_singleton_iff.mp h) ▸ (show V b=0 from Subtype.ext zy)
  refine ⟨⟨u,b,v,e,U,V,transcendental_of_deriv U (du.trans_ne (mul_ne_zero (by norm_num) (fun h => ny (congrArg Subtype.val h)))),transcendental_of_deriv V nv,
    transcendental_of_deriv (overField V _ van) nv,Subtype.ext c,Subtype.ext C,du,Subtype.ext dy,dv,Subtype.ext dY,
    Subtype.ext zx,Subtype.ext zy,Subtype.ext zX,Subtype.ext zY,?_⟩⟩
  let N:=productField Q₂ u b v e
  have inc:K≤N.map K.val := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    rcases ha with h|h|h|h
    · exact h ▸ ⟨u,IntermediateField.subset_adjoin _ _ (by simp),rfl⟩
    · exact h ▸ ⟨b,IntermediateField.subset_adjoin _ _ (by simp),rfl⟩
    · exact h ▸ ⟨v,IntermediateField.subset_adjoin _ _ (by simp),rfl⟩
    · exact (Set.mem_singleton_iff.mp h) ▸ ⟨e,IntermediateField.subset_adjoin _ _ (by simp),rfl⟩
  apply top_unique;intro a _;obtain ⟨b,hb,eq⟩:=inc a.property
  exact (K.val.injective eq) ▸ hb

private theorem vanish_y [CharZero L] (δ:Derivation F L L) {x y:L} (h:y^2=x^3-x) (ny:y≠0) (dx:δ x=0) : δ y=0 := by
  have H:=congrArg δ h
  simp only [map_sub,δ.leibniz_pow,dx,sub_zero,smul_eq_mul,nsmul_eq_mul] at H
  apply (mul_eq_zero.mp (show y*δ y=0 by linear_combination H/2)).resolve_left ny

private abbrev L₁ := Q₂⸨X⸩
private abbrev L₂ := L₁⸨X⸩
local instance : CharZero L₁ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=Q₂)).injective
local instance : CharZero L₂ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=L₁)).injective
local instance : Algebra Q₂ L₂ := ((HahnSeries.C (Γ:=ℤ) (R:=L₁)).comp (algebraMap Q₂ L₁)).toAlgebra' (fun x y => mul_comm (HahnSeries.C (algebraMap Q₂ L₁ x) : L₂) y)
local instance : Module Q₂ L₂ := (inferInstance : Algebra Q₂ L₂).toModule
local instance : SMul Q₂ L₂ := (inferInstance : Algebra Q₂ L₂).toSMul
private abbrev C₁₂ : L₁ →+* L₂ := HahnSeries.C

private def coeffD (A:Derivation Q₂ L₁ L₁) : Derivation Q₂ L₂ L₂ where
  toFun f := f.map A.toLinearMap.toAddMonoidHom
  map_add' f g := by ext i;simp
  map_one_eq_zero' := by ext i;by_cases h:i=0 <;> simp [HahnSeries.coeff_one,h]
  map_smul' c f := by
    change ((C₁₂ (algebraMap Q₂ L₁ c)*f).map A.toLinearMap.toAddMonoidHom) = C₁₂ (algebraMap Q₂ L₁ c)*f.map A.toLinearMap.toAddMonoidHom
    ext i;simp [C₁₂,HahnSeries.C_apply,A.leibniz,A.map_algebraMap,smul_eq_mul]
  leibniz' f g := by
    change (f*g).map _=f*g.map _+g*f.map _
    ext i
    let d:=A.toLinearMap.toAddMonoidHom
    have sub (v:L₂) : (v.map d).support⊆v.support := Function.support_comp_subset (map_zero d) _
    rw [mul_comm g (f.map d),HahnSeries.coeff_add,HahnSeries.coeff_mul_right' g.isPWO_support (sub g),HahnSeries.coeff_mul_left' f.isPWO_support (sub f)]
    simp only [HahnSeries.map_coeff,HahnSeries.coeff_mul,map_sum,Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib,LinearMap.toAddMonoidHom_coe,Derivation.coeFn_coe,d]
    simp only [mul_comm (g.coeff _) (A (f.coeff _))]

private theorem coeffD_C (A:Derivation Q₂ L₁ L₁) (b:L₁) : coeffD A (C₁₂ b)=C₁₂ (A b) := by
  ext i;by_cases h:i=0 <;> simp [coeffD,C₁₂,HahnSeries.C_apply,h]

private def outerD (B:Derivation L₁ L₂ L₂) : Derivation Q₂ L₂ L₂ where
  toFun := B
  map_add' := B.map_add
  map_smul' c f := by
    change B (C₁₂ (algebraMap Q₂ L₁ c)*f)=C₁₂ (algebraMap Q₂ L₁ c)*B f
    have e:=B.map_smul (algebraMap Q₂ L₁ c) f
    rw [Algebra.smul_def,LaurentSeries.algebraMap_apply] at e
    simpa only [C₁₂,HahnSeries.C_mul_eq_smul] using e
  map_one_eq_zero' := B.map_one_eq_zero
  leibniz' := B.leibniz

abbrev FunctionField := productField Q₂ (C₁₂ (Stratum.chartX Q₂)) (C₁₂ (Stratum.chartY (-1:Q₂) 0)) (Stratum.chartX L₁) (Stratum.chartY (-1:L₁) 0)

instance functionFieldAlgebra : Algebra Q₂ FunctionField := inferInstance
instance functionFieldCharZero : CharZero FunctionField := inferInstance

theorem square_exists : Nonempty (Square FunctionField) := by
  let x:=Stratum.chartX Q₂;let y:=Stratum.chartY (-1:Q₂) 0
  let X:=Stratum.chartX L₁;let Y:=Stratum.chartY (-1:L₁) 0
  obtain ⟨c,ny,nn⟩:=Stratum.laurent_model (-1:Q₂) 0
  obtain ⟨C,nY,nn'⟩:=Stratum.laurent_model (-1:L₁) 0
  let A:=scaleD (differential x y)⁻¹ (seriesD Q₂);let B:=scaleD (differential X Y)⁻¹ (seriesD L₁)
  obtain ⟨_,dx,dy⟩:=normalized (-1:Q₂) 0 x y c ny nn
  obtain ⟨_,dX,dY⟩:=normalized (-1:L₁) 0 X Y C nY nn'
  have c₁:y^2=x^3-x:=by simpa [x,y,sub_eq_add_neg] using c
  have c₂:Y^2=X^3-X:=by simpa [X,Y,sub_eq_add_neg] using C
  have d₁:A y=3*x^2-1:=by simpa [A,sub_eq_add_neg] using dy
  have d₂:B Y=3*X^2-1:=by simpa [B,sub_eq_add_neg] using dY
  have zX:coeffD A X=0 := by ext i;by_cases h:i=(-2) <;> simp [coeffD,X,Stratum.chartX,h]
  have zY:coeffD A Y=0 := vanish_y (coeffD A) c₂ nY zX
  apply makeSquare (coeffD A) (outerD B) (C₁₂ x) (C₁₂ y) X Y (fun h => ny (C₁₂.injective (h.trans (map_zero C₁₂).symm))) nY _ c₂ _ _ dX d₂ _ _ zX zY
  · simpa only [map_pow,map_sub] using congrArg C₁₂ c₁
  · rw [coeffD_C,show A x=2*y from dx,map_mul,map_ofNat]
  · rw [coeffD_C,d₁,map_sub,map_mul,map_pow,map_one,map_ofNat]
  · exact (show B (C₁₂ x)=0 by simpa only [LaurentSeries.algebraMap_apply] using B.map_algebraMap x)
  · exact (show B (C₁₂ y)=0 by simpa only [LaurentSeries.algebraMap_apply] using B.map_algebraMap y)
end Wave17.M94.Surface
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped IntermediateField TensorProduct
namespace Wave17.M94.Surface
open KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K:Type} [Field K] [CharZero K] [Algebra Q₂ K]
def factorForm (x y:K) : Ω[K⁄Q₂] := (2*y)⁻¹ • D Q₂ K x

private theorem frame_curve (x y:K) (ny:y≠0) (c:y^2=x^3-x) :
    D Q₂ K x=(2*y) • factorForm x y ∧ D Q₂ K y=(3*x^2-1) • factorForm x y := by
  let δ:=D Q₂ K
  have n:2*y≠0:=mul_ne_zero (by norm_num) ny
  have dx:δ x=(2*y) • factorForm x y:=by rw [factorForm,smul_smul,mul_inv_cancel₀ n,one_smul]
  refine ⟨dx,?_⟩
  apply smul_right_injective _ n
  have h:=congrArg δ c
  simp only [map_sub,δ.leibniz_pow,dx] at h
  linear_combination (norm := module) h

theorem frame (P:Square K) (f:K) :
    D Q₂ K f=P.D₁ f • factorForm P.x₁ P.y₁+P.D₂ f • factorForm P.x₂ P.y₂ := by
  let W:=factorForm P.x₁ P.y₁;let V:=factorForm P.x₂ P.y₂
  let A:=P.D₁;let B:=P.D₂;let δ:=D Q₂ K
  have ny {x y:K} (tr:Transcendental Q₂ x) (c:y^2=x^3-x):y≠0:=by
    intro h;have ee:=polynomial_ne tr (show (Polynomial.X^3-Polynomial.X:Polynomial Q₂)≠0 by intro h';have g:=congrArg (fun p:Polynomial Q₂=>p.eval 2) h';norm_num at g)
    apply ee;simp only [map_sub,map_pow,Polynomial.aeval_X];rw [←c,h];norm_num
  obtain ⟨hx,hy⟩:=frame_curve P.x₁ P.y₁ (ny P.tr₁ P.curve₁) P.curve₁
  obtain ⟨hX,hY⟩:=frame_curve P.x₂ P.y₂ (ny P.tr₂ P.curve₂) P.curve₂
  have mem:f∈productField Q₂ P.x₁ P.y₁ P.x₂ P.y₂:=P.generate ▸ IntermediateField.mem_top
  induction mem using IntermediateField.adjoin_induction with
  | mem b h =>
    rcases h with e|e|e|e
    · simpa only [e,P.dx₁,P.cx₁,zero_smul,add_zero] using hx
    · simpa only [e,P.dy₁,P.cy₁,zero_smul,add_zero] using hy
    · simpa only [e,P.dx₂,P.cx₂,zero_smul,zero_add] using hX
    · have eq:=Set.mem_singleton_iff.mp e;simpa only [eq,P.dy₂,P.cy₂,zero_smul,zero_add] using hY
  | algebraMap a => simp only [Derivation.map_algebraMap,zero_smul,zero_add]
  | add f g _ _ ih jh => simp only [map_add,ih,jh,add_smul];abel
  | inv f _ ih => simp only [Derivation.leibniz_inv,ih,smul_add,smul_smul,smul_eq_mul]
  | mul f g _ _ ih jh => simp only [Derivation.leibniz,ih,jh,smul_eq_mul,smul_add,add_smul,smul_smul];abel

theorem frame_nonzero (P:Square K) : exteriorPower.ιMulti K 2 ![factorForm P.x₁ P.y₁,factorForm P.x₂ P.y₂]≠0 := by
  let A:=P.D₁.liftKaehlerDifferential;let B:=P.D₂.liftKaehlerDifferential
  let τ:Ω[K⁄Q₂] →ₗ[K] (Fin 2→K):=LinearMap.pi ![A,B]
  let det:= (Matrix.detRowAlternating (R:=K) (n:=Fin 2)).compLinearMap τ
  have unit {x y:K} (tr:Transcendental Q₂ x) (c:y^2=x^3-x):2*y≠0:=by
    apply mul_ne_zero (by norm_num);intro h
    have pn:(Polynomial.X^3-Polynomial.X:Polynomial Q₂)≠0:=by intro h';have g:=congrArg (fun p:Polynomial Q₂=>p.eval 2) h';norm_num at g
    apply polynomial_ne tr pn;simp only [map_sub,map_pow,Polynomial.aeval_X];rw [←c,h];norm_num
  intro zero;have h:=congrArg (exteriorPower.alternatingMapLinearEquiv det) zero
  rw [map_zero,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at h
  change Matrix.det (Matrix.of fun i j : Fin 2 => τ (![factorForm P.x₁ P.y₁,factorForm P.x₂ P.y₂] i) j)=0 at h
  simp only [Matrix.det_fin_two,Matrix.of_apply,τ,LinearMap.pi_apply,Matrix.cons_val_zero,Matrix.cons_val_one,A,B,factorForm,map_smul,Derivation.liftKaehlerDifferential_comp_D,P.dx₁,P.dx₂,P.cx₁,P.cx₂,smul_eq_mul,inv_mul_cancel₀ (unit P.tr₁ P.curve₁),inv_mul_cancel₀ (unit P.tr₂ P.curve₂),mul_zero,one_mul,sub_zero] at h
  exact one_ne_zero h

theorem native_square (P:Square K) (a:Q₂) :
    (∀ O:ValuationSubring K,(∀ b:Q₂,algebraMap Q₂ K b∈O ↔ ‖b‖≤1) → InLogLattice O 1
      (algebraMap Q₂ K a • exteriorPower.ιMulti K 2 ![factorForm P.x₁ P.y₁,factorForm P.x₂ P.y₂])) ↔ ‖a‖^4≤‖(2:Q₂)‖^5 :=
  native_degree_one P _ _ (frame P) (frame_nonzero P) a

theorem scalar_lattice (P:Square K) (m:ℕ) (a:Q₂) : scalarTest P m a ↔ ∃ b:ℤ_[2], a=2^order m*(b:Q₂) := by
  by_cases h:a=0
  · subst a;exact ⟨fun _=>⟨0,by simp⟩,fun _=>(exact P m 0).2 (by simp)⟩
  have nt:(2:Q₂)≠0:=by norm_num
  have small:‖(2:Q₂)‖<1:=by rw [show ‖(2:Q₂)‖=(2:ℝ)⁻¹ from Padic.norm_p];norm_num
  have eq:‖a‖=‖(2:Q₂)‖^a.valuation:=by rw [Padic.norm_eq_zpow_neg_valuation h,show ‖(2:Q₂)‖=2⁻¹ from Padic.norm_p,inv_zpow'];norm_num [zpow_neg]
  have prod : ∀ b:ℤ_[2], ‖(b:Q₂)‖≤1:=fun b=>b.property
  have cmp:‖a‖≤‖(2:Q₂)‖^order m ↔ ‖a‖^4≤‖(2:Q₂)‖^(5*m):=by
    rw [eq,←zpow_natCast ‖(2:Q₂)‖ (order m),←zpow_natCast ‖(2:Q₂)‖ (5*m),←zpow_natCast (‖(2:Q₂)‖^a.valuation) 4,←zpow_mul]
    rw [(zpow_right_strictAnti₀ (norm_pos_iff.mpr nt) small).le_iff_ge,(zpow_right_strictAnti₀ (norm_pos_iff.mpr nt) small).le_iff_ge]
    unfold order;push_cast;omega
  rw [exact,←cmp];constructor
  · intro h;refine ⟨⟨a/2^order m,?_⟩,?_⟩
    · simpa only [norm_div,norm_pow,div_le_one₀ (pow_pos (norm_pos_iff.mpr nt) _)] using h
    · change a=2^order m*(a/2^order m);field_simp
  · rintro ⟨b,rfl⟩;rw [norm_mul,norm_pow];exact mul_le_of_le_one_right (by positivity) (prod b)
end Wave17.M94.Surface
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Wave17.M94.Surface
open LangSilvermanConjecture.Arithmetic.AbelianHeights

def square : Square FunctionField := Classical.choice square_exists

/-- The intrinsic top form is evaluated at every extension of the dyadic place. -/
def nativeScalar {K:Type} [Field K] [Algebra Q₂ K] (P:Square K) (a:Q₂) : Prop :=
  ∀ O:ValuationSubring K, (∀ b:Q₂,algebraMap Q₂ K b∈O ↔ ‖b‖≤1) →
    InLogLattice O 1 (algebraMap Q₂ K a • exteriorPower.ιMulti K 2
      ![factorForm P.x₁ P.y₁,factorForm P.x₂ P.y₂])

theorem product_threshold (m:ℕ) (a:Q₂) :
    (scalarTest square m a ↔ ∃ b:ℤ_[2],a=2^order m*(b:Q₂)) ∧
    (nativeScalar square a ↔ ‖a‖^4≤‖(2:Q₂)‖^5) :=
  ⟨scalar_lattice square m a,native_square square a⟩

theorem wedge_cost {F L Γ:Type} [Field F] [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
    (w:Valuation L Γ) (A B:Derivation F L L) (f g:L) (fn:f≠0) (gn:g≠0) (jn:jac A B f g≠0) :
    Order.ord w (jac A B f g/(f*g))=Order.ord w (jac A B f g)-Order.ord w f-Order.ord w g := by
  rw [Order.div w jn (mul_ne_zero fn gn),Order.mul w fn gn];abel
end Wave17.M94.Surface
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped TensorProduct
namespace Wave17.M94.Surface
open BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting
variable {K:Type} [Field K] [CharZero K] [Algebra Q₂ K]
def topForm (P:Square K) := exteriorPower.ιMulti K 2 ![factorForm P.x₁ P.y₁,factorForm P.x₂ P.y₂]
def tensorFrame (P:Square K) (m:ℕ) : PluriForm Q₂ K 2 m :=
  PiTensorProduct.tprod K (fun _:Fin m=>topForm P)
def tensorLogs (m:ℕ) (u:Fin m→Fin 2→Kˣ) : PluriForm Q₂ K 2 m :=
  PiTensorProduct.tprod K (fun j=>exteriorPower.ιMulti K 2 (fun i=>(u j i:K)⁻¹ • KaehlerDifferential.D Q₂ K (u j i)))

/-- The vertical lattice consists of finite integral linear combinations of
tensor products of logarithmic wedges in the archive's pluriform space. -/
def tensorMember (O:ValuationSubring K) (m:ℕ) (form:PluriForm Q₂ K 2 m) : Prop :=
  ∃ (n:ℕ) (b:Fin n → K) (u:Fin n → Fin m → Fin 2 → Kˣ), (∀ j,b j∈O) ∧ form=∑ j,b j • tensorLogs m (u j)

theorem tensorFrame_ne (P:Square K) (m:ℕ) : tensorFrame P m≠0 := by
  obtain ⟨l,one⟩:=Module.Projective.exists_dual_eq_one K (frame_nonzero P)
  let b:=(MultilinearMap.mkPiAlgebra K (Fin m) K).compLinearMap (fun _=>l)
  intro z;have h:=congrArg (PiTensorProduct.lift b) z
  rw [tensorFrame,PiTensorProduct.lift.tprod,map_zero] at h
  simp only [b,MultilinearMap.compLinearMap_apply,MultilinearMap.mkPiAlgebra_apply,topForm,one,Finset.prod_const_one] at h
  exact one_ne_zero h

theorem tensorLogs_coeff (P:Square K) (m:ℕ) (u:Fin m→Fin 2→Kˣ) :
    tensorLogs m u=(∏ i, coeff P.D₁ P.D₂ (u i)) • tensorFrame P m := by
  unfold tensorLogs tensorFrame topForm
  simp_rw [wedge P.D₁ P.D₂ _ _ (frame P)]
  exact (PiTensorProduct.tprod K).map_smul_univ _ _

theorem tensorMember_iff (P:Square K) (O:ValuationSubring K) (m:ℕ) (a:K) :
    tensorMember O m (a • tensorFrame P m) ↔ ∃ u:Fin 2 → Kˣ,O.valuation a≤O.valuation (coeff P.D₁ P.D₂ u)^m := by
  constructor
  · rintro ⟨n,b,u,hb,H⟩
    simp_rw [tensorLogs_coeff P,smul_smul] at H
    have e:a=∑ j,b j* ∏ i,coeff P.D₁ P.D₂ (u j i):=smul_left_injective K (tensorFrame_ne P m) (H.trans (Finset.sum_smul ..).symm)
    apply (finite_span P O m a).1
    rw [e]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ (⟨b j,hb j⟩:O) (Submodule.subset_span ⟨u j,rfl⟩)
  · rintro ⟨u,hu⟩
    rw [←map_pow] at hu
    obtain ⟨c,e⟩:=(O.valuation_le_iff _ _).1 hu
    refine ⟨1,fun _=>c,fun _ _=>u,fun _=>c.property,?_⟩
    simp [tensorLogs_coeff P,smul_smul,e]

theorem graded_tensor_lattice (P:Square K) (m:ℕ) (a:Q₂) :
    (∀ O:ValuationSubring K, (∀ b:Q₂,algebraMap Q₂ K b∈O ↔ ‖b‖≤1) →
      tensorMember O m (algebraMap Q₂ K a • tensorFrame P m)) ↔ ∃ b:ℤ_[2],a=2^order m*(b:Q₂) := by
  simp_rw [tensorMember_iff];exact scalar_lattice P m a

end Wave17.M94.Surface
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.Control
open Wave16.M93 Wave16.M93.ValuedChart
variable {F L Γ : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]

private theorem ordered {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {A a Y j:G} (pos:0<A)
    (c:Order.Tied [2 • Y,3 • a,2 • a,A] ∨ Order.Tied [2 • Y,3 • a,2 • a,2 • A+a,A])
    (f:Order.Tied [j,2 • a,A+a] ∨ Order.Tied [j,2 • a,A+a,2 • A]) :
    6 • (A+Y-a)≤5 • A ∨ 6 • (j-Y)≤5 • A := by
  simp only [Order.Tied, Order.tiesAux, List.cons_append, List.nil_append, Order.exists_compete, List.not_mem_nil, false_and, exists_false, or_false, and_true] at c f
  by_cases big:2 • A≤3 • a
  · left;have : 2 • Y=A := by clear f;grind (splits:=64)
    grind
  · right;have : j=2 • a := by clear c;grind (splits:=64)
    grind (splits:=64)

theorem cover (w:Valuation L Γ) (small:w 2<1) (D:Derivation F L L) (p u y:L)
    (coef:p=0 ∨ p=4) (tu:Transcendental F u) (yn:y≠0)
    (eq:y^2=u^3+3*u^2+p*u+2) (du:D u=2*y) (dy:D y=3*u^2+6*u+p) :
    ∃ b∈({u,y}:Set L), w (2:L)^5≤w (D b/b)^6 := by
  classical
  have nu:u≠0:=fun h => tu (h ▸ isAlgebraic_zero)
  let j:=3*u^2+6*u+p
  have nj:j≠0:=by
    let P:F[X]:=3*X^2+6*X+C (if p=0 then (0:F) else 4)
    have pn:P≠0:=by intro e;have h:=congrArg (fun a:F[X] => a.coeff 2) e;norm_num [P,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_X,Polynomial.coeff_X_pow] at h
    have e:=polynomial_ne tu pn
    rcases coef with h|h <;> simpa [P,j,h,map_ofNat] using e
  let A:=Order.ord w (2:L);let a:=Order.ord w u;let Y:=Order.ord w y;let J:=Order.ord w j
  have v3:=Order.three w small
  have pos:0<A:=by change 0<Order.ord w (2:L);rw [←Order.one w];exact (Order.lt_iff w one_ne_zero (by norm_num)).2 (by simpa using small)
  have choices : 6 • (A+Y-a)≤5 • A ∨ 6 • (J-Y)≤5 • A := by
    apply ordered pos
    · rcases coef with hp|hp
      · left
        have h:=Order.tropical w ([y^2, -(u^3), -(3*u^2), -2] : List L) (by simp [nu,yn]) (by simp only [List.sum_cons,List.sum_nil,add_zero];rw [eq,hp];ring)
        simpa [A,a,Y,J,Order.one,Order.neg,Order.pow,Order.mul,nu,yn,nj,v3] using h
      · right
        have h:=Order.tropical w ([y^2, -(u^3), -(3*u^2), -(2^2*u), -2] : List L) (by simp [nu,yn]) (by simp only [List.sum_cons,List.sum_nil,add_zero];rw [eq,hp];ring)
        simpa [A,a,Y,J,Order.one,Order.neg,Order.pow,Order.mul,nu,yn,nj,v3] using h
    · rcases coef with hp|hp
      · left
        have h:=Order.tropical w ([j, -(3*u^2), -(2*3*u)] : List L) (by simp [nu,nj]) (by simp only [List.sum_cons,List.sum_nil,add_zero];dsimp only [j];rw [hp];ring)
        simpa [A,a,Y,J,Order.one,Order.neg,Order.pow,Order.mul,nu,yn,nj,v3] using h
      · right
        have h:=Order.tropical w ([j, -(3*u^2), -(2*3*u), -(2^2)] : List L) (by simp [nu,nj]) (by simp only [List.sum_cons,List.sum_nil,add_zero];dsimp only [j];rw [hp];ring)
        simpa [A,a,Y,J,Order.one,Order.neg,Order.pow,Order.mul,nu,yn,nj,v3] using h
  rcases choices with h|h
  · refine ⟨u,by simp,?_⟩;rw [du,←map_pow,←map_pow]
    apply (Order.le_iff w (pow_ne_zero _ (div_ne_zero (mul_ne_zero (by norm_num) yn) nu)) (pow_ne_zero _ (by norm_num : (2:L)≠0))).1
    simpa only [Order.pow w (div_ne_zero (mul_ne_zero (by norm_num : (2:L)≠0) yn) nu),Order.pow w (by norm_num : (2:L)≠0),Order.div w (mul_ne_zero (by norm_num : (2:L)≠0) yn) nu,Order.mul w (by norm_num : (2:L)≠0) yn] using h
  · refine ⟨y,by simp,?_⟩;rw [show D y=j from dy,←map_pow,←map_pow]
    apply (Order.le_iff w (pow_ne_zero _ (div_ne_zero nj yn)) (pow_ne_zero _ (by norm_num : (2:L)≠0))).1
    simpa only [Order.pow w (div_ne_zero nj yn),Order.pow w (by norm_num : (2:L)≠0),Order.div w nj yn] using h

theorem divisor (v:AbsoluteValue F ℝ) (v2:v 2=(2:ℝ)⁻¹) (na:IsNonarchimedean v)
    (grid:∀ a:F,a≠0 → ∃ n:ℤ,v a=(v 2)^n) (D:Derivation F L L) (p u y:L)
    (coef:p=0 ∨ p=4) (tu:Transcendental F u) (eq:y^2=u^3+3*u^2+p*u+2)
    (du:D u=2*y) (dy:D y=3*u^2+6*u+p) :
    ∃ (O:ValuationSubring (AlgebraicClosure L)) (g:O.ValueGroup),
      let w:=O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^6 ∧ (∀ a:F,w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      ∀ f∈IntermediateField.adjoin F {u+1,y}, w (D f/f)≤g^5 := by
  let T:=u^3/4;let S:=(F⟮T⟯).toSubfield
  let t:S:=⟨T,IntermediateField.mem_adjoin_simple_self F T⟩
  let P:S[X]:=X^3-C (4*t)
  have rel:aeval u P=0:=by simp only [P,map_sub,map_pow,aeval_X,aeval_C];change u^3-4*(u^3/4)=0;ring
  have mon:P.Monic:=by dsimp [P];monicity!
  have deg:P.natDegree=3:=by dsimp [P];compute_degree!
  have tr:=gauss_parameter tu P mon.ne_zero rel
  obtain ⟨O,g,gp,gl,vv,H⟩:=Native.scaled_gauss v na T tr (2:F) (by norm_num) (by rw [v2];norm_num) 6 (by decide)
  let w:=O.valuation.comap (algebraMap L (AlgebraicClosure L))
  change w (algebraMap F L 2)=g^6 at vv;rw [map_ofNat] at vv
  have vt:=gauss_unit w H
  have v4:w (4:L)=g^12:=by rw [show (4:L)=2^2 by norm_num,map_pow,vv,←pow_mul]
  have sm : w 2<1:=vv ▸ pow_lt_one₀ gp.le gl (by decide)
  have v3:w (3:L)=1:=by rw [show (3:L)=1+2 by norm_num,w.map_add_eq_of_lt_left (by simpa using sm),map_one]
  have vu:w u=g^4:=by apply (pow_left_inj₀ zero_le zero_le (by decide : 3≠0)).1;rw [←map_pow,show u^3=4*T by dsimp [T];ring,map_mul,v4,vt,mul_one,←pow_mul]
  have vp:w p≤g^12:=by rcases coef with h|h <;> simp [h,v4]
  have lt {a b:ℕ} (h:a<b):g^b<g^a:=pow_right_strictAnti₀ gp gl h
  have vpU:w (p*u)<g^6:=by rw [map_mul,vu];exact (mul_le_mul_left vp _).trans_lt (by rw [←pow_add];exact lt (by decide))
  have low:w (u^3+3*u^2+p*u)<g^6:=by
    apply w.map_add_lt _ vpU;apply w.map_add_lt <;> simp only [map_pow,map_mul,vu,v3,one_mul,←pow_mul] <;> apply lt <;> decide
  have vy:w y=g^3:=by apply (pow_left_inj₀ zero_le zero_le (by decide : 2≠0)).1;rw [←map_pow,eq,w.map_add_eq_of_lt_right (by rwa [vv]),vv,←pow_mul]
  have bu:bounded w D (g^5) u:=by unfold bounded;rw [du,map_mul,vv,vy,vu,←pow_add,←pow_add]
  have by':bounded w D (g^5) y:=by
    unfold bounded;rw [dy,vy,←pow_add];apply (w.map_add ..).trans;apply max_le _ (vp.trans (lt (by decide)).le)
    apply (w.map_add ..).trans;rw [show (6:L)=2*3 by norm_num,map_mul,map_mul,map_mul,map_pow,v3,vv,vu,one_mul,mul_one,←pow_add,←pow_mul];exact max_le le_rfl (lt (by decide)).le
  have bt:=bounded_div w D (g^5) (bounded_pow w D _ bu 3) (show bounded w D (g^5) (4:L) by simp [bounded,show D (4:L)=0 from D.map_natCast 4])
  have lay:=gauss_layer w D (g^5) na H g gp.ne' 6 (gauss_grid w v T H 2 g 6 (by simpa only [map_ofNat] using vv) grid) (by simpa only [bounded,vt,mul_one] using (show bounded w D (g^5) T from bt))
  have st:=adjoin_layer w D (g^5) g gp gl S 3 6 2 4 lay u bu (by simpa using vu) P mon deg (by decide) rel (by intros;omega) (fun i n => ⟨3*n+2*i,by ring⟩)
  let S₁:=(S⟮u⟯).toSubfield;let a:S₁:=⟨u,IntermediateField.mem_adjoin_simple_self S u⟩
  let b:S₁:=⟨p,by rcases coef with h|h <;> simp [h]⟩
  let Q:S₁[X]:=X^2-C (a^3+3*a^2+b*a+2)
  have eq':aeval y Q=0:=by simp only [Q,map_sub,map_pow,aeval_X,aeval_C];exact sub_eq_zero.mpr eq
  have last:=adjoin_layer w D (g^5) g gp gl S₁ 2 2 1 3 st y by' (by simpa using vy) Q (by dsimp [Q];monicity!) (by dsimp [Q];compute_degree!) (by decide) eq' (by intros;omega) (fun i n=>⟨2*n+i*3,by ring⟩)
  let S₂:=(S₁⟮y⟯).toSubfield
  have inc {a:L} (h:a∈S₁):a∈S₂:=(S₁⟮y⟯).algebraMap_mem ⟨a,h⟩
  let M:IntermediateField F L:={ S₂ with algebraMap_mem' c:=inc ((S⟮u⟯).algebraMap_mem ⟨_,(F⟮T⟯).algebraMap_mem c⟩) }
  have sub:IntermediateField.adjoin F {u+1,y}≤M:=by apply IntermediateField.adjoin_le_iff.mpr;intro c hc;rcases hc with h|h;exact h ▸ inc (S₁.add_mem a.property S₁.one_mem);exact (Set.mem_singleton_iff.mp h) ▸ (IntermediateField.mem_adjoin_simple_self S₁ y)
  refine ⟨O,g,gp,gl,vv,fun c => ?_,fun c hc => log_bound w D _ (last c (sub hc)).1⟩
  simpa only [map_one] using gauss_constants w H c 1
end Wave17.M94.Control
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped LaurentSeries IntermediateField
namespace Wave17.M94.Control
open Wave16.M93.Native SharpMordellConjecture.Arithmetic
abbrev Q₂ := ℚ_[2]

theorem threshold (B C:Q₂) (model:(B=1 ∧ C=0) ∨ (B= -3 ∧ C=4)) (m k : ℕ) :
    let x := Wave16.M93.Stratum.chartX Q₂
    let y := Wave16.M93.Stratum.chartY B C
    let v := NormedField.toAbsoluteValue Q₂
    (MilnorWood.IsIntegralForm m (ring x y) ((2:Q₂⸨X⸩)^k*differential x y^m) v ↔ 5*m≤6*k) ∧
    (logTest x y m (2^k) v ↔ 5*m≤6*k) := by
  let x := Wave16.M93.Stratum.chartX Q₂
  let y := Wave16.M93.Stratum.chartY B C
  let v := NormedField.toAbsoluteValue Q₂
  let : CharZero Q₂⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=Q₂)).injective
  obtain ⟨eq,yn,xn⟩ := Wave16.M93.Stratum.laurent_model B C
  change y^2=x^3+algebraMap Q₂ Q₂⸨X⸩ B*x+algebraMap Q₂ Q₂⸨X⸩ C at eq
  let D := scaleD (differential x y)⁻¹ (seriesD Q₂)
  obtain ⟨fn,dx,dy⟩ := normalized B C x y eq yn xn
  let u:=x-1
  let p:=algebraMap Q₂ Q₂⸨X⸩ B+3
  have du:D u=2*y:=by simpa only [u,map_sub,D.map_one_eq_zero,sub_zero] using (show D x=2*y from dx)
  have tu:=transcendental_of_deriv (algebraD D) (u:=u) (du.trans_ne (mul_ne_zero (by norm_num) yn))
  have uc:u+1=x:=by dsimp [u];ring
  have cf:p=0 ∨ p=4:=by rcases model with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [p,map_ofNat]
  have cr:y^2=u^3+3*u^2+p*u+2:=by rcases model with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp only [u,p] <;> simp only [map_one,map_zero,map_neg,map_ofNat] at eq ⊢ <;> linear_combination eq
  have dy':D y=3*u^2+6*u+p:=by rw [dy];dsimp only [u,p];ring
  have v2 : v 2=2⁻¹ := Padic.norm_p
  have na : IsNonarchimedean v := fun a b => Padic.nonarchimedean a b
  have grid (a:Q₂) (an:a≠0) : ∃ n:ℤ,v a=(v 2)^n := by
    refine ⟨a.valuation,?_⟩
    change ‖a‖=‖(2:Q₂)‖^a.valuation
    rw [Padic.norm_eq_zpow_neg_valuation an,show ‖(2:Q₂)‖=2⁻¹ from Padic.norm_p,inv_zpow'];norm_num [zpow_neg]
  have I : MilnorWood.IsIntegralForm m (ring x y) ((2:Q₂⸨X⸩)^k*differential x y^m) v ↔ 5*m≤6*k := by
    constructor
    · intro test;by_contra! bad
      obtain ⟨O,g,gp,gl,vv,restrict,rates⟩ := divisor v v2 na grid (L:=Q₂⸨X⸩) (algebraD D) p u y cf tu cr du dy'
      rw [uc] at rates
      let w := O.valuation.comap (algebraMap Q₂⸨X⸩ (AlgebraicClosure Q₂⸨X⸩))
      apply Native.reject x y m _ v w restrict fn (g^5) rates _ test
      change (g^5)^m < w ((2:Q₂⸨X⸩)^k)
      rw [map_pow,vv,←pow_mul,←pow_mul];exact pow_right_strictAnti₀ gp gl bad
    · intro ok
      have proof := Native.witness v x y m ((2:Q₂)^k) fn
      simp only [map_pow,map_ofNat] at proof
      apply proof;intro O base
      have small := Native.small_two v (by rw [v2];norm_num) O base
      obtain ⟨a,ha,le⟩ := cover O.valuation small (algebraD D) p u y cf tu yn cr du dy'
      let S := field x y
      have mx : x∈S := IntermediateField.subset_adjoin _ _ (by simp)
      have my : y∈S := IntermediateField.subset_adjoin _ _ (by simp)
      have mem : a∈S := by
        rcases ha with h|h
        · exact h ▸ S.sub_mem mx S.one_mem
        · exact (Set.mem_singleton_iff.mp h) ▸ my
      exact ⟨a,mem,by exact Native.powers small.le (by decide) le ok⟩
  exact ⟨I,⟨fun h => I.1 (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using Wave16.M93.Native.integral_of_logarithmic x y m (2^k) v h),
    fun h => Wave16.M93.Native.logarithmic_of_integral B C x y eq yn xn m (2^k) v (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using I.2 h)⟩⟩
end Wave17.M94.Control
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Wave17.M94.Isogeny
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable {K:Type*} [Field K] [CharZero K]
def model (a:K) : WeierstrassCurve K := ⟨0,0,0,a,0⟩
omit [CharZero K] in
private theorem eqn (a x y:K) : (model a).toAffine.Equation x y ↔ y^2=x^3+a*x := by simp [Affine.equation_iff,model]
private theorem ns (a:K) (an:a≠0) {x y:K} (c:y^2=x^3+a*x) : (model a).toAffine.Nonsingular x y := by
  apply ((model a).toAffine.equation_iff_nonsingular_of_Δ_ne_zero _).1 ((eqn ..).2 c)
  change (model a).Δ≠0;simpa [model,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈] using (show -(64*a^3)≠0 from neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ an)))
omit [CharZero K] in
private theorem image_eq (a x y:K) (xn:x≠0) (c:y^2=x^3+a*x) : (y*(1-a/x^2))^2=(x+a/x)^3+(-4*a)*(x+a/x) := by field_simp [xn];linear_combination (x^2-a)^2*c
private def affineImage (a:K) (an:a≠0) (x y:K) (c:y^2=x^3+a*x) : (model (-4*a)).toAffine.Point := by
  classical
  exact if xn:x=0 then 0 else .some _ _ (ns _ (mul_ne_zero (by norm_num) an) (image_eq a x y xn c))
private theorem image_nonzero (a:K) (an:a≠0) (x y:K) (c:y^2=x^3+a*x) (xn:x≠0) :
    affineImage a an x y c=.some _ _ (ns _ (mul_ne_zero (by norm_num) an) (image_eq a x y xn c)) := by simp [affineImage,xn]
private theorem image_neg (a:K) (an:a≠0) (x y:K) (c:y^2=x^3+a*x) : affineImage a an x (-y) (by simpa using c)= -affineImage a an x y c := by
  by_cases xn:x=0
  · simp [affineImage,xn]
  · rw [image_nonzero _ _ _ _ _ xn,image_nonzero _ _ _ _ _ xn,Point.neg_some];simp [Affine.negY,model]

def pointMap (a:K) (an:a≠0) : (model a).toAffine.Point → (model (-4*a)).toAffine.Point
  | .zero => 0
  | .some x y h => affineImage a an x y ((eqn ..).1 h.1)

variable [DecidableEq K]

private theorem triple (a x z r l b:K)
    (ex:(l*x+b)^2=x^3+a*x) (ez:(l*z+b)^2=z^3+a*z) (er:(l*r+b)^2=r^3+a*r)
    (an:a≠0) (sum:x+z+r=l^2) (pair:x*z+z*r+r*x=a-2*l*b) :
    (.some x (l*x+b) (ns a an ex) : (model a).toAffine.Point)+Point.some z (l*z+b) (ns a an ez)+Point.some r (l*r+b) (ns a an er)=0 := by
  let W:=(model a).toAffine
  have tan (h:x=z) : 2*(l*x+b)*l=3*x^2+a:=by rw [←h] at pair sum;linear_combination pair-2*x*sum
  have nv:¬(x=z ∧ l*x+b=W.negY z (l*z+b)):=by
    rintro ⟨rfl,h⟩;simp [W,model,Affine.negY] at h
    have yy:l*x+b=0:=by linear_combination h/2
    have dc:=tan rfl;rw [yy,mul_zero,zero_mul] at dc
    have nn:=(Affine.nonsingular_iff' ..).1 (ns a an ex)
    simp [model,yy,←dc] at nn
  have slope:W.slope x z (l*x+b) (l*z+b)=l:=by
    by_cases h:x=z
    · rw [W.slope_of_Y_ne h (fun n=>nv ⟨h,n⟩)];simp only [W,model,Affine.negY,zero_mul,mul_zero,add_zero,sub_zero,sub_neg_eq_add]
      apply (div_eq_iff (by intro zero;apply nv;refine ⟨h,?_⟩;rw [←h];change l*x+b= -(l*x+b)-0*x-0;linear_combination zero)).2
      linear_combination -(tan h)
    · rw [W.slope_of_X_ne h];field_simp [sub_ne_zero.mpr h];ring
  apply eq_neg_iff_add_eq_zero.mp
  rw [Point.add_some nv,Point.neg_some]
  simp only [Point.some.injEq]
  change W.addX x z (W.slope x z _ _)=r ∧ W.addY x z (l*x+b) (W.slope x z _ _)=W.negY r (l*r+b)
  rw [slope];simp only [W,model,Affine.addX,Affine.addY,Affine.negAddY,Affine.negY,zero_mul,add_zero,sub_zero];constructor
  · linear_combination -sum
  · linear_combination l*sum

private theorem line_image (a:K) (an:a≠0) (x z r l b:K)
    (ex:(l*x+b)^2=x^3+a*x) (ez:(l*z+b)^2=z^3+a*z) (er:(l*r+b)^2=r^3+a*r)
    (sum:x+z+r=l^2) (pair:x*z+z*r+r*x=a-2*l*b) (prod:x*z*r=b^2) :
    affineImage a an x (l*x+b) ex+affineImage a an z (l*z+b) ez+affineImage a an r (l*r+b) er=0 := by
  by_cases bn:b=0
  · subst b
    have cancel (i j:K) (ei:(l*i+0)^2=i^3+a*i) (ej:(l*j+0)^2=j^3+a*j) (ij:i*j=a) :
        affineImage a an i (l*i+0) ei+affineImage a an j (l*j+0) ej=0:=by
      have ne:=mul_ne_zero_iff.mp (ij.trans_ne an)
      apply eq_neg_iff_add_eq_zero.mp;rw [image_nonzero _ _ _ _ _ ne.1,image_nonzero _ _ _ _ _ ne.2,Point.neg_some];simp only [Point.some.injEq,model,Affine.negY,zero_mul,sub_zero,add_zero]
      rw [←ij];constructor <;> field_simp [ne.1,ne.2] <;> ring
    simp only [zero_pow (by decide : 2≠0),mul_eq_zero] at prod
    rcases prod with (h|h)|h
    · subst x
      rw [show affineImage a an 0 (l*0+0) ex=0 by simp [affineImage],zero_add];apply cancel;simpa using pair
    · subst z;rw [show affineImage a an 0 (l*0+0) ez=0 by simp [affineImage],add_zero];apply cancel;simpa [mul_comm] using pair
    · subst r;rw [show affineImage a an 0 (l*0+0) er=0 by simp [affineImage],add_zero];apply cancel;simpa using pair
  have nz:=mul_ne_zero_iff.mp (prod.trans_ne (pow_ne_zero _ bn));have ne:=mul_ne_zero_iff.mp nz.1
  let X (x:K):=x+a/x;let S:=l-a/b;let B:=b+a*l^2/b
  have imageLine (i:K) (e:(l*i+b)^2=i^3+a*i) (in':i≠0) : (l*i+b)*(1-a/i^2)=S*X i+B:=by
    dsimp [S,X,B];field_simp [bn,in'];linear_combination -a*e
  have first:X x+X z+X r=x+z+r+a*(x*z+z*r+r*x)/(x*z*r):=by dsimp [X];field_simp [ne.1,ne.2,nz.2];ring
  have second:X x*X z+X z*X r+X r*X x=(x*z+z*r+r*x)+a*((x+z+r)*(x*z+z*r+r*x)/(x*z*r)-3)+a^2*(x+z+r)/(x*z*r):=by dsimp [X];field_simp [ne.1,ne.2,nz.2];ring
  have target (i:K) (e:(l*i+b)^2=i^3+a*i) (n:i≠0) : (S*X i+B)^2=(X i)^3+(-4*a)*X i:=by rw [←imageLine i e n];exact image_eq a i _ n e
  have H:=triple (-4*a) (X x) (X z) (X r) S B (target x ex ne.1) (target z ez ne.2) (target r er nz.2) (mul_ne_zero (by norm_num) an)
    (by rw [first,sum,pair,prod];dsimp [S];field_simp [bn];ring) (by rw [second,sum,pair,prod];dsimp [S,B];field_simp [bn];ring)
  rw [image_nonzero _ _ _ _ _ ne.1,image_nonzero _ _ _ _ _ ne.2,image_nonzero _ _ _ _ _ nz.2]
  convert H using 3 <;> first | rfl | (congr 1; exact imageLine _ (by assumption) (by first | exact ne.1 | exact ne.2 | exact nz.2))
omit [DecidableEq K] in
private theorem affineImage_congr (a:K) (an:a≠0) {x y z v:K} (ex:y^2=x^3+a*x)
    (ez:v^2=z^3+a*z) (X:x=z) (Y:y=v) : affineImage a an x y ex=affineImage a an z v ez := by
  subst z;subst v;rfl

theorem pointMap_add (a:K) (an:a≠0) (P Q:(model a).toAffine.Point) :
    pointMap a an (P+Q)=pointMap a an P+pointMap a an Q := by
  cases P with
  | zero => change pointMap a an (0+Q)=0+pointMap a an Q; rw [zero_add,zero_add]
  | some x y hx =>
    cases Q with
    | zero => change pointMap a an (Point.some _ _ hx+0)=pointMap a an (Point.some _ _ hx)+0; rw [add_zero,add_zero]
    | some z v hz =>
      let W:=(model a).toAffine
      have ex: y^2=x^3+a*x:=(eqn ..).1 hx.1
      have ez: v^2=z^3+a*z:=(eqn ..).1 hz.1
      by_cases vert:x=z ∧ y=W.negY z v
      · obtain ⟨rfl,e⟩:=vert
        rw [Point.add_of_Y_eq rfl e]
        change 0=affineImage a an x y ex+affineImage a an x v ez
        have E:y= -v:=by simpa only [W,model,Affine.negY,zero_mul,sub_zero] using e
        rw [affineImage_congr a an ex (by simpa using ez : (-v)^2=x^3+a*x) rfl E,image_neg a an x v ez,neg_add_cancel]
      let l:=W.slope x z y v
      let b:=y-l*x
      let r:=l^2-x-z
      have ly:l*x+b=y:=by dsimp [b];ring
      have same (h:x=z) : y=v := by
        have p:(y-v)*(y+v)=0:=by rw [←h] at ez;linear_combination ex-ez
        rcases mul_eq_zero.mp p with p|p
        · exact sub_eq_zero.mp p
        · exfalso;apply vert;refine ⟨h,?_⟩;change y= -v-0*z-0;linear_combination p
      have lv:l*z+b=v:=by
        by_cases h:x=z
        · rw [←h,ly,same h]
        · dsimp [b,l];rw [W.slope_of_X_ne h];field_simp [sub_ne_zero.mpr h];ring
      have sum:x+z+r=l^2:=by dsimp [r];ring
      have ex':(l*x+b)^2=x^3+a*x:=ly ▸ ex
      have ez':(l*z+b)^2=z^3+a*z:=lv ▸ ez
      have pair:x*z+z*r+r*x=a-2*l*b:=by
        by_cases h:x=z
        · have yn:y≠0:=by intro zero;apply vert;refine ⟨h,?_⟩;rw [←same h,zero];simp [W,model,Affine.negY]
          have tan : l*(2*y)=3*x^2+a:=by
            dsimp [l];rw [W.slope_of_Y_ne h (fun he=>vert ⟨h,he⟩)]
            simp only [W,model,Affine.negY,zero_mul,mul_zero,add_zero,sub_zero,sub_neg_eq_add]
            rw [←two_mul,div_mul_cancel₀ _ (mul_ne_zero (by norm_num) yn)]
          rw [←h] at sum ⊢;dsimp [b];linear_combination 2*x*sum+tan
        · apply mul_left_cancel₀ (sub_ne_zero.mpr h)
          linear_combination ex'-ez'+(x^2-z^2)*sum
      have prod:x*z*r=b^2:=by linear_combination x*pair-ex'-x^2*sum
      have er:(l*r+b)^2=r^3+a*r:=by linear_combination -r^2*sum+r*pair-prod
      have H:=line_image a an x z r l b ex' ez' er sum pair prod
      rw [affineImage_congr a an ex' ex rfl ly,affineImage_congr a an ez' ez rfl lv] at H
      rw [Point.add_some vert]
      simp only [pointMap]
      rw [eq_neg_of_add_eq_zero_left H,←image_neg]
      apply affineImage_congr
      · change W.addX x z l=r;simp [W,model,Affine.addX,r]
      · change W.addY x z y l= -(l*r+b);simp [W,model,Affine.addY,Affine.negAddY,Affine.negY,Affine.addX,r,b];ring

def quotientHom (a:K) (an:a≠0) : (model a).toAffine.Point →+ (model (-4*a)).toAffine.Point where
  toFun := pointMap a an
  map_zero' := rfl
  map_add' := pointMap_add a an

def zeroPoint (a:K) (an:a≠0) : (model a).toAffine.Point := Point.some 0 0 (ns a an (by ring))

theorem quotient_kernel (a:K) (an:a≠0) (P:(model a).toAffine.Point) :
    quotientHom a an P=0 ↔ P=0 ∨ P=zeroPoint a an := by
  cases P with
  | zero => exact ⟨fun _=>Or.inl rfl,fun _=>rfl⟩
  | some x y h =>
    change affineImage a an x y ((eqn ..).1 h.1)=0 ↔ _
    by_cases xn:x=0
    · subst x;have yy:y=0:=by have e:=(eqn ..).1 h.1;simp at e;exact e
      subst y;simp [affineImage,zeroPoint]
    · rw [image_nonzero _ _ _ _ _ xn];simp [zeroPoint,xn]

theorem torsion_point_double (a:K) (an:a≠0) : (2:ℕ) • zeroPoint a an=0 := by
  rw [two_nsmul]
  exact Point.add_of_Y_eq rfl (by simp [model,Affine.negY])

theorem geometric_surjectivity [IsAlgClosed K] (a:K) (an:a≠0) : Function.Surjective (quotientHom a an) := by
  rintro (_ | ⟨X,Y,p⟩)
  · exact ⟨0,map_zero _⟩
  have curve: Y^2=X^3+(-4*a)*X:=(eqn ..).1 p.1
  obtain ⟨d,hd⟩:=IsAlgClosed.exists_pow_nat_eq (X^2-4*a) (by decide : 0<2)
  let x:K:=(X+d)/2
  have rel : x^2-X*x+a=0 := by dsimp [x];linear_combination hd/4
  have nx:x≠0:=by rintro h;apply an;simpa only [h,zero_pow (by decide : 2≠0),mul_zero,sub_zero,zero_add] using rel
  have imX:x+a/x=X:=by field_simp [nx];linear_combination rel
  obtain ⟨y,hy⟩:=IsAlgClosed.exists_pow_nat_eq (x^3+a*x) (by decide : 0<2)
  have eyi:=(image_eq a x y nx hy);rw [imX,←curve] at eyi
  have split : y*(1-a/x^2)=Y ∨ y*(1-a/x^2)= -Y := by
    have h:(y*(1-a/x^2)-Y)*(y*(1-a/x^2)+Y)=0:=by linear_combination eyi
    exact (mul_eq_zero.mp h).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have build (z:K) (cz:z^2=x^3+a*x) (eq:z*(1-a/x^2)=Y) : ∃ Q,quotientHom a an Q=Point.some X Y p:=by
    refine ⟨Point.some x z (ns a an cz),?_⟩
    change affineImage a an x z cz=_
    rw [image_nonzero _ _ _ _ _ nx];exact Point.some.injEq .. |>.mpr ⟨imX,eq⟩
  rcases split with he|he
  · exact build y hy he
  · apply build (-y) (by simpa using hy);linear_combination -he

/-- Coordinatewise action on the model by a field automorphism fixing its coefficient. -/
def transportPoint (a:K) (an:a≠0) (σ:K ≃+* K) (fixed:σ a=a) : (model a).toAffine.Point → (model a).toAffine.Point
  | .zero => 0
  | .some x y h => .some (σ x) (σ y) (ns _ an (by
      have e:=congrArg σ ((eqn ..).1 h.1);simpa only [map_pow,map_add,map_mul,fixed] using e))

theorem quotient_equivariant (a:K) (an:a≠0) (σ:K ≃+* K) (h:σ a=a) (P:(model a).toAffine.Point) :
    quotientHom a an (transportPoint a an σ h P)=
      transportPoint (-4*a) (mul_ne_zero (by norm_num) an) σ (by rw [map_mul,map_neg,map_ofNat,h]) (quotientHom a an P) := by
  cases P with
  | zero => rfl
  | some x y hy =>
    have c:y^2=x^3+a*x:=(eqn ..).1 hy.1
    have e:(σ y)^2=(σ x)^3+a*σ x:=by simpa only [map_pow,map_add,map_mul,h] using congrArg σ c
    change affineImage a an (σ x) (σ y) e=transportPoint _ _ _ _ (affineImage a an x y c)
    by_cases n:x=0
    · subst x;simp [affineImage,transportPoint]
    · rw [image_nonzero _ _ _ _ _ n,image_nonzero _ _ _ _ _ ((map_ne_zero _).2 n)]
      simp only [transportPoint,map_add,map_div₀,map_mul,map_pow,map_sub,map_one,h]

theorem transport_add (a:K) (an:a≠0) (σ:K ≃+* K) (f:σ a=a) (P Q:(model a).toAffine.Point) :
    transportPoint a an σ f (P+Q)=transportPoint a an σ f P+transportPoint a an σ f Q := by
  cases P with
  | zero => rfl
  | some x y p =>
    cases Q with
    | zero => rfl
    | some z v q =>
      let W:=(model a).toAffine
      have neg (s t:K) : σ (W.negY s t)=W.negY (σ s) (σ t):=by simp [W,model,Affine.negY]
      have cond : (σ x=σ z ∧ σ y=W.negY (σ z) (σ v)) ↔ (x=z ∧ y=W.negY z v):=by rw [←neg,σ.injective.eq_iff,σ.injective.eq_iff]
      by_cases h:x=z ∧ y=W.negY z v
      · rw [Point.add_of_Y_eq h.1 h.2]
        dsimp only [transportPoint];exact (Point.add_of_Y_eq (cond.2 h).1 (cond.2 h).2).symm
      have n:=fun e=>h (cond.1 e)
      have slope:σ (W.slope x z y v)=W.slope (σ x) (σ z) (σ y) (σ v):=by
        by_cases e:x=z
        · rw [W.slope_of_Y_ne e (fun t=>h ⟨e,t⟩),W.slope_of_Y_ne (congrArg σ e) (fun t=>n ⟨congrArg σ e,t⟩)]
          simp only [W,model,zero_mul,mul_zero,add_zero,sub_zero,map_div₀,map_add,map_sub,map_mul,map_pow,map_ofNat,f,Affine.negY,map_neg]
        · rw [W.slope_of_X_ne e,W.slope_of_X_ne (fun bad=>e (σ.injective bad)),map_div₀,map_sub,map_sub]
      rw [Point.add_some h]
      dsimp only [transportPoint]
      rw [Point.add_some n,Point.some.injEq]
      dsimp only [W,model] at slope
      simp [W,model,Affine.addX,Affine.addY,Affine.negY,Affine.negAddY,slope]

def actionHom (a:K) (an:a≠0) (σ:K ≃+* K) (h:σ a=a) : (model a).toAffine.Point →+ (model a).toAffine.Point where
  toFun := transportPoint a an σ h
  map_zero' := rfl
  map_add' := transport_add a an σ h

end Wave17.M94.Isogeny
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Wave17.M94.Isogeny
variable {G H:Type*} [AddCommGroup G] [AddCommGroup H]

private theorem odd_fix (n:ℕ) (hn:Odd n) {s:G} (two:(2:ℕ) • s=0) : n • s=s := by
  obtain ⟨j,rfl⟩:=hn
  rw [add_nsmul,mul_nsmul,two,nsmul_zero,one_nsmul,zero_add]

private theorem torsion_unique (f:G →+ H) (ker:∀ s,f s=0 → (2:ℕ) • s=0)
    {n:ℕ} (odd:Odd n) {p q:G} (hp:n • p=0) (hq:n • q=0) (eq:f p=f q) : p=q := by
  have k:=ker (p-q) (by rw [map_sub,eq,sub_self])
  apply sub_eq_zero.mp
  rw [←odd_fix n odd k,nsmul_sub,hp,hq,sub_self]

private theorem torsion_lift (f:G →+ H) (sur:Function.Surjective f) (ker:∀ s,f s=0 → (2:ℕ) • s=0)
    {n:ℕ} (odd:Odd n) (q:H) (hq:n • q=0) : ∃ p:G,n • p=0 ∧ f p=q := by
  obtain ⟨p,hp⟩:=sur q
  have k:f (n • p)=0:=by rw [map_nsmul,hp,hq]
  refine ⟨p-n • p,?_,?_⟩
  · rw [nsmul_sub,odd_fix n odd (ker _ k),sub_self]
  · rw [map_sub,k,hp,sub_zero]

/-- The inverse limit of the groups of ℓⁱ-torsion points under multiplication by ℓ. -/
def tateModule (G:Type*) [AddCommGroup G] (ℓ:ℕ) : AddSubgroup (ℕ → G) where
  carrier := {p | (∀ i,ℓ^i • p i=0) ∧ ∀ i,ℓ • p (i+1)=p i}
  zero_mem' := ⟨by simp,by simp⟩
  add_mem' := by
    intros p q hp hq;exact ⟨fun i=>by change _ • (p i+q i)=0;rw [nsmul_add,hp.1 i,hq.1 i,add_zero],fun i=>by change ℓ • (p (i+1)+q (i+1))=p i+q i;rw [nsmul_add,hp.2,hq.2]⟩
  neg_mem' := by
    intros p hp;exact ⟨fun i=>by change _ • -(p i)=0;rw [smul_neg,hp.1,neg_zero],fun i=>by change ℓ • -(p (i+1))= -(p i);rw [smul_neg,hp.2]⟩

def onTate (ℓ:ℕ) (f:G →+ H) : tateModule G ℓ →+ tateModule H ℓ where
  toFun p := ⟨fun i=>f (p.val i),⟨fun i=>by rw [←map_nsmul,p.property.1,map_zero],fun i=>by rw [←map_nsmul,p.property.2]⟩⟩
  map_zero' := Subtype.ext (funext fun _=>f.map_zero)
  map_add' p q := Subtype.ext (funext fun i=>f.map_add (p.val i) (q.val i))

theorem odd_tower_bijective (ℓ:ℕ) (odd:Odd ℓ) (f:G →+ H) (sur:Function.Surjective f)
    (ker:∀ s,f s=0 → (2:ℕ) • s=0) : Function.Bijective (onTate ℓ f) := by
  constructor
  · intro p q h
    apply Subtype.ext;funext i
    exact torsion_unique f ker (odd.pow (n:=i)) (p.property.1 i) (q.property.1 i) (congrArg (fun u:tateModule H ℓ=>u.val i) h)
  · intro q
    choose p hp eq using fun i=>torsion_lift f sur ker (odd.pow (n:=i)) (q.val i) (q.property.1 i)
    refine ⟨⟨p,hp,fun i=>?_⟩,Subtype.ext (funext eq)⟩
    refine torsion_unique f ker (odd.pow (n:=i)) ?_ (hp i) ?_
    · rw [←mul_nsmul,←pow_succ',hp]
    · rw [map_nsmul,eq,eq,q.property.2]

variable {K:Type} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- This equivalence on compatible torsion systems is induced term by term by the quotient map. -/
def oddTateEquiv (a:K) (an:a≠0) (ℓ:ℕ) (odd:Odd ℓ) :
    tateModule (model a).toAffine.Point ℓ ≃+ tateModule (model (-4*a)).toAffine.Point ℓ :=
  AddEquiv.ofBijective _ (odd_tower_bijective ℓ odd (quotientHom a an) (geometric_surjectivity a an)
    (fun p hp=>by rcases (quotient_kernel a an p).1 hp with h|h <;> subst p;exact nsmul_zero _;exact torsion_point_double a an))

theorem oddTate_equivariant (a:K) (an:a≠0) (ℓ:ℕ) (odd:Odd ℓ) (σ:K ≃+* K) (fixed:σ a=a)
    (v:tateModule (model a).toAffine.Point ℓ) :
    oddTateEquiv a an ℓ odd (onTate ℓ (actionHom a an σ fixed) v)=
      onTate ℓ (actionHom (-4*a) (mul_ne_zero (by norm_num) an) σ (by rw [map_mul,map_neg,map_ofNat,fixed])) (oddTateEquiv a an ℓ odd v) := by
  apply Subtype.ext;funext i;exact quotient_equivariant a an σ fixed (v.val i)

/-- At each finite level the equivalence both detects equality and commutes
with every scalar residue, which specifies continuity and adic linearity. -/
theorem oddTate_levels (a:K) (an:a≠0) (ℓ:ℕ) (odd:Odd ℓ) (i n:ℕ)
    (p q:tateModule (model a).toAffine.Point ℓ) :
    ((oddTateEquiv a an ℓ odd p).val i=n • (oddTateEquiv a an ℓ odd q).val i) ↔ p.val i=n • q.val i := by
  change quotientHom a an (p.val i)=n • quotientHom a an (q.val i) ↔ _
  rw [←map_nsmul];constructor
  · apply torsion_unique _ _ (odd.pow (n:=i)) (p.property.1 i)
    · rw [smul_comm (ℓ^i) n,q.property.1,nsmul_zero]
    · intro z hz
      rcases (quotient_kernel a an z).1 hz with h|h <;> subst z
      · exact nsmul_zero _
      · exact torsion_point_double a an
  · exact congrArg (quotientHom a an)

end Wave17.M94.Isogeny
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Wave17.M94
namespace Comparison
open Wave16.M93.Native Wave16.M93.Stratum
open SzpiroConjectureSharp.Corollaries.ConductorCount
open SharpMordellConjecture.Arithmetic
open WeierstrassCurve

/-- Two models with the same literal Tate symbol, minimal discriminant order
and conductor have opposite answers to the same sixth-power scalar test. -/
theorem typeII_nonuniform (B C:Models.Z₂) (control:(B=1 ∧ C=0) ∨ (B= -3 ∧ C=4)) :
    let U:VariableChange Models.Z₂:=⟨1,1,0,0⟩
    let E:=short B C
    let x:=chartX Models.Q₂
    let y:=chartY (B:Models.Q₂) (C:Models.Q₂)
    let z:=chartY (2:Models.Q₂) 2
    let v:=NormedField.toAbsoluteValue Models.Q₂
    IsTateForm Models.star .typeII ∧ IsTateForm (U • E) .typeII ∧
      Models.star.Δ.valuation=6 ∧ E.Δ.valuation=6 ∧
      conductorExponent (Models.star.baseChange Models.Q₂)=6 ∧ conductorExponent (E.baseChange Models.Q₂)=6 ∧
      ¬logTest x z 6 (2^5) v ∧ logTest x y 6 (2^5) v := by
  have e:((B:Models.Q₂)=1 ∧ (C:Models.Q₂)=0) ∨ ((B:Models.Q₂)= -3 ∧ (C:Models.Q₂)=4):=by
    rcases control with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  have pass:=(Control.threshold (B:Models.Q₂) (C:Models.Q₂) e 6 5).2.2 (by decide)
  have fail:=mt (TypeII.threshold 6 5).2.1 (by decide)
  exact ⟨Models.star_tate.1,Models.control_symbol B C control,Models.star_tate.2.2.1,(Models.control_conductor B C control).1,
    Models.star_conductor.1,(Models.control_conductor B C control).2.1,fail,pass⟩

open Isogeny
theorem invariant_differential {F L:Type} [Field F] [Field L] [CharZero L] [Algebra F L]
    (x y:L) (yn:y≠0) (nonzero:1+1/x^2≠0) :
    (2*Ycoord x y)⁻¹ • KaehlerDifferential.D F L (Xcoord x)=(2*y)⁻¹ • KaehlerDifferential.D F L x := by
  let δ:=KaehlerDifferential.D F L
  have dx:δ (Xcoord x)=(1+1/x^2) • δ x:=by
    rw [Xcoord,one_div,map_sub,δ.leibniz_inv,neg_smul,sub_neg_eq_add,add_smul,one_smul,one_div,inv_pow]
  change (2*Ycoord x y)⁻¹ • δ (Xcoord x)=(2*y)⁻¹ • δ x
  rw [dx,smul_smul]
  congr 1
  unfold Ycoord
  field_simp [yn,nonzero]

abbrev GeometricField := AlgebraicClosure ℚ_[2]
local instance : DecidableEq GeometricField := Classical.decEq _

/-- Every automorphism of the dyadic algebraic closure over the base commutes
with the full odd Tate-module equivalence, hence so does every inertia subgroup. -/
theorem dyadic_tate (ℓ:ℕ) (odd:Odd ℓ) :
    ∃ e:tateModule (model (-1:GeometricField)).toAffine.Point ℓ ≃+ tateModule (model (4:GeometricField)).toAffine.Point ℓ,
      ∀ (σ:GeometricField ≃ₐ[ℚ_[2]] GeometricField) (p:tateModule (model (-1:GeometricField)).toAffine.Point ℓ),
      e (onTate ℓ (actionHom (-1:GeometricField) (by norm_num) σ.toRingEquiv (by simp)) p)=
      onTate ℓ (actionHom (4:GeometricField) (by norm_num) σ.toRingEquiv (by exact map_ofNat _ 4)) (e p) := by
  have generic (b:GeometricField) (eb:(-4:GeometricField)*(-1)=b) (bn:b≠0) (fixed:∀ σ:GeometricField ≃ₐ[ℚ_[2]] GeometricField, σ b=b) :
      ∃ e:tateModule (model (-1:GeometricField)).toAffine.Point ℓ ≃+ tateModule (model b).toAffine.Point ℓ,
        ∀ (σ:GeometricField ≃ₐ[ℚ_[2]] GeometricField) (p:tateModule (model (-1:GeometricField)).toAffine.Point ℓ),
        e (onTate ℓ (actionHom (-1:GeometricField) (by norm_num) σ.toRingEquiv (by simp)) p)=
        onTate ℓ (actionHom b bn σ.toRingEquiv (fixed σ)) (e p) := by
    subst b
    exact ⟨oddTateEquiv (-1:GeometricField) (by norm_num) ℓ odd,fun σ p=>oddTate_equivariant (-1:GeometricField) (by norm_num) ℓ odd σ.toRingEquiv (by simp) p⟩
  exact generic 4 (by norm_num) (by norm_num) (fun σ=>map_ofNat σ 4)

end Comparison
end Wave17.M94
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped LaurentSeries IntermediateField
namespace Wave17.M94.Native
open Wave16.M93.Native SharpMordellConjecture.Arithmetic
variable {F:Type} [Field F] [CharZero F]

omit [CharZero F] in
private theorem scalar_mono (A:Subalgebra F F⸨X⸩) (η:F⸨X⸩) (v:AbsoluteValue F ℝ) (m:ℕ)
    {a b:F} (bn:b≠0) (cmp:v a≤v b)
    (ok:MilnorWood.IsIntegralForm m A (algebraMap F F⸨X⸩ b*η) v) :
    MilnorWood.IsIntegralForm m A (algebraMap F F⸨X⸩ a*η) v := by
  intro O base
  obtain ⟨u,hu,le⟩:=ok O base
  have ord:O.valuation (algebraMap F F⸨X⸩ a)≤O.valuation (algebraMap F F⸨X⸩ b):=by
    have H:=(O.valuation_le_one_iff _).2 ((base (a/b)).2 (by rw [map_div₀,div_le_one₀ (v.pos bn)];exact cmp))
    rwa [map_div₀,map_div₀,div_le_one₀ (O.valuation.pos_iff.mpr ((map_ne_zero _).2 bn))] at H
  refine ⟨u,hu,le_trans ?_ le⟩
  rw [map_mul,map_mul];exact mul_le_mul_left ord _

omit [CharZero F] in
private theorem extend_abs (v:AbsoluteValue F ℝ) (na:IsNonarchimedean v) :
    ∃ O:ValuationSubring F⸨X⸩,∀ a:F,algebraMap F F⸨X⸩ a∈O ↔ v a≤1 := by
  let w:Valuation F NNReal:={
    toFun a:=⟨v a,v.nonneg a⟩
    map_one':=NNReal.eq (map_one v)
    map_zero':=NNReal.eq (map_zero v)
    map_mul' a b:=NNReal.eq (map_mul v a b)
    map_add_le_max' a b:=na a b }
  obtain ⟨O,h⟩:=Wave16.M93.ValuedChart.extend_place w (algebraMap F F⸨X⸩)
  refine ⟨O,fun a=>?_⟩
  rw [←O.valuation_le_one_iff]
  have e:O.valuation (algebraMap F F⸨X⸩ a)≤1 ↔ w a≤1:=by simpa only [Valuation.comap_apply,map_one] using (h a 1).symm
  exact e.trans (show w a≤1 ↔ v a≤1 from Iff.rfl)

/-- Saturation by units and the degree-zero test recover the full scalar ideal,
including zero and nonintegral field elements, from all uniformizer powers. -/
theorem all_scalars (π:F) (v:AbsoluteValue F ℝ) (na:IsNonarchimedean v) (tiny:0<v π ∧ v π<1)
    (grid:∀ a:F,a≠0 → ∃ j:ℤ,v a=(v π)^j) (N d:ℕ) (npos:0<N) (dpos:0<d)
    (B C:F) (x y:F⸨X⸩) (eq:y^2=x^3+algebraMap F F⸨X⸩ B*x+algebraMap F F⸨X⸩ C)
    (yn:y≠0) (dx:seriesD F x≠0)
    (powers:∀ m k:ℕ,MilnorWood.IsIntegralForm m (ring x y) (algebraMap F F⸨X⸩ (π^k)*differential x y^m) v ↔ N*m≤d*k)
    (a:F) (m:ℕ) :
    (MilnorWood.IsIntegralForm m (ring x y) (algebraMap F F⸨X⸩ a*differential x y^m) v ↔ (v a)^d≤(v π)^(N*m)) ∧
    (SmoothCurve.IsLogarithmic (algebraMap F (field x y) a • SmoothCurve.power F m (omega x y)) v ↔ (v a)^d≤(v π)^(N*m)) := by
  have I:MilnorWood.IsIntegralForm m (ring x y) (algebraMap F F⸨X⸩ a*differential x y^m) v ↔ (v a)^d≤(v π)^(N*m):=by
    by_cases an:a=0
    · subst a;refine ⟨fun _=>by simp [dpos.ne',tiny.1.le],?_⟩
      intro _ O _;exact ⟨1,one_mem _,by simp⟩
    by_cases hab:v a≤1
    · obtain ⟨j,ej⟩:=grid a an
      have pos:0≤j:=(zpow_right_strictAnti₀ tiny.1 tiny.2).le_iff_ge.mp (by simpa only [zpow_zero,←ej] using hab)
      lift j to ℕ using pos
      rw [zpow_natCast] at ej
      have e:v a=v (π^j):=ej.trans (map_pow v π j).symm
      have pn:π^j≠0:=pow_ne_zero _ ((v.pos_iff).mp tiny.1)
      rw [show MilnorWood.IsIntegralForm m (ring x y) (algebraMap F F⸨X⸩ a*differential x y^m) v ↔ _ from
        ⟨scalar_mono _ _ _ _ an e.ge,scalar_mono _ _ _ _ pn e.le⟩,powers,ej,←pow_mul,(pow_right_strictAnti₀ tiny.1 tiny.2).le_iff_ge,mul_comm j d]
    · have hg:=lt_of_not_ge hab
      have rhs:¬(v a)^d≤(v π)^(N*m):=not_le.mpr ((pow_le_one₀ tiny.1.le tiny.2.le).trans_lt (one_lt_pow₀ hg dpos.ne'))
      rw [iff_false_intro rhs,iff_false]
      intro ok
      by_cases mz:m=0
      · subst m;obtain ⟨O,base⟩:=extend_abs v na;obtain ⟨_,_,le⟩:=ok O base
        apply hab;apply (base a).1;apply (O.valuation_le_one_iff _).1;simpa only [pow_zero,mul_one] using le
      · have one:=scalar_mono _ _ _ _ an (show v (π^0)≤v a by simpa using hg.le) ok
        have bound:=(powers m 0).1 one;rw [mul_zero,Nat.le_zero] at bound
        exact (Nat.mul_ne_zero npos.ne' mz) bound
  exact ⟨I,⟨fun h=>I.1 (integral_of_logarithmic x y m a v h),fun h=>logarithmic_of_integral B C x y eq yn dx m a v (I.2 h)⟩⟩
end Wave17.M94.Native
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open scoped LaurentSeries
namespace Wave17.M94
namespace Quartic
open Wave16.M93.Quartic Wave16.M93.Native Wave16.M93.Stratum SharpMordellConjecture.Arithmetic
theorem full_lattice (a:LocalField₄) (m:ℕ) :
    let x:=chartX LocalField₄
    let y:=chartY (-2:LocalField₄) 0
    (MilnorWood.IsIntegralForm m (ring x y) (algebraMap _ _ a*differential x y^m) localPlace ↔
      (localPlace a)^8≤(localPlace 2)^(7*m)) ∧
    (SmoothCurve.IsLogarithmic (algebraMap LocalField₄ (field x y) a • SmoothCurve.power LocalField₄ m (omega x y)) localPlace ↔ (localPlace a)^8≤(localPlace 2)^(7*m)) := by
  obtain ⟨eq,yn,dx⟩:=laurent_model (-2:LocalField₄) 0
  have h:localPlace localRoot^4=localPlace 2:=by rw [←map_pow,local_fourth_power]
  have v2:localPlace 2=(2:ℝ)⁻¹:=place_two
  have pos:=localPlace.pos (show localRoot≠0 by intro z;have bad:=local_fourth_power;rw [z] at bad;norm_num at bad)
  have sm:localPlace localRoot<1:=by apply lt_of_not_ge;intro H;have e:=one_le_pow₀ H (n:=4);rw [h,v2] at e;norm_num at e
  have out:=Native.all_scalars localRoot localPlace (fun r s=>PadicAlgCl.isNonarchimedean 2 (r:PadicAlgCl 2) (s:PadicAlgCl 2))
    ⟨pos,sm⟩ local_place_discrete 7 2 (by decide) (by decide) _ _ _ _ eq yn dx (fun m k=>(local_threshold m k).1) a m
  have cmp:(localPlace a)^2≤(localPlace localRoot)^(7*m) ↔ (localPlace a)^8≤(localPlace 2)^(7*m):=by
    have step:((localPlace a)^2)^4≤((localPlace localRoot)^(7*m))^4 ↔ (localPlace a)^2≤(localPlace localRoot)^(7*m):=pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide)
    rw [←pow_mul (localPlace a),←pow_mul (localPlace localRoot),mul_comm (7*m) 4,pow_mul (localPlace localRoot) 4,h] at step;exact step.symm
  exact ⟨out.1.trans cmp,out.2.trans cmp⟩

end Quartic
namespace Comparison
open Wave16.M93.Native Wave16.M93.Stratum SharpMordellConjecture.Arithmetic
/-- The two target slopes, including all scalar units and negative valuations. -/
theorem dyadic_scalar_lines (B C:Q₂) (N d:ℕ)
    (model:(B=2 ∧ C=2 ∧ N=7 ∧ d=8) ∨ (B=4 ∧ C=0 ∧ N=5 ∧ d=4))
    (a:Q₂) (m:ℕ) :
    let x:=chartX Q₂
    let y:=chartY B C
    let v:=NormedField.toAbsoluteValue Q₂
    (MilnorWood.IsIntegralForm m (ring x y) (algebraMap _ _ a*differential x y^m) v ↔ ‖a‖^d≤‖(2:Q₂)‖^(N*m)) ∧
    (SmoothCurve.IsLogarithmic (algebraMap Q₂ (field x y) a • SmoothCurve.power Q₂ m (omega x y)) v ↔ ‖a‖^d≤‖(2:Q₂)‖^(N*m)) := by
  let v:=NormedField.toAbsoluteValue Q₂
  have v2:v 2=2⁻¹:=Padic.norm_p
  have grid (b:Q₂) (bn:b≠0):∃ j:ℤ,v b=(v 2)^j:=by
    refine ⟨b.valuation,?_⟩;change ‖b‖=‖(2:Q₂)‖^b.valuation
    rw [Padic.norm_eq_zpow_neg_valuation bn,show ‖(2:Q₂)‖=2⁻¹ from Padic.norm_p,inv_zpow'];norm_num [zpow_neg]
  obtain ⟨eq,yn,dx⟩:=laurent_model B C
  have nn:0<N ∧ 0<d:=by rcases model with ⟨_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩ <;> decide
  apply Native.all_scalars 2 v (fun i j=>Padic.nonarchimedean i j) (by rw [v2];norm_num) grid N d nn.1 nn.2 B C _ _ eq yn dx _ a m
  intro i j
  rcases model with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · simpa only [map_pow,map_ofNat] using (TypeII.threshold i j).1
  · simpa only [map_pow,map_ofNat] using (Target.threshold i j).1
end Comparison
end Wave17.M94
end
end
