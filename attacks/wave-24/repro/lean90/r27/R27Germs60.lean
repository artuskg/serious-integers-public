import R27Surface59
import R27Pencil59
import R27Faces59

/-! ## Quadratic conjugation and finite coefficient arrays -/

noncomputable section
namespace Germs60
open Polynomial Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Slopes where
  c : ℝ
  d : ℝ
  tr : ℚ
  nm : ℚ
  trace : c + d = tr
  norm : c * d = nm
  irr : Irrational c
  ne : c ≠ d

namespace Slopes
variable (B : Slopes)

theorem irr' : Irrational B.d := by
  rintro ⟨r,hr⟩
  apply B.irr
  exact ⟨B.tr-r,by rw [Rat.cast_sub,hr,← B.trace]; ring⟩

def pair (x y : ℝ) : Prop :=
  ∃ p q : ℚ, x = p + (q:ℝ)*B.c ∧ y = p + (q:ℝ)*B.d

theorem rational (r : ℚ) : B.pair r r := ⟨r,0,by simp,by simp⟩
theorem zeros : B.pair 0 0 := by simpa using B.rational 0
theorem slopes : B.pair B.c B.d := ⟨0,1,by simp,by simp⟩

variable {B} {x y z w : ℝ}
theorem pair.swap (h : B.pair x y) : B.pair y x := by
  obtain ⟨p,q,rfl,rfl⟩ := h
  exact ⟨p+q*B.tr,-q,by push_cast; rw [← B.trace]; ring,by push_cast; rw [← B.trace]; ring⟩

theorem pair.add (h : B.pair x y) (g : B.pair z w) : B.pair (x+z) (y+w) := by
  obtain ⟨p,q,rfl,rfl⟩ := h
  obtain ⟨a,b,rfl,rfl⟩ := g
  exact ⟨p+a,q+b,by push_cast; ring,by push_cast; ring⟩

theorem pair.mul (h : B.pair x y) (g : B.pair z w) : B.pair (x*z) (y*w) := by
  obtain ⟨p,q,rfl,rfl⟩ := h
  obtain ⟨a,b,rfl,rfl⟩ := g
  refine ⟨p*a-q*b*B.nm,p*b+q*a+q*b*B.tr,?_,?_⟩ <;>
    push_cast <;> rw [← B.trace,← B.norm] <;> ring

theorem pair.neg (h : B.pair x y) : B.pair (-x) (-y) := by
  simpa using (B.rational (-1)).mul h

theorem pair.eq (h : B.pair x y) (hx : x = 0) : y = 0 := by
  obtain ⟨p,q,hp,hq⟩ := h
  by_cases e : (q:ℝ) = 0
  · rw [e] at hp hq
    simp only [zero_mul,add_zero] at hp hq
    exact hq.trans (hp.symm.trans hx)
  exfalso
  apply B.irr
  exact ⟨-p/q,by push_cast; rw [div_eq_iff e]; linarith⟩

theorem pair.inv (h : B.pair x y) : B.pair x⁻¹ y⁻¹ := by
  obtain ⟨p,q,hp,hq⟩ := h
  let r := p^2 + p*q*B.tr + q^2*B.nm
  have hr : (r:ℝ) = x*y := by
    unfold r
    push_cast
    rw [hp,hq,← B.trace,← B.norm]
    ring
  have s : B.pair x y := ⟨p,q,hp,hq⟩
  by_cases ex : x = 0
  · rw [s.eq ex,ex,inv_zero]
    exact B.zeros
  have ey : y ≠ 0 := fun e => ex (s.swap.eq e)
  have g := (B.rational r⁻¹).mul s.swap
  rw [Rat.cast_inv,hr,show (x*y)⁻¹*y = x⁻¹ by field_simp,
    show (x*y)⁻¹*x = y⁻¹ by field_simp] at g
  exact g

variable (B)
def xx (u v : ℝ) := (B.c*v-B.d*u)/(B.c-B.d)
def yy (u v : ℝ) := (v-u)/(B.c-B.d)

theorem back (x y : ℝ) :
    B.xx (x-B.c*y) (x-B.d*y) = x ∧ B.yy (x-B.c*y) (x-B.d*y) = y := by
  have h := sub_ne_zero.mpr B.ne
  constructor <;> simp only [xx,yy] <;> field_simp <;> ring

theorem forward (u v : ℝ) :
    B.xx u v-B.c*B.yy u v = u ∧ B.xx u v-B.d*B.yy u v = v := by
  have h := sub_ne_zero.mpr B.ne
  constructor <;> simp only [xx,yy] <;> field_simp <;> ring

theorem forms :
    ∃ a b d e, B.pair a b ∧ B.pair d e ∧
      (∀ u v, B.xx u v = a*u+b*v) ∧ (∀ u v, B.yy u v = d*u+e*v) := by
  have h := (B.slopes.add B.slopes.swap.neg).inv
  refine ⟨_,_,_,_,B.slopes.swap.neg.mul h,h.neg,?_,?_⟩
  · intro u v
    rw [xx,show B.d + -B.c = -(B.c + -B.d) by ring,inv_neg,sub_eq_add_neg B.c B.d]
    ring
  intro u v
  rw [yy,show B.d + -B.c = -(B.c + -B.d) by ring,inv_neg,sub_eq_add_neg B.c B.d]
  ring
end Slopes

abbrev Table := ℕ → ℕ → ℝ

def box (m : ℕ) (c : Table) (u v : ℝ) :=
  ∑ i ∈ range m, ∑ h ∈ range m, c i h * u^i * v^h

structure Expansion (B : Slopes) (n : ℕ) (F : ℝ → ℝ → ℝ) where
  c : Table
  vanish : ∀ i h, n < i+h → c i h = 0
  sym : ∀ i h, B.pair (c i h) (c h i)
  value : ∀ m, n < m → ∀ u v, box m c u v = F u v

namespace Expansion
variable {B : Slopes} {n : ℕ} {F G : ℝ → ℝ → ℝ}

def extend (D : Expansion B n F) {k : ℕ} (h : n ≤ k) : Expansion B k F :=
  ⟨D.c,fun i l e => D.vanish i l (lt_of_le_of_lt h e),D.sym,
    fun m e => D.value m (lt_of_le_of_lt h e)⟩

def add (D : Expansion B n F) (E : Expansion B n G) :
    Expansion B n (fun u v => F u v + G u v) where
  c i h := D.c i h + E.c i h
  vanish i h e := by rw [D.vanish i h e,E.vanish i h e,zero_add]
  sym i h := (D.sym i h).add (E.sym i h)
  value m e u v := by
    rw [← D.value m e,← E.value m e]
    simp only [box,add_mul,sum_add_distrib]

def diag (B : Slopes) (r : ℚ) (j : ℕ) :
    Expansion B (2*j) (fun u v => (r:ℝ)*(u*v)^j) where
  c i h := if i=j ∧ h=j then (r:ℝ) else 0
  vanish i h e := ite_eq_right (by omega)
  sym i h := by
    by_cases e : i=j ∧ h=j
    · rw [ite_eq_left e,ite_eq_left e.symm]
      exact B.rational r
    rw [ite_eq_right e,ite_eq_right (mt And.symm e)]
    exact B.zeros
  value m e u v := by
    have lt : j < m := by omega
    simp [box,ite_and,ite_mul,lt,mul_pow,mul_assoc]

def bump (a : ℝ) (c : Table) (i h : ℕ) := if i=0 then 0 else a*c (i-1) h

theorem first (D : Expansion B n F) (a : ℝ) (m : ℕ) (e : n < m) (u v : ℝ) :
    box (m+1) (bump a D.c) u v = a*u*box (m+1) D.c u v := by
  unfold box
  rw [sum_range_succ']
  conv_rhs => arg 2; rw [sum_range_succ]
  simp only [bump,↓reduceIte,zero_mul,sum_const_zero,add_zero,Nat.succ_ne_zero,
    Nat.add_one_sub_one]
  have last : ∀ h, D.c m h = 0 := fun h => D.vanish _ _ (by omega)
  simp only [last,zero_mul,sum_const_zero,add_zero,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun h _ => ?_
  rw [pow_succ]
  ring

theorem second (D : Expansion B n F) (b : ℝ) (m : ℕ) (e : n < m) (u v : ℝ) :
    box (m+1) (fun i h => bump b (Function.swap D.c) h i) u v =
      b*v*box (m+1) D.c u v := by
  unfold box
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range_succ',sum_range_succ _ m]
  have last : D.c i m = 0 := D.vanish _ _ (by omega)
  simp only [bump,↓reduceIte,zero_mul,add_zero,Nat.succ_ne_zero,Nat.add_one_sub_one,
    Function.swap,last,Finset.mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [pow_succ]
  ring

def linear (D : Expansion B n F) {a b : ℝ} (ab : B.pair a b) :
    Expansion B (n+1) (fun u v => F u v * (a*u+b*v)) where
  c i h := bump a D.c i h + bump b (Function.swap D.c) h i
  vanish i h e := by
    simp only [bump,Function.swap]
    simp only [D.vanish (i-1) h (by omega),D.vanish i (h-1) (by omega),mul_zero,ite_self,add_zero]
  sym i h := by
    have rel (i h : ℕ) : B.pair (bump a D.c i h) (bump b (Function.swap D.c) i h) := by
      unfold bump
      split
      · exact B.zeros
      exact ab.mul (D.sym _ _)
    rw [add_comm (bump a D.c h i)]
    exact (rel i h).add (rel h i).swap
  value m e u v := by
    obtain _|m := m
    · omega
    have k : n < m := by omega
    rw [← D.value (m+1) (by omega)]
    have eq : box (m+1) (fun i h => bump a D.c i h + bump b (Function.swap D.c) h i) u v =
        box (m+1) (bump a D.c) u v +
        box (m+1) (fun i h => bump b (Function.swap D.c) h i) u v := by
      simp only [box,add_mul,sum_add_distrib]
    rw [eq,D.first a m k,D.second b m k]
    ring

theorem power (D : Expansion B n F) {a b : ℝ} (ab : B.pair a b) (k : ℕ) :
    Nonempty (Expansion B (n+k) (fun u v => F u v * (a*u+b*v)^k)) := by
  induction k with
  | zero => simp only [Nat.add_zero,pow_zero,mul_one]; exact ⟨D⟩
  | succ k ih =>
    obtain ⟨E⟩ := ih
    simp only [pow_succ,← mul_assoc (F _ _) _ _]
    exact ⟨E.linear ab⟩

theorem monomial (B : Slopes) (r : ℚ) (i h : ℕ) :
    Nonempty (Expansion B (i+h) (fun u v => (r:ℝ) * B.xx u v ^ i * B.yy u v ^ h)) := by
  obtain ⟨a,b,d,e,ab,de,hx,hy⟩ := B.forms
  obtain ⟨E⟩ := (diag B r 0).power ab i
  obtain ⟨J⟩ := E.power de h
  simp only [Nat.mul_zero,Nat.zero_add,pow_zero,mul_one] at J
  simp only [hx,hy]
  exact ⟨J⟩

theorem sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ → ℝ)
    (h : ∀ i ∈ S, Nonempty (Expansion B n (f i))) :
    Nonempty (Expansion B n (fun u v => ∑ i ∈ S, f i u v)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have D := (diag B 0 0).extend (k := n) (by omega)
    simp only [Rat.cast_zero,zero_mul] at D
    simpa using Nonempty.intro D
  | @insert i S hi ih =>
    obtain ⟨D⟩ := h i (mem_insert_self _ _)
    obtain ⟨E⟩ := ih (fun x hx => h x (mem_insert_of_mem hx))
    simp only [Finset.sum_insert hi]
    exact ⟨D.add E⟩
end Expansion
end Germs60
end

/-! ## All translations and their exact support -/

noncomputable section
namespace Germs60
open Polynomial Finset Shears57
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Expansion
variable {B : Slopes} {n : ℕ} {F : ℝ → ℝ → ℝ} (D : Expansion B n F)

def row (h : ℕ) : ℝ[X] := ∑ i ∈ range (n+1), C (D.c i h)*X^i

theorem coeff (h i : ℕ) : (D.row h).coeff i = D.c i h := by
  rw [row,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases e : i < n+1
  · simp [e]
  simp [e,D.vanish i h (by omega)]

theorem degree (h : ℕ) : (D.row h).natDegree ≤ n-h := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [D.coeff,D.vanish _ _ (by omega)]

def entry (r : ℝ) (p : Idx) : ℝ := (taylor r (D.row p.2)).coeff p.1

def support (r : ℝ) :=
  (range (n+1) ×ˢ range (n+1)).filter fun p => D.entry r p ≠ 0

theorem bound (r : ℝ) (i h : ℕ) (e : n < i+h) : D.entry r (i,h) = 0 := by
  by_cases l : h ≤ n
  · exact coeff_eq_zero_of_natDegree_lt (by
      rw [natDegree_taylor]
      exact lt_of_le_of_lt (D.degree h) (by omega))
  have he : D.row h = 0 := by
    ext k
    rw [D.coeff,D.vanish _ _ (by omega),Polynomial.coeff_zero]
  simp [entry,he]

theorem mem (r : ℝ) (i h : ℕ) : (i,h) ∈ D.support r ↔ D.entry r (i,h) ≠ 0 := by
  rw [support,mem_filter,mem_product,mem_range,mem_range]
  refine and_iff_right_of_imp ?_
  intro nz
  have := le_of_not_gt fun e => nz (D.bound r i h e)
  omega

theorem second_le (r : ℝ) (k : ℕ) :
    (D.support r).sup Prod.snd ≤ k ↔ ∀ h, k < h → ∀ i, D.c i h = 0 := by
  rw [Finset.sup_le_iff]
  constructor
  · intro he h lt
    have z : taylor r (D.row h) = 0 := by
      ext i
      rw [Polynomial.coeff_zero]
      by_contra bad
      exact lt.not_ge (he (i,h) ((D.mem r i h).mpr bad))
    have e := taylor_injective r (z.trans (map_zero _).symm)
    intro i
    rw [← D.coeff,e,Polynomial.coeff_zero]
  intro he p hp
  obtain ⟨i,h⟩ := p
  change h ≤ k
  by_contra! bad
  have z : D.row h = 0 := by
    ext w
    rw [D.coeff,he _ bad,Polynomial.coeff_zero]
  exact (D.mem r i h).mp hp (by simp [entry,z])

theorem first_le (r : ℝ) (k : ℕ) :
    (D.support r).sup Prod.fst ≤ k ↔ ∀ h, k < h → ∀ i, D.c i h = 0 := by
  rw [Finset.sup_le_iff]
  constructor
  · intro he h lt i
    apply (D.sym h i).eq
    rw [← D.coeff]
    apply natDegree_le_iff_coeff_eq_zero.mp _ h lt
    rw [← natDegree_taylor (D.row i) r]
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    by_contra bad
    exact hm.not_ge (he (m,i) ((D.mem r m i).mpr bad))
  intro he p hp
  obtain ⟨i,h⟩ := p
  change i ≤ k
  by_contra! bad
  apply (D.mem r i h).mp hp
  apply natDegree_le_iff_coeff_eq_zero.mp _ i bad
  rw [natDegree_taylor]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [D.coeff]
  exact (D.sym h m).eq (he m hm h)

theorem equalAxes (r s : ℝ) : (D.support r).sup Prod.fst = (D.support s).sup Prod.snd :=
  le_antisymm ((D.first_le r _).mpr ((D.second_le s _).mp le_rfl))
    ((D.second_le s _).mpr ((D.first_le r _).mp le_rfl))

theorem expand (r u v : ℝ) :
    poly (D.support r) (D.entry r) u v = F (u+r) v := by
  rw [poly,support,Finset.sum_filter]
  have eq (p : Idx) : (if D.entry r p ≠ 0 then term (D.entry r) u v p else 0) =
      term (D.entry r) u v p := by
    by_cases e : D.entry r p = 0 <;> simp [term,e]
  simp only [eq]
  rw [Finset.sum_product,Finset.sum_comm,← D.value (n+1) (by omega),box,Finset.sum_comm
    (s := range (n+1)) (t := range (n+1)) (f := fun i h => D.c i h * (u+r)^i * v^h)]
  refine sum_congr rfl fun h _ => ?_
  have l := (D.degree h).trans (Nat.sub_le n h)
  have q := Polynomial.taylor_eval r (D.row h) u
  rw [Polynomial.eval_eq_sum_range' (n := n+1) (by rw [natDegree_taylor]; omega),
    Polynomial.eval_eq_sum_range' (n := n+1) (by omega)] at q
  simp only [D.coeff] at q
  simpa only [term,entry,Finset.sum_mul] using congrArg (fun x : ℝ => x * v^h) q

theorem moment (r : ℝ) (j : ℕ) (hj : j ≤ n) (w : ℕ → ℝ) :
    (∑ p ∈ (D.support r).filter (fun p => p.2=j), D.entry r p * w p.1) =
      ∑ i ∈ range (n+1), (taylor r (D.row j)).coeff i * w i := by
  rw [support,Finset.sum_filter,Finset.sum_filter,Finset.sum_product]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · by_cases e : D.entry r (i,j) = 0
    · change _ = D.entry r (i,j) * w i
      simp [e]
    change _ = D.entry r (i,j) * w i
    simp [e]
  intro h _ ne
  simp [ne]

theorem root (r : ℝ) (j : ℕ) (hj : j ≤ n)
    (hs : (∑ p ∈ (D.support r).filter (fun p => p.2=j), D.entry r p) = 0) :
    (D.row j).eval (1+r) = 0 := by
  have m := D.moment r j hj (fun _ => 1)
  have l := D.degree j
  rw [← Polynomial.taylor_eval,Polynomial.eval_eq_sum_range' (n := n+1)
    (by rw [natDegree_taylor]; omega)]
  simpa only [one_pow,mul_one,hs] using m.symm

theorem top {j : ℕ} {F : ℝ → ℝ → ℝ} (E : Expansion B (2*j) F) (r : ℝ)
    (nz : E.c j j ≠ 0) : (j,j) ∈ E.support r := by
  have d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (p := E.row j) (n := j)
    ((E.degree j).trans (by omega)) (by rwa [E.coeff])
  apply (E.mem r j j).mpr
  have eq := Polynomial.coeff_taylor_natDegree r (E.row j)
  rw [Polynomial.leadingCoeff, d, E.coeff] at eq
  exact eq.trans_ne nz

end Expansion
end Germs60
end

/-! ## The homogeneous identity, lower terms and the exceptional quartic -/

noncomputable section
namespace Germs60
open Row27 Seat54 Faces59 Area58 Shears57 Polynomial Finset Filter
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {a b σ α : ℝ} {E : Edge a b} {j : ℕ}

theorem slopesOfPure (sg : σ = 1 ∨ σ = -1) (irr : ∀ r : ℚ, α ≠ (r:ℝ))
    (pure : Pure E σ α j) :
    ∃ (B : Slopes) (A : ℚ), B.c = α*σ ∧ IsAlgebraic ℚ B.c ∧ A ≠ 0 ∧
      ∀ x : ℝ, poly E.face E.c x σ = A * ((x-B.c*σ)*(x-B.d*σ))^j := by
  obtain ⟨hd,_,A,ha,ep⟩ := pure
  let p := minpoly ℚ α
  have hp : p ≠ 0 := by
    intro z
    change p.natDegree = 2 at hd
    rw [z,natDegree_zero] at hd
    contradiction
  have alg : IsAlgebraic ℚ α := ⟨p,hp,minpoly.aeval ℚ α⟩
  have hm : p.Monic := minpoly.monic alg.isIntegral
  let T := p.coeff 1
  let N := p.coeff 0
  have form : ∀ x : ℝ, aeval x p = x^2 + (T:ℝ)*x + N := by
    intro x
    have l := hm.coeff_natDegree
    change p.natDegree = 2 at hd
    rw [hd] at l
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow,hd]
    simp [Finset.sum_range_succ,l,T,N]
    ring
  have zero := form α
  rw [show aeval α p = 0 from minpoly.aeval _ _] at zero
  have hc : Irrational (α*σ) := by
    have i : Irrational α := fun ⟨r,hr⟩ => irr r hr.symm
    rcases sg with rfl|rfl
    · simpa
    simpa using i.neg
  obtain ⟨s,hs⟩ : ∃ s : ℚ, (s:ℝ) = σ := by
    rcases sg with rfl|rfl
    · exact ⟨1,by norm_num⟩
    exact ⟨-1,by norm_num⟩
  have sq : σ^2 = 1 := by rcases sg with rfl|rfl <;> norm_num
  let d := (-T-α)*σ
  have tr : α*σ+d = ((-T*s:ℚ):ℝ) := by unfold d; push_cast; rw [hs]; ring
  have nm : α*σ*d = N := by
    unfold d
    linear_combination (-α*(T+α)) * sq + zero
  have ne : α*σ ≠ d := by
    intro e
    apply hc
    exact ⟨(-T*s)/2,by rw [Rat.cast_div,← tr,e]; norm_num⟩
  let B : Slopes := ⟨α*σ,d,-T*s,N,tr,nm,hc,ne⟩
  refine ⟨B,A,rfl,?_,ha,?_⟩
  · change IsAlgebraic ℚ (α*σ)
    rcases sg with rfl|rfl
    · simpa
    simpa using alg.neg
  intro x
  rw [← E.evaluate,ep,eval_map_algebraMap,map_mul,map_pow,aeval_C]
  change aeval x p ^ j * (A:ℝ) = _
  rw [form,mul_comm]
  have h : x^2+(T:ℝ)*x+N = (x-B.c*σ)*(x-B.d*σ) := by
    change _ = (x-α*σ*σ)*(x-(-T-α)*σ*σ)
    rw [mul_assoc α,mul_assoc (-T-α),← pow_two σ,sq]
    linear_combination -zero
  rw [h]

theorem total (E : Edge a b) (same : a = b) (hb : 1 ≤ b) (wt' : E.w = 2*j*b) :
    (∀ p ∈ E.face, p.1+p.2 = 2*j) ∧ (∀ p ∈ E.rest, p.1+p.2 < 2*j) := by
  have pos : 0 < b := by linarith
  have w (p : Idx) : wt a b p = ((p.1+p.2:ℕ):ℝ)*b := by simp [wt,same,add_mul]
  constructor
  · intro p hp
    have e := (mem_filter.mp hp).2
    rw [w,wt'] at e
    exact_mod_cast mul_right_cancel₀ pos.ne' e
  intro p hp
  obtain ⟨m,t⟩ := mem_filter.mp hp
  have e : wt a b p < E.w := lt_of_le_of_ne (E.mx _ m) t
  rw [w,wt'] at e
  exact_mod_cast (mul_lt_mul_iff_of_pos_right pos).mp e

theorem homogeneous (B : Slopes) (A : ℚ) (sg : σ = 1 ∨ σ = -1)
    (deg : ∀ p ∈ E.face, p.1+p.2 = 2*j)
    (top : ∀ x : ℝ, poly E.face E.c x σ = A * ((x-B.c*σ)*(x-B.d*σ))^j) (x y : ℝ) :
    poly E.face E.c x y = A * ((x-B.c*y)*(x-B.d*y))^j := by
  have aux (z : ℝ) (hz : z ≠ 0) :
      poly E.face E.c x (σ*z) = A * ((x-B.c*(σ*z))*(x-B.d*(σ*z)))^j := by
    calc
      _ = poly E.face E.c (x/z) σ * z^(2*j) := by
        rw [poly,poly,Finset.sum_mul]
        refine sum_congr rfl fun p hp => ?_
        rw [term,term,← deg _ hp,pow_add,mul_pow,div_pow]
        field_simp
      _ = _ := by
        rw [top,pow_mul,mul_assoc,← mul_pow]
        congr 2
        field_simp
  have ss : σ ≠ 0 := by rcases sg with rfl|rfl <;> norm_num
  have regular (w : ℝ) (hw : w ≠ 0) :
      poly E.face E.c x w = A * ((x-B.c*w)*(x-B.d*w))^j := by
    simpa [mul_div_cancel₀ _ ss] using aux (w/σ) (div_ne_zero hw ss)
  have left : Continuous (fun w => poly E.face E.c x w) := by unfold poly term; fun_prop
  have right : Continuous (fun w => (A:ℝ) * ((x-B.c*w)*(x-B.d*w))^j) := by fun_prop
  by_cases e : y = 0
  · subst y
    apply tendsto_nhds_unique (left.continuousWithinAt (s := {0}ᶜ) (x := 0))
    exact (right.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun w hw => (regular w hw).symm)
  exact regular y e

def full (B : Slopes) (E : Edge a b) (u v : ℝ) := poly E.S E.c (B.xx u v) (B.yy u v)

theorem allTerms (B : Slopes) (A : ℚ) (ha : A ≠ 0) (rat : E.RationalCoeffs)
    (hj : 2 ≤ j) (low : ∀ p ∈ E.rest, p.1+p.2 < 2*j)
    (top : ∀ x y, poly E.face E.c x y = A * ((x-B.c*y)*(x-B.d*y))^j) :
    ∃ D : Expansion B (2*j) (full B E), D.c j j = A ∧ D.c j j ≠ 0 := by
  let f := fun p : Idx => fun u v => term E.c (B.xx u v) (B.yy u v) p
  have sub : ∀ p ∈ E.rest, Nonempty (Expansion B (2*j-1) (f p)) := by
    intro p hp
    obtain ⟨r,hr⟩ := rat p (mem_filter.mp hp).1
    obtain ⟨P⟩ := Expansion.monomial B r p.1 p.2
    have := low p hp
    unfold f term
    rw [hr]
    exact ⟨P.extend (by omega)⟩
  obtain ⟨L⟩ := Expansion.sum E.rest f sub
  let D := (Expansion.diag B A j).add (L.extend (k := 2*j) (by omega))
  refine ⟨⟨D.c,D.vanish,D.sym,?_⟩,?_,?_⟩
  · intro m hm u v
    rw [D.value m hm,full,E.split,top,(B.forward u v).1,(B.forward u v).2]
    rfl
  all_goals
    have eq : D.c j j = A := by
      change (if j=j ∧ j=j then (A:ℝ) else 0) + L.c j j = A
      simp [L.vanish j j (by omega)]
    first | exact eq | exact eq.trans_ne (by exact_mod_cast ha)

namespace Expansion
variable {B : Slopes} {F : ℝ → ℝ → ℝ} (D : Expansion B (2*j) F)

theorem algebraic (alg : IsAlgebraic ℚ B.c) (top : D.c j j ≠ 0) (r : ℝ)
    (hs : (∑ p ∈ (D.support r).filter (fun p => p.2=j), D.entry r p) = 0) :
    IsAlgebraic ℚ (r+1) := by
  let K := algebraicClosure ℚ ℝ
  have inside (i) : D.c i j ∈ K := by
    obtain ⟨p,q,h,_⟩ := D.sym i j
    rw [h]
    exact K.add_mem (K.algebraMap_mem p) (K.mul_mem (K.algebraMap_mem q)
      (mem_algebraicClosure_iff.mpr alg))
  let P : Polynomial K := ∑ i ∈ range (2*j+1), C (⟨D.c i j,inside i⟩ : K) * X^i
  have eq : P.map (algebraMap K ℝ) = D.row j := by
    simp only [P,row,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X]
    rfl
  have nz : P ≠ 0 := by
    intro z
    apply top
    rw [← D.coeff,← eq,z,Polynomial.map_zero,Polynomial.coeff_zero]
  apply IsAlgebraic.restrictScalars ℚ (S := K)
  refine ⟨P,nz,?_⟩
  rw [← eval_map_algebraMap,eq,add_comm]
  exact D.root r j (by omega) hs

end Expansion

theorem clearTwo (p q : ℚ) :
    ∃ (H : ℝ) (h i k : ℤ), 0 < H ∧ H = h ∧ H*p = i ∧ H*q = k := by
  have h : (p.den:ℝ) ≠ 0 := by exact_mod_cast p.den_ne_zero
  have k : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  refine ⟨(p.den:ℝ)*q.den,p.den*q.den,p.num*q.den,q.num*p.den,?_,?_,?_,?_⟩
  · have a := p.den_pos
    have b := q.den_pos
    positivity
  · push_cast; rfl
  · rw [Rat.cast_def]; push_cast; field_simp
  rw [Rat.cast_def]; push_cast; field_simp

theorem Slopes.make (B : Slopes) :
    ∃ P : PairData, P.c = B.c ∧ P.c' = B.d ∧ P.r = 0 ∧ P.t = 0 := by
  obtain ⟨H,h,i,k,pos,eq,tr,nm⟩ := clearTwo B.tr B.nm
  exact ⟨⟨B.c,B.d,B.irr,B.irr',B.ne,0,0,H,pos,⟨i,by rw [B.trace,tr]⟩,
    ⟨k,by rw [B.norm,nm]⟩,h,eq⟩,rfl,rfl,rfl,rfl⟩

theorem clearedShift (B : Slopes) (P : PairData) (hc : P.c = B.c) (hd : P.c' = B.d)
    (G : Lattice) {ρ τ : ℝ} (pair : B.pair ρ τ) :
    ∃ L : ℝ, 0 < L ∧ ∀ z, ∃ i : ℤ,
      L * (((G.p z).1-B.c*(G.p z).2-ρ)*((G.p z).1-B.d*(G.p z).2-τ)) = i := by
  obtain ⟨p,q,rfl,rfl⟩ := pair
  obtain ⟨H,k,a,b,pos,eq,hp,hq⟩ := clearTwo p q
  obtain ⟨l,hl⟩ := P.int
  obtain ⟨t,ht⟩ := P.tr
  obtain ⟨n,hn⟩ := P.nm
  rw [hc,hd] at ht hn
  have gd := G.hd
  have ph := P.hh
  refine ⟨P.H*(H*G.D)^2,by positivity,fun z => ?_⟩
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,_⟩ := G.mesh _ (Set.mem_range_self z)
  let X : ℤ := k*x-G.D*a
  let Y : ℤ := k*y+G.D*b
  refine ⟨l*X^2-t*X*Y+n*Y^2,?_⟩
  unfold X Y
  push_cast
  rw [← hl,← ht,← hn,← eq,← hp,← hq,← hx,← hy]
  ring

namespace Expansion
variable {B : Slopes} {F : ℝ → ℝ → ℝ} (D : Expansion B (2*2) F)

theorem repeatRow (r : ℝ)
    (van : ∀ k < 2, (∑ p ∈ (D.support r).filter (fun p => p.2=2),
      D.entry r p * (p.1:ℝ)^k) = 0) :
    D.c 1 2 = -(2*D.c 2 2)*(1+r) ∧ D.c 0 2 = D.c 2 2*(1+r)^2 := by
  let P := taylor r (D.row 2)
  have h : P.natDegree ≤ 2 := by
    unfold P
    rw [natDegree_taylor]
    exact D.degree 2
  have moments (k : ℕ) (hk : k < 2) :
      (∑ i ∈ range 5, P.coeff i * (i:ℝ)^k) = 0 :=
    (D.moment r 2 (by decide) (fun i => (i:ℝ)^k)).symm.trans (van k hk)
  have z := moments 0 (by decide)
  have o := moments 1 (by decide)
  norm_num [Finset.sum_range_succ,coeff_eq_zero_of_natDegree_lt
    (show P.natDegree < 4 by omega),coeff_eq_zero_of_natDegree_lt
    (show P.natDegree < 3 by omega)] at z o
  have e (x : ℝ) :
      P.coeff 0 + P.coeff 1*x + P.coeff 2*x^2 =
        D.c 0 2 + D.c 1 2*(x+r) + D.c 2 2*(x+r)^2 := by
    have eq : P.eval x = (D.row 2).eval (x+r) := Polynomial.taylor_eval _ _ _
    rw [Polynomial.eval_eq_sum_range' (n := 3) (by omega),
      Polynomial.eval_eq_sum_range' (n := 3) (by have := D.degree 2; omega)] at eq
    simpa [Finset.sum_range_succ,D.coeff] using eq
  have l : D.c 1 2 = -(2*D.c 2 2)*(1+r) := by
    linear_combination -e (-1)/2 + 2*e 0 - 3*e 1/2 + o
  refine ⟨l,?_⟩
  linear_combination -e 1 + z - (1+r)*l

theorem shifts (nz : D.c 2 2 ≠ 0) (r : ℝ)
    (van : ∀ k < 2, (∑ p ∈ (D.support r).filter (fun p => p.2=2),
      D.entry r p * (p.1:ℝ)^k) = 0) :
    ∃ ρ τ : ℝ, B.pair ρ τ ∧ D.c 1 2 = -(2*D.c 2 2)*ρ ∧ D.c 0 2 = D.c 2 2*ρ^2 ∧
      D.c 2 1 = -(2*D.c 2 2)*τ ∧ D.c 2 0 = D.c 2 2*τ^2 := by
  obtain ⟨l,k⟩ := D.repeatRow r van
  have d := ((show B.pair 2 2 by simpa using B.rational 2).mul (D.sym 2 2)).neg
  let t := D.c 2 1 * (-(2*D.c 2 2))⁻¹
  have ht : B.pair (1+r) t := by
    have h := (D.sym 1 2).mul d.inv
    rw [l,mul_comm (-(2*D.c 2 2)),mul_inv_cancel_right₀ (neg_ne_zero.mpr (mul_ne_zero two_ne_zero nz))] at h
    exact h
  refine ⟨1+r,t,ht,l,k,?_,?_⟩
  · unfold t; field_simp
  have p := (D.sym 0 2).add ((D.sym 2 2).mul (ht.mul ht)).neg
  have e := p.eq (by rw [k,pow_two]; ring)
  rw [pow_two]
  linarith

theorem tiny (r : ℝ) (limit : (D.support r).sup Prod.snd ≤ 2) (u v : ℝ) :
    F u v = D.c 0 0 + D.c 1 0*u + D.c 2 0*u^2 + D.c 0 1*v + D.c 1 1*u*v +
       D.c 2 1*u^2*v + D.c 0 2*v^2 + D.c 1 2*u*v^2 + D.c 2 2*u^2*v^2 := by
  have hi := (D.second_le r 2).mp limit
  have h3 (i) := hi 3 (by decide) i
  have h4 (i) := hi 4 (by decide) i
  have k3 (i) := (D.sym i 3).eq (h3 i)
  have k4 (i) := (D.sym i 4).eq (h4 i)
  rw [← D.value 5 (by decide)]
  simp [box,Finset.sum_range_succ,h3,h4,k3,k4]
  ring

theorem exceptional {f : BinaryPolynomial} {G : Lattice}
    (P : PairData) (hc : P.c = B.c) (hd : P.c' = B.d)
    (ev : ∀ z, F ((G.p z).1-B.c*(G.p z).2) ((G.p z).1-B.d*(G.p z).2) = level f z)
    (nz : D.c 2 2 ≠ 0) (r : ℝ) (limit : (D.support r).sup Prod.snd = 2)
    (van : ∀ k < 2, (∑ p ∈ (D.support r).filter (fun p => p.2=2),
      D.entry r p * (p.1:ℝ)^k) = 0) : Nonempty (Quartic f G) := by
  obtain ⟨ρ,τ,pair,l0,k0,l1,k1⟩ := D.shifts nz r van
  obtain ⟨L,hl,norm⟩ := clearedShift B P hc hd G pair
  let b := D.c 1 1 - 4*D.c 2 2*ρ*τ
  let d := D.c 1 0 + b*τ + 2*D.c 2 2*ρ*τ^2
  let e := D.c 0 1 + b*ρ + 2*D.c 2 2*τ*ρ^2
  let k := D.c 0 0 - D.c 2 2*(ρ*τ)^2 - b*ρ*τ + d*ρ + e*τ
  refine ⟨⟨{P with r := ρ,t := τ},D.c 2 2,b,d,e,k,nz,L,hl,?_,?_⟩⟩
  · intro z
    rw [← ev,D.tiny r limit.le,l0,k0,l1,k1]
    simp only [Cusp56.quartic,PairData.u,PairData.v,hc,hd,b,d,e,k]
    ring
  intro z
  simpa only [PairData.u,PairData.v,hc,hd] using norm z

end Expansion

theorem quadraticChange : Faces59.QuadraticChange := by
  intro f G a b E σ α j _reach ev rat same hb wt' hj sg irr _van _ne pure
  obtain ⟨B,A,slope,alg,ha,top⟩ := slopesOfPure sg irr pure
  obtain ⟨deg,low⟩ := total E same hb wt'
  obtain ⟨D,_,nz⟩ := allTerms B A ha rat hj low (homogeneous B A sg deg top)
  obtain ⟨P,hc,hd,hr,ht⟩ := B.make
  have vals : ∀ z, full B E ((G.p z).1-B.c*(G.p z).2) ((G.p z).1-B.d*(G.p z).2) =
      level f z := by
    intro z
    rw [full,(B.back _ _).1,(B.back _ _).2,ev]
  let rows (r : ℝ) : LineForm f G j (offset P r) :=
    ⟨D.support r,D.entry r,fun _ m => (mem_filter.mp m).2,D.top r nz,
      fun i m => le_of_not_gt fun e => (mem_filter.mp m).2 (D.bound r i.1 i.2 e),
      D.equalAxes r r,fun z => by
        rw [D.expand]
        simp only [offset,PairData.u,PairData.v,hc,hd,ht,sub_zero,sub_add_cancel]
        exact vals z⟩
  refine ⟨⟨P,hc.trans slope,hr,ht,rows,?_,?_,?_⟩⟩
  · exact fun r s => (D.equalAxes r r).symm.trans (D.equalAxes r s)
  · exact fun r _ => D.algebraic alg nz r
  intro eq
  subst j
  exact D.exceptional P hc hd vals nz

end Germs60
end

/-! ## Analytic inversion of monic quadratic multiplication -/

noncomputable section
namespace Germs60
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev Five := ℝ × ℝ × ℝ × ℝ × ℝ

def multiply (p : Five) : Five :=
  (p.1*p.2.2.1, p.2.1*p.2.2.1 + p.1*p.2.2.2.1,
    p.2.2.1 + p.2.1*p.2.2.2.1 + p.1*p.2.2.2.2,
    p.2.2.2.1 + p.2.1*p.2.2.2.2, p.2.2.2.2)

def atDouble (c d e : ℝ) : Five := (0,0,c,d,e)

theorem analyticMultiply (p : Five) : AnalyticAt ℝ multiply p := by
  apply ContDiffAt.analyticAt
  unfold multiply
  fun_prop

/-- The first two coordinates are reduction modulo Z². After their
elimination the final three coordinates give the exact quotient. -/
theorem differential (c d e : ℝ) (w : Five) :
    fderiv ℝ multiply (atDouble c d e) w =
      (w.1*c,w.2.1*c+w.1*d,w.2.2.1+w.2.1*d+w.1*e,w.2.2.2.1+w.2.1*e,w.2.2.2.2) := by
  let g : ℝ → Five := fun t =>
    (t*w.1,t*w.2.1,c+t*w.2.2.1,d+t*w.2.2.2.1,e+t*w.2.2.2.2)
  have gx (x a : ℝ) : HasDerivAt (fun t => a+t*x) x (0:ℝ) := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const x).const_add a)
  have gz (x : ℝ) : HasDerivAt (fun t => t*x) x (0:ℝ) := by simpa using gx x 0
  have dg : HasDerivAt g w 0 :=
    (gz _).prodMk ((gz _).prodMk ((gx _ _).prodMk ((gx _ _).prodMk (gx _ _))))
  have o : g 0 = atDouble c d e := by simp [g,atDouble]
  have m := ((analyticMultiply (g 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 dg)
  rw [o] at m
  have x := gz w.1
  have y := gz w.2.1
  have a := gx w.2.2.1 c
  have b := gx w.2.2.2.1 d
  have k := gx w.2.2.2.2 e
  have v := (x.mul a).prodMk (((y.mul a).add (x.mul b)).prodMk
    (((a.add (y.mul b)).add (x.mul k)).prodMk ((b.add (y.mul k)).prodMk k)))
  exact m.unique (by simpa only [zero_mul,add_zero,zero_add,Pi.mul_apply,Pi.add_apply] using! v)

theorem invertible (c d e : ℝ) (hc : c ≠ 0) :
    ∃ L : Five ≃L[ℝ] Five, fderiv ℝ multiply (atDouble c d e) = L.toContinuousLinearMap := by
  let T := (fderiv ℝ multiply (atDouble c d e)).toLinearMap
  have ih : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a,b,x,y,z⟩ h
    change fderiv ℝ multiply (atDouble c d e) _ = _ at h
    rw [differential] at h
    change (_,_,_,_,_) = ((0,0,0,0,0) : Five) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨u,v,w,r,s⟩ := h
    have ha := (mul_eq_zero.mp u).resolve_right hc
    subst a
    rw [zero_mul,add_zero] at v
    have hb := (mul_eq_zero.mp v).resolve_right hc
    subst b
    simp only [zero_mul,add_zero] at w r
    rw [w,r,s]
    rfl
  let A := LinearEquiv.ofBijective T ⟨ih,LinearMap.injective_iff_surjective.mp ih⟩
  exact ⟨A.toContinuousLinearEquiv,rfl⟩

theorem liftFive (q : ℝ → Five) (hq : AnalyticAt ℝ q 0)
    (c d e : ℝ) (hc : c ≠ 0) (h0 : q 0 = (0,0,c,d,e)) :
    ∃ p : ℝ → Five, AnalyticAt ℝ p 0 ∧ p 0 = atDouble c d e ∧
      ∀ᶠ t in 𝓝 0, multiply (p t) = q t := by
  let x := atDouble c d e
  obtain ⟨L,hL⟩ := invertible c d e hc
  have an := analyticMultiply x
  have strict : HasStrictFDerivAt multiply (L : Five →L[ℝ] Five) x :=
    hL ▸ an.hasStrictFDerivAt
  let f := strict.toOpenPartialHomeomorph multiply
  have src : x ∈ f.source := strict.mem_toOpenPartialHomeomorph_source
  have hx : q 0 = f x := by
    change q 0 = multiply (atDouble c d e)
    simp [h0,multiply,atDouble]
  have inv : AnalyticAt ℝ f.symm (f x) :=
    f.analyticAt_symm (i := L) (f.map_source src) (by rw [f.left_inv src]; exact an)
      (by rw [f.left_inv src]; exact hL)
  refine ⟨f.symm ∘ q,inv.comp_of_eq hq hx,by rw [Function.comp_apply,hx,f.left_inv src],?_⟩
  have tgt : ∀ᶠ t in 𝓝 0, q t ∈ f.target := hq.continuousAt.eventually
    (f.open_target.mem_nhds (hx.symm ▸ f.map_source src))
  exact tgt.mono fun _ h => f.right_inv h

end Germs60
end

/-! ## The rescaled polynomial in coordinates centred at the double root -/

noncomputable section
namespace Germs60
open Filter Topology Faces59 Shears57 Finset
set_option autoImplicit false
set_option maxHeartbeats 1800000

def evalFive (p : Five) (z : ℝ) :=
  p.1 + p.2.1*z + p.2.2.1*z^2 + p.2.2.2.1*z^3 + p.2.2.2.2*z^4

def move (p : Five) (x : ℝ) : Five :=
  (evalFive p x, p.2.1 + 2*p.2.2.1*x + 3*p.2.2.2.1*x^2 + 4*p.2.2.2.2*x^3,
    p.2.2.1+3*p.2.2.2.1*x+6*p.2.2.2.2*x^2,p.2.2.2.1+4*p.2.2.2.2*x,p.2.2.2.2)

theorem shiftFive (p : Five) (x z : ℝ) : evalFive (move p x) (z-x) = evalFive p z := by
  simp only [move,evalFive]
  ring

def center (α : ℝ) (p : Five) := α - p.2.1 / 2
def discr (p : Five) := (p.2.1/2)^2 - p.1
def unitPart (p : Five) (z : ℝ) := p.2.2.1 + p.2.2.2.1*z + p.2.2.2.2*z^2

theorem splitFive (p : Five) (x z : ℝ) :
    evalFive (multiply p) (z-x) =
      ((z-center x p)^2-discr p) * unitPart p (z-x) := by
  simp only [evalFive,multiply,center,discr,unitPart]
  ring

namespace Scale
variable (E : Edge (3/2) 1) (σ : ℝ)

def weight (p : Idx) := 3*p.1+2*p.2
def mon (p : Idx) (t : ℝ) := E.c p * σ^p.2 * t^(12-weight p)
def atIndex (i : ℕ) (t : ℝ) := ∑ p ∈ E.S, if p.1=i then mon E σ p t else 0
def vector (t : ℝ) : Five :=
  (atIndex E σ 0 t,atIndex E σ 1 t,atIndex E σ 2 t,atIndex E σ 3 t,atIndex E σ 4 t)

theorem analytic (α : ℝ) : AnalyticAt ℝ (fun t => move (vector E σ t) α) 0 := by
  have h (i : ℕ) : ContDiffAt ℝ ⊤ (atIndex E σ i) 0 := by
    apply AnalyticAt.contDiffAt
    apply Finset.analyticAt_fun_sum
    intro p _
    by_cases e : p.1 = i
    · simp only [e,↓reduceIte,mon]
      apply ContDiffAt.analyticAt
      fun_prop
    simp only [e,↓reduceIte]
    exact analyticAt_const
  apply ContDiffAt.analyticAt
  simp only [move,evalFive,vector]
  fun_prop

variable {E} (hw : E.w = 6)
include hw

theorem degree (p : Idx) (hp : p ∈ E.S) : weight p ≤ 12 := by
  have h : wt (3/2) 1 p ≤ E.w := E.mx _ hp
  rw [hw,wt] at h
  unfold weight
  have e : (3:ℝ)*p.1+2*p.2 ≤ 12 := by linarith
  exact_mod_cast e

theorem reduce (t : ℝ) (w : ℕ → ℝ) :
    ∑ p ∈ E.S, mon E σ p t * w p.1 =
      (vector E σ t).1*w 0 + (vector E σ t).2.1*w 1 +
      (vector E σ t).2.2.1*w 2 + (vector E σ t).2.2.2.1*w 3 + (vector E σ t).2.2.2.2*w 4 := by
  simp only [vector,atIndex,Finset.sum_mul,← Finset.sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h := degree hw p hp
  unfold weight at h
  have l : p.1 ≤ 4 := by omega
  interval_cases p.1 <;> simp

theorem initial (w : ℕ → ℝ) :
    ∑ p ∈ E.face, E.c p * σ^p.2 * w p.1 =
      (vector E σ 0).1*w 0 + (vector E σ 0).2.1*w 1 +
      (vector E σ 0).2.2.1*w 2 + (vector E σ 0).2.2.2.1*w 3 + (vector E σ 0).2.2.2.2*w 4 := by
  rw [← reduce σ hw,Edge.face,Finset.sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have d := degree hw p hp
  have e : (weight p : ℝ) = 2 * wt (3/2) 1 p := by unfold weight wt; push_cast; ring
  split
  next h =>
    have eq : weight p = 12 := by exact_mod_cast (show (weight p:ℝ) = 12 by linarith)
    simp [mon,eq]
  next h =>
    have hl : weight p ≠ 12 := by
      intro l
      rw [l] at e
      norm_num at e
      exact h (by linarith)
    simp [mon,zero_pow (by omega : 12-weight p ≠ 0)]

theorem contact (α : ℝ) (ha : α ≠ 0) (z : (E.P σ).eval α = 0)
    (lin : E.jet α σ 1 = 0) (quad : E.jet α σ 2 ≠ 0) :
    ∃ c d e, c ≠ 0 ∧ move (vector E σ 0) α = (0,0,c,d,e) := by
  have jet (k : ℕ) : E.jet α σ k =
      ∑ p ∈ E.face, E.c p * σ^p.2 * (α^p.1 * (p.1:ℝ)^k) := by
    unfold Edge.jet term
    refine sum_congr rfl fun _ _ => ?_
    ring
  rw [jet,initial σ hw (fun i => α^i * (i:ℝ)^1)] at lin
  rw [jet,initial σ hw (fun i => α^i * (i:ℝ)^2)] at quad
  norm_num at lin quad
  have e : evalFive (vector E σ 0) α = 0 := by
    rw [E.evaluate,poly] at z
    have q := initial σ hw (fun i => α^i)
    simp only [pow_zero,pow_one,mul_one] at q
    rw [evalFive,← q]
    refine Eq.trans (sum_congr rfl fun _ _ => ?_) z
    unfold term
    ring
  have l : (move (vector E σ 0) α).2.1 = 0 := by
    apply mul_left_cancel₀ ha
    simp only [move,mul_zero]
    linear_combination lin
  have m : (move (vector E σ 0) α).2.2.1 ≠ 0 := by
    intro h
    apply quad
    simp only [move] at h
    linear_combination lin + 2*α^2*h
  exact ⟨_,_,_,m,Prod.ext e (Prod.ext l rfl)⟩

theorem scaled (q z : ℝ) (hq : 0 < q) :
    q^12 * evalFive (vector E σ q⁻¹) z = poly E.S E.c (z*q^3) (σ*q^2) := by
  have e := reduce σ hw q⁻¹ (fun i => z^i)
  simp only [pow_zero,pow_one,mul_one] at e
  rw [evalFive,← e,Finset.mul_sum,poly]
  refine sum_congr rfl fun p hp => ?_
  have h := degree hw p hp
  have pw : q^12 = q^(12-weight p) * (q^3)^p.1 * (q^2)^p.2 := by
    rw [mul_assoc,← pow_mul,← pow_mul,← pow_add,← pow_add,← weight,Nat.sub_add_cancel h]
  rw [pw,mon,term,inv_pow,mul_pow,mul_pow]
  field_simp

theorem factored (α : ℝ) (ha : α ≠ 0) (z : (E.P σ).eval α = 0)
    (lin : E.jet α σ 1 = 0) (quad : E.jet α σ 2 ≠ 0) :
    ∃ p : ℝ → Five, AnalyticAt ℝ p 0 ∧ center α (p 0) = α ∧ discr (p 0) = 0 ∧
      unitPart (p 0) 0 ≠ 0 ∧
      ∀ᶠ q in (atTop : Filter ℝ), ∀ w, q^12 *
        (((w-center α (p q⁻¹))^2-discr (p q⁻¹))*unitPart (p q⁻¹) (w-α)) =
        poly E.S E.c (w*q^3) (σ*q^2) := by
  obtain ⟨c,d,e,hc,h⟩ := contact σ hw α ha z lin quad
  obtain ⟨p,an,p0,eq⟩ := liftFive _ (analytic E σ α) c d e hc h
  refine ⟨p,an,by simp [p0,atDouble,center],by simp [p0,atDouble,discr],
    by simpa [p0,atDouble,unitPart],?_⟩
  filter_upwards [tendsto_inv_atTop_zero.eventually eq,eventually_gt_atTop 0] with q hq hp
  intro w
  rw [← splitFive,hq,shiftFive,scaled σ hw q w hp]

end Scale
end Germs60
end

/-! ## Projected roots and limiting curvature -/

noncomputable section
namespace Germs60
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The square root on the real line vanishes for negative inputs.
The analytic extension in s is only required to agree when s ≥ 0. -/
theorem splitting {d : ℝ → ℝ} (hd : AnalyticAt ℝ d 0) (z : d 0 = 0) :
    ∃ w : ℝ → ℝ, AnalyticAt ℝ w 0 ∧ w 0 = 0 ∧
      ∀ᶠ s in 𝓝 0, 0 ≤ s → w s = Real.sqrt (d (s^2)) := by
  have scale : Tendsto (fun s : ℝ => s^2) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).pow 2
  by_cases h : ∀ᶠ t in 𝓝 0, d t = 0
  · refine ⟨fun _ => 0,analyticAt_const,rfl,?_⟩
    filter_upwards [scale.eventually h] with s hs _
    simp [hs]
  obtain ⟨m,u,an,ne,eq⟩ := hd.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  have nz : m ≠ 0 := by
    intro bad
    have e := eq.self_of_nhds
    simp [z,bad,Ne.symm ne] at e
  refine ⟨fun s => s^m*Real.sqrt (u (s^2)),?_,by simp [zero_pow nz],?_⟩
  · have hu : ContDiffAt ℝ ⊤ u ((0:ℝ)^2) := by simpa using
        (show ContDiffAt ℝ ⊤ u 0 from an.contDiffAt)
    have hv : ContDiffAt ℝ ⊤ (fun s : ℝ => u (s^2)) 0 :=
      hu.comp 0 (f := fun s : ℝ => s^2) (by fun_prop)
    exact ((contDiffAt_id.pow m).mul (hv.sqrt (by simpa using ne))).analyticAt
  filter_upwards [scale.eventually eq] with s he hs
  rw [he,sub_zero,smul_eq_mul,← pow_mul,mul_comm 2 m,pow_mul,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_nonneg hs m)]

def projected (b w : ℝ → ℝ) (i : Bool) (s : ℝ) :=
  if i then b (s^2) + w s else b (s^2) - w s

theorem projectedPair {p : ℝ → Five} (α : ℝ) (an : AnalyticAt ℝ p 0)
    (cen : center α (p 0) = α) (z : discr (p 0) = 0) :
    ∃ A : Bool → ℝ → ℝ, (∀ i, AnalyticAt ℝ (A i) 0 ∧ A i 0 = α) ∧
      ∀ᶠ s in 𝓝 0, 0 ≤ s → ∀ x : ℝ,
        |x-A false s| * |x-A true s| ≤ |(x-center α (p (s^2)))^2-discr (p (s^2))| := by
  have ap : ContDiffAt ℝ ⊤ p 0 := an.contDiffAt
  have h : AnalyticAt ℝ (fun t => discr (p t)) 0 := by
    apply ContDiffAt.analyticAt
    unfold discr
    fun_prop
  obtain ⟨w,aw,w0,eq⟩ := splitting h z
  refine ⟨projected (fun t => center α (p t)) w,?_,?_⟩
  · have hw : ContDiffAt ℝ ⊤ w 0 := aw.contDiffAt
    have cp : ContDiffAt ℝ ⊤ p ((0:ℝ)^2) := by simpa
    intro i
    constructor
    · apply ContDiffAt.analyticAt
      unfold projected center
      cases i <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
    simp [projected,cen,w0]
  filter_upwards [eq] with s hs hpos x
  simp only [projected,Bool.false_eq_true,↓reduceIte,hs hpos,← abs_mul]
  generalize center α (p (s^2)) = b
  generalize discr (p (s^2)) = d
  rcases le_total 0 d with hd|hd
  · apply le_of_eq
    congr 1
    linear_combination -(Real.sq_sqrt hd)
  rw [Real.sqrt_eq_zero_of_nonpos hd,sub_zero,add_zero,← pow_two,abs_of_nonneg (sq_nonneg _)]
  exact le_trans (show (x-b)^2 ≤ (x-b)^2-d by linarith) (le_abs_self _)

def slow (y : ℝ) := (Real.sqrt (Real.sqrt y))⁻¹

theorem slowLimit : Tendsto slow atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop)

theorem slowSq (y : ℝ) : slow y ^ 2 = (Real.sqrt y)⁻¹ := by
  rw [slow,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg y)]

theorem slowDerivative {y : ℝ} (hy : 0 < y) : HasDerivAt slow (-slow y/(4*y)) y := by
  have a := Real.sqrt_pos.mpr hy
  have b := Real.sqrt_pos.mpr a
  have h := ((Real.hasDerivAt_sqrt hy.ne').sqrt a.ne').inv b.ne'
  convert h using 1 <;> try rfl
  unfold slow
  rw [Real.sq_sqrt a.le]
  field_simp
  nlinarith [Real.sq_sqrt hy.le]

def speed (A : ℝ → ℝ) (s : ℝ) := 3/2 * A s - s/4 * deriv A s
def curve (A : ℝ → ℝ) (s : ℝ) := 1/2 * speed A s - s/4 * deriv (speed A) s
def velocity (A : ℝ → ℝ) (y : ℝ) := Real.sqrt y * speed A (slow y)
def acceleration (A : ℝ → ℝ) (y : ℝ) := curve A (slow y) / Real.sqrt y

theorem limitCurve {A : ℝ → ℝ} (an : AnalyticAt ℝ A 0) :
    AnalyticAt ℝ (speed A) 0 ∧ Tendsto (fun y => curve A (slow y)) atTop (𝓝 (3*A 0/4)) := by
  have a : ContDiffAt ℝ ⊤ A 0 := an.contDiffAt
  have d : ContDiffAt ℝ ⊤ (deriv A) 0 := an.deriv.contDiffAt
  have s : AnalyticAt ℝ (speed A) 0 := by apply ContDiffAt.analyticAt; unfold speed; fun_prop
  have e := s.continuousAt
  have k := s.deriv.continuousAt
  have b : ContinuousAt (curve A) 0 := by unfold curve; fun_prop
  have eq : curve A 0 = 3*A 0/4 := by unfold curve speed; ring
  exact ⟨s,eq ▸ b.tendsto.comp slowLimit⟩

theorem derivatives {A : ℝ → ℝ} (an : AnalyticAt ℝ A 0) :
    ∀ᶠ y in atTop, HasDerivAt (fun t => Cusp56.height t * A (slow t)) (velocity A y) y ∧
      HasDerivAt (velocity A) (acceleration A y) y := by
  filter_upwards [eventually_gt_atTop 0,slowLimit.eventually an.eventually_analyticAt,
    slowLimit.eventually (limitCurve an).1.eventually_analyticAt] with y hp ha hs
  have sq := Real.sq_sqrt hp.le
  have sp := Real.sqrt_pos.mpr hp
  have root := Real.hasDerivAt_sqrt hp.ne'
  have id := hasDerivAt_id' y
  have u := ha.differentiableAt.hasDerivAt.comp y (slowDerivative hp)
  have v := hs.differentiableAt.hasDerivAt.comp y (slowDerivative hp)
  constructor
  · convert (id.mul root).mul u using 1 <;> try rfl
    simp only [Function.comp_apply,velocity,speed,Pi.mul_apply]
    field_simp
    rw [sq]; ring
  convert root.mul v using 1 <;> try rfl
  simp only [Function.comp_apply,acceleration,curve]
  field_simp
  rw [sq]; ring

end Germs60
end

/-! ## Simultaneous estimates on a single tail -/

noncomputable section
namespace Germs60
open Filter Topology Faces59 Shears57
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem rectangle {p : ℝ → Five} (an : AnalyticAt ℝ p 0)
    (unit : unitPart (p 0) 0 ≠ 0) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      ∀ᶠ y in atTop, ∀ z : ℝ, |z| < δ → ε ≤ |unitPart (p (Real.sqrt y)⁻¹) z| := by
  let g (q : ℝ × ℝ) := |unitPart (p q.1) q.2|
  have pc : ContinuousAt p (0:ℝ) := an.continuousAt
  have gc : ContinuousAt g (0,0) := by unfold g unitPart; fun_prop
  have pos : 0 < g (0,0) := abs_pos.mpr unit
  obtain ⟨δ,hd,ok⟩ := Metric.mem_nhds_iff.mp
    (gc.eventually (lt_mem_nhds (show g (0,0)/2 < g (0,0) by linarith)))
  refine ⟨g (0,0)/2,δ,by positivity,hd,?_⟩
  have t : Tendsto (fun y => (Real.sqrt y)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  filter_upwards [t.eventually (Metric.ball_mem_nhds 0 hd)] with y hy
  intro z hz
  apply le_of_lt
  apply ok (a := ((Real.sqrt y)⁻¹,z))
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨hy,by simpa [Real.dist_eq]⟩

theorem identify (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ratioAt (3/2) 1 x y = x / Cusp56.height y ∧
    Cusp56.height y = (Real.sqrt y)^3 ∧ y^6 = (Real.sqrt y)^12 := by
  have sq := Real.sq_sqrt hy.le
  refine ⟨?_,?_,?_⟩
  · rw [ratioAt,unitScale,inv_one,Real.rpow_one,abs_of_pos hy,Cusp56.height,
      show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add hy,Real.rpow_one,Real.sqrt_eq_rpow]
  · rw [Cusp56.height,pow_succ,sq]
  rw [show 12 = 2*6 by decide,pow_mul,sq]

theorem factorIneq {q C ε u x v w d : ℝ} (hq : 0 ≤ q) (he : 0 < ε)
    (hc : 1 ≤ C) (big : 1/ε ≤ C) (unit : ε ≤ |u|)
    (roots : |x-v| * |x-w| ≤ |d|) :
    q * |x-v| * |x-w| ≤ C^2 * |q * (d*u)| := by
  have a : 1 ≤ C^2 * |u| := by
    have t := (div_le_iff₀ he).mp big
    exact t.trans (mul_le_mul (by nlinarith : C ≤ C^2) unit he.le (sq_nonneg _))
  rw [mul_assoc,abs_mul,abs_of_nonneg hq,abs_mul]
  calc
    _ ≤ q * |d| := mul_le_mul_of_nonneg_left roots hq
    _ ≤ q * |d| * (C^2*|u|) := le_mul_of_one_le_right (by positivity) a
    _ = _ := by ring

theorem curvatureBounds {α C : ℝ} (ha : α ≠ 0)
    (lo : 1/(|3*α/4|/2) ≤ C) (up : 2*|3*α/4| ≤ C)
    {A : ℝ → ℝ} (an : AnalyticAt ℝ A 0) (a0 : A 0 = α) :
    ∀ᶠ y in atTop, 1/(C*Real.sqrt y) ≤ |acceleration A y| ∧
      |acceleration A y| ≤ C/Real.sqrt y := by
  have l := (limitCurve an).2.abs
  rw [a0] at l
  have h : 0 < |3*α/4| := abs_pos.mpr (by positivity)
  have pos : 0 < C := by linarith
  filter_upwards [eventually_gt_atTop 0,l.eventually
    (lt_mem_nhds (show |3*α/4|/2 < |3*α/4| by linarith)),
    l.eventually (gt_mem_nhds (show |3*α/4| < 2*|3*α/4| by linarith))] with y hy a b
  have s := Real.sqrt_pos.mpr hy
  rw [acceleration,abs_div,abs_of_pos s,show 1/(C*Real.sqrt y) = 1/C/Real.sqrt y by field_simp]
  constructor
  · apply div_le_div_of_nonneg_right _ s.le
    apply le_trans _ a.le
    rw [div_le_iff₀ pos,mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < |3*α/4|/2)).mp lo
  exact div_le_div_of_nonneg_right (b.le.trans up) s.le

theorem doubleCusp : Faces59.DoubleCusp := by
  intro a b E σ α ax by' hw _sg ha z lin quad
  subst a b
  obtain ⟨p,an,cen,dis,unit,fac⟩ := Scale.factored σ hw α ha z lin quad
  obtain ⟨A,good,e⟩ := projectedPair α an cen dis
  obtain ⟨ε,δ,he,hd,near⟩ := rectangle an unit
  let C := max (max 1 (1/ε)) (max (1/(|3*α/4|/2)) (2*|3*α/4|))
  have hc : 1 ≤ C := le_max_of_le_left (le_max_left _ _)
  have big : 1/ε ≤ C := le_max_of_le_left (le_max_right _ _)
  have lo : 1/(|3*α/4|/2) ≤ C := le_max_of_le_right (le_max_left _ _)
  have up : 2*|3*α/4| ≤ C := le_max_of_le_right (le_max_right _ _)
  let root := fun (i : Bool) (y : ℝ) => (A i (slow y) : ℂ)
  refine ⟨⟨C,δ,hc,hd,root,fun i => velocity (A i),fun i => acceleration (A i),?_,?_⟩⟩
  · filter_upwards [eventually_gt_atTop 0,Real.tendsto_sqrt_atTop.eventually fac,
      near,slowLimit.eventually e] with y hy eq n s
    intro x h
    let w := x / Cusp56.height y
    obtain ⟨r,ht,scale⟩ := identify x hy
    rw [r] at h
    have est := s (by unfold slow; positivity) w
    rw [slowSq] at est
    have main := eq w
    have hht : w * (Real.sqrt y)^3 = x := by
      rw [← ht,div_mul_cancel₀ _ (by unfold Cusp56.height; positivity)]
    rw [hht,Real.sq_sqrt hy.le] at main
    simp only [root,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [← main,scale]
    exact factorIneq (by positivity) he hc big (n (w-α) h) est
  rw [Filter.eventually_all]
  intro i
  obtain ⟨a,e⟩ := good i
  filter_upwards [derivatives a,curvatureBounds ha lo up a e] with y h k
  exact ⟨h.1,h.2,k⟩

end Germs60
end

/-! ## Row 27 application on the chosen models -/

noncomputable section
namespace Germs60
open Row27 Seat54 Seat59 Faces59 Area58 R27Pencil59 R27Classification58
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 1800000

def ClosedPencil (f : BinaryPolynomial) : Prop :=
  ∀ z : R27Pencil59.K, IsAlgebraic ℚ⟮R27Pencil59.inc f⟯ z → z ∈ ℚ⟮R27Pencil59.inc f⟯

def SectorCases (U : Seat59.Sectors) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let Y := (U s t f hst hd hi hu ns arc).fix
    ClosedPencil f → (Cross Y.adj ∨ IndependentRatios Y.adj) ∨ Exchange f 1

theorem grow (U : Seat59.Sectors) (cases : SectorCases U) : Growth U := by
  intro s t f hst hd hi hu ns arc
  let Y := (U s t f hst hd hi hu ns arc).fix
  have inputs := cases s t f hst hd hi hu ns arc (relativelyClosed (domainRegular f _ ns))
  exact (sectorGrowth ns arc (G := Y.G.base) (Δ := Y.area.Δ) Y.adj inputs).elim
    id Y.growth.mpr

/-- Every comparison and the non-big alternative are requested after choosing r.
The frame is available on this very model. ChartData retains its own existential frames. -/
def PlaneWork (V : Planes) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let Y := (V cap f hf ns ng np nb nm).fix
    ClosedPencil f →
      (∀ h : Y.big, LogFrame (Y.surface h) → ∀ G, reach G → ChartData f G) ∧
      (¬Y.big → PlaneCases Y.area ∨ Saving f)

theorem actualShift {f : BinaryPolynomial} (Y : Fixed f) : Y.area.r = Y.r := rfl

theorem geometry (V : Planes) (work : PlaneWork V) : Faces59.Geometry := by
  intro cap f hf ns ng np nb nm
  let Y := (V cap f hf ns ng np nb nm).fix
  have op := classify hf ns np
  obtain ⟨chart,alt⟩ := work cap f hf ns ng np nb nm (relativelyClosed op.primitive)
  refine ⟨Y.area,fun h => ⟨Y.coordinates h,chart h (Y.strip h)⟩,fun no => ?_⟩
  exact (alt no).resolve_left fun cases => no (planeBig op Y.area cases)

theorem remaining (V : Planes) (work : PlaneWork V) : RemainingCounts :=
  Faces59.counts (geometry V work) doubleCusp quadraticChange

theorem row27 (tv : TVSpec) (U : Seat59.Sectors) (cases : SectorCases U)
    (V : Planes) (work : PlaneWork V) : PolynomialValues.Statement :=
  Faces59.application tv (Seat59.construction U (grow U cases)) (geometry V work)
    doubleCusp quadraticChange

end Germs60
end

section Verification
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.explicit true
#check Faces59.DoubleCusp
#check Faces59.QuadraticChange
#check Seat59.construction
#check Faces59.counts
#check Faces59.application
#check Germs60.doubleCusp
#check Germs60.quadraticChange
#check Germs60.grow
#check Germs60.actualShift
#check Germs60.geometry
#check Germs60.remaining
#check Germs60.row27
#print PolynomialValues.Statement
#print PolynomialValues.FewValues
#print PolynomialValues.Sectors
#print PolynomialValues.Arithmetic.Deduction.BinaryValues.FewIfBelow
#print PolynomialValues.Arithmetic.Deduction.AnySector.DegreeTwo
#print PolynomialValues.Arithmetic.Deduction.SectorPacking.SectorPacking
#print Row27.TVSpec
#print Seat59.Sectors
#print Seat59.Planes
#print Seat58.Construction
#print Faces59.Geometry
#print Faces59.ChartData
#print Faces59.DoubleCusp
#print Faces59.QuadraticChange
#print Germs60.ClosedPencil
#print Germs60.SectorCases
#print Germs60.PlaneWork
#print Germs60.doubleCusp
#print Germs60.quadraticChange
#print Germs60.grow
#print Germs60.actualShift
#print Germs60.geometry
#print Germs60.remaining
#print Germs60.row27
#print axioms Germs60.quadraticChange
#print axioms Germs60.doubleCusp
#print axioms Germs60.grow
#print axioms Germs60.actualShift
#print axioms Germs60.geometry
#print axioms Germs60.remaining
#print axioms Germs60.row27
end Verification
