import R27Sector66Places
import R27Initial66
import R27Step66
import R27Real66

/-! Signed inverse shears and the actual section spaces of the selected terminal. -/
noncomputable section
namespace R27Composed67
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open PolynomialValues.Arithmetic.Deduction.AnySector (sector)
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open Polynomial Filter
open scoped Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

/-- Uniform transfer of a weak inequality within either of two signed regions. -/
def Far (k : ℕ) (D x y : ℝ) : Prop := D*(1+|x|) < |y|^k
def Stable (k : ℕ) (L : ℝ → ℝ → ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ x y a b : ℝ, Far k D x y → Far k D a b →
    (0 ≤ y ↔ 0 ≤ b) → 0 ≤ L x y → 0 ≤ L a b

theorem farMono {k : ℕ} {D E x y : ℝ} (h : D ≤ E) (e : Far k E x y) :
    Far k D x y :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (by positivity)) e

theorem signedPolynomial (p : ℝ[X]) :
    ∃ N : ℝ, 0 < N ∧ ∀ y b : ℝ, N < |y| → N < |b| →
      (0 ≤ y ↔ 0 ≤ b) → 0 ≤ p.eval y → 0 ≤ p.eval b := by
  obtain ⟨M,h⟩ := eventual_sign p
  obtain ⟨N,g⟩ := eventual_sign (p.comp (-X))
  simp only [eval_comp,eval_neg,eval_X] at g
  refine ⟨max 1 (max M N),by positivity,fun y b hy hb s => ?_⟩
  by_cases e : 0 ≤ y
  · rw [abs_of_nonneg e] at hy
    rw [abs_of_nonneg (s.mp e)] at hb
    exact h y b (by grind) (by grind)
  rw [abs_of_neg (lt_of_not_ge e)] at hy
  rw [abs_of_neg (lt_of_not_ge (mt s.mpr e))] at hb
  simpa only [neg_neg] using g (-y) (-b) (by grind) (by grind)

theorem affineStable (A B C₀ : ℝ) (hn : B ≠ 0) :
    Stable 1 (fun x y => A*x+B*y+C₀) := by
  let D := (|A|+|C₀|+1)/|B|
  have hd : 0 < D := by unfold D; positivity
  have lim (x y : ℝ) (h : Far 1 D x y) : |A*x+C₀| < |B*y| := by
    unfold Far D at h
    rw [pow_one,div_mul_eq_mul_div,div_lt_iff₀ (abs_pos.mpr hn)] at h
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul,abs_mul]
    nlinarith [abs_nonneg A, abs_nonneg x, mul_nonneg (abs_nonneg C₀) (abs_nonneg x)]
  refine ⟨D,hd,fun x y a b hy hb s l => ?_⟩
  have t := lim x y hy
  have w := lim a b hb
  have pos : 0 < B*y := by
    rcases le_or_gt (B*y) 0 with e|e
    · rw [abs_of_nonpos e] at t; linarith [le_abs_self (A*x+C₀)]
    exact e
  have n : B*b ≠ 0 := abs_pos.mp (lt_of_le_of_lt (abs_nonneg _) w)
  have z : 0 < B*b := by
    rcases mul_pos_iff.mp pos with h|h
    · exact mul_pos h.1 (lt_of_le_of_ne (s.mp h.2.le) (right_ne_zero_of_mul n).symm)
    exact mul_pos_of_neg_of_neg h.1 (lt_of_not_ge (mt s.mpr h.2.not_ge))
  rw [abs_of_pos z] at w
  linarith [neg_le_abs (A*a+C₀)]

theorem retreat (p : ℝ[X]) (hp : 2 ≤ p.natDegree) (D : ℝ) (hd : 0 < D) :
    ∃ E : ℝ, 0 < E ∧ ∀ x y : ℝ, Far 2 E x y →
      Far 1 D y (x-p.eval y) ∧ Far 2 D y (x-p.eval y) ∧
      (0 ≤ x-p.eval y ↔ ¬0 ≤ p.eval y) := by
  have np : p ≠ 0 := by intro h; simp [h] at hp
  have deg : ((X : ℝ[X])^2).degree ≤ p.degree := by
    rw [degree_X_pow,degree_eq_natDegree np]; exact_mod_cast hp
  obtain ⟨B,hB,h⟩ := (isBigO_cobounded_of_degree_le deg).exists_pos
  obtain ⟨N,_,hi⟩ := hasBasis_cobounded_norm.eventually_iff.mp h.bound
  let T := |N|+1 + 2*B*(2*D+1)
  let E := T^2+2*B
  have ht : 0 < T := by unfold T; positivity
  have he : 0 < E := by unfold E; positivity
  refine ⟨E,he,fun x y hy => ?_⟩
  unfold Far at hy
  have t : T < |y| := by
    have : T^2 < |y|^2 := by
      apply lt_of_lt_of_le _ hy.le
      nlinarith [mul_nonneg he.le (abs_nonneg x),show E = T^2+2*B by rfl]
    nlinarith [abs_nonneg y]
  have big : 1 < |y| := by unfold T at t; nlinarith [abs_nonneg N]
  have v := hi (show N ≤ ‖y‖ by
    rw [Real.norm_eq_abs]; unfold T at t; nlinarith [le_abs_self N])
  simp only [Real.norm_eq_abs,eval_pow,eval_X,abs_pow] at v
  have a : 2*B*|x| < |y|^2 := by
    apply lt_of_lt_of_le _ hy.le
    unfold E; nlinarith [mul_nonneg (sq_nonneg T) (abs_nonneg x)]
  have b' : 2*B*(2*D+1)*|y| < |y|^2 := by
    have d : 2*B*(2*D+1) < |y| := by unfold T at t; linarith [abs_nonneg N]
    nlinarith [mul_lt_mul_of_pos_right d (abs_pos.mpr (by grind : y ≠ 0))]
  have sep : |x| + (2*D+1)*|y| < |p.eval y| := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*B by positivity)
    linarith
  have de : D*(1+|y|) < |x-p.eval y| := by
    have k := abs_sub (x-p.eval y) x
    rw [sub_right_comm,sub_self,zero_sub,abs_neg] at k
    nlinarith
  have large : 1 < |x-p.eval y| := by
    have k := abs_sub (x-p.eval y) x
    rw [sub_right_comm,sub_self,zero_sub,abs_neg] at k
    nlinarith
  refine ⟨by simpa [Far] using de,show D*(1+|y|) < |x-p.eval y|^2 by nlinarith,?_⟩
  rcases le_or_gt 0 (p.eval y) with z|z
  · rw [abs_of_nonneg z] at sep
    exact iff_of_false (by nlinarith [le_abs_self x]) (not_not.mpr z)
  rw [abs_of_neg z] at sep
  exact iff_of_true (by nlinarith [neg_le_abs x]) z.not_ge

theorem high {k : ℕ} (hk : k = 1 ∨ k = 2) (N : ℝ) (hn : 0 < N) :
    ∃ E : ℝ, 0 < E ∧ ∀ x y : ℝ, Far k E x y → N < |y| := by
  refine ⟨N^k,by positivity,fun x y h => ?_⟩
  have l : N^k < |y|^k := lt_of_le_of_lt
    (le_mul_of_one_le_right (by positivity) (by simp)) h
  rcases hk with rfl|rfl
  · simpa using l
  nlinarith [abs_nonneg y]

theorem stepStable {k : ℕ} (hk : k = 1 ∨ k = 2) (L : ℝ → ℝ → ℝ)
    (h : Stable k L) (p : ℝ[X]) (hp : 2 ≤ p.natDegree) :
    Stable 2 (fun x y => L y (x-p.eval y)) := by
  obtain ⟨D,hd,st⟩ := h
  obtain ⟨E,he,g⟩ := retreat p hp D hd
  obtain ⟨N,hn,s⟩ := signedPolynomial p
  obtain ⟨K,hK,l⟩ := high (k := 2) (.inr rfl) N hn
  refine ⟨max E K,lt_max_of_lt_left he,fun x y a b hy hb sig => ?_⟩
  obtain ⟨u,v,e⟩ := g x y (farMono (le_max_left _ _) hy)
  obtain ⟨u',v',e'⟩ := g a b (farMono (le_max_left _ _) hb)
  have t := l x y (farMono (le_max_right _ _) hy)
  have r := l a b (farMono (le_max_right _ _) hb)
  apply st
  · rcases hk with rfl|rfl <;> assumption
  · rcases hk with rfl|rfl <;> assumption
  rw [e,e']
  exact not_congr ⟨s y b t r sig,s b y r t sig.symm⟩

abbrev Inverse := ℝ → ℝ → ℝ × ℝ
abbrev Triple := ℚ × ℚ × ℚ
def lin (a : Triple) (x y : ℝ) : ℝ := a.1*x + a.2.1*y + a.2.2
def init (a b : Triple) : Inverse := fun x y => (lin a x y,lin b x y)
def shift (F : Inverse) (p : ℚ[X]) : Inverse :=
  fun x y => F y (x-(p.map (algebraMap ℚ ℝ)).eval y)

inductive Word : ℕ → Inverse → Prop
  | start (a b : Triple) : Word 1 (init a b)
  | next {k : ℕ} {F : Inverse} (h : Word k F) (p : ℚ[X]) (hp : 2 ≤ p.natDegree) :
      Word 2 (shift F p)

variable {k : ℕ} {F : Inverse}
theorem Word.exponents (h : Word k F) : k = 1 ∨ k = 2 := by cases h <;> simp

theorem Word.tests (h : Word k F) (a b : ℝ) :
    let L := fun x y => a*(F x y).1 + b*(F x y).2
    Stable k L ∨ (k = 1 ∧ ∃ A C₀ : ℝ, ∀ x y, L x y = A*x+C₀) := by
  induction h with
  | start u v =>
    let A : ℝ := a*u.1 + b*v.1
    let B : ℝ := a*u.2.1 + b*v.2.1
    let C₀ : ℝ := a*u.2.2 + b*v.2.2
    have eq : (fun x y => a*(init u v x y).1 + b*(init u v x y).2) =
        fun x y => A*x+B*y+C₀ := by
      funext x y; simp only [init,lin,A,B,C₀]; ring
    dsimp only
    by_cases e : B = 0
    · refine Or.inr ⟨rfl,A,C₀,fun x y => ?_⟩
      simpa only [e, zero_mul,add_zero] using congrFun (congrFun eq x) y
    rw [eq]
    exact Or.inl (affineStable A B C₀ e)
  | @next k F prev p hp ih =>
    left
    rcases ih with t|⟨_,A,C₀,l⟩
    · exact stepStable prev.exponents _ t _ (by simpa using hp)
    change Stable 2 (fun x y => a*(F y _).1 + b*(F y _).2)
    simp_rw [l]
    obtain ⟨N,hn,s⟩ := signedPolynomial (C A*X+C C₀)
    simp only [eval_add,eval_mul,eval_C,eval_X] at s
    obtain ⟨E,e,g⟩ := high (k := 2) (.inr rfl) N hn
    exact ⟨E,e,fun x y a b hy hb sig => s y b (g x y hy) (g a b hb) sig⟩

theorem Word.half (h : Word k F) (a b : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x y z : ℝ, Far k D x y → |y| ≤ |z| → (0 ≤ y ↔ 0 ≤ z) →
    0 ≤ a*(F x y).1 + b*(F x y).2 → 0 ≤ a*(F x z).1 + b*(F x z).2 := by
  rcases h.tests a b with ⟨D,hd,t⟩|⟨_,A,C₀,e⟩
  · refine ⟨D,hd,fun x y z u l s => t x y x z u ?_ s⟩
    exact lt_of_lt_of_le u (pow_le_pow_left₀ (abs_nonneg _) l _)
  refine ⟨1,one_pos,fun x y z _ _ _ => ?_⟩
  dsimp only at e
  rw [e,e]
  exact id

theorem Word.wedge (h : Word k F) {s t : ℝ} (hs : s < t) :
    ∃ D : ℝ, 0 < D ∧ ∀ x y z : ℝ, Far k D x y → |y| ≤ |z| → (0 ≤ y ↔ 0 ≤ z) →
      F x y ∈ sector s t → F x z ∈ sector s t := by
  have hp := Real.pi_pos
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-s)/Real.pi)
  have hw := (div_lt_iff₀ hp).mp hn
  clear hn
  have short (l r : ℝ) (hl : l < r) (w : r-l ≤ Real.pi) :
      ∃ D : ℝ, 0 < D ∧ ∀ x y z : ℝ, Far k D x y → |y| ≤ |z| → (0 ≤ y ↔ 0 ≤ z) →
        F x y ∈ sector l r → F x z ∈ sector l r := by
    obtain ⟨A,ha,u⟩ := h.half (-Real.sin l) (Real.cos l)
    obtain ⟨B,hb,v⟩ := h.half (Real.sin r) (-Real.cos r)
    refine ⟨max A B,lt_max_of_lt_left ha,fun x y z e d g m => ?_⟩
    obtain ⟨a,b⟩ := (short_arc hl w _ _).mp m
    refine (short_arc hl w _ _).mpr ⟨?_,?_⟩
    · linarith [u x y z (farMono (le_max_left _ _) e) d g (by linarith)]
    linarith [v x y z (farMono (le_max_right _ _) e) d g (by linarith)]
  induction n generalizing s with
  | zero => norm_num at hw; linarith
  | succ n ih =>
    push_cast at hw
    by_cases w : t-s ≤ Real.pi
    · exact short s t hs w
    let r := s+Real.pi
    have hsr : s < r := by unfold r; linarith
    have hrt : r < t := by unfold r; linarith
    obtain ⟨A,ha,u⟩ := short s r hsr (by unfold r; linarith)
    obtain ⟨B,hb,v⟩ := ih hrt (by unfold r; linarith)
    refine ⟨max A B,lt_max_of_lt_left ha,?_⟩
    rintro x y z e d g ⟨R₀,θ,hR,h₁,h₂,he⟩
    rcases le_total θ r with hθ|hθ
    · obtain ⟨a,b,aa,bb,cc,dd⟩ := u x y z (farMono (le_max_left _ _) e) d g
        ⟨R₀,θ,hR,h₁,hθ,he⟩
      exact ⟨a,b,aa,bb,cc.trans hrt.le,dd⟩
    obtain ⟨a,b,aa,bb,cc,dd⟩ := v x y z (farMono (le_max_right _ _) e) d g
      ⟨R₀,θ,hR,hθ,h₂,he⟩
    exact ⟨a,b,aa,hsr.le.trans bb,cc,dd⟩

theorem Word.path (h : Word k F) (P Q : ℚ[X]) :
    ∃ U V : ℚ[X], ∀ r : ℚ, F (P.eval r : ℚ) (Q.eval r : ℚ) =
      (((U.eval r : ℚ):ℝ),((V.eval r : ℚ):ℝ)) := by
  induction h generalizing P Q with
  | start a b =>
    let g := fun u : Triple => C u.1*P+C u.2.1*Q+C u.2.2
    exact ⟨g a,g b,fun r => by simp [init,lin,g]⟩
  | next _ p _ ih =>
    obtain ⟨U,V,h⟩ := ih Q (P-p.comp Q)
    refine ⟨U,V,fun r => ?_⟩
    rw [← h,shift,real_eval,eval_sub,eval_comp,Rat.cast_sub]

/-- A single integer step works for all samples, including the initial point. -/
theorem anchored (P : ℚ[X]) (i : ℤ) (h : P.eval 0 = (i:ℚ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, ∃ j : ℤ, P.eval ((D*n:ℕ):ℚ) = (j:ℚ) := by
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr
    (show (P - C (P.eval 0)).coeff 0 = 0 by simp [coeff_zero_eq_eval_zero])
  obtain ⟨D,hD,hq'⟩ := clear_values q
  refine ⟨D,hD,fun n => ?_⟩
  obtain ⟨j,hj⟩ := hq' (D*n)
  refine ⟨i+n*j,?_⟩
  have hh := congrArg (Polynomial.eval (↑(D*n) : ℚ)) hq
  rw [eval_sub,eval_C,eval_mul,eval_X,h] at hh
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,← hj]
  rw [sub_eq_iff_eq_add] at hh
  rw [hh]
  push_cast
  ring

abbrev pt (z : Plane) : ℝ × ℝ := ((z.1:ℝ),(z.2:ℝ))
theorem grid (h : Word k F) (x y d : ℚ) (z : Plane) (hz : F x y = pt z) :
    ∃ (M : ℕ) (P Q : ℚ[X]), 0 < M ∧ ∀ n : ℕ, ∃ w : Plane,
      F x ((y+d*(M*n:ℕ):ℚ):ℝ) = pt w ∧ P.eval (n:ℚ) = (w.1:ℚ) ∧ Q.eval (n:ℚ) = (w.2:ℚ) := by
  obtain ⟨P,Q,e⟩ := h.path (C x) (C y+C d*X)
  simp only [eval_C,eval_add,eval_mul,eval_X] at e
  have a := e 0
  rw [mul_zero,add_zero,hz] at a
  obtain ⟨D,hd,u⟩ := anchored P z.1 (by
    apply Rat.cast_injective (α := ℝ); rw [Rat.cast_intCast]; exact (congrArg Prod.fst a).symm)
  obtain ⟨E,he,v⟩ := anchored Q z.2 (by
    apply Rat.cast_injective (α := ℝ); rw [Rat.cast_intCast]; exact (congrArg Prod.snd a).symm)
  let A : ℚ[X] := C ((D*E:ℕ):ℚ)*X
  refine ⟨D*E,P.comp A,Q.comp A,by positivity,fun n => ?_⟩
  obtain ⟨i,hi⟩ := u (E*n)
  obtain ⟨j,hj⟩ := v (D*n)
  rw [← Nat.mul_assoc] at hi
  rw [← Nat.mul_assoc,Nat.mul_comm E D] at hj
  refine ⟨(i,j),?_,?_,?_⟩
  · rw [e,hi,hj,Rat.cast_intCast,Rat.cast_intCast]
  · rw [eval_comp,show A.eval (n:ℚ) = ((D*E*n:ℕ):ℚ) by simp [A],hi]
  rw [eval_comp,show A.eval (n:ℚ) = ((D*E*n:ℕ):ℚ) by simp [A],hj]

/-- The inverse identities are required on rational points only. -/
def Inverts (F : Inverse) (u v : R) : Prop :=
  (∀ z : ℚ × ℚ, F (evaluation u z) (evaluation v z) = ((z.1:ℝ),(z.2:ℝ))) ∧
  ∀ (a b : ℚ) (z : ℚ × ℚ), F a b = ((z.1:ℝ),(z.2:ℝ)) →
    evaluation u z = a ∧ evaluation v z = b

variable {s t : ℝ} {u v f : R} {p : ℚ[X]}
theorem signedTail (h : Word k F) (inv : Inverts F u v) (form : f = v+atBase u p)
    (z : Plane) (d : ℚ) (tail : ∀ r : ℝ, 0 ≤ r →
      F (integerEvaluation u z) ((integerEvaluation v z:ℝ)+d*r) ∈ sector s t) :
    ∃ (M : ℕ) (P Q : ℚ[X]), 0 < M ∧ ∀ n : ℕ, ∃ w ∈ cone s t,
      Row27.value (liftRat f) w = Row27.value (liftRat f) z + d*M*n ∧
      P.eval (n:ℚ) = (w.1:ℚ) ∧ Q.eval (n:ℚ) = (w.2:ℚ) := by
  have a : F (integerEvaluation u z) (integerEvaluation v z) = pt z := by
    simpa only [integerEvaluation,pt,Rat.cast_intCast] using inv.1 ((z.1:ℚ),(z.2:ℚ))
  obtain ⟨M,P,Q,hm,g⟩ := grid h _ _ d z a
  refine ⟨M,P,Q,hm,fun n => ?_⟩
  obtain ⟨w,hw,l,r⟩ := g n
  refine ⟨w,?_,?_,l,r⟩
  · change pt w ∈ sector s t
    rw [← hw]
    push_cast
    exact tail ((M:ℝ)*n) (by positivity)
  have e := inv.2 (integerEvaluation u z) (integerEvaluation v z+d*(M*n:ℕ))
    ((w.1:ℚ),(w.2:ℚ)) (by simpa only [Rat.cast_intCast] using hw)
  rw [lifted_value,lifted_value,form]
  have eq (x : Plane) : integerEvaluation (v+atBase u p) x =
      integerEvaluation v x + p.eval (integerEvaluation u x) := by
    unfold integerEvaluation; rw [← baseEval]; exact map_add _ _ _
  rw [eq,eq,show integerEvaluation u w = _ from e.1,show integerEvaluation v w = _ from e.2]
  push_cast
  ring

theorem positiveTail (h : Word k F) (inv : Inverts F u v) (form : f = v+atBase u p)
    (arc : ArcPair s t (liftRat f)) (z : Plane) (hz : z ∈ cone s t)
    (tail : ∀ r : ℝ, 0 ≤ r →
      F (integerEvaluation u z) ((integerEvaluation v z:ℝ)+r) ∈ sector s t) :
    ProgressionSection (cone s t) (Row27.value (liftRat f)) := by
  obtain ⟨M,P,Q,hm,g⟩ := signedTail h inv form z 1 (by simpa using tail)
  obtain ⟨r,hr⟩ := arc.1 hz
  change (r:ℝ) = Row27.value (liftRat f) z at hr
  let A : ℝ[X] := (X-C (r:ℝ))*C (M:ℝ)⁻¹
  refine ⟨M,r,(P.map (algebraMap ℚ ℝ)).comp A,(Q.map (algebraMap ℚ ℝ)).comp A,
    hm,Eventually.of_forall fun n => ?_⟩
  obtain ⟨w,hw,e,l,t⟩ := g n
  rw [← hr,Rat.cast_one,one_mul] at e
  have a : A.eval (Row27.value (liftRat f) w) = ((n:ℚ):ℝ) := by
    rw [e,show A = _ from rfl,eval_mul,eval_sub,eval_X,eval_C,eval_C,
      add_sub_cancel_left,Rat.cast_natCast]
    have m : (M:ℝ) ≠ 0 := by positivity
    field_simp
  refine ⟨w,hw,e,?_,?_⟩
  · rw [eval_comp,a,real_eval,l,Rat.cast_intCast]
  rw [eval_comp,a,real_eval,t,Rat.cast_intCast]

theorem uniformBound (h : Word k F) (inv : Inverts F u v) (form : f = v+atBase u p)
    (hs : s < t) (arc : ArcPair s t (liftRat f)) :
    ∃ D : ℝ, 0 < D ∧ ∀ z ∈ cone s t,
      |(integerEvaluation v z:ℝ)|^k ≤ D*(1+|(integerEvaluation u z:ℝ)|) := by
  obtain ⟨D,hd,test⟩ := h.wedge hs
  refine ⟨D,hd,fun z hz => le_of_not_gt fun bad => ?_⟩
  let x := (integerEvaluation u z:ℝ)
  let y := (integerEvaluation v z:ℝ)
  have initMem : F x y ∈ sector s t := by
    have a : F x y = pt z := by
      simpa only [x,y,integerEvaluation,pt,Rat.cast_intCast] using inv.1 ((z.1:ℚ),(z.2:ℚ))
    rw [a]; exact hz
  rcases le_or_gt 0 y with sign|sign
  · apply no_section hs arc
    refine positiveTail h inv form arc z hz (fun r hr => test x y (y+r) bad ?_ ?_ initMem)
    · rw [abs_of_nonneg sign,abs_of_nonneg (add_nonneg sign hr)]; linarith
    exact iff_of_true sign (add_nonneg sign hr)
  have tail (r : ℝ) (hr : 0 ≤ r) : F x (y+((-1:ℚ):ℝ)*r) ∈ sector s t := by
    push_cast
    apply test x y _ bad _ _ initMem
    · rw [abs_of_neg sign,abs_of_neg (by linarith : y + -1*r < 0)]; linarith
    exact iff_of_false sign.not_ge (by linarith)
  obtain ⟨M,_,_,hm,g⟩ := signedTail h inv form z (-1) tail
  obtain ⟨n,hn⟩ := exists_nat_gt (Row27.value (liftRat f) z)
  obtain ⟨w,hw,e,_,_⟩ := g n
  obtain ⟨i,hi⟩ := arc.1 hw
  change (i:ℝ) = Row27.value (liftRat f) w at hi
  push_cast at e
  have m : (1:ℝ) ≤ M := by exact_mod_cast hm
  nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) i]

theorem lastOfWord (h : Word k F) (inv : Inverts F u v) (form : f = v+atBase u p)
    (hp : 2 ≤ p.natDegree) (guard : k = 1 → 3 ≤ p.natDegree)
    (hs : s < t) (arc : ArcPair s t (liftRat f)) : LastStep s t f := by
  have vars (a b : ℚ) : ∃ z : ℚ × ℚ, evaluation u z = a ∧ evaluation v z = b := by
    obtain ⟨P,Q,e⟩ := h.path (C a) (C b)
    exact ⟨(P.eval 0,Q.eval 0),inv.2 a b _ (by simpa only [eval_C] using e 0)⟩
  obtain ⟨D,hd,le⟩ := uniformBound h inv form hs arc
  refine ⟨u,v,p,D,?_,?_,hd,form,hp,?_⟩
  · intro c eq
    obtain ⟨z,hz,_⟩ := vars (c+1) 0
    simp [eq,evaluation] at hz
  · intro c eq
    obtain ⟨z,_,hz⟩ := vars 0 (c+1)
    simp [eq,evaluation] at hz
  rcases h.exponents with rfl|rfl
  · exact Or.inl ⟨guard rfl,by simpa only [pow_one] using le⟩
  exact Or.inr (by simpa only [sq_abs] using le)


section Degrees
open MvPolynomial (totalDegree pderiv totalDegree_add totalDegree_mul totalDegree_sub
  totalDegree_mul_of_isDomain totalDegree_add_eq_left_of_totalDegree_lt
  totalDegree_add_eq_right_of_totalDegree_lt)
open Polynomial.Bivariate
local notation "X₀" => (MvPolynomial.X (0 : Fin 2) : R)
local notation "X₁" => (MvPolynomial.X (1 : Fin 2) : R)
local notation "c₀" => (MvPolynomial.C : ℚ →+* R)

theorem nz {g : R} (h : 0 < g.totalDegree) : g ≠ 0 := by
  intro e; simp [e] at h

theorem baseDegree (g : R) (hg : 0 < g.totalDegree) (P : ℚ[X]) :
    (atBase g P).totalDegree = g.totalDegree * P.natDegree := by
  induction P using Polynomial.recOnHorner with
  | M0 => simp
  | MC P a _ _ ih =>
    rw [map_add,baseC,natDegree_add_C]
    by_cases z : P.natDegree = 0
    · rw [z,mul_zero]
      exact Nat.eq_zero_of_le_zero ((totalDegree_add _ _).trans (by simp [ih,z]))
    rw [totalDegree_add_eq_left_of_totalDegree_lt (by
      rw [ih]; simpa using Nat.mul_pos hg (Nat.pos_of_ne_zero z)),ih]
  | MX P hP ih =>
    have nc (a : ℚ) : g ≠ c₀ a := by intro e; simp [e] at hg
    have inj : Function.Injective (atBase g) := transcendental_iff_injective.mp (nonconstant nc)
    rw [map_mul,baseX,totalDegree_mul_of_isDomain ((map_ne_zero_iff _ inj).mpr hP) (nz hg),
      ih,natDegree_mul_X hP,mul_add,mul_one]

theorem genSwap (gen : Generates u v 1) : Generates v u 1 := by
  have eq : (atPair v u).comp swap.toRingEquiv.toRingHom = atPair u v := by
    apply Polynomial.ringHom_ext
    · intro q
      induction q using Polynomial.induction_on' with
      | add p q a b =>
        rw [map_add,map_add,map_add,a,b]
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow]
        simp [RingHom.comp_apply,swap_C]
    simp [RingHom.comp_apply,swap_Y]
  intro i
  obtain ⟨P,h⟩ := gen i
  exact ⟨swap P,by rw [show atPair v u (swap P) = atPair u v P from DFunLike.congr_fun eq P,h]
                   simp⟩

theorem genShear (gen : Generates u v 1) (P : ℚ[X]) : Generates u (v-atBase u P) 1 := by
  intro i
  obtain ⟨Q,h⟩ := gen i
  refine ⟨Q.comp (X+C P),?_⟩
  unfold atPair
  rw [coe_eval₂RingHom,eval₂_comp,eval₂_add,eval₂_X,eval₂_C,sub_add_cancel]
  exact h

theorem genPos (gen : Generates u v 1) : 0 < u.totalDegree := by
  obtain ⟨P,Q,e⟩ := coordinates gen
  by_contra! z
  have l (a : ℚ) := congrArg Prod.fst (e (a,0)).2
  have zero := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero z)
  have a := l 0
  have b := l 1
  rw [zero] at a b
  simp only [evaluation,MvPolynomial.eval_C] at a b
  exact zero_ne_one (a.symm.trans b)

def jac (f g : R) := pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

theorem jacAdd (x y g : R) : jac (x+y) g = jac x g + jac y g := by
  unfold jac; rw [map_add,map_add]; ring

theorem jacMul (x y g : R) : jac (x*y) g = x*jac y g + y*jac x g := by
  unfold jac; rw [MvPolynomial.pderiv_mul,MvPolynomial.pderiv_mul]; ring

theorem jacBase (g : R) (P : ℚ[X]) : jac (atBase g P) g = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q a b => rw [map_add,jacAdd,a,b,add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,baseC,map_pow,baseX,jacMul]
    simp only [jac,MvPolynomial.pderiv_C,MvPolynomial.pderiv_pow]
    ring

theorem jacNe (gen : Generates u v 1) : jac v u ≠ 0 := by
  intro z
  have zero (P : ℚ[X][X]) : jac (atPair u v P) u = 0 := by
    induction P using Polynomial.recOnHorner with
    | M0 => simp [jac]
    | MC P a _ _ ih => rw [map_add,pairC,jacAdd,ih,jacBase,zero_add]
    | MX P _ ih => rw [map_mul,pairX,jacMul,ih,z,mul_zero,mul_zero,add_zero]
  have test (i : Fin 2) : jac (MvPolynomial.X i) u = 0 := by
    obtain ⟨P,h⟩ := gen i
    simpa [h] using zero P
  obtain ⟨i,h⟩ := R27Real66.derivativeWitness (genPos gen)
  fin_cases i
  · have t := test 1; simp [jac,MvPolynomial.pderiv_X] at t; exact h t
  have t := test 0
  simp [jac,MvPolynomial.pderiv_X] at t
  exact h t

theorem diffBound (x : R) (i : Fin 2) : (pderiv i x).totalDegree ≤ x.totalDegree-1 := by
  apply Finset.sup_le
  intro m hm
  have t := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at t
  have u := Origin62.bound x (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul t))
  rw [Origin62.weight]
  fin_cases i <;> simp at u <;> omega

theorem jacBound (x g : R) : (jac x g).totalDegree ≤ x.totalDegree+(g.totalDegree-1) := by
  apply (totalDegree_sub _ _).trans
  apply max_le <;> apply (totalDegree_mul _ _).trans
  · exact Nat.add_le_add ((diffBound x 0).trans (Nat.sub_le _ _)) (diffBound g 1)
  exact Nat.add_le_add ((diffBound x 1).trans (Nat.sub_le _ _)) (diffBound g 0)

theorem powDegree (g : R) (ng : g ≠ 0) (i : ℕ) : (g^i).totalDegree = i*g.totalDegree := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero _ ng) ng,ih,Nat.succ_mul]

theorem eig (g h : R) (P : ℚ[X]) (i : ℕ) :
    h * jac (atBase g P*h^i) g = i*jac h g*(atBase g P*h^i) := by
  rw [jacMul,jacBase]
  cases i with
  | zero => simp [jac]
  | succ i =>
    simp only [jac,MvPolynomial.pderiv_pow,Nat.add_sub_cancel]
    rw [pow_succ]
    ring

theorem jacSum (g : R) (S : Finset ℕ) (A : ℕ → R) :
    jac (∑ i ∈ S, A i) g = ∑ i ∈ S, jac (A i) g := by
  induction S using Finset.induction_on with
  | empty => simp [jac]
  | insert i S hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,jacAdd,ih]

/-- Remove one eigenspace without dividing by a possibly nonconstant Jacobian. -/
theorem kill (g h : R) (hg : 0 < g.totalDegree) (lt : g.totalDegree < h.totalDegree)
    (j : jac h g ≠ 0) (S : Finset ℕ) (A : ℕ → R) (i : ℕ) (hi : i ∈ S)
    (ev : ∀ a ∈ S, h * jac (A a) g = a * jac h g * A a) :
    (∑ a ∈ S.erase i, ((a:R)-i)*A a).totalDegree + 2 ≤
      (∑ a ∈ S, A a).totalDegree + 2*h.totalDegree := by
  let U := ∑ a ∈ S, A a
  let V := ∑ a ∈ S.erase i, ((a:R)-i)*A a
  have rel : jac h g*V = h*jac U g - i*jac h g*U := by
    have q : V = ∑ a ∈ S, ((a:R)-i)*A a := by
      rw [← Finset.add_sum_erase S (fun a => ((a:R)-i)*A a) hi,sub_self,zero_mul,zero_add]
    rw [q,show U = ∑ a ∈ S, A a from rfl,jacSum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha; rw [ev a ha]; ring
  have lower : V.totalDegree ≤ (jac h g*V).totalDegree := by
    by_cases z : V = 0
    · simp [z]
    rw [totalDegree_mul_of_isDomain j z]; omega
  rw [rel] at lower
  have c : (i:R).totalDegree = 0 := by
    rw [← map_natCast (c₀) i]; simp only [MvPolynomial.totalDegree_C]
  have a := (totalDegree_mul h (jac U g)).trans (Nat.add_le_add_left (jacBound U g) _)
  have b := totalDegree_mul ((i:R)*jac h g) U
  have d := totalDegree_mul (i:R) (jac h g)
  have e := jacBound h g
  have l := lower.trans (totalDegree_sub _ _)
  change V.totalDegree + 2 ≤ U.totalDegree + 2*h.totalDegree
  omega

/-- A highest-degree summand must have a companion if their sum drops. -/
theorem another (S : Finset ℕ) (A : ℕ → R) (M : ℕ) (i : ℕ) (hi : i ∈ S)
    (h : (A i).totalDegree = M) (cap : ∀ a ∈ S, (A a).totalDegree ≤ M)
    (drop : (∑ a ∈ S, A a).totalDegree < M) :
    ∃ a ∈ S.erase i, (A a).totalDegree = M := by
  by_contra! none
  rw [← Finset.add_sum_erase S A hi] at drop
  have bound : (∑ a ∈ S.erase i, A a).totalDegree ≤ M-1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro a ha
    have := cap a (Finset.mem_of_mem_erase ha)
    have := none a ha
    omega
  rw [totalDegree_add_eq_left_of_totalDegree_lt (by omega)] at drop
  omega

theorem gapBound (g h : R) (hg : 0 < g.totalDegree) (lt : g.totalDegree < h.totalDegree)
    (j : jac h g ≠ 0) (M : ℕ) (S : Finset ℕ) (A : ℕ → R) (b : ℕ)
    (ev : ∀ a ∈ S, h * jac (A a) g = a * jac h g * A a)
    (cap : ∀ a ∈ S, (A a).totalDegree ≤ M)
    (top : ∃ a ∈ S, (A a).totalDegree = M)
    (idx : ∀ a ∈ S, (A a).totalDegree = M → b ≤ a ∧ a*h.totalDegree ≤ M)
    (gap : ∀ a ∈ S, ∀ c ∈ S, (A a).totalDegree = M → (A c).totalDegree = M → a < c → a+2 ≤ c)
    (small : (∑ a ∈ S, A a).totalDegree ≤ b*h.totalDegree+1)
    (drop : (∑ a ∈ S, A a).totalDegree < M) : False := by
  induction S using Finset.strongInductionOn generalizing A b with
  | _ S ih =>
    let T := S.filter fun a => (A a).totalDegree = M
    have n : T.Nonempty := by
      obtain ⟨a,ha,e⟩ := top
      exact ⟨a,Finset.mem_filter.mpr ⟨ha,e⟩⟩
    let i := T.min' n
    obtain ⟨hi,e⟩ := Finset.mem_filter.mp (T.min'_mem n)
    obtain ⟨c,hc,r⟩ := another S A M i hi e cap drop
    have inc (a : ℕ) (ha : a ∈ S.erase i) (ea : (A a).totalDegree = M) :
        b+2 ≤ a ∧ a*h.totalDegree ≤ M := by
      obtain ⟨ne,m⟩ := Finset.mem_erase.mp ha
      have low : i ≤ a := T.min'_le a (Finset.mem_filter.mpr ⟨m,ea⟩)
      have l := gap i hi a m e ea (lt_of_le_of_ne low ne.symm)
      exact ⟨le_trans (Nat.add_le_add_right (idx i hi e).1 2) l,(idx a m ea).2⟩
    let B := fun a : ℕ => ((a:R)-i)*A a
    have de (a : ℕ) (ha : a ∈ S.erase i) : (B a).totalDegree = (A a).totalDegree := by
      have z : (a:R)-i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_erase.mp ha).1)
      by_cases zero : A a = 0
      · simp [B,zero]
      have ce : (a:R)-i = c₀ ((a:ℚ)-i) := by simp
      rw [show B a = _ from rfl,totalDegree_mul_of_isDomain z zero,ce,MvPolynomial.totalDegree_C,
        zero_add]
    have new := kill g h hg lt j S A i hi ev
    change (∑ a ∈ S.erase i, B a).totalDegree + 2 ≤ _ at new
    have reach := (Nat.mul_le_mul_right h.totalDegree (inc c hc r).1).trans (inc c hc r).2
    rw [Nat.add_mul] at reach
    apply ih (S.erase i) (Finset.erase_ssubset hi) B (b+2)
    · intro a ha
      have ce : (a:R)-i = c₀ ((a:ℚ)-i) := by simp
      have z : jac ((a:R)-i) g = 0 := by rw [ce]; simp [jac]
      unfold B
      rw [jacMul,z,mul_zero,add_zero,mul_left_comm,ev a (Finset.mem_of_mem_erase ha)]
      ring
    · intro a ha; rw [de a ha]; exact cap a (Finset.mem_of_mem_erase ha)
    · exact ⟨c,hc,(de c hc).trans r⟩
    · intro a ha; rw [de a ha]; exact inc a ha
    · intro a ha d hd; rw [de a ha,de d hd]
      exact gap a (Finset.mem_of_mem_erase ha) d (Finset.mem_of_mem_erase hd)
    · rw [Nat.add_mul]; omega
    omega

theorem dividesDegree (gen : Generates u v 1) (le : u.totalDegree ≤ v.totalDegree) :
    u.totalDegree ∣ v.totalDegree := by
  by_contra nd
  have hu := genPos gen
  have hv := genPos (genSwap gen)
  have lt : u.totalDegree < v.totalDegree := lt_of_le_of_ne le (fun e => nd (e ▸ dvd_refl _))
  have gt : 1 < u.totalDegree := by
    by_contra! t
    exact nd ((show u.totalDegree = 1 by omega).symm ▸ one_dvd _)
  obtain ⟨P,hP⟩ := gen 0
  rw [map_one,one_mul] at hP
  let A := fun i : ℕ => atBase u (P.coeff i)*v^i
  have eq : ∑ i ∈ P.support, A i = X₀ := by
    rw [← hP,atPair,coe_eval₂RingHom,eval₂_eq_sum]; rfl
  have one : (∑ i ∈ P.support, A i).totalDegree = 1 := by rw [eq]; simp
  have non : P.support.Nonempty := by
    by_contra! l; simp [l] at one
  have inj : Function.Injective (atBase u) := transcendental_iff_injective.mp
    (nonconstant (v := u) fun a e => by simp [e] at hu)
  have deg (a : ℕ) (ha : a ∈ P.support) :
      (A a).totalDegree = u.totalDegree*(P.coeff a).natDegree+a*v.totalDegree := by
    unfold A
    rw [totalDegree_mul_of_isDomain ((map_ne_zero_iff _ inj).mpr (mem_support_iff.mp ha))
      (pow_ne_zero _ (nz hv)),baseDegree u hu,powDegree _ (nz hv)]
  obtain ⟨m,hm,cap⟩ := Finset.exists_max_image P.support (fun i => (A i).totalDegree) non
  have drop : (∑ i ∈ P.support, A i).totalDegree < (A m).totalDegree := by
    have upper := MvPolynomial.totalDegree_finsetSum_le cap
    have pos : 0 < (A m).totalDegree := one.symm.le.trans upper
    rw [one,deg m hm]
    rw [deg m hm] at pos
    by_cases z : m = 0
    · rw [z,zero_mul,add_zero] at pos ⊢
      exact gt.trans_le (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left pos))
    exact lt_of_lt_of_le (gt.trans lt) ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero z)).trans
      (Nat.le_add_left _ _))
  apply gapBound u v hu lt (jacNe gen) (A m).totalDegree P.support A 0
    (fun a _ => eig u v (P.coeff a) a) cap ⟨m,hm,rfl⟩ _ _ (by simp [one]) drop
  · intro a ha e
    exact ⟨Nat.zero_le _,by rw [← e,deg a ha]; omega⟩
  intro a ha c hc ea ec ac
  by_contra! t
  have e := ea.trans ec.symm
  rw [deg a ha,deg c hc,show c = a+1 by omega,Nat.succ_mul] at e
  apply nd
  have q := Nat.dvd_sub (dvd_mul_right u.totalDegree (P.coeff a).natDegree)
    (dvd_mul_right u.totalDegree (P.coeff (a+1)).natDegree)
  rwa [show u.totalDegree*(P.coeff a).natDegree -
    u.totalDegree*(P.coeff (a+1)).natDegree = v.totalDegree by omega] at q

def rayMap (c : ℚ) : R →+* ℚ[X] := MvPolynomial.eval₂Hom C ![X,C c*X]

theorem rayExpansion (g : R) (c : ℚ) :
    rayMap c g = ∑ d ∈ g.support, C (g.coeff d*c^d 1)*X^(d 0+d 1) := by
  conv => lhs; rw [g.as_sum,map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  simp [rayMap,pow_add,mul_pow]
  ring

theorem rayLe (g : R) (c : ℚ) : (rayMap c g).natDegree ≤ g.totalDegree := by
  rw [rayExpansion]
  refine natDegree_sum_le_of_forall_le _ _ fun d h =>
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Origin62.bound _ h))

theorem fullRay (g : R) (hg : 0 < g.totalDegree) :
    ∃ c : ℚ, (rayMap c g).natDegree = g.totalDegree := by
  obtain ⟨c,_,h⟩ := Origin62.slope g hg
  refine ⟨c,le_antisymm (rayLe g c) (le_natDegree_of_ne_zero ?_)⟩
  have e : (rayMap c g).coeff g.totalDegree = (Origin62.leading g).eval (c:ℚ) := by
    rw [rayExpansion,finsetSum_coeff,Origin62.leading,eval_finsetSum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [coeff_C_mul_X_pow]; by_cases t : d 0+d 1 = g.totalDegree
    · simp [t]
    simp [t,Ne.symm t]
  rwa [e]

theorem rayBase (g : R) (c : ℚ) (hg : 0 < g.totalDegree)
    (full : (rayMap c g).natDegree = g.totalDegree) (P : ℚ[X]) :
    (rayMap c (atBase g P)).natDegree = (atBase g P).totalDegree := by
  have eq : rayMap c (atBase g P) = P.comp (rayMap c g) := by
    induction P using Polynomial.induction_on' with
    | add p q a b => rw [map_add,map_add,a,b,add_comp]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,baseC,baseX,map_mul,map_pow,
        mul_comp,C_comp,pow_comp,X_comp]
      simp [rayMap]
  rw [eq,natDegree_comp,full,baseDegree g hg,mul_comm]

theorem fullCompanion (gen : Generates u v 1) (h : 1 < v.totalDegree) (c : ℚ)
    (full : (rayMap c u).natDegree = u.totalDegree) :
    (rayMap c v).natDegree = v.totalDegree := by
  have ex : ∃ i : Fin 2, jac (MvPolynomial.X i) u ≠ 0 := by
    obtain ⟨i,h⟩ := R27Real66.derivativeWitness (genPos gen)
    fin_cases i
    · exact ⟨1,by simpa [jac,MvPolynomial.pderiv_X] using h⟩
    exact ⟨0,by simpa [jac,MvPolynomial.pderiv_X] using h⟩
  obtain ⟨i,hi⟩ := ex
  obtain ⟨P,e⟩ := gen i
  rw [map_one,one_mul] at e
  obtain ⟨B,hB⟩ := X_dvd_iff.mpr
    (show (P-C (P.coeff 0)).coeff 0 = 0 by simp)
  have l := congrArg (atPair u v) hB
  rw [map_sub,map_mul,pairX,pairC,e] at l
  let x : R := MvPolynomial.X i
  let a := atBase u (P.coeff 0)
  let b := atPair u v B
  change x - a = v*b at l
  have nb : b ≠ 0 := by
    intro z
    rw [z,mul_zero,sub_eq_zero] at l
    apply hi
    change jac x u = _
    rw [l,jacBase]
  have dx : x.totalDegree = 1 := by simp [x]
  have high : 1 < (v*b).totalDegree := by
    rw [totalDegree_mul_of_isDomain (nz (by omega)) nb]; omega
  have t : a = x + -(v*b) := by rw [← l]; ring
  have da : a.totalDegree = v.totalDegree+b.totalDegree := by
    rw [t,totalDegree_add_eq_right_of_totalDegree_lt (by
      rw [MvPolynomial.totalDegree_neg]; omega),MvPolynomial.totalDegree_neg,
      totalDegree_mul_of_isDomain (nz (by omega)) nb]
  have r : (rayMap c a).natDegree = a.totalDegree := rayBase u c (genPos gen) full _
  rw [da,t,map_add,map_neg,map_mul] at r
  have k := natDegree_add_le (p := rayMap c x) (q := -(rayMap c v*rayMap c b))
  rw [natDegree_neg,r] at k
  have m := natDegree_mul_le (p := rayMap c v) (q := rayMap c b)
  have := rayLe x c
  have := rayLe v c
  have := rayLe b c
  omega

/-- Choose a rational direction seeing the entire degree of the smaller
coordinate. Its leading ratio gives a strict elementary reduction. -/
theorem lowerDegree (gen : Generates u v 1) (le : u.totalDegree ≤ v.totalDegree)
    (hv : 1 < v.totalDegree) :
    ∃ P : ℚ[X], (v-atBase u P).totalDegree < v.totalDegree := by
  obtain ⟨n,hn⟩ := dividesDegree gen le
  obtain ⟨c,full⟩ := fullRay u (genPos gen)
  let G := rayMap c u
  let V := rayMap c v
  have e : V.natDegree = v.totalDegree := fullCompanion gen hv c full
  have ng : G ≠ 0 := by
    intro h
    change G.natDegree = u.totalDegree at full
    have := genPos gen
    simp [h] at full
    omega
  let a := V.leadingCoeff / (G^n).leadingCoeff
  let p := C a * X^n
  let w := v-atBase u p
  have ub : w.totalDegree ≤ v.totalDegree := by
    apply (totalDegree_sub _ _).trans
    rw [baseDegree u (genPos gen)]
    apply max_le le_rfl
    rw [hn]
    exact Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _))
  refine ⟨p,lt_of_le_of_ne ub fun eq => ?_⟩
  have eqw : w.totalDegree = v.totalDegree := eq
  have top : (rayMap c w).natDegree = w.totalDegree :=
    fullCompanion (genShear gen p) (by omega) c full
  have prod : (G^n).natDegree = v.totalDegree := by
    rw [natDegree_pow,show G.natDegree = _ from full,mul_comm,← hn]
  have cf : (rayMap c w).coeff v.totalDegree ≠ 0 := by
    rw [← eqw,← top]
    exact leadingCoeff_ne_zero.mpr (by intro z; rw [z,natDegree_zero] at top; omega)
  apply cf
  have calcW : rayMap c w = V-C a*G^n := by
    unfold w p
    rw [map_sub,map_mul,map_pow,baseX,baseC,map_mul,map_pow]
    simp [rayMap,G,V]
  rw [calcW,coeff_sub,coeff_C_mul,← e,coeff_natDegree,e,← prod,coeff_natDegree]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr (pow_ne_zero n ng))).symm

/-- Block reduction combines every subtraction, including a tie at its end. -/
theorem block (gen : Generates u v 1) (hu : 1 < u.totalDegree) :
    ∃ P : ℚ[X], (v-atBase u P).totalDegree < u.totalDegree := by
  induction v using WellFounded.induction (measure (fun a : R => a.totalDegree)).wf with
  | h v ih =>
    rcases lt_or_ge v.totalDegree u.totalDegree with lt|le
    · exact ⟨0,by simpa⟩
    obtain ⟨p,hp⟩ := lowerDegree gen le (hu.trans_le le)
    obtain ⟨q,hq⟩ := ih _ hp (genShear gen p)
    exact ⟨p+q,by rw [map_add,← sub_sub]; exact hq⟩

theorem blockAll (gen : Generates u v 1) :
    ∃ P : ℚ[X], (v-atBase u P).totalDegree ≤ u.totalDegree ∧
      (1 < u.totalDegree → (v-atBase u P).totalDegree < u.totalDegree) := by
  by_cases h : 1 < u.totalDegree
  · obtain ⟨p,t⟩ := block gen h
    exact ⟨p,t.le,fun _ => t⟩
  induction v using WellFounded.induction (measure (fun a : R => a.totalDegree)).wf with
  | h v ih =>
    rcases le_or_gt v.totalDegree u.totalDegree with le|lt
    · exact ⟨0,by simpa,fun p => (h p).elim⟩
    obtain ⟨p,hp⟩ := lowerDegree gen lt.le (lt_of_le_of_lt (genPos gen) lt)
    obtain ⟨q,hq,_⟩ := ih _ hp (genShear gen p)
    exact ⟨p+q,by rw [map_add,← sub_sub]; exact hq,fun p => (h p).elim⟩

theorem affineForm (g : R) (h : g.totalDegree = 1) :
    ∃ a b c : ℚ, g = c₀ a * X₀ + c₀ b * X₁ + c₀ c := by
  have deriv (i : Fin 2) : ∃ a : ℚ, pderiv i g = c₀ a := by
    have d := diffBound g i
    exact ⟨_,MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
  obtain ⟨a,ha⟩ := deriv 0
  obtain ⟨b,hb⟩ := deriv 1
  let L := c₀ a * X₀ + c₀ b * X₁
  have zero : (g-L).totalDegree = 0 := by
    by_contra! fail
    obtain ⟨i,t⟩ := R27Real66.derivativeWitness (Nat.pos_of_ne_zero fail)
    apply t
    fin_cases i <;> simp [L,MvPolynomial.pderiv_X,ha,hb]
  exact ⟨a,b,_,by rw [← MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp zero]; unfold L; ring⟩

theorem affineInverse (gen : Generates u v 1) (hu : u.totalDegree = 1) (hv : v.totalDegree = 1) :
    ∃ F : Inverse, Word 1 F ∧ Inverts F u v := by
  obtain ⟨a,b,c,e⟩ := affineForm u hu
  obtain ⟨d,r,q,l⟩ := affineForm v hv
  have ne : a*r-b*d ≠ 0 := by
    intro z
    apply jacNe gen
    rw [e,l]
    simp [jac,MvPolynomial.pderiv_X]
    have k := congrArg c₀ (sub_eq_zero.mp z)
    rw [map_mul,map_mul] at k
    linear_combination -k
  let D := a*r-b*d
  let A : Triple := (r/D,-b/D,(b*q-r*c)/D)
  let B : Triple := (-d/D,a/D,(d*c-a*q)/D)
  have nr : (D:ℝ) ≠ 0 := by exact_mod_cast ne
  have left (z : ℚ × ℚ) :
      init A B (evaluation u z) (evaluation v z) = ((z.1:ℝ),(z.2:ℝ)) := by
    rw [e,l]
    ext <;> simp [init,A,B,lin,evaluation] <;> field_simp <;> unfold D <;> push_cast <;> ring
  refine ⟨init A B,Word.start _ _,left,fun x y z hz => ?_⟩
  obtain ⟨P,Q,back⟩ := coordinates gen
  let w := (evaluation P (x,y),evaluation Q (x,y))
  have e₀ : evaluation u w = x := congrArg Prod.fst (back (x,y)).2
  have e₁ : evaluation v w = y := congrArg Prod.snd (back (x,y)).2
  have t := left w
  rw [e₀,e₁,hz] at t
  have eq : z = w := Prod.ext
    (Rat.cast_injective (α := ℝ) (congrArg Prod.fst t))
    (Rat.cast_injective (α := ℝ) (congrArg Prod.snd t))
  rw [eq]; exact ⟨e₀,e₁⟩

theorem reverseBlock (inv : Inverts F u (v-atBase u p)) : Inverts (shift F p) v u := by
  have e (z : ℚ × ℚ) : evaluation (v-atBase u p) z = evaluation v z - p.eval (evaluation u z) := by
    rw [← baseEval]; exact map_sub _ _ _
  constructor
  · intro z
    have t := inv.1 z
    rw [e,Rat.cast_sub] at t
    rw [shift,real_eval]; exact t
  intro x y z h
  rw [shift,real_eval,← Rat.cast_sub] at h
  obtain ⟨a,b⟩ := inv.2 _ _ _ h
  rw [e,a] at b
  exact ⟨sub_left_inj.mp b,a⟩

theorem strictBlock (gen : Generates u v 1) (lt : u.totalDegree < v.totalDegree) :
    ∃ P : ℚ[X], 2 ≤ P.natDegree ∧ v.totalDegree = u.totalDegree*P.natDegree ∧
      (v-atBase u P).totalDegree ≤ u.totalDegree ∧
      (1 < u.totalDegree → (v-atBase u P).totalDegree < u.totalDegree) := by
  obtain ⟨P,b,l⟩ := blockAll gen
  have d : v.totalDegree = u.totalDegree * P.natDegree := by
    have high := (totalDegree_sub v (v-atBase u P))
    rw [sub_sub_cancel] at high
    have low := totalDegree_add (v-atBase u P) (atBase u P)
    rw [sub_add_cancel] at low
    rw [baseDegree u (genPos gen)] at high low
    omega
  refine ⟨P,?_,d,b,l⟩
  by_contra! h
  have e := Nat.mul_le_mul_left u.totalDegree (show P.natDegree ≤ 1 by omega)
  rw [mul_one,← d] at e
  omega

theorem tower (gen : Generates u v 1) (le : u.totalDegree ≤ v.totalDegree)
    (rev : 1 < v.totalDegree → u.totalDegree < v.totalDegree) :
    ∃ (k : ℕ) (F : Inverse), Word k F ∧ Inverts F v u ∧ (k = 1 → v.totalDegree = 1) := by
  induction v using WellFounded.induction (measure (fun a : R => a.totalDegree)).wf
      generalizing u with
  | h v ih =>
    by_cases hv : 1 < v.totalDegree
    · have lt := rev hv
      obtain ⟨P,hP,_,b,l⟩ := strictBlock gen lt
      obtain ⟨k,F,h,inv,_⟩ := ih u lt (genSwap (genShear gen P)) b l
      exact ⟨2,shift F P,h.next P hP,reverseBlock inv,by omega⟩
    have := genPos gen
    obtain ⟨F,h,t⟩ := affineInverse (genSwap gen) (by omega) (by omega)
    exact ⟨1,F,h,t,fun _ => by omega⟩

theorem lastShear (hs : s < t) (hd : 2 < f.totalDegree) (arc : ArcPair s t (liftRat f))
    (coord : PlaneCoordinate f) : LastStep s t f := by
  have gen : ∃ w, Generates f w 1 := by
    rcases coord with h|⟨w,g⟩
    · exact h
    exact ⟨w,genSwap g⟩
  obtain ⟨w,g⟩ := gen
  obtain ⟨q,hq⟩ := block g (by omega)
  have pair := genSwap (genShear g q)
  obtain ⟨p,hp,degree,b,l⟩ := strictBlock pair hq
  obtain ⟨k,F,h,inv,guard⟩ := tower (genSwap (genShear pair p)) b l
  apply lastOfWord h inv (sub_add_cancel f _).symm hp _ hs arc
  intro one
  rw [guard one,one_mul] at degree
  omega

end Degrees
open scoped nonZeroDivisors

section Readings
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable (Y : Seat59.Fixed f)

/-- The same nonzero factor works for every actual section at the point. -/
theorem frameAt (m : ℕ) (p : Pt Y.G.π Seat56.ground) (q : R →+* Seat56.ground)
    (hp : p.val = spMap q ≫ Y.G.base.ι) :
    ∃ (B : Seat58.PowerBasis Y.C.frames.basis m) (e : Seat56.ground), e ≠ 0 ∧
      ∀ u : Sec Y m, Seat57.sectionAt B.β u p = q (read Y m u)*e := by
  obtain ⟨B⟩ := Y.C.equations.tensor.powers Y.C.frames.basis m
  let h := Y.C.whole.inside p q hp
  let t := restrictSection Y.model Y.C.whole.t
  let e := OAI.NumberTheory.Vojta.value Y.C.frames.basis t p.val h
  have ne : e ≠ 0 := (Seat58.unitAt Y.C.frames.basis t p.val h
    (Y.C.whole.baseChange _ h)).ne_zero
  refine ⟨B,e^m,pow_ne_zero _ ne,fun u => ?_⟩
  obtain ⟨c,ec,eq⟩ := Y.C.equations.affine m u p q hp
  exact (Seat59.evaluate B u t p h c ec).trans (by rw [eq])

theorem ratioAt (m : ℕ) (u v : Sec Y m) (p : Pt Y.G.π Seat56.ground)
    (q : R →+* Seat56.ground) (hp : p.val = spMap q ≫ Y.G.base.ι) (hn : q (read Y m v) ≠ 0) :
    ∃ B : Seat58.PowerBasis Y.C.frames.basis m, Seat57.sectionAt B.β v p ≠ 0 ∧
      Seat57.sectionAt B.β u p / Seat57.sectionAt B.β v p = q (read Y m u) / q (read Y m v) := by
  obtain ⟨B,e,ne,h⟩ := frameAt Y m p q hp
  rw [← show q (read Y m u)*e / (q (read Y m v)*e) = q (read Y m u) / q (read Y m v)
    from mul_div_mul_right _ _ ne]
  exact ⟨B,by rw [h]; exact mul_ne_zero hn ne,by rw [h,h]⟩

/-- Scalar extension of the image of all actual sections, in the plane frame. -/
def extendedImage (m : ℕ) : Submodule L A :=
  Submodule.span L (Set.range fun u : Sec Y m => extend L (read Y m u))

/-- Project a normalized relation coefficient by coefficient. The left
inverse is only linear. No retraction of fields is assumed. -/
theorem extendIndependent {ι : Type} {v : ι → R} (h : LinearIndependent ℚ v) :
    LinearIndependent L (fun i => extend L (v i)) := by
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ L)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ L).injective)
  have re (x : ℚ) : r (algebraMap ℚ L x) = x := LinearMap.congr_fun hr x
  have scale (a : L) (x : ℚ) : r (a * algebraMap ℚ L x) = r a * x := by
    rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  rw [linearIndependent_iff']
  intro s a rel i hi
  by_contra ne
  let c := fun j => (a i)⁻¹ * a j
  have norm : ∑ j ∈ s, c j • extend L (v j) = 0 := by
    simpa only [Finset.smul_sum,smul_smul,c,smul_zero] using
      congrArg (fun w : A => (a i)⁻¹ • w) rel
  have q : ∑ j ∈ s, r (c j) • v j = 0 := by
    refine MvPolynomial.ext _ _ fun d => ?_
    have z := congrArg (fun w : A => r (w.coeff d)) norm
    simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,AddMonoidAlgebra.coeff_zero,
      extend,MvPolynomial.coeff_map,smul_eq_mul,map_sum,scale] at z ⊢
    simpa using z
  have bad := linearIndependent_iff'.mp h s (fun j => r (c j)) q i hi
  have one : c i = algebraMap ℚ L 1 := by rw [map_one]; exact inv_mul_cancel₀ ne
  rw [one,re] at bad
  exact one_ne_zero bad

open TensorProduct in
/-- Scalar extension of the genuine global section space before any
restriction. The range inside the polynomial ring is exactly the stated
span, and the map is prescribed on every pure tensor. -/
theorem tensorRead (m : ℕ) :
    letI := globals Y.G.π (tensorPow Y.bundle m)
    ∃ T : (L ⊗[ℚ] Sec Y m) →ₗ[L] A, Function.Injective T ∧
      LinearMap.range T = extendedImage Y m ∧
      ∀ (a : L) (u : Sec Y m), T (a ⊗ₜ[ℚ] u) = a • extend L (read Y m u) := by
  let _ := globals Y.G.π (tensorPow Y.bundle m)
  let b := Module.Free.chooseBasis ℚ (Sec Y m)
  let P := fun i => extend L (read Y m (b i))
  let T := (b.baseChange L).constr L P
  have onB (i) : T ((b.baseChange L) i) = P i := Module.Basis.constr_basis _ _ _ _
  have inj : Function.Injective T := by
    apply LinearMap.injective_of_linearIndependent (f := T) (b.baseChange L).span_eq
    rw [show T ∘ (b.baseChange L) = P from funext onB]
    exact extendIndependent (b.linearIndependent.map' (Y.C.E.read m)
      (LinearMap.ker_eq_bot.mpr (Y.C.E.inject m)))
  have pureOne (u : Sec Y m) : T ((1:L) ⊗ₜ[ℚ] u) = extend L (read Y m u) := by
    have hu : u ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      simpa only [Module.Basis.baseChange_apply] using onB i
    | zero => simp [R27Sector65.read]
    | add x y _ _ h k => rw [tmul_add,map_add,h,k]; simp [R27Sector65.read]
    | smul c x _ h =>
      rw [← smul_tmul,Algebra.smul_def,mul_one,← mul_one (algebraMap ℚ L c),
        ← smul_eq_mul,← smul_tmul',map_smul,h]
      unfold R27Sector65.read
      rw [map_smul,MvPolynomial.smul_eq_C_mul,MvPolynomial.smul_eq_C_mul,map_mul]
      simp [extend]
  have pureTensor (a : L) (u : Sec Y m) : T (a ⊗ₜ[ℚ] u) = a • extend L (read Y m u) := by
    rw [← pureOne,← map_smul,smul_tmul',smul_eq_mul,mul_one]
  refine ⟨T,inj,le_antisymm ?_ ?_,pureTensor⟩
  · rintro _ ⟨w,rfl⟩
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul a u =>
      rw [pureTensor]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  exact ⟨_,pureOne u⟩

theorem overComposed (comp : Composed Y) (m : ℕ) :
    ∃ Q : R, ∀ P ∈ extendedImage Y m, ∃ a : L[X], P = pol f a * extend L Q := by
  obtain ⟨Q,b⟩ : ∃ Q : R, ∀ P ∈ Y.adj.W m, ∃ a : ℚ[X], P = atBase f a * Q := by
    rcases comp m with z|⟨Q,_,_,h⟩
    · exact ⟨0,fun P h => ⟨0,by rw [mul_zero]; exact z P h⟩⟩
    exact ⟨Q,h⟩
  have ch (p : ℚ[X]) : extend L (atBase f p) = pol f (p.map (algebraMap ℚ L)) := by
    induction p using Polynomial.induction_on' with
    | add p q a d => rw [map_add,map_add,a,d,Polynomial.map_add,map_add]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,baseC,baseX,map_mul,map_pow,
        Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
      simp [pol,extend]
  refine ⟨Q,fun P h => ?_⟩
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨p,hp⟩ := b (read Y m u) ⟨u,rfl⟩
    exact ⟨p.map (algebraMap ℚ L),by dsimp only; rw [hp,map_mul,ch]⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ a b =>
    obtain ⟨p,rfl⟩ := a
    obtain ⟨q,rfl⟩ := b
    exact ⟨p+q,by rw [map_add,add_mul]⟩
  | smul c x _ a =>
    obtain ⟨p,rfl⟩ := a
    exact ⟨C c*p,by rw [map_mul,MvPolynomial.smul_eq_C_mul,mul_assoc]; simp [pol]⟩

theorem scalarRatios (comp : Composed Y) (m : ℕ) {P Q : A}
    (a : P ∈ extendedImage Y m) (b : Q ∈ extendedImage Y m) (n : Q ≠ 0) :
    ∃ p q : L[X], pol f q ≠ 0 ∧ P * pol f q = Q * pol f p := by
  obtain ⟨H,e⟩ := overComposed Y comp m
  obtain ⟨p,rfl⟩ := e P a
  obtain ⟨q,rfl⟩ := e Q b
  exact ⟨p,q,left_ne_zero_of_mul n,by ring⟩

theorem rationalRatios (comp : Composed Y) {m : ℕ} {P Q : R}
    (p : P ∈ Y.adj.W m) (q : Q ∈ Y.adj.W m) (n : Q ≠ 0) :
    inc P / inc Q ∈ IntermediateField.adjoin ℚ {inc f} := by
  obtain ⟨u,rfl⟩ := p
  obtain ⟨v,rfl⟩ := q
  apply genericConstant n
  by_contra! fail
  exact rankOneOfComposed Y comp ⟨m,u,v,n,fail⟩

/-- Addition is only needed to supply two sections at a single positive power. -/
def Moving : Prop := ∃ m, 0 < m ∧ 1 < Module.finrank ℚ (Y.adj.W m)

theorem movingPair (hd : 0 < f.totalDegree) (comp : Composed Y) (move : Moving Y) :
    ¬ RigidPole Y ∧ ∃ (m : ℕ) (Q : R), 0 < m ∧ Q ≠ 0 ∧ Q ∈ Y.adj.W m ∧
      g0 Y * Q ∈ Y.adj.W m ∧ ClearsAll Y m Q := by
  obtain ⟨m,hm,gt⟩ := move
  have nr : ¬RigidPole Y := fun r => gt.not_ge ((commonLimit Y hd comp m).2 r hm)
  obtain ⟨Q,n,w,nd,k,_,_,l⟩ := (stringAt Y hd comp m).resolve_left
    (fun z => by rw [z,finrank_bot] at gt; omega)
  have nq : Q ≠ 0 := fun z => nd (by rw [z]; exact dvd_zero _)
  have p : g0 Y * Q ∈ Y.adj.W m := by simpa only [pow_one] using (k 1).mpr (by omega)
  have ne := Seat59.inc_ne nq
  refine ⟨nr,m,Q,hm,nq,w,p,ne,?_⟩
  intro i _ c
  have zero : c = 0 ↔ Y.C.a i = 0 := by
    unfold c
    exact ⟨fun h => eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left ne),
      fun z => by rw [z,zero_pow hm.ne',mul_zero]⟩
  refine ⟨zero,fun e => ⟨mt zero.mp e,?_⟩⟩
  have good : inc (g0 Y * Q) * Y.C.a i ^ m ∈ (Y.D.v i).R := (Y.adj.regular _ _).mp p i
  rw [map_mul,mul_assoc] at good
  have ng := Seat59.inc_ne Y.genuine
  have v := ((Y.D.v i).regular _).mp good |>.resolve_left (mul_ne_zero ng (mt zero.mp e))
  rw [(Y.D.v i).product ng (mt zero.mp e)] at v
  exact neg_le_iff_add_nonneg.mpr (by rw [add_comm]; exact v)

end Readings

section Clearing
/-- The only comparison required of divisorial orders is an equality of
section spaces, in every power of the same log line at the same level.
In particular we need no bijection with the indices of the selected chart. -/
structure SectionOrders (Y : Seat59.Fixed f) where
  I : Type
  fin : Finite I
  v : I → Seat59.Place
  a : I → K
  regular : ∀ m P, P ∈ Y.adj.W m ↔ ∀ i, inc P * a i ^ m ∈ (v i).R

def chartOrders (Y : Seat59.Fixed f) : SectionOrders Y :=
  ⟨Y.D.I,Y.D.fin,Y.D.v,Y.C.a,Y.adj.regular⟩

variable {Y : Seat59.Fixed f} (D : SectionOrders Y)
def fixedAt (i : D.I) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ Q ∈ Y.adj.W m, Q ≠ 0 →
    inc Q * D.a i ^ m ≠ 0 ∧ (D.v i).v (inc Q * D.a i ^ m) = 0

def overBase (i : D.I) : Prop :=
  ∀ P ∈ Algebra.adjoin ℚ {f}, P ≠ 0 → (D.v i).v (inc P) = 0

theorem fixedOverBase (hd : 0 < f.totalDegree) (move : ¬RigidPole Y)
    (i : D.I) (fix : fixedAt D i) : overBase D i := by
  intro P hP np
  obtain ⟨m,H,hm,nh,h,k⟩ := (multiplierIff Y (active Y hd move).2 _).mpr
    (baseAdmitted Y hd move hP)
  obtain ⟨n,z⟩ := fix m hm H h nh
  have eq := (fix m hm _ k (mul_ne_zero np nh)).2
  rwa [map_mul,mul_assoc,(D.v i).product (Seat59.inc_ne np) n,z,add_zero] at eq

/-- In any such presentation the chosen section carries all pole
multiplicities at once, including components not in the original list. -/
theorem allOrders {m : ℕ} {Q : R} (nq : Q ≠ 0)
    (g : g0 Y * Q ∈ Y.adj.W m) (i : D.I) (na : D.a i ≠ 0) :
    -(D.v i).v (inc (g0 Y)) ≤ (D.v i).v (inc Q * D.a i^m) := by
  have n := mul_ne_zero (Seat59.inc_ne nq) (pow_ne_zero m na)
  have h := (D.regular _ _).mp g i
  rw [map_mul,mul_assoc] at h
  have ng := Seat59.inc_ne Y.genuine
  have le := ((D.v i).regular _).mp h |>.resolve_left (mul_ne_zero ng n)
  rw [(D.v i).product ng n] at le
  exact neg_le_iff_add_nonneg.mpr (by rw [add_comm]; exact le)

/-- A local coefficient may already vanish. No valuation at zero is needed. -/
theorem localSlack (i : D.I) (miss : ¬fixedAt D i) (x : K) :
    ∃ (m : ℕ) (H : R), H ≠ 0 ∧ H ∈ Y.adj.W m ∧
      x*(inc H*D.a i^m) ∈ (D.v i).R := by
  unfold fixedAt at miss
  push Not at miss
  obtain ⟨m,_,H,h,nh,fail⟩ := miss
  let d := D.v i
  let z := inc H * D.a i^m
  let n := (-d.v x).toNat+1
  have pos : 0 < n := Nat.succ_pos _
  refine ⟨m*n,H^n,pow_ne_zero _ nh,Y.adj.raise h _,?_⟩
  rw [map_pow,pow_mul,← mul_pow]
  change x*z^n ∈ d.R
  by_cases a : x = 0
  · simp [a]
  by_cases b : z = 0
  · simp [b,zero_pow pos.ne']
  have good : z ∈ d.R := (D.regular _ _).mp h i
  have lo := ((d.regular _).mp good).resolve_left b
  have nz : d.v z ≠ 0 := fail b
  have step := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ d.v z by omega) (Int.natCast_nonneg n)
  apply (d.regular _).mpr
  right
  rw [d.product a (pow_ne_zero _ b),d.power b]
  have : -d.v x < (n:ℤ) := by unfold n; omega
  omega

theorem saturate {b : ℕ} {P : R}
    (test : ∀ i, fixedAt D i → inc P*D.a i^b ∈ (D.v i).R) :
    ∃ (n : ℕ) (H : R), H ≠ 0 ∧ H ∈ Y.adj.W n ∧ P*H ∈ Y.adj.W (b+n) := by
  have aux (T : Finset D.I) :
      ∃ (n : ℕ) (H : R), H ≠ 0 ∧ H ∈ Y.adj.W n ∧
        ∀ i ∈ T, (inc P*D.a i^b)*(inc H*D.a i^n) ∈ (D.v i).R := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨0,1,one_ne_zero,(D.regular _ _).mpr fun i => by simp,
        fun i hi => (Finset.notMem_empty _ hi).elim⟩
    | @insert i T _ ih =>
      obtain ⟨m,H,ne,h,ok⟩ := ih
      by_cases fixed : fixedAt D i
      · refine ⟨m,H,ne,h,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl|mem
        · exact mul_mem (test _ fixed) ((D.regular _ _).mp h _)
        exact ok _ mem
      obtain ⟨n,Q,nq,q,z⟩ := localSlack D i fixed (inc P * D.a i^b)
      refine ⟨m+n,H*Q,mul_ne_zero ne nq,Y.adj.multiply h q,fun j hj => ?_⟩
      rw [map_mul,pow_add,mul_mul_mul_comm (inc H)]
      rcases Finset.mem_insert.mp hj with rfl|mem
      · rw [mul_left_comm]
        exact mul_mem ((D.regular _ _).mp h _) z
      rw [← mul_assoc]
      exact mul_mem (ok _ mem) ((D.regular _ _).mp q _)
  let _ := D.fin
  let _ := Fintype.ofFinite D.I
  obtain ⟨n,H,ne,h,l⟩ := aux Finset.univ
  refine ⟨n,H,ne,h,(D.regular _ _).mpr fun i => ?_⟩
  rw [map_mul,pow_add,mul_mul_mul_comm]
  exact l _ (Finset.mem_univ _)

/-- The pole condition required of a function on the actual generic curve.
The affine test is in the localized plane, before any closed restriction. -/
def Fits (m : ℕ) (Q : R) (b : ℕ) (x : K) : Prop :=
  x*inc Q^b ∈ Set.range (toField f) ∧
  ∀ i, overBase D i → fixedAt D i → x*(inc Q*D.a i^m)^b ∈ (D.v i).R

/-- One base scalar and a single final power. The exponent N and the
scalar are chosen before imposing regularity on the resulting section. -/
theorem clearVertical (hd : 0 < f.totalDegree) (comp : Composed Y) (move : ¬RigidPole Y)
    {m : ℕ} (hm : 0 < m) {Q : R} (nq : Q ≠ 0) (q : Q ∈ Y.adj.W m)
    {b : ℕ} {x : K} (fit : Fits D m Q b x) :
    ∃ (N : ℕ) (B : E f) (P : R), b ≤ N ∧ B ≠ 0 ∧ P ∈ Y.adj.W (m*N) ∧
      Q^N ∈ Y.adj.W (m*N) ∧ inc P / inc (Q^N) = B.val*x := by
  obtain ⟨⟨y,ey⟩,hor⟩ := fit
  obtain ⟨⟨P,d⟩,eq⟩ := IsLocalization.surj (S f) y
  obtain ⟨bd,nd⟩ := memS.mp d.property
  change y*j f d.val = j f P at eq
  have rep := congrArg (toField f) eq
  rw [map_mul,ey,toField_j,toField_j] at rep
  have atFixed (i : D.I) (h : fixedAt D i) :
      inc P * D.a i^(m*b) ∈ (D.v i).R := by
    have r := hor i (fixedOverBase D hd move i h) h
    rw [mul_pow] at r
    have t : inc d.val ∈ (D.v i).R := ((D.v i).regular _).mpr
      (.inr (fixedOverBase D hd move i h d.val bd nd).ge)
    have e := mul_mem r t
    rw [← rep,pow_mul]
    convert e using 1 ; ring
  obtain ⟨n,H,nh,h,ph⟩ := saturate D atFixed
  have z : H^m ∈ Y.adj.W (m*n) := (Nat.mul_comm n m) ▸ Y.adj.raise h m
  have a := rationalRatios Y comp z (Y.adj.raise q n) (pow_ne_zero n nq)
  let B : E f := ⟨inc d.val*(inc (H^m)/inc (Q^n)),mul_mem (memField bd) a⟩
  have hn := Seat59.inc_ne nh
  have qn := Seat59.inc_ne nq
  have nn : B ≠ 0 := by
    intro e
    have u : inc d.val*(inc (H^m)/inc (Q^n)) = 0 := congrArg Subtype.val e
    rw [map_pow,map_pow] at u
    exact mul_ne_zero (Seat59.inc_ne nd)
      (div_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ qn)) u
  refine ⟨b+n,B,P*H^m,Nat.le_add_right _ _,nn,?_,Y.adj.raise q _,?_⟩
  · have reg := Y.adj.multiply ph (Y.adj.raise h (m-1))
    rw [mul_assoc,← pow_succ',Nat.sub_add_cancel hm] at reg
    have e : m*b+n+n*(m-1) = m*(b+n) := by
      rw [add_assoc,add_comm n (n*(m-1)),← Nat.mul_succ,show (m-1).succ = m by omega]; ring
    rwa [e] at reg
  change inc (P*H^m) / inc (Q^(b+n)) = inc d.val*(inc (H^m)/inc (Q^n))*x
  rw [map_mul,← rep,map_pow,map_pow,map_pow,pow_add]
  field_simp

theorem horizontalConstants (hd : 0 < f.totalDegree) (comp : Composed Y) (move : ¬RigidPole Y)
    {m : ℕ} (hm : 0 < m) {Q : R} (nq : Q ≠ 0) (q : Q ∈ Y.adj.W m)
    {b : ℕ} {x : K} (fit : Fits D m Q b x) :
    x ∈ IntermediateField.adjoin ℚ {inc f} := by
  obtain ⟨N,B,P,_,ne,p,w,e⟩ := clearVertical D hd comp move hm nq q fit
  have l := rationalRatios Y comp p w (pow_ne_zero _ nq)
  rw [e] at l
  have nb : B.val ≠ 0 := fun z => ne (Subtype.ext z)
  simpa only [mul_div_cancel_left₀ _ nb] using
    (IntermediateField.adjoin ℚ {inc f}).div_mem l B.property

end Clearing

section TwoMarks

/-- Coordinate ring of a projective line with one *closed quadratic*
point removed, embedded in its rational function field. -/
abbrev intoRat {k : Type} [Field k] := algebraMap k[X] (RatFunc k)
def QuadraticModel (k D : Type) [Field k] [CommRing D] : Prop :=
  ∃ (q : k[X]) (ι : D →+* RatFunc k), Irreducible q ∧ q.natDegree = 2 ∧
    Function.Injective ι ∧ ∀ w, w ∈ Set.range ι ↔
      ∃ (P : k[X]) (n : ℕ), P.natDegree ≤ 2*n ∧ w = intoRat P / intoRat (q^n)

theorem noQuadraticModel (k D : Type) [Field k] [CommRing D] [UniqueFactorizationMonoid D] :
    ¬ QuadraticModel k D := by
  rintro ⟨q,ι,irr,d,inj,rangeI⟩
  have nq : intoRat q ≠ 0 := RatFunc.algebraMap_ne_zero irr.ne_zero
  have deg (w : D) : (ι w).intDegree ≤ 0 := by
    obtain ⟨P,n,l,e⟩ := (rangeI _).mp ⟨w,rfl⟩
    by_cases z : P = 0
    · rw [e,z,map_zero,zero_div,RatFunc.intDegree_zero]
    rw [e,RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero z)
      (RatFunc.algebraMap_ne_zero (pow_ne_zero n irr.ne_zero)),RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial,natDegree_pow,d]
    omega
  have constants (c : k) : intoRat (C c) ∈ Set.range ι :=
    (rangeI _).mpr ⟨C c,0,by simp,by simp⟩
  have unit (x : D) (P : k[X]) (h : IsUnit P) (e : ι x = intoRat P) : IsUnit x := by
    obtain ⟨c,hc,rfl⟩ := Polynomial.isUnit_iff.mp h
    obtain ⟨y,hy⟩ := constants (c⁻¹)
    refine isUnit_iff_exists_inv.mpr ⟨y,?_⟩
    apply inj
    rw [map_mul,e,hy,← map_mul,← map_mul,mul_inv_cancel₀ hc.ne_zero,map_one,map_one,map_one]
  have small (x y : D) (e : ι x * ι y = 1/intoRat q) (h : ¬ IsUnit x) :
      (ι x).intDegree ≤ -2 := by
    obtain ⟨P,n,l,a⟩ := (rangeI _).mp ⟨x,rfl⟩
    obtain ⟨U,m,_,b⟩ := (rangeI _).mp ⟨y,rfl⟩
    have fact : P * U * q = q^(n+m) := by
      apply RatFunc.algebraMap_injective k
      rw [a,b,div_mul_div_comm] at e
      have w := (div_eq_div_iff (mul_ne_zero
        (RatFunc.algebraMap_ne_zero (pow_ne_zero n irr.ne_zero))
        (RatFunc.algebraMap_ne_zero (pow_ne_zero m irr.ne_zero))) nq).mp e
      rw [one_mul] at w
      simpa only [map_mul,pow_add,map_pow] using w
    obtain ⟨j,_,assoc⟩ := (dvd_prime_pow irr.prime (n+m)).mp
      (show P ∣ q^(n+m) from ⟨U*q,by rw [← mul_assoc,fact]⟩)
    obtain ⟨a₀,ha⟩ := assoc.symm
    have eq : P = q^j*a₀ := ha.symm
    have pd : P.natDegree = j*2 := by
      rw [eq,natDegree_mul (pow_ne_zero _ irr.ne_zero) a₀.ne_zero,natDegree_pow,d,
        natDegree_eq_zero_of_isUnit a₀.isUnit,add_zero]
    have ne : j ≠ n := by
      rintro rfl
      apply h (unit x a₀ a₀.isUnit ?_)
      rw [a,eq,map_mul,mul_div_cancel_left₀ _ (RatFunc.algebraMap_ne_zero
        (pow_ne_zero _ irr.ne_zero))]
    have pn : P ≠ 0 := by rw [eq]; exact mul_ne_zero (pow_ne_zero _ irr.ne_zero) a₀.ne_zero
    rw [a,RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero pn)
      (RatFunc.algebraMap_ne_zero (pow_ne_zero n irr.ne_zero)),RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial,natDegree_pow,d,pd]
    omega
  obtain ⟨a,ha⟩ := (rangeI (1/intoRat q)).mpr ⟨1,1,by simp,by simp⟩
  have da : (ι a).intDegree = -2 := by
    rw [ha,RatFunc.intDegree_div (one_ne_zero : (1:RatFunc k) ≠ 0) nq,RatFunc.intDegree_one,
      RatFunc.intDegree_polynomial,d]; norm_num
  have na : ι a ≠ 0 := by rw [ha]; exact div_ne_zero one_ne_zero nq
  have nu : ¬IsUnit a := by
    rintro ⟨v,rfl⟩
    have h := deg (v⁻¹: (D)ˣ)
    have k := RatFunc.intDegree_mul na ((v⁻¹).isUnit.map ι).ne_zero
    rw [← map_mul,Units.mul_inv,map_one,RatFunc.intDegree_one,da] at k
    omega
  have ir : Irreducible a := by
    refine ⟨nu,fun x y e => ?_⟩
    by_contra! bad
    have xy : ι x*ι y = 1/intoRat q := by rw [← map_mul,← e,ha]
    have x₀ := small x y xy bad.1
    have y₀ := small y x (by rw [mul_comm,xy]) bad.2
    rw [e,map_mul] at da na
    rw [RatFunc.intDegree_mul (left_ne_zero_of_mul na) (right_ne_zero_of_mul na)] at da
    omega
  obtain ⟨b,hb⟩ := (rangeI (intoRat X/intoRat q)).mpr ⟨X,1,by simp,by simp⟩
  obtain ⟨c,hc⟩ := (rangeI (intoRat (X^2)/intoRat q)).mpr ⟨X^2,1,by simp,by simp⟩
  have ab : a ∣ b*b := by
    refine ⟨c,inj ?_⟩
    rw [map_mul,map_mul,hb,hc,ha,map_pow]; ring
  have prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp ir
  obtain ⟨z,hz⟩ := or_self_iff.mp (prime.dvd_or_dvd ab)
  have e := congrArg ι hz
  rw [hb,map_mul,ha,one_div,inv_mul_eq_div] at e
  have zz : ι z = intoRat X := (div_left_inj' nq).mp e.symm
  have dd := deg z
  rw [zz,RatFunc.intDegree_polynomial,natDegree_X] at dd
  norm_num at dd

theorem noQuadraticOpen (f : R) : ¬ QuadraticModel Kt (generic f) :=
  noQuadraticModel Kt _

end TwoMarks

section Lines

/-- The two coordinate functions are polynomial in the same element of
the rational generic affine ring. No transcendence assumption. -/
def OneMark (f : R) : Prop :=
  ∃ x : FibreRing f, ∀ i : Fin 2, j f (MvPolynomial.X i) ∈ Algebra.adjoin (E f) {x}

theorem oneMarkLine (hd : 2 < f.totalDegree) (reg : Regular f) (h : OneMark f) :
    Nonempty (FibreRing f ≃ₐ[E f] Polynomial (E f)) := by
  obtain ⟨x,e⟩ := h
  let B := Algebra.adjoin (E f) {x}
  have plane (P : R) : j f P ∈ B := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [← baseC f c,← commute]
      exact B.algebraMap_mem _
    | add p q a b => rw [map_add]; exact B.add_mem a b
    | mul_X p i a => rw [map_mul]; exact B.mul_mem a (e i)
  have all (z : FibreRing f) : z ∈ B := by
    obtain ⟨⟨P,d⟩,eq⟩ := IsLocalization.surj (S f) z
    obtain ⟨b,n⟩ := memS.mp d.property
    let a := baseMap f ⟨_,b⟩
    have ne : a ≠ 0 := fun z => n (inc_injective
      ((show inc d.val = 0 from congrArg Subtype.val z).trans (map_zero inc).symm))
    change z*j f d.val = j f P at eq
    have t : j f P * scalar f a⁻¹ ∈ B := B.mul_mem (plane _) (B.algebraMap_mem _)
    rw [← eq,← show scalar f a = j f d.val from scalar_base f ⟨_,b⟩,mul_assoc,← map_mul,
      mul_inv_cancel₀ ne,map_one,mul_one] at t
    exact t
  have sur : Function.Surjective (aeval (R := E f) x) := fun y => by
    have a := all y
    rw [show B = _ from Algebra.adjoin_singleton_eq_range_aeval (E f) x] at a
    exact a
  have tr : Transcendental (E f) x := by
    intro alg
    have mem := relativelyClosed reg _ (alg.algHom (toField f))
    let a : E f := ⟨_,mem⟩
    have eq : x = scalar f a := (toField_injective f) ((toField f).commutes a).symm
    obtain ⟨p,ep⟩ := sur (j f (MvPolynomial.X 0))
    rw [eq] at ep
    change aeval (algebraMap (E f) (FibreRing f) a) p = _ at ep
    rw [aeval_algebraMap_apply] at ep
    have b := congrArg (toField f) ep
    rw [toField_j,AlgHom.commutes] at b
    have base : inc (MvPolynomial.X 0) ∈ IntermediateField.adjoin ℚ {inc f} := by
      rw [← b]; exact (p.eval a).property
    obtain ⟨q,hq⟩ := R27Pencil59.intersection (nonconstant reg.1) base
    change atBase f q = MvPolynomial.X 0 at hq
    have d := baseDegree f (by omega) q
    rw [hq,MvPolynomial.totalDegree_X] at d
    by_cases z : q.natDegree = 0
    · rw [z,mul_zero] at d; omega
    have := Nat.le_mul_of_pos_right f.totalDegree (Nat.pos_of_ne_zero z)
    omega
  exact ⟨(AlgEquiv.ofBijective _ ⟨transcendental_iff_injective.mp tr,sur⟩).symm⟩

def SplitMarks (f : R) : Prop :=
  ∃ φ : generic f →+* LP, Function.Injective φ ∧
    (∀ p : L[X], φ (embed f (pol f p)) = LaurentPolynomial.C (algebraMap L[X] Kt p)) ∧
    LaurentPolynomial.T 1 ∈ Set.range φ ∧ LaurentPolynomial.T (-1) ∈ Set.range φ

theorem splitLaurent (h : SplitMarks f) : Multiplicative f := by
  obtain ⟨φ,inj,fix,⟨x,hx⟩,⟨y,hy⟩⟩ := h
  have sur (w : LP) : ∃ a, φ a = w := by
    induction w using LaurentPolynomial.induction_on with
    | h_C a =>
      let d : denominators f := ⟨pol f a.denom,a.denom,
        mem_nonZeroDivisors_of_ne_zero a.denom_ne_zero,rfl⟩
      obtain ⟨u,hu⟩ := IsLocalization.map_units (generic f) d
      change u.val = embed f (pol f a.denom) at hu
      refine ⟨embed f (pol f a.num) * ↑u⁻¹,?_⟩
      apply (u.isUnit.map φ).mul_right_cancel
      rw [← map_mul,mul_assoc,Units.inv_mul,mul_one,hu,fix,fix,← map_mul]
      exact congrArg LaurentPolynomial.C
        ((div_eq_iff (RatFunc.algebraMap_ne_zero a.denom_ne_zero)).mp a.num_div_denom)
    | h_add a b =>
      obtain ⟨p,rfl⟩ := a
      obtain ⟨q,rfl⟩ := b
      exact ⟨p+q,map_add ..⟩
    | h_C_mul_T n a h =>
      obtain ⟨p,hp⟩ := h
      exact ⟨p*x,by rw [map_mul,hp,hx,LaurentPolynomial.T_add,mul_assoc]⟩
    | h_C_mul_T_Z n a h =>
      obtain ⟨p,hp⟩ := h
      exact ⟨p*y,by rw [map_mul,hp,hy,sub_eq_add_neg,LaurentPolynomial.T_add,mul_assoc]⟩
  exact ⟨RingEquiv.ofBijective φ ⟨inj,sur⟩,fix⟩
end Lines

section Windows
open MvPolynomial (restrictTotalDegree mem_restrictTotalDegree totalDegree)
open R27Plane65 (diagonal diagFinite)
open Module (finrank)
abbrev window (k : Type) [Field k] (n : ℕ) := restrictTotalDegree (Fin 2) k n

theorem windowStep (k : Type) [Field k] (n : ℕ) :
    finrank k (window k n) + (n+2) ≤ finrank k (window k (n+1)) := by
  let _ := diagFinite n
  let _ := diagFinite (n+1)
  let _ := Fintype.ofFinite (diagonal n)
  let _ := Fintype.ofFinite (diagonal (n+1))
  let a : diagonal n → diagonal (n+1) := fun d => ⟨d.val,Nat.le_succ_of_le d.property⟩
  let b : Fin (n+2) → diagonal (n+1) := fun i =>
    ⟨Finsupp.equivFunOnFinite.symm ![i.val,n+1-i.val],by
      change (Finsupp.equivFunOnFinite.symm ![i.val,n+1-i.val]).sum (fun _ e => e) ≤ n+1
      rw [Origin62.weight]
      simp only [← Finsupp.equivFunOnFinite_apply,Equiv.apply_symm_apply,
        Matrix.cons_val_zero,Matrix.cons_val_one]
      omega⟩
  have e (i : Fin (n+2)) : (b i).val 0 = i.val ∧ (b i).val 1 = n+1-i.val := by
    simp only [b,← Finsupp.equivFunOnFinite_apply,Equiv.apply_symm_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,and_self]
  have sep (d : diagonal n) (i : Fin (n+2)) : a d ≠ b i := by
    intro eq
    have h := R27Plane65.diagBound d
    change (a d).val 0 + (a d).val 1 ≤ n at h
    rw [eq,(e i).1,(e i).2] at h
    omega
  have inj : Function.Injective (Sum.elim a b) := by
    rintro (d|i) (u|j) eq
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : diagonal (n+1) => z.val) eq))
    · exact (sep _ _ eq).elim
    · exact (sep _ _ eq.symm).elim
    apply congrArg Sum.inr
    apply Fin.ext
    change b i = b j at eq
    rw [← (e i).1,eq,(e j).1]
  have l := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_sum,Fintype.card_fin] at l
  have r (j : ℕ) [Fintype (diagonal j)] : finrank k (window k j) = Fintype.card (diagonal j) :=
    Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport k (diagonal j))
  rwa [r n,r (n+1)]

theorem windowGap (k : Type) [Field k] (n d : ℕ) :
    finrank k (window k n) + d*(n+2) ≤ finrank k (window k (n+d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul,← Nat.add_assoc n d 1]
    have := windowStep k (n+d)
    omega

def genericLinear (f : R) : PlaneL (E f) →ₗ[E f] K where
  toFun P := toField f (R27Fibre60.evaluate f P)
  map_add' := by intros; simp
  map_smul' := by
    intro c x
    rw [MvPolynomial.smul_eq_C_mul,map_mul,evaluate_C,map_mul]
    change toField f (algebraMap (E f) (FibreRing f) c) * _ = c • _
    rw [AlgHom.commutes,Algebra.smul_def]

abbrev genericWindow (f : R) (k : ℕ) :=
  LinearMap.range ((genericLinear f).comp (window (E f) k).subtype)

theorem genericRank (hd : 0 < f.totalDegree) (n : ℕ) :
    f.totalDegree*(n+2) ≤ finrank (E f) (genericWindow f (n+f.totalDegree)) := by
  let d := f.totalDegree
  let W := window (E f) (n+d)
  let V := window (E f) n
  let g := extend (E f) f - MvPolynomial.C (param f X)
  have eq : (extend (E f) f).totalDegree = d := by
    unfold extend totalDegree
    rw [MvPolynomial.support_map_of_injective f (algebraMap ℚ (E f)).injective]; rfl
  have dg : g.totalDegree = d := by
    unfold g
    rw [sub_eq_add_neg,MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
      (by rw [eq,MvPolynomial.totalDegree_neg,MvPolynomial.totalDegree_C]; exact hd),eq]
  have ng : g ≠ 0 := by intro z; rw [z,MvPolynomial.totalDegree_zero] at dg; exact hd.ne dg
  let b := (genericLinear f).comp W.subtype
  let a := (LinearMap.mulLeft (E f) g).comp V.subtype
  have hl : (LinearMap.ker b).map W.subtype ≤ LinearMap.range a := by
    rintro _ ⟨p,hp,rfl⟩
    have hx : toField f (R27Fibre60.evaluate f p.val) = 0 := LinearMap.mem_ker.mp hp
    have hy : p.val ∈ RingHom.ker (R27Fibre60.evaluate f) :=
      RingHom.mem_ker.mpr (toField_injective f (hx.trans (map_zero _).symm))
    rw [evaluationKernel,graph,Ideal.mem_span_singleton] at hy
    obtain ⟨z,hz⟩ := hy
    change p.val = g*z at hz
    refine ⟨⟨z,(mem_restrictTotalDegree _ _ _).mpr ?_⟩,hz.symm⟩
    by_cases ne : z = 0
    · simp [ne]
    have cap := (mem_restrictTotalDegree _ _ _).mp p.property
    rw [hz,MvPolynomial.totalDegree_mul_of_isDomain ng ne,dg] at cap
    omega
  have l := (Submodule.finrank_mono hl).trans (LinearMap.finrank_range_le a)
  rw [← ((LinearMap.ker b).equivMapOfInjective W.subtype W.subtype_injective).finrank_eq] at l
  have t := b.finrank_range_add_finrank_ker
  have r := windowGap (E f) n d
  change finrank (E f) V + d*(n+2) ≤ finrank (E f) W at r
  change d*(n+2) ≤ finrank (E f) (LinearMap.range b)
  omega

theorem baseRegular {Y : Seat59.Fixed f} (D : SectionOrders Y) (i : D.I) (hi : overBase D i)
    (c : E f) : c.val ∈ (D.v i).R := by
  by_cases z : c = 0
  · simp [z]
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (BaseRing f) c
  change baseMap f a / baseMap f b = c at e
  have na : a.val ≠ 0 := by
    intro h
    have az : a = 0 := Subtype.ext h
    exact z (by rw [← e,az,map_zero,zero_div])
  have nb : b.val ≠ 0 := fun l => mem_nonZeroDivisors_iff_ne_zero.mp hb (Subtype.ext l)
  rw [← e]
  change inc a.val / inc b.val ∈ (D.v i).R
  rw [(D.v i).quotient (Seat59.inc_ne na) (Seat59.inc_ne nb),
    hi a.val a.property na,hi b.val b.property nb]

theorem windowOrder {Y : Seat59.Fixed f} (D : SectionOrders Y) (i : D.I) (hi : overBase D i)
    (a : K) (ha : a ∈ (D.v i).R) (coord : ∀ j, inc (MvPolynomial.X j)*a ∈ (D.v i).R)
    (n : ℕ) (x : K) (hx : x ∈ genericWindow f n) : x*a^n ∈ (D.v i).R := by
  obtain ⟨⟨P,hP⟩,rfl⟩ := hx
  change (genericLinear f P)*a^n ∈ (D.v i).R
  rw [P.as_sum,map_sum]
  rw [Finset.sum_mul]
  apply Subring.sum_mem
  intro m hm
  have le : m 0+m 1 ≤ n := by
    rw [← Origin62.weight]
    exact (MvPolynomial.le_totalDegree hm).trans ((mem_restrictTotalDegree _ _ _).mp hP)
  have e : genericLinear f (MvPolynomial.monomial m (P.coeff m)) =
      (P.coeff m).val * (inc (MvPolynomial.X 0)^m 0 * inc (MvPolynomial.X 1)^m 1) := by
    change toField f (R27Fibre60.evaluate f _) = _
    rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,
      map_mul]
    simp only [map_mul,map_pow,evaluate_C,evaluate_X,toField_j]
    rw [show toField f (scalar f (P.coeff m)) = _ from (toField f).commutes (P.coeff m)]
    rfl
  rw [e]
  have b := mul_mem (mul_mem (baseRegular D i hi (P.coeff m))
    (mul_mem (pow_mem (coord 0) (m 0)) (pow_mem (coord 1) (m 1)))) (pow_mem ha (n-(m 0+m 1)))
  rw [show a^n = (a^m 0*a^m 1)*a^(n-(m 0+m 1)) by rw [← pow_add,← pow_add,Nat.add_sub_of_le le]]
  rw [mul_pow,mul_pow] at b
  convert b using 1
  ring

/-- A residue test at one place. Its extension to the ambient function
field is just linear, and is used only on regular arguments. -/
structure Layer {Y : Seat59.Fixed f} (D : SectionOrders Y) (i : D.I) (e : ℕ) where
  h : K
  a : K
  na : a ≠ 0
  reg : a ∈ (D.v i).R
  coords : ∀ j, inc (MvPolynomial.X j)*a ∈ (D.v i).R
  residue : K →ₗ[E f] (Fin e → E f)
  lift : ∀ w : K, w*h ∈ (D.v i).R → residue (w*h) = 0 → w ∈ (D.v i).R

theorem peel {Y : Seat59.Fixed f} {D : SectionOrders Y} {i : D.I} {e : ℕ} (l : Layer D i e) (z : K) (n : ℕ)
    (reg : z*l.h^n ∈ (D.v i).R)
    (van : ∀ a : ℕ, a < n → l.residue (z*l.h^(a+1)) = 0) : z ∈ (D.v i).R := by
  induction n with
  | zero => simpa using reg
  | succ n ih =>
    rw [pow_succ,← mul_assoc] at reg
    have eq := van n n.lt_succ_self
    rw [pow_succ,← mul_assoc] at eq
    exact ih (l.lift _ reg eq) (fun a ha => van a (by omega))

/-- A test in terms of single-place residue dimensions and a summed
integer bound. Only fixed places need to be included. -/
def Budget {Y : Seat59.Fixed f} (D : SectionOrders Y) (m : ℕ) : Prop :=
  ∃ (n b : ℕ) (I : Type) (_ : Fintype I) (place : I → D.I)
    (e r : I → ℕ) (l : ∀ i, Layer D (place i) (e i)),
    (∀ j, fixedAt D j → ∃ i, place i = j) ∧
    (∀ i, overBase D (place i)) ∧
    (∀ i, D.a (place i)^(m*b) * (l i).h^(r i) /
      (l i).a^(n+f.totalDegree) ∈ (D.v (place i)).R) ∧
    (∑ i, r i * e i) + 1 < f.totalDegree*(n+2)

theorem smallKernel {k M : Type} [Field k] [AddCommGroup M] [Module k M]
    (U : Submodule k M) (a : M) (h : ∀ z ∈ U, ∃ c : k, z = c • a) :
    finrank k U ≤ 1 := by
  let F : k →ₗ[k] M := LinearMap.toSpanSingleton k M a
  have l : U ≤ LinearMap.range F := by
    intro z hz
    obtain ⟨c,rfl⟩ := h z hz
    exact ⟨c,rfl⟩
  exact (Submodule.finrank_mono l).trans ((LinearMap.finrank_range_le F).trans_eq (Module.finrank_self k))

/-- Elementary replacement for the large-multiple Riemann–Roch step.
The domain is a subspace of the *generic* affine ring, already modulo
its equation. Each residue test consumes at most e scalar conditions. -/
theorem budgetContradiction {Y : Seat59.Fixed f} (D : SectionOrders Y) (hd : 0 < f.totalDegree)
    (comp : Composed Y) (move : ¬RigidPole Y) {m : ℕ} (hm : 0 < m)
    {Q : R} (nq : Q ≠ 0) (q : Q ∈ Y.adj.W m) (budget : Budget D m) : False := by
  obtain ⟨n,b,I,fin,place,e,r,l,cover,hor,localBound,low⟩ := budget
  let V := genericWindow f (n+f.totalDegree)
  let W := (i : I) → Fin (r i) → Fin (e i) → E f
  let φ : V →ₗ[E f] W := LinearMap.pi fun i => LinearMap.pi fun j =>
    (l i).residue.comp ((LinearMap.mulRight (E f)
      (D.a (place i)^(m*b)*(l i).h^(j.val+1))).comp V.subtype)
  have test (x : V) (h : x ∈ LinearMap.ker φ) (i : I) :
      x.val*D.a (place i)^(m*b) ∈ (D.v (place i)).R := by
    apply peel (l i) _ (r i)
    · have reg := windowOrder D _ (hor i) _ (l i).reg (l i).coords _ _ x.property
      have t := mul_mem reg (localBound i)
      rw [mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ (l i).na)] at t
      rwa [mul_assoc]
    intro a ha
    have z := congrFun (congrFun (LinearMap.mem_ker.mp h) i) (⟨a,ha⟩ : Fin (r i))
    rw [mul_assoc]
    exact z
  have bound : finrank (E f) (LinearMap.ker φ) ≤ 1 := by
    let U := (LinearMap.ker φ).map V.subtype
    rw [((LinearMap.ker φ).equivMapOfInjective V.subtype V.subtype_injective).finrank_eq]
    apply smallKernel U (inc Q^b)
    rintro _ ⟨x,h,rfl⟩
    have nz := pow_ne_zero b (Seat59.inc_ne nq)
    have fit : Fits D m Q b (x.val/inc Q^b) := by
      constructor
      · rw [div_mul_cancel₀ _ nz]
        obtain ⟨P,hP⟩ := x.property
        exact ⟨R27Fibre60.evaluate f P.val,hP⟩
      intro j _ hj
      obtain ⟨i,rfl⟩ := cover j hj
      rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ nz,← pow_mul]
      exact test x h i
    have mem := horizontalConstants D hd comp move hm nq q fit
    exact ⟨⟨_,mem⟩,(div_mul_cancel₀ _ nz).symm⟩
  have size : finrank (E f) W = ∑ i, r i * e i := by
    unfold W
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.finrank_pi_fintype]
    simp
  have upper := Submodule.finrank_le (LinearMap.range φ)
  rw [size] at upper
  have eq := φ.finrank_range_add_finrank_ker
  have lower : f.totalDegree*(n+2) ≤ finrank (E f) V := genericRank hd n
  omega
end Windows

section HorizontalDegree
open Module (finrank)
variable {Y : Seat59.Fixed f} (D : SectionOrders Y)

/-- Local degree data with no choice of global section or power.
The first sum is the pole degree of the affine coordinates. The second
uses the signed orders of the actual frame. -/
def PositiveDegree : Prop :=
  ∃ (I : Type) (_ : Fintype I) (place : I → D.I)
    (e ρ : I → ℕ) (l : ∀ i, Layer D (place i) (e i)),
    (∀ j, fixedAt D j → ∃ i, place i = j) ∧
    (∀ i, overBase D (place i)) ∧
    (∀ i, 0 < ρ i ∧ (D.v (place i)).v (l i).a = (ρ i:ℤ) ∧
      (l i).h ≠ 0 ∧ (D.v (place i)).v (l i).h = 1 ∧ D.a (place i) ≠ 0) ∧
    ((∑ i, ρ i * e i) < f.totalDegree ∨
      ((∑ i, ρ i * e i) ≤ f.totalDegree ∧
        0 < ∑ i, (D.v (place i)).v (D.a (place i)) * (e i:ℤ)))

/-- The two subspaces defining the residue vector space. We work over
the literal base field of the generic curve. -/
def localSpace (i : D.I) (hi : overBase D i) : Submodule (E f) K where
  carrier := (D.v i).R
  add_mem' := fun hx hy => add_mem hx hy
  zero_mem' := zero_mem _
  smul_mem' := fun c _ hx => mul_mem (baseRegular D i hi c) hx

def divisibleSpace (i : D.I) (hi : overBase D i) (h : K) :
    Submodule (E f) (localSpace D i hi) where
  carrier := {x | x.val/h ∈ (D.v i).R}
  add_mem' := by
    intro x y hx hy
    change (x.val+y.val)/h ∈ (D.v i).R
    rw [add_div]
    exact add_mem hx hy
  zero_mem' := by change (0:K)/h ∈ (D.v i).R; simp
  smul_mem' := by
    intro c x hx
    change c.val*x.val/h ∈ (D.v i).R
    rw [mul_div_assoc]
    exact mul_mem (baseRegular D i hi c) hx

abbrev residueSpace (i : D.I) (hi : overBase D i) (h : K) :=
  ↥(localSpace D i hi) ⧸ divisibleSpace D i hi h

/-- An actual residue quotient gives every linear test needed by the
dimension estimate. Only the value on the regular subspace is prescribed. -/
theorem layerOfQuotient (i : D.I) (hi : overBase D i) (h : K) (nh : h ≠ 0)
    (ord : (D.v i).v h = 1) (ρ : ℕ)
    (pole : ∀ j, inc (MvPolynomial.X j)*h^ρ ∈ (D.v i).R)
    [Module.Finite (E f) (residueSpace D i hi h)] :
    ∃ l : Layer D i (finrank (E f) (residueSpace D i hi h)),
      l.h = h ∧ (D.v i).v l.a = (ρ:ℤ) := by
  let V := localSpace D i hi
  let U := divisibleSpace D i hi h
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective V.subtype
    (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  let b := Module.finBasis (E f) (residueSpace D i hi h)
  let g := b.equivFun.toLinearMap.comp (U.mkQ.comp r)
  have test (w : K) (reg : w*h ∈ (D.v i).R) (z : g (w*h) = 0) :
      w ∈ (D.v i).R := by
    let t : V := ⟨w*h,reg⟩
    have ret : r (w*h) = t := LinearMap.congr_fun hr t
    have q : U.mkQ (r (w*h)) = 0 :=
      b.equivFun.injective (z.trans (map_zero b.equivFun).symm)
    rw [ret,← LinearMap.mem_ker,Submodule.ker_mkQ] at q
    change w*h/h ∈ (D.v i).R at q
    rwa [mul_div_cancel_right₀ _ nh] at q
  have reg : h ∈ (D.v i).R := ((D.v i).regular h).mpr (.inr (by omega))
  refine ⟨⟨h,h^ρ,pow_ne_zero _ nh,pow_mem reg _,pole,g,test⟩,rfl,?_⟩
  change (D.v i).v (h^ρ) = _
  rw [(D.v i).power nh,ord,mul_one]

/-- Sufficient numerical input stated on all horizontal boundary places.
It has no moving-section witnesses, residue splittings or global tests
beyond equality of the section spaces in SectionOrders. -/
def CurveDegree : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → D.I) (hor : ∀ i, overBase D (p i))
    (h : I → K) (ρ : I → ℕ),
    (∀ j, overBase D j → ∃ i, p i = j) ∧
    (∀ i, Module.Finite (E f) (residueSpace D (p i) (hor i) (h i))) ∧
    (∀ i, h i ≠ 0 ∧ (D.v (p i)).v (h i) = 1 ∧ 0 < ρ i ∧ D.a (p i) ≠ 0 ∧
      ∀ j, inc (MvPolynomial.X j)*(h i)^(ρ i) ∈ (D.v (p i)).R) ∧
    let e := fun i => finrank (E f) (residueSpace D (p i) (hor i) (h i))
    (∑ i, ρ i * e i) ≤ f.totalDegree ∧
      0 < ∑ i, (D.v (p i)).v (D.a (p i)) * (e i:ℤ)

theorem ofCurveDegree (hd : 0 < f.totalDegree) (move : ¬RigidPole Y) (c : CurveDegree D) :
    PositiveDegree D := by
  obtain ⟨I,fin,p,hor,h,ρ,cover,finite,data,degree⟩ := c
  let e := fun i => finrank (E f) (residueSpace D (p i) (hor i) (h i))
  have ex (i : I) : ∃ l : Layer D (p i) (e i), l.h = h i ∧ (D.v (p i)).v l.a = (ρ i:ℤ) := by
    let _ := finite i
    exact layerOfQuotient D _ (hor i) _ (data i).1 (data i).2.1 _ (data i).2.2.2.2
  choose l hl using ex
  refine ⟨I,fin,p,e,ρ,l,fun j a => cover j (fixedOverBase D hd move j a),hor,?_,.inr degree⟩
  intro i
  obtain ⟨ne,ord,pos,nz,_⟩ := data i
  rw [(hl i).1]
  exact ⟨pos,(hl i).2,ne,ord,nz⟩

theorem chooseOrders {I : Type} [Fintype I] (e ρ : I → ℕ) (a : I → ℤ) (d : ℕ)
    (pos : ∀ i, 0 < ρ i)
    (h : (∑ i, ρ i * e i) < d ∨ ((∑ i, ρ i * e i) ≤ d ∧ 0 < ∑ i, a i*(e i:ℤ))) :
    ∃ (T : ℕ) (r : I → ℕ), 0 < T ∧ (∀ i, a i+r i = (T:ℤ)*ρ i) ∧
      (∑ i, r i*e i) < T*d := by
  let A := ∑ i, a i*(e i:ℤ)
  let T := (∑ i, (a i).toNat) + (-A).toNat + 1
  let r := fun i => ((T:ℤ)*ρ i - a i).toNat
  have t : 0 < T := Nat.succ_pos _
  have eq (i : I) : a i+(r i:ℤ) = (T:ℤ)*ρ i := by
    have z : (a i).toNat ≤ ∑ j, (a j).toNat := Finset.single_le_sum
      (f := fun j => (a j).toNat) (by intros; omega) (Finset.mem_univ i)
    have u := Nat.le_mul_of_pos_right T (pos i)
    have low : a i ≤ (T:ℤ)*ρ i := by
      rw [← Nat.cast_mul]; unfold T at *; omega
    unfold r; omega
  refine ⟨T,r,t,eq,?_⟩
  have b : A + (↑(∑ i, r i*e i):ℤ) = (↑(T * ∑ i, ρ i*e i):ℤ) := by
    unfold A
    push_cast
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_mul,eq,mul_assoc]
  rcases h with lt|⟨le,p⟩
  · have l := Nat.mul_le_mul_left T (show (∑ i, ρ i*e i)+1 ≤ d from lt)
    rw [mul_add,mul_one] at l
    have z : -A < (T:ℤ) := by unfold T; omega
    omega
  have l := Nat.mul_le_mul_left T le
  change 0 < A at p
  omega

theorem budgetOfDegree (hd : 0 < f.totalDegree) (positive : PositiveDegree D)
    (m : ℕ) (hm : 0 < m) : Budget D m := by
  obtain ⟨I,fin,place,e,ρ,l,cov,hor,data,cost⟩ := positive
  let a := fun i => (D.v (place i)).v (D.a (place i))
  obtain ⟨T,r,t,eq,bound⟩ := chooseOrders e ρ a f.totalDegree (fun i => (data i).1) cost
  let d := f.totalDegree
  let b := d*d+2
  let n := m*b*T-d
  have big : d*d+2 ≤ m*b := Nat.le_mul_of_pos_left _ hm
  have add : n+f.totalDegree = m*b*T := Nat.sub_add_cancel
    (le_trans (show d ≤ m*b by nlinarith) (Nat.le_mul_of_pos_right _ t))
  refine ⟨n,b,I,fin,place,e,fun i => m*b*r i,l,cov,hor,?_,?_⟩
  · intro i
    obtain ⟨_,da,nh,dh,nc⟩ := data i
    let v := D.v (place i)
    rw [add,v.quotient (mul_ne_zero (pow_ne_zero _ nc) (pow_ne_zero _ nh))
      (pow_ne_zero _ (l i).na),v.product (pow_ne_zero _ nc) (pow_ne_zero _ nh),
      v.power nc,v.power nh,v.power (l i).na,dh,da]
    have q := eq i
    unfold a at q
    push_cast
    apply le_of_eq
    linear_combination -(m:ℤ)*b*q
  change (∑ i, m*b*r i*e i)+1 < _
  simp only [mul_assoc (m*b) (r _) (e _)]
  rw [← Finset.mul_sum]
  have z := Nat.mul_le_mul_left (m*b) (show (∑ i, r i*e i)+1 ≤ T*d from bound)
  rw [mul_add,mul_one,← mul_assoc,← add] at z
  change n+d = _ at add
  change m*b*(∑ i, r i*e i)+1 < d*(n+2)
  change m*b*(∑ i, r i*e i)+m*b ≤ (n+d)*d at z
  nlinarith

theorem noPositive (Y : Seat59.Fixed f) (hd : 0 < f.totalDegree) (comp : Composed Y)
    (move : Moving Y) (pos : ∃ D : SectionOrders Y, PositiveDegree D) : False := by
  obtain ⟨D,hD⟩ := pos
  obtain ⟨nr,m,Q,hm,nq,q,_,_⟩ := movingPair Y hd comp move
  exact budgetContradiction D hd comp nr hm nq q (budgetOfDegree D hd hD m hm)

theorem noPositiveCurve (hd : 0 < f.totalDegree) (comp : Composed Y)
    (move : Moving Y) (c : CurveDegree D) : False :=
  noPositive Y hd comp move ⟨D,ofCurveDegree D hd (movingPair Y hd comp move).1 c⟩

end HorizontalDegree

/-- These are geometric inputs on the selected surface. In the positive
case local degrees and the existence of two sections are separate issues. -/
def Alternatives (Y : Seat59.Fixed f) : Prop :=
  (Moving Y ∧ ∃ D : SectionOrders Y, PositiveDegree D) ∨ OneMark f ∨ SplitMarks f ∨ QuadraticModel Kt (generic f)

theorem fromAlternatives (Y : Seat59.Fixed f) (hd : 2 < f.totalDegree)
    (reg : Regular f) (neg : ¬Multiplicative f) (comp : Composed Y) (a : Alternatives Y) :
    Ruled f := by
  rcases a with ⟨m,d⟩|one|two|quad
  · exact (noPositive Y (by omega) comp m d).elim
  · exact Or.inl (oneMarkLine hd reg one)
  · exact (neg (splitLaurent two)).elim
  exact (noQuadraticOpen f quad).elim

section Assembly
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Smooth62 R27Terminal63 R27Canonical64
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

theorem tails67 : R27Canonical64.Tails :=
  R27Tail65.tails (R27Line65.exactReduction.mpr
    (R27Initial66.descend (@R27Step66.successor)))

def GeometricInput (tails : Tails) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
      RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
      Composed z.fixed → Alternatives z.fixed

def TransverseInput (tails : Tails) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
      RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
      ¬ Composed z.fixed → Ruled f

theorem last (tails : Tails) :
    ∀ s t f hst hd hi hu ns arc,
      let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
      let P := pencil target z
      Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
      Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
      ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
        RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
        PlaneCoordinate f → LastStep s t f := by
  intro s t f hs hd hi hu ns arc z P _ _ _ _ _ _ _ _ _
  exact lastShear hs hd arc

theorem composed (tails : Tails) (payment : GeometricInput tails) :
    ∀ s t f hst hd hi hu ns arc,
      let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
      let P := pencil target z
      Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
      Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
      ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
        RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
        Composed z.fixed → Ruled f := by
  intro s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res bad neg comp
  exact fromAlternatives z.fixed hd (domainRegular f _ ns) neg comp
    (payment s t f hs hd hi hu ns arc cl gi cmp sm miss small res bad neg comp)

theorem frontier (tails : Tails) (trans : TransverseInput tails) (payment : GeometricInput tails) :
    Frontier tails := by
  intro s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res bad neg
  refine ⟨?_,lastShear hs hd arc⟩
  by_cases c : Composed z.fixed
  · exact composed tails payment s t f hs hd hi hu ns arc cl gi cmp sm miss small res bad neg c
  exact trans s t f hs hd hi hu ns arc cl gi cmp sm miss small res bad neg c

theorem noCoordinate (hs : s < t) (hd : 2 < f.totalDegree) (arc : ArcPair s t (liftRat f)) :
    ¬ PlaneCoordinate f ∧ ¬Ruled f := by
  have n := mt (lastShear hs hd arc) (noLastStep hs arc)
  exact ⟨n,mt (rulingCoordinate hs arc) n⟩

theorem applyAt (tv : TVSpec) (tails : Tails) (trans : TransverseInput tails)
    (payment : GeometricInput tails) (planes : R27Real66.Residual tails) :
    PolynomialValues.Statement :=
  R27Real66.finalApplication tv tails (sectorFromFrontier tails (frontier tails trans payment)) planes

theorem finalApplication (tv : TVSpec) (trans : TransverseInput tails67)
    (payment : GeometricInput tails67) (planes : R27Real66.Residual tails67) :
    PolynomialValues.Statement :=
  applyAt tv tails67 trans payment planes

end Assembly
end R27Composed67
end
