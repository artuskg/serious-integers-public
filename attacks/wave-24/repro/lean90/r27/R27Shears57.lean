import R27Cusp56

noncomputable section
namespace Shears57

abbrev Idx := ℕ × ℕ

variable {j : ℕ} {S E : Finset Idx} {p : Idx} {s C N : ℝ}

/-- There is room for at most one heavy term per adjacent pair of columns. -/
def Spaced (E : Finset Idx) : Prop :=
  ∀ p ∈ E, ∀ q ∈ E, p.1 ≤ q.1 → q.1 ≤ p.1+1 → p = q

theorem packing (space : Spaced E) (box : ∀ q ∈ E, q.1 ≤ j) (hp : p ∈ E) :
    2*(E.erase p).card ≤ j := by
  have h : E.card ≤ (Finset.range (j/2+1)).card := by
    apply Finset.card_le_card_of_injOn (fun q : Idx => q.1/2)
    · intro q hq
      have := box q hq
      exact Finset.mem_range.mpr (show q.1/2 < j/2+1 by omega)
    intro q hq r hr e
    change q.1/2 = r.1/2 at e
    rcases le_total q.1 r.1 with a|a
    · exact space q hq r hr a (by omega)
    exact (space r hr q hq a (by omega)).symm
  rw [Finset.card_range] at h
  have := Finset.card_erase_add_one hp
  omega

def cost (j : ℕ) : ℝ := (j+2:ℝ)*2^j

theorem cost_ge (j : ℕ) : 1+(2:ℝ)^j ≤ cost j := by
  unfold cost
  nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j),
    show 0 ≤ (j:ℝ)*2^j by positivity]

theorem cost_one (j : ℕ) : 1 ≤ cost j :=
  (le_add_of_nonneg_right (by positivity)).trans (cost_ge j)

theorem powerBounds (hs : 0 < s) (ht : s ≤ 1) {a : ℕ} (ha : a ≤ j) :
    1 ≤ (1+s)^a ∧ (1+s)^a ≤ (2:ℝ)^j ∧ (1+s)^a-1 ≤ cost j*s := by
  have base : 1 ≤ 1+s := by linarith
  have up : ∀ n ≤ j, (1+s)^n ≤ (2:ℝ)^j := fun n hn =>
    (pow_le_pow_right₀ base hn).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  refine ⟨one_le_pow₀ base,up _ ha,?_⟩
  have h := (Finset.range a).sum_le_card_nsmul (fun i => (1+s)^i) ((2:ℝ)^j)
    (fun i hi => up i (le_trans (Finset.mem_range.mp hi).le ha))
  rw [Finset.card_range,nsmul_eq_mul] at h
  rw [← geom_sum_mul,add_sub_cancel_left]
  apply mul_le_mul_of_nonneg_right _ hs.le
  exact h.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show a ≤ j+2 by omega)) (by positivity))

def gap (s : ℝ) (p q : Idx) := (1+s)^p.1-(1+s)^q.1

theorem gapBounds (hs : 0 < s) (ht : s ≤ 1) {q : Idx} (hp : p.1 ≤ j) (hq : q.1 ≤ j) :
    |gap s p q| ≤ cost j*s := by
  obtain ⟨a,_,b⟩ := powerBounds hs ht hp
  obtain ⟨c,_,d⟩ := powerBounds hs ht hq
  unfold gap
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem gapLower (hs : 0 < s) {q : Idx} (hne : p.1 ≠ q.1) : s ≤ |gap s p q| := by
  have h : ∀ a b : ℕ, a < b → s ≤ (1+s)^b-(1+s)^a := by
    intro a b hab
    have h1 : 1 ≤ 1+s := by linarith
    have h2 := pow_le_pow_right₀ h1 (show a+1 ≤ b from hab)
    rw [pow_succ] at h2
    nlinarith [one_le_pow₀ h1 (n := a)]
  unfold gap
  rcases lt_or_gt_of_ne hne with he|he
  · rw [abs_sub_comm]
    exact (h _ _ he).trans (le_abs_self _)
  exact (h _ _ he).trans (le_abs_self _)

theorem productBound (E : Finset Idx) (g : Idx → ℝ)
    (h : ∀ q ∈ E, |g q| ≤ C) : |∏ q ∈ E, g q| ≤ C^E.card := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    rw [Finset.prod_insert ha,abs_mul,Finset.card_insert_of_notMem ha,pow_succ']
    have he := h a (Finset.mem_insert_self _ _)
    exact mul_le_mul he (ih fun q hq => h q (Finset.mem_insert_of_mem hq))
      (abs_nonneg _) ((abs_nonneg _).trans he)

theorem productLower (E : Finset Idx) (g : Idx → ℝ)
    (hs : 0 < s) (h : ∀ q ∈ E, s ≤ |g q|) : s^E.card ≤ |∏ q ∈ E, g q| := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    rw [Finset.prod_insert ha,abs_mul,Finset.card_insert_of_notMem ha,pow_succ']
    exact mul_le_mul (h a (Finset.mem_insert_self _ _))
      (ih fun q hq => h q (Finset.mem_insert_of_mem hq)) (by positivity) (abs_nonneg _)

/-- A multiplicative finite difference kills a chosen monomial. -/
theorem differ (A : Idx → ℝ) (loop : ∀ q ∈ E, q.1 ≤ j) (hs : 0 < s) (ht : s ≤ 1)
    (hn : 0 ≤ N)
    (small : ∀ k ≤ E.card, |∑ q ∈ S, A q * ((1+s)^q.1)^k| ≤ N) :
    |∑ q ∈ S, A q * ∏ r ∈ E, gap s q r| ≤ (cost j)^E.card*N := by
  induction E using Finset.induction_on generalizing A N with
  | empty => simpa using small 0 le_rfl
  | @insert a E ha ih =>
    rw [Finset.card_insert_of_notMem ha] at small ⊢
    simp only [Finset.prod_insert ha,← mul_assoc]
    rw [pow_succ,mul_assoc]
    have hc := cost_one j
    apply ih (fun q => A q * gap s q a) (fun q hq => loop q (Finset.mem_insert_of_mem hq))
      (show 0 ≤ cost j*N from mul_nonneg (by linarith) hn)
    intro k hk
    let d := (1+s)^a.1
    have eq : (∑ q ∈ S, A q * gap s q a * ((1+s)^q.1)^k) =
        (∑ q ∈ S, A q * ((1+s)^q.1)^(k+1)) - d*(∑ q ∈ S, A q * ((1+s)^q.1)^k) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro q _
      unfold gap d
      rw [pow_succ]
      ring
    obtain ⟨lo,hi,_⟩ := powerBounds hs ht (loop a (Finset.mem_insert_self _ _))
    rw [eq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (show 0 < d from lt_of_lt_of_le zero_lt_one lo)]
    refine (add_le_add (small _ (Nat.succ_le_succ hk))
      (mul_le_mul hi (small k (by omega)) (abs_nonneg _) (by positivity))).trans ?_
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (cost_ge j) hn


def budget (j n : ℕ) := 2*(n:ℝ)*cost j^j

/- Finite spectral isolation. No limit, differentiability or sign guard on A. -/
set_option maxHeartbeats 900000 in
theorem isolate (A : Idx → ℝ) (box : ∀ q ∈ S, q.1 ≤ j)
    (sub : E ⊆ S) (space : Spaced E) (hp : p ∈ E)
    (tail : ∀ q ∈ S, q ∉ E → budget j S.card * |A q| ≤ |A p|)
    (hs : 0 < s) (ht : s ≤ 1) (hn : 0 ≤ N)
    (small : ∀ k ≤ (E.erase p).card, |∑ q ∈ S, A q * ((1+s)^q.1)^k| ≤ N) :
    |A p| *s^(E.erase p).card ≤ 2*(cost j)^(E.erase p).card*N := by
  let R := E.erase p
  let G := fun q => A q * ∏ r ∈ R, gap s q r
  have inside : ∀ q ∈ R, q.1 ≤ j := fun q h => box q (sub (Finset.mem_erase.mp h).2)
  have bound := differ A inside hs ht hn small
  have hcp := cost_one j
  have hR : R.card ≤ j := by
    have := packing space (fun q h => box q (sub h)) hp
    unfold R
    omega
  have low : |A p| *s^R.card ≤ |G p| := by
    unfold G
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply productLower _ _ hs
    intro q hq
    obtain ⟨ne,hq'⟩ := Finset.mem_erase.mp hq
    exact gapLower hs (fun e => ne (space q hq' p hp e.ge (by omega)))
  let n := (S.card:ℝ)
  have hn' : 0 < n := by
    unfold n
    exact_mod_cast Finset.card_pos.mpr (show S.Nonempty from ⟨p,sub hp⟩)
  have rem : ∀ q ∈ S.erase p, |G q| ≤ |A p| *s^R.card / (2*n) := by
    intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    by_cases inE : q ∈ E
    · have z : (∏ r ∈ R, gap s q r) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne,inE⟩) (by simp [gap])
      simp only [G,z,mul_zero,abs_zero]
      positivity
    have h := productBound R (gap s q) (fun r hr =>
      gapBounds hs ht (box q mem) (inside r hr))
    rw [mul_pow] at h
    have h' := h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hcp hR)
      (pow_nonneg hs.le _))
    unfold G
    rw [abs_mul,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' (abs_nonneg _))
      (show 0 ≤ 2*n by positivity)).trans ?_
    calc
      _ = budget j S.card * |A q| * s^R.card := by unfold budget n; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (tail q mem inE) (by positivity)
  have sm := (Finset.abs_sum_le_sum_abs G (S.erase p)).trans
    ((S.erase p).sum_le_card_nsmul (fun q => |G q|) _ rem)
  rw [nsmul_eq_mul] at sm
  have hle : ((S.erase p).card:ℝ) ≤ n := by
    unfold n
    exact_mod_cast Finset.card_le_card (Finset.erase_subset p S)
  have ub : |∑ q ∈ S.erase p, G q| ≤ |A p| *s^R.card / 2 := by
    refine sm.trans ((mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq ?_)
    field_simp
  change |∑ q ∈ S, G q| ≤ cost j ^ R.card * N at bound
  have eq := Finset.add_sum_erase S G (sub hp)
  have h := low.trans ((le_of_eq (congrArg abs
    (show G p = (∑ q ∈ S, G q) - ∑ q ∈ S.erase p, G q by rw [← eq,add_sub_cancel_right]))).trans
    (abs_sub _ _))
  change |A p| *s^R.card ≤ 2*(cost j)^R.card*N
  linarith only [h,ub,bound]


variable {u v K : ℝ} {a : Idx → ℝ}

def term (a : Idx → ℝ) (u v : ℝ) (q : Idx) := a q * u^q.1 * v^q.2
def poly (S : Finset Idx) (a : Idx → ℝ) (u v : ℝ) := ∑ q ∈ S, term a u v q

theorem termAbs (a : Idx → ℝ) (u v : ℝ) (q : Idx) :
    |term a u v q| = |a q| * (|u|^q.1 * |v|^q.2) := by
  rw [term,abs_mul,abs_mul,abs_pow,abs_pow,mul_assoc]

/-- Comparability strips do not contain equal or consecutive u-degrees. -/
theorem separated {x y : ℝ} (hx : 0 < x) (hy : 1 ≤ y) (hk : 1 ≤ K)
    (small : K*x < 1) (large : K < x*y) (big : K < y)
    (comp : ∀ q ∈ E, ∀ r ∈ E, x^q.1*y^q.2 ≤ K*(x^r.1*y^r.2)) :
    Spaced E := by
  have yp : 0 < y := by linarith
  have kp : 0 < K := by linarith
  have same : ∀ q ∈ E, ∀ r ∈ E, q.1 = r.1 → q.2 < r.2 → False := by
    intro q hq r hr e lt
    have z := pow_le_pow_right₀ hy (show q.2+1 ≤ r.2 from lt)
    rw [pow_succ] at z
    have d := comp r hr q hq
    rw [← e] at d
    have g := mul_lt_mul_of_pos_right big (show 0 < x^q.1*y^q.2 by positivity)
    nlinarith only [g,d,mul_le_mul_of_nonneg_left z (show 0 ≤ x^q.1 by positivity)]
  intro q hq r hr le succ
  rcases le.eq_or_lt with e|lt
  · rcases lt_trichotomy q.2 r.2 with h|h|h
    · exact (same q hq r hr e h).elim
    · exact Prod.ext e h
    exact (same r hr q hq e.symm h).elim
  have eq : r.1 = q.1+1 := by omega
  exfalso
  rcases le_or_gt r.2 q.2 with h|h
  · have d := comp q hq r hr
    rw [eq,pow_succ] at d
    have z := pow_le_pow_right₀ hy h
    have g := mul_lt_mul_of_pos_right small (show 0 < x^q.1*y^q.2 by positivity)
    nlinarith only [g,d,mul_le_mul_of_nonneg_left z (show 0 ≤ K*x^q.1*x by positivity)]
  have d := comp r hr q hq
  rw [eq,pow_succ] at d
  have z := pow_le_pow_right₀ hy (show q.2+1 ≤ r.2 from h)
  rw [pow_succ] at z
  have g := mul_lt_mul_of_pos_right large (show 0 < x^q.1*y^q.2 by positivity)
  nlinarith only [g,d,mul_le_mul_of_nonneg_left z (show 0 ≤ x^q.1*x by positivity)]

def Ratio (S : Finset Idx) (a : Idx → ℝ) (j : ℕ) (K : ℝ) :=
  ∀ q ∈ S, ∀ r ∈ S, budget j S.card * |a q| ≤ K * |a r|

theorem heavy (hj : (j,j) ∈ S) (coef : ∀ q ∈ S, a q ≠ 0)
    (ratio : Ratio S a j K) (hk : 1 ≤ K)
    (small : K* |u| < 1) (large : K < |u*v|) :
    ∃ p ∈ S, ∃ E : Finset Idx, E ⊆ S ∧ p ∈ E ∧ Spaced E ∧
      (∀ q ∈ S, |term a u v q| ≤ |term a u v p|) ∧
      ∀ q ∈ S, q ∉ E → budget j S.card * |term a u v q| ≤ |term a u v p| := by
  classical
  rw [abs_mul] at large
  have xp : 0 < |u| := lt_of_le_of_ne (abs_nonneg _)
    (by intro e; rw [← e,zero_mul] at large; linarith)
  have xl : |u| < 1 := by nlinarith
  have big : K < |v| := by nlinarith [abs_nonneg v]
  let A := term a u v
  obtain ⟨p,hp,mx⟩ := S.exists_max_image (fun q => |A q|) ⟨_,hj⟩
  let E := S.filter fun q => |A p| ≤ budget j S.card * |A q|
  have sub : E ⊆ S := Finset.filter_subset _ _
  have one : 1 ≤ budget j S.card := by
    have card : 1 ≤ (S.card:ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (show S.Nonempty from ⟨p,hp⟩)
    unfold budget
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (cost_one j))
  have ep : p ∈ E := Finset.mem_filter.mpr ⟨hp,le_mul_of_one_le_left (abs_nonneg _) one⟩
  refine ⟨p,hp,E,sub,ep,?_,mx,fun q hq h => le_of_not_ge fun e =>
    h (Finset.mem_filter.mpr ⟨hq,e⟩)⟩
  refine separated xp (hk.trans big.le) hk small large big ?_
  intro q hq r hr
  have w := (mx q (sub hq)).trans (Finset.mem_filter.mp hr).2
  unfold A at w
  rw [termAbs,termAbs] at w
  apply le_of_mul_le_mul_left _ (abs_pos.mpr (coef q (sub hq)))
  refine w.trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (ratio r (sub hr) q (sub hq))
    (show 0 ≤ |u|^r.1* |v|^r.2 by positivity)).trans_eq ?_
  ring


theorem polyShift (S : Finset Idx) (a : Idx → ℝ) (u v s : ℝ) (k : ℕ) :
    poly S a (u*(1+s)^k) v = ∑ q ∈ S, term a u v q * ((1+s)^q.1)^k := by
  unfold poly
  apply Finset.sum_congr rfl
  intro q _
  unfold term
  rw [mul_pow,← pow_mul,Nat.mul_comm k, pow_mul]
  ring

/-- A pointwise certificate, even with arbitrary signs or a missing face.
The degree bound is needed only in u. -/
theorem horizontal (hj : (j,j) ∈ S) (box : ∀ q ∈ S, q.1 ≤ j)
    (coef : ∀ q ∈ S, a q ≠ 0) (ratio : Ratio S a j K) (hk : 1 ≤ K)
    (small : K * |u| < 1) (large : K < |u*v|)
    (hs : 0 < s) (ht : s ≤ 1) (hn : 0 ≤ N)
    (sublevel : ∀ k ≤ j/2, |poly S a (u*(1+s)^k) v| ≤ N) :
    ∃ d : ℕ, 2*d ≤ j ∧ |a (j,j)| * |u*v|^j * s^d ≤ 2*cost j^d*N := by
  obtain ⟨p,_,E,sub,hp,sp,mx,tail⟩ := heavy hj coef ratio hk small large
  have h := packing sp (fun q h => box q (sub h)) hp
  refine ⟨_,h,?_⟩
  have cmp : |a (j,j)| * |u*v|^j ≤ |term a u v p| := by
    rw [abs_mul,mul_pow]
    exact (termAbs a u v (j,j)).symm.le.trans (mx _ hj)
  refine (mul_le_mul_of_nonneg_right cmp (pow_nonneg hs.le _)).trans
    (isolate _ box sub sp hp tail hs ht hn ?_)
  intro k hle
  rw [← polyShift]
  exact sublevel k (by omega)

theorem exponent {d : ℕ} (hj : 3 ≤ j) (hd : 2*d ≤ j) :
    12+d ≤ 7*(j-d) := by omega

/-- Uniform in the height of v. -/
theorem gains {d : ℕ} {P m : ℝ} (hj : 3 ≤ j) (hd : 2*d ≤ j)
    (hm : 1 ≤ m) (hp : m^7 ≤ P) :
    m^12 ≤ P^j * (1/(P*m))^d := by
  have mp : 0 < m := by linarith
  have pp : 0 < P := lt_of_lt_of_le (by positivity) hp
  rw [div_pow,one_pow,mul_one_div,mul_pow,le_div_iff₀ (by positivity)]
  calc
    _ = m^(12+d)*P^d := by rw [pow_add]; ring
    _ ≤ m^(7*(j-d))*P^d := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hm (exponent hj hd)) (by positivity)
    _ ≤ P^(j-d)*P^d := by rw [pow_mul]; gcongr
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel (by omega)]

set_option maxHeartbeats 500000 in
theorem escape {m : ℝ} (hj : (j,j) ∈ S) (deg : 3 ≤ j) (box : ∀ q ∈ S, q.1 ≤ j)
    (coef : ∀ q ∈ S, a q ≠ 0) (ratio : Ratio S a j K) (hk : 1 ≤ K)
    (small : K * |u| < 1) (threshold : K < m^7) (large : m^7 ≤ |u*v|)
    (hm : 1 ≤ m) (top : 2*cost j^j < |a (j,j)| * m^4) :
    ∃ k ≤ j/2, m^8 < |poly S a (u*(1+1/(|u*v| * m))^k) v| := by
  by_contra! h
  have mp : 0 < m := by linarith
  have hp := threshold.trans_le large
  have pp : 0 < |u*v| := by linarith
  have st : 1/(|u*v| * m) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hm
  obtain ⟨d,hd,bd⟩ := horizontal hj box coef ratio hk small hp (by positivity) st
    (by positivity : 0 ≤ m^8) h
  have falsebound : |a (j,j)| * m^12 ≤ 2*cost j^j*m^8 := by
    refine (mul_le_mul_of_nonneg_left (gains deg hd hm large) (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (cost_one j) (by omega : d ≤ j)) (by norm_num)) (by positivity))
  have strict := mul_lt_mul_of_pos_right top (show 0 < m^8 by positivity)
  rw [mul_assoc |a (j,j)|,← pow_add] at strict
  exact (not_lt_of_ge falsebound) strict


theorem horizontalWidth {m w : ℝ} (hj : (j,j) ∈ S) (deg : 3 ≤ j)
    (box : ∀ q ∈ S, q.1 ≤ j) (coef : ∀ q ∈ S, a q ≠ 0)
    (ratio : Ratio S a j K) (hk : 1 ≤ K)
    (small : K * |u| < 1) (threshold : K < m^7) (large : m^7 ≤ |u*v|)
    (hm : 1 ≤ m) (top : 2*cost j^j < |a (j,j)| * m^4)
    (sublevel : ∀ z : ℝ, 1 ≤ z → |u*v| * (z-1) ≤ w → |poly S a (u*z) v| ≤ m^8) :
    w < cost j/m := by
  by_contra! hw
  have mp : 0 < m := by linarith
  have pp : 0 < |u*v| := by linarith
  obtain ⟨k,hk',bad⟩ := escape hj deg box coef ratio hk small threshold large hm top
  have st : 1/(|u*v| * m) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hm
  obtain ⟨lo,_,hi⟩ := powerBounds (by positivity) st (by omega : k ≤ j)
  apply (not_lt_of_ge (sublevel _ lo _)) bad
  refine (mul_le_mul_of_nonneg_left hi pp.le).trans (le_trans (le_of_eq ?_) hw)
  field_simp

/-- Integer-column gaps on an exact exposed face. -/
def wt (T B : ℝ) (p : Idx) : ℝ := p.1*T+p.2*B

theorem faceGaps {T B w : ℝ} (ht : T < 0) (hp : 0 < T+B)
    (edge : ∀ q ∈ E, wt T B q = w) : Spaced E := by
  have bp : 0 < B := by linarith
  intro q hq r hr le succ
  have eq := (edge q hq).trans (edge r hr).symm
  unfold wt at eq
  rcases le.eq_or_lt with e|lt
  · rw [e] at eq
    exact Prod.ext e (by exact_mod_cast mul_right_cancel₀ bp.ne' (add_left_cancel eq))
  have eq' : r.1 = q.1+1 := by omega
  rw [eq',Nat.cast_add,Nat.cast_one] at eq
  exfalso
  rcases le_or_gt r.2 q.2 with h|h
  · nlinarith [mul_le_mul_of_nonneg_right (show (r.2:ℝ) ≤ q.2 by exact_mod_cast h) bp.le]
  have e : (q.2:ℝ)+1 ≤ r.2 := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_right e bp.le]

/-- A nonzero edge vector cannot have all moments through order k−1 zero.
Taking B_q = a_q z^q.1 gives the Euler jets at z. -/
theorem moment (A : Idx → ℝ) (hp : p ∈ E) (ha : A p ≠ 0)
    (inj : ∀ q ∈ E, ∀ r ∈ E, q.1 = r.1 → q = r) :
    ∃ k < E.card, (∑ q ∈ E, A q * (q.1:ℝ)^k) ≠ 0 := by
  suffices h : ∀ n, E.card = n → ∃ k < E.card, (∑ q ∈ E, A q * (q.1:ℝ)^k) ≠ 0 from h _ rfl
  intro n
  induction n generalizing E A with
  | zero =>
    intro h
    have := Finset.card_pos.mpr (show E.Nonempty from ⟨p,hp⟩)
    omega
  | succ n ih =>
    intro h
    by_cases same : ∀ q ∈ E, q = p
    · refine ⟨0,by omega,?_⟩
      rw [Finset.sum_eq_single_of_mem p hp (by intro q hq ne; exact (ne (same q hq)).elim)]
      simpa using ha
    push Not at same
    obtain ⟨r,hr,ne⟩ := same
    let G := fun q : Idx => A q * ((q.1:ℝ)-r.1)
    have nz : G p ≠ 0 := mul_ne_zero ha (sub_ne_zero.mpr
      (by exact_mod_cast (show p.1 ≠ r.1 from fun e => ne (inj p hp r hr e).symm)))
    have card := Finset.card_erase_add_one hr
    obtain ⟨k,hk,nonzero⟩ := ih G (Finset.mem_erase.mpr ⟨Ne.symm ne,hp⟩) nz
      (fun q hq t ht => inj q (Finset.mem_erase.mp hq).2 t (Finset.mem_erase.mp ht).2)
      (by omega)
    by_contra! all
    apply nonzero
    rw [Finset.sum_erase_eq_sub hr]
    have e : ∑ q ∈ E, G q * (q.1:ℝ)^k =
        (∑ q ∈ E, A q * (q.1:ℝ)^(k+1)) - (r.1:ℝ)*(∑ q ∈ E, A q * (q.1:ℝ)^k) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro q _
      unfold G
      rw [pow_succ]
      ring
    rw [e,all (k+1) (by omega),all k (by omega)]
    simp [G]


def shear (c : ℚ) (n : ℕ) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun z := (z.1 - c*z.2^n,z.2)
  invFun z := (z.1 + c*z.2^n,z.2)
  left_inv z := by simp
  right_inv z := by simp

def Grid (D L : ℕ) (W : Set (ℝ × ℝ)) : Prop :=
  ∀ z ∈ W, (∃ i : ℤ, (D:ℝ)*z.1 = i) ∧ (∃ t : ℤ, (D:ℝ)*z.2 = t) ∧
    ∀ r s : ℤ, (z.1+L*r,z.2+L*s) ∈ W

theorem gridStart : Grid 1 1 (Set.range fun z : ℤ × ℤ => ((z.1:ℝ),(z.2:ℝ))) := by
  rintro _ ⟨⟨x,y⟩,rfl⟩
  refine ⟨⟨x,by simp⟩,⟨y,by simp⟩,fun r s => ⟨(x+r,y+s),?_⟩⟩
  simp

theorem gridSwap {D L : ℕ} {W : Set (ℝ × ℝ)} (g : Grid D L W) :
    Grid D L (Prod.swap '' W) := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,y,b⟩ := g z hz
  exact ⟨y,x,fun r s => ⟨_,b s r,rfl⟩⟩

theorem clearCoeff (c : ℚ) : (c.den:ℝ)*(c:ℝ) = c.num := by
  rw [Rat.cast_def]
  have hd : (c.den:ℝ) ≠ 0 := by exact_mod_cast c.den_pos.ne'
  field_simp

/-- Divisibility pays for both signed tails, including a constant translation. -/
theorem blockDiff {D L : ℕ} (hd : 0 < D) (c : ℚ) (n : ℕ) (s t : ℤ)
    {y : ℝ} (ht : D*y = (t:ℝ)) :
    ∃ k : ℤ, (c:ℝ)*((y+(L*(c.den*D^(n+1)):ℕ)*(s:ℝ))^n-y^n) = L*(k:ℝ) := by
  let z : ℤ := t+D*(L*(c.den*D^(n+1)):ℕ)*s
  obtain ⟨b,hb⟩ := sub_dvd_pow_sub_pow z t n
  have he := congrArg (fun x : ℤ => (x:ℝ)) hb
  have hz : (z:ℝ) = D*(y+(L*(c.den*D^(n+1)):ℕ)*(s:ℝ)) := by
    unfold z
    push_cast
    rw [← ht]
    ring
  have hp : 0 < (D:ℝ) := by exact_mod_cast hd
  have cp : 0 < (c.den:ℝ) := by exact_mod_cast c.den_pos
  refine ⟨c.num*D^2*s*b,?_⟩
  apply mul_left_cancel₀ (show (c.den:ℝ)*D^n ≠ 0 by positivity)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow] at he
  rw [hz,← ht,mul_pow,mul_pow,← mul_sub] at he
  rw [show ∀ a : ℝ, (c.den:ℝ)*D^n*((c:ℝ)*a) = (c.den*(c:ℝ))*(D^n*a)
    from fun _ => by ring,clearCoeff,he]
  push_cast
  rw [pow_succ]
  ring

theorem gridShear {D L : ℕ} {W : Set (ℝ × ℝ)} (hd : 0 < D) (g : Grid D L W)
    (c : ℚ) (n : ℕ) :
    Grid (c.den*D^(n+1)) (L*(c.den*D^(n+1))) (shear c n '' W) := by
  rintro _ ⟨⟨x,y⟩,hz,rfl⟩
  obtain ⟨⟨i,hi⟩,⟨t,ht⟩,both⟩ := g (x,y) hz
  change (D:ℝ)*x = i at hi
  change (D:ℝ)*y = t at ht
  refine ⟨⟨c.den*D^n*i-c.num*D*t^n,?_⟩,⟨c.den*D^n*t,?_⟩,?_⟩
  · change ((c.den*D^(n+1):ℕ):ℝ)*(x-(c:ℝ)*y^n) = _
    push_cast
    rw [← hi,← ht,← clearCoeff,mul_pow,pow_succ]
    ring
  · change ((c.den*D^(n+1):ℕ):ℝ)*y = _
    push_cast
    rw [← ht,pow_succ]
    ring
  intro r s
  obtain ⟨k,hk⟩ := blockDiff (L := L) hd c n s t ht
  let H := c.den*D^(n+1)
  refine ⟨_,both (H*r+k) (H*s),?_⟩
  change (x+L*((H:ℤ)*r+k:ℤ)-(c:ℝ)*(y+L*((H:ℤ)*s:ℤ))^n,y+L*((H:ℤ)*s:ℤ)) =
    (x-(c:ℝ)*y^n+(L*H:ℕ)*(r:ℝ),y+(L*H:ℕ)*(s:ℝ))
  change (c:ℝ)*((y+(L*H:ℕ)*(s:ℝ))^n-y^n) = L*(k:ℝ) at hk
  push_cast at hk ⊢
  rw [← mul_assoc (L:ℝ) H (s:ℝ)]
  apply Prod.ext
  · dsimp
    linarith
  rfl

abbrev Rank := ℕ × ℕ × ℕ
def lower : Rank → Rank → Prop := Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
def rank (a : ℝ) (n : ℕ) : Rank := (⌊4*a⌋₊,if n = 1 then 1 else 0,n)

theorem rankDrop {a b d A B : ℝ} {n r : ℕ}
    (bp : 0 < b) (ord : b ≤ a) (ratio : a = n*b) (drop : d < a)
    (new : A = max d b) (rest : B = min d b) (live : 1 ≤ A+B)
    (bp' : 0 < B) (ratio' : A = r*B) : lower (rank A r) (rank a n) := by
  have mx : B ≤ A := by rw [new,rest]; exact min_le_max
  have up : A ≤ a := by rw [new]; exact max_le drop.le ord
  have fall : 4*A+1 ≤ 4*a → lower (rank A r) (rank a n) := by
    intro h
    have mm := Nat.floor_mono h
    rw [Nat.floor_add_one (by linarith)] at mm
    exact Prod.Lex.left _ _ mm
  have work : Prod.Lex (· < ·) (· < ·) ((if r = 1 then 1 else 0 : ℕ),r)
      ((if n = 1 then 1 else 0 : ℕ),n) → lower (rank A r) (rank a n) := by
    intro h
    rcases (Nat.floor_mono (show 4*A ≤ 4*a by linarith)).eq_or_lt with eq|lt
    · unfold rank lower
      rw [eq]
      exact Prod.Lex.right _ h
    exact Prod.Lex.left _ _ lt
  by_cases h : n = 1
  · rw [h,Nat.cast_one,one_mul] at ratio
    rw [max_eq_right (by linarith)] at new
    rw [min_eq_left (by linarith)] at rest
    have nr : r ≠ 1 := by intro e; rw [e,Nat.cast_one,one_mul] at ratio'; linarith
    apply work
    simp only [h,nr,ite_false,ite_true]
    exact Prod.Lex.left _ _ (by decide)
  have two : 2*b ≤ a := by
    have hn : n ≠ 0 := by intro e; rw [e,Nat.cast_zero,zero_mul] at ratio; linarith
    rw [ratio]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ n by omega)) bp.le
  rcases le_or_gt d b with sw|stay
  · rw [max_eq_right sw] at new
    exact fall (by linarith)
  rw [min_eq_right stay.le] at rest
  rw [max_eq_left stay.le] at new
  have lt : r < n := by
    have gt : (r:ℝ)*b < (n:ℝ)*b := by rw [← rest] at ratio ⊢; linarith
    exact_mod_cast (lt_of_mul_lt_mul_right gt bp.le)
  by_cases e : r = 1
  · rw [e,Nat.cast_one,one_mul] at ratio'
    exact fall (by linarith)
  apply work
  simp only [e,h,ite_false]
  exact Prod.Lex.right _ lt

theorem noInfinite (A B d : ℕ → ℝ) (n : ℕ → ℕ)
    (pos : ∀ k, 0 < B k) (ord : ∀ k, B k ≤ A k) (live : ∀ k, 1 ≤ A k+B k)
    (ratio : ∀ k, A k = n k * B k) (drop : ∀ k, d k < A k)
    (nextA : ∀ k, A (k+1) = max (d k) (B k))
    (nextB : ∀ k, B (k+1) = min (d k) (B k)) : False := by
  have wf : WellFounded lower := wellFounded_lt.prod_lex (wellFounded_lt.prod_lex wellFounded_lt)
  obtain ⟨_,⟨k,rfl⟩,minimal⟩ := wf.has_min (Set.range (fun i => rank (A i) (n i)))
    (Set.range_nonempty _)
  exact minimal _ ⟨k+1,rfl⟩ (rankDrop (pos k) (ord k) (ratio k) (drop k)
    (nextA k) (nextB k) (live _) (pos _) (ratio _))


theorem tiedOrder {T B w : ℝ} (ht : T < 0) (hp : 0 < T+B)
    (edge : ∀ q ∈ E, wt T B q = w) (box : ∀ q ∈ E, q.1 ≤ j)
    (A : Idx → ℝ) (mem : p ∈ E) (ha : A p ≠ 0) (root : ∑ q ∈ E, A q = 0) :
    (∃ q ∈ E, q.1 ≠ p.1) ∧
      ∃ k : ℕ, 0 < k ∧ 2*k ≤ j ∧ (∑ q ∈ E, A q * (q.1:ℝ)^k) ≠ 0 := by
  have sp := faceGaps ht hp edge
  have inj : ∀ q ∈ E, ∀ r ∈ E, q.1 = r.1 → q = r :=
    fun q hq r hr e => sp q hq r hr e.le (by omega)
  obtain ⟨k,hk,nonzero⟩ := moment A mem ha inj
  have h := packing sp box mem
  have card := Finset.card_erase_add_one mem
  have pos : 0 < k := Nat.pos_of_ne_zero (by intro e; subst k; simp [root] at nonzero)
  refine ⟨?_,k,pos,by omega,nonzero⟩
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (E.erase p).card by omega)
  obtain ⟨ne,hq'⟩ := Finset.mem_erase.mp hq
  exact ⟨q,hq',fun e => ne (inj q hq' p mem e)⟩

open Real in
theorem slabNumber {X A e : ℝ} (hx : 1 ≤ X) (ha : 0 ≤ A) (he : 0 < e) :
    ∃ n : ℕ, X^A < (2:ℝ)^n ∧ (n:ℝ) ≤ (A/(e*log 2)+1)*X^e := by
  have xp : 0 < X := by linarith
  have tp := log_pos (by norm_num : (1:ℝ) < 2)
  have ep := rpow_pos_of_pos xp e
  have one := one_le_rpow hx he.le
  let z := A*log X/log 2
  have zp : 0 ≤ z := div_nonneg (mul_nonneg ha (log_nonneg hx)) tp.le
  refine ⟨⌊z⌋₊+1,?_,?_⟩
  · apply (log_lt_log_iff (rpow_pos_of_pos xp A) (by positivity)).mp
    rw [log_rpow xp,log_pow]
    exact (div_lt_iff₀ tp).mp (by push_cast; exact Nat.lt_floor_add_one z)
  push_cast
  have up := log_le_sub_one_of_pos ep
  rw [log_rpow xp] at up
  have step : z ≤ A/(e*log 2)*X^e := by
    unfold z
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left up ha]
  rw [add_mul,one_mul]
  exact add_le_add ((Nat.floor_le zp).trans step) one


open Cusp56
variable {D H c c' x₀ y₀ X A e : ℝ}

def slabCost (D H A e : ℝ) := (A/(e*Real.log 2)+1)*(8*(H*D^2)+1)

/-- No Diophantine classification of the fibres of the norm. The index is a level. -/
theorem slabBound (ic : Irrational c) (ic' : Irrational c') (hd : 0 < D) (hh : 0 < H)
    (tr : ∃ i : ℤ, H*(c+c') = i) (nm : ∃ i : ℤ, H*(c*c') = i)
    (int : ∃ i : ℤ, H = i) (a b : ℝ)
    (hx : 1 ≤ X) (ha : 0 ≤ A) (hc : 0 ≤ C) (he : 0 < e)
    (L : Finset ℚ) (x y : ℚ → ℝ)
    (mesh : ∀ i ∈ L, Mesh D x₀ (x i) ∧ Mesh D y₀ (y i))
    (inj : ∀ i ∈ L, ∀ k ∈ L, x i = x k → y i = y k → i = k)
    (range : ∀ i ∈ L, 1 ≤ |x i-c'*y i-b| ∧ |x i-c'*y i-b| ≤ X^A ∧
      |(x i-c*y i-a)*(x i-c'*y i-b)| ≤ X^C) :
    (L.card:ℝ) ≤ slabCost D H A e * X^(C+e) := by
  obtain ⟨n,up,bd⟩ := slabNumber hx ha he
  have xp : 0 < X := by linarith
  have est := gridNormCover ic ic' hd hh tr nm int a b zero_lt_one
    (Real.rpow_pos_of_pos xp C).le L x y n mesh inj (by
      intro i hi
      obtain ⟨l,r,nm'⟩ := range i hi
      exact ⟨l,by rw [mul_one]; exact r.trans_lt up,nm'⟩)
  refine est.trans ?_
  have one := Real.one_le_rpow hx hc
  have up' : 8*(H*D^2)*X^C+1 ≤ (8*(H*D^2)+1)*X^C := by
    rw [add_mul,one_mul]
    exact add_le_add le_rfl one
  refine (mul_le_mul bd up' (by positivity) ((Nat.cast_nonneg _).trans bd)).trans_eq ?_
  rw [Real.rpow_add xp]
  unfold slabCost
  ring

/-- An arbitrarily large polynomial slab with a near-linear family forces C ≥ 1.
The size guard is deliberately applied to the levels themselves. -/
theorem exponentBarrier (hc : 0 ≤ C) (ha : 0 ≤ A)
    (ic : Irrational c) (ic' : Irrational c') (hd : 0 < D) (hh : 0 < H)
    (tr : ∃ i : ℤ, H*(c+c') = i) (nm : ∃ i : ℤ, H*(c*c') = i)
    (int : ∃ i : ℤ, H = i) (a b : ℝ)
    (fam : ∀ ε : ℝ, 0 < ε → ∀ Z : ℝ, ∃ X : ℝ, Z < X ∧
      ∃ (L : Finset ℚ) (x y : ℚ → ℝ), X^(1-ε) ≤ (L.card:ℝ) ∧
      (∀ i ∈ L, Mesh D x₀ (x i) ∧ Mesh D y₀ (y i)) ∧
      (∀ i ∈ L, ∀ k ∈ L, x i = x k → y i = y k → i = k) ∧
      ∀ i ∈ L, 1 ≤ |x i-c'*y i-b| ∧ |x i-c'*y i-b| ≤ X^A ∧
        |(x i-c*y i-a)*(x i-c'*y i-b)| ≤ X^(C+ε)) :
    1 ≤ C := by
  by_contra! h
  let ε := (1-C)/4
  have ep : 0 < ε := by unfold ε; linarith
  let F := slabCost D H A ε
  have fp : 0 < F := by
    have two := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold F slabCost
    positivity
  obtain ⟨Y,hY⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop ep).eventually (Filter.eventually_gt_atTop F))
  obtain ⟨R,hr,L,x,y,low,mesh,inj,range⟩ := fam ε ep (max Y 1)
  have big : 1 < R := lt_of_le_of_lt (le_max_right _ _) hr
  have rp : 0 < R := by linarith
  have hi := slabBound ic ic' hd hh tr nm int a b big.le ha
    (show 0 ≤ C+ε by linarith) ep L x y mesh inj range
  have cmp : F < R^ε := hY R (le_trans (le_max_left _ _) hr.le)
  have fin := (low.trans hi).trans_lt
    (mul_lt_mul_of_pos_right cmp (Real.rpow_pos_of_pos rp _))
  rw [← Real.rpow_add rp,show ε+(C+ε+ε) = 1-ε by unfold ε; ring] at fin
  exact lt_irrefl _ fin

/-- The leading coefficient and the edge jets supply the two nontrivial
inputs to the old scalar test. The alternative finite width proof uses neither. -/
theorem edgeTest {T B w : ℝ} (hj : 3 ≤ j) (ht : T < 0) (hc : 1 ≤ T+B)
    (top : (j,j) ∈ S) (maximal : ∀ q ∈ S, wt T B q ≤ w)
    (edge : ∀ q ∈ E, wt T B q = w) (box : ∀ q ∈ E, q.1 ≤ j)
    (A : Idx → ℝ) (mem : p ∈ E) (ha : A p ≠ 0) (root : ∑ q ∈ E, A q = 0) :
    -1 < T/B ∧ T/B < 0 ∧ (∃ q ∈ E, q.1 ≠ p.1) ∧
    ∃ k : ℕ, 0 < k ∧ 2*k ≤ j ∧ (∑ q ∈ E, A q * (q.1:ℝ)^k) ≠ 0 ∧
      T+B+(1-w)/(k:ℝ) < 0 := by
  have bp : 0 < B := by linarith
  obtain ⟨tie,k,hk,le,nz⟩ := tiedOrder ht (by linarith) edge box A mem ha root
  refine ⟨(lt_div_iff₀ bp).mpr (by linarith),div_neg_of_neg_of_pos ht bp,tie,k,hk,le,nz,?_⟩
  have hw : (j:ℝ)*(T+B) ≤ w := by rw [mul_add]; exact maximal _ top
  exact areaContradiction (by exact_mod_cast hj : (3:ℝ) ≤ j) (by exact_mod_cast hk)
    (by rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]; exact_mod_cast le) hc hw


open PolynomialValues.Arithmetic.Deduction.BinaryValues

/-- This is selection on the level set, even when fibres are infinite. -/
theorem chooseLevels {f : BinaryPolynomial} {L : Finset ℚ} (h : Row27.Levels f X L) :
    ∃ z : ℚ → ℤ × ℤ, (∀ i ∈ L, integerEvaluation f (z i) = i ∧ |(i:ℝ)| ≤ X) ∧
    Set.InjOn z (↑L : Set ℚ) := by
  classical
  have choose : ∀ i : ℚ, ∃ z, i ∈ L → integerEvaluation f z = i ∧ |(i:ℝ)| ≤ X := by
    intro i
    by_cases hi : i ∈ L
    · obtain ⟨⟨z,hz⟩,hv⟩ := h i hi
      exact ⟨z,fun _ => ⟨hz,hv⟩⟩
    exact ⟨(0,0),fun h' => (hi h').elim⟩
  choose z hz using choose
  refine ⟨z,hz,?_⟩
  intro i hi k hk eq
  rw [← (hz i hi).1,← (hz k hk).1,eq]

theorem noSaving {f : BinaryPolynomial} (h : ¬ Seat54.Saving f)
    (ε Z : ℝ) (ep : 0 < ε) :
    ∃ X : ℝ, Z < X ∧ ∃ L : Finset ℚ, Row27.Levels f X L ∧ X^(1-ε) < (L.card:ℝ) := by
  by_contra! fail
  apply h
  refine ⟨1,ε,ep,?_⟩
  filter_upwards [Filter.eventually_gt_atTop Z] with Y hy
  intro L hl
  rw [one_mul]
  exact fail Y hy L hl

/- Either a power saving on all distinct rational levels or a witness with
all nearby horizontal sublevel intervals short in the norm variable. -/
set_option maxHeartbeats 700000 in
theorem slabOrThin (ic : Irrational c) (ic' : Irrational c') (hd : 0 < D) (hh : 0 < H)
    (tr : ∃ i : ℤ, H*(c+c') = i) (nm : ∃ i : ℤ, H*(c*c') = i)
    (int : ∃ i : ℤ, H = i) (r t : ℝ)
    (hx : 1 ≤ X) (ha : 0 ≤ A) (m : ℝ) (hm : 1 ≤ m) (scale : m^8 = X)
    (slack : 2*m^7 ≤ X^((15:ℝ)/16))
    (L : Finset ℚ) (x y : ℚ → ℝ)
    (mesh : ∀ i ∈ L, Mesh D x₀ (x i) ∧ Mesh D y₀ (y i))
    (inj : ∀ i ∈ L, ∀ k ∈ L, x i = x k → y i = y k → i = k)
    (range : ∀ i ∈ L, 1 ≤ |x i-c'*y i-t| ∧ |x i-c'*y i-t| ≤ X^A)
    (hj : (j,j) ∈ S) (deg : 3 ≤ j) (box : ∀ q ∈ S, q.1 ≤ j)
    (coef : ∀ q ∈ S, a q ≠ 0) (ratio : Ratio S a j K) (hk : 1 ≤ K)
    (threshold : K < m^7) (top : 2*cost j^j < |a (j,j)| * m^4)
    (eq : ∀ i ∈ L, poly S a (x i-c*y i-r) (x i-c'*y i-t) = (i:ℝ))
    (lev : ∀ i ∈ L, |(i:ℝ)| ≤ X)
    (small : ∀ i ∈ L, 4*K * |x i-c*y i-r| < 1) :
    (L.card:ℝ) ≤ slabCost D H A (1/32) * X^((31:ℝ)/32) ∨
    ∃ i ∈ L, ∃ U V : ℝ, U = x i-c*y i-r ∧ V = x i-c'*y i-t ∧
      |poly S a U V| ≤ X ∧ 2*m^7 < |U*V| ∧
      ∀ u v w : ℝ, |V| ≤ 2* |v| → |U*V| ≤ 2* |u*v| → |u*v| ≤ 2* |U*V| →
        (∀ z : ℝ, 1 ≤ z → |u*v| * (z-1) ≤ w → |poly S a (u*z) v| ≤ X) →
        w < cost j/m := by
  by_cases light : ∀ i ∈ L, |(x i-c*y i-r)*(x i-c'*y i-t)| ≤ X^((15:ℝ)/16)
  · left
    rw [show (31:ℝ)/32 = 15/16+1/32 by norm_num]
    exact slabBound ic ic' hd hh tr nm int r t hx ha (by norm_num) (by norm_num)
      L x y mesh inj (fun i hi => ⟨(range i hi).1,(range i hi).2,light i hi⟩)
  push Not at light
  obtain ⟨i,hi,big⟩ := light
  let U := x i-c*y i-r
  let V := x i-c'*y i-t
  have ub : 2*m^7 < |U*V| := slack.trans_lt big
  refine Or.inr ⟨i,hi,U,V,rfl,rfl,by rw [show poly S a U V = i from eq i hi]; exact lev i hi,
    ub,?_⟩
  intro u v w hv h1 h2 segment
  have vp : 0 < |V| := lt_of_lt_of_le zero_lt_one (range i hi).1
  have low : m^7 ≤ |u*v| := by linarith
  have hsmall : 4*K * |U| < 1 := small i hi
  have h : |u| ≤ 4* |U| := by
    rw [abs_mul,abs_mul] at h2
    apply le_of_mul_le_mul_right _ vp
    nlinarith only [h2,mul_le_mul_of_nonneg_left hv (abs_nonneg u)]
  apply horizontalWidth hj deg box coef ratio hk _ threshold low hm top
  · rw [scale]
    exact segment
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ K)]

end Shears57
