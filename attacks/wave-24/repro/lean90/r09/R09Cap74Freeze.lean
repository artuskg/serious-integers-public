import Mathlib

/-! Scalar comparison of V–VI.1. A true flag denotes the shortest line.
    All coordinates and costs are real. A cell is not a field witness. -/
noncomputable section
namespace R09

def mu : ℝ := 27029 / 100000
def rate : ℝ := 260145 / 1000000
def win (m : ℝ) : Prop := 1/4 ≤ m ∧ m ≤ 3/10
def v (s : ℝ) : ℝ := Real.sqrt (1 - s^2)
def beta (s : ℝ) : ℝ := (1 - v s) / (2 * v s)
def entropy (b : ℝ) : ℝ := ((1+b)*Real.log (1+b) - b*Real.log b) / Real.log 2
def K (s : ℝ) : ℝ := entropy (beta s)
def K0 : ℝ := K (1/2)
/-- On x > 0 and nonnegative savings this is the positive part until
    the cutoff. In particular large line savings never re-enter. -/
def S (m x u : ℝ) : ℝ := if m - x/2 ≤ u then 0 else (2*(m-u)-x)/(2*(m-u)+x)
def save (l : Bool) (a x t : ℝ) : ℝ := if l then max t (x-4*a+1/2) else t
def base (l : Bool) (a x : ℝ) : ℝ := if l then x-a else 2*x-1/2
def box (m a x t : ℝ) : Prop :=
  1/6 ≤ a ∧ a ≤ 1/4 ∧ 1/6 ≤ x ∧ x ≤ 2*m ∧ 0 ≤ t ∧ t ≤ m
def legal (m : ℝ) (l : Bool) (a x t : ℝ) : Prop :=
  box m a x t ∧ (if l then a else 1/2-a) ≤ x
def count (r b t : ℝ) : ℝ := min r (b+t+r*K0)
def cost (m r : ℝ) (l : Bool) (a x t : ℝ) : ℝ :=
  count r (base l a x) t + r*K (S m x (save l a x t))
def full (m r : ℝ) : ℝ := r + (3/4)*(2*m-1/2)
def budget (m r : ℝ) : ℝ := 2*r-(1/2-m)
def X (r : ℝ) : ℝ := 1/4 + r*(1-K0)/2
def peak (m r : ℝ) : ℝ := r + r*K (S m (X r) 0)
def planar (m r : ℝ) : Set ℝ :=
  { y | ∃ (l : Bool) (a x t : ℝ), legal m l a x t ∧ y = cost m r l a x t }
def fits (m r : ℝ) : Prop :=
  full m r ≤ budget m r ∧ ∀ (l : Bool) (a x t : ℝ), legal m l a x t →
    cost m r l a x t ≤ budget m r
def Target : Prop :=
  (∀ (l : Bool) (a x t : ℝ), legal mu l a x t → cost mu rate l a x t ≤ peak mu rate) ∧
  peak mu rate < budget mu rate ∧ full mu rate = budget mu rate
def Result : Prop :=
  fits mu rate ∧ IsGreatest (planar mu rate) (peak mu rate) ∧
  peak mu rate < budget mu rate ∧
  IsGreatest (insert (full mu rate) (planar mu rate)) (budget mu rate)
def crossing (r : ℝ) : Prop :=
  win (2*r-1/4) ∧ peak (2*r-1/4) r = budget (2*r-1/4) r
def Obstruction : Prop :=
  ∃ r : ℝ, 2601435/10000000 < r ∧ r < rate ∧ crossing r ∧
    fits (2*r-1/4) r ∧
    (∀ m : ℝ, win m → legal m false (18/100) (X r) 0 ∧
      (m < 2*r-1/4 → budget m r < cost m r false (18/100) (X r) 0) ∧
      (2*r-1/4 < m → budget m r < full m r)) ∧
    (∀ m q : ℝ, win m → fits m q → r ≤ q ∧ (q = r → m = 2*r-1/4)) ∧
    (∀ q : ℝ, crossing q → q = r)

theorem zero_entropy : K 0 = 0 := by
  norm_num [K, entropy, beta, v]

theorem coarseK : 0 ≤ K0 ∧ K0 ≤ 45/100 := by
  have hsq : v (1/2)^2 = 3/4 := by
    unfold v
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1-(1/2)^2)]
    norm_num
  have hn : 0 ≤ v (1/2) := Real.sqrt_nonneg _
  have hl : 866/1000 ≤ v (1/2) := by nlinarith
  have hu : v (1/2) ≤ 87/100 := by nlinarith
  let b := beta (1/2)
  have bl : 1/16 ≤ b := (le_div_iff₀ (by linarith : 0 < 2*v (1/2))).2 (by linarith)
  have bu : b ≤ 8/100 := (div_le_iff₀ (by linarith : 0 < 2*v (1/2))).2 (by linarith)
  have bp : 0 < b := by linarith
  have lp := Real.log_two_gt_d9
  have l2 : 0 < Real.log 2 := by linarith
  have logb : -(4*Real.log 2) ≤ Real.log b := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<1/16) bl
    rw [show (1:ℝ)/16 = (2^4)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at h
    norm_num at h
    exact h
  have ub : Real.log (1+b) ≤ b := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1+b)]
  change 0 ≤ entropy b ∧ entropy b ≤ 45/100
  unfold entropy
  constructor
  · exact div_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos bp.le
      (Real.log_nonpos bp.le (by linarith))).trans (mul_nonneg (by linarith)
      (Real.log_nonneg (by linarith))))) l2.le
  · apply (div_le_iff₀ l2).2
    have h₁ := mul_le_mul (show 1+b ≤ 1+8/100 by linarith) ub
      (Real.log_nonneg (by linarith)) (by norm_num)
    have h₂ := mul_le_mul bu (neg_le.mp logb) (neg_nonneg.mpr (Real.log_nonpos bp.le (by linarith)))
      (by norm_num)
    linarith

theorem simultaneous (m r : ℝ) (hm : win m) (hr : 26/100 ≤ r) (hr' : r ≤ 28/100) :
    1/2-18/100 < X r ∧ legal m false (18/100) (X r) 0 ∧
    count r (base false (18/100) (X r)) 0 = r ∧
    cost m r false (18/100) (X r) 0 = peak m r := by
  obtain ⟨k, k'⟩ := coarseK
  have hx : 32/100 < X r := by unfold X; nlinarith
  have hx' : X r ≤ 39/100 := by unfold X; nlinarith
  have hc : count r (base false (18/100) (X r)) 0 = r := by
    simp only [count, base, Bool.false_eq_true, ↓reduceIte, X]
    exact min_eq_left (by linarith)
  obtain ⟨h, _⟩ := hm
  refine ⟨by linarith, ?_, hc, ?_⟩
  · simp only [legal, box, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨by norm_num, by norm_num, by linarith, by linarith, by norm_num, by linarith⟩, by linarith⟩
  · unfold cost
    rw [hc]
    rfl

theorem legal_saturated :
    legal mu false (18/100) (X rate) 0 ∧ count rate (base false (18/100) (X rate)) 0 = rate ∧
    cost mu rate false (18/100) (X rate) 0 = peak mu rate :=
  (simultaneous mu rate (by norm_num [win, mu]) (by norm_num [rate]) (by norm_num [rate])).2

theorem excluded :
    box mu (18/100) (319999/1000000) 0 ∧
    1/2-(18:ℝ)/100 - 1/1000000 ≤ 319999/1000000 ∧
    ¬legal mu false (18/100) (319999/1000000) 0 ∧ legal mu false (18/100) (32/100) 0 ∧
    legal mu true (18/100) (319999/1000000) 0 := by
  norm_num [legal, box, mu]

theorem seam :
    legal mu false (1/4) (1/4) (mu-1/8) ∧ S mu (1/4) (mu-1/8) = 0 ∧
    K (S mu (1/4) (mu-1/8)) = 0 ∧ 0 < S mu (1/4) (mu-1/8-1/1000000) := by
  norm_num [legal, box, mu, S, zero_entropy]

theorem terminal :
    legal mu true (1/4) (1/4) mu ∧ save true (1/4) (1/4) mu = mu ∧
    S mu (1/4) mu = 0 ∧ K (S mu (1/4) mu) = 0 ∧
    (2*(mu-mu)-1/4)/(2*(mu-mu)+1/4) < 0 := by
  norm_num [legal, box, mu, save, S, zero_entropy, max_def]

theorem twist :
    legal mu true (1/6) (3/10) 0 ∧ 0 < S mu (3/10) 0 ∧
    S mu (3/10) (save true (1/6) (3/10) 0) = 0 ∧
    legal mu true (1/6) (1/2) 0 ∧ mu < save true (1/6) (1/2) 0 ∧
    S mu (1/2) (save true (1/6) (1/2) 0) = 0 := by
  norm_num [legal, box, mu, save, S, max_def]

theorem full_eq : full mu rate = budget mu rate := by norm_num [full, mu, rate, budget]

theorem slopes (q m : ℝ) :
    (full mu q ≤ budget mu q ↔ rate ≤ q) ∧
    (full m rate ≤ budget m rate ↔ m ≤ mu) := by
  unfold full budget rate mu
  constructor <;> constructor <;> intro h <;> linarith

theorem consumer (h : Target) : Result := by
  obtain ⟨bound, slack, eq⟩ := h
  have high : ∀ y ∈ planar mu rate, y ≤ peak mu rate := by
    rintro _ ⟨l,a,x,t,ok,rfl⟩
    exact bound l a x t ok
  refine ⟨⟨eq.le, fun l a x t ok => (bound l a x t ok).trans slack.le⟩,
    ⟨⟨false,18/100,X rate,0,legal_saturated.1,legal_saturated.2.2.symm⟩, high⟩, slack,
    ⟨Set.mem_insert_iff.mpr (.inl eq.symm), ?_⟩⟩
  intro y hy
  rcases Set.mem_insert_iff.mp hy with e | h'
  · exact (e.trans eq).le
  · exact (high y h').trans slack.le

end R09
