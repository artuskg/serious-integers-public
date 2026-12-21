import Mathlib

noncomputable section
namespace R09Strip72
open Real
set_option maxHeartbeats 1000000

def sigma (s : ℝ) := √(1 - s ^ 2)
def A0 (s : ℝ) := (1 + sigma s) / (2 * sigma s)
def B0 (s : ℝ) := A0 s - 1
def C (s : ℝ) := (A0 s * log (A0 s) - B0 s * log (B0 s)) / log 2
def K0 := C (1 / 2)
def delta (r : ℝ) := r * (1 - K0)
def theta0 (r : ℝ) := 1 / 6 + delta r
def nu (μ : ℝ) := 1 / 2 - μ
def phi (μ : ℝ) := (3 / 4) * (2 * μ - 1 / 2)
def nb (θ : ℝ) := max (θ - 1 / 6) (2 * θ - 1 / 2)
def raw (μ θ t : ℝ) := (2 * μ - 2 * t - θ) / (2 * μ - 2 * t + θ)
def s (μ θ t : ℝ) := max 0 (raw μ θ t)
def B (μ r θ t : ℝ) := min r (nb θ + t + r * K0) + r * C (s μ θ t)
def Strip (μ r : ℝ) : Prop :=
  1 / 4 ≤ μ ∧ μ ≤ 3 / 10 ∧ 23 / 100 ≤ r ∧ r ≤ 139 / 500
def Rect (μ θ t : ℝ) : Prop :=
  1 / 6 ≤ θ ∧ θ ≤ 2 * μ ∧ 0 ≤ t ∧ t ≤ μ
def values (μ r : ℝ) : Set ℝ := {y | ∃ θ t, Rect μ θ t ∧ B μ r θ t = y}
def Epl (μ r : ℝ) := sSup (values μ r)
def Xi (μ r : ℝ) := 2 * r - nu μ - max (r + phi μ) (Epl μ r)
def branches (μ r : ℝ) :=
  min (r - nu μ - phi μ)
    (r - nu μ - r * C ((2 * μ - theta0 r) / (2 * μ + theta0 r)))

def Target : Prop := ∀ μ r : ℝ, Strip μ r →
  Rect μ (theta0 r) 0 ∧ B μ r (theta0 r) 0 =
    r + r * C ((2 * μ - theta0 r) / (2 * μ + theta0 r)) ∧
  ∀ θ t : ℝ, Rect μ θ t → B μ r θ t ≤ B μ r (theta0 r) 0

theorem consumer (h : Target) (μ r : ℝ) (p : Strip μ r) :
    IsGreatest (values μ r) (B μ r (theta0 r) 0) ∧
    Epl μ r = r + r * C ((2 * μ - theta0 r) / (2 * μ + theta0 r)) ∧
    Xi μ r = branches μ r := by
  obtain ⟨a, e, u⟩ := h μ r p
  have g : IsGreatest (values μ r) (B μ r (theta0 r) 0) := by
    refine ⟨⟨_, _, a, rfl⟩, ?_⟩
    rintro _ ⟨θ, t, q, rfl⟩
    exact u θ t q
  have eq : Epl μ r = _ := g.csSup_eq.trans e
  refine ⟨g, eq, ?_⟩
  unfold Xi branches
  rw [eq]
  rcases le_total (r + phi μ) (r + r * C ((2 * μ - theta0 r) / (2 * μ + theta0 r))) with l|l
  · rw [max_eq_right l, min_eq_right (by linarith)]
    ring
  · rw [max_eq_left l, min_eq_left (by linarith)]
    ring

theorem C_zero : C 0 = 0 := by
  norm_num [C, B0, A0, sigma]

theorem entropy_pos {x : ℝ} (hx : 0 < x) (hu : x ≤ 3 / 5) : 0 < C x := by
  have hσ : 0 < sigma x := Real.sqrt_pos.2 (by nlinarith)
  have hs : sigma x ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have ha : 1 < A0 x := by
    apply (lt_div_iff₀ (by positivity : 0 < 2 * sigma x)).2
    nlinarith
  have hb : A0 x < 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * sigma x)).2
    nlinarith
  have b : 0 < B0 x := by unfold B0; linarith
  exact div_pos (sub_pos.mpr ((mul_neg_of_pos_of_neg b (Real.log_neg b
    (by unfold B0; linarith))).trans (mul_pos (by linarith : 0 < A0 x)
      (Real.log_pos ha)))) (Real.log_pos (by norm_num))

/-- Exact rational certificate at the entropy anchor. -/
theorem anchor : 4009 / 10000 < K0 ∧ K0 < 41 / 100 := by
  let a := A0 (1 / 2)
  let b := B0 (1 / 2)
  have hσ : 0 < sigma (1 / 2) := Real.sqrt_pos.2 (by norm_num)
  have hs : sigma (1 / 2) ^ 2 = 1 - (1 / 2 : ℝ) ^ 2 := Real.sq_sqrt (by norm_num)
  have al : 1.07735 < a := by
    apply (lt_div_iff₀ (by positivity : 0 < 2 * sigma (1 / 2))).2
    have : sigma (1 / 2) < 0.8660255 := by nlinarith
    linarith
  have au : a < 1.07736 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * sigma (1 / 2))).2
    have : 0.866025 < sigma (1 / 2) := by nlinarith
    linarith
  have ab : b = a - 1 := rfl
  have bp : 0 < b := by linarith
  have l2 : 0.69314 < log 2 := by linarith [Real.log_two_gt_d9]
  have u2 : log 2 < 0.69315 := by linarith [Real.log_two_lt_d9]
  have la : 0.07435 < log a := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1.002329 ^ 32)
      (show (1.002329 : ℝ) ^ 32 ≤ a from le_trans (by norm_num) al.le)
    rw [Real.log_pow] at h
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1.002329)
    norm_num at h hh
    linarith
  have ua : log a < 0.07736 := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < a)]
  have idb : log (16 * b) = 4 * log 2 + log b := by
    rw [Real.log_mul (by norm_num) bp.ne', show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have lb : 2.55736 < -log b := by
    have h := Real.log_le_log (by positivity : 0 < 16 * b)
      (show 16 * b ≤ (1.01345 : ℝ) ^ 16 by norm_num; linarith)
    rw [idb, Real.log_pow] at h
    norm_num at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.01345)]
  have ub : -log b < 2.5826 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1.237)
      (show 1.237 ≤ 16 * b by linarith)
    rw [idb] at h
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1.237)
    norm_num at hh
    linarith
  change 4009 / 10000 < (a * log a - b * log b) / log 2 ∧
    (a * log a - b * log b) / log 2 < 41 / 100
  rw [lt_div_iff₀ (by linarith : 0 < log 2), div_lt_iff₀ (by linarith : 0 < log 2)]
  constructor
  · nlinarith [mul_pos (sub_pos.mpr al) (sub_pos.mpr la),
      mul_pos (show 0 < b - 0.07735 by linarith) (sub_pos.mpr lb)]
  · nlinarith [mul_pos (sub_pos.mpr au) (show 0 < log a by linarith),
      mul_pos (show 0 < 0.07736 - b by linarith) (show 0 < -log b by linarith)]

theorem legal :
    Strip (1/4) (23/100) ∧ Rect (1/4) (1/6) 0 ∧
    nb (1/6) + 0 < delta (23/100) ∧ s (1/4) (1/6) 0 = 1/2 ∧
    B (1/4) (23/100) (1/6) 0 = 2 * (23/100) * K0 ∧
    B (1/4) (23/100) (1/6) 0 < 23/100 := by
  have k := anchor.2
  have c : s (1/4) (1/6) 0 = 1/2 := by norm_num [s, raw]
  have n : nb (1/6) = 0 := by norm_num [nb]
  have e : B (1/4) (23/100) (1/6) 0 = 2 * (23/100) * K0 := by
    rw [B, n, c, min_eq_right (by linarith)]
    unfold K0
    ring
  exact ⟨by norm_num [Strip], by norm_num [Rect], by rw [n, delta]; linarith, c, e,
    by linarith⟩

theorem saturated :
    Strip (1/4) (139/500) ∧ Rect (1/4) (1/3) 0 ∧ Rect (1/4) (1/2) 0 ∧
    delta (139/500) < nb (1/3) + 0 ∧ delta (139/500) < nb (1/2) + 0 ∧
    B (1/4) (139/500) (1/2) 0 = 139/500 ∧
    B (1/4) (139/500) (1/2) 0 < B (1/4) (139/500) (1/3) 0 := by
  have k := anchor.1
  have n : nb (1/3) = 1/6 := by norm_num [nb]
  have m : nb (1/2) = 1/2 := by norm_num [nb]
  have e : B (1/4) (139/500) (1/2) 0 = 139/500 := by
    rw [B, m, min_eq_left (by linarith), show s (1/4) (1/2) 0 = 0 by norm_num [s, raw],
      C_zero]
    ring
  refine ⟨by norm_num [Strip], by norm_num [Rect], by norm_num [Rect],
    by rw [n, delta]; linarith, by rw [m, delta]; linarith, e, ?_⟩
  rw [e, B, n, min_eq_left (by linarith),
    show s (1/4) (1/3) 0 = 1/5 by norm_num [s, raw]]
  linarith [entropy_pos (x := 1/5) (by norm_num) (by norm_num)]

theorem threshold :
    Strip (3/10) (23/100) ∧ Rect (3/10) (theta0 (23/100)) 0 ∧
    3/10 < theta0 (23/100) ∧ theta0 (23/100) < 1/3 ∧
    nb (theta0 (23/100)) + 0 = delta (23/100) ∧
    nb (theta0 (23/100)) + 0 + (23/100) * K0 = 23/100 := by
  obtain ⟨lo, hi⟩ := anchor
  have h : 3/10 < theta0 (23/100) ∧ theta0 (23/100) < 1/3 := by
    unfold theta0 delta
    constructor <;> linarith
  have e : nb (theta0 (23/100)) + 0 = delta (23/100) := by
    rw [nb, max_eq_left (by linarith), theta0]
    ring
  refine ⟨by norm_num [Strip], by unfold Rect; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith,
    h.1, h.2, e, ?_⟩
  rw [e, delta]
  ring

theorem seam :
    Strip (3/10) (139/500) ∧ Rect (3/10) (1/5) (1/5) ∧
    Rect (3/10) (1/5) (3/10) ∧ raw (3/10) (1/5) (1/5) = 0 ∧
    s (3/10) (1/5) (1/5) = 0 ∧ raw (3/10) (1/5) (3/10) < 0 ∧
    s (3/10) (1/5) (3/10) = 0 ∧ C (s (3/10) (1/5) (1/5)) = 0 := by
  norm_num [Strip, Rect, raw, s, C_zero]

/-- Keep the rectangle and the linear saturation boundary, drop the lower r guard. -/
theorem near :
    ¬ Strip (3/10) (1/5) ∧ theta0 (1/5) < 3/10 ∧
    Rect (3/10) (theta0 (1/5)) 0 ∧ Rect (3/10) (theta0 (1/5) - 1/100) (1/100) ∧
    nb (theta0 (1/5)) + 0 = delta (1/5) ∧
    nb (theta0 (1/5) - 1/100) + 1/100 = delta (1/5) ∧
    s (3/10) (theta0 (1/5)) 0 < s (3/10) (theta0 (1/5) - 1/100) (1/100) := by
  obtain ⟨lo, hi⟩ := anchor
  have h : 0.28 < theta0 (1/5) ∧ theta0 (1/5) < 0.3 := by
    unfold theta0 delta
    constructor <;> linarith
  have e : theta0 (1/5) = 1/6 + delta (1/5) := rfl
  refine ⟨by norm_num [Strip], by linarith, by unfold Rect; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith,
    by unfold Rect; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith, ?_, ?_, ?_⟩
  · rw [nb, max_eq_left (by linarith)]
    linarith
  · rw [nb, max_eq_left (by linarith)]
    linarith
  · unfold s raw
    apply lt_of_lt_of_le _ (le_max_right _ _)
    apply max_lt
    · exact div_pos (by linarith) (by linarith)
    · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      linarith

end R09Strip72
