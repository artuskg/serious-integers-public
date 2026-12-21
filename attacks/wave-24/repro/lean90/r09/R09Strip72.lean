import R09Strip72Freeze

noncomputable section
namespace R09Strip72
open Real Set
set_option maxHeartbeats 1500000

def L (x : ℝ) := log (A0 x) - log (B0 x)
def G (x : ℝ) := x * L x / (2 * sigma x * log 2)

theorem sigma_facts {x : ℝ} (hx : 0 < x) (hu : x ≤ 3/5) :
    0 < sigma x ∧ sigma x ^ 2 = 1 - x ^ 2 ∧ 4/5 ≤ sigma x ∧ sigma x < 1 := by
  have a : 0 < sigma x := Real.sqrt_pos.2 (by nlinarith)
  have b : sigma x ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  exact ⟨a, b, by nlinarith, by nlinarith⟩

theorem coeffs {x : ℝ} (hx : 0 < x) (hu : x ≤ 3/5) :
    0 < A0 x ∧ 0 < B0 x ∧ A0 x * B0 x = x^2 / (4 * sigma x ^ 2) ∧
    2 < L x := by
  obtain ⟨hs, hs2, hsl, hsu⟩ := sigma_facts hx hu
  have ha : 1 < A0 x := (lt_div_iff₀ (by positivity : 0 < 2 * sigma x)).2 (by linarith)
  have hu' : A0 x ≤ 9/8 := (div_le_iff₀ (by positivity : 0 < 2 * sigma x)).2 (by linarith)
  have a : 0 < A0 x := by linarith
  have b : 0 < B0 x := by unfold B0; linarith
  refine ⟨a, b, ?_, ?_⟩
  · unfold B0 A0
    field_simp
    nlinarith
  · rw [L, ← log_div a.ne' b.ne']
    have h : (3:ℝ)^2 ≤ A0 x / B0 x := by
      rw [le_div_iff₀ b, B0]
      linarith
    apply lt_of_lt_of_le _ (Real.log_le_log (by norm_num) h)
    rw [log_pow]
    norm_num
    linarith [Real.log_three_gt_d9]

theorem sigma_deriv {x : ℝ} (hx : 0 < x) (hu : x ≤ 3/5) :
    HasDerivAt sigma (-x / sigma x) x := by
  have e : 1 - x^2 ≠ 0 := by nlinarith
  have a := (((hasDerivAt_id' x).pow 2).const_sub 1).sqrt e
  convert! a using 1
  unfold sigma
  norm_num
  ring

theorem A_deriv {x : ℝ} (hx : 0 < x) (hu : x ≤ 3/5) :
    HasDerivAt A0 (x / (2 * sigma x ^ 3)) x := by
  have hs := (sigma_facts hx hu).1
  have d := sigma_deriv hx hu
  convert! (d.const_add 1).div (d.const_mul 2) (by dsimp; positivity) using 1
  field_simp
  ring

theorem L_deriv {x : ℝ} (hx : 0 < x) (hu : x ≤ 3/5) :
    HasDerivAt L (-2 / (sigma x * x)) x := by
  obtain ⟨a,b,ab,_⟩ := coeffs hx hu
  have hs := (sigma_facts hx hu).1
  have d := A_deriv hx hu
  have db : HasDerivAt B0 (x / (2 * sigma x ^ 3)) x := d.sub_const 1
  convert! (d.log a.ne').sub (db.log b.ne') using 1
  rw [div_sub_div _ _ a.ne' b.ne', ab]
  have e : B0 x = A0 x - 1 := rfl
  rw [e]
  field_simp
  ring

theorem entropy_deriv {x : ℝ} (hx : 0 < x) (hu : x ≤ 3/5) :
    HasDerivAt C (G x / (1 - x^2)) x := by
  obtain ⟨a,b,_,_⟩ := coeffs hx hu
  obtain ⟨hs,hs2,_,_⟩ := sigma_facts hx hu
  have d := A_deriv hx hu
  have db : HasDerivAt B0 (x / (2 * sigma x ^ 3)) x := d.sub_const 1
  convert! ((d.mul (d.log a.ne')).sub (db.mul (db.log b.ne'))).div_const (log 2) using 1
  rw [G, L, ← hs2]
  have p : 0 < log 2 := Real.log_pos (by norm_num)
  field_simp
  ring

theorem G_deriv {x : ℝ} (hx : 0 < x) (hu : x ≤ 3/5) :
    HasDerivAt G ((L x - 2 * sigma x) / (2 * sigma x ^ 3 * log 2)) x := by
  obtain ⟨hs,hs2,_,_⟩ := sigma_facts hx hu
  have p : 0 < log 2 := Real.log_pos (by norm_num)
  have d := ((sigma_deriv hx hu).const_mul 2).mul_const (log 2)
  convert! ((hasDerivAt_id' x).mul (L_deriv hx hu)).div d (by dsimp; positivity) using 1
  dsimp
  field_simp
  nlinarith [congrArg (fun z : ℝ => z * L x) hs2]

theorem G_strict : StrictMonoOn G (Ioc 0 (3/5)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · exact fun _ h => (G_deriv h.1 h.2).continuousAt.continuousWithinAt
  · intro x hx
    have h : x ∈ Ioc (0:ℝ) (3/5) := interior_subset hx
    rw [(G_deriv h.1 h.2).deriv]
    obtain ⟨hs, _, _, hsu⟩ := sigma_facts h.1 h.2
    exact div_pos (by linarith [(coeffs h.1 h.2).2.2.2])
      (mul_pos (by positivity) (Real.log_pos (by norm_num)))

theorem entropy_strict : StrictMonoOn C (Icc 0 (3/5)) := by
  have m : StrictMonoOn C (Ioc 0 (3/5)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    · exact fun _ h => (entropy_deriv h.1 h.2).continuousAt.continuousWithinAt
    · intro x hx
      have h : x ∈ Ioc (0:ℝ) (3/5) := interior_subset hx
      rw [(entropy_deriv h.1 h.2).deriv, G]
      have p := h.1
      have u := h.2
      have hl : 0 < L x := by linarith [(coeffs p u).2.2.2]
      have hs := (sigma_facts p u).1
      have h2 : 0 < log 2 := Real.log_pos (by norm_num)
      exact div_pos (by positivity) (by nlinarith)
  intro x hx y hy lt
  rcases hx.1.eq_or_lt with e|p
  · rw [← e, C_zero]
    exact entropy_pos (e.trans_lt lt) hy.2
  exact m ⟨p,hx.2⟩ ⟨p.trans lt,hy.2⟩ lt

theorem G_end : G (3/5) = 3 * log 3 / (4 * log 2) := by
  have e : sigma (3/5) = 4/5 := by
    obtain ⟨_,h,l,_⟩ := sigma_facts (x := 3/5) (by norm_num) (by norm_num)
    nlinarith
  have a : A0 (3/5) = 9/8 := by rw [A0, e]; norm_num
  have b : B0 (3/5) = 1/8 := by rw [B0, a]; norm_num
  rw [G, L, a, b, ← log_div (by norm_num) (by norm_num),
    show ((9/8)/(1/8) : ℝ) = 3^2 by norm_num, log_pow, e]
  push_cast
  ring

theorem slope_budget {r x : ℝ} (hr : 23/100 ≤ r) (ru : r ≤ 139/500)
    (hx : 0 < x) (hu : x ≤ 3/5) : r * G x < 1/3 := by
  have h := G_strict.monotoneOn ⟨hx,hu⟩ ⟨by norm_num,le_rfl⟩ hu
  rw [G_end] at h
  have k2 : 0 < log 2 := Real.log_pos (by norm_num)
  have k3 : 0 < log 3 := Real.log_pos (by norm_num)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ r))
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith [Real.log_three_lt_d9, Real.log_two_gt_d9,
    mul_nonneg (sub_nonneg.mpr ru) k3.le]

/-- Inverse to the positive cosine at fixed d = 2μ - 2t. -/
def angle (d x : ℝ) := d * (1 - x) / (1 + x)
def score (d r x : ℝ) := angle d x + r * C x

theorem score_deriv (d r : ℝ) {x : ℝ} (hx : 0 < x) (hu : x ≤ 3/5) :
    HasDerivAt (score d r) ((r * G x - 2 * angle d x) / (1 - x^2)) x := by
  have i := hasDerivAt_id' x
  have a : HasDerivAt (angle d) (-2 * d / (1 + x)^2) x := by
    convert! ((i.const_sub 1).const_mul d).div (i.const_add 1) (by dsimp; positivity) using 1
    ring
  convert! a.add ((entropy_deriv hx hu).const_mul r) using 1
  have p : 0 < 1 - x^2 := by nlinarith
  unfold angle
  field_simp
  ring

theorem score_decreases {d r a b : ℝ} (hr : 23/100 ≤ r) (ru : r ≤ 139/500)
    (ha : 0 < a) (hu : b ≤ 3/5) (hab : a < b) (hd : 0 ≤ d)
    (hb : 1/6 ≤ angle d b) : score d r b < score d r a := by
  have k : StrictAntiOn (score d r) (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro x h
      exact (score_deriv d r (ha.trans_le h.1) (h.2.trans hu)).continuousAt.continuousWithinAt
    · intro x hx
      have h : x ∈ Icc a b := interior_subset hx
      have px := ha.trans_le h.1
      have ux := h.2.trans hu
      have pb := ha.trans hab
      have he : angle d b ≤ angle d x := by
        rw [angle, angle, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hd (sub_nonneg.mpr h.2)]
      rw [(score_deriv d r px ux).deriv]
      exact div_neg_of_neg_of_pos (by linarith [slope_budget hr ru px ux]) (by nlinarith)
  exact k (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

theorem strip_bounds {μ r : ℝ} (p : Strip μ r) :
    0 < delta r ∧ delta r < 1/6 ∧ μ < theta0 r ∧ theta0 r < 1/3 ∧
    Rect μ (theta0 r) 0 := by
  obtain ⟨ml,mu,rl,ru⟩ := p
  obtain ⟨kl,ku⟩ := anchor
  have lb : 2/15 < delta r := by
    rw [delta]
    nlinarith [mul_nonneg (sub_nonneg.mpr rl) (sub_nonneg.mpr ku.le)]
  have ub : delta r < 1/6 := by
    rw [delta]
    nlinarith [mul_nonneg (sub_nonneg.mpr ru) (show 0 ≤ 1 - K0 by linarith)]
  unfold Rect theta0
  refine ⟨?_,ub,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem den_pos {μ θ t : ℝ} (q : Rect μ θ t) : 0 < 2*μ - 2*t + θ := by
  obtain ⟨a,_,_,b⟩ := q
  linarith

theorem cosine_range {μ r θ t : ℝ} (p : Strip μ r) (q : Rect μ θ t) :
    s μ θ t ∈ Icc (0:ℝ) (3/5) := by
  refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
  rw [raw, div_le_iff₀ (den_pos q)]
  linarith [p.2.1, q.1, q.2.2.1]

theorem boundary_den {μ r t : ℝ} (p : Strip μ r) (ht : t ≤ delta r) :
    1/3 ≤ 2*μ + theta0 r - 3*t := by
  rw [theta0]
  linarith [p.1, (strip_bounds p).2.1]

/-- The positive-denominator hypothesis suffices even when the line crosses zero. -/
theorem boundary_ratio {μ h u v : ℝ} (hm : μ < h) (uv : u < v)
    (dv : 0 < 2*μ + h - 3*v) :
    raw μ (h-v) v < raw μ (h-u) u ∧ s μ (h-v) v ≤ s μ (h-u) u := by
  have a : raw μ (h-v) v < raw μ (h-u) u := by
    rw [raw, raw, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (sub_pos.mpr hm) (sub_pos.mpr uv)]
  exact ⟨a,max_le_max le_rfl a.le⟩

theorem boundary_strip {μ r : ℝ} (p : Strip μ r) :
    StrictAntiOn (fun t => raw μ (theta0 r - t) t) (Icc 0 (delta r)) ∧
    AntitoneOn (fun t => s μ (theta0 r - t) t) (Icc 0 (delta r)) := by
  have h := (strip_bounds p).2.2.1
  constructor
  · intro u _ v hv lt
    exact (boundary_ratio h lt (by linarith [boundary_den p hv.2])).1
  · intro u _ v hv le
    rcases le.eq_or_lt with e|lt
    · rw [e]
    exact (boundary_ratio h lt (by linarith [boundary_den p hv.2])).2

theorem nb_left {θ : ℝ} (ht : θ ≤ 1/3) : nb θ = θ - 1/6 := by
  rw [nb, max_eq_left (by linarith)]

theorem saturation_iff {μ r θ t : ℝ} (p : Strip μ r) (q : Rect μ θ t) :
    delta r ≤ nb θ + t ↔ theta0 r ≤ θ + t := by
  have ub := (strip_bounds p).2.2.2.1
  have e : theta0 r = 1/6 + delta r := rfl
  have a : θ - 1/6 ≤ nb θ := le_max_left _ _
  by_cases h : θ ≤ 1/3
  · rw [nb_left h]
    constructor <;> intro h' <;> linarith
  constructor <;> intro h' <;> linarith [q.2.2.1]

theorem time_anti {μ θ t u : ℝ} (q : Rect μ θ t) (le : u ≤ t) :
    s μ θ t ≤ s μ θ u := by
  apply max_le_max le_rfl
  have d := den_pos q
  rw [raw, raw, div_le_div_iff₀ d (by linarith)]
  nlinarith [mul_nonneg (show 0 ≤ θ by linarith [q.1]) (sub_nonneg.mpr le)]

theorem saturated_cosine {μ r θ t : ℝ} (p : Strip μ r) (q : Rect μ θ t)
    (sat : delta r ≤ nb θ + t) : s μ θ t ≤ s μ (theta0 r) 0 := by
  obtain ⟨dl,_,_,_,q0⟩ := strip_bounds p
  have bound := (saturation_iff p q).mp sat
  by_cases h : theta0 r ≤ θ
  · apply le_trans (time_anti q q.2.2.1)
    apply max_le_max le_rfl
    rw [raw, raw, div_le_div_iff₀ (by linarith [q.1, p.1]) (den_pos q0)]
    nlinarith [mul_nonneg (show 0 ≤ μ by linarith [p.1]) (sub_nonneg.mpr h)]
  have hv : theta0 r - θ ∈ Icc 0 (delta r) := by
    refine ⟨by linarith, ?_⟩
    rw [theta0]
    linarith [q.1]
  have h0 : (0:ℝ) ∈ Icc 0 (delta r) := ⟨le_rfl,dl.le⟩
  have a := (boundary_strip p).2 h0 hv hv.1
  dsimp at a
  rw [sub_sub_cancel, sub_zero] at a
  exact (time_anti q (by linarith : theta0 r - θ ≤ t)).trans a

theorem optimum_cosine {μ r : ℝ} (p : Strip μ r) :
    0 < s μ (theta0 r) 0 ∧
    s μ (theta0 r) 0 = (2*μ - theta0 r) / (2*μ + theta0 r) := by
  have u := (strip_bounds p).2.2.2.1
  have v := (strip_bounds p).2.2.1
  have hp : 0 < (2*μ - theta0 r) / (2*μ + theta0 r) :=
    div_pos (by linarith [p.1]) (by linarith [p.1])
  rw [s, raw, mul_zero, sub_zero, max_eq_right hp.le]
  exact ⟨hp, rfl⟩

theorem saturated_value {μ r θ t : ℝ} (sat : delta r ≤ nb θ + t) :
    B μ r θ t = r + r * C (s μ θ t) := by
  unfold delta at sat
  rw [B, min_eq_left (by linarith)]

theorem attaining {μ r : ℝ} (p : Strip μ r) :
    B μ r (theta0 r) 0 = r + r * C (s μ (theta0 r) 0) := by
  apply saturated_value
  rw [saturation_iff p (strip_bounds p).2.2.2.2, add_zero]

theorem recover_angle {μ θ t : ℝ} (q : Rect μ θ t) (hp : 0 < s μ θ t) :
    angle (2*μ - 2*t) (s μ θ t) = θ := by
  have d := den_pos q
  have e : s μ θ t = raw μ θ t := by
    rw [s] at hp ⊢
    exact max_eq_right (le_of_not_ge fun he => (not_lt_of_ge (max_le le_rfl he)) hp)
  have identity : raw μ θ t * (2*μ - 2*t + θ) = 2*μ - 2*t - θ :=
    div_mul_cancel₀ _ d.ne'
  rw [angle, div_eq_iff (by positivity), e]
  linarith only [identity]

/-- Moving the reference cosine from time zero to time t costs at least t in angle. -/
theorem shift_angle {μ r t : ℝ} (p : Strip μ r) (ht : 0 ≤ t) :
    angle (2*μ - 2*t) (s μ (theta0 r) 0) + t ≤ theta0 r := by
  have hm : 0 < μ := by linarith [p.1]
  have h := (strip_bounds p).2.2.1
  have e : angle (2*μ - 2*t) (s μ (theta0 r) 0) = (μ-t)/μ * theta0 r := by
    have a := recover_angle (strip_bounds p).2.2.2.2 (optimum_cosine p).1
    calc
      _ = (μ-t)/μ * angle (2*μ - 2*0) (s μ (theta0 r) 0) := by
        have k := (optimum_cosine p).1
        unfold angle
        field_simp
        ring
      _ = _ := by rw [a]
  rw [e, div_mul_eq_mul_div, div_add' _ _ _ hm.ne', div_le_iff₀ hm]
  nlinarith [mul_nonneg ht (sub_nonneg.mpr h.le)]

theorem unsaturated_strict {μ r θ t : ℝ} (p : Strip μ r) (q : Rect μ θ t)
    (unsat : nb θ + t < delta r) : B μ r θ t < B μ r (theta0 r) 0 := by
  have lt : θ + t < theta0 r := lt_of_not_ge fun e =>
    (not_le_of_gt unsat) ((saturation_iff p q).mpr e)
  have n := nb_left (show θ ≤ 1/3 by linarith [(strip_bounds p).2.2.2.1,q.2.2.1])
  have cut : nb θ + t + r * K0 < r := by unfold delta at unsat; linarith
  have ten : theta0 r = 1/6 + r * (1-K0) := rfl
  have pr : 0 < r := by linarith [p.2.2.1]
  rw [attaining p, B, min_eq_right cut.le]
  rcases le_or_gt (s μ θ t) (s μ (theta0 r) 0) with le|gt
  · have c := entropy_strict.monotoneOn (cosine_range p q)
      (cosine_range p (strip_bounds p).2.2.2.2) le
    exact add_lt_add_of_lt_of_le cut (mul_le_mul_of_nonneg_left c pr.le)
  have u := (optimum_cosine p).1
  have a := recover_angle q (u.trans gt)
  have k := score_decreases p.2.2.1 p.2.2.2 u (cosine_range p q).2 gt
    (by linarith [q.2.2.2] : 0 ≤ 2*μ - 2*t) (by rw [a]; exact q.1)
  rw [score, score, a] at k
  linarith [shift_angle p q.2.2.1]

theorem saturated_bound {μ r θ t : ℝ} (p : Strip μ r) (q : Rect μ θ t)
    (sat : delta r ≤ nb θ + t) : B μ r θ t ≤ B μ r (theta0 r) 0 := by
  rw [attaining p, saturated_value sat]
  have c := entropy_strict.monotoneOn (cosine_range p q)
    (cosine_range p (strip_bounds p).2.2.2.2) (saturated_cosine p q sat)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left c (by linarith [p.2.2.1]))

theorem optimizer : Target := by
  intro μ r p
  refine ⟨(strip_bounds p).2.2.2.2, ?_, ?_⟩
  · rw [attaining p, (optimum_cosine p).2]
  intro θ t q
  rcases le_or_gt (delta r) (nb θ + t) with sat|unsat
  · exact saturated_bound p q sat
  exact (unsaturated_strict p q unsat).le

theorem equality_iff {μ r θ t : ℝ} (p : Strip μ r) (q : Rect μ θ t) :
    B μ r θ t = B μ r (theta0 r) 0 ↔ θ = theta0 r ∧ t = 0 := by
  constructor
  · intro eq
    have sat : delta r ≤ nb θ + t := le_of_not_gt
      fun h => (unsaturated_strict p q h).ne eq
    have h := (saturation_iff p q).mp sat
    have hp : 0 < r := by linarith [p.2.2.1]
    rw [attaining p, saturated_value sat] at eq
    have c := mul_left_cancel₀ hp.ne' (add_left_cancel eq)
    have e := entropy_strict.injOn (cosine_range p q)
      (cosine_range p (strip_bounds p).2.2.2.2) c
    have a := recover_angle q (by rw [e]; exact (optimum_cosine p).1)
    rw [e] at a
    have m : 0 < μ := by linarith [p.1]
    have h0 := recover_angle (strip_bounds p).2.2.2.2 (optimum_cosine p).1
    have cross : μ * θ = (μ - t) * theta0 r := by
      calc
        _ = μ * angle (2*μ - 2*t) (s μ (theta0 r) 0) := by rw [a]
        _ = (μ - t) * angle (2*μ - 2*0) (s μ (theta0 r) 0) := by unfold angle; ring
        _ = _ := by rw [h0]
    have z : t = 0 := by
      by_contra ne
      have v := mul_pos (lt_of_le_of_ne q.2.2.1 (Ne.symm ne))
        (sub_pos.mpr (strip_bounds p).2.2.1)
      nlinarith [mul_le_mul_of_nonneg_left h m.le]
    rw [z, h0] at a
    exact ⟨a.symm,z⟩
  · rintro ⟨rfl,rfl⟩
    rfl

end R09Strip72
