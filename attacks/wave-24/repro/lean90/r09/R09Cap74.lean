import R09Cap74Freeze

/-! Exact estimates for the scalar two-region problem. -/
noncomputable section
namespace R09
open Real

theorem support (A B : ℝ) (a : 0 < A) (b : 0 < B) :
    (entropy B - entropy A) * log 2 ≤ (B-A) * log ((1+A)/A) := by
  have l : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  have u := log_le_sub_one_of_pos (by positivity : 0 < (1+B)/(1+A))
  have w := log_le_sub_one_of_pos (by positivity : 0 < ((1+B)*A)/((1+A)*B))
  rw [log_div (by positivity) (by positivity)] at u
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) a.ne',
      log_mul (by positivity) b.ne'] at w
  have h := add_le_add u (mul_le_mul_of_nonneg_left w b.le)
  have e : (1+B)/(1+A)-1 + B*(((1+B)*A)/((1+A)*B)-1) = 0 := by field_simp; ring
  rw [e] at h
  unfold entropy
  rw [sub_mul, div_mul_cancel₀ _ l, div_mul_cancel₀ _ l, log_div (by positivity) a.ne']
  linarith

theorem entropy_mono {A B : ℝ} (ha : 0 ≤ A) (hab : A ≤ B) (hb : B ≤ 1) :
    entropy A ≤ entropy B := by
  have p : 0 < log 2 := log_pos (by norm_num)
  rcases ha.eq_or_lt with e | a
  · rw [← e]
    have nb : 0 ≤ B := ha.trans hab
    have z : entropy 0 = 0 := by norm_num [entropy]
    rw [z]
    exact div_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos nb (log_nonpos nb hb)).trans
      (mul_nonneg (by linarith) (log_nonneg (by linarith))))) p.le
  · have b := a.trans_le hab
    have h := (support B A b a).trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab)
      (log_nonneg ((le_div_iff₀ b).mpr (by linarith))))
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left h p)

theorem v_sq {x : ℝ} (h : 0 ≤ x) (u : x ≤ 6/10) : (v x)^2 = 1 - x^2 :=
  sq_sqrt (by nlinarith)

theorem v_range {x : ℝ} (h : 0 ≤ x) (u : x ≤ 6/10) : 8/10 ≤ v x ∧ v x ≤ 1 := by
  have e := v_sq h u
  have p : 0 ≤ v x := sqrt_nonneg _
  constructor <;> nlinarith

theorem K_mono {x y : ℝ} (h : 0 ≤ x) (u : x ≤ y) (w : y ≤ 6/10) : K x ≤ K y := by
  obtain ⟨a,b⟩ := v_range h (u.trans w)
  obtain ⟨c,d⟩ := v_range (h.trans u) w
  have e : v y ≤ v x := sqrt_le_sqrt (by nlinarith)
  have px : 0 < 2*v x := by linarith
  have py : 0 < 2*v y := by linarith
  apply entropy_mono
  · exact div_nonneg (by linarith) px.le
  · exact (div_le_div_iff₀ px py).mpr (by linarith)
  · exact (div_le_iff₀ py).mpr (by linarith)

/-- The same secant pays for both the count deficit and motion of the window. -/
theorem secant {s z r : ℝ} (lz : 2/10 ≤ z) (uz : z ≤ 3/10) (h : z ≤ s)
    (us : s ≤ 53/100) (hs : s+z ≤ 776/1000) (lr : 0 ≤ r) (ur : r ≤ 261/1000) :
    r * (K s - K z) ≤ (s-z)/2 := by
  have ez := v_sq (by linarith : 0 ≤ z) (by linarith)
  have es := v_sq (by linarith : 0 ≤ s) (by linarith)
  have a : 95/100 ≤ v z := le_sqrt_of_sq_le (by nlinarith)
  have b : 84/100 ≤ v s := le_sqrt_of_sq_le (by nlinarith)
  have c : v z ≤ 98/100 := by nlinarith
  have d : v s ≤ v z := sqrt_le_sqrt (by nlinarith)
  have p : 0 < v z := by linarith
  have q : 0 < v s := by linarith
  have bl : 1/100 ≤ beta z := (le_div_iff₀ (by positivity : 0 < 2*v z)).mpr (by linarith)
  have bp : 0 < beta z := by linarith
  have ble : beta z ≤ beta s :=
    (div_le_div_iff₀ (by positivity : 0 < 2*v z) (by positivity : 0 < 2*v s)).mpr (by linarith)
  have lb : log ((1+beta z)/beta z) ≤ 7 * log 2 := by
    have hh := log_le_log (by positivity : 0 < (1+beta z)/beta z)
      (show (1+beta z)/beta z ≤ 2^7 from (div_le_iff₀ bp).mpr (by linarith))
    rw [log_pow] at hh
    norm_num at hh
    exact hh
  have be : beta s - beta z ≤ (272/1000)*(s-z) := by
    have L := mul_le_mul (mul_le_mul b a (by norm_num) q.le)
      (add_le_add b a) (by norm_num) (mul_nonneg q.le p.le)
    have E : (beta s - beta z) * (2*(v s*v z)*(v s+v z)) = (s-z)*(s+z) := by
      unfold beta
      field_simp
      nlinarith
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*(v s*v z)*(v s+v z))
    rw [E]
    have H : s+z ≤ 272/1000*(2*(v s*v z)*(v s+v z)) := by linarith
    linarith [mul_le_mul_of_nonneg_left H (sub_nonneg.mpr h)]
  have e := (support _ _ bp (bp.trans_le ble)).trans
    (mul_le_mul_of_nonneg_left lb (sub_nonneg.mpr ble))
  have f : K s - K z ≤ 7*(beta s - beta z) := by
    apply le_of_mul_le_mul_right _ (show 0 < log 2 by exact log_pos (by norm_num))
    unfold K
    linarith
  have g := mul_le_mul_of_nonneg_left (f.trans (mul_le_mul_of_nonneg_left be (by norm_num))) lr
  linarith [mul_le_mul_of_nonneg_right ur (sub_nonneg.mpr h)]
/- Logarithms at the lower rational endpoints use the signed Taylor sum at
   1-y and its absolute tail. Move to the upper endpoint by log u ≤ u-1. -/
theorem log_box {l x u L U : ℝ} (n : ℕ) (p : 0 < l) (a : l ≤ x) (b : x ≤ u)
    (h : L ≤ log (2^n*l) ∧ log (2^n*l) ≤ U) :
    L - n * (693147181/1000000000) ≤ log x ∧
    log x ≤ U - n * (693147180/1000000000) + (u/l-1) := by
  have px := p.trans_le a
  have H := log_le_sub_one_of_pos (div_pos px p)
  rw [log_div px.ne' p.ne'] at H
  rw [log_mul (by positivity) p.ne', log_pow] at h
  have ll : (693147180/1000000000:ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have uu : log 2 ≤ (693147181/1000000000:ℝ) := by linarith [log_two_lt_d9]
  constructor
  · linarith [log_le_log p a, mul_le_mul_of_nonneg_left uu (Nat.cast_nonneg (α := ℝ) n)]
  · linarith [div_le_div_of_nonneg_right b p.le, mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg (α := ℝ) n)]

theorem energy_box {B l u P Q R T : ℝ} (p : 0 < l) (a : l ≤ B) (b : B ≤ u)
    (h : P ≤ log (1+B) ∧ log (1+B) ≤ Q) (g : R ≤ log B ∧ log B ≤ T)
    (hp : 0 ≤ P) (ht : T ≤ 0) :
    (1+l)*P + l*(-T) ≤ entropy B * log 2 ∧ entropy B * log 2 ≤ (1+u)*Q + u*(-R) := by
  have bp := (p.trans_le a).le
  unfold entropy
  rw [div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']
  constructor
  · linarith [mul_le_mul (add_le_add_right a 1) h.1 hp (by linarith),
      mul_le_mul a (neg_le_neg g.2) (neg_nonneg.mpr ht) bp]
  · linarith [mul_le_mul (add_le_add_right b 1) h.2 (hp.trans h.1) (by linarith),
      mul_le_mul b (neg_le_neg g.1) (neg_nonneg.mpr (g.2.trans ht)) (by linarith)]

set_option maxHeartbeats 2000000 in
theorem half_bound {s : ℝ} (lo : (1/2) ≤ s) (hi : s ≤ (1/2)) :
    (20070677/50000000) ≤ K s ∧ K s ≤ (8028271/20000000) := by
  have va : (43301270189/50000000000) ≤ v s := le_sqrt_of_sq_le (by nlinarith)
  have vb : v s ≤ (86602540379/100000000000) := sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have bl : (773502691/10000000000) ≤ beta s := (le_div_iff₀ (by linarith : 0 < 2*v s)).mpr (by linarith)
  have bu : beta s ≤ (193375673/2500000000) := (div_le_iff₀ (by linarith : 0 < 2*v s)).mpr (by linarith)
  have large := log_box (L := (745045719/10000000000)) (U := (18626143/250000000)) 0 (by norm_num : (0:ℝ) < 1+(773502691/10000000000))
      (add_le_add_right bl 1) (add_le_add_right bu 1) (by
    have t := abs_le.mp (abs_log_sub_add_sum_range_le
      (by norm_num : |((-773502691/10000000000):ℝ)| < 1) 9)
    norm_num [Finset.sum_range_succ] at t
    norm_num
    constructor <;> linarith only [t])
  have small := log_box (L := (2131774991/10000000000)) (U := (426354999/2000000000)) 4 (by norm_num : (0:ℝ) < (773502691/10000000000))
      bl bu (by
    have t := abs_le.mp (abs_log_sub_add_sum_range_le
      (by norm_num : |((-148502691/625000000):ℝ)| < 1) 15)
    norm_num [Finset.sum_range_succ] at t
    norm_num
    constructor <;> linarith only [t])
  have e := energy_box (by norm_num) bl bu large small (by norm_num) (by norm_num)
  have p : 0 < log 2 := log_pos (by norm_num)
  unfold K
  constructor
  · apply le_of_mul_le_mul_right _ p
    linarith only [e.1, log_two_lt_d9]
  · apply le_of_mul_le_mul_right _ p
    linarith only [e.2, log_two_gt_d9]

theorem sharpK : (20070677/50000000) ≤ K0 ∧ K0 ≤ (8028271/20000000) :=
  half_bound le_rfl le_rfl

set_option maxHeartbeats 2000000 in
theorem left_bound {s : ℝ} (lo : (76544033/312500000) ≤ s) (hi : s ≤ (97976363/400000000)) :
    (1169761/10000000) ≤ K s ∧ K s ≤ (2924403/25000000) := by
  have va : (24238450237/25000000000) ≤ v s := le_sqrt_of_sq_le (by nlinarith)
  have vb : v s ≤ (96953800997/100000000000) := sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have bl : (39273847/2500000000) ≤ beta s := (le_div_iff₀ (by linarith : 0 < 2*v s)).mpr (by linarith)
  have bu : beta s ≤ (157095391/10000000000) := (div_le_iff₀ (by linarith : 0 < 2*v s)).mpr (by linarith)
  have large := log_box (L := (38968553/2500000000)) (U := (155874213/10000000000)) 0 (by norm_num : (0:ℝ) < 1+(39273847/2500000000))
      (add_le_add_right bl 1) (add_le_add_right bu 1) (by
    have t := abs_le.mp (abs_log_sub_add_sum_range_le
      (by norm_num : |((-39273847/2500000000):ℝ)| < 1) 5)
    norm_num [Finset.sum_range_succ] at t
    norm_num
    constructor <;> linarith only [t])
  have small := log_box (L := (53958991/10000000000)) (U := (3372437/625000000)) 6 (by norm_num : (0:ℝ) < (39273847/2500000000))
      bl bu (by
    have t := abs_le.mp (abs_log_sub_add_sum_range_le
      (by norm_num : |((-211347/39062500):ℝ)| < 1) 4)
    norm_num [Finset.sum_range_succ] at t
    norm_num
    constructor <;> linarith only [t])
  have e := energy_box (by norm_num) bl bu large small (by norm_num) (by norm_num)
  have p : 0 < log 2 := log_pos (by norm_num)
  unfold K
  constructor
  · apply le_of_mul_le_mul_right _ p
    linarith only [e.1, log_two_lt_d9]
  · apply le_of_mul_le_mul_right _ p
    linarith only [e.2, log_two_gt_d9]

theorem left_energy :
    (1169761/10000000) ≤ K (S (270287/1000000) (X (520287/2000000)) 0) ∧ K (S (270287/1000000) (X (520287/2000000)) 0) ≤ (2924403/25000000) := by
  obtain ⟨k,k'⟩ := sharpK
  unfold S X
  rw [ite_eq_right (by linarith)]
  apply left_bound
  · apply (le_div_iff₀ (by linarith)).mpr
    linarith
  · apply (div_le_iff₀ (by linarith)).mpr
    linarith

set_option maxHeartbeats 2000000 in
theorem right_bound {s : ℝ} (lo : (1224727393/5000000000) ≤ s) (hi : s ≤ (1224727403/5000000000)) :
    (584899/5000000) ≤ K s ∧ K s ≤ (11697981/100000000) := by
  have va : (96953685413/100000000000) ≤ v s := le_sqrt_of_sq_le (by nlinarith)
  have vb : v s ≤ (19390737093/20000000000) := sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have bl : (157101533/10000000000) ≤ beta s := (le_div_iff₀ (by linarith : 0 < 2*v s)).mpr (by linarith)
  have bu : beta s ≤ (157101537/10000000000) := (div_le_iff₀ (by linarith : 0 < 2*v s)).mpr (by linarith)
  have large := log_box (L := (77940131/5000000000)) (U := (155880263/10000000000)) 0 (by norm_num : (0:ℝ) < 1+(157101533/10000000000))
      (add_le_add_right bl 1) (add_le_add_right bu 1) (by
    have t := abs_le.mp (abs_log_sub_add_sum_range_le
      (by norm_num : |((-157101533/10000000000):ℝ)| < 1) 5)
    norm_num [Finset.sum_range_succ] at t
    norm_num
    constructor <;> linarith only [t])
  have small := log_box (L := (54350147/10000000000)) (U := (13587537/2500000000)) 6 (by norm_num : (0:ℝ) < (157101533/10000000000))
      bl bu (by
    have t := abs_le.mp (abs_log_sub_add_sum_range_le
      (by norm_num : |((-851533/156250000):ℝ)| < 1) 4)
    norm_num [Finset.sum_range_succ] at t
    norm_num
    constructor <;> linarith only [t])
  have e := energy_box (by norm_num) bl bu large small (by norm_num) (by norm_num)
  have p : 0 < log 2 := log_pos (by norm_num)
  unfold K
  constructor
  · apply le_of_mul_le_mul_right _ p
    linarith only [e.1, log_two_lt_d9]
  · apply le_of_mul_le_mul_right _ p
    linarith only [e.2, log_two_gt_d9]

theorem right_energy :
    (584899/5000000) ≤ K (S (27029/100000) (X (52029/200000)) 0) ∧ K (S (27029/100000) (X (52029/200000)) 0) ≤ (11697981/100000000) := by
  obtain ⟨k,k'⟩ := sharpK
  unfold S X
  rw [ite_eq_right (by linarith)]
  apply right_bound
  · apply (le_div_iff₀ (by linarith)).mpr
    linarith
  · apply (div_le_iff₀ (by linarith)).mpr
    linarith

def low : ℝ := 2601435/10000000
def bottom : ℝ := 270287/1000000

theorem fixed_slack :
    328/100000000 < budget mu rate - peak mu rate ∧
    budget mu rate - peak mu rate < 330/100000000 := by
  have h := right_energy
  unfold budget peak mu rate
  norm_num at h ⊢
  constructor <;> linarith

theorem left_sign : budget bottom low < peak bottom low := by
  have h := left_energy
  unfold budget peak bottom low
  norm_num at h ⊢
  linarith

theorem rect_data {m r : ℝ} (ml : bottom ≤ m) (mh : m ≤ mu)
    (rl : low ≤ r) (rh : r ≤ rate) :
    32785/100000 < X r ∧ X r < 328/1000 ∧
    244/1000 ≤ S m (X r) 0 ∧ S m (X r) 0 ≤ 246/1000 ∧
    S m (X r) 0 * (2*m+X r) = 2*m-X r := by
  unfold bottom at ml
  unfold mu at mh
  unfold low at rl
  unfold rate at rh
  obtain ⟨a,b⟩ := sharpK
  have l : 32785/100000 < X r := by unfold X; nlinarith
  have u : X r < 328/1000 := by unfold X; nlinarith
  have p : 0 < 2*m+X r := by linarith
  unfold S
  rw [ite_eq_right (by linarith)]
  simp only [sub_zero]
  exact ⟨l,u,(le_div_iff₀ p).mpr (by linarith), (div_le_iff₀ p).mpr (by linarith),
    div_mul_cancel₀ _ p.ne'⟩

theorem S_range {m x u : ℝ} (hm : m ≤ mu) (hx : 1/6 ≤ x) (hu : 0 ≤ u) :
    0 ≤ S m x u ∧ S m x u ≤ 53/100 := by
  unfold mu at hm
  unfold S
  split
  · norm_num
  · have p : 0 < 2*(m-u)+x := by linarith
    exact ⟨div_nonneg (by linarith) p.le,(div_le_iff₀ p).mpr (by linarith)⟩

theorem inverse_S {m x u : ℝ} (hx : 1/6 ≤ x) (h : 0 < S m x u) :
    2*(m-u)*(1-S m x u) = x*(1+S m x u) := by
  unfold S at *
  by_cases c : m - x/2 ≤ u
  · rw [ite_eq_left c] at h
    linarith
  · have p : 0 < 2*(m-u)+x := by linarith
    rw [ite_eq_right c]
    field_simp
    ring

/-- High cosines cost enough count even at the smallest base offset. -/
theorem small_offset {m x u s z : ℝ} (hm : m ≤ mu) (hx : 1/6 ≤ x)
    (lz : 244/1000 ≤ z) (us : s ≤ 53/100) (hs : 2*(m-u)*(1-s) = x*(1+s))
    (branch : 1/3 ≤ s ∨ x ≤ 27/100) :
    (s-z)/2 ≤ 3223/10000-x-u := by
  unfold mu at hm
  have p : 0 < 1-s := by linarith
  apply le_of_mul_le_mul_right _ p
  have a := mul_le_mul_of_nonneg_right lz p.le
  have b := mul_le_mul_of_nonneg_right hm p.le
  rcases le_total (1/3) s with h|h
  · have e := mul_le_mul_of_nonneg_left hx (show 0 ≤ 3*s-1 by linarith)
    linarith only [a,b,hs,e,sq_nonneg (s-42401/100000)]
  · rcases branch with g|g
    · have e := mul_le_mul_of_nonneg_left hx (show 0 ≤ 3*s-1 by linarith)
      linarith only [a,b,hs,e,sq_nonneg (s-42401/100000)]
    · have e := mul_le_mul_of_nonneg_left g (show 0 ≤ 1-3*s by linarith)
      linarith only [a,b,hs,e,sq_nonneg (s-26901/100000)]

theorem deficit {m r a x t : ℝ} {l : Bool}
    (ml : bottom ≤ m) (mh : m ≤ mu) (rl : low ≤ r) (rh : r ≤ rate)
    (ok : legal m l a x t) (more : S m (X r) 0 < S m x (save l a x t)) :
    (S m x (save l a x t) - S m (X r) 0)/2 ≤ r*(1-K0) - base l a x - t := by
  obtain ⟨xl,xh,zl,zh,ze⟩ := rect_data ml mh rl rh
  obtain ⟨⟨al,_,hx,_,ht,_⟩,_⟩ := ok
  let u := save l a x t
  let s := S m x u
  let z := S m (X r) 0
  change z < s at more
  change (s-z)/2 ≤ _
  change 244/1000 ≤ z at zl
  change z*(2*m+X r) = _ at ze
  have ut : t ≤ u := by cases l; exact le_rfl; exact le_max_left _ _
  have up := ht.trans ut
  have su : s ≤ 53/100 := (S_range mh hx up).2
  have e : 2*(m-u)*(1-s) = x*(1+s) := inverse_S hx (by change 0 < s; linarith)
  have ym : 270287/1000000 ≤ m := ml
  have yM : m ≤ 27029/100000 := mh
  have xlt : x < X r := by
    have p := mul_pos (sub_pos.mpr more) (show 0 < 2*m+X r by linarith)
    have q := mul_nonneg up (show 0 ≤ 1-s by linarith)
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1+s by linarith)
    linarith only [p,q,e,ze]
  have coarse : X r - x - u ≤ r*(1-K0) - base l a x - t ∨
      (x ≤ 27/100 ∧ 3223/10000 - x - u ≤ r*(1-K0) - base l a x - t) := by
    have ex : X r = 1/4 + r*(1-K0)/2 := rfl
    cases l
    · left
      change X r-x-u ≤ r*(1-K0)-(2*x-1/2)-t
      linarith
    · change _ ≤ r*(1-K0)-(x-a)-t ∨ (_ ∧ _ ≤ r*(1-K0)-(x-a)-t)
      rcases le_total (173/1000) a with ha|ha
      · left; linarith
      · right
        refine ⟨?_, by linarith⟩
        have g : x-4*a+1/2 ≤ u := le_max_right _ _
        by_contra! h
        have j := mul_le_mul_of_nonneg_right (show m-u ≤ 27029/100000-78/1000 by linarith)
          (show 0 ≤ 1-s by linarith)
        have k := mul_le_mul_of_nonneg_right h.le (show 0 ≤ 1+s by linarith)
        linarith only [e,j,k,zl,more]
  rcases coarse with big|⟨small,le⟩
  · apply le_trans _ big
    rcases le_total (1/3) s with h|h
    · exact (small_offset mh hx zl su e (.inl h)).trans (by linarith)
    · apply le_of_mul_le_mul_right _ (show 0 < 1+s by linarith)
      have j := mul_nonneg (show 0 ≤ 1-3*s by linarith) up
      have k := mul_nonneg (show 0 ≤ (X r+2*m)-(1+s)/2 by linarith) (sub_nonneg.mpr more.le)
      linarith only [j,k,e,ze]
  · exact (small_offset mh hx zl su e (.inr small)).trans le

theorem rectangle {m r : ℝ} (ml : bottom ≤ m) (mh : m ≤ mu) (rl : low ≤ r) (rh : r ≤ rate)
    (l : Bool) (a x t : ℝ) (ok : legal m l a x t) : cost m r l a x t ≤ peak m r := by
  obtain ⟨_,_,zl,zu,_⟩ := rect_data ml mh rl rh
  have hx := ok.1.2.2.1
  have ht := ok.1.2.2.2.2.1
  have h : t ≤ save l a x t := by cases l; exact le_rfl; exact le_max_left _ _
  obtain ⟨sl,su⟩ := S_range mh hx (ht.trans h)
  have p : 0 ≤ r := by unfold low at rl; linarith
  unfold cost peak count
  rcases le_or_gt (S m x (save l a x t)) (S m (X r) 0) with sm|sm
  · exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_left (K_mono sl sm (by linarith)) p)
  · have A := secant (by linarith) (by linarith) sm.le su (by linarith) p
      (by unfold rate at rh; linarith)
    have D := deficit ml mh rl rh ok sm
    linarith only [A,D,min_le_right r (base l a x+t+r*K0)]

theorem fixed : Target :=
  ⟨rectangle (by norm_num [bottom,mu]) le_rfl (by norm_num [low,rate]) le_rfl,
    by linarith [fixed_slack.1], full_eq⟩

theorem K_ceiling {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 53/100) : K s ≤ 56/100 := by
  have l : 84/100 ≤ v s := le_sqrt_of_sq_le (by nlinarith)
  have u := (v_range hs (by linarith)).2
  have b : 0 ≤ beta s := div_nonneg (by linarith) (by linarith)
  have c : beta s ≤ 1/10 := (div_le_iff₀ (by linarith : 0 < 2*v s)).mpr (by linarith)
  apply (entropy_mono b c (by norm_num)).trans
  have h := log_le_log (by norm_num : (0:ℝ)<(2^4)⁻¹) (by norm_num : ((2:ℝ)^4)⁻¹ ≤ 1/10)
  rw [log_inv,log_pow] at h
  norm_num at h
  unfold entropy
  apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
  linarith [log_two_gt_d9, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1+1/10)]

theorem higher_rate (q : ℝ) (h : rate < q) :
    full mu q < budget mu q ∧ ∀ (l : Bool) (a x t : ℝ), legal mu l a x t →
      cost mu q l a x t + (44/100)*(q-rate) < budget mu q := by
  constructor
  · unfold budget full
    unfold rate at h
    unfold mu
    linarith
  intro l a x t ok
  have cmp := (fixed.1 l a x t ok).trans_lt fixed.2.1
  have h' : t ≤ save l a x t := by cases l; exact le_rfl; exact le_max_left _ _
  obtain ⟨sl,su⟩ := S_range (le_refl mu) ok.1.2.2.1 (ok.1.2.2.2.2.1.trans h')
  have pay := mul_le_mul_of_nonneg_left (K_ceiling sl su) (sub_nonneg.mpr h.le)
  have cnt : count q (base l a x) t ≤ count rate (base l a x) t + (q-rate) := by
    unfold count
    rw [← min_add_add_right]
    apply le_min
    · linarith only [min_le_left q (base l a x+t+q*K0)]
    · linarith only [min_le_right q (base l a x+t+q*K0),
        mul_le_mul_of_nonneg_left coarseK.2 (sub_nonneg.mpr h.le),h]
  unfold cost budget at cmp ⊢
  linarith only [cnt,cmp,pay]

def defect (r : ℝ) : ℝ := budget (2*r-1/4) r - peak (2*r-1/4) r

theorem root_exists : ∃ r : ℝ, low < r ∧ r < rate ∧ crossing r := by
  have a : defect low < 0 := by
    unfold defect
    rw [show 2*low-1/4 = bottom by norm_num [low,bottom]]
    exact sub_neg.mpr left_sign
  have b : 0 < defect rate := by
    unfold defect
    rw [show 2*rate-1/4 = mu by norm_num [rate,mu]]
    exact sub_pos.mpr fixed.2.1
  let I := Set.Icc low rate
  let f := fun r : ℝ => (2*(2*r-1/4)-X r)/(2*(2*r-1/4)+X r)
  have bd : ∀ r ∈ I, bottom ≤ 2*r-1/4 ∧ 2*r-1/4 ≤ mu := by
    rintro r ⟨l,u⟩
    unfold low at l
    unfold rate at u
    unfold bottom mu
    constructor <;> linarith
  have agree : ∀ r ∈ I, S (2*r-1/4) (X r) 0 = f r := by
    intro r hr
    obtain ⟨l,u⟩ := bd r hr
    have h := (rect_data l u hr.1 hr.2).2.1
    unfold bottom at l
    unfold S f
    rw [ite_eq_right (by linarith),sub_zero]
  have cf : ContinuousOn f I := by
    unfold f
    apply ContinuousOn.div
    · unfold X; fun_prop
    · unfold X; fun_prop
    · intro r hr
      obtain ⟨l,u⟩ := bd r hr
      have h := (rect_data l u hr.1 hr.2).1
      unfold bottom at l
      linarith
  have cv : ContinuousOn (fun r => v (f r)) I :=
    (continuousOn_const.sub (cf.pow 2)).sqrt
  have cb : ContinuousOn (fun r => beta (f r)) I := by
    apply (continuousOn_const.sub cv).div (continuousOn_const.mul cv)
    intro r hr
    obtain ⟨l,u⟩ := bd r hr
    obtain ⟨_,_,sl,su,_⟩ := rect_data l u hr.1 hr.2
    rw [agree r hr] at sl su
    have vl := (v_range (by linarith : 0 ≤ f r) (by linarith)).1
    change 2 * v (f r) ≠ 0
    linarith
  have ck : ContinuousOn (fun r => K (f r)) I := by
    exact ((continuous_mul_log.comp_continuousOn (continuousOn_const.add cb)).sub
      (continuous_mul_log.comp_continuousOn cb)).div_const _
  have cd : ContinuousOn defect I := by
    have ch : ContinuousOn (fun r => budget (2*r-1/4) r - (r + r*K (f r))) I := by
      exact (show ContinuousOn (fun r => budget (2*r-1/4) r) I by unfold budget; fun_prop).sub
        (continuousOn_id.add (continuousOn_id.mul ck))
    apply ch.congr
    intro r hr
    unfold defect peak
    rw [agree r hr]
  obtain ⟨r,hr,eq⟩ := intermediate_value_Icc (show low ≤ rate by norm_num [low,rate]) cd ⟨a.le,b.le⟩
  obtain ⟨l,u⟩ := bd r hr
  unfold bottom at l
  unfold mu at u
  refine ⟨r,hr.1.lt_of_ne ?_,hr.2.lt_of_ne ?_,⟨by linarith,by linarith⟩,(sub_eq_zero.mp eq).symm⟩
  · intro h; rw [h] at a; linarith
  · intro h; rw [← h] at b; linarith

def band (x : ℝ) : Prop := 324/1000 ≤ x ∧ x ≤ 333/1000

theorem in_band {q : ℝ} (hw : win (2*q-1/4)) : band (X q) := by
  obtain ⟨l,u⟩ := hw
  obtain ⟨a,b⟩ := sharpK
  have lq : 25/100 ≤ q := by linarith
  have uq : q ≤ 275/1000 := by linarith
  unfold band X
  constructor <;> nlinarith

theorem win_cos {m x : ℝ} (w : win m) (h : band x) :
    2/10 ≤ S m x 0 ∧ S m x 0 ≤ 3/10 ∧ S m x 0 * (2*m+x) = 2*m-x := by
  obtain ⟨a,b⟩ := w
  obtain ⟨l,u⟩ := h
  have p : 0 < 2*m+x := by linarith
  unfold S
  rw [ite_eq_right (by linarith),sub_zero]
  exact ⟨(le_div_iff₀ p).mpr (by linarith), (div_le_iff₀ p).mpr (by linarith),
    div_mul_cancel₀ _ p.ne'⟩

def margin (m r x : ℝ) : ℝ := budget m r - (r + r*K (S m x 0))

theorem window_slope {m n x r : ℝ} (wm : win m) (wn : win n) (h : m < n)
    (bx : band x) (lr : 0 ≤ r) (ur : r ≤ 261/1000) :
    margin m r x < margin n r x := by
  obtain ⟨a,b,c⟩ := win_cos wm bx
  obtain ⟨d,e,f⟩ := win_cos wn bx
  have idn : (S n x 0 - S m x 0)*(2*n+x) = 2*(n-m)*(1-S m x 0) := by linarith
  have p : 0 < 2*n+x := by linarith [wn.1,bx.1]
  have j : S m x 0 ≤ S n x 0 := by
    apply le_of_mul_le_mul_right _ p
    linarith [mul_pos (sub_pos.mpr h) (show 0 < 1-S m x 0 by linarith)]
  have k : S n x 0 - S m x 0 < 2*(n-m) := by
    apply lt_of_mul_lt_mul_right _ p.le
    have t : 0 < 2*n+x-(1-S m x 0) := by linarith [wn.1,bx.1]
    linarith [mul_pos (sub_pos.mpr h) t]
  have u := secant a b j (by linarith) (by linarith) lr ur
  unfold margin budget
  linarith

theorem rate_slope {m q r x : ℝ} (w : win m) (b : band x) (h : q ≤ r) :
    margin m q x ≤ margin m r x := by
  obtain ⟨l,u,_⟩ := win_cos w b
  have k := K_ceiling (by linarith : 0 ≤ S m x 0) (by linarith)
  unfold margin budget
  linarith [mul_le_mul_of_nonneg_left k (sub_nonneg.mpr h)]

theorem moving_slope {m q r : ℝ} (w : win m) (bq : band (X q)) (br : band (X r))
    (p : 0 ≤ q) (h : q ≤ r) : margin m q (X q) ≤ margin m r (X r) := by
  obtain ⟨a,b,c⟩ := win_cos w bq
  obtain ⟨d,e,f⟩ := win_cos w br
  have x : X q ≤ X r := by
    unfold X
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ 1-K0 by linarith [coarseK.2])]
  have st : S m (X r) 0 ≤ S m (X q) 0 := by
    apply le_of_mul_le_mul_right _ (show 0 < 2*m+X r by linarith [w.1,br.1])
    linarith [mul_le_mul_of_nonneg_left x (show 0 ≤ S m (X q) 0 by linarith)]
  have k := mul_le_mul_of_nonneg_left (K_mono (by linarith) st (by linarith)) p
  apply le_trans _ (rate_slope w br h)
  unfold margin
  linarith

theorem crossing_unique {r q : ℝ} (l : low < r) (u : r < rate)
    (cr : crossing r) (cq : crossing q) : q = r := by
  have br := in_band cr.1
  have bq := in_band cq.1
  have er : margin (2*r-1/4) r (X r) = 0 := sub_eq_zero.mpr cr.2.symm
  have eq : margin (2*q-1/4) q (X q) = 0 := sub_eq_zero.mpr cq.2.symm
  have pr : 0 ≤ r := by unfold low at l; linarith
  have ur : r ≤ 261/1000 := by unfold rate at u; linarith
  have pq : 0 ≤ q := by linarith [cq.1.1]
  rcases lt_trichotomy q r with h|h|h
  · have s := window_slope cq.1 cr.1 (by linarith) br pr ur
    linarith [moving_slope cq.1 bq br pq h.le]
  · exact h
  · have s := window_slope cr.1 cq.1 (by linarith) br pr ur
    linarith [moving_slope cq.1 br bq pr h.le]

theorem primitive_cost {r m q : ℝ} (h : q ≤ r) :
    cost m q false (18/100) (X r) 0 = q + q*K (S m (X r) 0) := by
  have g : count q (base false (18/100) (X r)) 0 = q := by
    apply min_eq_left
    change q ≤ 2*X r-1/2+0+q*K0
    unfold X
    linarith [mul_le_mul_of_nonneg_left coarseK.2 (sub_nonneg.mpr h)]
  unfold cost
  rw [g]
  rfl

theorem obstruction : Obstruction := by
  obtain ⟨r,l,u,cr⟩ := root_exists
  have br := in_band cr.1
  have lr : 26/100 ≤ r := by unfold low at l; linarith
  have ur : r ≤ 261/1000 := by unfold rate at u; linarith
  have a : bottom ≤ 2*r-1/4 := by unfold bottom; unfold low at l; linarith
  have b : 2*r-1/4 ≤ mu := by unfold mu; unfold rate at u; linarith
  have E : margin (2*r-1/4) r (X r) = 0 := sub_eq_zero.mpr cr.2.symm
  have ok : ∀ m : ℝ, win m → legal m false (18/100) (X r) 0 :=
    fun m w => (simultaneous m r w lr (by linarith)).2.1
  have smaller : ∀ m q : ℝ, win m → m < 2*r-1/4 → q ≤ r →
      budget m q < cost m q false (18/100) (X r) 0 := by
    intro m q w h hq
    have d := (rate_slope w br hq).trans_lt (window_slope w cr.1 h br (by linarith) ur)
    rw [E] at d
    rw [primitive_cost hq]
    exact sub_neg.mp d
  refine ⟨r,l,u,cr,⟨?_,?_⟩,?_,?_,fun _ cq => crossing_unique l u cr cq⟩
  · unfold full budget; linarith
  · intro flag aa x t h
    exact (rectangle a b l.le u.le flag aa x t h).trans cr.2.le
  · intro m w
    refine ⟨ok m w, fun h => smaller m r w h le_rfl, ?_⟩
    unfold full budget
    intro h; linarith
  · intro m q w good
    have g := good.1
    unfold full budget at g
    have k : q ≤ r → 2*r-1/4 ≤ m := by
      intro h
      by_contra! hh
      exact (smaller m q w hh h).not_ge (good.2 _ _ _ _ (ok m w))
    constructor
    · by_contra! h
      linarith [k h.le]
    · intro h
      linarith [k h.le]


def off (m r : ℝ) : Set ℝ :=
  { y | ∃ a x t : ℝ, legal m false a x t ∧ y = cost m r false a x t }

theorem off_maximum {m r : ℝ} (ml : bottom ≤ m) (mh : m ≤ mu) (rl : low ≤ r) (rh : r ≤ rate) :
    IsGreatest (off m r) (peak m r) ∧
    ∀ a : ℝ, 18/100 ≤ a → a ≤ 1/4 → legal m false a (X r) 0 ∧
      cost m r false a (X r) 0 = peak m r := by
  have w : win m := by
    unfold bottom at ml
    unfold mu at mh
    exact ⟨by linarith,by linarith⟩
  obtain ⟨g,h,_,_⟩ := simultaneous m r w (by unfold low at rl; linarith)
    (by unfold rate at rh; linarith)
  have family : ∀ a : ℝ, 18/100 ≤ a → a ≤ 1/4 → legal m false a (X r) 0 ∧
      cost m r false a (X r) 0 = peak m r := by
    intro a ha hb
    refine ⟨⟨⟨by linarith,hb,h.1.2.2⟩,?_⟩,?_⟩
    · change 1/2-a ≤ X r
      linarith
    · exact primitive_cost (m := m) (le_refl r)
  obtain ⟨ok,e⟩ := family (18/100) le_rfl (by norm_num)
  refine ⟨⟨⟨18/100,X r,0,ok,e.symm⟩,?_⟩,family⟩
  rintro _ ⟨a,x,t,H,rfl⟩
  exact rectangle ml mh rl rh false a x t H

/-- Retain only cells at or above the second minimum, even on the line. -/
def reduced (m r : ℝ) : Prop :=
  full m r ≤ budget m r ∧ ∀ (l : Bool) (a x t : ℝ), legal m l a x t →
    1/2-a ≤ x → cost m r l a x t ≤ budget m r

theorem deletion :
    ∃ r : ℝ, low < r ∧ r < rate ∧ crossing r ∧ reduced (2*r-1/4) r ∧
      ∀ m q : ℝ, win m → reduced m q → r ≤ q ∧ (q = r → m = 2*r-1/4) := by
  obtain ⟨r,l,u,c,f,_,_,_⟩ := obstruction
  refine ⟨r,l,u,c,⟨f.1,fun flag a x t h _ => f.2 flag a x t h⟩,?_⟩
  intro m q w good
  have g := good.1
  unfold full budget at g
  have lr : 26/100 ≤ r := by linarith
  have ur : r ≤ 261/1000 := by unfold rate at u; linarith
  have k : q ≤ r → 2*r-1/4 ≤ m := by
    intro h
    by_contra! hh
    obtain ⟨above,ok,_⟩ := simultaneous m r w lr (by linarith)
    have e := good.2 false _ _ _ ok above.le
    rw [primitive_cost h] at e
    have br := in_band c.1
    have s := (rate_slope w br h).trans_lt (window_slope w c.1 hh br (by linarith) ur)
    have z : margin (2*r-1/4) r (X r) = 0 := sub_eq_zero.mpr c.2.symm
    exact (s.trans_eq z).not_ge (sub_nonneg.mpr e)
  constructor
  · by_contra! h
    linarith [k h.le]
  · intro h
    linarith [k h.le]

end R09
