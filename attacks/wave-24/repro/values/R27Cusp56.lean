import R27

noncomputable section
namespace Cusp56
open Set

/-- Only pointwise second derivatives on the containing interval are needed. -/
structure Arc (g : ℝ → ℝ) (lo hi k K : ℝ) : Prop where
  cert : ∃ v a : ℝ → ℝ, ∀ t ∈ Icc lo hi,
    HasDerivAt g (v t) t ∧ HasDerivAt v (a t) t ∧ k ≤ |a t| ∧ |a t| ≤ K

def tri (p q r x y z : ℝ) : ℝ := (q-p)*(z-y) - (r-q)*(y-x)

set_option maxHeartbeats 900000 in
theorem curvature {g : ℝ → ℝ} {lo hi k K p q r : ℝ} (arc : Arc g lo hi k K)
    (hp : lo ≤ p) (hpq : p < q) (hqr : q < r) (hr : r ≤ hi) :
    ∃ a : ℝ, k ≤ |a| ∧ |a| ≤ K ∧
      tri p q r (g p) (g q) (g r) = (r-p) * ((q-p)*(r-q)*a/2) := by
  obtain ⟨v,w,hw⟩ := arc.cert
  have h1 := sub_pos.mpr hpq
  have h2 := sub_pos.mpr hqr
  have h3 := sub_pos.mpr (hpq.trans hqr)
  let s := (g q-g p)/(q-p)
  let b := tri p q r (g p) (g q) (g r) / ((q-p)*(r-q)*(r-p))
  let h := fun t => g t - g p - s*(t-p) - b*((t-p)*(t-q))
  let d := fun t => v t - s - b*((t-q)+(t-p))
  have dh : ∀ t ∈ Icc lo hi, HasDerivAt h (d t) t := by
    intro t ht
    have dt := hasDerivAt_id' t
    simpa only [h,d,one_mul,mul_one] using!
      ((((hw t ht).1.sub_const (g p)).sub ((dt.sub_const p).const_mul s)).sub
        (((dt.sub_const p).mul (dt.sub_const q)).const_mul b))
  have dd : ∀ t ∈ Icc lo hi, HasDerivAt d (w t - b*(1+1)) t := by
    intro t ht
    have dt := hasDerivAt_id' t
    exact (((hw t ht).2.1.sub_const s).sub (((dt.sub_const q).add (dt.sub_const p)).const_mul b))
  have hp0 : h p = 0 := by simp [h]
  have hq0 : h q = 0 := by simp [h,s,div_mul_cancel₀ _ h1.ne']
  have hr0 : h r = 0 := by
    dsimp [h,s,b,tri]
    field_simp
    ring
  have R : ∀ i j, lo ≤ i → i < j → j ≤ hi → h i = 0 → h j = 0 →
      ∃ x ∈ Ioo i j, d x = 0 := by
    intro i j li ij jh ei ej
    exact exists_hasDerivAt_eq_zero ij
      (fun t ht => (dh t ⟨li.trans ht.1,ht.2.trans jh⟩).continuousAt.continuousWithinAt)
      (ei.trans ej.symm) (fun t ht => dh t ⟨li.trans ht.1.le,ht.2.le.trans jh⟩)
  obtain ⟨u,hu,eu⟩ := R p q hp hpq (hqr.le.trans hr) hp0 hq0
  obtain ⟨z,hz,ez⟩ := R q r (hp.trans hpq.le) hqr hr hq0 hr0
  have sub : Icc u z ⊆ Icc lo hi :=
    Icc_subset_Icc (hp.trans hu.1.le) (hz.2.le.trans hr)
  obtain ⟨t,ht,et⟩ := exists_hasDerivAt_eq_zero (f' := fun t => w t - b*(1+1))
    (hu.2.trans hz.1) (fun t h' => (dd t (sub h')).continuousAt.continuousWithinAt)
    (eu.trans ez.symm) (fun t h' => dd t (sub (Ioo_subset_Icc_self h')))
  refine ⟨w t,(hw t (sub (Ioo_subset_Icc_self ht))).2.2.1,
    (hw t (sub (Ioo_subset_Icc_self ht))).2.2.2,?_⟩
  rw [sub_eq_zero.mp et]
  dsimp [b]
  field_simp
  ring

/-- A fixed translated rectangular grid. The offset need not be rational. -/
def Mesh (D u x : ℝ) : Prop := ∃ i : ℤ, D*(x-u) = i

theorem Mesh.diff {D u x y : ℝ} (hx : Mesh D u x) (hy : Mesh D u y) :
    ∃ i : ℤ, D*(x-y) = i := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨i-j, by rw [Int.cast_sub,← hi,← hj]; ring⟩

theorem quantum {d x : ℝ} (hd : 0 < d) (h : ∃ i : ℤ, d*x = i) (hn : x ≠ 0) :
    1/d ≤ |x| := by
  obtain ⟨i,hi⟩ := h
  have hne : i ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hi
    exact mul_ne_zero hd.ne' hn hi
  rw [div_le_iff₀ hd,mul_comm,← abs_of_pos hd,← abs_mul,hi]
  exact_mod_cast Int.one_le_abs hne

theorem Mesh.det {D u v p q r x y z : ℝ} (hp : Mesh D u p) (hq : Mesh D u q)
    (hr : Mesh D u r) (hx : Mesh D v x) (hy : Mesh D v y) (hz : Mesh D v z) :
    ∃ i : ℤ, D^2 * tri p q r x y z = i := by
  obtain ⟨a,ha⟩ := hq.diff hp
  obtain ⟨b,hb⟩ := hr.diff hq
  obtain ⟨c,hc⟩ := hy.diff hx
  obtain ⟨d,hd⟩ := hz.diff hy
  exact ⟨a*d-b*c, by push_cast; rw [← ha,← hb,← hc,← hd]; unfold tri; ring⟩

structure Budget (D L e k K : ℝ) : Prop where
  d : 0 < D
  l : 0 < L
  ep : 0 ≤ e
  kp : 0 ≤ k
  big : 0 ≤ K
  tight : 2*e < 1/D
  low : 2*e < (1/D)*(1/D)*k/2
  high : L*(L*L*K/2+2*e) < 1/D^2

structure Near (g : ℝ → ℝ) (lo hi D u v e p x : ℝ) : Prop where
  zone : p ∈ Icc lo hi
  row : Mesh D u p
  col : Mesh D v x
  err : |x - g p| ≤ e

variable {D L e k K lo hi u v p q r x y z : ℝ} {g : ℝ → ℝ}

theorem sameRow (B : Budget D L e k K) (a : Near g lo hi D u v e p x)
    (b : Near g lo hi D u v e p y) : x = y := by
  by_contra h
  have hq := quantum B.d (a.col.diff b.col) (sub_ne_zero.mpr h)
  have he := abs_sub_le x (g p) y
  rw [abs_sub_comm (g p) y] at he
  linarith [B.tight,a.err,b.err]

theorem deltaTri (a : Near g lo hi D u v e p x) (b : Near g lo hi D u v e q y)
    (c : Near g lo hi D u v e r z) (h : p < q) (j : q < r) :
    |tri p q r x y z - tri p q r (g p) (g q) (g r)| ≤ (r-p)*(2*e) := by
  have he : tri p q r x y z - tri p q r (g p) (g q) (g r) =
      (q-p)*((z-g r)-(y-g q)) - (r-q)*((y-g q)-(x-g p)) := by unfold tri; ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (sub_pos.mpr h),abs_of_pos (sub_pos.mpr j)]
  have hz := (abs_sub (z-g r) (y-g q)).trans (add_le_add c.err b.err)
  have hy := (abs_sub (y-g q) (x-g p)).trans (add_le_add b.err a.err)
  exact (add_le_add (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr h.le))
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr j.le))).trans_eq (by ring)

theorem noThree (B : Budget D L e k K) (A : Arc g lo hi k K)
    (a : Near g lo hi D u v e p x) (b : Near g lo hi D u v e q y)
    (c : Near g lo hi D u v e r z) (h : p < q) (j : q < r) (span : r-p ≤ L) : False := by
  have hp := sub_pos.mpr h
  have hq := sub_pos.mpr j
  have hr := sub_pos.mpr (h.trans j)
  have hD := B.d
  have he := B.ep
  obtain ⟨s,sm,sM,ht⟩ := curvature A a.zone.1 h j c.zone.2
  have hdist := deltaTri a b c h j
  have H : |tri p q r (g p) (g q) (g r)| = (r-p)*((q-p)*(r-q)*|s|/2) := by
    rw [ht,abs_mul,abs_div,abs_mul,abs_of_pos hr,abs_of_pos (mul_pos hp hq),
      abs_of_pos (by norm_num : (0:ℝ)<2)]
  have aa : 1/D ≤ q-p := by
    simpa only [abs_of_pos hp] using quantum hD (b.row.diff a.row) hp.ne'
  have bb : 1/D ≤ r-q := by
    simpa only [abs_of_pos hq] using quantum hD (c.row.diff b.row) hq.ne'
  have hn : tri p q r x y z ≠ 0 := by
    intro h0
    rw [h0,zero_sub,abs_neg,H] at hdist
    have hl : (1/D)*(1/D)*k/2 ≤ (q-p)*(r-q)*|s|/2 := by
      have := B.kp
      gcongr
    exact (B.low.trans_le (hl.trans (le_of_mul_le_mul_left hdist hr))).false
  have hl : (q-p)*(r-q)*|s|/2 ≤ L*L*K/2 := by
    have aL : q-p ≤ L := by linarith
    have bL : r-q ≤ L := by linarith
    have := B.l
    gcongr
  have up : |tri p q r x y z| ≤ L*(L*L*K/2+2*e) := by
    have hh := abs_sub_abs_le_abs_sub (tri p q r x y z) (tri p q r (g p) (g q) (g r))
    rw [H] at hh
    refine le_trans (b := (r-p)*((q-p)*(r-q)*|s|/2 + 2*e)) (by linarith) ?_
    have := B.l
    gcongr
  exact (B.high.trans_le ((quantum (sq_pos_of_pos hD)
    (a.row.det b.row c.row a.col b.col c.col) hn).trans up)).false

variable {α ι : Type}

theorem atMostTwo (B : Budget D L e k K) (A : Arc g lo hi k K)
    (S : Finset α) (Y X : α → ℝ) (H : ∀ a ∈ S, Near g lo hi D u v e (Y a) (X a))
    (sep : ∀ a ∈ S, ∀ b ∈ S, Y a = Y b → X a = X b → a = b)
    (small : ∀ a ∈ S, ∀ b ∈ S, Y b - Y a ≤ L) : S.card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := Finset.two_lt_card.mp h
  have diff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Y i ≠ Y j := by
    intro i hi j hj hij he
    apply hij
    apply sep i hi j hj he
    have hj' := H j hj
    rw [← he] at hj'
    exact sameRow B (H i hi) hj'
  have bad : ∀ i ∈ S, ∀ j ∈ S, ∀ m ∈ S, Y i < Y j → Y j < Y m → False :=
    fun i hi j hj m hm h1 h2 =>
      noThree B A (H i hi) (H j hj) (H m hm) h1 h2 (small i hi m hm)
  rcases (diff a ha b hb ab).lt_or_gt with h1|h1
  · rcases (diff b hb c hc bc).lt_or_gt with h2|h2
    · exact bad a ha b hb c hc h1 h2
    rcases (diff a ha c hc ac).lt_or_gt with h3|h3
    · exact bad a ha c hc b hb h3 h2
    exact bad c hc a ha b hb h3 h1
  rcases (diff a ha c hc ac).lt_or_gt with h2|h2
  · exact bad b hb a ha c hc h1 h2
  rcases (diff b hb c hc bc).lt_or_gt with h3|h3
  · exact bad b hb c hc a ha h3 h2
  exact bad c hc b hb a ha h3 h1

/-- One witness is chosen for each level. Labels allow different translates,
functions and intervals. A point on the very last endpoint gets its own cell. -/
theorem count (B : Budget D L e k K) (n : ℕ) (I : Finset ι)
    (G : ι → ℝ → ℝ) (left right U V : ι → ℝ)
    (A : ∀ i ∈ I, Arc (G i) (left i) (right i) k K)
    (T : Finset α) (F : ℝ → ℝ → α)
    (H : ∀ a ∈ T, ∃ i ∈ I, ∃ p x, 0 ≤ p ∧ p ≤ (n:ℝ)*L ∧
      Near (G i) (left i) (right i) D (U i) (V i) e p x ∧ F p x = a) :
    T.card ≤ 2 * (I.card * (n+1)) := by
  classical
  have HH : ∀ a : T, ∃ i p x, i ∈ I ∧ 0 ≤ p ∧ p ≤ (n:ℝ)*L ∧
      Near (G i) (left i) (right i) D (U i) (V i) e p x ∧ F p x = a := by
    intro a
    obtain ⟨i,hi,p,x,h⟩ := H a a.property
    exact ⟨i,p,x,hi,h⟩
  choose label Y X good using HH
  let cell (a : T) := (label a, ⌊Y a / L⌋₊)
  let cells := I ×ˢ Finset.range (n+1)
  have Lp := B.l
  have mem : ∀ a ∈ T.attach, cell a ∈ cells := by
    intro a _
    refine Finset.mem_product.mpr ⟨(good a).1,Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    change ⌊Y a / L⌋₊ ≤ n
    exact_mod_cast (Nat.floor_le (div_nonneg (good a).2.1 Lp.le)).trans
      ((div_le_iff₀ Lp).mpr (good a).2.2.1)
  rw [← Finset.card_attach,← Finset.card_range (n+1),← Finset.card_product]
  apply Finset.card_le_mul_card_image_of_maps_to mem
  rintro ⟨i,m⟩ hm
  have info : ∀ a ∈ T.attach.filter (fun a => cell a = (i,m)),
      label a = i ∧ ⌊Y a / L⌋₊ = m := by
    intro a ha
    exact Prod.mk.inj (Finset.mem_filter.mp ha).2
  apply atMostTwo (u := U i) (v := V i) B (A i (Finset.mem_product.mp hm).1) _ Y X
  · intro a ha
    rw [← (info a ha).1]
    exact (good a).2.2.2.1
  · intro a _ b _ hy hx
    apply Subtype.ext
    rw [← (good a).2.2.2.2,← (good b).2.2.2.2,hy,hx]
  intro a ha b hb
  have H1 := Nat.floor_le (div_nonneg (good a).2.1 Lp.le)
  have H2 := Nat.lt_floor_add_one (Y b/L)
  rw [(info a ha).2,le_div_iff₀ Lp] at H1
  rw [(info b hb).2,div_lt_iff₀ Lp] at H2
  linarith

variable {M C : ℝ}

set_option maxHeartbeats 700000 in
theorem powerBudget (hD : 1 ≤ D) (hC : 1 ≤ C) (hM : 4*C*D ≤ M)
    (he : 0 ≤ e) (he' : e ≤ C/M^52)
    (hk : 1/(C*M^33) ≤ k) (hK : 0 ≤ K) (hK' : K ≤ C/M^28) :
    Budget D (M^8) e k K := by
  have d : 0 < D := by linarith
  have c : 0 < C := by linarith
  have m : 1 ≤ M := by nlinarith [mul_le_mul_of_nonneg_right hC d.le]
  have mp : 0 < M := by linarith
  have m2 := pow_le_pow_left₀ (by positivity) hM 2
  have sq : 16*C^2*D^2 ≤ M^2 := by convert m2 using 1; ring
  have sq' : 16*C*D^2 ≤ M^2 := by
    exact le_trans (by gcongr; nlinarith) sq
  have tight : 2*(C/M^52) < 1/D := by
    field_simp
    exact lt_of_lt_of_le (by nlinarith : 2*C*D < M) (le_self_pow₀ m (by decide))
  have lo : 2*(C/M^52) < (1/D)*(1/D)*(1/(C*M^33))/2 := by
    field_simp
    nlinarith only [sq,pow_le_pow_right₀ m (show 2 ≤ (19:ℕ) by decide),
      show 0 < C^2*D^2 by positivity]
  have main : M^8*(M^8*M^8*(C/M^28)/2) ≤ (1/D^2)/2 := by
    field_simp
    nlinarith only [sq',pow_le_pow_right₀ m (show 2 ≤ (4:ℕ) by decide),
      show 0 < C*D^2 by positivity]
  have err : M^8*(2*(C/M^52)) < (1/D^2)/2 := by
    field_simp
    nlinarith only [sq',pow_le_pow_right₀ m (show 2 ≤ (44:ℕ) by decide),
      show 0 < C*D^2 by positivity]
  refine ⟨d,by positivity,he,le_trans (by positivity) hk,hK,
    lt_of_le_of_lt (by gcongr) tight,lt_of_le_of_lt (by gcongr) (lo.trans_le ?_),?_⟩
  · gcongr
  · refine lt_of_le_of_lt (b := M^8*(M^8*M^8*(C/M^28)/2+2*(C/M^52))) (by gcongr) ?_
    rw [mul_add]
    linarith only [main,err]

theorem window (hD : 1 ≤ D) (hC : 1 ≤ C) (hM : 4*C*D ≤ M) :
    Budget D (M^8) (C/M^63) (1/(C*M^33)) (C/M^31) := by
  have d : 0 < D := by linarith
  have c : 0 < C := by linarith
  have m : 1 ≤ M := by nlinarith [mul_le_mul_of_nonneg_right hC d.le]
  apply powerBudget hD hC hM (by positivity) _ le_rfl (by positivity)
  · gcongr
    norm_num
  · gcongr
    norm_num

def height (p : ℝ) := p * Real.sqrt p

theorem height_sq (hp : 0 ≤ p) : height p ^2 = p^3 := by
  unfold height
  rw [mul_pow,Real.sq_sqrt hp]
  ring

theorem scaledDistance {h : ℝ} (hh : 0 < h) (a : ℂ) (x : ℝ) :
    |x - h*a.re| ≤ h*‖((x/h : ℝ) : ℂ)-a‖ := by
  have E := mul_le_mul_of_nonneg_left
    (Complex.abs_re_le_norm (((x/h : ℝ) : ℂ)-a)) hh.le
  rw [Complex.sub_re,Complex.ofReal_re,← abs_of_pos hh,← abs_mul] at E
  rw [abs_of_pos hh] at E
  convert E using 2
  field_simp


set_option maxHeartbeats 600000 in
theorem twoSheets {a b : ℂ} {w : ℝ} (hm : 0 < M) (hc : 0 < C)
    (hp : 0 < p) (large : M^190 ≤ p^3) (small : |w| ≤ M^64)
    (factor : p^6 * ‖((x/height p : ℝ) : ℂ)-a‖ * ‖((x/height p : ℝ) : ℂ)-b‖ ≤
       C^2*|w|) :
    |x-height p*a.re| ≤ C/M^63 ∨ |x-height p*b.re| ≤ C/M^63 := by
  have hh : 0 < height p := by unfold height; positivity
  have upper : p^3 * (|x-height p*a.re| * |x-height p*b.re|) ≤ C^2*M^64 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (scaledDistance hh a x) (scaledDistance hh b x) (abs_nonneg _)
        (by positivity)) (by positivity)) ?_
    refine le_trans (le_of_eq ?_) (factor.trans (mul_le_mul_of_nonneg_left small (sq_nonneg C)))
    have eq := height_sq hp.le
    rw [show p^6 = p^3 * height p^2 by rw [eq]; ring]
    ring
  by_contra! h
  have lower : M^190 * (C/M^63 * (C/M^63)) <
      p^3 * (|x-height p*a.re| * |x-height p*b.re|) := by
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos large
      (mul_lt_mul_of_pos_left h.2 (by positivity) |>.trans
       (mul_lt_mul_of_pos_right h.1 (by exact lt_trans (by positivity) h.2)))
      (by positivity) (by positivity)
  have E : M^190 * (C/M^63 * (C/M^63)) = C^2*M^64 := by field_simp
  rw [E] at lower
  exact (not_lt_of_ge upper) lower

theorem cuspCount {m : ℕ} (hD : 1 ≤ D) (hC : 1 ≤ C) (hm : 4*C*D ≤ (m:ℝ))
    (roots : Bool → ℝ → ℂ) (A : ∀ i, Arc (fun t => height t*(roots i t).re)
      lo hi (1/(C*(m:ℝ)^33)) (C/(m:ℝ)^31))
    (T : Finset ℝ) (F : ℝ → ℝ → ℝ)
    (H : ∀ w ∈ T, ∃ p x, p ∈ Icc lo hi ∧ 0 < p ∧ (m:ℝ)^190 ≤ p^3 ∧ p ≤ (m:ℝ)^65 ∧
      Mesh D u p ∧ Mesh D v x ∧ F p x = w ∧ |w| ≤ (m:ℝ)^64 ∧
      p^6 * ‖((x/height p : ℝ) : ℂ)-roots false p‖ *
      ‖((x/height p : ℝ) : ℂ)-roots true p‖ ≤ C^2*|w|) :
    T.card ≤ 4 * (m^57+1) := by
  have c : 0 < C := by linarith
  have d : 0 < D := by linarith
  have mp : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm
  have R := count (window hD hC hm) (m^57) Finset.univ
    (fun i t => height t*(roots i t).re) (fun _ => lo) (fun _ => hi)
    (fun _ => u) (fun _ => v) (fun i _ => A i) T F
  rw [Finset.card_univ,Fintype.card_bool] at R
  refine (R ?_).trans_eq (by ring)
  intro w hw
  obtain ⟨p,x,zone,hp,h1,h2,row,col,eq,small,factor⟩ := H w hw
  have span : p ≤ ((m^57 : ℕ):ℝ)*(m:ℝ)^8 := by push_cast; convert h2 using 1; ring
  rcases twoSheets mp c hp h1 small factor with h|h
  · exact ⟨false,Finset.mem_univ _,p,x,hp.le,span,⟨zone,row,col,h⟩,eq⟩
  · exact ⟨true,Finset.mem_univ _,p,x,hp.le,span,⟨zone,row,col,h⟩,eq⟩

theorem heightArc (hm : 1 ≤ M) :
    Arc height (M^56) (M^65) (1/(2*M^33)) (1/M^28) := by
  have mp : 0 < M := by linarith
  refine ⟨fun t => 3/2 * Real.sqrt t,fun t => 3/(4*Real.sqrt t),?_⟩
  intro t ht
  have tp : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have sp := Real.sqrt_pos.mpr tp
  have h := Real.hasDerivAt_sqrt tp.ne'
  have h1 : M^28 ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by
    convert ht.1 using 1; ring)
  have h2 : Real.sqrt t ≤ M^33 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,ht.2.trans (by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hm (by decide))⟩
  refine ⟨?_,?_,?_,?_⟩
  · have der := (hasDerivAt_id' t).mul h
    have eq : 1 * Real.sqrt t + t*(1/(2*Real.sqrt t)) = 3/2*Real.sqrt t := by
      field_simp
      nlinarith [Real.sq_sqrt tp.le]
    rw [eq] at der
    exact der
  · convert h.const_mul (3/2:ℝ) using 1
    ring
  · rw [abs_of_pos (by positivity)]
    field_simp
    linarith
  · rw [abs_of_pos (by positivity)]
    field_simp
    linarith

def value (p x : ℝ) := (x^2-p^3)^2+p

theorem closeHeight (mp : 0 < M) (hp : 0 < p) (hx : 0 ≤ x) (hv : value p x ≤ M^64)
    {b : ℝ} (hb : 0 < b) (hb' : M^32 ≤ b * height p) : |x-height p| ≤ b := by
  have h : |x^2-p^3| ≤ M^32 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
    unfold value at hv
    rw [← pow_mul]
    exact le_trans (by linarith : (x^2-p^3)^2 ≤ M^64) le_rfl
  have ht : 0 < height p := by unfold height; positivity
  apply le_of_mul_le_mul_right _ (show 0 < x+height p by positivity)
  calc
    |x-height p| *(x+height p) = |(x-height p)*(x+height p)| := by
      rw [abs_mul,abs_of_pos (show 0 < x+height p by positivity)]
    _ = |x^2-p^3| := by rw [mul_comm,← sq_sub_sq, height_sq hp.le]
    _ ≤ _ := h.trans (hb'.trans (by nlinarith))

theorem highCount {m : ℕ} (hm : 8 ≤ (m:ℝ)) (S : Finset ℝ)
    (H : ∀ a ∈ S, ∃ p x : ℤ, (m:ℝ)^56 ≤ p ∧ 0 ≤ x ∧ value p x = a ∧ a ≤ (m:ℝ)^64) :
    S.card ≤ 2*(m^56+1) := by
  have mp : 0 < (m:ℝ) := by linarith
  have m1 : 1 ≤ (m:ℝ) := by linarith
  have B : Budget 1 ((m:ℝ)^8) (1/(m:ℝ)^52) (1/(2*(m:ℝ)^33)) (1/(m:ℝ)^28) :=
    powerBudget (D := 1) (C := 2) le_rfl (by norm_num) (by linarith)
      (by positivity) (by gcongr; norm_num) le_rfl (by positivity) (by gcongr; norm_num)
  have R := count B (m^56) ({()} : Finset Unit) (fun _ => height)
    (fun _ => (m:ℝ)^56) (fun _ => (m:ℝ)^65) (fun _ => 0) (fun _ => 0)
    (fun _ _ => heightArc m1) S value
  rw [Finset.card_singleton,one_mul] at R
  apply R
  intro a ha
  obtain ⟨p,x,hp,hx,rfl,hv⟩ := H a ha
  have pp : 0 < (p:ℝ) := lt_of_lt_of_le (by positivity) hp
  have ub : (p:ℝ) ≤ (m:ℝ)^64 := by unfold value at hv; nlinarith [sq_nonneg ((x:ℝ)^2-p^3)]
  have lower : (m:ℝ)^84 ≤ height p := by
    rw [← sq_le_sq₀ (by positivity) (by unfold height; positivity),height_sq pp.le]
    convert pow_le_pow_left₀ (by positivity) hp 3 using 1
    ring
  refine ⟨(),by simp,p,x,pp.le,?_,⟨⟨hp,ub.trans (pow_le_pow_right₀ m1 (by decide))⟩,
    ⟨p,by simp⟩,⟨x,by simp⟩,closeHeight mp pp (by exact_mod_cast hx) hv (by positivity) ?_⟩,rfl⟩
  · push_cast
    convert ub using 1
    ring
  · field_simp
    exact lower

theorem middleNear (hm : 8 ≤ M) (hp : M^23 ≤ p) (hx : 0 ≤ x) (hv : value p x ≤ M^64) :
    |x-height p| ≤ 1/4 := by
  have mp : 0 < M := by linarith
  have m1 : 1 ≤ M := by linarith
  have pp : 0 < p := lt_of_lt_of_le (by positivity) hp
  apply closeHeight mp pp hx hv (by norm_num)
  have hl : M^33 ≤ height p := by
    rw [← sq_le_sq₀ (by positivity) (by unfold height; positivity),height_sq pp.le]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hp 3)
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ m1 (by decide)
  nlinarith [show 0 < M^32 by positivity, mul_le_mul_of_nonneg_right hm (show 0 ≤ M^32 by positivity)]

theorem middleCount {m : ℕ} (hm : 8 ≤ (m:ℝ)) (S : Finset ℝ)
    (H : ∀ a ∈ S, ∃ p x : ℤ, (m:ℝ)^23 ≤ p ∧ (p:ℝ) < (m:ℝ)^56 ∧
      0 ≤ x ∧ value p x = a ∧ a ≤ (m:ℝ)^64) :
    S.card ≤ m^56 := by
  have hn : ∀ a : S, ∃ p x : ℤ, (m:ℝ)^23 ≤ p ∧ (p:ℝ) < (m:ℝ)^56 ∧
      0 ≤ x ∧ value p x = a ∧ (a:ℝ) ≤ (m:ℝ)^64 := fun a => H a a.property
  choose p x h using hn
  have mp : 0 < (m:ℝ) := by linarith
  have pp : ∀ a, 0 ≤ p a := by
    intro a
    exact_mod_cast (show (0:ℝ) ≤ p a from le_trans (by positivity) (h a).1)
  have he : ∀ a, |(x a:ℝ)-height (p a)| ≤ 1/4 := by
    intro a
    obtain ⟨h1,_,h2,h3,h4⟩ := h a
    exact middleNear hm h1 (by exact_mod_cast h2) (h3.trans_le h4)
  rw [← Finset.card_attach,← Finset.card_range (m^56)]
  apply Finset.card_le_card_of_injOn (fun a : S => (p a).toNat)
  · intro a _
    apply Finset.mem_range.mpr
    change (p a).toNat < m^56
    have l : p a < (m:ℤ)^56 := by exact_mod_cast (h a).2.1
    have := pp a
    have cast : ((m^56:ℕ):ℤ) = (m:ℤ)^56 := by push_cast; rfl
    omega
  intro a _ b _ eab
  have eq : p a = p b := by
    change (p a).toNat = (p b).toNat at eab
    have := pp a
    have := pp b
    omega
  have ex : (x a:ℝ) = x b := by
    by_contra ne
    have q := quantum (by norm_num : (0:ℝ)<1)
      (x := (x a:ℝ)-x b) ⟨x a-x b,by push_cast; ring⟩ (sub_ne_zero.mpr ne)
    have ha := he a
    rw [eq] at ha
    have e := abs_sub_le (x a:ℝ) (height (p b)) (x b)
    rw [abs_sub_comm (height (p b))] at e
    linarith [he b]
  apply Subtype.ext
  rw [← (h a).2.2.2.1,← (h b).2.2.2.1,eq,ex]

theorem smallBox (hm : 8 ≤ M) (hp : p < M^23) (hv : value p x ≤ M^64) :
    |p| ≤ M^23 ∧ |x^2-p^3| ≤ 2*M^32 := by
  have mp : 0 < M := by linarith
  have m1 : 1 ≤ M := by linarith
  unfold value at hv
  have lower : -p ≤ M^23 := by
    by_contra! hu
    have pp : 1 ≤ -p := (one_le_pow₀ m1).trans hu.le
    have lt : M^138 < (-p)^6 := by
      convert pow_lt_pow_left₀ hu (by positivity) (show (6:ℕ) ≠ 0 by decide) using 1
      ring
    have a : 2*M^64 ≤ M^138 := by
      calc
        _ ≤ M*M^64 := by gcongr; linarith
        _ = M^65 := by ring
        _ ≤ _ := pow_le_pow_right₀ m1 (by decide)
    have b : 2*(-p) ≤ (-p)^6 := by
      have f : 2 ≤ -p := by
        have s := le_self_pow₀ m1 (by decide : (23:ℕ) ≠ 0)
        linarith
      exact le_trans (by nlinarith : 2*(-p) ≤ (-p)^2) (pow_le_pow_right₀ pp (by decide))
    have l : ((-p)^3)^2 ≤ (x^2-p^3)^2 := by
      apply pow_le_pow_left₀ (pow_nonneg (by linarith) _)
      nlinarith [sq_nonneg x]
    linarith
  refine ⟨abs_le.mpr ⟨by linarith,hp.le⟩,?_⟩
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
  nlinarith [pow_le_pow_right₀ m1 (show 23 ≤ (64:ℕ) by decide)]

theorem smallCount {m : ℕ} (hm : 8 ≤ (m:ℝ)) (S : Finset ℝ)
    (H : ∀ a ∈ S, ∃ p x : ℤ, (p:ℝ) < (m:ℝ)^23 ∧ value p x = a ∧ a ≤ (m:ℝ)^64) :
    S.card ≤ (2*m^23+1)*(4*m^32+1) := by
  classical
  let I := Finset.Icc (-(m:ℤ)^23) ((m:ℤ)^23)
  let J := Finset.Icc (-(2*(m:ℤ)^32)) (2*(m:ℤ)^32)
  have box : S ⊆ (I ×ˢ J).image (fun b => (b.2:ℝ)^2 + b.1) := by
    intro a ha
    obtain ⟨p,x,hp,rfl,hv⟩ := H a ha
    obtain ⟨a,b⟩ := smallBox hm hp hv
    refine Finset.mem_image.mpr ⟨(p,x^2-p^3),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
    · apply Finset.mem_Icc.mpr
      exact_mod_cast abs_le.mp a
    · apply Finset.mem_Icc.mpr
      exact_mod_cast abs_le.mp b
    · simp [value]
  refine (Finset.card_le_card box).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product]
  have hi : I.card = 2*m^23+1 := by
    unfold I
    rw [Int.card_Icc,← Int.toNat_natCast (2*m^23+1)]
    congr 1
    push_cast
    ring
  have hj : J.card = 4*m^32+1 := by
    unfold J
    rw [Int.card_Icc,← Int.toNat_natCast (4*m^32+1)]
    congr 1
    push_cast
    ring
  rw [hi,hj]

theorem wholeCount {m : ℕ} (hm : 8 ≤ (m:ℝ)) (S : Finset ℝ)
    (H : ∀ a ∈ S, ∃ p x : ℤ, value p x = a ∧ a ≤ (m:ℝ)^64) :
    S.card ≤ 20*m^56 := by
  classical
  let P (a : ℝ) := ∃ p x : ℤ, (p:ℝ) < (m:ℝ)^23 ∧ value p x = a ∧ a ≤ (m:ℝ)^64
  let Q (a : ℝ) := ∃ p x : ℤ, (m:ℝ)^23 ≤ p ∧ (p:ℝ) < (m:ℝ)^56 ∧
      0 ≤ x ∧ value p x = a ∧ a ≤ (m:ℝ)^64
  let S' := S.filter (fun a => ¬ P a)
  have a := smallCount hm (S.filter P) (fun _ h => (Finset.mem_filter.mp h).2)
  have b := middleCount hm (S'.filter Q) (fun _ h => (Finset.mem_filter.mp h).2)
  have c : (S'.filter (fun a => ¬ Q a)).card ≤ 2*(m^56+1) := by
    apply highCount hm
    intro a ha
    obtain ⟨ha,nq⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha,np⟩ := Finset.mem_filter.mp ha
    obtain ⟨p,x,eq,ub⟩ := H a ha
    have low : (m:ℝ)^23 ≤ p := le_of_not_gt (fun h => np ⟨p,x,h,eq,ub⟩)
    have eq' : value p ((|x|:ℤ):ℝ) = a := by simpa [value] using eq
    exact ⟨p,|x|,le_of_not_gt (fun h => nq ⟨p,|x|,low,h,abs_nonneg _,eq',ub⟩),
      abs_nonneg _,eq',ub⟩
  have h1 : 1 ≤ m := by exact_mod_cast (show (1:ℝ) ≤ m by linarith)
  have bd : (2*m^23+1)*(4*m^32+1) ≤ 15*m^56 := by
    calc
      _ ≤ (3*m^23)*(5*m^32) := by
        gcongr <;> linarith [one_le_pow₀ (n := 23) h1,one_le_pow₀ (n := 32) h1]
      _ = 15*m^55 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (pow_le_pow_right₀ h1 (by decide))
  have E : (S.filter P).card + S'.card = S.card := Finset.card_filter_add_card_filter_not ..
  have F := Finset.card_filter_add_card_filter_not (s := S') Q
  have := one_le_pow₀ (n := 56) h1
  omega

open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Filter

def cusp : BinaryPolynomial := ((MvPolynomial.X 0)^2-(MvPolynomial.X 1)^3)^2+MvPolynomial.X 1

theorem evaluate (x p : ℤ) : (integerEvaluation cusp (x,p):ℝ) = value p x := by
  simp [cusp,value,integerEvaluation,evaluation]

theorem nonnegative (z : ℤ × ℤ) : 0 ≤ integerEvaluation cusp z := by
  obtain ⟨x,p⟩ := z
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_zero,evaluate]
  unfold value
  rcases le_or_gt 0 p with h|h
  · have : 0 ≤ (p:ℝ) := by exact_mod_cast h
    positivity
  · have pp : 1 ≤ -(p:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ -p by omega)
    have hg : -(p:ℝ) ≤ (x:ℝ)^2-p^3 := by
      nlinarith [le_self_pow₀ pp (show (3:ℕ) ≠ 0 by decide),sq_nonneg (x:ℝ)]
    nlinarith [le_self_pow₀ (pp.trans hg) (show (2:ℕ) ≠ 0 by decide)]

theorem scale {N : ℝ} (hN : 8^64 ≤ N) :
    ∃ m : ℕ, 8 ≤ (m:ℝ) ∧ N ≤ (m:ℝ)^64 ∧
      ∀ j : ℕ, (m:ℝ)^j ≤ 2^j * N^((j:ℝ)/64) := by
  have np : 1 ≤ N := le_trans (by norm_num) hN
  have nn : 0 ≤ N := by linarith
  let t := N^((1:ℝ)/64)
  have t1 : 1 ≤ t := Real.one_le_rpow np (by norm_num)
  have eq : ∀ j : ℕ, t^j = N^((j:ℝ)/64) := by
    intro j
    unfold t
    rw [← Real.rpow_mul_natCast nn]
    congr 1
    ring
  have eq' : t^64 = N := by rw [eq]; norm_num
  have t8 : 8 ≤ t := by
    by_contra! h
    have lt := pow_lt_pow_left₀ h (by linarith) (by decide : (64:ℕ) ≠ 0)
    linarith
  have tn : 0 ≤ t := by linarith
  refine ⟨⌈t⌉₊,t8.trans (Nat.le_ceil _),eq'.symm.trans_le
    (pow_le_pow_left₀ tn (Nat.le_ceil _) _),?_⟩
  intro j
  rw [← eq,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.ceil_lt_add_one tn]) _

theorem savingBound {N : ℝ} (hN : 8^64 ≤ N) (T : Finset ℚ)
    (H : ∀ a ∈ T, a ∈ Set.range (integerEvaluation cusp) ∧ |(a:ℝ)| ≤ N) :
    (T.card:ℝ) ≤ (20*2^56)*N^((1:ℝ)-1/8) := by
  obtain ⟨m,hm,ub,conv⟩ := scale hN
  let S := T.image (fun a : ℚ => (a:ℝ))
  have eq : S.card = T.card := Finset.card_image_of_injective _
    (Rat.cast_injective (α := ℝ))
  have h : S.card ≤ 20*m^56 := by
    apply wholeCount hm
    intro w hw
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨⟨⟨x,p⟩,rfl⟩,small⟩ := H a ha
    exact ⟨p,x,(evaluate x p).symm,(le_abs_self _).trans (small.trans ub)⟩
  rw [eq] at h
  refine le_trans (by exact_mod_cast h : (T.card:ℝ) ≤ 20*(m:ℝ)^56) ?_
  rw [mul_assoc,show (1:ℝ)-1/8 = (↑(56:ℕ):ℝ)/64 by norm_num]
  exact mul_le_mul_of_nonneg_left (conv 56) (by norm_num)

/-- The exponent conversion includes the extra endpoint cell. -/
theorem convertCount {N : ℝ} {m b a : ℕ} (h : a ≤ b*(m^57+1))
    (hm : 1 ≤ m) (hu : (m:ℝ)^57 ≤ 2^57*N^((57:ℝ)/64)) :
    (a:ℝ) ≤ (2*b*2^57)*N^((1:ℝ)-7/64) := by
  have ha : a ≤ 2*b*m^57 := h.trans (by nlinarith [Nat.mul_le_mul_left b (one_le_pow₀ (n := 57) hm)])
  refine le_trans (by exact_mod_cast ha : (a:ℝ) ≤ 2*b*(m:ℝ)^57) ?_
  rw [mul_assoc (2*(b:ℝ)),show (1:ℝ)-7/64 = 57/64 by norm_num]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

/-- Arbitrarily large reduced Dirichlet denominators. -/
theorem approximants {c : ℝ} (hc : Irrational c) (B : ℝ) :
    ∃ p q : ℤ, IsCoprime p q ∧ 0 < q ∧ B < (q:ℝ) ∧ |(q:ℝ)*c-p| ≤ 1/(q:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt B
  have away : ∀ j : ℕ, ∃ t : ℝ, 0 < t ∧
      (0 < j → ∀ p : ℤ, t ≤ |(j:ℝ)*c-p|) := by
    intro j
    by_cases h : 0 < j
    · let z := (j:ℝ)*c
      have ne : z ≠ (⌊z⌋:ℝ) := by
        intro eq
        apply hc
        refine ⟨(⌊z⌋:ℚ) / (j:ℚ),?_⟩
        push_cast
        exact (div_eq_iff (by positivity)).mpr (by rw [← eq]; unfold z; ring)
      have h1 := lt_of_le_of_ne (Int.floor_le z) (Ne.symm ne)
      have h2 := Int.lt_floor_add_one z
      refine ⟨min (z-⌊z⌋) (⌊z⌋+1-z),lt_min (by linarith) (by linarith),?_⟩
      intro _ p
      change _ ≤ |z-p|
      rcases le_or_gt p ⌊z⌋ with h3|h3
      · exact le_trans (min_le_left _ _) (le_trans
          (sub_le_sub_left (by exact_mod_cast h3) z) (le_abs_self _))
      have hx : (⌊z⌋:ℝ)+1 ≤ p := by exact_mod_cast (show ⌊z⌋+1 ≤ p by omega)
      exact le_trans (min_le_right _ _) (by linarith [neg_le_abs (z-(p:ℝ))])
    exact ⟨1,by norm_num,fun hj => (h hj).elim⟩
  choose t ht using away
  let S := Finset.range (n+1)
  have hnS : S.Nonempty := ⟨0,by simp [S]⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image S t hnS
  have tj := (ht j).1
  obtain ⟨l,hl⟩ := exists_nat_gt (1/t j)
  have lp : 0 < l := by exact_mod_cast lt_trans (by positivity : (0:ℝ)<1/t j) hl
  obtain ⟨a,err,den⟩ := Real.exists_rat_abs_sub_le_and_den_le c lp
  have dp := a.den_pos
  have dp' : 0 < (a.den:ℝ) := by exact_mod_cast dp
  have e : |(a.den:ℝ)*c-a.num| ≤ 1/((l:ℝ)+1) := by
    rw [Rat.cast_def] at err
    have e := mul_le_mul_of_nonneg_left err dp'.le
    rw [← abs_of_pos dp',← abs_mul] at e
    rw [abs_of_pos dp'] at e
    convert e using 2 <;> field_simp
  have high : n < a.den := by
    by_contra! h
    have up := (hj _ (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).trans
      (((ht a.den).2 dp a.num).trans e)
    have ll : 1/t j < (l:ℝ)+1 := by linarith
    rw [div_lt_iff₀ tj] at ll
    rw [le_div_iff₀ (by positivity)] at up
    nlinarith
  refine ⟨a.num,a.den,Int.isCoprime_iff_nat_coprime.mpr (by simpa using a.reduced),
    by exact_mod_cast dp,?_,?_⟩
  · push_cast
    exact hn.trans (by exact_mod_cast high)
  · push_cast
    refine e.trans (one_div_le_one_div_of_le dp' ?_)
    linarith [show (a.den:ℝ) ≤ l by exact_mod_cast den]

/-- Both half-open blocks use the very same reduced denominator. -/
theorem shiftedBlock {c : ℝ} {p q : ℤ} (cop : IsCoprime p q) (pos : 0 < q)
    (approx : |(q:ℝ)*c-p| ≤ 1/(q:ℝ)) (A : ℝ) (lp : 0 < L)
    (k : ℤ) (hk : k = 1 ∨ k = -2) :
    ∃ r s : ℤ, k*q ≤ s ∧ s < (k+1)*q ∧ |(s:ℝ)| ≤ 2*q ∧
      |A + L*((r:ℝ)-c*s)| ≤ 3*L/q := by
  obtain ⟨a,b,ab⟩ := cop
  let z := (q:ℝ)*A/L
  let w := ⌊z⌋
  let d := a*w/q
  let s := a*w%q+k*q
  let r := -b*w-p*d+p*k
  have aux : a*w%q = a*w-q*d := by
    unfold d
    linarith [Int.emod_add_mul_ediv (a*w) q]
  have eq : q*r-p*s = -w := by
    unfold r s
    rw [aux]
    linear_combination -w * ab
  have lo : k*q ≤ s := by unfold s; linarith [Int.emod_nonneg (a*w) pos.ne']
  have hi : s < (k+1)*q := by unfold s; linarith [Int.emod_lt_of_pos (a*w) pos]
  have bnd : |(s:ℝ)| ≤ 2*q := by
    have h : |s| ≤ 2*q := by
      rw [abs_le]
      rcases hk with rfl|rfl <;> constructor <;> linarith
    exact_mod_cast h
  refine ⟨r,s,lo,hi,bnd,?_⟩
  have qp : 0 < (q:ℝ) := by exact_mod_cast pos
  have he : (q:ℝ)*r-p*s = -(w:ℝ) := by exact_mod_cast eq
  have h1 : |z-w| ≤ 1 := by
    unfold w
    rw [abs_le]
    constructor <;> linarith [Int.floor_le z,Int.lt_floor_add_one z]
  have h2 : |((q:ℝ)*c-p)*s| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul approx bnd (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  rw [le_div_iff₀ qp,← abs_of_pos qp,← abs_mul]
  have id : (A + L*((r:ℝ)-c*s))*q = L*((z-w)-((q:ℝ)*c-p)*s) := by
    rw [sub_eq_add_neg z,← he]
    unfold z
    field_simp
    ring
  rw [id,abs_mul,abs_of_pos lp]
  have b := (abs_sub (z-(w:ℝ)) (((q:ℝ)*c-p)*s)).trans (add_le_add h1 h2)
  nlinarith

def grid (A L c : ℝ) (r s : ℤ) : ℝ := A + L*((r:ℝ)-c*s)

def quartic (a b d f h u v : ℝ) : ℝ := a*(u*v)^2+b*(u*v)+d*u+f*v+h

def bound (a b d f h J R S : ℝ) : ℝ :=
  |a| *J^2 + |b| *J + |d| *R + |f| *S + |h|

theorem quarticBound {a b d f h t J R S : ℝ}
    (hj : |u*v| ≤ J) (hr : |u| ≤ R) (hs : |v-t| ≤ S) :
    quartic a b d f h u v ≤ bound a b d f h J R S + f*t := by
  have h1 : a*(u*v)^2 ≤ |a| *J^2 := by
    rw [← sq_abs (u*v)]
    have j := (abs_nonneg _).trans hj
    gcongr
    exact le_abs_self _
  have h2 : b*(u*v) ≤ |b| *J :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have h3 : d*u ≤ |d| *R := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have h4 : f*(v-t) ≤ |f| *S := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  unfold quartic bound
  linarith [le_abs_self h]

theorem noLinear {c c' A B a b d f h : ℝ} (irr : Irrational c) (ne : c ≠ c')
    (lp : 0 < L)
    (nonneg : ∀ r s : ℤ, 0 ≤ quartic a b d f h (grid A L c r s) (grid B L c' r s)) :
    f = 0 := by
  by_contra nf
  let W := (c-c')*L
  let S := 3*L+|B-A|
  let J := 3*L*(S+2*|W|)
  let H := bound a b d f h J (3*L) S
  have wn : W ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ne) lp.ne'
  have fw := mul_ne_zero nf wn
  have fp := abs_pos.mpr fw
  obtain ⟨p,q,cop,pos,hi,approx⟩ := approximants irr (H/|f*W|)
  have qp : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have kp : 0 < (q:ℝ) := by linarith
  have kill : ∃ r s : ℤ, |(s:ℝ)| ≤ 2*q ∧ |grid A L c r s| ≤ 3*L/q ∧
      f*W*s ≤ -|f*W| *q := by
    rcases lt_or_gt_of_ne fw with neg|post
    · obtain ⟨r,s,lo,_,bs,err⟩ := shiftedBlock cop pos approx A lp 1 (Or.inl rfl)
      rw [one_mul] at lo
      exact ⟨r,s,bs,err,by rw [abs_of_neg neg,neg_neg]; exact
        mul_le_mul_of_nonpos_left (by exact_mod_cast lo) neg.le⟩
    obtain ⟨r,s,_,up,bs,err⟩ := shiftedBlock cop pos approx A lp (-2) (Or.inr rfl)
    have sn : (s:ℝ) ≤ -q := by exact_mod_cast (show s ≤ -q by linarith)
    exact ⟨r,s,bs,err,by rw [abs_of_pos post,neg_mul,← mul_neg]; exact
      mul_le_mul_of_nonneg_left sn post.le⟩
  obtain ⟨r,s,bs,err,sg⟩ := kill
  let u := grid A L c r s
  let v := grid B L c' r s
  have small : |u| ≤ 3*L := err.trans (div_le_self (by positivity) qp)
  have off : |v-W*s| ≤ S := by
    rw [show v-W*s = u+(B-A) by unfold u v grid W; ring]
    exact (abs_add_le _ _).trans (add_le_add small le_rfl)
  have sp : 0 ≤ S := by unfold S; positivity
  have vsize : |v| ≤ (S+2*|W|)*q := by
    have h1 := abs_sub_abs_le_abs_sub v (W*s)
    rw [abs_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_left bs (abs_nonneg W)]
  have norm : |u*v| ≤ J := by
    rw [abs_mul]
    exact (mul_le_mul err vsize (abs_nonneg _) (by positivity)).trans_eq
      (by unfold J; field_simp)
  have lim : 0 ≤ H+f*(W*s) := (nonneg r s).trans (quarticBound norm small off)
  rw [div_lt_iff₀ fp] at hi
  linarith

theorem translatedQuadratic {c c' A B a b d f h : ℝ}
    (irr : Irrational c) (irr' : Irrational c') (ne : c ≠ c') (lp : 0 < L)
    (nonneg : ∀ r s : ℤ, 0 ≤ quartic a b d f h (grid A L c r s) (grid B L c' r s)) :
    d = 0 ∧ f = 0 := by
  refine ⟨?_,noLinear irr ne lp nonneg⟩
  apply noLinear (A := B) (B := A) (a := a) (b := b) (d := f) (h := h) irr' ne.symm lp
  intro r s
  exact (nonneg r s).trans_eq (by unfold quartic; ring)

theorem gridInjective {c A : ℝ} (irr : Irrational c) (lp : 0 < L)
    {r s t w : ℤ} (he : grid A L c r s = grid A L c t w) : r = t ∧ s = w := by
  unfold grid at he
  have id := mul_left_cancel₀ lp.ne' (add_left_cancel he)
  by_cases h : s = w
  · subst w
    exact ⟨by exact_mod_cast sub_left_inj.mp id,rfl⟩
  have hn : (s:ℝ)-w ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  exfalso
  apply irr
  refine ⟨((r:ℚ)-t)/(s-w),?_⟩
  push_cast
  rw [div_eq_iff hn]
  linarith

theorem normZero {c c' A B : ℝ} (irr : Irrational c) (lp : 0 < L)
    (conjZero : ∀ r s : ℤ, grid B L c' r s = 0 → grid A L c r s = 0)
    {r s t w : ℤ} (h : grid A L c r s * grid B L c' r s = 0)
    (j : grid A L c t w * grid B L c' t w = 0) : r = t ∧ s = w := by
  exact gridInjective irr lp (((mul_eq_zero.mp h).elim id (conjZero r s)).trans
    ((mul_eq_zero.mp j).elim id (conjZero t w)).symm)

/-- Counts *all* norms up to P at once. The separation is on differences,
so even an irrational inhomogeneous shift is harmless. -/
theorem normSlab {P V D : ℝ} (dp : 0 < D) (vp : 0 < V) (pp : 0 ≤ P)
    (S : Finset α) (U W : α → ℝ)
    (slab : ∀ i ∈ S, V ≤ |W i| ∧ |W i| ≤ 2*V ∧ |U i*W i| ≤ P)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1/D ≤ |(U i-U j)*(W i-W j)|) :
    (S.card:ℝ) ≤ 8*D*P+1 := by
  let loc (i : α) := 4*D*(V*U i+P)
  have box : ∀ i ∈ S, 0 ≤ loc i ∧ loc i ≤ 8*D*P := by
    intro i hi
    obtain ⟨low,_,norm⟩ := slab i hi
    rw [abs_mul] at norm
    have hh : |V*U i| ≤ P := by
      rw [abs_mul,abs_of_pos vp,mul_comm]
      exact (mul_le_mul_of_nonneg_left low (abs_nonneg _)).trans norm
    obtain ⟨a,b⟩ := abs_le.mp hh
    unfold loc
    constructor <;> nlinarith
  have bd : S.card ≤ ⌊8*D*P⌋₊+1 := by
    rw [← Finset.card_range (⌊8*D*P⌋₊+1)]
    apply Finset.card_le_card_of_injOn (fun i => ⌊loc i⌋₊)
    · exact fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (box i hi).2))
    intro i hi j hj eq
    by_contra ne
    have h0 := sep i hi j hj ne
    have up := (abs_sub (W i) (W j)).trans (add_le_add (slab i hi).2.1 (slab j hj).2.1)
    rw [abs_mul] at h0
    have h1 := h0.trans (mul_le_mul_of_nonneg_left up (abs_nonneg _))
    rw [div_le_iff₀ dp] at h1
    have h2 : 1 ≤ |loc i-loc j| := by
      rw [show loc i-loc j = 4*D*V*(U i-U j) by unfold loc; ring,abs_mul,
        abs_of_pos (by positivity : 0 < 4*D*V)]
      linarith
    have i1 := Nat.floor_le (box i hi).1
    have i2 := Nat.lt_floor_add_one (loc i)
    have j1 := Nat.floor_le (box j hj).1
    have j2 := Nat.lt_floor_add_one (loc j)
    change ⌊loc i⌋₊ = ⌊loc j⌋₊ at eq
    rw [eq] at i1 i2
    exact (not_lt_of_ge h2) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  exact le_trans (by exact_mod_cast bd : (S.card:ℝ) ≤ (⌊8*D*P⌋₊:ℝ)+1)
    (by gcongr; exact Nat.floor_le (by positivity))

theorem normCover {P V D : ℝ} (dp : 0 < D) (vp : 0 < V) (pp : 0 ≤ P)
    (S : Finset α) (U W : α → ℝ) (n : ℕ)
    (slab : ∀ i ∈ S, V ≤ |W i| ∧ |W i| < 2^n*V ∧ |U i*W i| ≤ P)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1/D ≤ |(U i-U j)*(W i-W j)|) :
    (S.card:ℝ) ≤ n*(8*D*P+1) := by
  classical
  induction n generalizing S with
  | zero =>
    have : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨a,b,_⟩ := slab i hi
      linarith
    simp [this]
  | succ n ih =>
    let f (i : α) := |W i| < 2^n*V
    have a := ih (S.filter f) (by
      intro i hi
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
      exact ⟨(slab i h1).1,h2,(slab i h1).2.2⟩)
      (fun i hi j hj => sep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
    have b := normSlab dp (show 0 < 2^n*V by positivity) pp
      (S.filter (fun i => ¬ f i)) U W (by
        intro i hi
        obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
        obtain ⟨_,up,h3⟩ := slab i h1
        exact ⟨le_of_not_gt h2,by rw [pow_succ] at up; linarith,h3⟩)
      (fun i hi j hj => sep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
    rw [← Finset.card_filter_add_card_filter_not f]
    push_cast
    linarith

/-- Rational trace and norm give the exact quantum, even for translated grids. -/
theorem normDifference {c c' H x' y' : ℝ} (irr : Irrational c) (irr' : Irrational c')
    (dp : 0 < D) (hp : 0 < H) (trace : ∃ a : ℤ, H*(c+c') = a)
    (norm : ∃ b : ℤ, H*(c*c') = b)
    (hx : Mesh D u x) (hx' : Mesh D u x') (hy : Mesh D v y) (hy' : Mesh D v y')
    (integral : ∃ j : ℤ, H = j) (ne : ¬(x = x' ∧ y = y')) (A B : ℝ) :
    1/(H*D^2) ≤ |((x-c*y-A)-(x'-c*y'-A))*((x-c'*y-B)-(x'-c'*y'-B))| := by
  obtain ⟨a,ha⟩ := trace
  obtain ⟨b,hb⟩ := norm
  obtain ⟨j,hj⟩ := integral
  obtain ⟨r,hr⟩ := hx.diff hx'
  obtain ⟨s,hs⟩ := hy.diff hy'
  have lin : ∀ t : ℝ, Irrational t → ∀ z : ℝ, (x-t*y-z)-(x'-t*y'-z) ≠ 0 := by
    intro t ht z hz
    have eq : (r:ℝ) = t*s := by rw [← hr,← hs]; linear_combination D * hz
    by_cases h : (s:ℝ) = 0
    · rw [h,mul_zero] at eq
      exact ne ⟨sub_eq_zero.mp ((mul_eq_zero.mp (hr.trans eq)).resolve_left dp.ne'),
        sub_eq_zero.mp ((mul_eq_zero.mp (hs.trans h)).resolve_left dp.ne')⟩
    apply ht
    exact ⟨(r:ℚ)/s,by push_cast; exact (div_eq_iff h).mpr eq⟩
  refine quantum (by positivity) ⟨j*r^2-a*r*s+b*s^2,?_⟩
    (mul_ne_zero (lin c irr A) (lin c' irr' B))
  push_cast
  rw [← hr,← hs,← ha,← hb,← hj]
  ring

theorem gridNormCover {c c' H P V : ℝ} (irr : Irrational c) (irr' : Irrational c')
    (dp : 0 < D) (hp : 0 < H) (trace : ∃ a : ℤ, H*(c+c') = a)
    (norm : ∃ b : ℤ, H*(c*c') = b) (integral : ∃ j : ℤ, H = j)
    (A B : ℝ) (vp : 0 < V) (pp : 0 ≤ P)
    (S : Finset α) (X Y : α → ℝ) (n : ℕ)
    (mesh : ∀ i ∈ S, Mesh D u (X i) ∧ Mesh D v (Y i))
    (inj : ∀ i ∈ S, ∀ j ∈ S, X i = X j → Y i = Y j → i = j)
    (slab : ∀ i ∈ S, V ≤ |X i-c'*Y i-B| ∧ |X i-c'*Y i-B| < 2^n*V ∧
      |(X i-c*Y i-A)*(X i-c'*Y i-B)| ≤ P) :
    (S.card:ℝ) ≤ n*(8*(H*D^2)*P+1) := by
  refine normCover (by positivity) vp pp S (fun i => X i-c*Y i-A)
    (fun i => X i-c'*Y i-B) n slab ?_
  intro i hi j hj ne
  exact normDifference irr irr' dp hp trace norm (mesh i hi).1 (mesh j hj).1
    (mesh i hi).2 (mesh j hj).2 integral (fun e => ne (inj i hi j hj e.1 e.2)) A B

theorem areaContradiction {j l C w : ℝ} (hj : 3 ≤ j) (hl : 0 < l)
    (hm : l ≤ j/2) (hc : 1 ≤ C) (hw : j*C ≤ w) : C+(1-w)/l < 0 := by
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ hl]
  nlinarith


theorem concreteSaving : Seat54.Saving cusp := by
  refine ⟨20*2^56,1/8,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop ((8:ℝ)^64)] with N hN
  exact savingBound hN

open Polynomial in
theorem quadraticSingle {a b h D : ℝ} (ha : a ≠ 0) (hd : 0 < D)
    (F U : Row27.Plane → ℝ) (eq : ∀ z, F z = a*(U z)^2+b*U z+h)
    (mesh : ∀ z, ∃ j : ℤ, D*U z = j) : Row27.SingleParameter Set.univ F := by
  let P : ℝ[X] := Polynomial.C (a/D^2)*X^2 + (Polynomial.C (b/D)*X+Polynomial.C h)
  refine ⟨P,?_,?_⟩
  · have hn : (Polynomial.C (a/D^2)*X^2).natDegree = 2 := by
      rw [natDegree_C_mul (div_ne_zero ha (pow_ne_zero _ hd.ne')),natDegree_X_pow]
    have low : (Polynomial.C (b/D)*X+Polynomial.C h).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le
        ((natDegree_C_mul_le _ _).trans_eq natDegree_X) (by simp))
    unfold P
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega),hn]
  intro z _
  obtain ⟨j,hj⟩ := mesh z
  refine ⟨j,?_⟩
  rw [eq,← hj]
  simp only [P,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  field_simp
  ring

theorem quadraticEndpoint {c c' A B a b d f h : ℝ}
    (irr : Irrational c) (irr' : Irrational c') (ne : c ≠ c') (lp : 0 < L)
    (ha : a ≠ 0) (hd : 0 < D) (F U W : Row27.Plane → ℝ)
    (nonneg : ∀ z, 0 ≤ F z)
    (eq : ∀ z, F z = quartic a b d f h (U z) (W z))
    (mesh : ∀ z, ∃ j : ℤ, D*(U z*W z) = j)
    (block : ∀ r s : ℤ, ∃ z, U z = grid A L c r s ∧ W z = grid B L c' r s) :
    Row27.SingleParameter Set.univ F := by
  have nn : ∀ r s, 0 ≤ quartic a b d f h (grid A L c r s) (grid B L c' r s) := by
    intro r s
    obtain ⟨z,e1,e2⟩ := block r s
    rw [← e1,← e2,← eq]
    exact nonneg z
  obtain ⟨rfl,rfl⟩ := translatedQuadratic irr irr' ne lp nn
  exact quadraticSingle (b := b) (h := h) ha hd F (fun z => U z*W z)
    (fun z => by simpa [quartic] using eq z) mesh

end Cusp56
