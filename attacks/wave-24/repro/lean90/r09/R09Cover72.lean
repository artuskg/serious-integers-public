import R09Cover72Freeze

noncomputable section
namespace R09Cover72
open Finset Real
variable {A B C T U V X W : ℝ} {d : ℕ}

lemma interval_card (a b : ℤ) (h : a ≤ b) :
    ((Icc a b).card : ℝ) = (b : ℝ) + 1 - a := by
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  rfl

lemma side_card (h : 1 ≤ A) : ((side A).card : ℝ) ≤ 3 * A := by
  have hf : 0 ≤ ⌊A⌋ := Int.floor_nonneg.mpr (by linarith)
  rw [side, interval_card _ _ (by omega), Int.cast_neg]
  linarith [Int.floor_le A]

lemma box_card (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : 1 ≤ C) :
    ((box A B C).card : ℝ) ≤ 27 * (A * B * C) := by
  simp only [box, card_product, Nat.cast_mul]
  calc
    _ ≤ (3*A) * ((3*B) * (3*C)) := by
      gcongr <;> apply side_card <;> assumption
    _ = _ := by ring

lemma coords_ne (a : Vec) : a ≠ 0 ↔ a.1 ≠ 0 ∨ a.2.1 ≠ 0 ∨ a.2.2 ≠ 0 := by
  simp [Prod.ext_iff]; tauto

/-- Minimize the integral norm inside the nonzero part of the kernel. -/
lemma reduce_normal (a n : Vec) (ha : inside T U V a) (hne : a ≠ 0) (he : dot a n = 0) :
    ∃ b : Vec, inside T U V b ∧ b ≠ 0 ∧ primitive b ∧ dot b n = 0 := by
  let s := (box T U V).filter fun b => b ≠ 0 ∧ dot b n = 0
  let size (b : Vec) := |b.1| + |b.2.1| + |b.2.2|
  obtain ⟨⟨x,y,z⟩, hm, hmin⟩ := s.exists_min_image size
    ⟨a, mem_filter.mpr ⟨(box_iff ..).mpr ha, hne, he⟩⟩
  obtain ⟨hi, hn, hd⟩ := mem_filter.mp hm
  refine ⟨(x,y,z), (box_iff ..).mp hi, hn, ?_, hd⟩
  intro k hk hl hr
  by_contra! h
  change k ∣ x at hk
  change k ∣ y at hl
  change k ∣ z at hr
  obtain ⟨u,rfl⟩ := hk
  obtain ⟨v,rfl⟩ := hl
  obtain ⟨w,rfl⟩ := hr
  have hk0 : k ≠ 0 := by intro e; simp [e] at h
  have hu : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 := by
    by_contra! hh
    exact hn (by simp [hh.1,hh.2.1,hh.2.2])
  have hp : 0 < |u| + |v| + |w| := by
    rcases hu with e | e | e <;> linarith [abs_pos.mpr e, abs_nonneg u, abs_nonneg v, abs_nonneg w]
  have le (t : ℤ) : |(t : ℝ)| ≤ |((k*t : ℤ) : ℝ)| := by
    have hh : |t| ≤ |k*t| := by rw [abs_mul]; nlinarith [abs_nonneg t]
    exact_mod_cast hh
  obtain ⟨h1,h2,h3⟩ := (box_iff ..).mp hi
  have em : (u,v,w) ∈ s := by
    refine mem_filter.mpr ⟨(box_iff ..).mpr ⟨(le u).trans h1, (le v).trans h2, (le w).trans h3⟩,
      (coords_ne _).mpr hu, ?_⟩
    apply (mul_eq_zero.mp (show k * dot (u,v,w) n = 0 from ?_)).resolve_left hk0
    simpa only [dot, mul_add, mul_assoc] using hd
  have ht := hmin _ em
  simp only [size, abs_mul] at ht
  nlinarith only [ht, mul_pos (sub_pos.mpr h) hp]

def grid (T : ℝ) : Finset ℤ := Icc 0 ⌊T⌋
def low (T : ℝ) (z : ℤ) := min 0 (⌊T⌋ * z)
def high (T : ℝ) (z : ℤ) := max 0 (⌊T⌋ * z)

lemma width (t : 1 ≤ T) (ht : T * A = X) (z : ℤ) (hz : |(z : ℝ)| ≤ A) :
    (high T z : ℝ) - low T z ≤ X := by
  have hf : 0 ≤ ⌊T⌋ := Int.floor_nonneg.mpr (by linarith)
  have e : high T z - low T z = |⌊T⌋ * z| := by
    unfold high low
    rcases le_total 0 (⌊T⌋ * z) with p | p
    · rw [max_eq_right p, min_eq_left p, abs_of_nonneg p, sub_zero]
    · rw [max_eq_left p, min_eq_right p, abs_of_nonpos p, zero_sub]
  rw [← Int.cast_sub, e, Int.cast_abs, Int.cast_mul, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ ⌊T⌋ by exact_mod_cast hf), ← ht]
  exact mul_le_mul (Int.floor_le T) hz (abs_nonneg _) (by linarith)

lemma between {u : ℤ} (hu : u ∈ grid T) (z : ℤ) :
    low T z ≤ u*z ∧ u*z ≤ high T z := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hu
  unfold low high
  rcases le_total 0 z with h | h
  · exact ⟨(min_le_left ..).trans (mul_nonneg h1 h),
      (mul_le_mul_of_nonneg_right h2 h).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_right h2 h),
      (mul_nonpos_of_nonneg_of_nonpos h1 h).trans (le_max_left ..)⟩

lemma diff_grid {u v : ℤ} (hu : u ∈ grid T) (hv : v ∈ grid T) :
    |((u-v : ℤ) : ℝ)| ≤ T := by
  apply (side_iff _ _).mp
  obtain ⟨h1,h2⟩ := mem_Icc.mp hu
  obtain ⟨h3,h4⟩ := mem_Icc.mp hv
  exact mem_Icc.mpr (by constructor <;> omega)

lemma grid_card (t : 1 ≤ T) : T < ((grid T).card : ℝ) := by
  rw [grid, interval_card _ _ (Int.floor_nonneg.mpr (by linarith)), Int.cast_zero, sub_zero]
  exact Int.lt_floor_add_one _

lemma collision (t : 1 ≤ T) (u : 1 ≤ U) (v : 1 ≤ V)
    (ht : T*A = X) (hu : U*B = X) (hv : V*C = X) (hprod : T*U*V = 4*X)
    (hx : 1 < X) (n : Vec) (hn : inside A B C n) :
    ∃ a : Vec, inside T U V a ∧ a ≠ 0 ∧ primitive a ∧ dot a n = 0 := by
  let l := low T n.1 + low U n.2.1 + low V n.2.2
  let r := high T n.1 + high U n.2.1 + high V n.2.2
  let g := grid T ×ˢ grid U ×ˢ grid V
  have hlr : l ≤ r := by
    dsimp [l,r,low,high]
    exact add_le_add (add_le_add (min_le_max ..) (min_le_max ..)) (min_le_max ..)
  have cb : ((Icc l r).card : ℝ) ≤ 3*X+1 := by
    rw [interval_card _ _ hlr]
    dsimp [l,r]
    push_cast
    linarith [width t ht _ hn.1, width u hu _ hn.2.1, width v hv _ hn.2.2]
  have cg : 4*X < (g.card : ℝ) := by
    rw [← hprod, mul_assoc]
    simp only [g, card_product, Nat.cast_mul]
    gcongr <;> apply grid_card <;> assumption
  have c : (Icc l r).card < g.card := by exact_mod_cast
    (show ((Icc l r).card : ℝ) < (g.card : ℝ) by linarith)
  have maps : Set.MapsTo (fun a => dot a n) (↑g : Set Vec) ↑(Icc l r) := by
    intro a ha
    obtain ⟨h1,h23⟩ := mem_product.mp ha
    obtain ⟨h2,h3⟩ := mem_product.mp h23
    obtain ⟨p,q⟩ := between h1 n.1
    obtain ⟨s,i⟩ := between h2 n.2.1
    obtain ⟨j,k⟩ := between h3 n.2.2
    exact mem_Icc.mpr ⟨add_le_add (add_le_add p s) j, add_le_add (add_le_add q i) k⟩
  obtain ⟨a,ha,b,hb,hne,hd⟩ := exists_ne_map_eq_of_card_lt_of_maps_to c maps
  simp only [g, mem_product] at ha hb
  refine reduce_normal (a-b) n ⟨diff_grid ha.1 hb.1, diff_grid ha.2.1 hb.2.1,
    diff_grid ha.2.2 hb.2.2⟩ (sub_ne_zero.mpr hne) ?_
  simp only [dot, Prod.fst_sub, Prod.snd_sub] at hd ⊢
  linear_combination hd

/- Count triples of (normal coordinate, point coordinate) pairs. -/
abbrev Cell := ℤ × ℤ
abbrev Triple := Cell × Cell × Cell
def val (p : Cell) := p.1 * p.2
def nz (T : ℝ) := (side T).erase 0
def signs : Finset ℤ := {-1, 1}
def factors (X : ℝ) (x : ℤ) : Finset Cell :=
  if x ∈ nz X then
    (signs ×ˢ x.natAbs.divisors).image fun p =>
      let a := p.1 * (p.2 : ℤ)
      (a,x/a)
  else ∅
def rightFree (A : ℝ) : Finset Cell := {0} ×ˢ side A
def leftFree (T : ℝ) : Finset Cell := nz T ×ˢ {0}
def units : Finset Cell := signs ×ˢ {0}
def zeros (A T : ℝ) := rightFree A ∪ leftFree T
def dense (X : ℝ) : Finset Triple :=
  (nz X ×ˢ nz X).biUnion fun p =>
    factors X p.1 ×ˢ factors X p.2 ×ˢ factors X (-(p.1+p.2))
def special (A B T U V X : ℝ) : Finset Triple :=
  ((nz X).biUnion fun x => zeros A T ×ˢ factors X x ×ˢ factors X (-x)) ∪
  (rightFree A ×ˢ leftFree U ×ˢ leftFree V) ∪
  (rightFree A ×ˢ rightFree B ×ˢ units)
def cycle3 (q : Triple) : Triple := (q.2.2, q.1, q.2.1)
def pool (A B C T U V X : ℝ) : Finset Triple :=
  dense X ∪ (leftFree T ×ˢ leftFree U ×ˢ leftFree V) ∪ special A B T U V X ∪
  (special B C U V T X).image cycle3 ∪
  (special C A V T U X).image (cycle3 ∘ cycle3)

lemma nz_mem {x : ℤ} : x ∈ nz X ↔ x ≠ 0 ∧ |(x : ℝ)| ≤ X := by
  rw [nz, mem_erase, side_iff]

lemma nz_card (h : 0 ≤ X) : ((nz X).card : ℝ) ≤ 2 * X := by
  have hf : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr h
  have h0 : (0 : ℤ) ∈ side X := (side_iff ..).mpr (by simpa)
  rw [nz, card_erase_of_mem h0, Nat.cast_sub (card_pos.mpr ⟨_, h0⟩),
    side, interval_card _ _ (by omega), Int.cast_neg, Nat.cast_one]
  linarith [Int.floor_le X]

lemma factors_mem (p : Cell) (h : val p ∈ nz X) : p ∈ factors X (val p) := by
  have hp := (nz_mem.mp h).1
  have ha : p.1 ≠ 0 := left_ne_zero_of_mul hp
  simp only [factors, h, ↓reduceIte]
  have hd : p.1.natAbs ∈ (val p).natAbs.divisors := Nat.mem_divisors.mpr
    ⟨Int.natAbs_dvd_natAbs.mpr (dvd_mul_right _ _), by simpa using hp⟩
  have sign : ∃ s ∈ signs, s * (p.1.natAbs : ℤ) = p.1 := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 p.1 with h1 | h1
    · exact ⟨1, by simp [signs], by simp [abs_of_nonneg h1]⟩
    · exact ⟨-1, by simp [signs], by simp [abs_of_nonpos h1]⟩
  obtain ⟨s,hs,he⟩ := sign
  refine mem_image.mpr ⟨(s,p.1.natAbs), mem_product.mpr ⟨hs, hd⟩, ?_⟩
  simp only [he, val, Int.mul_ediv_cancel_left _ ha]

lemma factors_card (hd : divisorBound X d) (x : ℤ) :
    ((factors X x).card : ℝ) ≤ 2 * d := by
  unfold factors
  split_ifs with h
  · obtain ⟨hn, hx⟩ := nz_mem.mp h
    have e : (x.natAbs : ℝ) = |(x : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hh := hd x.natAbs (Int.natAbs_pos.mpr hn) (e.trans_le hx)
    apply le_trans (Nat.cast_le.mpr card_image_le)
    rw [card_product, show signs.card = 2 by decide]
    exact_mod_cast Nat.mul_le_mul_left 2 hh
  · simp

def fits (A T : ℝ) (p : Cell) := |(p.1 : ℝ)| ≤ T ∧ |(p.2 : ℝ)| ≤ A

lemma nz_val {p : Cell} (h : fits A T p) (he : T*A = X) (hn : val p ≠ 0) :
    val p ∈ nz X := by
  refine nz_mem.mpr ⟨hn, ?_⟩
  rw [val, Int.cast_mul, abs_mul, ← he]
  exact mul_le_mul h.1 h.2 (abs_nonneg _) ((abs_nonneg _).trans h.1)

lemma right_mem {p : Cell} (h : fits A T p) (hz : p.1 = 0) : p ∈ rightFree A :=
  mem_product.mpr ⟨mem_singleton.mpr hz, (side_iff ..).mpr h.2⟩

lemma left_mem {p : Cell} (h : fits A T p) (hz : val p = 0) (hn : p.1 ≠ 0) :
    p ∈ leftFree T :=
  mem_product.mpr ⟨nz_mem.mpr ⟨hn,h.1⟩, mem_singleton.mpr ((mul_eq_zero.mp hz).resolve_left hn)⟩

def prim3 (p q r : Cell) := primitive (p.1,q.1,r.1)
lemma prim_cycle {p q r : Cell} (h : prim3 p q r) : prim3 q r p :=
  fun k h1 h2 h3 => h k h3 h1 h2

lemma special_mem {p q r : Cell} (hp : fits A T p) (hq : fits B U q) (hr : fits C V r)
    (hu : U*B = X) (hv : V*C = X) (he : val p + val q + val r = 0)
    (hz : val p = 0) (hn : val q ≠ 0 ∨ (p.1 = 0 ∧ r.1 ≠ 0)) (hpr : prim3 p q r) :
    (p,q,r) ∈ special A B T U V X := by
  by_cases e : val q = 0
  · have er : val r = 0 := by omega
    obtain ⟨h1,h3⟩ := hn.resolve_left (not_not.mpr e)
    by_cases e2 : q.1 = 0
    · have hu1 : |r.1| ≤ 1 :=
        hpr r.1 (by change r.1 ∣ p.1; rw [h1]; exact dvd_zero _)
          (by change r.1 ∣ q.1; rw [e2]; exact dvd_zero _) (dvd_refl _)
      have hs : r ∈ units := by
        refine mem_product.mpr ⟨?_, (mem_product.mp (left_mem hr er h3)).2⟩
        simp only [signs,mem_insert,mem_singleton]
        rw [abs_le] at hu1
        omega
      exact mem_union_right _ (mem_product.mpr ⟨right_mem hp h1,
        mem_product.mpr ⟨right_mem hq e2,hs⟩⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨right_mem hp h1,
        mem_product.mpr ⟨left_mem hq e e2, left_mem hr er h3⟩⟩))
  · have er : val r ≠ 0 := by omega
    have hq' := nz_val hq hu e
    have hr' := factors_mem r (nz_val hr hv er)
    rw [show val r = -val q by omega] at hr'
    have h0 : p ∈ zeros A T := by
      by_cases e1 : p.1 = 0
      · exact mem_union_left _ (right_mem hp e1)
      · exact mem_union_right _ (left_mem hp hz e1)
    exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨val q,hq',
      mem_product.mpr ⟨h0,mem_product.mpr ⟨factors_mem q hq',hr'⟩⟩⟩))

lemma pool_mem {p q r : Cell} (hp : fits A T p) (hq : fits B U q) (hr : fits C V r)
    (ht : T*A = X) (hu : U*B = X) (hv : V*C = X)
    (he : val p + val q + val r = 0) (hn : p.1 ≠ 0 ∨ q.1 ≠ 0 ∨ r.1 ≠ 0)
    (hpr : prim3 p q r) : (p,q,r) ∈ pool A B C T U V X := by
  by_cases h1 : val p = 0 ∧ (val q ≠ 0 ∨ p.1 = 0 ∧ r.1 ≠ 0)
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (special_mem hp hq hr hu hv he h1.1 h1.2 hpr)))
  by_cases h2 : val q = 0 ∧ (val r ≠ 0 ∨ q.1 = 0 ∧ p.1 ≠ 0)
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(q,r,p),
      special_mem hq hr hp hv ht (by omega) h2.1 h2.2 (prim_cycle hpr),rfl⟩))
  by_cases h3 : val r = 0 ∧ (val p ≠ 0 ∨ r.1 = 0 ∧ q.1 ≠ 0)
  · exact mem_union_right _ (mem_image.mpr ⟨(r,p,q),
      special_mem hr hp hq ht hu (by omega) h3.1 h3.2 (prim_cycle (prim_cycle hpr)),rfl⟩)
  apply mem_union_left
  apply mem_union_left
  apply mem_union_left
  by_cases e : val p = 0
  · have e2 : val q = 0 := by tauto
    have e3 : val r = 0 := by omega
    have hne : p.1 ≠ 0 ∧ q.1 ≠ 0 ∧ r.1 ≠ 0 := by tauto
    exact mem_union_right _ (mem_product.mpr ⟨left_mem hp e hne.1,
      mem_product.mpr ⟨left_mem hq e2 hne.2.1,left_mem hr e3 hne.2.2⟩⟩)
  · have e3 : val r ≠ 0 := by tauto
    have e2 : val q ≠ 0 := by tauto
    have hx := nz_val hp ht e
    have hy := nz_val hq hu e2
    have hh := factors_mem r (nz_val hr hv e3)
    rw [show val r = -(val p + val q) by omega] at hh
    exact mem_union_left _ (mem_biUnion.mpr ⟨(val p,val q),mem_product.mpr ⟨hx,hy⟩,
      mem_product.mpr ⟨factors_mem p hx,mem_product.mpr ⟨factors_mem q hy,hh⟩⟩⟩)

def pack (z : Vec × Vec) : Triple :=
  ((z.1.1,z.2.1),(z.1.2.1,z.2.2.1),(z.1.2.2,z.2.2.2))

lemma count_pool (F : Finset Vec) (hf : ∀ a ∈ F, inside T U V a ∧ a ≠ 0 ∧ primitive a)
    (ht : T*A = X) (hu : U*B = X) (hv : V*C = X) :
    incidences (box A B C) F ≤ (pool A B C T U V X).card := by
  let s := (F ×ˢ box A B C).filter fun z => dot z.1 z.2 = 0
  have ec : incidences (box A B C) F = s.card := by
    simp only [incidences, plane, s, card_filter, sum_product]
  rw [ec]
  apply card_le_card_of_injOn pack
  · rintro ⟨a,n⟩ h
    obtain ⟨hm,he⟩ := mem_filter.mp h
    obtain ⟨ha,hn⟩ := mem_product.mp hm
    obtain ⟨hi,hne,hpr⟩ := hf a ha
    obtain ⟨h1,h2,h3⟩ := (box_iff ..).mp hn
    exact pool_mem (p := (a.1,n.1)) (q := (a.2.1,n.2.1)) (r := (a.2.2,n.2.2))
      ⟨hi.1,h1⟩ ⟨hi.2.1,h2⟩ ⟨hi.2.2,h3⟩ ht hu hv he ((coords_ne a).mp hne) hpr
  · rintro ⟨⟨x,y,z⟩,⟨l,m,n⟩⟩ _ ⟨⟨x',y',z'⟩,⟨l',m',n'⟩⟩ _ h
    simp only [pack, Prod.mk.injEq] at h ⊢
    tauto

lemma union_bound {α : Type} [DecidableEq α] {s t : Finset α}
    (hs : (s.card : ℝ) ≤ A) (ht : (t.card : ℝ) ≤ B) : ((s ∪ t).card : ℝ) ≤ A+B := by
  exact (show ((s ∪ t).card : ℝ) ≤ (s.card : ℝ) + t.card by
    exact_mod_cast card_union_le s t).trans (add_le_add hs ht)

lemma product_bound {α β : Type} {s : Finset α} {t : Finset β}
    (hs : (s.card : ℝ) ≤ A) (ht : (t.card : ℝ) ≤ B) : ((s ×ˢ t).card : ℝ) ≤ A*B := by
  rw [card_product, Nat.cast_mul]
  exact mul_le_mul hs ht (by positivity) (le_trans (by positivity) hs)

lemma family_bound {α β : Type} [DecidableEq β] {s : Finset α} {f : α → Finset β}
    (hs : (s.card : ℝ) ≤ A) (hb : 0 ≤ B) (ht : ∀ i, ((f i).card : ℝ) ≤ B) :
    ((s.biUnion f).card : ℝ) ≤ A * B := by
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum]
  exact (sum_le_sum (fun i _ => ht i)).trans (by
    rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hs hb)

lemma dense_bound (hx : 0 ≤ X) (xx : X^2 = 4*W) (hd : divisorBound X d) :
    ((dense X).card : ℝ) ≤ 128 * W * (d : ℝ)^3 := by
  unfold dense
  refine (family_bound (B := (2*(d:ℝ)) * (2*d * (2*d)))
    (product_bound (nz_card hx) (nz_card hx)) (by positivity)
    (fun p => product_bound (factors_card hd p.1)
      (product_bound (factors_card hd p.2) (factors_card hd (-(p.1+p.2)))))).trans ?_
  linear_combination 32 * (d:ℝ)^3 * xx

lemma right_card (ha : 1 ≤ A) : ((rightFree A).card : ℝ) ≤ 3*A := by
  simpa [rightFree] using side_card ha
lemma left_card (ht : 1 ≤ T) : ((leftFree T).card : ℝ) ≤ 2*T := by
  simpa [leftFree] using nz_card (show 0 ≤ T by linarith)
lemma units_card : (units.card : ℝ) ≤ 2 := by exact_mod_cast (show units.card ≤ 2 by decide)

lemma d_one (hx : 1 ≤ X) (hd : divisorBound X d) : 1 ≤ (d : ℝ) := by
  have hh : 1 ≤ d := by simpa using hd 1 (by decide) (by simpa)
  exact_mod_cast hh

lemma special_bound (ha : 9 ≤ A) (hb : 9 ≤ B) (hc : 9 ≤ C)
    (ht : 1 ≤ T) (hu : 1 ≤ U) (hv : 1 ≤ V) (hta : T*A = X)
    (habc : A*B*C = W) (htuv : T*U*V = 4*X)
    (hx : 16 ≤ X) (xx : X^2 = 4*W) (hd : divisorBound X d) :
    ((special A B T U V X).card : ℝ) ≤ 314 * W * (d : ℝ)^3 := by
  have a : 1 ≤ A := by linarith
  have b : 1 ≤ B := by linarith
  have h0 : 0 ≤ X := by linarith
  have hw : 0 ≤ W := by nlinarith [sq_nonneg X]
  have ax : A ≤ X := by nlinarith
  have tx : 4*T ≤ X := by nlinarith
  have uv : U*V ≤ 4*X := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ U*V by positivity)]
  have ab : 9*(A*B) ≤ W := by
    rw [← habc, mul_comm 9]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have h1 : (2*X) * ((3*A + 2*T) * (2*(d:ℝ) * (2*d))) ≤ 120 * W * (d:ℝ)^2 := by
    have h : 8*X*(3*A+2*T) ≤ 120*W := by
      nlinarith only [xx,mul_le_mul_of_nonneg_left ax h0,mul_le_mul_of_nonneg_left tx h0,hw]
    convert mul_le_mul_of_nonneg_right h (sq_nonneg (d:ℝ)) using 1
    ring
  have h2 : 3*A * (2*U * (2*V)) ≤ 192*W := by
    nlinarith only [xx, mul_le_mul ax uv (by positivity) h0]
  have h3 : 3*A * (3*B * 2) ≤ 2*W := by linarith
  have h4 : 1 ≤ (d:ℝ) := d_one (by linarith) hd
  have h5 : (d:ℝ)^2 ≤ (d:ℝ)^3 := by nlinarith [mul_nonneg (sq_nonneg (d:ℝ)) (sub_nonneg.mpr h4)]
  have h6 : 1 ≤ (d:ℝ)^3 := one_le_pow₀ h4
  unfold special
  refine (union_bound (union_bound (family_bound
    (B := (3*A+2*T)*(2*(d:ℝ)*(2*d))) (nz_card h0) (by positivity)
    (fun x => product_bound (union_bound (right_card a) (left_card ht))
      (product_bound (factors_card hd x) (factors_card hd (-x)))))
    (product_bound (right_card a) (product_bound (left_card hu) (left_card hv))))
    (product_bound (right_card a) (product_bound (right_card b) units_card))).trans ?_
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left h5 hw,mul_le_mul_of_nonneg_left h6 hw]

lemma image_bound {α β : Type} [DecidableEq β] (f : α → β) {s : Finset α}
    (hs : (s.card : ℝ) ≤ A) : ((s.image f).card : ℝ) ≤ A :=
  (Nat.cast_le.mpr card_image_le).trans hs

lemma pool_bound (ha : 9 ≤ A) (hb : 9 ≤ B) (hc : 9 ≤ C)
    (ht : 1 ≤ T) (hu : 1 ≤ U) (hv : 1 ≤ V) (hta : T*A = X) (hub : U*B = X)
    (hvc : V*C = X) (habc : A*B*C = W) (htuv : T*U*V = 4*X)
    (hx : 16 ≤ X) (xx : X^2 = 4*W) (hd : divisorBound X d) :
    ((pool A B C T U V X).card : ℝ) ≤ 1078 * W * (d : ℝ)^3 := by
  have p := special_bound ha hb hc ht hu hv hta habc htuv hx xx hd
  have q := special_bound hb hc ha hu hv ht hub (by linarith : B*C*A = W)
    (by linarith : U*V*T = 4*X) hx xx hd
  have r := special_bound hc ha hb hv ht hu hvc (by linarith : C*A*B = W)
    (by linarith : V*T*U = 4*X) hx xx hd
  have hw : 0 ≤ W := by nlinarith [sq_nonneg X]
  have hm : 1 ≤ (d:ℝ)^3 := one_le_pow₀ (d_one (by linarith) hd)
  have hf : 2*T*(2*U*(2*V)) ≤ 8*W := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ X by linarith)]
  unfold pool
  refine (union_bound (union_bound (union_bound (union_bound
    (dense_bound (by linarith) xx hd)
    (product_bound (left_card ht) (product_bound (left_card hu) (left_card hv)))) p)
    (image_bound cycle3 q)) (image_bound (cycle3 ∘ cycle3) r)).trans ?_
  linarith only [hf,mul_le_mul_of_nonneg_left hm hw]

lemma big_cut (h : ordered A B C) : 16 ≤ cut A B C ∧ (cut A B C)^2 = 4*vol A B C := by
  obtain ⟨hc,hb,ha⟩ := h
  have hW : 9*9*9 ≤ vol A B C := by
    unfold vol
    have hb9 : 9 ≤ B := by linarith
    have ha9 : 9 ≤ A := by linarith
    gcongr
  have h0 : 0 ≤ vol A B C := by linarith
  have hh := Real.sq_sqrt h0
  unfold cut
  constructor
  · nlinarith [Real.sqrt_nonneg (vol A B C)]
  · rw [mul_pow, hh]; ring

theorem balanced (A B C : ℝ) (d : ℕ) (h : ordered A B C)
    (hd : divisorBound (cut A B C) d) (hbal : A ≤ 4*B*C) :
    ∃ F : Finset Vec, certificate A B C d F ∧
      (incidences (box A B C) F : ℝ) ≤ 1078 * vol A B C * (d:ℝ)^3 ∧
      (∀ a ∈ F, -a ∈ F) := by
  classical
  obtain ⟨hx,xx⟩ := big_cut h
  obtain ⟨hc,hbc,hab⟩ := h
  have ha : 9 ≤ A := by linarith
  have hb : 9 ≤ B := by linarith
  let X := cut A B C
  let T := X / A
  let U := X / B
  let V := X / C
  have hax : A ≤ X := by
    unfold vol at xx
    dsimp [X]
    nlinarith [mul_le_mul_of_nonneg_left hbal (by linarith : 0 ≤ A)]
  have ht : 1 ≤ T := (one_le_div (by linarith : 0 < A)).mpr hax
  have hu : 1 ≤ U := (one_le_div (by linarith : 0 < B)).mpr (hab.trans hax)
  have hv : 1 ≤ V := (one_le_div (by linarith : 0 < C)).mpr (hbc.trans (hab.trans hax))
  have hta : T*A = X := div_mul_cancel₀ X (by linarith)
  have hub : U*B = X := div_mul_cancel₀ X (by linarith)
  have hvc : V*C = X := div_mul_cancel₀ X (by linarith)
  have hw : 0 < vol A B C := by unfold vol; positivity
  have hprod : T*U*V = 4*X := by
    apply mul_right_cancel₀ hw.ne'
    calc
      _ = (T*A)*(U*B)*(V*C) := by unfold vol; ring
      _ = X^2*X := by rw [hta,hub,hvc]; ring
      _ = _ := by rw [show X^2 = 4 * vol A B C from xx]; ring
  let F := (box T U V).filter fun a => a ≠ 0 ∧ primitive a
  have hf (a : Vec) (hm : a ∈ F) : inside T U V a ∧ a ≠ 0 ∧ primitive a :=
    ⟨(box_iff ..).mp (mem_filter.mp hm).1, (mem_filter.mp hm).2⟩
  have hi : (incidences (box A B C) F : ℝ) ≤ 1078 * vol A B C * (d:ℝ)^3 :=
    (Nat.cast_le.mpr (count_pool F hf hta hub hvc)).trans
      (pool_bound ha hb hc ht hu hv hta hub hvc rfl hprod hx xx hd)
  have hs : ∀ a ∈ F, -a ∈ F := by
    intro a hm
    obtain ⟨hr,hn,hp⟩ := hf a hm
    refine mem_filter.mpr ⟨(box_iff ..).mpr ?_, neg_ne_zero.mpr hn, ?_⟩
    · simpa [inside] using hr
    · intro k h1 h2 h3
      exact hp k (by simpa using h1) (by simpa using h2) (by simpa using h3)
  refine ⟨F, ⟨?_, ?_, ?_, hi.trans ?_, ?_⟩, hi, hs⟩
  · intro a hm
    obtain ⟨hr,hn,hp⟩ := hf a hm
    exact ⟨hn,hp,by simpa only [ranges, hbal, ↓reduceIte] using hr⟩
  · intro n hn
    obtain ⟨a,hr,hnz,hp,he⟩ := collision ht hu hv hta hub hvc hprod (lt_of_lt_of_le (by norm_num : (1:ℝ) < 16) hx) n hn
    exact ⟨a,mem_filter.mpr ⟨(box_iff ..).mpr hr,hnz,hp⟩,he⟩
  · refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ((box_card ht hu hv).trans ?_)
    rw [hprod]
    dsimp [X,cut]
    exact le_of_eq (by ring)
  · gcongr; norm_num
  · intro e; linarith

/- In the long direction select one representative of each distinct finite section. -/
lemma representatives (s G : Finset Vec) :
    ∃ F : Finset Vec, F ⊆ G ∧ Set.InjOn (plane s) (↑F : Set Vec) ∧
      ∀ a ∈ G, ∃ b ∈ F, plane s b = plane s a := by
  classical
  let rep (p : Finset Vec) : Vec :=
    if h : ∃ a ∈ G, plane s a = p then h.choose else 0
  have hr (a : Vec) (ha : a ∈ G) :
      rep (plane s a) ∈ G ∧ plane s (rep (plane s a)) = plane s a := by
    have h : ∃ b ∈ G, plane s b = plane s a := ⟨a,ha,rfl⟩
    dsimp [rep]
    simp only [h, ↓reduceDIte]
    exact h.choose_spec
  refine ⟨G.image (fun a => rep (plane s a)), ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact (hr a ha).1
  · intro b hb c hc he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨a',ha',rfl⟩ := mem_image.mp hc
    exact congrArg rep ((hr a ha).2.symm.trans (he.trans (hr a' ha').2))
  · intro a ha
    exact ⟨_, mem_image_of_mem _ ha,(hr a ha).2⟩

lemma same_kernel {a b : Vec} (ha : a.1 = 0) (hb : b.1 = 0) (hn : a ≠ 0)
    (he : a.2.1*b.2.2 - a.2.2*b.2.1 = 0) (z : Vec) (hz : dot a z = 0) :
    dot b z = 0 := by
  simp only [dot,ha,hb,zero_mul,zero_add] at hz ⊢
  rcases ((coords_ne _).mp hn).resolve_left (not_not.mpr ha) with h | h
  · apply (mul_eq_zero.mp (show a.2.1 * (b.2.1*z.2.1+b.2.2*z.2.2) = 0 from ?_)).resolve_left h
    linear_combination b.2.1 * hz + z.2.2 * he
  · apply (mul_eq_zero.mp (show a.2.2 * (b.2.1*z.2.1+b.2.2*z.2.2) = 0 from ?_)).resolve_left h
    linear_combination b.2.2 * hz - z.2.1 * he

lemma same_section (s : Finset Vec) {a b n : Vec} (ha : a.1 = 0) (hb : b.1 = 0)
    (hna : a ≠ 0) (hnb : b ≠ 0) (hn : ¬ (n.2.1 = 0 ∧ n.2.2 = 0))
    (h1 : dot a n = 0) (h2 : dot b n = 0) : plane s a = plane s b := by
  simp only [dot,ha,hb,zero_mul,zero_add] at h1 h2
  have he : a.2.1*b.2.2 - a.2.2*b.2.1 = 0 := by
    rcases not_and_or.mp hn with h | h
    · apply (mul_eq_zero.mp (show n.2.1*(a.2.1*b.2.2-a.2.2*b.2.1) = 0 from ?_)).resolve_left h
      linear_combination b.2.2 * h1 - a.2.2 * h2
    · apply (mul_eq_zero.mp (show n.2.2*(a.2.1*b.2.2-a.2.2*b.2.1) = 0 from ?_)).resolve_left h
      linear_combination a.2.1 * h2 - b.2.1 * h1
  ext z
  simp only [plane,mem_filter]
  exact and_congr_right fun _ =>
    ⟨same_kernel ha hb hna he z, same_kernel hb ha hnb (by linarith) z⟩

lemma axis_count (s F : Finset Vec) (hf : ∀ a ∈ F, a.1 = 0 ∧ a ≠ 0)
    (hinj : Set.InjOn (plane s) (↑F : Set Vec)) :
    incidences s F ≤ s.card + (s.filter fun n => n.2.1 = 0 ∧ n.2.2 = 0).card * F.card := by
  have hs : incidences s F = ∑ n ∈ s, (F.filter fun a => dot a n = 0).card := by
    simp only [incidences,plane,card_filter]
    rw [sum_comm]
  rw [hs]
  calc
    _ ≤ ∑ n ∈ s, (1 + (if n.2.1 = 0 ∧ n.2.2 = 0 then 1 else 0) * F.card) := by
      apply sum_le_sum
      intro n _
      split_ifs with h
      · simpa using (card_filter_le F (fun a => dot a n = 0)).trans (Nat.le_add_left _ 1)
      · simp only [zero_mul,add_zero]
        apply card_le_one.mpr
        intro a ha b hb
        obtain ⟨ha,h1⟩ := mem_filter.mp ha
        obtain ⟨hb,h2⟩ := mem_filter.mp hb
        exact hinj ha hb (same_section s (hf a ha).1 (hf b hb).1 (hf a ha).2 (hf b hb).2 h h1 h2)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← card_filter]; simp

lemma axis_box (A B C : ℝ) :
    ((box A B C).filter fun n => n.2.1 = 0 ∧ n.2.2 = 0).card ≤ (side A).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro n hn
    exact (mem_product.mp (mem_filter.mp hn).1).1
  · intro n hn m hm he
    obtain ⟨_,hn1,hn2⟩ := mem_filter.mp hn
    obtain ⟨_,hm1,hm2⟩ := mem_filter.mp hm
    exact Prod.ext he (Prod.ext (hn1.trans hm1.symm) (hn2.trans hm2.symm))

lemma thin_normal (hb : 9 ≤ B) (hc : 9 ≤ C) (n : Vec) (hn : inside A B C n) :
    ∃ a : Vec, inside 0 C B a ∧ a ≠ 0 ∧ primitive a ∧ dot a n = 0 := by
  by_cases h : n.2.1 = 0 ∧ n.2.2 = 0
  · exact reduce_normal (0,1,0) n
      (by norm_num [inside]; constructor <;> linarith) (by simp) (by simp [dot,h.1])
  · refine reduce_normal (0,n.2.2,-n.2.1) n ?_ ?_ ?_
    · simpa [inside] using And.intro hn.2.2 hn.2.1
    · intro e
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at e
      exact h ⟨e.2.2,e.2.1⟩
    · simp only [dot]; ring

theorem unbalanced (A B C : ℝ) (d : ℕ) (h : ordered A B C)
    (hd : divisorBound (cut A B C) d) (hl : 4*B*C < A) :
    ∃ F : Finset Vec, certificate A B C d F := by
  classical
  have hd1 := d_one (le_trans (by norm_num : (1:ℝ) ≤ 16) (big_cut h).1) hd
  obtain ⟨hc,hbc,hab⟩ := h
  have hb : 9 ≤ B := by linarith
  have ha : 1 ≤ A := by linarith
  have b : 1 ≤ B := by linarith
  have c : 1 ≤ C := by linarith
  have hw : 0 ≤ vol A B C := by unfold vol; positivity
  let G := (box 0 C B).filter fun a => a ≠ 0 ∧ primitive a
  obtain ⟨F,hF,hinj,hrep⟩ := representatives (box A B C) G
  have hf (a : Vec) (hm : a ∈ F) : legal A B C a ∧ a.1 = 0 := by
    obtain ⟨hr,hn,hp⟩ := mem_filter.mp (hF hm)
    have hr' := (box_iff ..).mp hr
    have h0 : a.1 = 0 := by simpa using hr'.1
    exact ⟨⟨hn,hp,by unfold ranges; split_ifs <;> [linarith; exact ⟨h0,hr'⟩]⟩, h0⟩
  have fc : (F.card : ℝ) ≤ 9*B*C := by
    have e : (side 0).card = 1 := by simp [side]
    refine (Nat.cast_le.mpr ((card_le_card hF).trans (card_filter_le _ _))).trans ?_
    rw [box,card_product,e,one_mul]
    exact (product_bound (side_card c) (side_card b)).trans (le_of_eq (by ring))
  have ic : (incidences (box A B C) F : ℝ) ≤ 54*vol A B C := by
    refine (Nat.cast_le.mpr (axis_count _ _ (fun a hm =>
      ⟨(hf a hm).2,(hf a hm).1.1⟩) hinj)).trans ?_
    rw [Nat.cast_add,Nat.cast_mul]
    have hs := (Nat.cast_le (α := ℝ)).mpr (axis_box A B C)
    exact (add_le_add (box_card ha b c) (mul_le_mul (hs.trans (side_card ha)) fc
      (by positivity) (by positivity))).trans (le_of_eq (by unfold vol; ring))
  refine ⟨F, fun a hm => (hf a hm).1, ?_, fc.trans ?_, ic.trans ?_, fun _ => ⟨fc,ic⟩⟩
  · intro n hn
    obtain ⟨a,hr,hne,hp,he⟩ := thin_normal hb hc n hn
    obtain ⟨a',hm,hq⟩ := hrep a (mem_filter.mpr ⟨(box_iff ..).mpr hr,hne,hp⟩)
    have hmem : n ∈ plane (box A B C) a' := by
      rw [hq]
      exact mem_filter.mpr ⟨(box_iff ..).mpr hn,he⟩
    exact ⟨a',hm,(mem_filter.mp hmem).2⟩
  · have hsq : (2*B*C)^2 ≤ vol A B C := by
      unfold vol
      nlinarith only [mul_le_mul_of_nonneg_right hl.le (by positivity : 0 ≤ B*C)]
    have hh := le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt hw).symm) (Real.sqrt_nonneg _)
    linarith [Real.sqrt_nonneg (vol A B C)]
  · have h3 : 1 ≤ (d:ℝ)^3 := one_le_pow₀ hd1
    nlinarith only [hw,mul_le_mul_of_nonneg_left h3 hw]

/-- An actual transversal of opposite normals, independent of the point to be covered. -/
def positiveDir (a : Vec) :=
  0 < a.1 ∨ (a.1 = 0 ∧ (0 < a.2.1 ∨ (a.2.1 = 0 ∧ 0 < a.2.2)))

lemma opposite (a : Vec) (ha : a ≠ 0) : positiveDir (-a) ↔ ¬positiveDir a := by
  rw [coords_ne] at ha
  simp only [positiveDir, Prod.fst_neg, Prod.snd_neg]
  omega

lemma opposite_dot (a n : Vec) : dot (-a) n = -dot a n := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg]
  ring

lemma halve (s F : Finset Vec) (hne : ∀ a ∈ F, a ≠ 0) (hs : ∀ a ∈ F, -a ∈ F) :
    ∃ H : Finset Vec, H ⊆ F ∧ (∀ a ∈ F, a ∈ H ∨ -a ∈ H) ∧
      2 * H.card = F.card ∧ 2 * incidences s H = incidences s F := by
  classical
  let H := F.filter positiveDir
  let J := H.image Neg.neg
  have sub : H ⊆ F := filter_subset _ _
  have cov : ∀ a ∈ F, a ∈ H ∨ -a ∈ H := by
    intro a ha
    by_cases h : positiveDir a
    · exact Or.inl (mem_filter.mpr ⟨ha,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨hs a ha,(opposite a (hne a ha)).mpr h⟩)
  have decomp : H ∪ J = F := by
    ext a
    rw [mem_union]
    constructor
    · rintro (h | h)
      · exact sub h
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
        exact hs b (sub hb)
    · intro ha
      rcases cov a ha with h | h
      · exact Or.inl h
      · exact Or.inr (mem_image.mpr ⟨-a,h,neg_neg a⟩)
  have dis : Disjoint H J := by
    apply disjoint_left.mpr
    intro a ha hj
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact (opposite b (hne b (sub hb))).mp (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have eq : incidences s J = incidences s H := by
    unfold incidences J
    rw [sum_image (neg_injective.injOn)]
    apply sum_congr rfl
    intro a _
    simp only [plane, opposite_dot, neg_eq_zero]
  refine ⟨H,sub,cov,?_,?_⟩
  · have hj : J.card = H.card := card_image_of_injective _ neg_injective
    conv_rhs => rw [← decomp,card_union_of_disjoint dis,hj]
    rw [two_mul]
  · conv_rhs => rw [← decomp,incidences,sum_union dis]
    rw [two_mul]
    exact congrArg (incidences s H + ·) eq.symm

def Improved (A B C : ℝ) (d : ℕ) (F : Finset Vec) :=
  certificate A B C d F ∧ (F.card : ℝ) ≤ 108 * √(vol A B C) ∧
    (incidences (box A B C) F : ℝ) ≤ 539 * vol A B C * (d:ℝ)^3

theorem improved (A B C : ℝ) (d : ℕ) (h : ordered A B C)
    (hd : divisorBound (cut A B C) d) : ∃ F : Finset Vec, Improved A B C d F := by
  rcases le_or_gt A (4*B*C) with h1 | h2
  · obtain ⟨F,hF,hi,hs⟩ := balanced A B C d h hd h1
    obtain ⟨H,sub,hcov,hcard,hinc⟩ := halve (box A B C) F (fun a hm => (hF.1 a hm).1) hs
    have he : 2*(H.card : ℝ) = (F.card : ℝ) := by exact_mod_cast hcard
    have he' : 2*(incidences (box A B C) H : ℝ) = (incidences (box A B C) F : ℝ) := by
      exact_mod_cast hinc
    refine ⟨H,⟨fun a hm => hF.1 a (sub hm),?_,?_,?_,fun e => False.elim (not_lt.mpr h1 e)⟩,
      by linarith only [he,hF.2.2.1],by linarith only [he',hi]⟩
    · intro n hn
      obtain ⟨a,ha,hz⟩ := hF.2.1 n hn
      rcases hcov a ha with e | e
      · exact ⟨a,e,hz⟩
      · exact ⟨-a,e,by rw [opposite_dot,hz,neg_zero]⟩
    · exact (Nat.cast_le.mpr (card_le_card sub)).trans hF.2.2.1
    · exact (Nat.cast_le.mpr (by omega : incidences (box A B C) H ≤ incidences (box A B C) F)).trans
        hF.2.2.2.1
  · obtain ⟨F,hF⟩ := unbalanced A B C d h hd h2
    obtain ⟨fc,ic⟩ := hF.2.2.2.2 h2
    have hd1 := d_one (le_trans (by norm_num : (1:ℝ) ≤ 16) (big_cut h).1) hd
    obtain ⟨hc,hbc,hab⟩ := h
    have hb : 9 ≤ B := by linarith
    have ha : 9 ≤ A := by linarith
    have hw : 0 ≤ vol A B C := by unfold vol; positivity
    refine ⟨F,hF,fc.trans ?_,ic.trans ?_⟩
    · have hsq : (2*B*C)^2 ≤ vol A B C := by
        unfold vol
        nlinarith only [mul_le_mul_of_nonneg_right h2.le (by positivity : 0 ≤ B*C)]
      have hh := le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt hw).symm) (Real.sqrt_nonneg _)
      linarith [Real.sqrt_nonneg (vol A B C)]
    · have h3 : 1 ≤ (d:ℝ)^3 := one_le_pow₀ hd1
      nlinarith only [hw,mul_le_mul_of_nonneg_left h3 hw]

theorem target : Target := by
  intro A B C d h hd
  obtain ⟨F,hF,_⟩ := improved A B C d h hd
  exact ⟨F,hF⟩
end R09Cover72
