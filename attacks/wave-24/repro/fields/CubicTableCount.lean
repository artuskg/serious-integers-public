import EmbeddedHermite

noncomputable section
namespace CubicTables
open Finset Module Polynomial ClassGroupsAndFields.CountingFields
open scoped Classical

abbrev Ω := AlgebraicClosure ℚ
abbrev Table := ℤ × ℤ × ℤ × ℤ

def ints (u : ℝ) : Finset ℤ := Icc (-⌊u⌋) ⌊u⌋

def nonzero (u : ℝ) : Finset ℤ := (ints u).erase 0

def box (R T : ℝ) : Finset Table :=
  nonzero (5*R^2/T) ×ˢ ints (7*R) ×ˢ ints (8*T) ×ˢ nonzero (7*T^2/R)

def realizes (F : Subfields) (t : Table) : Prop :=
  let (a,b,c,d) := t
  ∃ x : Ω, x ∈ F.1 ∧ x ∉ (⊥ : IntermediateField ℚ Ω) ∧
    x^3 = b*x^2 - (a : Ω)*c*x + (a : Ω)^2*d

private theorem int_price (u : ℝ) (hu : 0 ≤ u) :
    ((ints u).card : ℝ) ≤ 2*u+1 ∧ ((nonzero u).card : ℝ) ≤ 2*u := by
  have hf := Int.floor_nonneg.mpr hu
  have h0 : (0 : ℤ) ∈ ints u := mem_Icc.mpr ⟨by omega, hf⟩
  have hc : (ints u).card = 2*⌊u⌋.toNat+1 := by
    rw [ints, Int.card_Icc]
    omega
  rw [nonzero, card_erase_of_mem h0, hc, Nat.add_sub_cancel]
  have he : (⌊u⌋.toNat : ℝ) ≤ u := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hf]
    exact Int.floor_le u
  push_cast
  constructor <;> linarith

theorem box_card {R T : ℝ} (hR : 1 ≤ R) (hT : 1 ≤ T) :
    ((box R T).card : ℝ) ≤ 35700*R^2*T^2 := by
  have hr : 0 < R := by linarith
  have ht : 0 < T := by linarith
  have ha := (int_price (5*R^2/T) (by positivity)).2
  have hb : ((ints (7*R)).card : ℝ) ≤ 15*R :=
    (int_price _ (by positivity)).1.trans (by linarith)
  have hc : ((ints (8*T)).card : ℝ) ≤ 17*T :=
    (int_price _ (by positivity)).1.trans (by linarith)
  have hd := (int_price (7*T^2/R) (by positivity)).2
  simp only [box, card_product, Nat.cast_mul]
  refine (mul_le_mul ha (mul_le_mul hb (mul_le_mul hc hd (by positivity) (by positivity))
    (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  field_simp
  linarith

private theorem shared_root {F G : Subfields} (hf : finrank ℚ F.1 = 3)
    (hg : finrank ℚ G.1 = 3) {x : Ω} (hx : x ∈ F.1) (hy : x ∈ G.1)
    (hbot : x ∉ (⊥ : IntermediateField ℚ Ω)) : F = G := by
  have h : F.1 ⊓ G.1 ≤ F.1 := inf_le_left
  have hd := IntermediateField.finrank_dvd_of_le_right h
  rw [hf] at hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h' | h'
  · have he := IntermediateField.finrank_eq_one_iff.mp h'
    exact (hbot (he ▸ (show x ∈ F.1 ⊓ G.1 from ⟨hx, hy⟩))).elim
  · apply Subtype.ext
    exact (IntermediateField.eq_of_le_of_finrank_le h (hf.trans h'.symm).le).symm.trans
      (IntermediateField.eq_of_le_of_finrank_le inf_le_right (hg.trans h'.symm).le)

theorem three_fields (s : Finset Subfields) (hs : ∀ F ∈ s, finrank ℚ F.1 = 3)
    (t : Table) : (s.filter (fun F => realizes F t)).card ≤ 3 := by
  rcases t with ⟨a,b,c,d⟩
  let q : Polynomial Ω := C (b : Ω)*X^2 - C ((a : Ω)*c)*X + C ((a : Ω)^2*d)
  let P := X^3-q
  have hP : P.natDegree = 3 := by
    have hq : q.natDegree < 3 := by
      apply lt_of_le_of_lt (natDegree_add_le _ _)
      apply max_lt
      · apply lt_of_le_of_lt (natDegree_sub_le _ _)
        apply max_lt
        · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
        · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
      · rw [natDegree_C]; decide
    rw [show P = X^3-q from rfl, natDegree_sub_eq_left_of_natDegree_lt (by simpa using hq)]
    simp
  have hn : P ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hP]; decide)
  let S := s.filter (fun F => realizes F (a,b,c,d))
  have ex (F : Subfields) (hF : F ∈ S) : ∃ x : Ω, x ∈ F.1 ∧
      x ∉ (⊥ : IntermediateField ℚ Ω) ∧ x ∈ P.roots.toFinset := by
    obtain ⟨x,hx,hb,he⟩ := (mem_filter.mp hF).2
    refine ⟨x,hx,hb,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ?_)⟩
    simp [Polynomial.IsRoot,P,q,he]
  choose! f hf using ex
  refine (card_le_card_of_injOn f (t := P.roots.toFinset) (fun F h => (hf F h).2.2) ?_).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans hP.le))
  intro F hF G hG he
  exact shared_root (hs F (mem_filter.mp hF).1) (hs G (mem_filter.mp hG).1)
    (hf F hF).1 (by rw [he]; exact (hf G hG).1) (hf F hF).2.1

/-- A single bin after retaining all distinct shear tables. -/
theorem one_box (s : Finset Subfields) (hs : ∀ F ∈ s, finrank ℚ F.1 = 3)
    {R T : ℝ} (hR : 1 ≤ R) (hT : 1 ≤ T)
    (h : ∀ F ∈ s, T/(4*R) ≤ (((box R T).filter (realizes F)).card : ℝ)) :
    (s.card : ℝ) ≤ 428400 * (R/T) * (R^2*T^2) := by
  let B := box R T
  have he : (∑ F ∈ s, (B.filter (realizes F)).card) =
      ∑ t ∈ B, (s.filter (fun F => realizes F t)).card := by
    simp only [card_filter]
    rw [sum_comm]
  have hu : (∑ F ∈ s, (B.filter (realizes F)).card) ≤ B.card * 3 := by
    rw [he, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun t _ => three_fields s hs t
  have h1 : (s.card : ℝ) * (T/(4*R)) ≤ (B.card : ℝ)*3 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum h).trans ?_
    exact_mod_cast hu
  have hr : 0 < R := by linarith
  have ht : 0 < T := by linarith
  have h2 : (B.card : ℝ) ≤ 35700*R^2*T^2 := box_card hR hT
  field_simp at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_right h2 hr.le]

/-- i is the shorter length bin and k is the difference of length bins. -/
def supplies (F : Subfields) (i k : ℕ) : Prop :=
  (2 : ℝ)^k/4 ≤ (((box (2^i) (2^i*2^k)).filter (realizes F)).card : ℝ)

def mass (i k : ℕ) : ℝ := 16^i * 4^k

private theorem bin_card (s : Finset Subfields) (hs : ∀ F ∈ s, finrank ℚ F.1 = 3) (i k : ℕ) :
    ((s.filter (fun F => supplies F i k)).card : ℝ) ≤
      428400*(1/2 : ℝ)^k*mass i k := by
  have hi : 1 ≤ (2 : ℝ)^i := one_le_pow₀ (by norm_num)
  have hk : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
  have hr : 0 < (2 : ℝ)^i := by positivity
  apply le_trans (one_box _ (fun F h => hs F (mem_filter.mp h).1) hi (one_le_mul_of_one_le_of_one_le hi hk) ?_)
  · rw [mass, show (16 : ℝ) = 2^4 by norm_num, show (4 : ℝ) = 2^2 by norm_num,
      pow_right_comm (2 : ℝ) 4 i, pow_right_comm (2 : ℝ) 2 k, div_pow, one_pow]
    field_simp
    exact le_rfl
  · intro F h
    rw [show (2 : ℝ)^i * 2^k / (4*2^i) = 2^k/4 by field_simp]
    exact (mem_filter.mp h).2

private theorem mass_sum {Y : ℝ} (hy : 0 ≤ Y) (k : ℕ) (S : Finset ℕ)
    (h : ∀ i ∈ S, mass i k ≤ Y) : ∑ i ∈ S, mass i k ≤ 16/15*Y := by
  rcases eq_empty_or_nonempty S with he|hne
  · rw [he, sum_empty]; positivity
  let n := S.max' hne
  have sub : S ⊆ range (n+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hi))
  refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by unfold mass; positivity)).trans ?_
  have hmax := h n (max'_mem _ hne)
  simp only [mass, ← sum_mul, geom_sum_eq (by norm_num : (16 : ℝ) ≠ 1), pow_succ] at hmax ⊢
  linarith [show 0 < (4 : ℝ)^k by positivity]

private theorem slice_card (s : Finset Subfields) (hs : ∀ F ∈ s, finrank ℚ F.1 = 3)
    {Y : ℝ} (hy : 0 ≤ Y) (k : ℕ) (S : Finset ℕ) (h : ∀ i ∈ S, mass i k ≤ Y) :
    ((S.biUnion (fun i => s.filter (fun F => supplies F i k))).card : ℝ) ≤
      (1/2 : ℝ)^k*(428400*(16/15*Y)) := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun i _ => bin_card s hs i k)).trans ?_
  rw [← mul_sum, mul_comm 428400, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mass_sum hy k S h) (by norm_num)) (by positivity)

/-- The remaining geometric assertion. The predicate counts distinct
integer tables with an actual nonrational root in this embedded field. -/
def shearSupply (F : Subfields) : Prop :=
  ∃ i k : ℕ, mass i k ≤ 4 * ((NumberField.discr F.1).natAbs : ℝ)/9 ∧ supplies F i k

theorem linear_of_shear (X : ℝ) (hX : 1 ≤ X)
    (h : ∀ F ∈ Frozen.cubic X, shearSupply F) :
    ((Frozen.cubic X).ncard : ℝ) ≤ 2^19*X := by
  let s := (CubicFields.finite_cubic X).toFinset
  have hs (F : Subfields) (hf : F ∈ s) : F ∈ Frozen.cubic X :=
    (Set.Finite.mem_toFinset _).mp hf
  let Y := 4*X/9
  have hy : 0 ≤ Y := by unfold Y; linarith
  let J := range (⌊Y⌋₊+1)
  let S (k : ℕ) := J.filter (fun i => mass i k ≤ Y)
  let T (k : ℕ) := (S k).biUnion (fun i => s.filter (fun F => supplies F i k))
  have sub : s ⊆ J.biUnion T := by
    intro F hf
    obtain ⟨i,k,hb,ht⟩ := h F (hs F hf)
    have hb' : mass i k ≤ Y := hb.trans (by
      unfold Y
      gcongr
      exact (hs F hf).2)
    have hi : (i : ℝ) ≤ 16^i := by
      exact_mod_cast (Nat.lt_pow_self (n := i) (a := 16) (by decide)).le
    have hk : (k : ℝ) ≤ 4^k := by
      exact_mod_cast (Nat.lt_pow_self (n := k) (a := 4) (by decide)).le
    have hi' : (i : ℝ) ≤ Y :=
      (hi.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))).trans hb'
    have hk' : (k : ℝ) ≤ Y :=
      (hk.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))).trans hb'
    exact mem_biUnion.mpr ⟨k, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hk')),
      mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hi')),
        hb'⟩, mem_filter.mpr ⟨hf, ht⟩⟩⟩
  rw [Set.ncard_eq_toFinset_card _ (CubicFields.finite_cubic X)]
  refine (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  have hslice (k : ℕ) : ((T k).card : ℝ) ≤ (1/2 : ℝ)^k*(428400*(16/15*Y)) :=
    slice_card s (fun F hF => (hs F hF).1) hy k (S k) (fun _ hi => (mem_filter.mp hi).2)
  refine (sum_le_sum (fun k _ => hslice k)).trans ?_
  rw [← sum_mul]
  have hj : ∑ k ∈ J, (1/2 : ℝ)^k ≤ 2 := by
    rw [show J = range (⌊Y⌋₊+1) from rfl, geom_sum_eq (by norm_num : (1/2 : ℝ) ≠ 1)]
    have hq (z : ℝ) (hz : 0 ≤ z) : (z-1)/(1/2-1) ≤ 2 := by
      rw [show (1/2-1 : ℝ) = -(1/2) by norm_num, div_neg, div_div_eq_mul_div]
      linarith
    exact hq _ (by positivity)
  refine (mul_le_mul_of_nonneg_right hj (by positivity)).trans ?_
  unfold Y
  linarith

private theorem mem_ints {u : ℝ} {n : ℤ} (h : |(n : ℝ)| ≤ u) : n ∈ ints u := by
  have he : |n| ≤ ⌊u⌋ := Int.le_floor.mpr (by simpa using h)
  exact mem_Icc.mpr (abs_le.mp he)

private theorem interval (z H : ℝ) (hz : |z| ≤ H) :
    H ≤ ((Icc ⌈-H-z⌉ ⌊H-z⌋).card : ℝ) := by
  have h0 : ⌈-H-z⌉ ≤ (0 : ℤ) := Int.ceil_le.mpr (by
    push_cast
    linarith [(abs_le.mp hz).1])
  have h1 : (0 : ℤ) ≤ ⌊H-z⌋ := Int.le_floor.mpr (by
    push_cast
    linarith [(abs_le.mp hz).2])
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  have h0' : (⌈-H-z⌉ : ℝ) ≤ 0 := by exact_mod_cast h0
  have h1' : (0 : ℝ) ≤ ⌊H-z⌋ := by exact_mod_cast h1
  by_cases hh : H ≤ 1
  · linarith
  · linarith [Int.ceil_lt_add_one (-H-z), Int.lt_floor_add_one (H-z)]

/-- Pointwise geometric input with no count of fields, roots or tables.
The shift index lies in a signed closed interval. -/
def Reduced (F : Subfields) : Prop :=
  ∃ (i k : ℕ) (z H : ℝ) (a b : ℤ),
    let R := (2 : ℝ)^i
    let T := R * 2^k
    mass i k ≤ 4*((NumberField.discr F.1).natAbs : ℝ)/9 ∧
    |z| ≤ H ∧ (2 : ℝ)^k/4 ≤ H ∧ a ≠ 0 ∧ |(a : ℝ)| ≤ 5*R^2/T ∧
    ∀ n : ℤ, |z + n| ≤ H →
      ∃ (c d : ℤ) (x y : Ω),
        |((b+3*a*n : ℤ) : ℝ)| ≤ 7*R ∧ |(c : ℝ)| ≤ 8*T ∧ d ≠ 0 ∧ |(d : ℝ)| ≤ 7*T^2/R ∧
        x ∈ F.1 ∧ x ∉ (⊥ : IntermediateField ℚ Ω) ∧
        x^2 = -(a : Ω)*c + ((b+3*a*n : ℤ) : Ω)*x - (a : Ω)*y ∧ x*y = -(a : Ω)*d

theorem supply_of_reduced (F : Subfields) (h : Reduced F) : shearSupply F := by
  obtain ⟨i,k,z,H,a,b,hD,hz,hh,ha,ha',h⟩ := h
  let I := Icc ⌈-H-z⌉ ⌊H-z⌋
  have he (n : ℤ) (hn : n ∈ I) :
      ∃ c d : ℤ, (a,b+3*a*n,c,d) ∈
        (box (2^i) (2^i*2^k)).filter (realizes F) := by
    have hleft := Int.ceil_le.mp (mem_Icc.mp hn).1
    have hright := Int.le_floor.mp (mem_Icc.mp hn).2
    obtain ⟨c,d,x,y,hb,hc,hd,hd',hx,hn',hs,hp⟩ :=
      h n (abs_le.mpr ⟨by linarith, by linarith⟩)
    refine ⟨c,d,mem_filter.mpr ⟨?_,x,hx,hn',?_⟩⟩
    · exact mem_product.mpr ⟨mem_erase.mpr ⟨ha, mem_ints ha'⟩, mem_product.mpr
        ⟨mem_ints hb, mem_product.mpr ⟨mem_ints hc, mem_erase.mpr ⟨hd,mem_ints hd'⟩⟩⟩⟩
    · linear_combination x*hs - (a : Ω)*hp
  choose! c d ht using he
  refine ⟨i,k,hD,hh.trans ((interval z H hz).trans (Nat.cast_le.mpr ?_))⟩
  refine card_le_card_of_injOn (fun n => (a,b+3*a*n,c n,d n)) (fun n hn => ht n hn) ?_
  intro n _ m _ hm
  have heq : b+3*a*n = b+3*a*m := congrArg (fun t : Table => t.2.1) hm
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) ha) (add_left_cancel heq)

/-- All numerical and embedded-root costs are discharged. Only construction
of the reduced pointwise relations for individual fields is a premise. -/
theorem linear_of_reduced (X : ℝ) (hX : 1 ≤ X)
    (h : ∀ F ∈ Frozen.cubic X, Reduced F) :
    ((Frozen.cubic X).ncard : ℝ) ≤ 2^19*X :=
  linear_of_shear X hX fun F hf => supply_of_reduced F (h F hf)

end CubicTables
