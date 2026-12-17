import Frozen
import EVInterface

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
noncomputable section

namespace R31Effective
open Row31 Row31.Ladder Row31.Phase Polynomial
open SkolemPositivity.Arithmetic.Roth.Positivity

/-- The anchor and the presentation are fixed *before* the quantifiers on k,m. -/
theorem start {d : Datum} (hl : live d = true) :
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : Fin s),
      Presented d β Q ∧ b ∈ dominantIndices β ∧
      (∀ i ∈ dominantIndices β, ‖phases β b i‖ = 1) ∧
      (∀ n : ℕ, 0 < n → Set.InjOn (fun i => phases β b i ^ n) ↑(dominantIndices β)) ∧
      ∀ k m, scale d ≤ k → price d < m → regularCut d ≤ m → test d (k,m) = true →
        (∀ i, (Q i).eval (m : ℂ) ≠ 0) ∧
        ‖∑ i ∈ dominantIndices β, (Q i).eval (m : ℂ) * phases β b i ^ m‖ *
          sep (scale d) ^ m ≤ 1 := by
  obtain ⟨s,β,Q,b,h,hb,_⟩ := persistent hl
  refine ⟨s,β,Q,b,h,hb,fun i _ => phase_unit h b hb i,?_,?_⟩
  · intro n hn i hi j hj eq
    change i ∈ dominantIndices β at hi
    change j ∈ dominantIndices β at hj
    simp only [phases,ite_eq_left hi,ite_eq_left hj,div_pow] at eq
    have he := (div_left_inj' (pow_ne_zero n ((sampled h).2.2.1 b))).mp eq
    obtain ⟨_,_,_,_,_,hu,_,_,hf,_⟩ := h
    exact power_injective hu hf hn he
  · intro k m hk hm hr ht
    have hs := (((test_iff d k m).mp ht).narrow hk hm).1.1
    obtain ⟨_,_,_,_,g,hg⟩ := hs
    rw [← part_eq h g, ← same_radius h g, norm_identity h hb, div_pow] at hg
    have hp := pow_pos (rho_pos (sampled h).1 (sampled h).2.2.1) m
    have hq := pow_pos (sep_pos (scale d)) m
    refine ⟨fun i => ?_,?_⟩
    · simpa only [Complex.ofReal_natCast] using after_regular h (Nat.cast_le.mpr hr) i
    · rw [le_div_iff₀ hq, mul_right_comm] at hg
      exact le_of_mul_le_mul_right (hg.trans (one_mul _).symm.le) hp

section Place
variable {K ι W : Type} [Field K] [DecidableEq ι] [DecidableEq W]
variable (v : AbsoluteValue K ℝ)

theorem natBound (m : ℕ) : v (m : K) ≤ (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,Nat.cast_succ]
    exact (v.add_le _ _).trans (add_le_add ih (map_one v).le)

def mass (p : K[X]) := ∑ j ∈ Finset.range (p.natDegree + 1), v (p.coeff j)

theorem polyBound {p : K[X]} {D m : ℕ} (hd : p.natDegree ≤ D) (hm : 1 ≤ m) :
    v (p.eval (m : K)) ≤ mass v p * (m : ℝ)^D := by
  rw [p.eval_eq_sum_range, mass, Finset.sum_mul]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [map_mul,map_pow]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (v.nonneg _) (natBound v m) j).trans
      (pow_le_pow_right₀ (by exact_mod_cast hm)
        ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hd))) (v.nonneg _)

def expSum (I : Finset ι) (p : ι → K[X]) (a : ι → K) (m : ℕ) :=
  ∑ i ∈ I, (p i).eval (m : K) * a i ^ m

/-- A genuine exceptional equation. Normalize at a maximal term b.
The face equation needs smallness only, even over a finite place. -/
theorem face {I J : Finset ι} (hj : J ⊆ I) (p : ι → K[X]) (a : ι → K)
    {b : ι} (hb : a b ≠ 0) {A D k m : ℕ} (hm : 1 ≤ m)
    (hcut : expSum I p a m = 0) (ht : tailPrice D (A,k) ≤ m)
    (hd : ∀ i ∈ I, (p i).natDegree ≤ D)
    (ha : ∑ i ∈ I, mass v (p i) ≤ (A : ℝ))
    (hg : ∀ i ∈ I \ J, v (a i) * sep k ^ 2 ≤ v (a b)) :
    v (expSum J p (fun i => a i / a b) m) * sep k ^ m < 1 := by
  let x := fun i => (p i).eval (m : K) * (a i / a b) ^ m
  have he : (∑ i ∈ I \ J, x i) + expSum J p (fun i => a i / a b) m = 0 := by
    change (∑ i ∈ I \ J, x i) + (∑ i ∈ J, x i) = 0
    rw [Finset.sum_sdiff hj]
    simp only [x,div_pow,← mul_div_assoc,← Finset.sum_div]
    rw [← expSum,hcut,zero_div]
  have hs := pow_pos (sep_pos k) m
  rw [eq_neg_of_add_eq_zero_right he,v.map_neg]
  apply lt_of_mul_lt_mul_right _ hs.le
  rw [one_mul, mul_assoc, ← sq, pow_right_comm]
  apply lt_of_le_of_lt _ (price_lt ht)
  apply le_trans (mul_le_mul_of_nonneg_right (v.sum_le _ _) (by positivity))
  have hc : (∑ i ∈ I \ J, mass v (p i)) ≤ (A : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun i _ _ => Finset.sum_nonneg fun _ _ => v.nonneg _)).trans ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have ho : v (a i / a b) * sep k ^ 2 ≤ 1 := by
    rw [map_div₀,div_mul_eq_mul_div, div_le_iff₀ (v.pos hb),one_mul]
    exact hg i hi
  dsimp only [x]
  rw [map_mul, map_pow, mul_assoc, ← mul_pow]
  exact (mul_le_of_le_one_right (v.nonneg _)
    (pow_le_one₀ (mul_nonneg (v.nonneg _) (sq_nonneg _)) ho)).trans
    (polyBound v (hd i (Finset.mem_sdiff.mp hi).1) hm)

/-- A finite separating set of places for an entire multiplicative subgroup. -/
def Detect (V : W → AbsoluteValue K ℝ) (S : Finset W) (G : Subgroup Kˣ) : Prop :=
  ∀ x ∈ G, (∀ w ∈ S, V w (x : K) = 1) → x = 1

def kerPlace (w : AbsoluteValue K ℝ) : Subgroup Kˣ where
  carrier := {x | w (x : K) = 1}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change w (x : K) = 1 at hx
    change w (y : K) = 1 at hy
    change w ((x * y : Kˣ) : K) = 1
    rw [Units.val_mul,map_mul,hx,hy,one_mul]
  inv_mem' := by
    intro x hx
    change w (x : K) = 1 at hx
    change w ((x⁻¹ : Kˣ) : K) = 1
    rw [Units.val_inv_eq_inv_val,map_inv₀,hx,inv_one]

/-- Works for arbitrarily many monomials returned by a cut. The cardinal
decrease applies to the entire subgroup, including all subsequent cuts. -/
theorem split {V : W → AbsoluteValue K ℝ} {S : Finset W} {G : Subgroup Kˣ}
    (det : Detect V S G) {I : Finset ι} (a : ι → Kˣ)
    (ha : ∀ i ∈ I, a i ∈ G) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (ne : a i ≠ a j) :
    ∃ w ∈ S, ∃ b ∈ I, ∃ J : Finset ι, b ∈ J ∧ J ⊂ I ∧
      (S.erase w).card < S.card ∧ Detect V (S.erase w) (G ⊓ kerPlace (V w)) ∧
      (∀ u ∈ J, a u / a b ∈ G ⊓ kerPlace (V w)) ∧
      ∀ u ∈ I \ J, V w (a u : K) < V w (a b : K) := by
  have hw : ∃ w ∈ S, V w (a i : K) ≠ V w (a j : K) := by
    by_contra! h
    apply ne
    apply div_eq_one.mp
    apply det _ (G.div_mem (ha _ hi) (ha _ hj))
    intro w hws
    rw [Units.val_div_eq_div_val,map_div₀,h w hws,div_self ((V w).pos (a j).ne_zero).ne']
  obtain ⟨w,hw,hd⟩ := hw
  obtain ⟨b,hb,hmax⟩ := I.exists_max_image (fun u => V w (a u : K)) ⟨i,hi⟩
  let J := I.filter fun u => V w (a u : K) = V w (a b : K)
  refine ⟨w,hw,b,hb,J,Finset.mem_filter.mpr ⟨hb,rfl⟩,⟨Finset.filter_subset _ _,?_⟩,
    Finset.card_erase_lt_of_mem hw,?_,?_,?_⟩
  · intro h
    exact hd ((Finset.mem_filter.mp (h hi)).2.trans (Finset.mem_filter.mp (h hj)).2.symm)
  · intro x hx h
    apply det _ hx.1
    intro t ht
    by_cases e : t = w
    · subst t; exact hx.2
    exact h _ (Finset.mem_erase.mpr ⟨e,ht⟩)
  · intro u hu
    obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hu
    refine ⟨G.div_mem (ha u hu) (ha b hb),?_⟩
    change V w ((a u / a b : Kˣ) : K) = 1
    rw [Units.val_div_eq_div_val,map_div₀,hv,div_self ((V w).pos (a b).ne_zero).ne']
  · intro u hu
    obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hu
    exact (hmax u hu).lt_of_ne fun e => hn (Finset.mem_filter.mpr ⟨hu,e⟩)

/-- A shift avoiding both an arbitrary nonzero specialization and -f. -/
theorem grid [CharZero K] (H : K[X]) (hH : H ≠ 0)
    (f c : K) (hc : c ≠ 0) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ H.natDegree + 2 ∧
      H.eval (c * i) ≠ 0 ∧ f + c * i ≠ 0 := by
  let y := fun i : Fin (H.natDegree + 2) => c * ((i.val+1 : ℕ) : K)
  have hy : Function.Injective y := by
    intro i j he
    apply Fin.ext
    exact Nat.succ.inj (Nat.cast_injective (mul_left_cancel₀ hc he))
  have hn : X + C f ≠ (0 : K[X]) := by
    intro h
    have e := congrArg (fun p : K[X] => p.coeff 1) h
    simp at e
  by_contra! h
  apply mul_ne_zero hH hn
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hy
  · intro i
    rw [eval_mul,eval_add,eval_X,eval_C,add_comm]
    exact or_iff_not_imp_left.mpr (h (i.val+1) (Nat.succ_pos _) i.isLt) |>.elim
      (fun a => mul_eq_zero.mpr (.inl a)) (fun a => mul_eq_zero.mpr (.inr a))
  · rw [natDegree_mul hH hn,natDegree_X_add_C,Fintype.card_fin]
    omega

theorem slower (k : ℕ) : sep (7*(k+1)) ^ 3 ≤ sep k := by
  let q := 7*(k+1)
  have h := sep_gt q
  have h2 : sep q ≤ 2 := (sep_anti (Nat.zero_le q)).trans (by norm_num [sep])
  have hh : sep q ^ 2 + sep q + 1 ≤ 7 := by nlinarith
  have hs : (sep q - 1) * 7 ≤ sep k - 1 := by
    simp only [sep,add_sub_cancel_left,q,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    field_simp
    linarith
  change sep q ^ 3 ≤ sep k
  linarith only [hs, mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h.le),
    show sep q ^ 3 - 1 = (sep q - 1)*(sep q ^ 2 + sep q + 1) by ring]

/-- Small original sum, large derivative. The quotient is one of the
coordinates of the logarithmic Gauss map on the shifted complement. -/
theorem gain {f z t : K} {s : ℝ} (hs : 2 < s)
    (hf : v f * s ^ 3 ≤ 1) (ht : v t * s ^ 3 ≤ 1)
    (hd : 1 < v z * s) (hg : f + t ≠ 0) :
    s < v (z / (f+t)) := by
  have hp : 0 < s := by linarith
  rw [map_div₀,lt_div_iff₀ (v.pos hg)]
  apply lt_of_mul_lt_mul_right _ hp.le
  apply lt_trans _ hd
  apply lt_of_mul_lt_mul_right _ hp.le
  have hb := mul_le_mul_of_nonneg_right (v.add_le f t) (pow_pos hp 3).le
  linarith only [hb,hf,ht,hs]

def euler (I : Finset ι) (e : ι → ℤ) (p : ι → K[X]) (a : ι → K) (m : ℕ) :=
  ∑ i ∈ I, (e i : K) * ((p i).eval (m : K) * a i ^ m)

omit [DecidableEq ι] in
/-- Translate Laurent support to put a monomial at the origin before
choosing an axis. Its Euler derivative has strictly smaller nonempty support.
This works over every place and does not need a prescribed intercept. -/
theorem derivative [CharZero K] (I : Finset ι) (e : ι → ℤ) (p : ι → K[X]) (a : ι → K)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (h0 : e i = 0) (h1 : e j ≠ 0)
    (hn : ∀ l ∈ I, p l ≠ 0) :
    let J := I.filter fun l => e l ≠ 0
    let q := fun l => C (e l : K) * p l
    J.Nonempty ∧ J.card < I.card ∧ (∀ l ∈ J, q l ≠ 0) ∧
      ∀ m, euler I e p a m = expSum J q a m := by
  let J := I.filter fun l => e l ≠ 0
  have hj' : J ⊆ I := Finset.filter_subset _ _
  refine ⟨⟨j,Finset.mem_filter.mpr ⟨hj,h1⟩⟩,
    Finset.card_lt_card ⟨hj',fun h => (Finset.mem_filter.mp (h hi)).2 h0⟩,?_,?_⟩
  · intro l hl
    obtain ⟨hl,he⟩ := Finset.mem_filter.mp hl
    exact mul_ne_zero (C_ne_zero.mpr (Int.cast_ne_zero.mpr he)) (hn l hl)
  · intro m
    unfold euler expSum
    rw [← Finset.sum_subset hj' (f := fun l => (e l : K) * ((p l).eval (m : K) * a l ^ m))
      (fun l hl hn' => by
        have h : e l = 0 := by_contra fun he => hn' (Finset.mem_filter.mpr ⟨hl,he⟩)
        simp [h])]
    simp only [eval_mul,eval_C,mul_assoc,J]

theorem alternative [CharZero K] (H : K[X]) (hH : H ≠ 0) {f z c : K} (hc : c ≠ 0)
    {k m : ℕ} (hf : v f * sep k ^ m ≤ 1)
    (hc' : v c * (H.natDegree + 2 : ℕ) * sep k ^ m ≤ 1)
    (hm : tailPrice 0 (2,7*(k+1)) ≤ m) :
    let s := sep (7*(k+1)) ^ m
    v z * s ≤ 1 ∨ ∃ i : ℕ, 1 ≤ i ∧ i ≤ H.natDegree + 2 ∧
      H.eval (c * i) ≠ 0 ∧ f + c * i ≠ 0 ∧ s < v (z / (f + c * i)) := by
  let s := sep (7*(k+1)) ^ m
  have hs : 2 < s := by simpa [s] using price_lt hm
  have hsq : s^3 ≤ sep k ^ m := by
    unfold s
    rw [pow_right_comm]
    exact pow_le_pow_left₀ (pow_nonneg (sep_pos _).le _) (slower k) m
  refine or_iff_not_imp_left.mpr fun hz => ?_
  obtain ⟨i,hi,hi',hcut,hg⟩ := grid H hH f c hc
  refine ⟨i,hi,hi',hcut,hg,gain v hs
    ((mul_le_mul_of_nonneg_left hsq (v.nonneg _)).trans hf) ?_ (lt_of_not_ge hz) hg⟩
  rw [map_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ((natBound v i).trans (Nat.cast_le.mpr hi'))
    (v.nonneg _)) hsq (by positivity) (mul_nonneg (v.nonneg _) (by positivity))).trans hc'

end Place

/-- The one-term leaf takes a polynomial lower bound, not a last-hit oracle. -/
theorem terminal {K : Type} [Field K] (v : AbsoluteValue K ℝ) {x u : K}
    {m A D k : ℕ} (hu : v u = 1) (hx : 1 ≤ v x * ((A : ℝ) * (m : ℝ)^D))
    (hm : tailPrice D (A,k) ≤ m) :
    1 < v (x * u ^ m) * sep k ^ m := by
  have h : 0 < v x := lt_of_le_of_ne (v.nonneg _) fun e => by
    rw [← e,zero_mul] at hx; exact one_pos.not_ge hx
  rw [map_mul,map_pow,hu,one_pow,mul_one]
  exact hx.trans_lt (mul_lt_mul_of_pos_left (price_lt hm) h)

def charge (R E L : ℕ) : ℕ := max ((8*R*E)^2) (4*R*L)

theorem charge_comp : Computable (fun p : ℕ × ℕ × ℕ => charge p.1 p.2.1 p.2.2) := by
  have h := Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 8) (Primrec.fst (β := ℕ × ℕ))) (Primrec.fst.comp Primrec.snd)
  exact (Primrec.nat_max.comp (Row31List.primrec_nat_pow.comp h (Primrec.const 2))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.fst)
      (Primrec.snd.comp Primrec.snd))).to_comp

theorem logRate (q : ℕ) : 1 / ((q : ℝ)+2) ≤ Real.log (sep q) := by
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (sep_pos q))
  apply le_of_eq
  have h : sep q = ((q : ℝ)+2)/((q : ℝ)+1) := by unfold sep; field_simp; ring
  rw [h,inv_div]; field_simp; ring

/-- R is degree times (q+2). L includes the entire returned integer.
The variable height slope has already been paid at rate 1/(4R). -/
theorem budget {R E L m : ℕ} (hR : 0 < R) (hm : charge R E L < m) :
    (E : ℝ) * Real.log m + L + (m : ℝ) / (4*R) < (m : ℝ)/R := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hm
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hm
  have hl : 4*(R : ℝ)*L < m := by exact_mod_cast h2
  have ha : 8*(R : ℝ)*E < Real.sqrt m :=
    Real.lt_sqrt_of_sq_lt (by exact_mod_cast h1)
  have hb := mul_lt_mul_of_pos_right ha (Real.sqrt_pos_of_pos hm')
  rw [Real.mul_self_sqrt hm'.le] at hb
  have hc := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hm')
  rw [Real.log_sqrt hm'.le] at hc
  have hd : 4*(R : ℝ)*E * Real.log m < m := by
    linarith only [hb,mul_le_mul_of_nonneg_left hc (show 0 ≤ 8*(R : ℝ)*E by positivity),
      show (0 : ℝ) ≤ 8*R*E by positivity]
  field_simp
  linarith

abbrev Drop := Prod.Lex (α := ℕ) (β := ℕ) (· < ·) (· < ·)

/-- The second coordinate can grow without bound when the first drops. -/
theorem walkLex {expand : ℕ →. Work} {hit : ℕ → ℕ → Prop}
    (valid : ℕ → Prop) (rank : ℕ → ℕ × ℕ)
    (step : ∀ n, valid n → ∃ t ∈ expand n,
      (∀ j ∈ t.2, valid j ∧ Drop (rank j) (rank n)) ∧
      ∀ m, t.1 ≤ m → hit n m → ∃ j ∈ t.2, hit j m)
    (l : List ℕ) (hl : ∀ n ∈ l, valid n) : Clears expand hit l := by
  have wf : WellFounded (InvImage Drop rank) :=
    InvImage.wf _ (Nat.lt_wfRel.wf.prod_lex Nat.lt_wfRel.wf)
  have one (n : ℕ) (hn : valid n) : ∀ r, Clears expand hit r → Clears expand hit (n :: r) := by
    induction n using wf.induction with
    | h n ih =>
      intro r hr a
      obtain ⟨t,ht,hnext,hcover⟩ := step n hn
      have tail : Clears expand hit (t.2 ++ r) :=
        clears_many hr (fun j hj => ih j (hnext j hj).2 (hnext j hj).1)
      obtain ⟨b,hb,hab,free⟩ := tail (max a t.1)
      refine ⟨b,PFun.mem_fix_iff.mpr (.inr ⟨(max a t.1,t.2 ++ r),?_,hb⟩),
        (le_max_left _ _).trans hab,?_⟩
      · exact Part.mem_map (fun u => Sum.inr (pushWork (a,n :: r) u)) ht
      intro i hi m hm hh
      rcases List.mem_cons.mp hi with rfl | h
      · obtain ⟨j,hj,hj'⟩ := hcover m ((le_max_right _ _).trans (hab.trans hm)) hh
        exact free j (List.mem_append_left _ hj) m hm hj'
      · exact free i (List.mem_append_right _ h) m hm hh
  have empty : Clears expand hit [] := by
    intro a
    exact ⟨a,PFun.mem_fix_iff.mpr (.inl (Part.mem_some _)),le_rfl,by simp⟩
  simpa only [List.append_nil] using clears_many (l := l) empty (fun i hi => one i (hl i hi))

def floorCost (d : Datum) := max (scale d) (max (price d) (regularCut d))
def beginWork (roots : Datum → List ℕ) (d : Datum) : Work :=
  (floorCost d,(seedWith roots d).2)

theorem junk (roots : Datum → List ℕ) (d : Datum) (h : live d = false)
    (expand : ℕ →. Work) :
    floorCost d ∈ PFun.fix (walkStep expand) (beginWork roots d) := by
  have e : beginWork roots d = (floorCost d,[]) := by simp [beginWork,seedWith,h]
  rw [e]
  exact PFun.mem_fix_iff.mpr (.inl (Part.mem_some _))

/-- Explicit program extraction. This lemma has local arithmetic premises. -/
theorem cutoff {expand : ℕ →. Work} (hex : Partrec expand)
    {roots : Datum → List ℕ} (hr : Computable roots)
    (valid : ℕ → Prop) (hit : ℕ → ℕ → Prop) (rank : ℕ → ℕ × ℕ)
    (hv : ∀ d, live d = true → ∀ j ∈ roots d, valid j)
    (hs : ∀ d, live d = true → ∀ m, floorCost d < m → test d (scale d,m) = true →
      ∃ j ∈ roots d, hit j m)
    (step : ∀ n, valid n → ∃ t ∈ expand n,
      (∀ j ∈ t.2, valid j ∧ Drop (rank j) (rank n)) ∧
      ∀ m, t.1 ≤ m → hit n m → ∃ j ∈ t.2, hit j m) :
    ∃ B : Datum → ℕ, Computable B ∧
      (∀ d, B d ∈ PFun.fix (walkStep expand) (beginWork roots d)) ∧
      ∀ d, live d = true → ∀ m, B d < m → test d (B d,m) = false := by
  have init : Computable (beginWork roots) :=
    (Primrec.nat_max.to_comp.comp scale_comp
      (Primrec.nat_max.to_comp.comp price_computable regularCut_comp)).pair
      (Computable.snd.comp (seedWith_comp hr))
  have term (d : Datum) := walkLex valid rank step (seedWith roots d).2 (by
    cases hl : live d with
    | false => simp [seedWith,hl]
    | true => simpa only [seedWith,hl,Bool.cond_true] using hv d hl) (floorCost d)
  choose B hb hle clear using term
  refine ⟨B,((walk_partrec hex).comp init).of_eq_tot hb,hb,?_⟩
  intro d hl m hm
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨j,hj,hitj⟩ := hs d hl m ((hle d).trans_lt hm)
    (test_mono ((le_max_left _ _).trans (hle d)) ht)
  exact clear d j (by simpa [seedWith,hl] using hj) m hm.le hitj


/-- Identical quantifiers on the consumer, with the witness exhibited twice. -/
theorem consume (B : Datum → ℕ) (hb : Computable B)
    (clear : ∀ d, live d = true → ∀ m, B d < m → test d (B d,m) = false) :
    Row31.PersistentLast ∧ SkolemPositivity.Statement :=
  ⟨⟨B,hb,clear⟩, Frozen.direct ⟨B,hb,clear⟩⟩

theorem movingSharp (M : ℕ) :
    live (Moving.datum M) = true ∧
      test (Moving.datum M) (M,M) = true ∧
      (∀ k, (∀ m, k < m → test (Moving.datum M) (k,m) = false) ↔ M ≤ k) := by
  obtain ⟨hl,h,_⟩ := Moving.witness M
  refine ⟨hl,(h M M).mpr rfl,fun k => ⟨fun a => le_of_not_gt fun ht => ?_,?_⟩⟩
  · exact Bool.false_ne_true ((a M ht).symm.trans ((h k M).mpr rfl))
  · exact fun hk m hm => Bool.eq_false_iff.mpr fun hit =>
      (hk.trans_lt hm).ne' ((h k m).mp hit)


namespace Code
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open CategoryTheory AlgebraicGeometry
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

def equation (n : ℕ) : EqPatch :=
  (n+1,[[(List.range (n+1),[(1,1)]),([], [(-1,1)])]])

def recipe (l : List Poly) : Recipe := [(0,[],[],l)]

abbrev Data := Coeff × ℕ × (List Poly × List Poly) × (List Poly × List Poly) ×
  List Coeff × List Poly × List Poly × ℕ

def packet (x : Data) : Input :=
  let c := x.2.2.2.2
  ((x.1,[(equation x.2.1,
      (recipe x.2.2.1.1,recipe x.2.2.1.2),
      (recipe x.2.2.2.1.1,recipe x.2.2.2.1.2),
      (c.1,true,[(recipe c.2.1,c.2.2.1)]))]),(1,(1,c.2.2.2+1)))

theorem recipe_comp : Computable recipe :=
  Computable.list_cons.comp ((Computable.const 0).pair ((Computable.const []).pair
    ((Computable.const []).pair Computable.id))) (Computable.const [])

theorem equation_comp : Computable equation :=
  Computable.succ.pair (Computable.list_cons.comp
    (Computable.list_cons.comp ((Primrec.list_range.to_comp.comp Computable.succ).pair
      (Computable.const [(1,1)])) (Computable.const [([], [(-1,1)])])) (Computable.const []))

theorem packet_comp : Computable packet := by
  let a := fun x : Data => x.2.2.1
  let b := fun x : Data => x.2.2.2.1
  let c := fun x : Data => x.2.2.2.2
  have ha : Computable a := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hb : Computable b := Computable.fst.comp
    (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hc : Computable c := Computable.snd.comp
    (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have pair (f : Data → List Poly × List Poly) (hf : Computable f) :
      Computable (fun x => (recipe (f x).1,recipe (f x).2)) :=
    (recipe_comp.comp (Computable.fst.comp hf)).pair (recipe_comp.comp (Computable.snd.comp hf))
  have hcc := Computable.snd.comp (Computable.snd.comp hc)
  have contact : Computable (fun x => ((c x).1,true,[(recipe (c x).2.1,(c x).2.2.1)])) :=
    (Computable.fst.comp hc).pair ((Computable.const true).pair
      (Computable.list_cons.comp ((recipe_comp.comp (Computable.fst.comp
        (Computable.snd.comp hc))).pair (Computable.fst.comp hcc)) (Computable.const [])))
  exact (Computable.fst.pair (Computable.list_cons.comp
    ((equation_comp.comp (Computable.fst.comp Computable.snd)).pair
      ((pair a ha).pair ((pair b hb).pair contact))) (Computable.const []))).pair
      ((Computable.const 1).pair ((Computable.const 1).pair (Computable.succ.comp
        (Computable.snd.comp hcc))))

theorem equation_spec {K : Type} [Field K] (n : ℕ) (β : K) (xs : List K) :
    (equation n).Holds β xs ↔ xs.length = n+1 ∧ xs.prod = 1 := by
  have he : (List.range xs.length).map (fun i => xs[i]?.getD 0) = xs := by
    apply List.ext_getElem
    · simp
    intro i hi hi'
    simp [hi']
  simp only [equation,EqPatch.Holds,List.mem_singleton,forall_eq]
  apply and_congr_right
  intro h
  rw [h] at he
  simp [Poly.eval,Coeff.eval,he,sub_eq_zero,← sub_eq_add_neg]

theorem recipe_spec {K : Type} [Field K] (l : List Poly) (β : K) (xs : List K) :
    (recipe l).eval β xs = {l.map (fun p => p.eval β xs)} := by
  ext z
  simp [recipe,Recipe.eval,Clause.eval]

theorem tolerance (x : Data) : 0 < (packet x).2.2.val := by
  simp only [packet,RatCode.val,OAI.NumberTheory.Transcendence.Effective.decodeRat]
  positivity

theorem selected {P : Problem} {α : P.K} {x : Data} {e : Cut} {C : ℤ}
    (enc : P.Encoded α (packet x)) (sol : P.Solved α e C) :
    e.1 = 0 ∧ P.b = 1 ∧ ∃ p, P.patches = [p] ∧
      (equation x.2.1).Encodes α p ∧
      (p.outside α e.2 : Set P.X).Nonempty ∧ P.Correct (P.exception α p e.2) C := by
  obtain ⟨_,hb,_,hp⟩ := enc
  obtain ⟨p,hi,_,hn,hc⟩ := sol
  cases he : P.patches with
  | nil => simp [he] at hi
  | cons p' ps =>
    rw [he] at hp hi
    simp only [packet,List.forall₂_cons,List.forall₂_nil_right_iff] at hp
    have hps : ps = [] := hp.2
    subst ps
    cases hidx : e.1 with
    | succ n => simp [hidx] at hi
    | zero =>
      simp only [hidx,List.getElem?_cons_zero,Option.some.injEq] at hi
      subst p'
      refine ⟨rfl,hb.symm,p,rfl,hp.1.1,?_,hc⟩
      by_contra hem
      apply hn
      rw [Problem.exception, Set.not_nonempty_iff_eq_empty.mp hem, Set.compl_empty]


theorem calls (h : solveSpec) :
    ∃ f : Data →. Cut × ℤ, Partrec f ∧ ∀ x (P : Problem) (α : P.K),
      P.Encoded α (packet x) → ∃ e C, (e,C) ∈ f x ∧ 0 < C ∧ e.1 = 0 ∧
        P.b = 1 ∧ ∃ p, P.patches = [p] ∧ (equation x.2.1).Encodes α p ∧
          (p.outside α e.2 : Set P.X).Nonempty ∧ P.Correct (P.exception α p e.2) C := by
  obtain ⟨f,hf,hs⟩ := h
  refine ⟨fun x => f (packet x),hf.comp packet_comp,?_⟩
  intro x P α he
  obtain ⟨e,C,hv,hC,hsol⟩ := hs _ P α he
  exact ⟨e,C,hv,hC,selected he hsol⟩

end Code

theorem controls : Frozen.NontrivialCase Frozen.good ∧ Frozen.Hyp Frozen.good ∧
    (¬ Frozen.Hyp Frozen.bad) ∧ test Frozen.good (1,1) = true ∧
    (∀ m : ℕ, 1 < m → test Frozen.good (1,m) = false) ∧
    test Frozen.good (0,1) = true :=
  ⟨Frozen.satisfier.1,Frozen.satisfier.2,Frozen.excluded,Frozen.boundary⟩

open Filter
open scoped Topology

/-- One formally nonzero coefficient of a proper cut, after grouping and
removing zero polynomials. All choices precede m, including the new tolerance.
The single-monomial branch has a root cutoff even when its polynomial moves. -/
theorem descend {K ι W : Type} [Field K] [CharZero K] [DecidableEq ι] [DecidableEq W]
    {V : W → AbsoluteValue K ℝ} {S : Finset W} {G : Subgroup Kˣ}
    (det : Detect V S G) {I : Finset ι} (hi : I.Nonempty) (a : ι → Kˣ)
    (ha : ∀ i ∈ I, a i ∈ G) (hinj : Set.InjOn a ↑I)
    (p : ι → K[X]) (hp : ∀ i ∈ I, p i ≠ 0) :
    (∃ M : ℕ, ∀ m ≥ M, expSum I p (fun i => (a i : K)) m ≠ 0) ∨
    ∃ w ∈ S, ∃ b ∈ I, ∃ J : Finset ι, b ∈ J ∧ J ⊂ I ∧
      (S.erase w).card < S.card ∧ Detect V (S.erase w) (G ⊓ kerPlace (V w)) ∧
      (∀ u ∈ J, a u / a b ∈ G ⊓ kerPlace (V w)) ∧
      ∃ A D k : ℕ, (∀ i ∈ I, (p i).natDegree ≤ D) ∧
        (∑ i ∈ I, mass (V w) (p i)) ≤ (A : ℝ) ∧
        (∀ i ∈ I \ J, V w (a i : K) * sep k ^ 2 ≤ V w (a b : K)) ∧
        ∀ m : ℕ, 1 ≤ m → tailPrice D (A,k) ≤ m →
          expSum I p (fun i => (a i : K)) m = 0 →
          V w (expSum J p (fun i => (a i : K) / (a b : K)) m) * sep k ^ m < 1 := by
  classical
  obtain ⟨i,hi⟩ := hi
  by_cases hs : ∀ j ∈ I, j = i
  · left
    have he : I = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi,hs⟩
    have hf : {m : ℕ | (m : K) ∈ (p i).roots.toFinset}.Finite :=
      (p i).roots.toFinset.finite_toSet.preimage (Nat.cast_injective.injOn)
    obtain ⟨N,hN⟩ := hf.bddAbove
    refine ⟨N+1,fun m hm => ?_⟩
    rw [he,expSum,Finset.sum_singleton]
    refine mul_ne_zero (fun hz => ?_) (pow_ne_zero _ (a i).ne_zero)
    exact (Nat.not_le.mpr hm) (hN (show (m : K) ∈ (p i).roots.toFinset from
      Multiset.mem_toFinset.mpr ((mem_roots (hp i hi)).mpr hz)))
  right
  push Not at hs
  obtain ⟨j,hj,hne⟩ := hs
  obtain ⟨w,hw,b,hb,J,hj',hsub,hdrop,hdet,hker,hlt⟩ :=
    split det a ha hj hi (fun h => hne (hinj hj hi h))
  obtain ⟨A,hA⟩ := exists_nat_gt (∑ i ∈ I, mass (V w) (p i))
  have ht : Tendsto sep atTop (𝓝 1) := by
    unfold sep
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hgap : ∀ᶠ k : ℕ in atTop, ∀ u ∈ I \ J, V w (a u : K) * sep k ^ 2 ≤ V w (a b : K) := by
    rw [eventually_all_finset]
    intro u hu
    have t := (tendsto_const_nhds (x := V w (a u : K))).mul (ht.pow 2)
    simp only [one_pow,mul_one] at t
    exact (t.eventually (gt_mem_nhds (hlt u hu))).mono fun _ h => le_of_lt h
  obtain ⟨k,hk⟩ := hgap.exists
  let D := I.sup fun u => (p u).natDegree
  have hd : ∀ u ∈ I, (p u).natDegree ≤ D := fun _ h => Finset.le_sup
    (f := fun u => (p u).natDegree) h
  exact ⟨w,hw,b,hb,J,hj',hsub,hdrop,hdet,hker,A,D,k,hd,hA.le,hk,fun _ hm ht' hc =>
    face (V w) hsub.1 p (fun i => (a i : K)) (a b).ne_zero hm hc ht' hd hA.le hk⟩


namespace Plane
open OAI.NumberTheory.EffectiveVojta

def mon (l : List ℕ) : Poly := [(l,[(1,1)])]
def linear : List Poly := [mon [],mon [0],mon [1]]
def plus : Poly := mon [] ++ mon [0] ++ mon [1]
def divisor : Poly :=
  mon [0,1,2,0] ++ mon [0,1,2,1] ++ mon [0,1,2,2]
def planeData : Code.Data :=
  ([(2,1),(-1,1),(1,1)],2,(linear ++ [plus],[mon []]),(linear,[mon []]),
    [[(2,1)]],linear,[divisor],959)
def query := Code.packet planeData

theorem parameters : query.2.1 = 1 ∧ query.2.2.val = 1 / 960 ∧
    query.1.2.length = 1 ∧ query.1.1.val = X^2 - X + 2 := by
  refine ⟨rfl,?_,rfl,?_⟩
  · norm_num [query,Code.packet,planeData,RatCode.val,
      OAI.NumberTheory.Transcendence.Effective.decodeRat]
  · norm_num [query,Code.packet,planeData,Coeff.val,
      OAI.NumberTheory.Transcendence.Effective.decodeCoeff,
      OAI.NumberTheory.Transcendence.Effective.decodeRat]
    rw [map_ofNat]
    ring

theorem values {K : Type} [Field K] (α z t : K) (hz : z ≠ 0) (ht : t ≠ 0) :
    let xs := [z,t,(z*t)⁻¹]
    (Code.equation 2).Holds α xs ∧
    (Code.recipe (linear ++ [plus])).eval α xs = {[1,z,t,1+z+t]} ∧
    (Code.recipe linear).eval α xs = {[1,z,t]} ∧
    (Code.recipe [mon []]).eval α xs = {[1]} ∧
    divisor.eval α [1,z,t] = z*t*(1+z+t) := by
  dsimp only
  rw [Code.equation_spec, Code.recipe_spec, Code.recipe_spec, Code.recipe_spec]
  simp [linear,plus,mon,divisor,Poly.eval,Coeff.eval,← mul_assoc,hz,ht,add_assoc]
  ring

/-- Avoid an enormous factorial evaluation. The input guard gives
24m ≤ n for n = skolemPeriod 3 * m + r. -/
theorem period (m r : ℕ) :
    24*m ≤ SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod 3 * m + r := by
  apply le_trans _ (Nat.le_add_right _ _)
  apply Nat.mul_le_mul_right
  exact Nat.factorial_le (show 4 ≤
    SkolemPositivity.Arithmetic.Roth.Subspace.torsionBound (Nat.factorial 3) by decide)

/-- Rational rate comparison for the fixed plane request, valid also for odd residues. -/
theorem normalized {m n : ℕ} (hm : 1 ≤ m) (hn : 24*m ≤ n) {x : ℝ}
    (hx : x ^ 2 * (2:ℝ)^n ≤ 7 * (4:ℝ)^m) :
    x * sep 3 ^ n ≤ 1 := by
  have hs : sep 3 ^ 2 ≤ (2:ℝ) := by norm_num [sep]
  have h24 : (4:ℝ) * (sep 3 ^ 2)^24 * 7 ≤ (2:ℝ)^24 := by norm_num [sep]
  have h7 : (7:ℝ) ≤ 7^m := le_self_pow₀ (by norm_num) (by omega)
  have hbound : 7 * (4:ℝ)^m * (sep 3 ^ 2)^n ≤ (2:ℝ)^n := by
    obtain ⟨l,he⟩ := Nat.exists_eq_add_of_le hn
    rw [he,pow_add,pow_add,pow_mul,pow_mul,← mul_assoc]
    apply mul_le_mul _ (pow_le_pow_left₀ (sq_nonneg _) hs l) (by positivity) (by positivity)
    calc
      _ ≤ (4 * (sep 3 ^ 2)^24 * 7)^m := by
        rw [mul_pow,mul_pow]
        simpa only [mul_assoc,mul_comm,mul_left_comm] using
          mul_le_mul_of_nonneg_right h7 (show 0 ≤ 4^m * ((sep 3^2)^24)^m by positivity)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h24 m
  have hh : (x * sep 3 ^ n)^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^n by positivity)
    rw [mul_pow,pow_right_comm (sep 3),mul_right_comm,one_mul]
    exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans hbound
  nlinarith

end Plane
end R31Effective
