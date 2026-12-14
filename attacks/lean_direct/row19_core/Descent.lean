import row19_core.Tuples

/-! Descent at the archive's printed cost. The two failed growth steps need not coincide. -/
open Finset ErdosSzemeredi ErdosSzemeredi.AbcStatement ErdosSzemeredi.Corollaries.SumProduct
open ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm
open scoped Classical Pointwise
noncomputable section
namespace Row19

theorem tower_mono (h : ℕ) : Monotone (tower h) := by
  induction h with
  | zero => exact monotone_id
  | succ h ih => exact fun _ _ e => Nat.pow_le_pow_right (by decide : 0 < 2) (ih e)

theorem tower_ge (h x : ℕ) : x ≤ tower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact le_trans ih Nat.lt_two_pow_self.le

theorem tower_grow (h x : ℕ) : tower h x + 1 ≤ tower h (x+1) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [tower, tower]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) ih

theorem tower_pay {h Z : ℕ} (hh : h ≤ Z) :
    2 ^ h * tower 9 Z ≤ tower 9 (Z+1) := by
  have step : 2 * tower 8 Z ≤ tower 8 (Z+1) := by
    change 2 * 2 ^ tower 7 Z ≤ 2 ^ tower 7 (Z+1)
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (tower_grow _ _)
  change 2 ^ h * 2 ^ tower 8 Z ≤ 2 ^ tower 8 (Z+1)
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := hh.trans (tower_ge 8 Z)
  omega

theorem chain_growth (s : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r) (h : ℕ) (hh : 1 ≤ h)
    (step : ∀ i, 1 ≤ i → i < h → r * s i ≤ s (i+1)) :
    s 1 * r^(h-1) ≤ s h := by
  induction h, hh using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h₀ := ih fun i hi he => step i hi (by omega)
    have h₁ := mul_le_mul_of_nonneg_left h₀ hr
    rw [Nat.add_sub_cancel, show r^k = r^(k-1) * r by rw [← pow_succ, Nat.sub_add_cancel hk]]
    exact le_trans (by linarith only [h₁]) (step k hk (by omega))

theorem loss_id {a : ℝ} (ha : 0 < a) {h n q : ℕ} (hh : 2 ≤ h)
    (hq : q = h * (h-1) * (n+1)) :
    a * (a * (a ^ h) ^ (-(1 / (q : ℝ)))) ^ (h-1) =
      a ^ ((h : ℝ) - 1 / ((n : ℝ)+1)) := by
  have h₁ : (1 : ℝ) < h := by exact_mod_cast (show 1 < h by omega)
  have hq' : (q : ℝ) = (h : ℝ) * (h - 1 : ℝ) * ((n : ℝ)+1) := by
    rw [hq]; push_cast [Nat.cast_sub (by omega : 1 ≤ h)]; rfl
  rw [← Real.rpow_natCast_mul ha.le]
  have add (x : ℝ) : a * a ^ x = a ^ (1+x) := by rw [Real.rpow_add ha, Real.rpow_one]
  rw [add, ← Real.rpow_mul_natCast ha.le, add]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one, hq']
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  have hm : (h : ℝ)-1 ≠ 0 := by linarith
  have hp : (h : ℝ) ≠ 0 := by linarith
  field_simp
  ring

variable {F : Type} [Field F]

def best (h : ℕ) (A : Finset F) : ℝ := max (#(sums h A) : ℝ) (#(prods h A) : ℝ)

theorem one_best {A : Finset F} (ha : A.Nonempty) (h : ℕ) : 1 ≤ best h A :=
  le_trans (by exact_mod_cast card_pos.mpr (sums_nonempty ha h) :
    (1 : ℝ) ≤ #(sums h A)) (le_max_left _ _)

theorem best_mono {A B : Finset F} (hab : A ⊆ B) (h : ℕ) : best h A ≤ best h B :=
  max_le_max (by exact_mod_cast card_le_card (sums_mono hab h))
    (by exact_mod_cast card_le_card (prods_mono hab h))

theorem descent_large {A : Finset F} (ha : A.Nonempty) {h n q : ℕ} (hh : 2 ≤ h)
    (hq : q = h * (h-1) * (n+1))
    (step : ∀ k l, 1 ≤ k → k < h → 1 ≤ l → l < h →
      (#A * #(sums k A) : ℝ) * ((#A : ℝ)^h) ^ (-(1 / (q : ℝ))) < #(A + sums k A) ∨
      (#A * #(prods l A) : ℝ) * ((#A : ℝ)^h) ^ (-(1 / (q : ℝ))) < #(A * prods l A)) :
    (#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ)+1)) ≤ best h A := by
  have ha' : (0 : ℝ) < #A := by exact_mod_cast card_pos.mpr ha
  let r := (#A : ℝ) * ((#A : ℝ)^h) ^ (-(1 / (q : ℝ)))
  have hr : 0 ≤ r := by unfold r; positivity
  rw [← loss_id ha' hh hq]
  by_cases hS : ∀ k, 1 ≤ k → k < h → r * #(sums k A) ≤ (#(sums (k+1) A) : ℝ)
  · have hm := chain_growth (fun k => #(sums k A)) r hr h (by omega) hS
    rw [sums_one] at hm
    exact le_trans hm (le_max_left _ _)
  push Not at hS
  obtain ⟨k,hk,hkh,hbad⟩ := hS
  have hP : ∀ l, 1 ≤ l → l < h → r * #(prods l A) ≤ (#(prods (l+1) A) : ℝ) := by
    intro l hl hlh
    rw [prod_step]
    rcases step k l hk hkh hl hlh with hs|hp
    · rw [sum_step] at hbad
      unfold r at hbad
      rw [mul_right_comm] at hbad
      exact False.elim (hs.asymm hbad)
    · unfold r
      rw [mul_right_comm]
      exact hp.le
  have hm := chain_growth (fun l => #(prods l A)) r hr h (by omega) hP
  rw [prods_one] at hm
  exact le_trans hm (le_max_right _ _)

theorem exponent_le (m h n : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ)+1)) ≤ (m : ℝ)^h := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (sub_le_self _ (by positivity))

theorem cutoff_index (h n d : ℕ) :
    10^9 * (h * (h-1) * (n+1))^2 + d ≤ 10^9 * h^4 * (n+1)^2 + d := by
  calc
    _ ≤ 10^9 * (h * h * (n+1))^2 + d := by gcongr; omega
    _ = _ := by ring

theorem price_ge (h n d : ℕ) : h ≤ 10^9 * h^4 * (n+1)^2 + d := by
  have hh : h ≤ h^4 := by
    by_cases h0 : h = 0
    · simp [h0]
    simpa using Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) (by decide : 1 ≤ 4)
  calc
    h ≤ h^4 := hh
    _ ≤ 10^9 * h^4 := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ 10^9 * h^4 * (n+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
    _ ≤ _ := Nat.le_add_right _ _

variable [NumberField F]

theorem descent_nonzero (three : ThreeSets) {h d n : ℕ} (hh : 2 ≤ h)
    (hd : Module.finrank ℚ F ≤ d) {A : Finset F} (ha : A.Nonempty) (hz : 0 ∉ A) :
    (#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ)+1)) ≤
      (tower 9 (10^9 * h^4 * (n+1)^2 + d) : ℝ) * best h A := by
  let q := h * (h-1) * (n+1)
  let Z := 10^9 * h^4 * (n+1)^2 + d
  have hq : 1 ≤ q := by
    have hp : 0 < h - 1 := by omega
    unfold q
    exact Nat.succ_le_of_lt (by positivity)
  have hA := card_pos.mpr ha
  by_cases small : #A^h < tower 9 (10^9 * q^2 + d)
  · have cut : #A^h ≤ tower 9 Z := small.le.trans (tower_mono _ (cutoff_index _ _ _))
    apply (exponent_le _ _ _ hA).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_best ha h))
    exact_mod_cast cut
  have large := le_of_not_gt small
  have hT : (1 : ℝ) ≤ tower 9 Z := by
    exact_mod_cast (show 1 ≤ tower 9 Z from
      le_trans (by omega : 1 ≤ h) ((price_ge h n d).trans (tower_ge 9 Z)))
  apply le_trans _ (le_mul_of_one_le_left (by linarith [one_best ha h]) hT)
  apply descent_large ha hh (q := q) rfl
  intro k l _ hkh _ hlh
  have H := three d (q-1) F hd A (sums k A) (prods l A) (#A^h) ha
    (sums_nonempty ha _) (prods_nonempty ha _) hz (prods_ne_zero hz _)
    (by simpa using Nat.pow_le_pow_right hA (show 1 ≤ h by omega))
    ((card_sums _ _).trans (Nat.pow_le_pow_right hA hkh.le))
    ((card_prods _ _).trans (Nat.pow_le_pow_right hA hlh.le))
    (by simpa only [Nat.sub_add_cancel hq] using large)
  have eq : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast Nat.sub_add_cancel hq
  simpa only [eq, Nat.cast_pow] using H

/-- The unmodified `ThreeSets` predicate entails the unmodified `ManyTerms` predicate. -/
theorem manyTerms_of_threeSets : ThreeSets → ManyTerms := by
  intro three h d n hh K _ _ hd A ha
  let B := A.erase 0
  let Z := 10^9 * h^4 * (n+1)^2 + d
  let e := (h : ℝ) - 1 / ((n : ℝ)+1)
  change (#A : ℝ)^e ≤ (tower 9 (Z+1) : ℝ) * best h A
  have pay : (2 : ℝ)^h * tower 9 Z ≤ (tower 9 (Z+1) : ℝ) := by
    exact_mod_cast tower_pay (price_ge h n d)
  have cost : (1 : ℝ) ≤ tower 9 (Z+1) := by
    exact_mod_cast (Nat.succ_pos Z).trans_le (tower_ge 9 (Z+1))
  have hm : #A ≤ #B + 1 := by
    unfold B
    by_cases h0 : (0 : K) ∈ A
    · rw [card_erase_add_one h0]
    · rw [erase_eq_of_notMem h0]; omega
  by_cases hb : B.Nonempty
  · have hb' := card_pos.mpr hb
    have le : (#A : ℝ) ≤ 2 * #B := by exact_mod_cast (show #A ≤ 2 * #B by omega)
    have he : 0 ≤ e := by
      have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
      have h₁ : 1 / ((n : ℝ)+1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
      unfold e; linarith
    have bound := descent_nonzero three (n := n) hh hd hb (notMem_erase _ _)
    have hB : 0 ≤ best h B := le_trans zero_le_one (one_best hb h)
    calc
      _ ≤ ((2 : ℝ) * #B)^e := Real.rpow_le_rpow (by positivity) le he
      _ = (2 : ℝ)^e * (#B : ℝ)^e := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ (2 : ℝ)^h * ((tower 9 Z : ℝ) * best h B) := by
        apply mul_le_mul _ bound (by positivity) (by positivity)
        simpa only [Nat.cast_ofNat, e] using exponent_le 2 h n (by decide)
      _ = ((2 : ℝ)^h * tower 9 Z) * best h B := by ring
      _ ≤ _ := mul_le_mul pay (best_mono (erase_subset _ _) h) hB (by positivity)
  · have hem := not_nonempty_iff_eq_empty.mp hb
    rw [hem, card_empty] at hm
    apply (exponent_le _ _ _ (card_pos.mpr ha)).trans
    have heq : #A = 1 := by have := card_pos.mpr ha; omega
    rw [heq, Nat.cast_one, one_pow]
    exact one_le_mul_of_one_le_of_one_le cost (one_best ha h)

theorem statement_iff_threeSets : ErdosSzemeredi.Statement ↔ ThreeSets :=
  ⟨And.left, fun h => ⟨h, manyTerms_of_threeSets h⟩⟩
end Row19
