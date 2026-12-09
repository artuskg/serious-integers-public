import Mathlib

open scoped BigOperators
open Finset

namespace Wave34

section Toric

theorem toric_modular_degree_eq (m c u g k q : ℕ)
    (hg : 0 < g) (hc : 0 < c) (hk : 0 < k) (hd : g ∣ u)
    (h1 : k ^ 2 * u = m * c) (h2 : k * g = c * q) :
    m = k * q * (u / g) ∧ m * g = k * q * u ∧
      m * g ^ 2 = c * q ^ 2 * u := by
  have H : m * c * g = k * q * u * c := calc
    m * c * g = k ^ 2 * u * g := by rw [h1]
    _ = (k * g) * k * u := by ring
    _ = k * q * u * c := by rw [h2]; ring
  have H' : m * g = k * q * u := by
    apply Nat.eq_of_mul_eq_mul_right hc
    calc
      m * g * c = m * c * g := by ring
      _ = k * q * u * c := H
  have hu : u / g * g = u := Nat.div_mul_cancel hd
  refine ⟨?_, H', ?_⟩
  · apply Nat.eq_of_mul_eq_mul_right hg
    calc
      m * g = k * q * u := H'
      _ = (k * q * (u / g)) * g := by rw [mul_assoc, mul_assoc, hu]; ring
  · calc
      m * g ^ 2 = (m * g) * g := by ring
      _ = k * q * u * g := by rw [H']
      _ = (k * g) * q * u := by ring
      _ = c * q ^ 2 * u := by rw [h2]; ring

theorem toric_optimal_degree_eq (m c u g k q : ℕ)
    (hg : 0 < g) (hc : 0 < c) (hk : 0 < k) (hd : g ∣ u)
    (h1 : k ^ 2 * u = m * c) (h2 : k * g = c * q) (hq : q = 1) :
    m * g ^ 2 = c * u ∧ g ^ 2 ∣ c * u ∧ m = c * u / g ^ 2 := by
  have H := (toric_modular_degree_eq m c u g k q hg hc hk hd h1 h2).2.2
  rw [hq, one_pow, mul_one] at H
  have hd' : g ^ 2 ∣ c * u := ⟨m, by rw [← H]; ring⟩
  refine ⟨H, hd', ?_⟩
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hg 2)
  calc
    m * g ^ 2 = c * u := H
    _ = (c * u / g ^ 2) * g ^ 2 := (Nat.div_mul_cancel hd').symm

theorem toric_exists_nontrivial_satisfier :
    ∃ m c u g k q : ℕ, m = 4 ∧ c = 8 ∧ u = 8 ∧ g = 4 ∧ k = 2 ∧ q = 1 ∧
      0 < g ∧ 0 < c ∧ 0 < k ∧ g ∣ u ∧ k ^ 2 * u = m * c ∧ k * g = c * q ∧
      m = k * q * (u / g) ∧ m * g ^ 2 = c * u := by
  exact ⟨4, 8, 8, 4, 2, 1, by decide⟩

theorem toric_family_exists_nontrivial_satisfier (t : ℕ) (ht : 1 ≤ t) :
    ∃ m c u g k q : ℕ, 4 < m ∧ 1 < g ∧ 0 < c ∧ 0 < k ∧ q = 1 ∧
      g ∣ u ∧ k ^ 2 * u = m * c ∧ k * g = c * q := by
  refine ⟨2 * (t + 2), 8, 4 * (t + 2), 4, 2, 1, ?_, by decide,
    by decide, by decide, rfl, ⟨t + 2, rfl⟩, ?_, by decide⟩
  · omega
  · ring

theorem toric_exists_counterexample_without_optimality :
    ∃ m c u g k q : ℕ, q = 2 ∧ 0 < g ∧ 0 < c ∧ 0 < k ∧ g ∣ u ∧
      k ^ 2 * u = m * c ∧ k * g = c * q ∧ m * g ^ 2 ≠ c * u := by
  exact ⟨8, 4, 8, 4, 2, 2, by decide⟩

theorem toric_exists_counterexample_without_key_hyp :
    ∃ m c u g k q : ℕ, q = 1 ∧ 0 < g ∧ 0 < c ∧ 0 < k ∧ g ∣ u ∧
      k * g = c * q ∧ k ^ 2 * u ≠ m * c ∧ m ≠ k * q * (u / g) := by
  exact ⟨5, 8, 8, 4, 2, 1, by decide⟩

end Toric

section Gluing

def gluingOrder (m : ℕ) : Subring (ℤ × ℤ) where
  carrier := {x | (m : ℤ) ∣ x.1 - x.2}
  zero_mem' := by change (m : ℤ) ∣ 0 - 0; simp
  one_mem' := by change (m : ℤ) ∣ 1 - 1; simp
  add_mem' := by
    intro a b ha hb
    change (m : ℤ) ∣ a.1 - a.2 at ha
    change (m : ℤ) ∣ b.1 - b.2 at hb
    change (m : ℤ) ∣ (a.1 + b.1) - (a.2 + b.2)
    convert dvd_add ha hb using 1 <;> ring
  neg_mem' := by
    intro a ha
    change (m : ℤ) ∣ a.1 - a.2 at ha
    change (m : ℤ) ∣ -a.1 - -a.2
    convert dvd_neg.mpr ha using 1 <;> ring
  mul_mem' := by
    intro a b ha hb
    change (m : ℤ) ∣ a.1 - a.2 at ha
    change (m : ℤ) ∣ b.1 - b.2 at hb
    change (m : ℤ) ∣ a.1 * b.1 - a.2 * b.2
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    refine ⟨x * b.1 + a.2 * y, ?_⟩
    calc
      a.1 * b.1 - a.2 * b.2 = (a.1 - a.2) * b.1 + a.2 * (b.1 - b.2) := by ring
      _ = _ := by rw [hx, hy]; ring

theorem gluingOrder_idempotent_denom (m d : ℕ) (hm : 2 ≤ m) (hd : 0 < d)
    (h : ((d : ℤ), (0 : ℤ)) ∈ gluingOrder m) : m ∣ d := by
  change (m : ℤ) ∣ (d : ℤ) - 0 at h
  rw [sub_zero] at h
  exact_mod_cast h

theorem gluingOrder_denom_attained (m : ℕ) (hm : 2 ≤ m) :
    ((m : ℤ), (0 : ℤ)) ∈ gluingOrder m ∧
      ∀ d : ℕ, 0 < d → ((d : ℤ), (0 : ℤ)) ∈ gluingOrder m → m ≤ d := by
  constructor
  · change (m : ℤ) ∣ (m : ℤ) - 0; simp
  · intro d hd h
    exact Nat.le_of_dvd hd (gluingOrder_idempotent_denom m d hm hd h)

theorem gluingOrder_no_nontrivial_idempotent (m : ℕ) (hm : 2 ≤ m)
    (e : ℤ × ℤ) (he : e ∈ gluingOrder m) (hi : e * e = e) :
    e = (0, 0) ∨ e = (1, 1) := by
  rcases e with ⟨a,b⟩
  change (m : ℤ) ∣ a - b at he
  have ha : a * a = a := congrArg Prod.fst hi
  have hb : b * b = b := congrArg Prod.snd hi
  have ha' : a * (a - 1) = 0 := by rw [mul_sub, mul_one, ha, sub_self]
  have hb' : b * (b - 1) = 0 := by rw [mul_sub, mul_one, hb, sub_self]
  have A : a = 0 ∨ a = 1 := by rcases mul_eq_zero.mp ha' with h|h <;> omega
  have B : b = 0 ∨ b = 1 := by rcases mul_eq_zero.mp hb' with h|h <;> omega
  have hn : ¬ (m : ℤ) ∣ (1 : ℤ) := by
    intro h
    have hn' : m ∣ 1 := by exact_mod_cast h
    have := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hn'
    omega
  rcases A with rfl|rfl <;> rcases B with rfl|rfl
  · exact Or.inl rfl
  · exfalso
    apply hn
    simpa using (dvd_neg.mpr he)
  · exfalso
    apply hn
    simpa using he
  · exact Or.inr rfl

theorem rankTwo_sturm_purity_bound (m M : ℕ) (a b : ℤ)
    (he : (a,b) ∈ gluingOrder m) (hab : a ≠ b)
    (ha : |a| ≤ (M : ℤ)) (hb : |b| ≤ (M : ℤ)) : m ≤ 2 * M := by
  change (m : ℤ) ∣ a - b at he
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hd : m ∣ (a - b).natAbs := by
    obtain ⟨z,hz⟩ := he
    rw [hz, Int.natAbs_mul]
    simp
  have hp : 0 < (a - b).natAbs := by
    by_contra hn
    have hz : (a - b).natAbs = 0 := by omega
    exact hne (Int.natAbs_eq_zero.mp hz)
  have hle := Nat.le_of_dvd hp hd
  have ht : |a - b| ≤ |a| + |b| := by
    simpa [sub_eq_add_neg] using abs_add_le a (-b)
  have hcast : ((a - b).natAbs : ℤ) = |a - b| := by
    rcases le_total 0 (a - b) with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  omega

theorem gluingOrder_exists_nontrivial_satisfier :
    (7, 0) ∈ gluingOrder 7 ∧ (7 : ℤ) ≠ 0 ∧
    |(7 : ℤ)| ≤ (7 : ℤ) ∧ |(0 : ℤ)| ≤ (7 : ℤ) ∧ 7 ≤ (2 * 7 : ℕ) ∧
    (1,1) ∈ gluingOrder 7 := by
  change ((7 : ℤ) ∣ 7 - 0) ∧ _ ∧ _ ∧ _ ∧ _ ∧ ((7 : ℤ) ∣ 1 - 1)
  decide

theorem gluingOrder_exists_counterexample_without_bound :
    ((1,0) : ℤ × ℤ) ∈ gluingOrder 1 ∧
    ((1,0) : ℤ × ℤ) * (1,0) = (1,0) ∧
    ((1,0) : ℤ × ℤ) ≠ (0,0) ∧ ((1,0) : ℤ × ℤ) ≠ (1,1) ∧
    ∀ m : ℕ, 2 < m → (1,1) ∈ gluingOrder m ∧ |(1 : ℤ)| ≤ 1 ∧ ¬ m ≤ 2 * 1 := by
  refine ⟨?_, by decide, by decide, by decide, ?_⟩
  · change (1 : ℤ) ∣ 1 - 0; decide
  · intro m hm
    refine ⟨?_, by decide, by omega⟩
    change (m : ℤ) ∣ 1 - 1; simp

-- Dropping membership breaks the denominator statement; dropping coordinate
-- bounds breaks purity even for a genuinely off-diagonal order element.
theorem gluingOrder_exists_counterexample_without_key_hyp :
    ¬ (2 : ℕ) ∣ 1 ∧ ¬ ((1,0) : ℤ × ℤ) ∈ gluingOrder 2 ∧
    (7,0) ∈ gluingOrder 7 ∧ (7 : ℤ) ≠ 0 ∧ ¬ (7 : ℕ) ≤ 2 * 1 := by
  change (¬ (2 : ℕ) ∣ 1) ∧ (¬ (2 : ℤ) ∣ 1 - 0) ∧
    ((7 : ℤ) ∣ 7 - 0) ∧ _ ∧ _
  decide

end Gluing

section Conservation

variable {V : Type*} [DecidableEq V] {W : V → Type*} [∀ v, Fintype (W v)]

def baseTerm (S : Finset V) (L : V → ℝ) (v : V) : ℝ :=
  if v ∈ S then L v else 0

noncomputable def coverTerm (S : Finset V) (e f : ∀ v, W v → ℕ)
    (L : V → ℝ) (δ : ∀ v, W v → ℝ) (D : ℕ) (v : V) : ℝ :=
  (∑ w : W v, ((if v ∈ S then (f v w : ℝ) * L v else 0) +
    ((e v w : ℝ) - 1 + δ v w) * (f v w : ℝ) * L v)) / (D : ℝ)

theorem tame_radical_disc_conservation (S : Finset V)
    (e f : ∀ v, W v → ℕ) (L : V → ℝ) (δ : ∀ v, W v → ℝ) (D : ℕ)
    (hD : 1 ≤ D) (he : ∀ v w, 1 ≤ e v w) (hf : ∀ v w, 1 ≤ f v w)
    (hs : ∀ v, ∑ w : W v, e v w * f v w = D)
    (hL : ∀ v, 0 ≤ L v) (hδ : ∀ v w, 0 ≤ δ v w) (v : V) :
    baseTerm S L v ≤ coverTerm S e f L δ D v ∧
    (v ∈ S →
      coverTerm S e f L δ D v - baseTerm S L v =
        (∑ w : W v, δ v w * (f v w : ℝ) * L v) / (D : ℝ)) ∧
    (v ∉ S →
      coverTerm S e f L δ D v - baseTerm S L v =
        (∑ w : W v, ((e v w : ℝ) - 1 + δ v w) * (f v w : ℝ) * L v) / (D : ℝ)) ∧
    (0 < L v → (coverTerm S e f L δ D v = baseTerm S L v ↔
      ∀ w : W v, δ v w = 0 ∧ (v ∉ S → e v w = 1))) := by
  have hDr : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have her : ∀ w : W v, (1 : ℝ) ≤ e v w := fun w => by exact_mod_cast he v w
  have hfr : ∀ w : W v, (0 : ℝ) < f v w := fun w => by
    have H := hf v w
    exact_mod_cast (show 0 < f v w by omega)
  have hsr : (∑ w : W v, (e v w : ℝ) * (f v w : ℝ)) = (D : ℝ) := by
    exact_mod_cast hs v
  let X : W v → ℝ := fun w => δ v w * (f v w : ℝ) * L v
  let Y : W v → ℝ := fun w => ((e v w : ℝ) - 1 + δ v w) * (f v w : ℝ) * L v
  have hX : ∀ w, 0 ≤ X w := fun w => mul_nonneg (mul_nonneg (hδ v w) (hfr w).le) (hL v)
  have hY : ∀ w, 0 ≤ Y w := fun w => mul_nonneg (mul_nonneg (by linarith [her w, hδ v w]) (hfr w).le) (hL v)
  have hIn : v ∈ S → coverTerm S e f L δ D v - baseTerm S L v = (∑ w, X w) / (D : ℝ) := by
    intro hv
    simp only [coverTerm, baseTerm, if_pos hv]
    have H : (∑ w : W v, ((f v w : ℝ) * L v +
        ((e v w : ℝ) - 1 + δ v w) * (f v w : ℝ) * L v)) =
        (D : ℝ) * L v + ∑ w, X w := by
      calc
        _ = ∑ w : W v, ((e v w : ℝ) * (f v w : ℝ) * L v + X w) := by
          apply Finset.sum_congr rfl
          intro w hw
          dsimp [X]; ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsr]
    rw [H]
    field_simp
    <;> ring
  have hOut : v ∉ S → coverTerm S e f L δ D v - baseTerm S L v = (∑ w, Y w) / (D : ℝ) := by
    intro hv
    simp [coverTerm, baseTerm, hv, Y]
  refine ⟨?_, hIn, hOut, ?_⟩
  · by_cases hv : v ∈ S
    · have H : 0 ≤ (∑ w, X w) / (D : ℝ) :=
        div_nonneg (Finset.sum_nonneg (fun w _ => hX w)) hDr.le
      rw [← hIn hv] at H
      linarith
    · have H : 0 ≤ (∑ w, Y w) / (D : ℝ) :=
        div_nonneg (Finset.sum_nonneg (fun w _ => hY w)) hDr.le
      rw [← hOut hv] at H
      linarith
  · intro hLv
    by_cases hv : v ∈ S
    · constructor
      · intro H w
        have H0 : (∑ i, X i) = 0 := by
          have H1 := hIn hv
          rw [H, sub_self] at H1
          exact (div_eq_zero_iff.mp H1.symm).resolve_right (ne_of_gt hDr)
        have hw : X w ≤ ∑ i, X i := Finset.single_le_sum (fun i _ => hX i) (Finset.mem_univ w)
        have hz : X w = 0 := le_antisymm (H0 ▸ hw) (hX w)
        have hd : δ v w = 0 := by
          dsimp [X] at hz
          rcases mul_eq_zero.mp hz with h|h
          · exact (mul_eq_zero.mp h).resolve_right (ne_of_gt (hfr w))
          · exact (ne_of_gt hLv h).elim
        exact ⟨hd, fun hn => (hn hv).elim⟩
      · intro H
        have H0 : (∑ w, X w) = 0 := by
          apply Finset.sum_eq_zero
          intro w hw
          simp [X, (H w).1]
        have H1 := hIn hv
        rw [H0, zero_div] at H1
        linarith
    · constructor
      · intro H w
        have H0 : (∑ i, Y i) = 0 := by
          have H1 := hOut hv
          rw [H, sub_self] at H1
          exact (div_eq_zero_iff.mp H1.symm).resolve_right (ne_of_gt hDr)
        have hw : Y w ≤ ∑ i, Y i := Finset.single_le_sum (fun i _ => hY i) (Finset.mem_univ w)
        have hz : Y w = 0 := le_antisymm (H0 ▸ hw) (hY w)
        have hd : (e v w : ℝ) - 1 + δ v w = 0 := by
          dsimp [Y] at hz
          rcases mul_eq_zero.mp hz with h|h
          · exact (mul_eq_zero.mp h).resolve_right (ne_of_gt (hfr w))
          · exact (ne_of_gt hLv h).elim
        refine ⟨by linarith [her w, hδ v w], fun _ => ?_⟩
        have H1 : (e v w : ℝ) = 1 := by linarith [her w, hδ v w]
        exact_mod_cast H1
      · intro H
        have H0 : (∑ w, Y w) = 0 := by
          apply Finset.sum_eq_zero
          intro w hw
          simp [Y, (H w).1, (H w).2 hv]
        have H1 := hOut hv
        rw [H0, zero_div] at H1
        linarith

-- Two places, each with two points above it.  Degree six, ramification
-- (2,4) on the marked place, residue degrees (1,1).
theorem tame_conservation_exists_nontrivial_satisfier :
    ∃ (e f : Fin 2 → Fin 2 → ℕ) (δ : Fin 2 → Fin 2 → ℝ) (L : Fin 2 → ℝ),
      (∀ v w, 1 ≤ e v w) ∧ (∀ v w, 1 ≤ f v w) ∧
      (∀ v, ∑ w : Fin 2, e v w * f v w = 6) ∧
      (∀ v, 0 < L v) ∧ (∀ v w, 0 ≤ δ v w) ∧
      1 < e 0 0 ∧
      coverTerm (W := fun _ : Fin 2 => Fin 2) ({0} : Finset (Fin 2)) e f L δ 6 0 = baseTerm {0} L 0 := by
  refine ⟨fun _ w => if w = 0 then 2 else 4, fun _ _ => 1,
    fun _ _ => 0, fun _ => 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w; fin_cases w <;> simp
  · intro v w; simp
  · intro v; simp [Fin.sum_univ_two]
  · intro v; norm_num
  · intro v w; norm_num
  · decide
  · norm_num [coverTerm, baseTerm, Fin.sum_univ_two]

theorem tame_conservation_exists_counterexample_without_nonneg_wild :
    ∃ (e f : Fin 2 → Fin 2 → ℕ) (δ : Fin 2 → Fin 2 → ℝ) (L : Fin 2 → ℝ),
      (∀ v w, 1 ≤ e v w) ∧ (∀ v w, 1 ≤ f v w) ∧
      (∀ v, ∑ w : Fin 2, e v w * f v w = 6) ∧
      (∀ v, 0 < L v) ∧ δ 0 0 < 0 ∧
      coverTerm (W := fun _ : Fin 2 => Fin 2) ({0} : Finset (Fin 2)) e f L δ 6 0 < baseTerm {0} L 0 := by
  refine ⟨fun _ w => if w = 0 then 2 else 4, fun _ _ => 1,
    fun _ _ => -1, fun _ => 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w; fin_cases w <;> simp
  · intro v w; simp
  · intro v; simp [Fin.sum_univ_two]
  · intro v; norm_num
  · norm_num
  · norm_num [coverTerm, baseTerm, Fin.sum_univ_two]

theorem tame_conservation_exists_counterexample_without_key_hyp :
    ∃ (e f : Fin 2 → Fin 2 → ℕ) (δ : Fin 2 → Fin 2 → ℝ) (L : Fin 2 → ℝ),
      (∀ v w, 1 ≤ e v w) ∧ (∀ v w, 1 ≤ f v w) ∧
      (∀ v, ∑ w : Fin 2, e v w * f v w = 6) ∧
      (∀ v, 0 < L v) ∧ δ 0 0 < 0 ∧
      coverTerm (W := fun _ : Fin 2 => Fin 2) ({0} : Finset (Fin 2)) e f L δ 6 0 < baseTerm {0} L 0 :=
  tame_conservation_exists_counterexample_without_nonneg_wild

end Conservation

section Histogram

theorem star_histogram_energy_le (s : ℕ) (h : Fin s → ℕ) (hs : 1 ≤ s)
    (hp : ∀ i, 1 ≤ h i) :
    (∑ i, h i ^ 2) ≤ (s - 1) + ((∑ i, h i) - s + 1) ^ 2 := by
  let u : Fin s → ℕ := fun i => h i - 1
  have hu : ∀ i, h i = u i + 1 := fun i => by dsimp [u]; have := hp i; omega
  have ht : (∑ i, h i) = (∑ i, u i) + s := by
    calc
      _ = ∑ i : Fin s, (u i + 1) := Finset.sum_congr rfl (fun i _ => hu i)
      _ = _ := by simp [Finset.sum_add_distrib]
  have H : (∑ i, h i ^ 2) = (∑ i, u i ^ 2) + 2 * (∑ i, u i) + s := by
    calc
      _ = ∑ i : Fin s, (u i ^ 2 + 2 * u i + 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hu i]; ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  have Haux (A : Finset (Fin s)) :
      (∑ i ∈ A, u i ^ 2) ≤ (∑ i ∈ A, u i) ^ 2 := by
    classical
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      simp only [Finset.sum_insert ha]
      nlinarith [Nat.zero_le (u a * ∑ i ∈ A, u i)]
  have Hsq := Haux Finset.univ
  rw [H, ht, Nat.add_sub_cancel]
  have hss : s - 1 + 1 = s := by omega
  nlinarith

theorem star_histogram_attains_equality (s t : ℕ) (hs : 1 ≤ s) (hst : s ≤ t) :
    ∃ (h : Fin s → ℕ), (∀ i, 1 ≤ h i) ∧ (∑ i, h i) = t ∧
      h ⟨0, by omega⟩ = t - s + 1 ∧
      (∀ i, i.val ≠ 0 → h i = 1) ∧
      (∑ i, h i ^ 2) = (s - 1) + (t - s + 1) ^ 2 := by
  classical
  let z : Fin s := ⟨0, by omega⟩
  let h : Fin s → ℕ := fun i => if i = z then t - s + 1 else 1
  have hz : z ∈ (Finset.univ : Finset (Fin s)) := Finset.mem_univ _
  have hc : (Finset.univ.erase z : Finset (Fin s)).card = s - 1 := by simp
  have H (p : ℕ) : (∑ i, h i ^ p) = (t - s + 1) ^ p + (s - 1) := by
    have he : (∑ i ∈ Finset.univ.erase z, h i ^ p) = s - 1 := by
      calc
        _ = ∑ i ∈ Finset.univ.erase z, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [h, (Finset.mem_erase.mp hi).1]
        _ = _ := by simp [hc]
    have hh := Finset.sum_erase_add (Finset.univ : Finset (Fin s)) (fun i => h i ^ p) hz
    rw [he] at hh
    rw [← hh]
    simp [h, add_comm]
  refine ⟨h, ?_, ?_, by simp [h, z], ?_, ?_⟩
  · intro i; dsimp [h]; split <;> omega
  · have hh := H 1
    simp only [pow_one] at hh
    omega
  · intro i hi
    have hn : i ≠ z := by intro he; apply hi; rw [he]
    simp [h, hn]
  · rw [H 2, add_comm]

theorem star_histogram_exists_nontrivial_satisfier :
    ∃ h : Fin 2 → ℕ, (∀ i, 1 ≤ h i) ∧ (∑ i, h i) = 3 ∧
      h 0 ≠ h 1 ∧ (∑ i, h i ^ 2) = 5 := by
  refine ⟨![2,1], ?_, ?_, by decide, ?_⟩
  · intro i; fin_cases i <;> decide
  · decide
  · decide

theorem star_histogram_counterexample_without_pos :
    ∃ h : Fin 2 → ℕ, (∑ i, h i) = 3 ∧ h 0 = 0 ∧ h 1 = 3 ∧
      (∑ i, h i ^ 2) > (2 - 1) + ((∑ i, h i) - 2 + 1) ^ 2 := by
  exact ⟨![0,3], by decide⟩

theorem star_histogram_exists_counterexample_without_key_hyp :
    ∃ h : Fin 2 → ℕ, (∑ i, h i) = 3 ∧ h 0 = 0 ∧ h 1 = 3 ∧
      (∑ i, h i ^ 2) > (2 - 1) + ((∑ i, h i) - 2 + 1) ^ 2 :=
  star_histogram_counterexample_without_pos

end Histogram

end Wave34

-- Kernel dependency audit for every named declaration.
#print axioms Wave34.toric_modular_degree_eq
#print axioms Wave34.toric_optimal_degree_eq
#print axioms Wave34.toric_exists_nontrivial_satisfier
#print axioms Wave34.toric_family_exists_nontrivial_satisfier
#print axioms Wave34.toric_exists_counterexample_without_optimality
#print axioms Wave34.toric_exists_counterexample_without_key_hyp
#print axioms Wave34.gluingOrder
#print axioms Wave34.gluingOrder_idempotent_denom
#print axioms Wave34.gluingOrder_denom_attained
#print axioms Wave34.gluingOrder_no_nontrivial_idempotent
#print axioms Wave34.rankTwo_sturm_purity_bound
#print axioms Wave34.gluingOrder_exists_nontrivial_satisfier
#print axioms Wave34.gluingOrder_exists_counterexample_without_bound
#print axioms Wave34.gluingOrder_exists_counterexample_without_key_hyp
#print axioms Wave34.baseTerm
#print axioms Wave34.coverTerm
#print axioms Wave34.tame_radical_disc_conservation
#print axioms Wave34.tame_conservation_exists_nontrivial_satisfier
#print axioms Wave34.tame_conservation_exists_counterexample_without_nonneg_wild
#print axioms Wave34.tame_conservation_exists_counterexample_without_key_hyp
#print axioms Wave34.star_histogram_energy_le
#print axioms Wave34.star_histogram_attains_equality
#print axioms Wave34.star_histogram_exists_nontrivial_satisfier
#print axioms Wave34.star_histogram_counterexample_without_pos
#print axioms Wave34.star_histogram_exists_counterexample_without_key_hyp
