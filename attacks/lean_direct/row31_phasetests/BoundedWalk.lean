import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

/-! The exact relation box, including torsion. The induction does not divide a relation
by a common factor. Its conclusion works for every additive predicate on exponents. -/
namespace Row31.Walk
open Polynomial Module

def bound (s d D : ℕ) : ℕ := d^2 * (1 + 2^(d+1) * D^(2*s*d))^d

variable {K : Type*} [Field K] {s d D : ℕ}

def mono (z : Fin s → K) (e : Fin s → ℤ) : K := ∏ i, z i ^ e i

def box (e : Fin s → ℤ) (m : ℕ) : Prop := ∀ i, |e i| ≤ (m : ℤ)

def walk (e : Fin s → ℤ) (m j : ℕ) : Fin s → ℤ := fun i => j * e i / (m : ℤ)

lemma div_bounds (x : ℤ) {m : ℕ} (hm : 0 < m) :
    0 ≤ x - x / (m : ℤ) * m ∧ x - x / (m : ℤ) * m < m := by
  have h : (0 : ℤ) < m := by exact_mod_cast hm
  have h₁ := Int.ediv_mul_le x h.ne'
  have h₂ := (Int.ediv_le_iff_le_mul h).mp (le_refl (x / (m : ℤ)))
  omega

/-- The floor increments, and the complementary increments around the period,
are bounded by the lengths of the two arcs. This also handles negative coordinates. -/
lemma arcs (e : Fin s → ℤ) {m i j : ℕ} (he : box e m) (hi : i < j) (hj : j ≤ m) :
    box (walk e m j - walk e m i) (j-i) ∧
    box (e - (walk e m j - walk e m i)) (m-(j-i)) := by
  have hm : 0 < m := by omega
  have h : (0 : ℤ) < m := by exact_mod_cast hm
  have aux (x y a : ℤ) (ha : 0 ≤ a) (hxy : -(m : ℤ) < y - x*m)
      (hyx : y - x*m < (m : ℤ)) (hy : |y| ≤ a*m) : |x| ≤ a := by
    rw [abs_le] at hy ⊢
    constructor
    · by_contra! hn
      have ht := mul_le_mul_of_nonneg_right (show x ≤ -a-1 by omega) h.le
      nlinarith
    · by_contra! hn
      have ht := mul_le_mul_of_nonneg_right (show a+1 ≤ x by omega) h.le
      nlinarith
  have step (k : Fin s) (a : ℤ) (ha : 0 ≤ a) : |a * e k| ≤ a*m := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (he k) ha
  constructor <;> intro k <;> simp only [Pi.sub_apply, walk, Nat.cast_sub hi.le,
    Nat.cast_sub (show j-i ≤ m by omega)] <;>
    obtain ⟨u,v⟩ := div_bounds ((i : ℤ) * e k) hm <;>
    obtain ⟨w,t⟩ := div_bounds ((j : ℤ) * e k) hm
  · exact aux _ _ _ (by omega) (by nlinarith) (by nlinarith) (step k _ (by omega))
  · exact aux _ _ _ (by omega) (by nlinarith) (by nlinarith) (step k _ (by omega))

lemma mono_sub {z : Fin s → K} (hz : ∀ i, z i ≠ 0) (e f : Fin s → ℤ) :
    mono z (e - f) = mono z e / mono z f := by
  unfold mono
  simp only [Pi.sub_apply, fun i => zpow_sub₀ (hz i), Finset.prod_div_distrib]

lemma mono_ne {z : Fin s → K} (hz : ∀ i, z i ≠ 0) (e : Fin s → ℤ) :
    mono z e ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hz i)

section Counting
variable [NumberField K]

lemma coeff_bound {x : K} (hx : IsIntegral ℤ x) (hD : 0 < D)
    (hd : finrank ℚ K ≤ d) (h : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ (D : ℝ)^(2*s)) (i : ℕ) :
    |(minpoly ℤ x).coeff i| ≤ ((2^d * D^(2*s*d) : ℕ) : ℤ) := by
  have one : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h₁ := NumberField.Embeddings.coeff_bdd_of_norm_le h i
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx, coeff_map, eq_intCast,
    Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (one_le_pow₀ one)] at h₁
  rw [← Int.cast_le (R := ℝ), Int.cast_abs, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_ofNat, mul_comm, pow_mul]
  apply h₁.trans
  apply mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ one) hd) _ (by positivity) (by positivity)
  exact_mod_cast (Nat.choose_le_two_pow (finrank ℚ K) _).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hd)

/-- At most d choices of degree, d bounded integer coefficients and d roots.
The coefficient of degree d, if present, is forced by monicity. -/
theorem count (S : Finset K) (hD : 0 < D) (hd : finrank ℚ K ≤ d)
    (hint : ∀ x ∈ S, IsIntegral ℤ x)
    (hb : ∀ x ∈ S, ∀ φ : K →+* ℂ, ‖φ x‖ ≤ (D : ℝ)^(2*s)) :
    S.card ≤ bound s d D := by
  classical
  let C := 2^d * D^(2*s*d)
  let T := S.image (minpoly ℤ)
  let I := Finset.Icc (-(C : ℤ)) (C : ℤ)
  let V : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => I)
  let code (p : ℤ[X]) := (p.natDegree, fun i : Fin d => p.coeff (i : ℕ))
  have spec (p : ℤ[X]) (hp : p ∈ T) : p.Monic ∧ 0 < p.natDegree ∧ p.natDegree ≤ d ∧
      ∀ i, |p.coeff i| ≤ (C : ℤ) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    have hi := hint x hx
    refine ⟨minpoly.monic hi, minpoly.natDegree_pos hi, ?_, coeff_bound hi hD hd (hb x hx)⟩
    rw [← (minpoly.monic hi).natDegree_map (algebraMap ℤ ℚ),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi]
    exact (minpoly.natDegree_le x).trans hd
  have nT : T.card ≤ ((Finset.Icc 1 d) ×ˢ V).card := by
    apply Finset.card_le_card_of_injOn code
    · intro p hp
      obtain ⟨_,h₁,h₂,h₃⟩ := spec p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h₁,h₂⟩, Fintype.mem_piFinset.mpr
        fun i => Finset.mem_Icc.mpr (abs_le.mp (h₃ i))⟩
    · intro p hp q hq he
      obtain ⟨h₁,_,h₂,_⟩ := spec p hp
      obtain ⟨h₃,_,_,_⟩ := spec q hq
      obtain ⟨hdeg,hc⟩ := Prod.mk.inj he
      ext i
      by_cases hi : i < d
      · exact congrFun hc ⟨i,hi⟩
      rcases (h₂.trans (le_of_not_gt hi)).eq_or_lt with h|h
      · rw [← h, coeff_natDegree, h₁.leadingCoeff, hdeg, coeff_natDegree, h₃.leadingCoeff]
      · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt (hdeg ▸ h : q.natDegree < i)]
  have nI : I.card = 1 + 2^(d+1) * D^(2*s*d) := by
    rw [show 1 + 2^(d+1) * D^(2*s*d) = 1 + 2*C by unfold C; ring]
    unfold I
    rw [Int.card_Icc]
    omega
  simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, V, Fintype.card_piFinset,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, nI] at nT
  let rootsK (p : ℤ[X]) := (p.aroots K).toFinset
  have hr (p : ℤ[X]) (hp : p ∈ T) : (rootsK p).card ≤ d := by
    apply (Multiset.toFinset_card_le _).trans
    exact (card_roots' _).trans (natDegree_map_le.trans (spec p hp).2.2.1)
  have sub : S ⊆ T.biUnion rootsK := by
    intro x hx
    refine Finset.mem_biUnion.mpr ⟨minpoly ℤ x, Finset.mem_image_of_mem _ hx, ?_⟩
    exact Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨minpoly.ne_zero (hint x hx), minpoly.aeval ℤ x⟩)
  refine (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul T rootsK d hr).trans
    ((Nat.mul_le_mul_right d nT).trans ?_))
  unfold bound
  exact le_of_eq (by ring)

end Counting

/-- Integer remainders even when the original exponents are negative. -/
def remExp (e : Fin s → ℤ) (m j : ℕ) (i : Fin s) : ℕ :=
  ((j : ℤ) * e i - walk e m j i * m).toNat

lemma rem_lt (e : Fin s → ℤ) {m : ℕ} (hm : 0 < m) (j : ℕ) (i : Fin s) :
    remExp e m j i < m := by
  have h := div_bounds ((j : ℤ) * e i) hm
  unfold remExp walk
  omega

lemma walk_power {z : Fin s → K} (hz : ∀ i, z i ≠ 0) {e : Fin s → ℤ}
    (he : mono z e = 1) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    ((D : K)^s * mono z (walk e m j))^m =
      (D : K)^(s*m) * ∏ i, (z i)⁻¹ ^ remExp e m j i := by
  rw [mul_pow, ← pow_mul]
  congr 1
  calc
    _ = (mono z (walk e m j))^m / (mono z e)^j := by rw [he, one_pow, div_one]
    _ = _ := by
      unfold mono
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hh : (remExp e m j i : ℤ) = (j : ℤ) * e i - walk e m j i * m :=
        Int.toNat_of_nonneg (div_bounds _ hm).1
      rw [← zpow_natCast, ← zpow_natCast (z i ^ e i), ← zpow_mul, ← zpow_mul,
        ← zpow_sub₀ (hz i), inv_pow, ← zpow_natCast, ← zpow_neg, hh]
      congr 1
      ring

lemma walk_integral {z : Fin s → K} (hz : ∀ i, z i ≠ 0)
    (hi : ∀ i, IsIntegral ℤ ((D : K) * (z i)⁻¹)) {e : Fin s → ℤ}
    (he : mono z e = 1) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    IsIntegral ℤ ((D : K)^s * mono z (walk e m j)) := by
  apply IsIntegral.of_pow hm
  rw [walk_power hz he hm, Nat.mul_comm s m, pow_mul,
    show ((D : K)^m)^s = ∏ _i : Fin s, (D : K)^m by simp, ← Finset.prod_mul_distrib]
  refine IsIntegral.prod _ fun i _ => ?_
  have hr := rem_lt e hm j i
  have hx := ((isIntegral_natCast (R := ℤ) (B := K) D).pow (m - remExp e m j i)).mul
    ((hi i).pow (remExp e m j i))
  rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hr.le] at hx
  exact hx

lemma walk_norm {z : Fin s → K} (hz : ∀ i, z i ≠ 0) (hD : 0 < D)
    (φ : K →+* ℂ) (hb : ∀ i, ‖φ (z i)⁻¹‖ ≤ D) {e : Fin s → ℤ}
    (he : mono z e = 1) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    ‖φ ((D : K)^s * mono z (walk e m j))‖ ≤ (D : ℝ)^(2*s) := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) hm.ne').mp
  rw [← norm_pow, ← map_pow, walk_power hz he hm, map_mul, map_pow, map_natCast,
    map_prod, norm_mul, norm_pow, Complex.norm_natCast, norm_prod]
  calc
    _ ≤ (D : ℝ)^(s*m) * ∏ _i : Fin s, (D : ℝ)^m := by
      gcongr with i
      rw [map_pow, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hb i) _).trans
        (pow_le_pow_right₀ (by exact_mod_cast hD : (1 : ℝ) ≤ D) (rem_lt e hm j i).le)
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
      congr 1
      ring

section Generation
variable [NumberField K] {z : Fin s → K}

lemma collision (hz : ∀ i, z i ≠ 0) (hD : 0 < D) (hd : finrank ℚ K ≤ d)
    (hi : ∀ i, IsIntegral ℤ ((D : K) * (z i)⁻¹))
    (hb : ∀ φ : K →+* ℂ, ∀ i, ‖φ (z i)⁻¹‖ ≤ D)
    {e : Fin s → ℤ} (he : mono z e = 1) {m : ℕ} (hm : 0 < m) :
    ∃ i j : ℕ, i < j ∧ j ≤ bound s d D ∧ mono z (walk e m j - walk e m i) = 1 := by
  classical
  let y (j : ℕ) := (D : K)^s * mono z (walk e m j)
  let R := Finset.range (bound s d D + 1)
  have h : (R.image y).card ≤ bound s d D := by
    apply count _ hD hd
    · intro x hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact walk_integral hz hi he hm j
    · intro x hx φ
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact walk_norm hz hD φ (hb φ) he hm j
  have hlt : (R.image y).card < R.card := by
    rw [show R.card = bound s d D + 1 from Finset.card_range _]
    exact Nat.lt_succ_of_le h
  obtain ⟨i,hi',j,hj',hne,heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun k hk => Finset.mem_image_of_mem y hk)
  have mk (a b : ℕ) (ha : a < b) (hb' : b ∈ R) (heq' : y a = y b) :
      ∃ i j : ℕ, i < j ∧ j ≤ bound s d D ∧ mono z (walk e m j - walk e m i) = 1 := by
    refine ⟨a,b,ha,Nat.le_of_lt_succ (Finset.mem_range.mp hb'),?_⟩
    rw [mono_sub hz, div_eq_one_iff_eq (mono_ne hz _)]
    exact mul_left_cancel₀ (pow_ne_zero s (Nat.cast_ne_zero.mpr hD.ne' : (D : K) ≠ 0)) heq'.symm
  exact hne.lt_or_gt.elim (fun h' => mk i j h' hj' heq) (fun h' => mk j i h' hi' heq.symm)

/-- Each exact relation is a sum of box relations. In particular no saturation step
is needed, even for a tuple consisting entirely of roots of unity. -/
theorem generate (hz : ∀ i, z i ≠ 0) (hD : 0 < D) (hd : finrank ℚ K ≤ d)
    (hi : ∀ i, IsIntegral ℤ ((D : K) * (z i)⁻¹))
    (hb : ∀ φ : K →+* ℂ, ∀ i, ‖φ (z i)⁻¹‖ ≤ D)
    (P : (Fin s → ℤ) → Prop) (add : ∀ a b, P a → P b → P (a+b))
    (small : ∀ e, box e (bound s d D) → mono z e = 1 → P e)
    (e : Fin s → ℤ) (he : mono z e = 1) : P e := by
  suffices ∀ m : ℕ, ∀ f : Fin s → ℤ, box f m → mono z f = 1 → P f by
    refine this (Finset.univ.sup fun i => (e i).natAbs) e (fun i => ?_) he
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun i => (e i).natAbs) (Finset.mem_univ i))
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro f hf hrel
    by_cases h : m ≤ bound s d D
    · exact small f (fun i => (hf i).trans (by exact_mod_cast h)) hrel
    obtain ⟨i,j,hij,hj,hq⟩ := collision hz hD hd hi hb hrel (show 0 < m by omega)
    let q := walk f m j - walk f m i
    obtain ⟨hq₁,hq₂⟩ := arcs f hf hij (hj.trans (le_of_not_ge h))
    have hs := small q (fun a => (hq₁ a).trans (by omega)) hq
    have hr : mono z (f-q) = 1 := by rw [mono_sub hz, hrel, show mono z q = 1 from hq, div_one]
    have hp := ih (m-(j-i)) (by omega) (f-q) hq₂ hr
    simpa only [sub_add_cancel] using add (f-q) q hp hs

theorem in_span (hz : ∀ i, z i ≠ 0) (hD : 0 < D) (hd : finrank ℚ K ≤ d)
    (hi : ∀ i, IsIntegral ℤ ((D : K) * (z i)⁻¹))
    (hb : ∀ φ : K →+* ℂ, ∀ i, ‖φ (z i)⁻¹‖ ≤ D)
    (e : Fin s → ℤ) (he : mono z e = 1) :
    e ∈ Submodule.span ℤ {f | box f (bound s d D) ∧ mono z f = 1} :=
  generate hz hD hd hi hb (fun f => f ∈ Submodule.span ℤ
    {g | box g (bound s d D) ∧ mono z g = 1}) (fun _ _ => Submodule.add_mem _)
    (fun _ hf hr => Submodule.subset_span ⟨hf,hr⟩) e he

theorem test_box {L : Type*} [Field L] (w : Fin s → L) (hw : ∀ i, w i ≠ 0)
    (hz : ∀ i, z i ≠ 0) (hD : 0 < D) (hd : finrank ℚ K ≤ d)
    (hi : ∀ i, IsIntegral ℤ ((D : K) * (z i)⁻¹))
    (hb : ∀ φ : K →+* ℂ, ∀ i, ‖φ (z i)⁻¹‖ ≤ D) :
    (∀ e, box e (bound s d D) → mono z e = 1 → mono w e = 1) ↔
    ∀ e, mono z e = 1 → mono w e = 1 := by
  refine ⟨fun h => generate hz hD hd hi hb (fun f => mono w f = 1) ?_ h, fun h e _ => h e⟩
  intro a b ha hb'
  unfold mono at *
  simp only [Pi.add_apply, fun i => zpow_add₀ (hw i), Finset.prod_mul_distrib, ha, hb', one_mul]

end Generation
end Row31.Walk
