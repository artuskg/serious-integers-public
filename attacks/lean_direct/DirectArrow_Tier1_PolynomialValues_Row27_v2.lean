import Mathlib
import OAI.NumberTheory.Vojta.Main
import PolynomialValues

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

namespace Row27
open PolynomialValues.Arithmetic.Deduction
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open MvPolynomial

-- Count distinct levels, on either side, on the full integer lattice.
def Side (f : BinaryPolynomial) (p : ℚ → Prop) : Prop :=
  ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℚ,
    (∀ r ∈ T, (r ∈ Set.range (integerEvaluation f) ∧ |(r : ℝ)| ≤ N) ∧ p r) →
    (T.card : ℝ) ≤ C * N / Real.sqrt (Real.log N)

def SignedCounts : Prop :=
  ∀ f : BinaryPolynomial, BddBelow (Set.range (integerEvaluation f)) →
    Side f (fun r => 0 ≤ r) ∧ Side f (fun r => r < 0)

-- One counting estimate for polynomials with nonnegative lattice values
-- suffices. The translation need not produce integer coefficients.
def NonnegativeCounts : Prop :=
  ∀ f : BinaryPolynomial, (∀ z, 0 ≤ integerEvaluation f z) → LandauFew f

theorem fewOfNonnegative (h : NonnegativeCounts) : BinaryValues.FewIfBelow := by
  intro f hb
  obtain ⟨q, hq⟩ := hb
  let g : BinaryPolynomial := f - MvPolynomial.C q
  have hv (z : ℤ × ℤ) : integerEvaluation g z = integerEvaluation f z - q := by
    simp [BinaryValues.integerEvaluation, BinaryValues.evaluation, g]
  have hg (z : ℤ × ℤ) : 0 ≤ integerEvaluation g z := by
    rw [hv]
    exact sub_nonneg.mpr (hq (show integerEvaluation f z ∈ Set.range (integerEvaluation f) from ⟨z, rfl⟩))
  obtain ⟨C, hc⟩ := h g hg
  let b : ℝ := |(q : ℝ)|
  have hb0 : 0 ≤ b := abs_nonneg _
  refine ⟨|C| * (1 + b), ?_⟩
  intro N hN T hT
  have hn : 0 < N := by linarith
  have hs : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.2 (Real.log_pos (by linarith))
  have hm : Real.sqrt (Real.log N) ≤ Real.sqrt (Real.log (N+b)) :=
    Real.sqrt_le_sqrt (Real.log_le_log hn (by linarith))
  have hcount := hc (N+b) (by linarith) (T.image (fun r => r - q)) (by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨⟨z, hz⟩, htz⟩ := hT t ht
    refine ⟨⟨z, (hv z).trans (congrArg (fun x : ℚ => x - q) hz)⟩, ?_⟩
    rw [Rat.cast_sub, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add htz (le_refl b))
  have hi : Function.Injective (fun r : ℚ => r - q) := by
    intro x y hxy
    change x - q = y - q at hxy
    linarith
  rw [Finset.card_image_of_injective T hi] at hcount
  refine hcount.trans ?_
  calc
    C * (N+b) / Real.sqrt (Real.log (N+b))
        ≤ |C| * (N+b) / Real.sqrt (Real.log (N+b)) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)) (hs.le.trans hm)
    _ ≤ |C| * (N+b) / Real.sqrt (Real.log N) :=
      div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (by linarith)) hs hm
    _ ≤ |C| * (1+b) * N / Real.sqrt (Real.log N) := by
      refine div_le_div_of_nonneg_right ?_ hs.le
      rw [mul_assoc |C| (1+b) N]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)

theorem signedOfNonnegative (h : NonnegativeCounts) : SignedCounts := by
  intro f hf
  obtain ⟨C, hc⟩ := fewOfNonnegative h f hf
  have side (p : ℚ → Prop) : Side f p :=
    ⟨C, fun N hN T hT => hc N hN T (fun r hr => (hT r hr).1)⟩
  exact ⟨side _, side _⟩

theorem landau27 (h : SignedCounts) : BinaryValues.FewIfBelow := by
  intro f hb
  obtain ⟨⟨C, pos⟩, ⟨D, neg⟩⟩ := h f hb
  refine ⟨C + D, ?_⟩
  intro N hN T hT
  have hp := pos N hN (T.filter (fun r => 0 ≤ r)) (by
    intro r hr
    obtain ⟨ht, hs⟩ := Finset.mem_filter.mp hr
    exact ⟨hT r ht, hs⟩)
  have hn := neg N hN (T.filter (fun r => ¬ 0 ≤ r)) (by
    intro r hr
    obtain ⟨ht, hs⟩ := Finset.mem_filter.mp hr
    exact ⟨hT r ht, lt_of_not_ge hs⟩)
  have hc : (T.filter (fun r => 0 ≤ r)).card + (T.filter (fun r => ¬ 0 ≤ r)).card =
      T.card := by
    apply Finset.card_filter_add_card_filter_not
  rw [← hc, Nat.cast_add, add_mul, add_div]
  exact add_le_add hp hn

abbrev RealPoly := MvPolynomial (Fin 2) ℝ

def ArcPair (s t : ℝ) (f : RealPoly) : Prop :=
  Set.BijOn (fun z : ℤ × ℤ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
    {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ AnySector.sector s t} (Set.range (Nat.cast : ℕ → ℝ))

def SlopePair (α : ℝ) (f : RealPoly) : Prop :=
  Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
    {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ))

-- To prove ExcludeLow it suffices to exclude injectivity plus integral values
-- on any sector. This version keeps the original, weaker premise.
def ExcludeLow : Prop :=
  ∀ (s t : ℝ) (f : RealPoly), s < t → f.totalDegree < 2 → ¬ ArcPair s t f

def ExcludeHigh : Prop :=
  ∀ (s t : ℝ) (f : RealPoly), s < t → 2 < f.totalDegree → ¬ ArcPair s t f

-- The quadratic exclusion is proved from collisions and lattice counts below.
def QuadraticSlope : Prop :=
  ∀ (α : ℝ) (f : RealPoly), 0 < α → SlopePair α f → f.totalDegree = 2 → ¬ Irrational α

theorem angle27 (lo : ExcludeLow) (hi : ExcludeHigh) : AnySector.DegreeTwo := by
  intro s t f hst hb
  rcases lt_trichotomy f.totalDegree 2 with h | h | h
  · exact (lo s t f hst h hb).elim
  · exact h
  · exact (hi s t f hst h hb).elim

theorem slopeArc (α x y : ℝ) (ha : 0 < α) :
    (x, y) ∈ AnySector.sector 0 (Real.arctan α) ↔ 0 ≤ x ∧ 0 ≤ y ∧ y ≤ α * x := by
  constructor
  · rintro ⟨r, θ, hr, ht, hta, hxy⟩
    have hlo : -(Real.pi / 2) < θ := by linarith [Real.pi_pos]
    have hhi := lt_of_le_of_lt hta (Real.arctan_lt_pi_div_two α)
    have hc := Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos])
    have ht' : Real.tan θ ≤ α := Real.arctan_le_arctan_iff.mp (by
      rw [Real.arctan_tan hlo hhi]
      exact hta)
    rw [Real.tan_eq_sin_div_cos] at ht'
    obtain ⟨hx, hy⟩ := Prod.mk.inj hxy
    rw [hx, hy]
    refine ⟨mul_nonneg hr hc.le, mul_nonneg hr hs, ?_⟩
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp ht') hr).trans_eq (by ring)
  · rintro ⟨hx, hy, hxy⟩
    rcases hx.eq_or_lt with hx0 | hxpos
    · subst x
      rw [mul_zero] at hxy
      have hy0 := le_antisymm hxy hy
      exact ⟨0, 0, le_rfl, le_rfl, (Real.arctan_pos.mpr ha).le, by simp [hy0]⟩
    · let θ := Real.arctan (y / x)
      have hc : 0 < Real.cos θ := Real.cos_arctan_pos _
      have hθ : 0 ≤ θ := by
        rw [← Real.arctan_zero]
        exact Real.arctan_le_arctan_iff.mpr (div_nonneg hy hx)
      refine ⟨x / Real.cos θ, θ, div_nonneg hx hc.le, hθ,
        Real.arctan_le_arctan_iff.mpr ((div_le_iff₀ hxpos).mpr hxy), ?_⟩
      apply Prod.ext
      · show x = x / Real.cos θ * Real.cos θ
        exact (div_mul_cancel₀ x hc.ne').symm
      · show y = x / Real.cos θ * Real.sin θ
        have ht : Real.sin θ / Real.cos θ = y / x := by
          rw [← Real.tan_eq_sin_div_cos]
          exact Real.tan_arctan _
        calc
          y = x * (y / x) := by field_simp
          _ = x * (Real.sin θ / Real.cos θ) := by rw [ht]
          _ = x / Real.cos θ * Real.sin θ := by ring

def up (p : ℕ × ℕ) : ℤ × ℤ := (p.1, p.2)

theorem reindexSlope (α : ℝ) (f : RealPoly) (ha : 0 < α) (h : SlopePair α f) :
    ArcPair 0 (Real.arctan α) f := by
  have dom (z : ℤ × ℤ) :
      ((z.1 : ℝ), (z.2 : ℝ)) ∈ AnySector.sector 0 (Real.arctan α) ↔
        ∃ p : ℕ × ℕ, (p.2 : ℝ) ≤ α * p.1 ∧ up p = z := by
    rw [slopeArc _ _ _ ha]
    constructor
    · rintro ⟨hx, hy, hxy⟩
      have hx' : (z.1.toNat : ℤ) = z.1 := Int.toNat_of_nonneg (by exact_mod_cast hx)
      have hy' : (z.2.toNat : ℤ) = z.2 := Int.toNat_of_nonneg (by exact_mod_cast hy)
      refine ⟨(z.1.toNat, z.2.toNat), ?_, Prod.ext hx' hy'⟩
      have hx'' : (z.1.toNat : ℝ) = (z.1 : ℝ) := by exact_mod_cast hx'
      have hy'' : (z.2.toNat : ℝ) = (z.2 : ℝ) := by exact_mod_cast hy'
      simpa only [hx'', hy''] using hxy
    · rintro ⟨p, hp, rfl⟩
      simp only [up, Int.cast_natCast]
      exact ⟨by positivity, by positivity, hp⟩
  have he (p : ℕ × ℕ) :
      eval ![((up p).1 : ℝ), ((up p).2 : ℝ)] f = eval ![(p.1 : ℝ), (p.2 : ℝ)] f := by
    simp only [up, Int.cast_natCast]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := (dom z).mp hz
    change eval ![((up p).1 : ℝ), ((up p).2 : ℝ)] f ∈ Set.range (Nat.cast : ℕ → ℝ)
    rw [he]
    exact @h.1 p hp
  · intro z hz w hw hzw
    obtain ⟨p, hp, rfl⟩ := (dom z).mp hz
    obtain ⟨q, hq, rfl⟩ := (dom w).mp hw
    exact congrArg up (@h.2.1 p hp q hq ((he p).symm.trans (hzw.trans (he q))))
  · intro y hy
    obtain ⟨p, hp, heq⟩ := h.2.2 hy
    exact ⟨up p, (dom _).mpr ⟨p, hp, rfl⟩, (he p).trans heq⟩

theorem slope27 (angle : AnySector.DegreeTwo) (quad : QuadraticSlope) :
    SectorPacking.SectorPacking := by
  intro α f ha hb
  have hd := angle 0 (Real.arctan α) f (Real.arctan_pos.mpr ha) (reindexSlope α f ha hb)
  exact ⟨hd, quad α f ha hb hd⟩

theorem assemble27 (a : BinaryValues.FewIfBelow) (b : AnySector.DegreeTwo)
    (c : SectorPacking.SectorPacking) : PolynomialValues.Statement :=
  ⟨a, b, c⟩

theorem reduce27 (s : SignedCounts) (lo : ExcludeLow) (hi : ExcludeHigh)
    (q : QuadraticSlope) : PolynomialValues.Statement :=
  assemble27 (landau27 s) (angle27 lo hi) (slope27 (angle27 lo hi) q)

end Row27

namespace Row27
open PolynomialValues.Arithmetic.Deduction PolynomialValues.Arithmetic.Deduction.AnySector
open MvPolynomial
noncomputable section
abbrev RealForm := MvPolynomial (Fin 2) ℝ

def value (f : RealForm) (z : ℤ × ℤ) : ℝ :=
  MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f

def cone (s t : ℝ) : Set (ℤ × ℤ) :=
  {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t}

def scale (n : ℕ) (z : ℤ × ℤ) : ℤ × ℤ := ((n : ℤ) * z.1, (n : ℤ) * z.2)

def Rays : Prop :=
  ∀ s t : ℝ, s < t → ∃ u ∈ cone s t, ∃ v ∈ cone s t,
    u ≠ (0, 0) ∧ v ≠ (0, 0) ∧
    ∀ i j : ℕ, 0 < i → 0 < j → scale i u ≠ scale j v

def Affine : Prop :=
  ∀ f : RealForm, f.totalDegree < 2 → ∀ (n : ℕ) (z : ℤ × ℤ),
    value f (scale n z) = (n : ℝ) * value f z + (1 - (n : ℝ)) * value f (0, 0)

theorem scale_mem {s t : ℝ} {z : ℤ × ℤ} (hz : z ∈ cone s t) (n : ℕ) :
    scale n z ∈ cone s t := by
  obtain ⟨r, θ, hr, h₁, h₂, e⟩ := hz
  refine ⟨(n : ℝ) * r, θ, by positivity, h₁, h₂, ?_⟩
  injection e with hx hy
  congr 1
  · simp [scale, hx]
    ring
  · simp [scale, hy]
    ring

theorem lower (rays : Rays) (aff : Affine) (s t : ℝ) (f : RealForm) (hst : s < t)
    (h : Set.BijOn (value f) (cone s t) (Set.range (Nat.cast : ℕ → ℝ))) :
    2 ≤ f.totalDegree := by
  by_contra! hlo
  have lin := aff f hlo
  have ho : ((0, 0) : ℤ × ℤ) ∈ cone s t :=
    ⟨0, s, by simp, by simp, hst.le, by simp⟩
  obtain ⟨k, hk⟩ := h.1 ho
  obtain ⟨p, hp, ep⟩ := h.2.2 (show (0 : ℝ) ∈ Set.range (Nat.cast : ℕ → ℝ) from
    ⟨0, by simp⟩)
  obtain ⟨d, hd⟩ := h.1 (scale_mem hp 2)
  have hzero : value f (0, 0) = 0 := by
    rw [lin, ep] at hd
    have hk' : 0 ≤ (k : ℝ) := by positivity
    have hd' : 0 ≤ (d : ℝ) := by positivity
    norm_num at hd
    linarith only [hk, hd, hk', hd']
  have pos (z : ℤ × ℤ) (hz : z ∈ cone s t) (hne : z ≠ (0, 0)) :
      ∃ i : ℕ, 0 < i ∧ value f z = (i : ℝ) := by
    obtain ⟨i, hi⟩ := h.1 hz
    refine ⟨i, ?_, hi.symm⟩
    by_contra! he
    have hi0 : i = 0 := by omega
    apply hne
    apply h.2.1 hz ho
    rw [← hi, hi0, hzero]
    simp
  obtain ⟨u, hu, v, hv, hnu, hnv, disj⟩ := rays s t hst
  obtain ⟨i, hi, ei⟩ := pos u hu hnu
  obtain ⟨j, hj, ej⟩ := pos v hv hnv
  apply disj j i hj hi
  apply h.2.1 (scale_mem hu j) (scale_mem hv i)
  simp only [lin, ei, ej, hzero]
  ring

open Filter
open scoped Topology

lemma translate_into {s t : ℝ} {k : ℤ} {w : ℤ × ℤ} {q : ℝ}
    (hx : (w.1 : ℝ) ≠ 0) (hy : (w.2 : ℝ) = q * (w.1 : ℝ))
    (hl : s < Real.arctan q + (k : ℝ) * Real.pi)
    (hr : Real.arctan q + (k : ℝ) * Real.pi < t)
    (hc : Real.cos (Real.arctan q + (k : ℝ) * Real.pi) ≠ 0)
    (hp : 0 ≤ (w.1 : ℝ) / Real.cos (Real.arctan q + (k : ℝ) * Real.pi))
    (z : ℤ × ℤ) : ∀ᶠ n : ℕ in atTop, z + scale n w ∈ cone s t := by
  let x : ℕ → ℝ := fun n => w.1 + z.1 * (n : ℝ)⁻¹
  let y : ℕ → ℝ := fun n => w.2 + z.2 * (n : ℝ)⁻¹
  let θ := fun n => Real.arctan (y n / x n) + (k : ℝ) * Real.pi
  have hX : Tendsto x atTop (𝓝 (w.1 : ℝ)) := by
    simpa [x] using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (z.1 : ℝ)).const_add (w.1 : ℝ)
  have hY : Tendsto y atTop (𝓝 (w.2 : ℝ)) := by
    simpa [y] using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (z.2 : ℝ)).const_add (w.2 : ℝ)
  have hq := hY.div hX hx
  rw [hy, mul_div_cancel_right₀ _ hx] at hq
  have hθ : Tendsto θ atTop (𝓝 (Real.arctan q + (k : ℝ) * Real.pi)) :=
    ((Real.continuous_arctan.tendsto q).comp hq).add_const _
  have hcos := (Real.continuous_cos.tendsto _).comp hθ
  have hpos := lt_of_le_of_ne hp (Ne.symm (div_ne_zero hx hc))
  filter_upwards [eventually_gt_atTop 0, hθ.eventually (Ioo_mem_nhds hl hr),
    hX.eventually_ne hx, hcos.eventually_ne hc,
    (hX.div hcos hc).eventually (lt_mem_nhds hpos)] with n hn hθn hxn hcn hpn
  change Real.cos (θ n) ≠ 0 at hcn
  change 0 < x n / Real.cos (θ n) at hpn
  refine ⟨(n : ℝ) * (x n / Real.cos (θ n)), θ n, by positivity, hθn.1.le,hθn.2.le,?_⟩
  have hx' : (↑(z + scale n w).1 : ℝ) = n * x n := by
    simp only [Prod.fst_add, scale, Int.cast_add, Int.cast_mul, Int.cast_natCast, x]
    field_simp
    ring
  have hy' : (↑(z + scale n w).2 : ℝ) = n * y n := by
    simp only [Prod.snd_add, scale, Int.cast_add, Int.cast_mul, Int.cast_natCast, y]
    field_simp
    ring
  have he : Real.sin (θ n) / Real.cos (θ n) = y n / x n := by
    rw [← Real.tan_eq_sin_div_cos]
    simp [θ, Real.tan_add_int_mul_pi]
  rw [hx', hy', mul_assoc _ _ (Real.cos _), div_mul_cancel₀ _ hcn]
  congr 1
  calc
    _ = n * ((y n / x n) * x n) := by rw [div_mul_cancel₀ _ hxn]
    _ = _ := by rw [← he]; ring

theorem ray_interval (s t : ℝ) (hst : s < t) :
    ∃ l r : ℝ, l < r ∧ ∀ q : ℚ, l < (q : ℝ) → (q : ℝ) < r →
      ∃ z ∈ cone s t, (z.1 : ℝ) ≠ 0 ∧ (z.2 : ℝ) = q * (z.1 : ℝ) ∧
        ∀ v : ℤ × ℤ, ∀ᶠ n : ℕ in atTop, v + scale n z ∈ cone s t := by
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico Real.pi_pos s (-(Real.pi/2))
  rw [zsmul_eq_mul] at hk
  obtain ⟨h1, h2⟩ := hk
  let a := s - (k : ℝ) * Real.pi
  let b := min (t - (k : ℝ) * Real.pi) (Real.pi/2)
  have hab : a < b := lt_min (sub_lt_sub_right hst _) (by unfold a; linarith)
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨d, hcd, hdb⟩ := exists_between hcb
  have hcl : -(Real.pi / 2) < c := lt_of_le_of_lt h1 hac
  have hcr := hcb.trans_le (min_le_right _ _)
  have hdl := hcl.trans hcd
  have hdr := hdb.trans_le (min_le_right _ _)
  have ht : Real.tan c < Real.tan d := by
    apply Real.arctan_lt_arctan_iff.mp
    rwa [Real.arctan_tan hcl hcr, Real.arctan_tan hdl hdr]
  have ray (q : ℚ) (hl : Real.tan c < q) (hr : (q : ℝ) < Real.tan d) :
      ∃ z ∈ cone s t, (z.1 : ℝ) ≠ 0 ∧ (z.2 : ℝ) = q * (z.1 : ℝ) ∧
        ∀ v : ℤ × ℤ, ∀ᶠ n : ℕ in atTop, v + scale n z ∈ cone s t := by
    have hl' := Real.arctan_lt_arctan_iff.mpr hl
    have hr' := Real.arctan_lt_arctan_iff.mpr hr
    rw [Real.arctan_tan hcl hcr] at hl'
    rw [Real.arctan_tan hdl hdr] at hr'
    let θ := Real.arctan q + (k : ℝ) * Real.pi
    have hθ₁ : s < θ := by unfold θ; unfold a at hac; linarith
    have hθ₂ : θ < t := by
      have := hdb.trans_le (min_le_left _ _)
      unfold θ
      linarith
    have hc : Real.cos θ ≠ 0 := by
      unfold θ
      rw [Real.cos_add_int_mul_pi]
      exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Real.cos_arctan_pos _).ne'
    have hh : Real.sin θ / Real.cos θ = q := by
      rw [← Real.tan_eq_sin_div_cos]
      simp [θ, Real.tan_add_int_mul_pi]
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    have he : (q.num : ℝ) = q * (q.den : ℝ) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ hd.ne']
    have hz (x y : ℤ) (hx : (x : ℝ) ≠ 0) (hy : (y : ℝ) = q * (x : ℝ))
        (hs : 0 ≤ (x : ℝ) / Real.cos θ) :
        ∃ z ∈ cone s t, (z.1 : ℝ) ≠ 0 ∧ (z.2 : ℝ) = q * (z.1 : ℝ) ∧
        ∀ v : ℤ × ℤ, ∀ᶠ n : ℕ in atTop, v + scale n z ∈ cone s t := by
      refine ⟨(x,y), ⟨x / Real.cos θ, θ, hs, hθ₁.le, hθ₂.le, ?_⟩, hx, hy, ?_⟩
      case refine_2 => exact translate_into (w := (x,y)) hx hy hθ₁ hθ₂ hc hs
      change ((x : ℝ), (y : ℝ)) = _
      rw [div_mul_cancel₀ _ hc, hy, ← hh]
      congr 1
      ring
    rcases hc.lt_or_gt with hl | hr
    · apply hz (-(q.den : ℤ)) (-q.num)
      · simp [hd.ne']
      · push_cast; rw [he]; ring
      · push_cast; exact div_nonneg_of_nonpos (by linarith) hl.le
    · apply hz q.den q.num
      · simp
      · simpa using he
      · exact div_nonneg (by positivity) hr.le
  exact ⟨_, _, ht, ray⟩

theorem rays_proved : Rays := by
  intro s t hst
  obtain ⟨_,_,ht,ray⟩ := ray_interval s t hst
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ht
  obtain ⟨p, hp, hp'⟩ := exists_rat_btwn hq'
  obtain ⟨u, hu, hu1, hu2,_⟩ := ray q hq hq'
  obtain ⟨v, hv, hv1, hv2,_⟩ := ray p (hq.trans hp) hp'
  refine ⟨u, hu, v, hv, fun h => hu1 (by simp [h]), fun h => hv1 (by simp [h]), ?_⟩
  intro i j hi hj he
  have hx := congrArg (fun z : ℤ × ℤ => (z.1 : ℝ)) he
  have hy := congrArg (fun z : ℤ × ℤ => (z.2 : ℝ)) he
  simp only [scale, Int.cast_mul, Int.cast_natCast, hu2, hv2] at hx hy
  apply hp.ne
  apply mul_right_cancel₀ (mul_ne_zero (by positivity : (i : ℝ) ≠ 0) hu1)
  calc
    _ = i * (q * (u.1 : ℝ)) := by ring
    _ = j * (p * (v.1 : ℝ)) := hy
    _ = _ := by rw [hx]; ring

theorem affine_proved : Affine := by
  intro f hf n z
  unfold value
  simp only [eval_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have h := (le_totalDegree hd).trans_lt hf
  rcases show d.degree = 0 ∨ d.sum (fun _ k => k) = 1 from
    (show d.sum (fun _ k => k) = 0 ∨ d.sum (fun _ k => k) = 1 by omega) with he | he
  · obtain rfl := (Finsupp.degree_eq_zero_iff d).mp he
    simp
    ring
  · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff _).mp he
    fin_cases i <;> simp [scale] <;> ring

theorem excludeLow_proved : ExcludeLow := by
  intro s t f hst hf hp
  exact (not_le.mpr hf) (lower rays_proved affine_proved s t f hst hp)

open PolynomialValues.Arithmetic.Deduction.BinaryValues

lemma specialize {K : Type} [Field K] (f : MvPolynomial (Fin 2) K) (a b : Polynomial K) (x : K) :
    Polynomial.eval x (MvPolynomial.eval₂ Polynomial.C ![a,b] f) =
      MvPolynomial.eval ![a.eval x, b.eval x] f := by
  change Polynomial.evalRingHom x _ = _
  rw [MvPolynomial.hom_eval₂]
  have hc : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id K := by
    ext t
    simp
  have he : (fun i : Fin 2 => Polynomial.evalRingHom x (![a,b] i)) =
      ![a.eval x, b.eval x] := by funext i; fin_cases i <;> rfl
  rw [hc, he, eval₂_id]

lemma test_curve (a b : Polynomial ℝ) {f g : RealForm} {U : Set ℝ} (hu : U.Infinite)
    (he : ∀ x ∈ U, MvPolynomial.eval ![a.eval x,b.eval x] f =
      MvPolynomial.eval ![a.eval x,b.eval x] g) (x : ℝ) :
    MvPolynomial.eval ![a.eval x,b.eval x] f = MvPolynomial.eval ![a.eval x,b.eval x] g := by
  rw [← specialize, ← specialize]
  congr 1
  apply Polynomial.eq_of_infinite_eval_eq
  apply hu.mono
  intro y hy
  exact (specialize f a b y).trans ((he y hy).trans (specialize g a b y).symm)

/-- The integral points of an arc with nonempty interior determine a real polynomial. -/
theorem cone_ext {s t : ℝ} (hst : s < t) {f g : RealForm}
    (he : ∀ z ∈ cone s t, value f z = value g z) : f = g := by
  obtain ⟨l,r,hlr,hray⟩ := ray_interval s t hst
  have line (q : ℚ) (hq : (q : ℝ) ∈ Set.Ioo l r) (x : ℝ) :
      MvPolynomial.eval ![x,(q : ℝ)*x] f = MvPolynomial.eval ![x,(q : ℝ)*x] g := by
    obtain ⟨z,hz,hx,hy,_⟩ := hray q hq.1 hq.2
    have hi : Function.Injective (fun i : ℕ => (i : ℝ) * (z.1 : ℝ)) := by
      intro i j hij
      exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hx hij)
    have h := test_curve Polynomial.X (Polynomial.C (q : ℝ) * Polynomial.X)
      (f := f) (g := g) (Set.infinite_range_of_injective hi) (by
        rintro _ ⟨i,rfl⟩
        simpa [value, scale, hy, mul_left_comm] using he _ (scale_mem hz i)) x
    simpa using h
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn hlr
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hp'
  have hpq : p < q := by exact_mod_cast hq
  apply MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite _)
  intro y hy
  have hpos : 0 < y 0 := hy 0 (Set.mem_univ _)
  let b := fun w : ℚ => (w : ℝ) * y 0
  have hinj : Function.Injective b := by
    intro u v huv
    exact Rat.cast_injective (α := ℝ) (mul_right_cancel₀ hpos.ne' huv)
  have h := test_curve (Polynomial.C (y 0)) Polynomial.X
    (f := f) (g := g) ((Set.Ioo_infinite hpq).image hinj.injOn) (by
      rintro _ ⟨w,⟨h₁,h₂⟩,rfl⟩
      have hw : (w : ℝ) ∈ Set.Ioo l r :=
        ⟨hp.trans (by exact_mod_cast h₁), lt_trans (by exact_mod_cast h₂) hq'⟩
      simpa [b] using line w hw (y 0)) (y 1)
  have ey : ![y 0,y 1] = y := by funext i; fin_cases i <;> rfl
  simpa only [Polynomial.eval_C, Polynomial.eval_X, ey] using h

def liftRat (f : BinaryPolynomial) : RealForm := MvPolynomial.map (algebraMap ℚ ℝ) f

lemma lifted_value (f : BinaryPolynomial) (z : ℤ × ℤ) :
    value (liftRat f) z = (integerEvaluation f z : ℝ) := by
  have e := MvPolynomial.map_eval (algebraMap ℚ ℝ) ![(z.1 : ℚ),(z.2 : ℚ)] f
  have hn : (algebraMap ℚ ℝ) ∘ ![(z.1 : ℚ),(z.2 : ℚ)] = ![(z.1 : ℝ),(z.2 : ℝ)] := by
    funext i; fin_cases i <;> simp
  rw [hn] at e
  exact e.symm

lemma lifted_degree (f : BinaryPolynomial) : (liftRat f).totalDegree = f.totalDegree := by
  unfold liftRat MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective f (algebraMap ℚ ℝ).injective]

/-- A rational-linear retraction fixes integral observations and hence all coefficients. -/
theorem rational_on_cone {s t : ℝ} (hst : s < t) {f : RealForm}
    (h : Set.MapsTo (value f) (cone s t) (Set.range (Nat.cast : ℕ → ℝ))) :
    ∃ g : BinaryPolynomial, f = liftRat g := by
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  let g : BinaryPolynomial := ∑ d ∈ f.support, monomial d (L (f.coeff d))
  have hmul (x : ℝ) (q : ℚ) : L (x * (q : ℝ)) = L x * q := by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hg (z : ℤ × ℤ) : integerEvaluation g z = L (value f z) := by
    unfold integerEvaluation evaluation g value
    rw [map_sum, MvPolynomial.eval_eq _ f, map_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [MvPolynomial.eval_monomial]
    unfold Finsupp.prod
    rw [← hmul]
    push_cast
    have hv : (fun i : Fin 2 => (( ![(z.1 : ℚ), (z.2 : ℚ)] i : ℚ) : ℝ)) =
        ![(z.1 : ℝ),(z.2 : ℝ)] := by funext i; fin_cases i <;> simp
    simp only [congrFun hv]
  refine ⟨g, cone_ext hst ?_⟩
  intro z hz
  obtain ⟨n,hn⟩ := h hz
  rw [lifted_value, hg, ← hn]
  have hn' := hmul 1 n
  simp only [one_mul, Rat.cast_natCast, hL] at hn'
  rw [hn', Rat.cast_natCast]

/-- Eventually integral polynomial samples are integral back to index zero. -/
lemma integral_back (F : ℝ → ℝ) (d : ℕ) (hd : (fwdDiff (1 : ℝ))^[d] F = 0)
    (h : ∀ᶠ n : ℕ in atTop, ∃ a : ℤ, F n = a) : ∀ n : ℕ, ∃ a : ℤ, F n = a := by
  induction d generalizing F with
  | zero =>
    change F = 0 at hd
    exact fun n => ⟨0, by simp [hd]⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hd
    have hi := ih _ hd (by
      filter_upwards [h, (tendsto_add_atTop_nat 1).eventually h] with n hn hn'
      obtain ⟨a,ha⟩ := hn
      obtain ⟨b,hb⟩ := hn'
      refine ⟨b-a,?_⟩
      simp only [Nat.cast_add, Nat.cast_one] at hb
      simp only [fwdDiff, hb, ha, Int.cast_sub])
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    intro n
    suffices ∀ k : ℕ, (∃ a : ℤ, F ↑(n+k) = a) → ∃ a : ℤ, F n = a by
      exact this N (hN _ (Nat.le_add_left _ _))
    intro k
    induction k with
    | zero => simp
    | succ k hk =>
      rintro ⟨b,hb⟩
      obtain ⟨a,ha⟩ := hi (n+k)
      apply hk
      refine ⟨b-a,?_⟩
      rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one] at hb
      rw [fwdDiff, hb] at ha
      rw [Int.cast_sub, ← ha]
      ring

theorem integer_on_lattice {s t : ℝ} (hst : s < t) {f : RealForm}
    (h : Set.MapsTo (value f) (cone s t) (Set.range (Nat.cast : ℕ → ℝ))) :
    ∀ z : ℤ × ℤ, ∃ a : ℤ, value f z = (a : ℝ) := by
  obtain ⟨l,r,hlr,ray⟩ := ray_interval s t hst
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlr
  obtain ⟨w,_,_,_,hw⟩ := ray q hq hq'
  intro z
  let A := Polynomial.C (z.1 : ℝ) + Polynomial.X * Polynomial.C (w.1 : ℝ)
  let B := Polynomial.C (z.2 : ℝ) + Polynomial.X * Polynomial.C (w.2 : ℝ)
  let p := MvPolynomial.eval₂ Polynomial.C ![A,B] f
  have he (n : ℕ) : p.eval (n : ℝ) = value f (z + scale n w) := by
    unfold p value
    rw [specialize]
    simp [A,B,scale]
  have hev : ∀ᶠ n : ℕ in atTop, ∃ a : ℤ, p.eval (n : ℝ) = (a : ℝ) := by
    filter_upwards [hw z] with n hn
    obtain ⟨m,hm⟩ := h hn
    exact ⟨m, by rw [he, ← hm, Int.cast_natCast]⟩
  have hi := integral_back p.eval _ p.fwdDiff_iter_degree_add_one_eq_zero hev 0
  rw [he] at hi
  rw [show scale 0 w = 0 by ext <;> simp [scale], add_zero] at hi
  exact hi

def box (a n : ℕ) : Finset (ℤ × ℤ) :=
  let I := Finset.Icc (-(↑(a*n) : ℤ)) (↑(a*n) : ℤ)
  I ×ˢ I

lemma box_size (a n : ℕ) (hn : 1 ≤ n) :
    ((box a n).card : ℝ) ≤ (2 * (a : ℝ) + 1)^2 * (n : ℝ)^2 := by
  have h : (Finset.Icc (-(↑(a*n) : ℤ)) (↑(a*n) : ℤ)).card = 2*(a*n)+1 := by
    rw [Int.card_Icc]
    omega
  unfold box
  rw [Finset.card_product, h, ← mul_pow, sq]
  push_cast
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  gcongr <;> nlinarith

lemma cube_index (N : ℝ) (hN : 2 ≤ N) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ)^3 ≤ N ∧ N < ((n : ℝ) + 1)^3 := by
  let x := N ^ ((3 : ℝ)⁻¹)
  have hx : 1 ≤ x := Real.one_le_rpow (by linarith) (by norm_num)
  have hp : x ^ 3 = N := by
    simpa using Real.rpow_inv_natCast_pow (n := 3) (by linarith : 0 ≤ N) (by norm_num)
  refine ⟨⌊x⌋₊, Nat.le_floor (by simpa using hx), ?_, ?_⟩
  · rw [← hp]
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by linarith)) _
  · rw [← hp]
    exact pow_lt_pow_left₀ (Nat.lt_floor_add_one x) (by linarith) (by decide)

lemma small_box (a n : ℕ) (N : ℝ) (hn : 1 ≤ n) (hN : 2 ≤ N)
    (hlo : (n : ℝ)^3 ≤ N) (hhi : N < ((n : ℝ) + 1)^3) :
    ((box a n).card : ℝ) ≤ (2 * (2 * (a : ℝ) + 1)^2) * N / Real.sqrt (Real.log N) := by
  have hp : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.mpr (Real.log_pos (by linarith))
  have hs : Real.sqrt (Real.log N) ≤ 2 * n := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    apply le_trans (Real.log_le_log (by linarith) hhi.le)
    rw [Real.log_pow]
    push_cast
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ) + 1)]
  apply (le_div_iff₀ hp).mpr
  calc
    _ ≤ (2 * (a : ℝ) + 1)^2 * (n : ℝ)^2 * (2 * n) :=
      mul_le_mul (box_size a n hn) hs hp.le (by positivity)
    _ = (2 * (2 * (a : ℝ) + 1)^2) * (n : ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

abbrev Plane := ℤ × ℤ

/-- Count only rational levels with no witness in a fixed multiple of the cube-root box.
    The domain is explicit so the same calculation works on an arbitrary closed sector. -/
def Far (D : Set Plane) (F : Plane → ℝ) : Prop :=
  ∃ (a : ℕ) (C : ℝ), ∀ (N : ℝ), 2 ≤ N → ∀ (n : ℕ), 1 ≤ n →
    (n : ℝ)^3 ≤ N → N < ((n : ℝ) + 1)^3 → ∀ T : Finset ℚ,
      (∀ r ∈ T, (∃ z ∈ D, F z = (r : ℝ)) ∧ |(r : ℝ)| ≤ N ∧
        ∀ z ∈ D, F z = (r : ℝ) → z ∉ box a n) →
      (T.card : ℝ) ≤ C * N / Real.sqrt (Real.log N)

def AllLevels (D : Set Plane) (F : Plane → ℝ) : Prop :=
  ∃ C : ℝ, ∀ (N : ℝ), 2 ≤ N → ∀ T : Finset ℚ,
    (∀ r ∈ T, (∃ z ∈ D, F z = (r : ℝ)) ∧ |(r : ℝ)| ≤ N) →
    (T.card : ℝ) ≤ C * N / Real.sqrt (Real.log N)

lemma far_iff (D : Set Plane) (F : Plane → ℝ) : Far D F ↔ AllLevels D F := by
  classical
  constructor
  · rintro ⟨a,C,h⟩
    refine ⟨C + 2 * (2 * (a : ℝ) + 1)^2, ?_⟩
    intro N hN T hT
    obtain ⟨n, hn, hlo, hhi⟩ := cube_index N hN
    let U : Finset ℚ := T.filter (fun r : ℚ => ∃ z ∈ D, F z = (r : ℝ) ∧ z ∈ box a n)
    have hc : U.card ≤ (box a n).card := by
      have hsub : U.image (Rat.cast : ℚ → ℝ) ⊆ (box a n).image F := by
        intro x hx
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨z,_,hz,hb⟩ := (Finset.mem_filter.mp hq).2
        exact Finset.mem_image.mpr ⟨z,hb,hz⟩
      rw [← Finset.card_image_of_injective U (Rat.cast_injective (α := ℝ))]
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hf := h N hN n hn hlo hhi (T \ U) (by
      intro r hr
      obtain ⟨ht,hu⟩ := Finset.mem_sdiff.mp hr
      exact ⟨(hT r ht).1, (hT r ht).2, fun z hz he hb =>
        hu (Finset.mem_filter.mpr ⟨ht,z,hz,he,hb⟩)⟩)
    rw [← Finset.card_sdiff_add_card_eq_card (show U ⊆ T from Finset.filter_subset _ _),
      Nat.cast_add, add_mul, add_div]
    exact add_le_add hf ((Nat.cast_le.mpr hc).trans (small_box a n N hn hN hlo hhi))
  · rintro ⟨C,h⟩
    exact ⟨1,C, fun N hN _ _ _ _ T hT => h N hN T (fun r hr => ⟨(hT r hr).1, (hT r hr).2.1⟩)⟩

lemma far_of_small_witnesses {D : Set Plane} {F : Plane → ℝ} (a : ℕ)
    (h : ∀ (n : ℕ), 1 ≤ n → ∀ r : ℚ, (∃ z ∈ D, F z = (r : ℝ)) →
      |(r : ℝ)| < ((n : ℝ) + 1)^3 → ∃ z ∈ D, F z = (r : ℝ) ∧ z ∈ box a n) : Far D F := by
  refine ⟨a,0,?_⟩
  intro N _ n hn _ hhi T hT
  have he : T = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨he,hr',hn'⟩ := hT r hr
    obtain ⟨z,hz,hv,hb⟩ := h n hn r he (hr'.trans_lt hhi)
    exact hn' z hz hv hb
  simp [he]

lemma missing_natural {D : Set Plane} {F : Plane → ℝ} (h : Far D F) :
    ¬ Set.SurjOn F D (Set.range (Nat.cast : ℕ → ℝ)) := by
  intro hs
  obtain ⟨C,hC⟩ := (far_iff D F).mp h
  obtain ⟨m,hm⟩ := exists_nat_gt (max 2 (Real.exp (C^2)))
  obtain ⟨hm2,hm'⟩ := max_lt_iff.mp hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hlog : C^2 < Real.log m := (Real.lt_log_iff_exp_lt hm0).mpr hm'
  have hsqrt : C < Real.sqrt (Real.log m) :=
    (le_abs_self _).trans_lt (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlog)
  let T := (Finset.range m).image (Nat.cast : ℕ → ℚ)
  have ht : T.card = m := by
    unfold T
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hc := hC m hm2.le T (by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    rw [Rat.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ i)]
    exact ⟨hs ⟨i,rfl⟩, Nat.cast_le.mpr (Finset.mem_range.mp hi).le⟩)
  rw [ht] at hc
  have hp : 0 < Real.sqrt (Real.log m) :=
    Real.sqrt_pos.mpr ((sq_nonneg C).trans_lt hlog)
  have hl := (le_div_iff₀ hp).mp hc
  exact (not_lt_of_ge hl) (by rw [mul_comm C]; exact mul_lt_mul_of_pos_left hsqrt hm0)

/-- This covers polynomial compositions whenever the inner values lie in one fixed
    rational lattice. Denominators may be incorporated into the outer polynomial. -/
def SingleParameter (D : Set Plane) (F : Plane → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, 2 ≤ p.natDegree ∧ ∀ z ∈ D, ∃ i : ℤ, F z = p.eval (i : ℝ)

lemma quadratic_bound (p : Polynomial ℝ) (hp : 2 ≤ p.natDegree) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℝ, 2 ≤ N → ∀ x : ℝ, |p.eval x| ≤ N →
      |x| ≤ B * Real.sqrt N := by
  have hn : p ≠ 0 := by intro e; simp [e] at hp
  have hd : ((Polynomial.X : Polynomial ℝ)^2).degree ≤ p.degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hn]
    exact_mod_cast hp
  obtain ⟨C,hC,h⟩ := (Polynomial.isBigO_cobounded_of_degree_le hd).exists_pos
  obtain ⟨a,_,ha⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp h.bound
  refine ⟨|a| + Real.sqrt C, by positivity, ?_⟩
  intro N hN x hx
  have hN' : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  rw [add_mul]
  by_cases he : a ≤ |x|
  · have hf := ha (x := x) (show a ≤ ‖x‖ by simpa using he)
    simp only [Real.norm_eq_abs, Polynomial.eval_pow, Polynomial.eval_X,
      abs_of_nonneg (sq_nonneg x)] at hf
    apply le_add_of_nonneg_of_le (by positivity)
    rw [← Real.sqrt_mul hC.le, Real.le_sqrt (abs_nonneg _) (mul_nonneg hC.le (by linarith)),
      sq_abs]
    exact hf.trans (mul_le_mul_of_nonneg_left hx hC.le)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact (le_of_not_ge he).trans ((le_abs_self _).trans
      (le_mul_of_one_le_right (abs_nonneg _) hN'))

theorem single_parameter_few {D : Set Plane} {F : Plane → ℝ}
    (h : SingleParameter D F) : AllLevels D F := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨B,hB,hb⟩ := quadratic_bound p hp
  refine ⟨2*B+1,?_⟩
  intro N hN T hT
  have hn : 0 < N := by linarith
  let m := ⌊B * Real.sqrt N⌋₊
  let I := Finset.Icc (-(m : ℤ)) (m : ℤ)
  have hsub : T.image (Rat.cast : ℚ → ℝ) ⊆ I.image (fun i : ℤ => p.eval (i : ℝ)) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨z,hz,he⟩,hb'⟩ := hT q hq
    obtain ⟨i,hi⟩ := h z hz
    have hv := hi.symm.trans he
    rw [← hv] at hb'
    have hm : i.natAbs ≤ m := Nat.le_floor (by simpa using hb N hN i hb')
    exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr (by omega), hv⟩
  have hc : T.card ≤ 2*m+1 := by
    rw [← Finset.card_image_of_injective T (Rat.cast_injective (α := ℝ))]
    apply (Finset.card_le_card hsub).trans
    apply Finset.card_image_le.trans
    unfold I
    rw [Int.card_Icc]
    omega
  have hlog := Real.log_pos (show 1 < N by linarith)
  have hs : Real.sqrt (Real.log N) ≤ Real.sqrt N :=
    Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos hn])
  have hm : (m : ℝ) ≤ B * Real.sqrt N := Nat.floor_le (by positivity)
  have hs' : 1 ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) hn.le]
    linarith
  have hu : (T.card : ℝ) ≤ (2 * B + 1) * Real.sqrt N := by
    have hh : (T.card : ℝ) ≤ ↑(2*m+1) := Nat.cast_le.mpr hc
    push_cast at hh
    nlinarith
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hlog)).mpr
  exact (mul_le_mul hu hs (by positivity) (by positivity)).trans
    (by rw [mul_assoc, Real.mul_self_sqrt hn.le])

theorem exists_nontrivial_satisfier :
    AllLevels Set.univ (fun z => (z.1 : ℝ)^2) := by
  apply single_parameter_few
  exact ⟨Polynomial.X ^ 2, by simp, fun z _ => ⟨z.1,by simp⟩⟩

theorem exists_counterexample_without_key_hyp :
    ¬ AllLevels Set.univ (fun z => (z.1 : ℝ)) := by
  intro h
  apply missing_natural ((far_iff _ _).mpr h)
  rintro _ ⟨n,rfl⟩
  exact ⟨(n,0),Set.mem_univ _, by simp⟩

-- The coefficient expansion and six evaluations adapt W10Collapse to integer values.
theorem quadratic_coeff_expansion (f : MvPolynomial (Fin 2) ℝ) (hdeg : f.totalDegree = 2) :
    f = C (f.coeff (Finsupp.single 0 2)) * X 0 ^ 2 +
      C (f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * (X 0 * X 1) +
      C (f.coeff (Finsupp.single 1 2)) * X 1 ^ 2 +
      C (f.coeff (Finsupp.single 0 1)) * X 0 +
      C (f.coeff (Finsupp.single 1 1)) * X 1 + C (f.coeff 0) := by
  classical
  have hs (s : Fin 2 →₀ ℕ) : s.sum (fun _ n => n) = s 0 + s 1 := by
    rw [Finsupp.sum_fintype]
    · exact Fin.sum_univ_two _
    · intros; rfl
  have heq (s : Fin 2 →₀ ℕ) : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
    ext i
    fin_cases i <;> simp
  rw [show (X 0 * X 1 : MvPolynomial (Fin 2) ℝ) =
    monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
      rw [X, X, monomial_mul_monomial]; simp]
  simp only [C_mul_X_pow_eq_monomial, C_mul_X_eq_monomial, C_mul_monomial, mul_one]
  rw [C_apply]
  apply MvPolynomial.ext
  intro s
  by_cases hcoeff : f.coeff s = 0
  · by_cases ha : s = Finsupp.single 0 2
    · subst s; simp [hcoeff, Finsupp.ext_iff, Fin.forall_fin_two]
    by_cases hb : s = Finsupp.single 0 1 + Finsupp.single 1 1
    · subst s; simp [hcoeff, Finsupp.ext_iff, Fin.forall_fin_two]
    by_cases hc : s = Finsupp.single 1 2
    · subst s; simp [hcoeff, Finsupp.ext_iff, Fin.forall_fin_two]
    by_cases hd : s = Finsupp.single 0 1
    · subst s; simp [hcoeff, Finsupp.ext_iff, Fin.forall_fin_two]
    by_cases he : s = Finsupp.single 1 1
    · subst s; simp [hcoeff, Finsupp.ext_iff, Fin.forall_fin_two]
    by_cases hg : s = 0
    · subst s; simp [hcoeff, Finsupp.ext_iff, Fin.forall_fin_two]
    simp [coeff_monomial, hcoeff, Ne.symm ha, Ne.symm hb, Ne.symm hc,
      Ne.symm hd, Ne.symm he, Ne.symm hg]
  · have hsupp : s ∈ f.support := mem_support_iff.mpr hcoeff
    have hsum : s 0 + s 1 ≤ 2 := by
      have hle := le_totalDegree hsupp
      rwa [hdeg, hs] at hle
    obtain h0 | h0 | h0 : s 0 = 0 ∨ s 0 = 1 ∨ s 0 = 2 := by omega
    · obtain h1 | h1 | h1 : s 1 = 0 ∨ s 1 = 1 ∨ s 1 = 2 := by omega
      all_goals rw [heq s]; simp [h0, h1, Finsupp.ext_iff, Fin.forall_fin_two]
    · obtain h1 | h1 : s 1 = 0 ∨ s 1 = 1 := by omega
      all_goals rw [heq s]; simp [h0, h1, Finsupp.ext_iff, Fin.forall_fin_two]
    · have h1 : s 1 = 0 := by omega
      rw [heq s]; simp [h0, h1, Finsupp.ext_iff, Fin.forall_fin_two]
theorem twice_normal_form (f : MvPolynomial (Fin 2) ℝ) (hdeg : f.totalDegree = 2)
    (e : ℤ × ℤ → ℤ)
    (hval : ∀ x y : ℤ, MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) :
    ∃ a b c d e' g : ℤ,
      (∀ x y : ℤ, 2 * (e (x, y) : ℤ) =
        a * (x : ℤ) ^ 2 + 2 * b * (x : ℤ) * (y : ℤ) + c * (y : ℤ) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + g) ∧
      2 * f = MvPolynomial.C (a : ℝ) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (2 * b : ℝ) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
        MvPolynomial.C (c : ℝ) * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (d : ℝ) * MvPolynomial.X 0 +
        MvPolynomial.C (e' : ℝ) * MvPolynomial.X 1 + MvPolynomial.C (g : ℝ) := by
  let A := f.coeff (Finsupp.single 0 2)
  let B := f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let C' := f.coeff (Finsupp.single 1 2)
  let D := f.coeff (Finsupp.single 0 1)
  let E := f.coeff (Finsupp.single 1 1)
  let G := f.coeff 0
  have hp : f = MvPolynomial.C A * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C B * (MvPolynomial.X 0 * MvPolynomial.X 1) +
      MvPolynomial.C C' * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C D * MvPolynomial.X 0 +
      MvPolynomial.C E * MvPolynomial.X 1 + MvPolynomial.C G := quadratic_coeff_expansion f hdeg
  have hv (x y : ℤ) : (e (x, y) : ℝ) =
      A * (x : ℝ) ^ 2 + B * (x : ℝ) * (y : ℝ) + C' * (y : ℝ) ^ 2 +
        D * (x : ℝ) + E * (y : ℝ) + G := by
    rw [← hval x y, hp]
    simp [mul_assoc]
  have h00 := hv 0 0
  have h10 := hv 1 0
  have h20 := hv 2 0
  have h01 := hv 0 1
  have h02 := hv 0 2
  have h11 := hv 1 1
  norm_num at h00 h10 h20 h01 h02 h11
  let a : ℤ := (e (2, 0) : ℤ) - 2 * (e (1, 0) : ℤ) + (e (0, 0) : ℤ)
  let b : ℤ := (e (1, 1) : ℤ) - (e (1, 0) : ℤ) - (e (0, 1) : ℤ) + (e (0, 0) : ℤ)
  let c : ℤ := (e (0, 2) : ℤ) - 2 * (e (0, 1) : ℤ) + (e (0, 0) : ℤ)
  let d : ℤ := -(e (2, 0) : ℤ) + 4 * (e (1, 0) : ℤ) - 3 * (e (0, 0) : ℤ)
  let e' : ℤ := -(e (0, 2) : ℤ) + 4 * (e (0, 1) : ℤ) - 3 * (e (0, 0) : ℤ)
  let g : ℤ := 2 * (e (0, 0) : ℤ)
  have ha : (a : ℝ) = 2 * A := by dsimp [a]; push_cast; linarith
  have hb : (b : ℝ) = B := by dsimp [b]; push_cast; linarith
  have hc : (c : ℝ) = 2 * C' := by dsimp [c]; push_cast; linarith
  have hd : (d : ℝ) = 2 * D := by dsimp [d]; push_cast; linarith
  have he : (e' : ℝ) = 2 * E := by dsimp [e']; push_cast; linarith
  have hg : (g : ℝ) = 2 * G := by dsimp [g]; push_cast; linarith
  refine ⟨a, b, c, d, e', g, ?_, ?_⟩
  · intro x y
    have hh : (2 : ℝ) * (e (x, y) : ℝ) =
        (a : ℝ) * (x : ℝ) ^ 2 + 2 * (b : ℝ) * (x : ℝ) * (y : ℝ) +
        (c : ℝ) * (y : ℝ) ^ 2 + (d : ℝ) * (x : ℝ) + (e' : ℝ) * (y : ℝ) + (g : ℝ) := by
      rw [hv, ha, hb, hc, hd, he, hg]
      ring
    exact_mod_cast hh
  · rw [hp, ha, hb, hc, hd, he, hg]
    simp only [map_mul, map_ofNat]
    ring

def twice (a b c d e g : ℤ) (z : Plane) : ℤ :=
  a * z.1 ^ 2 + 2*b*z.1*z.2 + c*z.2^2 + d*z.1 + e*z.2 + g

lemma late_positive {a b : ℝ} (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, 0 < b + n * a := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-b/a))] with n hn
  linarith [(div_lt_iff₀ ha).mp hn]

lemma late_slope {α : ℝ} {x y : ℤ} (hy : (0 : ℝ) < y) (hx : 0 < (x : ℝ))
    (h : (y : ℝ) < α * x) (v : Plane) :
    ∀ᶠ n : ℕ in atTop, v + scale n (x,y) ∈ cone 0 (Real.arctan α) := by
  have ha : 0 < α := pos_of_mul_pos_left (hy.trans h) hx.le
  filter_upwards [late_positive (b := (v.1 : ℝ)) hx, late_positive (b := (v.2 : ℝ)) hy,
    late_positive (b := α * (v.1 : ℝ) - v.2) (sub_pos.mpr h)] with n h₁ h₂ h₃
  change ((↑(v + scale n (x,y)).1 : ℝ), (↑(v + scale n (x,y)).2 : ℝ)) ∈
    AnySector.sector 0 (Real.arctan α)
  rw [slopeArc _ _ _ ha]
  simp only [Prod.fst_add, Prod.snd_add, scale, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  exact ⟨h₁.le,h₂.le,by linarith⟩

/-- A nonsingular quadratic has a rational centre. Translating symmetric points
    away from that centre along a common integral direction forces a collision. -/
theorem determinant_zero (a b c d e g : ℤ) {α : ℝ} (ha : 0 < α)
    (hi : Set.InjOn (twice a b c d e g) (cone 0 (Real.arctan α))) :
    a*c = b^2 := by
  by_contra hne
  let D := 2*(a*c-b^2)
  have hD : D ≠ 0 := mul_ne_zero (by decide) (sub_ne_zero.mpr hne)
  have hD' : 0 < ((D^2 : ℤ) : ℝ) := by exact_mod_cast sq_pos_of_ne_zero hD
  let W := fun (k : ℤ) (i : ℕ) => k + i * D^2
  have hw (k : ℤ) (u : ℝ) : ∃ i : ℕ, u < (W k i : ℝ) := by
    obtain ⟨i,hi⟩ := (late_positive (b := (k : ℝ) - u) hD').exists
    refine ⟨i,?_⟩
    unfold W
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    linarith
  obtain ⟨j,hj⟩ := hw (D*(a*e-b*d)) 0
  let y := W (D*(a*e-b*d)) j
  obtain ⟨i,hi'⟩ := hw (D*(c*d-b*e)) ((y : ℝ)/α)
  let x := W (D*(c*d-b*e)) i
  have hxy : (y : ℝ) < α * x := by rw [mul_comm]; exact (div_lt_iff₀ ha).mp hi'
  have hx : (0 : ℝ) < x := pos_of_mul_pos_right (hj.trans hxy) ha.le
  let A : ℤ := 2*a*i + 2*b*j + d
  let B : ℤ := 2*b*i + 2*c*j + e
  let p : Plane := ((i : ℤ)+B,(j : ℤ)-A)
  let q : Plane := ((i : ℤ)-B,(j : ℤ)+A)
  obtain ⟨n,hp,hq⟩ := ((late_slope hj hx hxy p).and (late_slope hj hx hxy q)).exists
  have rel : A * (b*x + c*y) = B * (a*x + b*y) := by
    unfold A B x y W D
    ring
  have he : twice a b c d e g (p + scale n (x,y)) =
      twice a b c d e g (q + scale n (x,y)) := by
    simp only [twice, Prod.fst_add, Prod.snd_add, scale, p, q]
    have hA : 2*a*(i : ℤ) + 2*b*(j : ℤ) + d = A := rfl
    have hB : 2*b*(i : ℤ) + 2*c*(j : ℤ) + e = B := rfl
    linear_combination 2*B*hA - 2*A*hB - 4*(n : ℤ)*rel
  have heq := add_right_cancel (hi hp hq he)
  have he₁ := congrArg Prod.fst heq
  have he₂ := congrArg Prod.snd heq
  simp only [p,q] at he₁ he₂
  have ex : x = D*(c*A-b*B) := by unfold x W D A B; ring
  have hx0 : x = 0 := by rw [ex, show A = 0 by omega, show B = 0 by omega]; ring
  exact hx.ne' (by rw [hx0, Int.cast_zero])

abbrev NPlane := ℕ × ℕ

def height (t : ℝ) (z : NPlane) : ℝ := z.1 + t * z.2

def strip (α t : ℝ) (n j : ℕ) : Finset NPlane :=
  Finset.Icc ⌈(j : ℝ) / α⌉₊ ⌊(1 / α + t) * n - t * j⌋₊ ×ˢ {j}

def triangle (α t : ℝ) (n : ℕ) : Finset NPlane :=
  (Finset.range (n+1)).biUnion (strip α t n)

lemma strip_width {α t : ℝ} (ha : 0 < α) (hl : 0 < 1 / α + t)
    {n j : ℕ} (hj : j ≤ n) :
    |((strip α t n j).card : ℝ) - (1 / α + t) * ((n : ℝ) - j)| ≤ 1 := by
  let x := (j : ℝ) / α
  let y := (1 / α + t) * n - t * j
  have hx : 0 ≤ x := by unfold x; positivity
  have hw : (1 / α + t) * ((n : ℝ) - j) = y - x := by unfold y x; ring
  have hxy : x ≤ y := sub_nonneg.mp (hw ▸ mul_nonneg hl.le
    (sub_nonneg.mpr (Nat.cast_le.mpr hj)))
  have hy := hx.trans hxy
  have hm : ⌈x⌉₊ ≤ ⌊y⌋₊ + 1 :=
    (Nat.ceil_le_ceil hxy).trans (Nat.ceil_le_floor_add_one y)
  rw [strip, Finset.card_product, Finset.card_singleton, mul_one, Nat.card_Icc, hw]
  change |(↑(⌊y⌋₊ + 1 - ⌈x⌉₊) : ℝ) - (y-x)| ≤ 1
  rw [Nat.cast_sub hm, Nat.cast_add, Nat.cast_one, abs_le]
  constructor <;> linarith [Nat.ceil_lt_add_one hx, Nat.le_ceil x, Nat.floor_le hy,
    Nat.lt_floor_add_one y]

lemma sum_width (L : ℝ) (n : ℕ) :
    2 * (∑ i ∈ Finset.range (n+1), L * ((n : ℝ) - i)) = L * n * (n+1) := by
  have h := Finset.sum_range_id_mul_two (n+1)
  rw [Nat.add_sub_cancel] at h
  have hh : (∑ i ∈ Finset.range (n+1), (i : ℝ)) * 2 = ((n : ℝ) + 1) * n := by
    have hh := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at hh
    exact hh
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  linear_combination -L * hh

theorem triangle_count {α t : ℝ} (ha : 0 < α) (hl : 0 < 1 / α + t) (n : ℕ) :
    |2 * ((triangle α t n).card : ℝ) - (1 / α + t) * n * (n+1)| ≤ 2 * (n+1) := by
  have hd : Set.PairwiseDisjoint (↑(Finset.range (n+1)) : Set ℕ) (strip α t n) := by
    intro i _ j _ hn
    apply Finset.disjoint_left.mpr
    intro z hi hj
    have hi' := Finset.mem_singleton.mp (Finset.mem_product.mp hi).2
    have hj' := Finset.mem_singleton.mp (Finset.mem_product.mp hj).2
    exact hn (hi'.symm.trans hj')
  rw [triangle, Finset.card_biUnion hd, Nat.cast_sum, ← sum_width, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using (Finset.sum_le_sum (s := Finset.range (n+1))
    (fun j hj => strip_width ha hl (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))

lemma triangle_mem {α t : ℝ} (ha : 0 < α) (hl : 0 < 1 / α + t) (n : ℕ) (z : NPlane) :
    z ∈ triangle α t n ↔ (z.2 : ℝ) ≤ α * z.1 ∧ height t z ≤ (1 / α + t) * n := by
  constructor
  · intro hz
    obtain ⟨j,hj,hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hz,he⟩ := Finset.mem_product.mp hz
    obtain rfl := (Finset.mem_singleton.mp he).symm
    have h₀ : 0 ≤ (1 / α + t) * n - t * z.2 := by
      have hj' : (z.2 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hu := mul_le_mul_of_nonneg_left hj' hl.le
      nlinarith [div_nonneg (Nat.cast_nonneg z.2 : (0 : ℝ) ≤ z.2) ha.le,
        show (1 / α) * z.2 = (z.2 : ℝ) / α by ring]
    rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff h₀, div_le_iff₀ ha] at hz
    unfold height
    constructor <;> linarith [hz.1,hz.2]
  rintro ⟨hz,he⟩
  have hs : (z.2 : ℝ) / α ≤ z.1 := (div_le_iff₀ ha).mpr (by rwa [mul_comm])
  unfold height at he
  have hj : (z.2 : ℝ) ≤ n := by
    apply le_of_mul_le_mul_left _ hl
    linarith [show (1 / α) * z.2 = (z.2 : ℝ) / α by ring]
  exact Finset.mem_biUnion.mpr ⟨z.2, Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hj)),
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hs,
      Nat.le_floor (by linarith)⟩, Finset.mem_singleton_self _⟩⟩

def wedge (α : ℝ) : Set NPlane := {z | (z.2 : ℝ) ≤ α*z.1}

lemma leading_le {a b d e : ℝ} (h : ∀ᶠ n : ℕ in atTop,
    a * (n : ℝ)^2 ≤ b * (n : ℝ)^2 + d * n + e) : a ≤ b := by
  by_contra! hlt
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨n,hn,h₁,h₂⟩ := (h.and ((ht.eventually (eventually_gt_atTop (|e|+1))).and
    (ht.eventually (eventually_gt_atTop ((d+1)/(a-b)))))).exists
  have hn' : 0 < (n : ℝ) := by linarith [abs_nonneg e]
  have hl := (div_lt_iff₀ (sub_pos.mpr hlt)).mp h₂
  nlinarith [mul_lt_mul_of_pos_right hl hn', le_abs_self e]

lemma pack_upper {F : NPlane → ℝ} {α : ℝ}
    (h : Set.BijOn F (wedge α) (Set.range (Nat.cast : ℕ → ℝ))) (U : Finset NPlane)
    (R : ℝ) (hr : 0 ≤ R) (hu : ∀ z ∈ U, z ∈ wedge α ∧ 2 * F z ≤ R) :
    2 * (U.card : ℝ) ≤ R + 2 := by
  classical
  let I := Finset.range (⌊R/2⌋₊ + 1)
  have hs : U.image F ⊆ I.image (Nat.cast : ℕ → ℝ) := by
    intro r hr'
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hr'
    obtain ⟨h₁,h₂⟩ := hu z hz
    obtain ⟨k,hk⟩ := h.1 h₁
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_floor (by linarith))), hk⟩
  have hc : U.card ≤ ⌊R/2⌋₊ + 1 := by
    rw [← Finset.card_image_of_injOn (f := F) (s := U)
      (h.2.1.mono (fun z hz => (hu z hz).1))]
    exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (Finset.card_range _).le)
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_add, Nat.cast_one] at hc'
  linarith [Nat.floor_le (by positivity : 0 ≤ R/2)]

lemma pack_lower {F : NPlane → ℝ} {α : ℝ}
    (h : Set.BijOn F (wedge α) (Set.range (Nat.cast : ℕ → ℝ))) (U : Finset NPlane)
    (R : ℝ) (hu : ∀ z ∈ wedge α, 2 * F z < R → z ∈ U) :
    R ≤ 2 * (U.card : ℝ) := by
  classical
  let I := Finset.range ⌈R/2⌉₊
  have hs : I.image (Nat.cast : ℕ → ℝ) ⊆ U.image F := by
    intro r hr
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨z,hz,he⟩ := h.2.2 (show (k : ℝ) ∈ Set.range (Nat.cast : ℕ → ℝ) from ⟨k,rfl⟩)
    have hk' : (k : ℝ) < R / 2 := Nat.lt_ceil.mp (Finset.mem_range.mp hk)
    exact Finset.mem_image.mpr ⟨z,hu z hz (by linarith),he⟩
  have hc := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_image_of_injective I Nat.cast_injective] at hc
  unfold I at hc
  rw [Finset.card_range] at hc
  linarith [Nat.le_ceil (R/2), (Nat.cast_le (α := ℝ)).mpr hc]

theorem packing_density {F : NPlane → ℝ} {α t a C : ℝ}
    (ha : 0 < α) (hl : 0 < 1/α + t) (ha' : 0 < a) (hc : 0 ≤ C)
    (h : Set.BijOn F (wedge α) (Set.range (Nat.cast : ℕ → ℝ)))
    (he : ∀ z ∈ wedge α, 0 ≤ height t z ∧
      |2*F z - a * height t z ^ 2| ≤ C * (height t z + 1)) :
    a * (1/α + t) = 1 := by
  let L := 1/α + t
  have h₁ : L ≤ a*L^2 := by
    apply leading_le (d := C*L+2-L) (e := C+4)
    filter_upwards with n
    have ht := triangle_count ha hl n
    change |2 * ((triangle α t n).card : ℝ) - L * n * (n+1)| ≤ 2 * (n+1) at ht
    have hU := pack_upper h (triangle α t n) (a*(L*n)^2+C*(L*n+1))
      (by unfold L; positivity) (by
        intro z hz
        obtain ⟨hw,hu⟩ := (triangle_mem ha hl n z).mp hz
        obtain ⟨hz',hv⟩ := he z hw
        refine ⟨hw,?_⟩
        change height t z ≤ L * n at hu
        have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz' hu 2) ha'.le
        linarith [(abs_le.mp hv).2, mul_le_mul_of_nonneg_left hu hc])
    linarith [(abs_le.mp ht).1]
  have h₂ : a*L^2 ≤ L := by
    apply leading_le (d := C*L+L+2) (e := C+2)
    have htend := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [htend.eventually (eventually_ge_atTop (C/(a*L)))] with n hn
    have hlarge := (div_le_iff₀ (mul_pos ha' hl)).mp hn
    have ht := triangle_count ha hl n
    change |2 * ((triangle α t n).card : ℝ) - L * n * (n+1)| ≤ 2 * (n+1) at ht
    have hD := pack_lower h (triangle α t n) (a*(L*n)^2-C*(L*n+1)) (by
      intro z hz hv
      apply (triangle_mem ha hl n z).mpr
      refine ⟨hz,?_⟩
      change height t z ≤ L * n
      by_contra! hgt
      have hlow : 0 ≤ a*(height t z + L*n)-C := by
        change C ≤ (n : ℝ)*(a*L) at hlarge
        linarith [mul_nonneg ha'.le (he z hz).1]
      linarith [mul_nonneg (sub_nonneg.mpr hgt.le) hlow, (abs_le.mp (he z hz).2).1])
    linarith [(abs_le.mp ht).2]
  apply mul_right_cancel₀ hl.ne'
  change a*L*L = 1*L
  linarith [le_antisymm h₁ h₂]

lemma triangle_capacity {F : NPlane → ℝ} {α β t B D E : ℝ}
    (ha : 0 < β) (hle : β ≤ α) (hl : 0 < 1/β + t)
    (h : Set.BijOn F (wedge α) (Set.range (Nat.cast : ℕ → ℝ)))
    (he : ∀ n : ℕ, ∀ z ∈ triangle β t n, 2*F z ≤ B*n^2 + D*n + E) : 1/β+t ≤ B := by
  let L := 1/β+t
  apply leading_le (d := D+2-L) (e := E+4)
  filter_upwards with n
  have ht := triangle_count ha hl n
  change |2 * ((triangle β t n).card : ℝ) - L * n * (n+1)| ≤ 2 * (n+1) at ht
  have h0 : ((0,0) : NPlane) ∈ triangle β t n := by
    rw [triangle_mem ha hl]
    simp only [height,Nat.cast_zero,mul_zero,zero_add]
    exact ⟨le_rfl, by positivity⟩
  obtain ⟨i,hi⟩ := h.1 (show ((0,0) : NPlane) ∈ wedge α by simp [wedge])
  have hu := pack_upper h (triangle β t n) (B*n^2+D*n+E)
    (by linarith [he n _ h0, show (0 : ℝ) ≤ i by positivity]) (by
      intro z hz
      exact ⟨((triangle_mem ha hl n z).mp hz).1.trans
        (mul_le_mul_of_nonneg_right hle (by positivity)),he n z hz⟩)
  linarith [(abs_le.mp ht).1]

theorem axis_positive {F : NPlane → ℝ} {α a b c d e g : ℝ} (ha : 0 < α)
    (h : Set.BijOn F (wedge α) (Set.range (Nat.cast : ℕ → ℝ)))
    (hv : ∀ z : NPlane, 2*F z = a*z.1^2 + 2*b*z.1*z.2+c*z.2^2 + d*z.1+e*z.2+g)
    (hd : a*c=b^2) : 0 < a := by
  have hn : 0 ≤ a := by
    apply leading_le (d := d) (e := g)
    filter_upwards with n
    obtain ⟨i,hi⟩ := h.1 (show (n,0) ∈ wedge α by simp [wedge, mul_nonneg ha.le])
    have hu := hv (n,0)
    simp only [Nat.cast_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hu
    linarith [show (0 : ℝ) ≤ i by positivity]
  apply lt_of_le_of_ne hn
  intro he
  subst a
  have hb : b = 0 := by nlinarith
  subst b
  let t := |c| + 1
  let L := 1/α+t
  have ht : 0 < t := by unfold t; positivity
  have hl : 0 < L := by unfold L; positivity
  have hcap := triangle_capacity ha le_rfl hl h (B := |c|) (D := |d| * L + |e|) (E := g) (by
    intro n z hz
    have hu := ((triangle_mem ha hl n z).mp hz).2
    change (z.1 : ℝ) + t*z.2 ≤ L*n at hu
    have hx : (z.1 : ℝ) ≤ L*n := by linarith [mul_nonneg ht.le (Nat.cast_nonneg z.2 : (0 : ℝ) ≤ z.2)]
    obtain ⟨j,hj,hm⟩ := Finset.mem_biUnion.mp hz
    have hj' := Finset.mem_singleton.mp (Finset.mem_product.mp hm).2
    have hy : (z.2 : ℝ) ≤ n := by rw [hj']; exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [hv]
    have hc := mul_le_mul (le_abs_self c) (pow_le_pow_left₀ (by positivity) hy 2)
      (sq_nonneg _) (abs_nonneg _)
    have hd' := mul_le_mul (le_abs_self d) hx (by positivity) (abs_nonneg _)
    have he' := mul_le_mul (le_abs_self e) hy (by positivity) (abs_nonneg _)
    linarith)
  unfold t at hcap
  linarith [one_div_pos.mpr ha]

lemma linear_error {F : NPlane → ℝ} {α a t d e g : ℝ}
    (ha : 0 < α) (hl : 0 < 1/α + t)
    (hv : ∀ z : NPlane, 2*F z = a*height t z ^ 2+d*z.1+e*z.2+g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ wedge α, 0 ≤ height t z ∧
      |2*F z-a*height t z^2| ≤ C*(height t z+1) := by
  let L := 1/α+t
  let B := |e-d*t|/L
  have hB : 0 ≤ B := div_nonneg (abs_nonneg _) hl.le
  refine ⟨|d|+B+|g|,by positivity,?_⟩
  intro z hz
  have hy : L*z.2 ≤ height t z := by
    have hx : (z.2 : ℝ) / α ≤ z.1 := (div_le_iff₀ ha).mpr (by rw [mul_comm]; exact hz)
    unfold L height
    rw [add_mul, one_div, inv_mul_eq_div]
    linarith
  have hn := (mul_nonneg hl.le (Nat.cast_nonneg z.2 : (0 : ℝ) ≤ z.2)).trans hy
  refine ⟨hn,?_⟩
  have he : 2*F z-a*height t z^2 = d*height t z + (e-d*t)*z.2 + g := by
    rw [hv]; unfold height; ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg (Nat.cast_nonneg z.2 : (0 : ℝ) ≤ z.2)]
  have hb := mul_le_mul_of_nonneg_left hy hB
  rw [← mul_assoc, show B*L = |e-d*t| from div_mul_cancel₀ _ hl.ne'] at hb
  nlinarith [abs_nonneg d, mul_nonneg (abs_nonneg g) hn]

theorem rank_one_density {F : NPlane → ℝ} {α a t d e g : ℝ}
    (ha : 0 < α) (h : Set.BijOn F (wedge α) (Set.range (Nat.cast : ℕ → ℝ)))
    (ha' : 0 < a) (hv : ∀ z : NPlane, 2*F z = a*height t z ^ 2+d*z.1+e*z.2+g) :
    a * (1/α+t) = 1 := by
  have hl : 0 < 1/α+t := by
    by_contra! hn
    let L := 1/(2*a)
    have hL : 0 < L := by unfold L; positivity
    have hh : 1/α < L-t := by linarith
    have hpos : 0 < L-t := (one_div_pos.mpr ha).trans hh
    let β := 1/(L-t)
    have hb : 0 < β := by unfold β; positivity
    have hle : β ≤ α := by
      unfold β
      rw [div_le_iff₀ hpos, mul_comm]
      exact ((div_lt_iff₀ ha).mp hh).le
    have heq : 1/β + t = L := by unfold β; rw [one_div_one_div]; ring
    have hβ : 0 < 1/β+t := heq.symm ▸ hL
    obtain ⟨C,hC,he⟩ := linear_error hb hβ hv
    have hh' := triangle_capacity hb hle hβ h (B := a*L^2) (D := C*L) (E := C) (by
      intro n z hz
      obtain ⟨hw,hu⟩ := (triangle_mem hb hβ n z).mp hz
      rw [heq] at hu
      obtain ⟨hz',hv'⟩ := he z hw
      have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz' hu 2) ha'.le
      linarith [(abs_le.mp hv').2, mul_le_mul_of_nonneg_left hu hC])
    rw [heq] at hh'
    have hhalf : a*L^2=L/2 := by unfold L; field_simp
    linarith
  obtain ⟨C,hC,he⟩ := linear_error ha hl hv
  exact packing_density ha hl ha' hC h he

theorem quadraticSlope_proved : QuadraticSlope := by
  intro α f ha h hdeg
  have h' := reindexSlope α f ha h
  choose w hw using integer_on_lattice (f := f) (Real.arctan_pos.mpr ha) h'.1
  obtain ⟨a,b,c,d,e,g,hv,_⟩ := twice_normal_form f hdeg w (fun x y => hw (x,y))
  have htw (z : Plane) : 2*w z = twice a b c d e g z := hv z.1 z.2
  have hinj : Set.InjOn (twice a b c d e g) (cone 0 (Real.arctan α)) := by
    intro z hz z' hz' he
    rw [← htw, ← htw] at he
    apply h'.2.1 hz hz'
    change value f z = value f z'
    rw [hw, hw, show w z = w z' by omega]
  have hd : (a : ℝ)*c = (b : ℝ)^2 := by
    exact_mod_cast determinant_zero a b c d e g ha hinj
  let F := fun z : NPlane => MvPolynomial.eval ![(z.1 : ℝ),(z.2 : ℝ)] f
  have hF : Set.BijOn F (wedge α) (Set.range (Nat.cast : ℕ → ℝ)) := h
  have he (z : NPlane) : 2*F z = (a : ℝ)*(z.1 : ℝ)^2 +
      2*(b : ℝ)*z.1*z.2 + (c : ℝ)*(z.2 : ℝ)^2 + (d : ℝ)*z.1 + (e : ℝ)*z.2+g := by
    have hz : F z = value f (up z) := by simp [F,value,up]
    rw [hz, hw]
    have hu := congrArg (Int.cast : ℤ → ℝ) (htw (up z))
    simpa only [twice, up, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_pow,
      Int.cast_natCast] using hu
  have ha' := axis_positive ha hF he hd
  let t := (b : ℝ) / a
  have hb : (a : ℝ)*t = b := mul_div_cancel₀ _ ha'.ne'
  have hc : (a : ℝ)*t^2 = c := by
    apply mul_left_cancel₀ ha'.ne'
    rw [hd, ← hb]; ring
  have hv' (z : NPlane) : 2*F z = (a : ℝ)*height t z ^ 2+(d : ℝ)*z.1+(e : ℝ)*z.2+g := by
    rw [he, ← hc, ← hb]
    unfold height
    ring
  have hp := rank_one_density ha hF ha' hv'
  have hα : (a : ℝ) = (1 - (b : ℝ))*α := by
    rw [mul_add, hb] at hp
    have h₁ : (a : ℝ)/α = 1-b := by rw [← mul_one_div]; linarith
    exact (div_eq_iff ha.ne').mp h₁
  have hne : (1 : ℤ)-b ≠ 0 := by
    have hb' : (1 : ℝ)-b ≠ 0 := fun h0 => ha'.ne' (by rw [hα,h0,zero_mul])
    exact_mod_cast hb'
  intro hirr
  apply (irrational_iff_ne_rational α).mp hirr a (1-b) hne
  rw [eq_div_iff (by exact_mod_cast hne), Int.cast_sub, Int.cast_one, hα, mul_comm]

lemma clear_values (p : Polynomial ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i : ℕ, ∃ k : ℤ, D * p.eval (i : ℚ) = (k : ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D,hD,hp⟩ := hp
    obtain ⟨E,hE,hq⟩ := hq
    refine ⟨D*E,by positivity,?_⟩
    intro i
    obtain ⟨j,hj⟩ := hp i
    obtain ⟨k,hk⟩ := hq i
    refine ⟨(E : ℤ)*j+D*k,?_⟩
    rw [Polynomial.eval_add]
    push_cast
    rw [← hj, ← hk]
    ring
  | monomial n a =>
    refine ⟨a.den,a.den_pos,fun i => ⟨a.num * (i : ℤ)^n,?_⟩⟩
    rw [Polynomial.eval_monomial]
    push_cast
    have he : (a.den : ℚ) * a = a.num :=
      by rw [mul_comm, ← eq_div_iff (by exact_mod_cast a.den_ne_zero), a.num_div_den]
    rw [← mul_assoc, he]

lemma modular_ray (f : BinaryPolynomial) (z w : Plane) {m : ℕ} (hm : 0 < m) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, ∃ k : ℤ,
      value (liftRat f) (z + scale (D*n) w) = value (liftRat f) z + m*(k : ℝ) := by
  let A := Polynomial.C (z.1 : ℚ) + Polynomial.X * Polynomial.C (w.1 : ℚ)
  let B := Polynomial.C (z.2 : ℚ) + Polynomial.X * Polynomial.C (w.2 : ℚ)
  let p := MvPolynomial.eval₂ Polynomial.C ![A,B] f
  have he (i : ℕ) : p.eval (i : ℚ) = integerEvaluation f (z + scale i w) := by
    unfold p integerEvaluation evaluation
    rw [specialize]
    simp [A,B,scale]
  have he0 : p.eval 0 = integerEvaluation f z := by
    simpa only [Nat.cast_zero, show scale 0 w = 0 by ext <;> simp [scale], add_zero] using he 0
  obtain ⟨q,hq⟩ := Polynomial.X_dvd_iff.mpr
    (show (p - Polynomial.C (p.eval 0)).coeff 0 = 0 by simp [Polynomial.coeff_zero_eq_eval_zero])
  obtain ⟨d,hd,h⟩ := clear_values q
  refine ⟨m*d, by positivity,?_⟩
  intro n
  obtain ⟨k,hk⟩ := h (m*d*n)
  have hv := congrArg (Polynomial.eval (↑(m*d*n) : ℚ)) hq
  rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at hv
  refine ⟨(n : ℤ)*k,?_⟩
  rw [lifted_value,lifted_value, ← he, ← he0]
  have hh : p.eval (↑(m*d*n) : ℚ) = p.eval 0 + m * (((n : ℤ)*k : ℤ) : ℚ) := by
    rw [Int.cast_mul, Int.cast_natCast, ← hk]
    rw [sub_eq_iff_eq_add] at hv
    rw [hv]
    push_cast
    ring
  rw [hh]
  push_cast
  rfl

/-- A polynomial choice of integral points on the tail of a progression. -/
def ProgressionSection (D : Set Plane) (F : Plane → ℝ) : Prop :=
  ∃ (m r : ℕ) (P Q : Polynomial ℝ), 0 < m ∧
    ∀ᶠ n : ℕ in atTop, ∃ z ∈ D, F z = (r : ℝ) + m*n ∧
      P.eval (F z) = (z.1 : ℝ) ∧ Q.eval (F z) = (z.2 : ℝ)

lemma section_line {f : BinaryPolynomial} {s t : ℝ} {m r : ℕ} {P Q : Polynomial ℝ}
    (hm : 0 < m)
    (h : ArcPair s t (liftRat f))
    (hp : ∀ᶠ n : ℕ in atTop, ∃ z ∈ cone s t, value (liftRat f) z = (r : ℝ) + m*n ∧
      P.eval (value (liftRat f) z) = (z.1 : ℝ) ∧ Q.eval (value (liftRat f) z) = (z.2 : ℝ))
    {z : Plane} (hz : value (liftRat f) z = (r : ℝ))
    {w : Plane} (hx : (w.1 : ℝ) ≠ 0) {q : ℚ} (hy : (w.2 : ℝ) = q * (w.1 : ℝ))
    (hw : ∀ᶠ n : ℕ in atTop, z + scale n w ∈ cone s t) :
    Q - Polynomial.C (z.2 : ℝ) = Polynomial.C (q : ℝ) * (P - Polynomial.C (z.1 : ℝ)) := by
  obtain ⟨D,hD,hmod⟩ := modular_ray f z w hm
  obtain ⟨N,hN⟩ := eventually_atTop.1 hp
  obtain ⟨K,hK⟩ := eventually_atTop.1 hw
  let F := value (liftRat f)
  let X := fun i : ℕ => z + scale (D*(K+i)) w
  have hX (i : ℕ) : X i ∈ cone s t :=
    hK _ ((Nat.le_add_right K i).trans (Nat.le_mul_of_pos_left _ hD))
  have hi : Function.Injective (fun i => F (X i)) := by
    intro i j he
    have h₁ := add_left_cancel (h.2.1 (hX i) (hX j) he)
    have h₂ := congrArg (fun u : Plane => (u.1 : ℝ)) h₁
    simp only [scale, Int.cast_mul, Int.cast_natCast] at h₂
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hD
      (Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hx h₂)))
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Set.infinite_range_of_injective hi).sdiff
    ((Set.finite_Iic (r+m*N)).image (Nat.cast : ℕ → ℝ))).mono
  rintro y ⟨⟨i,rfl⟩,hn⟩
  obtain ⟨k,hk⟩ := hmod (K+i)
  rw [hz] at hk
  change F (X i) = _ at hk
  obtain ⟨l,hl⟩ := h.1 (hX i)
  change (l : ℝ) = F (X i) at hl
  have hgt : (r : ℝ) + m*N < F (X i) := by
    rw [← hl]
    exact_mod_cast lt_of_not_ge (show ¬l ≤ r+m*N from fun e => hn ⟨l,e,hl⟩)
  have hnk : (N : ℝ) < k := by
    apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ m by positivity)
    linarith
  have hn' : (N : ℤ) < k := by exact_mod_cast hnk
  obtain ⟨u,hu,he,hP,hQ⟩ := hN k.toNat (by omega)
  have heq : u = X i := by
    apply h.2.1 hu (hX i)
    change F u = F (X i)
    rw [hk, ← show (k.toNat : ℝ) = (k : ℝ) by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k)]
    exact he
  subst u
  change Polynomial.eval (F (X i)) _ = Polynomial.eval (F (X i)) _
  rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_C, hP, hQ]
  simp only [X,Prod.fst_add,Prod.snd_add,scale,Int.cast_add,Int.cast_mul,Int.cast_natCast,hy]
  ring

theorem no_section {f : BinaryPolynomial} {s t : ℝ} (hst : s < t)
    (h : ArcPair s t (liftRat f)) : ¬ProgressionSection (cone s t) (value (liftRat f)) := by
  rintro ⟨m,r,P,Q,hm,hp⟩
  obtain ⟨z,hz,he⟩ := h.2.2 (show (r : ℝ) ∈ Set.range (Nat.cast : ℕ → ℝ) from ⟨r,rfl⟩)
  obtain ⟨l,u,hlu,ray⟩ := ray_interval s t hst
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlu
  obtain ⟨p,hp',hp''⟩ := exists_rat_btwn hq'
  obtain ⟨v,_,hvx,hvy,hv⟩ := ray q hq hq'
  obtain ⟨w,_,hwx,hwy,hw⟩ := ray p (hq.trans hp') hp''
  have e₁ := section_line hm h hp (z := z) he hvx hvy (hv z)
  have e₂ := section_line hm h hp (z := z) he hwx hwy (hw z)
  have hn : Polynomial.C (q : ℝ) ≠ Polynomial.C (p : ℝ) :=
    fun e => hp'.ne (Polynomial.C_injective e)
  have hP : P = Polynomial.C (z.1 : ℝ) := by
    by_contra hn'
    exact hn (mul_right_cancel₀ (sub_ne_zero.mpr hn') (e₁.symm.trans e₂))
  rw [hP, sub_self, mul_zero, sub_eq_zero] at e₁
  obtain ⟨n,⟨x,_,hval,h₁,h₂⟩,hn'⟩ := (hp.and (eventually_gt_atTop 0)).exists
  rw [hP,Polynomial.eval_C] at h₁
  rw [e₁,Polynomial.eval_C] at h₂
  have hx : z = x := Prod.ext (Int.cast_injective h₁) (Int.cast_injective h₂)
  subst x
  change value (liftRat f) z = (r : ℝ) at he
  linarith [show 0 < (m : ℝ)*n by positivity]

open PolynomialValues.Arithmetic.Deduction.BinaryValues

theorem transfer_landau (f : BinaryPolynomial) :
    LandauFew f ↔ AllLevels Set.univ (value (liftRat f)) := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro N hN T hT
    apply h N hN T
    intro q hq
    obtain ⟨⟨z,_,hz⟩,hb⟩ := hT q hq
    rw [lifted_value] at hz
    exact ⟨⟨z,Rat.cast_injective hz⟩,hb⟩
  rintro ⟨C,h⟩
  refine ⟨C,?_⟩
  intro N hN T hT
  apply h N hN T
  intro q hq
  obtain ⟨⟨z,hz⟩,hb⟩ := hT q hq
  exact ⟨⟨z,Set.mem_univ _,by rw [lifted_value,hz]⟩,hb⟩

/-- Remaining count for the full lattice. Only levels without a small witness matter. -/
def OutsideCount : Prop :=
  ∀ f : BinaryPolynomial, (∀ z, 0 ≤ integerEvaluation f z) →
    ¬SingleParameter Set.univ (value (liftRat f)) → Far Set.univ (value (liftRat f))

/-- The remaining geometric descent for unbounded-below high-degree polynomials.
    A section on just one progression suffices. -/
def SectionDescent : Prop :=
  ∀ (s t : ℝ) (f : BinaryPolynomial), s < t → 2 < f.totalDegree →
    (∀ z : Plane, ∃ a : ℤ, value (liftRat f) z = (a : ℝ)) →
    ¬BddBelow (Set.range (integerEvaluation f)) →
    ¬SingleParameter (cone s t) (value (liftRat f)) →
    ArcPair s t (liftRat f) → ProgressionSection (cone s t) (value (liftRat f))

theorem counts_of_outside (h : OutsideCount) : NonnegativeCounts := by
  intro f hf
  apply (transfer_landau f).mpr
  by_cases hs : SingleParameter Set.univ (value (liftRat f))
  · exact single_parameter_few hs
  exact (far_iff _ _).mp (h f hf hs)

theorem high_of_descent (few : BinaryValues.FewIfBelow) (desc : SectionDescent) :
    ExcludeHigh := by
  intro s t f hst hd hp
  obtain ⟨p,rfl⟩ := rational_on_cone (f := f) hst hp.1
  rw [lifted_degree] at hd
  have hu : ¬BddBelow (Set.range (integerEvaluation p)) := by
    intro hb
    have hf := (transfer_landau p).mp (few p hb)
    apply missing_natural ((far_iff _ _).mpr hf)
    exact hp.2.2.mono (Set.subset_univ _) (Set.Subset.refl _)
  have hn : ¬SingleParameter (cone s t) (value (liftRat p)) :=
    fun h => missing_natural ((far_iff _ _).mpr (single_parameter_few h)) hp.2.2
  exact no_section hst hp (desc s t p hst hd
    (integer_on_lattice (f := liftRat p) hst hp.1) hu hn hp)

end
end Row27

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Row27
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter NumberField
open OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial

-- [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.truncated_height_inequality]
def TVSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (h_KD h_A : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h_KD → Weil A h_A →
        ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
          supp x.val ∉ Z → Module.finrank K P.F ≤ r →
          h_KD x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * h_A x + C

def TVOne : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (h_KD h_A : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h_KD → Weil A h_A →
        ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
          supp x.val ∉ Z → Module.finrank K P.F ≤ 1 →
          h_KD x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * h_A x + C

theorem fixedTV (v : TVSpec) : TVOne := by
  intro K _ _ X π _ _ _ D hD A hA hbig M ε hε
  exact v (K := K) X π D hD A hA hbig M 1 le_rfl ε hε

end Row27

namespace Row27
open PolynomialValues.Arithmetic.Deduction PolynomialValues.Arithmetic.Deduction.AnySector
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Filter Polynomial
noncomputable section

/-- A closed arc of length at most π is the intersection of two oriented
half-planes. Rotation at its lower endpoint handles all real angles. -/
theorem short_arc {s t : ℝ} (hst : s < t) (hw : t - s ≤ Real.pi) (x y : ℝ) :
    (x,y) ∈ sector s t ↔
      0 ≤ y*Real.cos s - x*Real.sin s ∧ 0 ≤ x*Real.sin t - y*Real.cos t := by
  constructor
  · rintro ⟨r,θ,hr,hs,ht,h⟩
    injection h with hx hy
    rw [hx,hy]
    constructor
    · have h' := mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith : 0 ≤ θ-s) (by linarith))
      rw [Real.sin_sub] at h'
      linarith
    · have h' := mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith : 0 ≤ t-θ) (by linarith))
      rw [Real.sin_sub] at h'
      linarith
  rintro ⟨h₁,h₂⟩
  let z : ℂ := ⟨x*Real.cos s + y*Real.sin s, y*Real.cos s - x*Real.sin s⟩
  have ha : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr h₁
  have hc : ‖z‖ * Real.cos z.arg = x*Real.cos s + y*Real.sin s := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * Real.sin z.arg = y*Real.cos s - x*Real.sin s := Complex.norm_mul_sin_arg z
  have htrig := Real.sin_sq_add_cos_sq s
  have he : (x,y) = (‖z‖ * Real.cos (s+z.arg), ‖z‖ * Real.sin (s+z.arg)) := by
    rw [Real.cos_add,Real.sin_add]
    apply Prod.ext
    · dsimp
      linear_combination -x*htrig - Real.cos s * hc + Real.sin s * hs
    · dsimp
      linear_combination -y*htrig - Real.sin s * hc - Real.cos s * hs
  by_cases hz : z = 0
  · refine ⟨0,s,by norm_num,le_rfl,hst.le,?_⟩
    simpa [hz] using he
  refine ⟨‖z‖,s+z.arg,norm_nonneg _,by linarith,?_,he⟩
  by_contra! hbad
  have ha' := Complex.arg_le_pi z
  have hp := mul_pos (norm_pos_iff.mpr hz) (Real.sin_pos_of_pos_of_lt_pi
    (by linarith : 0 < s+z.arg-t) (by linarith))
  rw [Real.sin_sub] at hp
  injection he with hx hy
  rw [hx,hy] at h₂
  linarith

lemma eventual_sign (p : ℝ[X]) :
    ∃ N : ℝ, ∀ x y : ℝ, N ≤ x → N ≤ y → 0 ≤ p.eval x → 0 ≤ p.eval y := by
  rcases lt_or_ge 0 p.degree with h | h
  · rcases le_total 0 p.leadingCoeff with hp | hp
    · obtain ⟨N,hN⟩ := eventually_atTop.1
        ((p.tendsto_atTop_of_leadingCoeff_nonneg h hp).eventually (eventually_ge_atTop 0))
      exact ⟨N,fun _ y _ hy _ => hN y hy⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((p.tendsto_atBot_of_leadingCoeff_nonpos h hp).eventually (eventually_lt_atBot 0))
    exact ⟨N,fun x _ hx _ he => ((hN x hx).not_ge he).elim⟩
  rw [eq_C_of_degree_le_zero h]
  exact ⟨0,by simp⟩

/-- A real polynomial path eventually stays in or stays out of any closed
angular sector. The width is unrestricted, even beyond one full turn. -/
theorem sector_tail (p q : ℝ[X]) {s t : ℝ} (hst : s < t) :
    ∃ N : ℝ, ∀ x y : ℝ, N ≤ x → N ≤ y →
      (p.eval x,q.eval x) ∈ sector s t → (p.eval y,q.eval y) ∈ sector s t := by
  have hp := Real.pi_pos
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-s)/Real.pi)
  have hw := (div_lt_iff₀ hp).mp hn
  clear hn
  induction n generalizing s with
  | zero => norm_num at hw; linarith
  | succ n ih =>
    push_cast at hw
    by_cases h : t-s ≤ Real.pi
    · obtain ⟨A,hA⟩ := eventual_sign (q*C (Real.cos s) - p*C (Real.sin s))
      obtain ⟨B,hB⟩ := eventual_sign (p*C (Real.sin t) - q*C (Real.cos t))
      simp only [eval_sub,eval_mul,eval_C] at hA hB
      refine ⟨max A B,?_⟩
      intro x y hx hy hmem
      rw [short_arc hst h] at hmem ⊢
      exact ⟨hA x y (max_le_iff.mp hx).1 (max_le_iff.mp hy).1 hmem.1,
        hB x y (max_le_iff.mp hx).2 (max_le_iff.mp hy).2 hmem.2⟩
    let r := s+Real.pi
    have hsr : s < r := by unfold r; linarith
    have hrt : r < t := by unfold r; linarith
    have hr : r-s ≤ Real.pi := by unfold r; linarith
    obtain ⟨A,hA⟩ := eventual_sign (q*C (Real.cos s) - p*C (Real.sin s))
    obtain ⟨B,hB⟩ := eventual_sign (p*C (Real.sin r) - q*C (Real.cos r))
    simp only [eval_sub,eval_mul,eval_C] at hA hB
    obtain ⟨D,hD⟩ := ih hrt (by unfold r; linarith)
    refine ⟨max (max A B) D,?_⟩
    rintro x y hx hy ⟨R,θ,hR,h₁,h₂,he⟩
    obtain ⟨hx',hxD⟩ := max_le_iff.mp hx
    obtain ⟨hy',hyD⟩ := max_le_iff.mp hy
    rcases le_total θ r with hθ | hθ
    · have hx₁ := (short_arc hsr hr (p.eval x) (q.eval x)).mp ⟨R,θ,hR,h₁,hθ,he⟩
      obtain ⟨a,b,ha,hb,hc,hd⟩ := (short_arc hsr hr (p.eval y) (q.eval y)).mpr
        ⟨hA x y (max_le_iff.mp hx').1 (max_le_iff.mp hy').1 hx₁.1,
         hB x y (max_le_iff.mp hx').2 (max_le_iff.mp hy').2 hx₁.2⟩
      exact ⟨a,b,ha,hb,hc.trans hrt.le,hd⟩
    obtain ⟨a,b,ha,hb,hc,hd⟩ := hD x y hxD hyD ⟨R,θ,hR,hθ,h₂,he⟩
    exact ⟨a,b,ha,hsr.le.trans hb,hc,hd⟩

/-- Polynomial coordinates at the levels r + m n^a, with requirements
only for sufficiently large natural n. Integrality at zero will be proved. -/
def PowerLift (s t : ℝ) (f : BinaryPolynomial) (r m a : ℕ) (P Q : ℚ[X]) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ z ∈ cone s t,
    value (liftRat f) z = (r : ℝ) + m*(n : ℝ)^a ∧
    P.eval (n : ℚ) = (z.1 : ℚ) ∧ Q.eval (n : ℚ) = (z.2 : ℚ)

lemma tail_poly_eq {p q : ℚ[X]} (h : ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) = q.eval (n : ℚ)) :
    p = q := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  apply Polynomial.eq_of_infinite_eval_eq
  have hi : Function.Injective (fun n : ℕ => ((N+n : ℕ) : ℚ)) :=
    fun _ _ h => Nat.add_left_cancel (Nat.cast_injective (R := ℚ) h)
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n,rfl⟩
  exact hN _ (Nat.le_add_right N n)

lemma powers_cofinal {a : ℕ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => n^a) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun n => Nat.le_self_pow ha.ne' n) tendsto_id

theorem agree_covers {s t : ℝ} {f : BinaryPolynomial} {r m a b : ℕ}
    {P Q U V : ℚ[X]} (h : ArcPair s t (liftRat f)) (ha : 0 < a) (hb : 0 < b)
    (hp : PowerLift s t f r m a P Q) (hu : PowerLift s t f r m b U V) :
    expand ℚ b P = expand ℚ a U ∧ expand ℚ b Q = expand ℚ a V := by
  have eqs : ∀ᶠ n : ℕ in atTop,
      (expand ℚ b P).eval (n : ℚ) = (expand ℚ a U).eval (n : ℚ) ∧
      (expand ℚ b Q).eval (n : ℚ) = (expand ℚ a V).eval (n : ℚ) := by
    filter_upwards [(powers_cofinal hb).eventually hp, (powers_cofinal ha).eventually hu]
      with n hn hn'
    obtain ⟨z,hz,ez,px,qy⟩ := hn
    obtain ⟨w,hw,ew,ux,vy⟩ := hn'
    have he : z = w := by
      apply h.2.1 hz hw
      change value (liftRat f) z = value (liftRat f) w
      rw [ez,ew,Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul,Nat.mul_comm a b]
    subst w
    simp only [Nat.cast_pow] at px qy ux vy
    simp only [expand_eval,px,qy,ux,vy,and_self]
  exact ⟨tail_poly_eq (eqs.mono fun _ h => h.1),tail_poly_eq (eqs.mono fun _ h => h.2)⟩

/-- Coefficient proof of the intersection ℚ[X^a] ∩ ℚ[X^b] = ℚ[X^(ab)]
for coprime positive exponents, in the form needed for descent. -/
theorem unpower {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : Nat.Coprime a b)
    {P U : ℚ[X]} (h : expand ℚ b P = expand ℚ a U) :
    P = expand ℚ a (contract a P) := by
  ext n
  rw [coeff_expand ha]
  split
  next hn => rw [coeff_contract ha.ne',Nat.div_mul_cancel hn]
  next hn =>
    have hnd : ¬a ∣ n*b := fun e => hn (hc.dvd_of_dvd_mul_right e)
    rw [← coeff_expand_mul hb P n,h,coeff_expand ha,ite_eq_right hnd]

lemma real_eval (P : ℚ[X]) (x : ℚ) :
    (P.map (algebraMap ℚ ℝ)).eval (x : ℝ) = ((P.eval x : ℚ) : ℝ) :=
  P.eval_map_apply (algebraMap ℚ ℝ) x

lemma integral_sample {P : ℚ[X]} {a : ℕ} (ha : 0 < a)
    (h : ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, P.eval ((n : ℚ)^a) = z) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, ∃ z : ℤ, P.eval ((D*n : ℕ) : ℚ) = z := by
  let T := (expand ℚ a P).map (algebraMap ℚ ℝ)
  have hev : ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, T.eval (n : ℝ) = z := by
    filter_upwards [h] with n hn
    obtain ⟨z,hz⟩ := hn
    refine ⟨z,?_⟩
    have h' := real_eval (expand ℚ a P) n
    rw [expand_eval,hz] at h'
    simpa only [T,Rat.cast_natCast,Rat.cast_intCast] using h'
  obtain ⟨i,hi⟩ := integral_back T.eval _ T.fwdDiff_iter_degree_add_one_eq_zero hev 0
  have h0 : P.eval 0 = (i : ℚ) := by
    have he := real_eval (expand ℚ a P) 0
    rw [expand_eval,zero_pow ha.ne', Rat.cast_zero] at he
    rw [Nat.cast_zero] at hi
    apply Rat.cast_injective (α := ℝ)
    rw [← he,Rat.cast_intCast]
    exact hi
  obtain ⟨q,hq⟩ := Polynomial.X_dvd_iff.mpr
    (show (P - C (P.eval 0)).coeff 0 = 0 by simp [coeff_zero_eq_eval_zero])
  obtain ⟨D,hD,hq'⟩ := clear_values q
  refine ⟨D,hD,?_⟩
  intro n
  obtain ⟨j,hj⟩ := hq' (D*n)
  refine ⟨i+n*j,?_⟩
  have hh := congrArg (Polynomial.eval (↑(D*n) : ℚ)) hq
  rw [eval_sub,eval_C,eval_mul,eval_X,h0] at hh
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,← hj]
  rw [sub_eq_iff_eq_add] at hh
  rw [hh]
  push_cast
  ring

lemma section_identity {s t : ℝ} {f : BinaryPolynomial} {r m a : ℕ}
    {P Q : ℚ[X]} (ha : 0 < a) (h : PowerLift s t f r m a (expand ℚ a P) (expand ℚ a Q)) :
    ∀ x : ℚ, MvPolynomial.eval ![P.eval x,Q.eval x] f = (r : ℚ)+m*x := by
  let T := MvPolynomial.eval₂ C ![P,Q] f
  have he : T = C (r : ℚ) + C (m : ℚ)*X := by
    apply expand_injective ha
    apply tail_poly_eq
    filter_upwards [h] with n hn
    obtain ⟨z,_,hz,hp,hq⟩ := hn
    simp only [expand_eval] at hp hq
    rw [expand_eval,expand_eval,eval_add,eval_mul,eval_C,eval_C,eval_X]
    unfold T
    rw [specialize,hp,hq]
    rw [lifted_value] at hz
    change integerEvaluation f z = _
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hz
  intro x
  rw [← specialize]
  change T.eval x = _
  rw [he,eval_add,eval_C,eval_mul,eval_C,eval_X]

/-- A parametrization on powers already known to factor through the power
map extends to a full progression, including both integral coordinates and
the original real sector (with both boundary rays). -/
theorem lift_to_progression {s t : ℝ} {f : BinaryPolynomial} {r m a : ℕ}
    {P Q : ℚ[X]} (hst : s < t) (hm : 0 < m) (ha : 0 < a)
    (h : PowerLift s t f r m a (expand ℚ a P) (expand ℚ a Q)) :
    ProgressionSection (cone s t) (value (liftRat f)) := by
  obtain ⟨D,hD,hp⟩ := integral_sample (P := P) ha (by
    filter_upwards [h] with n hn
    obtain ⟨z,_,_,hz,_⟩ := hn
    exact ⟨z.1,by simpa only [expand_eval] using hz⟩)
  obtain ⟨E,hE,hq⟩ := integral_sample (P := Q) ha (by
    filter_upwards [h] with n hn
    obtain ⟨z,_,_,_,hz⟩ := hn
    exact ⟨z.2,by simpa only [expand_eval] using hz⟩)
  let A := P.map (algebraMap ℚ ℝ)
  let B := Q.map (algebraMap ℚ ℝ)
  let R := (X - C (r : ℝ)) * C ((m : ℝ)⁻¹)
  obtain ⟨N,hN⟩ := sector_tail A B hst
  have large : ∀ᶠ n : ℕ in atTop, N ≤ ((n^a : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp (powers_cofinal ha)).eventually (eventually_ge_atTop N)
  obtain ⟨i,⟨w,hw,_,hw₁,hw₂⟩,hi⟩ := (h.and large).exists
  have path : (A.eval (↑(i^a) : ℝ),B.eval (↑(i^a) : ℝ)) ∈ sector s t := by
    have hx := real_eval P ((i : ℚ)^a)
    have hy := real_eval Q ((i : ℚ)^a)
    rw [expand_eval] at hw₁ hw₂
    rw [hw₁] at hx
    rw [hw₂] at hy
    push_cast at hx hy ⊢
    change (A.eval ((i : ℝ)^a),B.eval ((i : ℝ)^a)) ∈ _
    rw [show A.eval ((i : ℝ)^a) = (w.1 : ℝ) from hx,
      show B.eval ((i : ℝ)^a) = (w.2 : ℝ) from hy]
    exact hw
  refine ⟨m*(D*E),r,A.comp R,B.comp R,by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N)] with n hn
  let j := D*E*n
  have hj : N ≤ (j : ℝ) := hn.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by positivity)))
  obtain ⟨x,hx⟩ := hp (E*n)
  obtain ⟨y,hy⟩ := hq (D*n)
  rw [← Nat.mul_assoc] at hx
  rw [← Nat.mul_assoc,Nat.mul_comm E D] at hy
  have hA : A.eval (j : ℝ) = (x : ℝ) := by
    have he := real_eval P j
    rw [hx] at he
    simpa only [Rat.cast_natCast,Rat.cast_intCast] using he
  have hB : B.eval (j : ℝ) = (y : ℝ) := by
    have he := real_eval Q j
    rw [hy] at he
    simpa only [Rat.cast_natCast,Rat.cast_intCast] using he
  have hv : value (liftRat f) (x,y) = (r : ℝ) + (m : ℝ)*j := by
    have he := section_identity ha h j
    rw [hx,hy] at he
    rw [lifted_value]
    change ((integerEvaluation f (x,y) : ℚ) : ℝ) = _
    rw [show integerEvaluation f (x,y) = (r : ℚ)+m*(j : ℚ) from he]
    push_cast
    rfl
  refine ⟨(x,y),?_,?_,?_,?_⟩
  · have hxy := hN _ _ hi hj path
    rw [hA,hB] at hxy
    exact hxy
  · rw [hv]
    unfold j
    push_cast
    ring
  · rw [eval_comp,hv,show R.eval ((r : ℝ)+m*j) = (j : ℝ) by
      simp [R]; field_simp,hA]
  · rw [eval_comp,hv,show R.eval ((r : ℝ)+m*j) = (j : ℝ) by
      simp [R]; field_simp,hB]

def TwoCovers (s t : ℝ) (f : BinaryPolynomial) : Prop :=
  ∃ (r m a b : ℕ) (P Q U V : ℚ[X]), 0 < m ∧ 1 < a ∧ 1 < b ∧ Nat.Coprime a b ∧
    PowerLift s t f r m a P Q ∧ PowerLift s t f r m b U V

theorem descent_two_covers {s t : ℝ} {f : BinaryPolynomial}
    (hst : s < t) (h : ArcPair s t (liftRat f)) (hc : TwoCovers s t f) :
    ProgressionSection (cone s t) (value (liftRat f)) := by
  obtain ⟨r,m,a,b,P,Q,U,V,hm,ha,hb,c,hp,hu⟩ := hc
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  obtain ⟨e₁,e₂⟩ := agree_covers h ha' hb' hp hu
  rw [unpower ha' hb' c e₁,unpower ha' hb' c e₂] at hp
  exact lift_to_progression hst hm ha' hp

/-- Strip pairs of prime factors at any prescribed set of primes. -/
lemma strip_pairs (S : Set ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ)
    (hn : 0 < n) (he : ∀ p ∈ S, Even (n.factorization p)) :
    ∃ b u : ℕ, 0 < b ∧ 0 < u ∧ n = b^2*u ∧ ∀ p ∈ S, ¬p ∣ u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hh : ∀ p ∈ S, ¬p ∣ n
    · exact ⟨1,n,by decide,hn,by simp,hh⟩
    push Not at hh
    obtain ⟨p,hp,hd⟩ := hh
    have hpp := hS p hp
    have hf := hpp.factorization_pos_of_dvd hn.ne' hd
    obtain ⟨a,ha⟩ := he p hp
    obtain ⟨k,hk⟩ := (hpp.pow_dvd_iff_le_factorization hn.ne').mpr
      (show 2 ≤ n.factorization p by omega)
    have hk' : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hk; omega
    have hkn : k < n := by
      rw [hk]
      exact lt_mul_of_one_lt_left hk' (one_lt_pow₀ hpp.one_lt (by decide : 2 ≠ 0))
    have hev (q : ℕ) (hq : q ∈ S) : Even (k.factorization q) := by
      obtain ⟨c,hc⟩ := he q hq
      rw [hk, Nat.factorization_mul (pow_ne_zero _ hpp.ne_zero) hk'.ne', Nat.factorization_pow,
        Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hc
      exact ⟨c-p.factorization q, by omega⟩
    obtain ⟨b,u,hb,hu,hbu,hfree⟩ := ih k hkn hk' hev
    exact ⟨p*b,u,Nat.mul_pos hpp.pos hb,hu,by rw [hk,hbu]; ring,hfree⟩

def CoreSieve (S : Set ℕ) (C : ℝ) : Prop :=
  ∀ X : ℝ, 2 ≤ X → ∀ U : Finset ℕ,
    (∀ n ∈ U, 0 < n ∧ (n : ℝ) ≤ X ∧ ∀ p ∈ S, ¬p ∣ n) →
      (U.card : ℝ) ≤ C*X / Real.sqrt (Real.log X)

/-- The logarithm at the smaller cutoff costs at most 3√b. -/
lemma compare_logs {N b Y : ℝ} (hn : 2 ≤ N) (hb : 1 ≤ b) (hy : 2 ≤ Y)
    (h : N ≤ b^2 * Y) :
    Real.sqrt (Real.log N) ≤ 3 * Real.sqrt b * Real.sqrt (Real.log Y) := by
  have hp : 0 < b := by linarith
  have hy' : 0 < Y := by linarith
  have h1 := Real.log_le_log (by linarith : 0 < N) h
  rw [Real.log_mul (by positivity) hy'.ne', Real.log_pow] at h1
  have h2 : 1/2 ≤ Real.log Y := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ) < 2) hy]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt (by linarith : 0 ≤ Real.log Y)]
  push_cast at h1
  nlinarith [Real.log_le_sub_one_of_pos hp]

lemma sieve_layer {C N b : ℝ} (hc : 0 ≤ C) (hn : 2 ≤ N)
    (hb : 1 ≤ b) (h : b^2 ≤ N) :
    C*(2*N/b^2) / Real.sqrt (Real.log (2*N/b^2)) ≤
    (6*C*N/Real.sqrt (Real.log N)) * b^(-(3/2 : ℝ)) := by
  have hp : 0 < b := by linarith
  have hn' : 0 < N := by linarith
  have hy : 2 ≤ 2*N/b^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hl := compare_logs hn hb hy (by field_simp; linarith)
  have hs : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.2 (Real.log_pos (by linarith))
  have ht : 0 < Real.sqrt (Real.log (2*N/b^2)) := Real.sqrt_pos.2 (Real.log_pos (by linarith))
  have he : b^(-(3/2 : ℝ)) = Real.sqrt b / b^2 := by
    rw [Real.sqrt_eq_rpow, show -(3/2 : ℝ) = 1/2 - 2 by norm_num,
      Real.rpow_sub hp,Real.rpow_two]
  rw [he]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg hc hn'.le)]

/-- No Mertens or prime distribution estimate is used in the transfer. -/
theorem square_sieve (S : Set ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (C : ℝ) (hc : 0 ≤ C) (hcore : CoreSieve S C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℕ,
      (∀ n ∈ T, 0 < n ∧ (n : ℝ) ≤ N ∧ ∀ p ∈ S, Even (n.factorization p)) →
        (T.card : ℝ) ≤ K*N / Real.sqrt (Real.log N) := by
  classical
  let w := fun n : ℕ => (n : ℝ)^(-(3/2 : ℝ))
  have hw : Summable w := Real.summable_nat_rpow.mpr (by norm_num)
  have hw' (n : ℕ) : 0 ≤ w n := Real.rpow_nonneg (by positivity) _
  refine ⟨6*C*(∑' n, w n),mul_nonneg (by positivity) (tsum_nonneg hw'),?_⟩
  intro N hN T hT
  have ex (n : ℕ) : ∃ b u : ℕ, n ∈ T →
      0 < b ∧ 0 < u ∧ n = b^2*u ∧ ∀ p ∈ S, ¬p ∣ u := by
    by_cases h : n ∈ T
    · obtain ⟨b,u,he⟩ := strip_pairs S hS n (hT n h).1 (hT n h).2.2
      exact ⟨b,u,fun _ => he⟩
    exact ⟨0,0,fun hh => (h hh).elim⟩
  choose b u hu using ex
  let L := 6*C*N/Real.sqrt (Real.log N)
  have hn : 0 < N := by linarith
  have hf (j : ℕ) (hj : j ∈ T.image b) :
      ((T.filter fun n => b n = j).card : ℝ) ≤ L*w j := by
    let F := T.filter fun n => b n = j
    have props (n : ℕ) (h : n ∈ F) :
        0 < j ∧ 0 < u n ∧ n = j^2*u n ∧ ∀ p ∈ S, ¬p ∣ u n := by
      obtain ⟨hn,hb⟩ := Finset.mem_filter.mp h
      rw [← hb]
      exact hu n hn
    have card : (F.image u).card = F.card := by
      apply Finset.card_image_of_injOn
      intro a ha c hc he
      exact (props a ha).2.2.1.trans ((congrArg (j^2 * ·) he).trans (props c hc).2.2.1.symm)
    obtain ⟨n,hnt,hj⟩ := Finset.mem_image.mp hj
    have hnF : n ∈ F := Finset.mem_filter.mpr ⟨hnt,hj⟩
    have hjp : (1 : ℝ) ≤ j := by exact_mod_cast ((props n hnF).1 : 1 ≤ j)
    have hj0 : (0 : ℝ) < j := by linarith
    have hj2 : (j : ℝ)^2 ≤ N := by
      have he : j^2 ≤ n := (Nat.le_mul_of_pos_right _ (props n hnF).2.1).trans_eq
        (props n hnF).2.2.1.symm
      exact (show (j : ℝ)^2 ≤ n by exact_mod_cast he).trans (hT n hnt).2.1
    have hy : 2 ≤ 2*N/(j : ℝ)^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    change (F.card : ℝ) ≤ _
    rw [← card]
    apply le_trans _ (sieve_layer hc hN hjp hj2)
    apply hcore _ hy
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    refine ⟨(props i hi).2.1,?_,(props i hi).2.2.2⟩
    have he : (i : ℝ) = (j : ℝ)^2 * (u i : ℝ) := by exact_mod_cast (props i hi).2.2.1
    rw [le_div_iff₀ (by positivity)]
    linarith [(hT i (Finset.mem_filter.mp hi).1).2.1]
  rw [Finset.card_eq_sum_card_image b T, Nat.cast_sum]
  apply (Finset.sum_le_sum hf).trans
  rw [← Finset.mul_sum]
  have hL : 0 ≤ L := by unfold L; positivity
  apply (mul_le_mul_of_nonneg_left (hw.sum_le_tsum _ (fun i _ => hw' i)) hL).trans
  unfold L
  exact le_of_eq (by ring)

/-- The input set consists of distinct rational levels, with no choice of
a distinguished integral representative for each level. -/
def Levels (f : BinaryPolynomial) (N : ℝ) (T : Finset ℚ) : Prop :=
  ∀ r ∈ T, r ∈ Set.range (integerEvaluation f) ∧ |(r : ℝ)| ≤ N

/-- Each level is an affine image of a positive integer satisfying the
inert-prime parity condition. Finitely many maps allow both signs and
exceptional constants. No bound on the cardinality of any image is assumed. -/
def ParityLevels (f : BinaryPolynomial) : Prop :=
  ∃ (S : Set ℕ) (C A : ℝ) (k : ℕ) (l r : Fin k → ℚ),
    (∀ p ∈ S, Nat.Prime p) ∧ 0 ≤ C ∧ CoreSieve S C ∧ 1 ≤ A ∧
      ∀ z, ∃ (i : Fin k) (u : ℕ), 0 < u ∧
        integerEvaluation f z = l i + r i * u ∧
        (u : ℝ) ≤ A * max 1 |(integerEvaluation f z : ℝ)| ∧
        ∀ p ∈ S, Even (u.factorization p)

theorem parity_few {f : BinaryPolynomial} (h : ParityLevels f) : LandauFew f := by
  classical
  obtain ⟨S,C,A,k,l,r,hS,hC,hcore,hA,h⟩ := h
  obtain ⟨B,hB,hb⟩ := square_sieve S hS C hC hcore
  refine ⟨(k : ℝ)*B*A,?_⟩
  intro N hN T ht
  have hn : 0 < N := by linarith
  have ha : 0 < A := by linarith
  have hle : N ≤ A*N := le_mul_of_one_le_left hn.le hA
  let U := (Finset.Icc 1 ⌊A*N⌋₊).filter (fun u => ∀ p ∈ S, Even (u.factorization p))
  have allow (u : ℕ) : u ∈ U ↔ 0 < u ∧ (u : ℝ) ≤ A*N ∧ ∀ p ∈ S, Even (u.factorization p) := by
    unfold U
    rw [Finset.mem_filter,Finset.mem_Icc,Nat.le_floor_iff (by positivity)]
    exact and_assoc
  let g := fun v : Fin k × ℕ => l v.1 + r v.1 * v.2
  have ht' : T ⊆ (Finset.univ ×ˢ U).image g := by
    intro q hq
    obtain ⟨⟨z,rfl⟩,hz⟩ := ht q hq
    obtain ⟨i,u,hu,he,hb',hp⟩ := h z
    exact Finset.mem_image.mpr ⟨(i,u),Finset.mem_product.mpr ⟨Finset.mem_univ _,(allow u).mpr
      ⟨hu,hb'.trans (mul_le_mul_of_nonneg_left (max_le (by linarith) hz) ha.le),hp⟩⟩,he.symm⟩
  have hU : (T.card : ℝ) ≤ (k : ℝ) * U.card := by
    have he := (Finset.card_le_card ht').trans Finset.card_image_le
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at he
    exact_mod_cast he
  have hl : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.mpr (Real.log_pos (by linarith))
  have hl' := Real.sqrt_le_sqrt (Real.log_le_log hn hle)
  apply (hU.trans (mul_le_mul_of_nonneg_left (hb _ (hN.trans hle) U
    (fun u hu => (allow u).mp hu)) (by positivity))).trans
  rw [← mul_div_assoc]
  convert div_le_div_of_nonneg_left (by positivity : 0 ≤ (k : ℝ)*(B*(A*N))) hl hl' using 1
  ring

def residue (D p : ℕ) (r : ℚ) : ℕ := ((D * r.num : ℤ) / (r.den : ℤ) % (p : ℤ)).toNat

/-- Separate the critical residues and exceptional levels first.
Then bound every remaining residue at one prime per height. The scaling denominator D clears every integral evaluation. -/
def ResidueLevels (f : BinaryPolynomial) : Prop :=
  ∃ (D : ℕ) (C η : ℝ), 0 < D ∧ 0 < C ∧ 0 < η ∧ η < 1 ∧
    (∀ z, ∃ a : ℤ, (D : ℚ)*integerEvaluation f z = a) ∧
    ∀ᶠ N : ℝ in atTop, ∃ (p : ℕ) (bad : Set ℚ), Nat.Prime p ∧
      (p : ℝ) ≤ C*N^(1-η) ∧
      (∀ T, Levels f N T → (∀ r ∈ T, r ∈ bad) →
        (T.card : ℝ) ≤ C * (N^(1-η) * N^(3*η/4))) ∧
      ∀ c < p, ∀ T : Finset ℚ, Levels f N T →
        (∀ r ∈ T, r ∉ bad ∧ residue D p r = c) → (T.card : ℝ) ≤ C * N^(3*η/4)

lemma power_landau {N η : ℝ} (hN : 2 ≤ N) (he : 0 < η) :
    N^(1-η) * N^(3*η/4) ≤ (1/(η/4)+1)*N / Real.sqrt (Real.log N) := by
  have hn : 0 < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  have h1 := Real.log_le_rpow_div hn.le (by positivity : 0 < η/4)
  have h2 : 1 ≤ N^(η/4) := Real.one_le_rpow (by linarith) (by positivity)
  have hs : Real.sqrt (Real.log N) ≤ (1/(η/4)+1)*N^(η/4) := by
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    nlinarith [Real.sq_sqrt hl.le, sq_nonneg (Real.sqrt (Real.log N) - 1/2)]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hl)]
  apply (mul_le_mul_of_nonneg_left hs (show 0 ≤ N^(1-η)*N^(3*η/4) by positivity)).trans
  apply le_of_eq
  rw [← Real.rpow_add hn, mul_left_comm, ← Real.rpow_add hn]
  rw [show 1-η+3*η/4+η/4 = (1 : ℝ) by ring, Real.rpow_one]

lemma extend_window {f : BinaryPolynomial} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ N : ℝ in atTop, ∀ T, Levels f N T →
      (T.card : ℝ) ≤ C*N / Real.sqrt (Real.log N)) : LandauFew f := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  let B := max M 1
  have hb : 1 ≤ B := le_max_right _ _
  refine ⟨C*B,?_⟩
  intro N hN T ht
  have hn : 0 < N := by linarith
  have hl : N ≤ B*N := le_mul_of_one_le_left hn.le hb
  have h' : M ≤ B*N := (le_max_left M 1).trans (le_mul_of_one_le_right
    (show 0 ≤ B by linarith) (by linarith))
  have hh := hM (B*N) h' T (fun r hr => ⟨(ht r hr).1,(ht r hr).2.trans hl⟩)
  rw [mul_assoc C B N]
  have hb' : 0 ≤ B := by linarith
  exact hh.trans (div_le_div_of_nonneg_left (by positivity)
    (Real.sqrt_pos.mpr (Real.log_pos (by linarith))) (Real.sqrt_le_sqrt (Real.log_le_log hn hl)))

theorem residue_few {f : BinaryPolynomial} (h : ResidueLevels f) : LandauFew f := by
  obtain ⟨D,C,η,_,hc,he,_,_,h⟩ := h
  classical
  apply extend_window (C := (C+C^2)*(1/(η/4)+1)) (by positivity)
  filter_upwards [h,eventually_ge_atTop (2 : ℝ)] with N hn hN
  obtain ⟨p,bad,hp,hp',hb,hf⟩ := hn
  intro T ht
  have hn : 0 < N := by linarith
  let B := T.filter fun r => r ∈ bad
  let G := T.filter fun r => r ∉ bad
  have heq : (T.card : ℝ) = B.card + (G.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := T) (fun r => r ∈ bad)).symm
  have hB := hb B (fun r hr => ht r (Finset.mem_filter.mp hr).1)
    (fun _ hr => (Finset.mem_filter.mp hr).2)
  have hmap : (G : Set ℚ).MapsTo (residue D p) (Finset.range p) := by
    intro r _
    apply Finset.mem_range.mpr
    have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hx := Int.emod_lt_of_pos ((D * r.num : ℤ) / (r.den : ℤ)) hpos
    unfold residue
    omega
  have hG : (G.card : ℝ) ≤ C^2 * (N^(1-η)*N^(3*η/4)) := by
    rw [Finset.card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
    calc
      _ ≤ ∑ _c ∈ Finset.range p, C*N^(3*η/4) := by
        refine Finset.sum_le_sum fun c hmem => hf c (Finset.mem_range.mp hmem) _
          (fun r hr => ht r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)
          (fun _ hr => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2,
            (Finset.mem_filter.mp hr).2⟩)
      _ = p * (C*N^(3*η/4)) := by simp
      _ ≤ C*N^(1-η) * (C*N^(3*η/4)) := mul_le_mul_of_nonneg_right hp' (by positivity)
      _ = C^2 * (N^(1-η)*N^(3*η/4)) := by ring
  rw [heq]
  apply (add_le_add hB hG).trans
  rw [← add_mul]
  apply (mul_le_mul_of_nonneg_left (power_landau hN he) (by positivity : 0 ≤ C+C^2)).trans
  exact le_of_eq (by ring)

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial

/-- A single exceptional set works for all families with positive logarithmic
excess. Constants and the threshold may depend on the heights and family. -/
def Capture : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (h B : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h → Weil A B →
        ∀ (u : ℝ → AlgPt π → Prop) (a b : ℝ), 0 < a →
          (∀ᶠ N : ℝ in atTop, ∀ x, u N x → ∃ F : FieldOfDefinition x, Module.finrank K F.F ≤ 1 ∧
            a * Real.log N - b ≤ h x -
            (normalizedLogDiscriminant F.F + count M D.support F.desc + ε * B x)) →
          ∀ᶠ N : ℝ in atTop, ∀ x, u N x → supp x.val ∈ Z

theorem capture_of_tv (v : TVOne) : Capture := by
  intro K _ _ X π _ _ _ D hD A hA hbig M ε hε
  obtain ⟨Z,hcl,hpr,hsub,hZ⟩ := v (K := K) X π D hD A hA hbig M ε hε
  refine ⟨Z,hcl,hpr,hsub,?_⟩
  intro H B hH hB u a b ha hu
  obtain ⟨J,hJ⟩ := hZ H B hH hB
  filter_upwards [hu,Real.tendsto_log_atTop.eventually (eventually_gt_atTop ((J+b)/a))]
    with N hn hN
  intro x hx
  obtain ⟨F,hF,hex⟩ := hn x hx
  by_contra h
  linarith [hJ x F h hF, (div_lt_iff₀ ha).mp hN]

/-- Residual input for counting. The two alternatives isolate the base sieve
and the uniform estimate per residue. Neither assumes a total level count. -/
def PencilArithmetic : Prop :=
  Capture → ∀ f : BinaryPolynomial, (∀ z, 0 ≤ integerEvaluation f z) →
    ¬ SingleParameter Set.univ (value (liftRat f)) → ParityLevels f ∨ ResidueLevels f

/-- Residual input on the high-degree unbounded-below sector branch. -/
def CoverArithmetic : Prop :=
  Capture → ∀ (s t : ℝ) (f : BinaryPolynomial), s < t → 2 < f.totalDegree →
    (∀ z : Plane, ∃ a : ℤ, value (liftRat f) z = (a : ℝ)) →
    ¬BddBelow (Set.range (integerEvaluation f)) →
    ¬SingleParameter (cone s t) (value (liftRat f)) →
    ArcPair s t (liftRat f) → TwoCovers s t f

theorem outside_of_pencils (p : PencilArithmetic) (tv : TVOne) : OutsideCount := by
  intro f hf hs
  apply (far_iff _ _).mpr
  apply (transfer_landau f).mp
  exact (p (capture_of_tv tv) f hf hs).elim parity_few residue_few

theorem sections_of_covers (c : CoverArithmetic) (tv : TVOne) : SectionDescent := by
  intro s t f hst hd hi hu hn h
  exact descent_two_covers hst h (c (capture_of_tv tv) s t f hst hd hi hu hn h)

theorem fromTrusted (p : PencilArithmetic) (c : CoverArithmetic) : PolynomialValues.Statement := by
  have tv : TVOne := fixedTV (@OAI.NumberTheory.Vojta.truncated_height_inequality : TVSpec)
  have few := fewOfNonnegative (counts_of_outside (outside_of_pencils p tv))
  have angle := angle27 excludeLow_proved (high_of_descent few (sections_of_covers c tv))
  exact assemble27 few angle (slope27 angle quadraticSlope_proved)

end
end Row27

#print axioms Row27.rays_proved
#print axioms Row27.affine_proved
#print axioms Row27.excludeLow_proved
#print axioms Row27.reindexSlope
#print axioms Row27.fewOfNonnegative
#print axioms Row27.fromTrusted
#print axioms OAI.NumberTheory.Vojta.truncated_height_inequality
#print axioms Row27.rational_on_cone
#print axioms Row27.integer_on_lattice
#print axioms Row27.single_parameter_few
#print axioms Row27.far_iff
#print axioms Row27.far_of_small_witnesses
#print axioms Row27.missing_natural
#print axioms Row27.determinant_zero
#print axioms Row27.triangle_count
#print axioms Row27.packing_density
#print axioms Row27.quadraticSlope_proved
#print axioms Row27.no_section
#print axioms Row27.transfer_landau
#print axioms Row27.high_of_descent
#print axioms Row27.exists_nontrivial_satisfier
#print axioms Row27.exists_counterexample_without_key_hyp
#print axioms Row27.short_arc
#print axioms Row27.sector_tail
#print axioms Row27.agree_covers
#print axioms Row27.unpower
#print axioms Row27.integral_sample
#print axioms Row27.section_identity
#print axioms Row27.lift_to_progression
#print axioms Row27.descent_two_covers
#print axioms Row27.strip_pairs
#print axioms Row27.compare_logs
#print axioms Row27.sieve_layer
#print axioms Row27.square_sieve
#print axioms Row27.parity_few
#print axioms Row27.power_landau
#print axioms Row27.residue_few
#print axioms Row27.capture_of_tv
#print axioms Row27.outside_of_pencils
#print axioms Row27.sections_of_covers
