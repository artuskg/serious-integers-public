import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# A geometric-mean decoder for product fibres

The reciprocal weights of all pairs over a fixed product sum to one.
An AM–GM inequality therefore suffices, with no deletion of heavy pairs.
-/

open Finset
open scoped Pointwise
noncomputable section
namespace Row19.GM

variable {α β F ι : Type*} [Field F] [DecidableEq F] [DecidableEq ι]

/-- Reciprocal fibre sizes count the values of a map, with unit weight per value. -/
theorem sum_inv_fibre [DecidableEq β] (S : Finset α) (f : α → β) :
    ∑ x ∈ S, (#{y ∈ S | f y = f x} : ℝ)⁻¹ = #(S.image f) := by
  have h (x : α) (hx : x ∈ S) : 0 < #{y ∈ S | f y = f x} :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  calc
    _ = ∑ _ ∈ S.image f, (1 : ℝ) := by
      symm
      refine sum_image' _ fun x hx => ?_
      rw [sum_congr rfl (g := fun _ => (#{y ∈ S | f y = f x} : ℝ)⁻¹)
        (fun y hy => by rw [(mem_filter.mp hy).2])]
      rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast (h x hx).ne')]
    _ = _ := by simp

/-- Number of labels present in the product fibre of p. -/
def D (K : Finset (F × F)) (ν : F → ι) (p : F × F) : ℕ :=
  #((K.filter fun q => q.1 * q.2 = p.1 * p.2).image fun q => ν q.2)

/-- Number of pairs in the cell keyed by (label, product). -/
def c (K : Finset (F × F)) (ν : F → ι) (p : F × F) : ℕ :=
  #{q ∈ K | ν q.2 = ν p.2 ∧ q.1 * q.2 = p.1 * p.2}

variable {K : Finset (F × F)} (ν : F → ι)

theorem positive {p : F × F} (hp : p ∈ K) : 0 < D K ν p * c K ν p := by
  apply Nat.mul_pos
  · exact card_pos.mpr ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨hp,rfl⟩)⟩
  · exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,rfl,rfl⟩⟩

/-- Within a product fibre, each occupied label contributes 1/D. -/
theorem mass (K : Finset (F × F)) :
    ∑ p ∈ K, (↑(D K ν p * c K ν p) : ℝ)⁻¹ = #(K.image fun p => p.1 * p.2) := by
  calc
    _ = ∑ _ ∈ K.image (fun p => p.1 * p.2), (1 : ℝ) := by
      symm
      refine sum_image' _ fun p hp => ?_
      let S := K.filter fun q => q.1 * q.2 = p.1 * p.2
      let f := fun q : F × F => ν q.2
      have hd : 0 < (#(S.image f) : ℝ) := by
        exact_mod_cast card_pos.mpr (show (S.image f).Nonempty from
          ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨hp,rfl⟩)⟩)
      calc
        (1 : ℝ) = (#(S.image f) : ℝ)⁻¹ * ∑ q ∈ S, (#{y ∈ S | f y = f q} : ℝ)⁻¹ := by
          rw [sum_inv_fibre, inv_mul_cancel₀ hd.ne']
        _ = _ := by
          rw [mul_sum]
          refine sum_congr rfl fun q hq => ?_
          have he := (mem_filter.mp hq).2
          simp only [D,c,S,f,he,filter_filter,and_comm,Nat.cast_mul,mul_inv]
    _ = _ := by simp

/-- AM–GM on the reciprocals, cleared of denominators and cast back to ℕ. -/
theorem of_mass {S : Finset α} (hs : S.Nonempty) (w : α → ℕ)
    (hw : ∀ x ∈ S, 0 < w x) {u : ℕ} (hu : ∑ x ∈ S, (w x : ℝ)⁻¹ = u) :
    #S ^ #S ≤ u ^ #S * ∏ x ∈ S, w x := by
  have hn := card_pos.mpr hs
  have hp : 0 < ∏ x ∈ S, (w x : ℝ) := prod_pos fun x hx => by exact_mod_cast hw x hx
  have ha := Real.geom_mean_le_arith_mean S (fun _ => 1) (fun x => (w x : ℝ)⁻¹)
    (fun _ _ => zero_le_one) (by simp [hn]) (fun _ _ => by positivity)
  simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, one_mul,
    prod_inv_distrib, hu] at ha
  have h := pow_le_pow_left₀ (Real.rpow_nonneg (inv_nonneg.mpr hp.le) _) ha #S
  rw [Real.rpow_inv_natCast_pow (inv_nonneg.mpr hp.le) hn.ne', div_pow,
    le_div_iff₀ (pow_pos (by exact_mod_cast hn : (0 : ℝ) < #S) _),
    inv_mul_le_iff₀ hp, mul_comm] at h
  exact_mod_cast h

theorem decoder (hK : K.Nonempty) :
    #(K.image fun p => p.1 * p.2) ^ #K * (∏ p ∈ K, D K ν p * c K ν p) ≥ #K ^ #K :=
  of_mass hK _ (fun _ hp => positive ν hp) (mass ν K)

/-- The sup-norm shadow. Nonemptiness forces both budgets to be positive. -/
theorem shadow (hK : K.Nonempty) {P k : ℕ}
    (h : ∀ p ∈ K, D K ν p ≤ P ∧ c K ν p ≤ k) :
    #(K.image fun p => p.1 * p.2) * (P * k) ≥ #K := by
  apply (Nat.pow_le_pow_iff_left (card_pos.mpr hK).ne').mp
  rw [mul_pow]
  exact (decoder ν hK).trans (Nat.mul_le_mul_left _ (prod_le_pow_card _ _ _
    fun p hp => Nat.mul_le_mul (h p hp).1 (h p hp).2))

/-- Geometric mean on the uniform distribution on S. -/
def mean (S : Finset α) (w : α → ℕ) : ℝ :=
  (∏ p ∈ S, (w p : ℝ)) ^ (#S : ℝ)⁻¹

/-- The same decoder in terms of real geometric means. -/
theorem decoder_real (hK : K.Nonempty) :
    (#K : ℝ) ≤ #(K.image fun p => p.1 * p.2) * (mean K (D K ν) * mean K (c K ν)) := by
  have h : (#K : ℝ) ^ #K ≤ (#(K.image fun p => p.1 * p.2) : ℝ) ^ #K *
      (∏ p ∈ K, (D K ν p : ℝ) * (c K ν p : ℝ)) := by exact_mod_cast decoder ν hK
  have hr := Real.rpow_le_rpow (by positivity) h (inv_nonneg.mpr (Nat.cast_nonneg #K))
  have hn := (card_pos.mpr hK).ne'
  rw [prod_mul_distrib, Real.pow_rpow_inv_natCast (by positivity) hn,
    Real.mul_rpow (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast (by positivity) hn, Real.mul_rpow (by positivity) (by positivity)] at hr
  exact hr

theorem mean_le {S : Finset α} (hs : S.Nonempty) {w : α → ℕ} {M : ℕ}
    (h : ∀ p ∈ S, w p ≤ M) : mean S w ≤ M := by
  have hp : ∏ p ∈ S, (w p : ℝ) ≤ (M : ℝ) ^ #S := by
    exact_mod_cast prod_le_pow_card S w M h
  exact (Real.rpow_le_rpow (by positivity) hp (inv_nonneg.mpr (Nat.cast_nonneg #S))).trans_eq
    (Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (card_pos.mpr hs).ne')

/-- The tail mass counts pairs, not cells. -/
def tau (K : Finset (F × F)) (ν : F → ι) (k : ℕ) : ℝ :=
  (#{p ∈ K | k < c K ν p} : ℝ) / #K

/-- Real thresholds and caps are allowed. On the heavy part use w ≤ N ≤ kN. -/
theorem tail_real {S : Finset α} (hs : S.Nonempty) (w : α → ℕ)
    {k N : ℝ} (hk : 1 ≤ k) (hN : ∀ p ∈ S, (w p : ℝ) ≤ N) :
    mean S w ≤ k * N ^ ((#{p ∈ S | k < (w p : ℝ)} : ℝ) / #S) := by
  have h0 : 0 ≤ N := by
    obtain ⟨p,hp⟩ := hs
    exact (Nat.cast_nonneg _).trans (hN p hp)
  have hk0 := zero_le_one.trans hk
  let B := S.filter fun p => k < (w p : ℝ)
  have hprod : ∏ p ∈ S, (w p : ℝ) ≤ k ^ #S * N ^ #B := by
    calc
      _ ≤ ∏ p ∈ S, k * (if k < (w p : ℝ) then N else 1) := by
        refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
        intro p hp
        split
        · exact (hN p hp).trans (le_mul_of_one_le_left h0 hk)
        · rw [mul_one]
          exact le_of_not_gt (by assumption)
      _ = _ := by rw [prod_mul_distrib, prod_const, ← prod_filter, prod_const]
  unfold mean
  apply (Real.rpow_le_rpow (prod_nonneg fun _ _ => Nat.cast_nonneg _) hprod
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
  rw [Real.mul_rpow (pow_nonneg hk0 _) (pow_nonneg h0 _),
    Real.pow_rpow_inv_natCast hk0 (card_pos.mpr hs).ne', div_eq_mul_inv,
    Real.rpow_natCast_mul h0]

theorem tail (hK : K.Nonempty) {k N : ℕ} (hk : 1 ≤ k) (hN : ∀ p ∈ K, c K ν p ≤ N) :
    mean K (c K ν) ≤ (k : ℝ) * (N : ℝ) ^ tau K ν k := by
  simpa [tau] using tail_real hK (c K ν) (k := (k : ℝ)) (N := (N : ℝ))
    (by exact_mod_cast hk) (fun p hp => by exact_mod_cast hN p hp)

/-- The threshold zero fails even for the singleton with product and label 1. -/
theorem zero_threshold :
    let K : Finset (ℚ × ℚ) := {(1,1)}
    let ν : ℚ → ℚ := id
    K.Nonempty ∧ (∀ p ∈ K, c K ν p ≤ 1) ∧ tau K ν 0 = 1 ∧ mean K (c K ν) = 1 ∧
      ¬ mean K (c K ν) ≤ (0 : ℝ) * (1 : ℝ) ^ tau K ν 0 := by
  simp [c, tau, mean, filter_singleton]

/-! The strict product side of ThreeSets, conditional on the supply of pairs. -/

theorem strict_product {A C : Finset F} {N n : ℕ} (hN : 0 < N) (hk : K ⊆ A ×ˢ C)
    (hbig : 5 * (#A * #C) < 8 * #K)
    (budget : 8 * (mean K (D K ν) * mean K (c K ν)) ≤ 5 * (N : ℝ) ^ (1 / (n + 1) : ℝ)) :
    (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C) := by
  have he : K.Nonempty := card_pos.mp (by omega)
  have him : (K.image fun p => p.1 * p.2) ⊆ A * C := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hc⟩ := mem_product.mp (hk hp)
    exact mul_mem_mul ha hc
  have hcard : (#(K.image fun p => p.1 * p.2) : ℝ) ≤ #(A * C) := by
    exact_mod_cast card_le_card him
  have hbig' : 5 * (#A * #C : ℝ) < 8 * (#K : ℝ) := by exact_mod_cast hbig
  have h := (decoder_real ν he).trans (mul_le_mul_of_nonneg_right hcard (by
    unfold mean
    positivity))
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  linarith only [hbig', h, mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg #(A * C) :
    (0 : ℝ) ≤ #(A * C))]

/-- The trimmed version requires candidates only on the surviving pairs. The
cell bound is the unfolded Fits condition on K before restricting to V. -/
theorem trimmed_product {A C V : Finset F} {P k N n : ℕ}
    (hC : C.Nonempty) (hN : 0 < N) (hk : K ⊆ A ×ˢ C)
    (hdel : 8 * (#A * #C - #K) ≤ #A * #C) (hv : V ⊆ A) (hV : 3 * #A < 4 * #V)
    (fits : ∀ y : ι × F, #{q ∈ K | (ν q.2, q.1 * q.2) = y} ≤ k)
    (cand : ∀ p ∈ K ∩ (V ×ˢ C), ∃ s : Finset ι, #s ≤ P ∧
      ∀ q ∈ K ∩ (V ×ˢ C), q.1 * q.2 = p.1 * p.2 → ν q.2 ∈ s)
    (budget : 8 * (P * k : ℝ) ≤ 5 * (N : ℝ) ^ (1 / (n + 1) : ℝ)) :
    (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C) := by
  let S := K ∩ (V ×ˢ C)
  have hsub : S ⊆ K := inter_subset_left
  have hbig : 5 * (#A * #C) < 8 * #S := by
    have hu := card_le_card (union_subset hk (product_subset_product hv (Subset.refl C)))
    have hi := card_union_add_card_inter K (V ×ˢ C)
    have hh := Nat.mul_lt_mul_of_pos_right hV (card_pos.mpr hC)
    rw [card_product] at hu hi
    rw [Nat.mul_assoc,Nat.mul_assoc] at hh
    unfold S
    omega
  have he : S.Nonempty := card_pos.mp (by omega)
  have hd : mean S (D S ν) ≤ P := by
    apply mean_le he
    intro p hp
    obtain ⟨s,hs,hmem⟩ := cand p hp
    apply le_trans _ hs
    apply card_le_card
    intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    exact hmem q (mem_filter.mp hq).1 (mem_filter.mp hq).2
  have hc : mean S (c S ν) ≤ k := by
    apply mean_le he
    intro p _
    apply le_trans _ (fits (ν p.2, p.1 * p.2))
    apply card_le_card
    intro q hq
    obtain ⟨hq,hl,hp⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hsub hq, Prod.ext hl hp⟩
  refine strict_product ν hN (hsub.trans hk) hbig (le_trans ?_ budget)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hd hc (by unfold mean; positivity) (Nat.cast_nonneg _)) (by norm_num)

end Row19.GM
