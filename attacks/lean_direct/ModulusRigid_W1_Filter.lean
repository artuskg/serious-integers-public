import AllPins
import CoreIff

/-!
# A finite-place rigidity test for a cold price

The two imports are the previously checked W1 scratch modules. All results
through `rigid_of_selected` hold independently of the choice of witness.
-/

noncomputable section
namespace Modulus
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Price Real NumberField Filter
open scoped Classical

variable {K X : Type} [Field K] [NumberField K] [Finite X]

/-- The finite places above the rational prime. -/
def above (K : Type) [Field K] [NumberField K] (p : ℕ) : Finset (FinPlace K) :=
  (FinPlace.finite_resPrime K p).toFinset

theorem mem_above {v : FinPlace K} {p : ℕ} : v ∈ above K p ↔ v.resPrime.val = p := by
  simp [above]

theorem weight_above (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    ∑ v : above K p, v.val.place.weight = 1 := by
  let b : Option Nat.Primes := some ⟨p,hp⟩
  have hf : Function.HasFiniteSupport (fun w : Place K => if w.base = b then w.weight else 0) :=
    (Place.finite_base K b).subset fun w hw => of_not_not fun h => hw (ite_eq_right h)
  have he := Place.sum_weight_base K b
  rw [Place.finsum_split hf] at he
  have hb (v : FinPlace K) : (Place.fin v).base = b ↔ v ∈ above K p := by
    rw [mem_above, Place.base_fin]
    exact ⟨fun h => congrArg Subtype.val (Option.some.inj h),
      fun h => congrArg some (Subtype.ext h)⟩
  have hsum : (∑ᶠ v : FinPlace K, if (Place.fin v).base = b then v.place.weight else 0) =
      ∑ v ∈ above K p, v.place.weight := by
    rw [finsum_eq_sum_of_support_subset _ (s := above K p) ?_]
    · exact Finset.sum_congr rfl fun v hv => ite_eq_left ((hb v).mpr hv)
    · intro v hv
      exact (hb v).mp (of_not_not fun h => hv (ite_eq_right h))
  rw [← he, show (∑ v : InfinitePlace K, if (Place.inf v).base = b then
    (Place.inf v).weight else 0) = 0 by simp [b], zero_add, hsum]
  exact (Finset.sum_subtype (above K p) (fun _ => Iff.rfl) (fun v => v.place.weight)).symm

/-- Divisibility by p^d with quotient integral at each place over p. -/
def CloseAt (p d : ℕ) (y z : K) : Prop :=
  ∃ u : K, y - z = (p : K) ^ d * u ∧ ∀ v : FinPlace K, v.resPrime.val = p → v.abv u ≤ 1

theorem CloseAt.bound {p m : ℕ} {r : ℝ} {y z : K}
    (h : CloseAt p ⌈r * m⌉₊ y z) (v : FinPlace K) (hv : v.resPrime.val = p) :
    v.abv (y - z) ≤ exp (m * (-(r * log p))) := by
  obtain ⟨u,hu,hi⟩ := h
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast hv ▸ v.resPrime.property.one_lt.le
  have hvp : v.abv (p : K) = (p : ℝ)⁻¹ := by rw [← hv, v.abv_resPrime]
  rw [hu, map_mul, map_pow, hvp]
  apply le_trans (mul_le_of_le_one_right (by positivity) (hi v hv))
  have he : (p : ℝ)⁻¹ = exp (-log p) := by
    rw [exp_neg, exp_log (lt_of_lt_of_le zero_lt_one hp)]
  rw [he, ← exp_nat_mul, exp_le_exp]
  have hle := mul_le_mul_of_nonneg_right (Nat.le_ceil (r * (m : ℝ))) (log_nonneg hp)
  linarith only [hle]

/-- Lemma R. The approximating tensor may have arbitrary format-compatible
entries. A strict lower bound on val excludes even the zero tensor. -/
theorem lemmaR_val {H : ColdPrice K} (hh : H.height) (L : Layout Plane X)
    {T : X → K} (hne : T ≠ 0) (hint : ∀ x, IsIntegral ℤ (T x))
    {p : ℕ} (hp : p.Prime) {r : ℝ} (gap : arch T < r * log p)
    (Z : (m : ℕ) → (Fin m → X) → K)
    (hz : ∀ (m : ℕ) x, CloseAt p ⌈r * m⌉₊ (tpow T m x) (Z m x))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ↑((m : ℝ) * (H.real L T - δ)) < H.val (L.pow m) (Z m) := by
  by_contra hf
  have h := hh L hne hint (above K p) (fun _ => -(r * log p)) hδ (by
    refine (not_eventually.mp hf).mono fun m hm v => ⟨Z m, le_of_not_gt hm, ?_⟩
    exact fun x => (hz m x).bound v.val (mem_above.mp v.property))
  rw [← Finset.sum_mul, weight_above K hp, one_mul] at h
  linarith only [gap,h]

theorem lemmaR {H : ColdPrice K} (hh : H.height) (L : Layout Plane X)
    {T : X → K} (hne : T ≠ 0) (hint : ∀ x, IsIntegral ℤ (T x))
    {p : ℕ} (hp : p.Prime) {r : ℝ} (gap : arch T < r * log p)
    (Z : (m : ℕ) → (Fin m → X) → K)
    (hz : ∀ (m : ℕ) x, CloseAt p ⌈r * m⌉₊ (tpow T m x) (Z m x))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, (m : ℝ) * (H.real L T - δ) < H.real (L.pow m) (Z m) := by
  filter_upwards [lemmaR_val hh L hne hint hp gap Z hz hδ] with m hm
  exact WithBot.coe_lt_coe.mp (hm.trans_le (H.val_le_real _ _))

/-- Multiplication preserves the congruence on the local valuation rings. -/
theorem CloseAt.prod {p d : ℕ} {I : Type} (s : Finset I) {f g : I → K}
    (hi : ∀ i, IsIntegral ℤ (f i)) (h : ∀ i, CloseAt p d (f i) (g i)) :
    CloseAt p d (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, fun v _ => by simp⟩
  | @insert i s hmem ih =>
    obtain ⟨u,hu,huv⟩ := h i
    obtain ⟨w,hw,hwv⟩ := ih
    rw [Finset.prod_insert hmem, Finset.prod_insert hmem]
    refine ⟨(∏ j ∈ s, f j) * u + g i * w, ?_, ?_⟩
    · rw [mul_add, mul_left_comm _ _ u, ← hu, mul_left_comm _ _ w, ← hw]
      ring
    · intro v hv
      have hfi (j : I) := (FinPlace.isIntegral_iff _).mp (hi j) v
      have hgi : v.abv (g i) ≤ 1 := by
        have hb : v.abv (p : K) ≤ 1 := by rw [← hv]; exact v.abv_resPrime_lt_one.le
        rw [show g i = f i + -((p : K) ^ d * u) by rw [← hu]; ring]
        refine (v.isNonarchimedean _ _).trans (max_le (hfi _) ?_)
        rw [map_neg_eq_map, map_mul, map_pow]
        exact (mul_le_of_le_one_right (pow_nonneg (v.abv.nonneg _) _) (huv v hv)).trans
          (pow_le_one₀ (v.abv.nonneg _) hb)
      refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_prod]
        apply le_trans (mul_le_of_le_one_right
          (Finset.prod_nonneg fun _ _ => v.abv.nonneg _) (huv v hv))
        simpa using Finset.prod_le_prod₀ (s := s) (fun j _ => v.abv.nonneg (f j))
          (g := fun _ => (1 : ℝ)) (fun j _ => hfi j)
      · rw [map_mul]
        exact (mul_le_of_le_one_right (v.abv.nonneg _) (hwv v hv)).trans hgi

/-- Entrywise congruences lift to tensor powers. The exact power law comes
from product additivity and invariance under reindexing. -/
theorem lowerSemicontinuity {H : ColdPrice K} (hh : H.height) (L : Layout Plane X)
    {T : X → K} (hne : T ≠ 0) (hint : ∀ x, IsIntegral ℤ (T x))
    {p : ℕ} (hp : p.Prime) {r : ℝ} (gap : arch T < r * log p)
    (S : ℕ → X → K) (hs : ∀ (m : ℕ) x, CloseAt p ⌈r * m⌉₊ (T x) (S m x))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, H.real L T - δ < H.real L (S m) := by
  have hpow (m : ℕ) (x : Fin m → X) :
      CloseAt p ⌈r * m⌉₊ (tpow T m x) (tpow (S m) m x) :=
    CloseAt.prod Finset.univ (fun i => hint (x i)) (fun i => hs m (x i))
  filter_upwards [lemmaR_val hh L hne hint hp gap (fun m => tpow (S m) m) hpow hδ] with m hm
  rw [H.val_tpow] at hm
  have he := hm.trans_le (nsmul_le_nsmul_right (H.val_le_real L (S m)) m)
  rw [← WithBot.coe_nsmul, nsmul_eq_mul, WithBot.coe_lt_coe] at he
  exact lt_of_mul_lt_mul_left he (Nat.cast_nonneg _)

/-- No rate of convergence is needed. For each tolerance there is one
congruence neighbourhood on which the lower bound holds uniformly. -/
theorem neighbourhood {H : ColdPrice K} (hh : H.height) (L : Layout Plane X)
    {T : X → K} (hne : T ≠ 0) (hint : ∀ x, IsIntegral ℤ (T x))
    {p : ℕ} (hp : p.Prime) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℕ, ∀ S : X → K, (∀ x, CloseAt p d (T x) (S x)) → H.real L T - δ < H.real L S := by
  have hp' : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  let r := (arch T + 1) / log p
  have gap : arch T < r * log p := by
    unfold r
    rw [div_mul_cancel₀ _ hp'.ne']
    exact lt_add_one _
  by_contra! bad
  choose S hS hle using bad
  obtain ⟨m,hm⟩ := (lowerSemicontinuity hh L hne hint hp gap
    (fun m => S ⌈r * m⌉₊) (fun m => hS ⌈r * m⌉₊) hδ).exists
  exact hm.not_ge (hle _)

/-! The order of arguments is a,b,c,d. Only the wire presentation groups a,c and b,d. -/

abbrev Bit := Fin 2
abbrev Quad := Bit × Bit × Bit × Bit

def a : Plane := Pins.pt 0 0
def b : Plane := Pins.pt 4 0
def c : Plane := Pins.pt 4 3
def d : Plane := Pins.pt 0 3

def L : Layout Plane Quad :=
  (Layout.atom a Bit).prod ((Layout.atom b Bit).prod (Layout.wire c d Bit))

def T (s : K) (x : Quad) : K :=
  if x.1 = x.2.2.1 ∧ x.2.1 = x.2.2.2 then (if x.1 = x.2.1 then 1 else s) else 0

/-- Permute (i,j,k,l) to the two wire labels ((i,k),(j,l)). -/
def crossed : Quad ≃ (Bit × Bit) × (Bit × Bit) where
  toFun x := ((x.1,x.2.2.1),(x.2.1,x.2.2.2))
  invFun y := (y.1.1,y.2.1,y.1.2,y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [NumberField K] in
theorem T_ne (s : K) : T s ≠ 0 := by
  intro h
  have he := congrFun h (0,0,0,0)
  simp [T] at he

omit [NumberField K] in
theorem one_integral (x : Quad) : IsIntegral ℤ (T (1 : K) x) := by
  unfold T
  split_ifs <;> first | exact isIntegral_one | exact isIntegral_zero

omit [NumberField K] in
theorem price_one (H : ColdPrice K) : H.real L (T 1) = 10 * log 2 := by
  have he : H.val L (T 1) =
      H.val ((Layout.wire a c Bit).prod (Layout.wire b d Bit))
        (tmul (wire Bit K) (wire Bit K)) := by
    refine H.val_equiv crossed (fun _ _ _ h => ⟨⟨h.1,h.2.2.1⟩,h.2.1,h.2.2.2⟩) ?_
    rintro ⟨i,j,k,l⟩
    by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [T,tmul,wire,crossed,hik,hjl]
  have ac : dist a c = 5 := by
    norm_num [a,c,Pins.pt,EuclideanSpace.dist_eq,Fin.sum_univ_two,Real.dist_eq]
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have bd : dist b d = 5 := by
    norm_num [b,d,Pins.pt,EuclideanSpace.dist_eq,Fin.sum_univ_two,Real.dist_eq]
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [H.val_eq_real L (T_ne 1), W1.wires H, ac, bd, WithBot.coe_eq_coe] at he
  rw [he]
  norm_num [Bit, Nat.card_eq_fintype_card]
  ring

omit [NumberField K] in
theorem archEu_one (w : InfinitePlace K) : archEu w (T (1 : K)) = 2 := by
  simp only [archEu, finsum_eq_sum_of_fintype, Quad, Bit, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  norm_num [T]
  exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

theorem arch_one (K : Type) [Field K] [NumberField K] : arch (T (1 : K)) = log 2 := by
  simp_rw [arch, archEu_one, ← Finset.sum_mul, Place.sum_weight_inf, one_mul]

/-- R1 also holds for any sequence congruent to 1 to order m above 3. -/
theorem rigid_sequence {H : ColdPrice K} (hh : H.height)
    (s : ℕ → K) (hs : ∀ m, CloseAt 3 m 1 (s m)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, H.real L (T (s m)) > 10 * log 2 - δ := by
  have gap : arch (T (1 : K)) < 1 * log (↑(3 : ℕ) : ℝ) := by
    rw [arch_one, one_mul]
    exact log_lt_log (by norm_num) (by norm_num)
  rw [← price_one H]
  refine lowerSemicontinuity hh L (T_ne 1) one_integral (by decide : Nat.Prime 3)
    gap (fun m => T (s m)) ?_ hδ
  intro m x
  rw [one_mul, Nat.ceil_natCast]
  have refl (y : K) : CloseAt 3 m y y := ⟨0, by simp, fun v _ => by simp⟩
  unfold T
  split_ifs <;> first | exact hs m | exact refl _

theorem rigid_of_selected {H : ColdPrice K} (h : W1.Selected H) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, H.real L (T (1 + 3^m)) > 10 * log 2 - δ := by
  refine rigid_sequence ((W1.heightIff H).mpr h) _ (fun m => ⟨-1, ?_, ?_⟩) hδ
  · push_cast
    ring
  · intro v _
    simp

attribute [local instance] Pins.qiField

/-- The witness chosen by the three-pin theorem over ℚ(i). -/
def price : ColdPrice Pins.Qi := (Pins.unified Pins.Qi).choose

theorem selected : W1.Selected price ∧ W1.WirePair price ∧ Pins.Laws price :=
  let h := (Pins.unified Pins.Qi).choose_spec
  ⟨h.1,h.2.1,h.2.2.1⟩

theorem wires : price.real L (T 1) = 10 * log 2 := price_one price

theorem rigid {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, price.real L (T (1 + 3^m)) > 10 * log 2 - δ :=
  rigid_of_selected selected.1 hδ

end Modulus
