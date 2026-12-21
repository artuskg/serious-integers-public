import BridgeColdPriceLiouvilleFreeze
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value

noncomputable section
open ArithmeticProofFramework
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ABC.HeightPrice (Menu)
open Filter Finset
open scoped Classical
namespace ColdToLiouville
variable (P : ColdPrice ℚ)

section Geometry
variable {V W : Type} {X Y : V → Type}
variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

omit [DecidableEq V] in
theorem support (X : V → Type) (y : V → Plane) :
    (legs X y).supp ⊆ (↑(univ.image y) : Set Plane) :=
  (Layout.supp_pi _).trans (Set.iUnion_subset fun v =>
    (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))

theorem mono_legs (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → Plane)
    (h : IsRationalTensorRestriction S T) (hn : S ≠ 0) :
    P.real (legs X y) S ≤ P.real (legs Y y) T := by
  obtain ⟨A, h⟩ := h
  let f (v : V) (p : (∀ v, Y v) × (∀ v, X v)) := A v (p.2 v) (p.1 v)
  have hp : ((legs Y y).prod (legs X y)).Pure (fun p => ∏ v, f v p) := by
    refine Layout.pure_prod (T := f) fun v _ => Layout.At.pure (s := y v) ?_
    intro p q e
    unfold f
    rw [e.1 v rfl, e.2 v rfl]
  apply WithBot.coe_le_coe.mp
  rw [← P.val_eq_real _ hn]
  refine le_trans (P.mono_kernel hp (fun _ => trivAV_le_one _) ?_) (P.val_le_real _ _)
  intro x
  rw [h]
  exact sum_congr rfl fun z _ => mul_comm _ _

omit [DecidableEq V] in
theorem mul_legs (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → Plane)
    (hs : S ≠ 0) (ht : T ≠ 0) :
    P.real (legs (fun v => X v × Y v) y) (tensorKroneckerProduct S T) =
      P.real (legs X y) S + P.real (legs Y y) T := by
  let e : (∀ v, X v × Y v) ≃ (∀ v, X v) × (∀ v, Y v) :=
    ⟨fun x => (fun v => (x v).1, fun v => (x v).2),
      fun z v => (z.1 v, z.2 v), fun _ => rfl, fun _ => rfl⟩
  have he : (legs (fun v => X v × Y v) y).Local ((legs X y).prod (legs Y y)) e :=
    fun _ _ _ h => ⟨fun v hv => congrArg Prod.fst (h v hv), fun v hv => congrArg Prod.snd (h v hv)⟩
  rw [← P.real_tmul (legs X y) (legs Y y) hs ht]
  exact congrArg (fun z : WithBot ℝ => z.unbotD 0)
    (P.val_equiv (T := tensorKroneckerProduct S T) (U := tmul S T) e he (fun _ => rfl))

omit [DecidableEq V] in
/-- The section fills all unused coordinates, even at sites missing from the image. -/
theorem push_legs [Fintype W] [DecidableEq W] (h : V → W)
    (T : (∀ v, X v) → ℚ) (y : W → Plane) (hn : T ≠ 0) :
    P.real (legs (fun _ : W => ∀ v, X v) y) (push h T) = P.real (legs X (y ∘ h)) T := by
  obtain ⟨a, _⟩ := Function.ne_iff.mp hn
  let readOff (z : W → ∀ v, X v) (v : V) := z (h v) v
  let fill (x : ∀ v, X v) (w : W) (v : V) := if h v = w then x v else a v
  let L := legs X (y ∘ h)
  let M := legs (fun _ : W => ∀ v, X v) y
  have hr : M.Local L readOff := fun _ _ _ e v hv => congrFun (e (h v) hv) v
  have hf : L.Local M fill := by
    intro s x z e w hw
    funext v
    unfold fill
    split
    · next eq => exact e v (hw.trans (congrArg y eq.symm))
    · rfl
  apply congrArg (fun z : WithBot ℝ => z.unbotD 0)
  apply le_antisymm (P.val_le_of_pull hr (fun _ => rfl))
  apply P.val_le_of_pull hf
  intro x
  exact congrArg T (funext fun v => (ite_eq_left (rfl : h v = h v)).symm)

theorem constant_legs (T : (∀ v, X v) → ℚ) (y : V → Plane)
    (hc : ∀ u v, y u = y v) : P.real (legs X y) T = 0 := by
  by_cases ht : T = 0
  · rw [ht, P.real_zero]
  have hp : (legs X y).Pure T := by
    obtain ⟨s, hs⟩ : ∃ s : Plane, ∀ v, s = y v := by
      cases isEmpty_or_nonempty V with
      | inl hi => exact ⟨0, fun v => (hi.false v).elim⟩
      | inr he => exact ⟨y he.some, hc _⟩
    exact Layout.At.pure (s := s) (fun _ _ h => congrArg T (funext fun v => h v (hs v)))
  have hv := le_antisymm (P.val_pure_le_zero hp (fun _ => trivAV_le_one _)) (P.val_nonneg _ ht)
  rw [P.val_eq_real _ ht, ← WithBot.coe_zero] at hv
  exact WithBot.coe_eq_coe.mp hv

omit [DecidableEq V] in
theorem shared_bit [Nonempty V] (y : V → Plane) :
    P.real (legs (fun _ : V => Bool) y) (equalityTensor (A := Bool) (univ : Finset V)) =
      Tensor.Flat.width (univ.image y) * Real.log 2 := by
  have he : equalityTensor (A := Bool) (univ : Finset V) = shared V Bool ℚ := by
    funext z
    simp [equalityTensor, shared]
  rw [he]
  change (P.val (Layout.shared y Bool) (shared V Bool ℚ)).unbotD 0 = _
  rw [P.val_shared, WithBot.unbotD_coe]
  simp [Nat.card_eq_fintype_card]

theorem add_legs (S T : (∀ v, X v) → ℚ) (y : V → Plane)
    (hs : S ≠ 0) (ht : T ≠ 0) (hn : S + T ≠ 0) :
    P.real (legs X y) (S + T) ≤ max (P.real (legs X y) S) (P.real (legs X y) T) +
      P.real (legs (fun _ : V => Bool) y) (equalityTensor (A := Bool) (univ : Finset V)) := by
  cases isEmpty_or_nonempty V with
  | inl h =>
    have hc : ∀ u v, y u = y v := fun u => (h.false u).elim
    simp [constant_legs P _ y hc]
  | inr h =>
    rw [shared_bit P y]
    have ha := P.val_add_le (univ_nonempty.image y) (support X y) S T
    rwa [P.val_eq_real _ hn, P.val_eq_real _ hs, P.val_eq_real _ ht,
      ← WithBot.coe_max, ← WithBot.coe_add, WithBot.coe_le_coe] at ha

def valuation : TensorValuation EuclideanPlane where
  val := quotePrice P
  zero _ := P.real_zero _
  mono S T y := mono_legs P S T y
  mul S T y := mul_legs P S T y
  push h T y := push_legs P h T y
  add S T y := add_legs P S T y
  const T y := constant_legs P T y

def flat : ArithmeticProofFramework.Flat where
  toTensorValuation := valuation P
  d_eq_dist p q := by
    change P.real (legs (fun _ : Fin 2 => Bool) ![p,q])
      (equalityTensor (A := Bool) (univ : Finset (Fin 2))) / Real.log 2 = _
    rw [shared_bit, div_eq_iff (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    simp [Finset.univ_fin2, Tensor.Flat.Cap.width_pair]

theorem homogeneous : (flat P).IsPositivelyHomogeneous := by
  intro x t ht
  change P.real (legs x.X (fun v => t • x.y v)) x.T = t * P.real (legs x.X x.y) x.T
  rcases ht.eq_or_lt with rfl | ht
  · rw [constant_legs P _ _ (by simp), zero_mul]
  have h := P.hom (legs x.X x.y) x.T ht
  simp only [legs, Layout.map_pi, Layout.map_atom] at h
  unfold FlexPrice.real legs
  rw [h, scaleBot]
  cases P.val (Layout.pi (fun i => Layout.atom (x.y i) (x.X i))) x.T <;> simp

end Geometry
section Box
variable (x : LabelledTensor EuclideanPlane) (A : ∀ v, Finset (x.X v))

abbrev Box := ∀ v, ↥(A v)
abbrev boxLayout := legs (fun v => ↥(A v)) x.y
def embed (z : Box x A) (v : x.V) : x.X v := z v
def expand (m : ℕ) (z : Fin m → Box x A) (v : x.V) (i : Fin m) : x.X v := z i v

theorem embed_local : (boxLayout x A).Local (legs x.X x.y) (embed x A) :=
  fun _ _ _ e v hv => congrArg Subtype.val (e v hv)

theorem expand_local (m : ℕ) : ((boxLayout x A).pow m).Local
    (legs (fun v => Fin m → x.X v) x.y) (expand x A m) :=
  fun _ _ _ e v hv => funext fun i => congrArg Subtype.val (e i v hv)

/-- Pushing the restricted tensor forward gives zero extension off the support box. -/
theorem box_price (ha : ∀ z, x.T z ≠ 0 → ∀ v, z v ∈ A v) :
    P.val (boxLayout x A) (x.T ∘ embed x A) = P.val (legs x.X x.y) x.T := by
  refine le_antisymm (P.val_pull_le _ (embed_local x A)) ?_
  apply P.val_le_of_push (embed_local x A)
  intro z
  by_cases h : ∀ v, z v ∈ A v
  · let w : Box x A := fun v => ⟨z v, h v⟩
    rw [sum_eq_single w]
    · exact (ite_eq_left (show embed x A w = z from rfl)).symm
    · intro u _ hu
      exact ite_eq_right fun he => hu (funext fun v => Subtype.ext (congrFun he v))
    · simp
  · have hz : x.T z = 0 := by_contra fun hn => h (ha z hn)
    rw [hz]
    exact (sum_eq_zero fun u _ => ite_eq_right fun (he : embed x A u = z) =>
      h (he ▸ show ∀ v, embed x A u v ∈ A v from fun v => (u v).property)).symm

theorem power_price (ha : ∀ z, x.T z ≠ 0 → ∀ v, z v ∈ A v) (hn : x.T ≠ 0) (m : ℕ) :
    P.val ((boxLayout x A).pow m) (tensorPower m x.T ∘ expand x A m) =
      ↑((m : ℝ) * quotePrice P x) := by
  change P.val ((boxLayout x A).pow m) (tpow (x.T ∘ embed x A) m) = _
  rw [P.val_tpow, box_price P x A ha, P.val_eq_real _ hn, ← WithBot.coe_nsmul, nsmul_eq_mul]
  rfl

theorem box_size {N : ℝ} (ha : ∀ z, x.T z ≠ 0 → ∀ v, z v ∈ A v)
    (hn : x.T ≠ 0) (hc : ∑ v, Real.log (A v).card ≤ N) (m : ℕ) :
    Real.log (Nat.card (Fin m → Box x A)) ≤ (m : ℝ) * N := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hn
  have hpos (v : x.V) : (0 : ℝ) < (A v).card := by
    exact_mod_cast card_pos.mpr (show (A v).Nonempty from ⟨z v, ha z hz v⟩)
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hc) (Nat.cast_nonneg m)
  simp only [Nat.card_eq_fintype_card, Box, Fintype.card_pi, Fintype.card_coe, Nat.cast_prod]
  exact (Real.log_prod fun v _ => (hpos v).ne').le

theorem approx_price {m : ℕ} {s : ℝ} {Y : (∀ v, Fin m → x.X v) → ℚ}
    (hy : Y ≠ 0 → (flat P).val (labelledTensor Y x.y) ≤ s * m) :
    P.val ((boxLayout x A).pow m) (Y ∘ expand x A m) ≤ ↑((m : ℝ) * max s 0) := by
  refine (P.val_pull_le Y (expand_local x A m)).trans ?_
  by_cases hz : Y = 0
  · rw [hz, P.val_zero]
    exact bot_le
  rw [P.val_eq_real _ hz, WithBot.coe_le_coe, mul_comm]
  exact (hy hz).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg m))

end Box
section Arithmetic

theorem arch_abs (w : NumberField.InfinitePlace ℚ) (q : ℚ) :
    (Place.inf w).abv q = |(q : ℝ)| := by
  have h := w.map_ratCast q
  rw [Rat.cast_id, ← Rat.norm_cast_real, Real.norm_eq_abs] at h
  exact h

theorem finite_int (w : FinPlace ℚ) (n : ℤ) : w.abv n ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (by simp) w.abv.map_one w.abv.map_neg w.isNonarchimedean

theorem other_prime (w : FinPlace ℚ) {p : ℕ} (hp : p.Prime) (hne : p ≠ w.resPrime.val) :
    w.abv p = 1 := by
  have h := (w.abv_eq_one_iff (p : NumberField.RingOfIntegers ℚ)).mpr
    (fun hm => hne ((w.prime_mem_iff p hp).mp hm).symm)
  simpa using h

def modulus (S : Finset ℕ) (b : ℕ → ℕ) : ℚ := ∏ p ∈ S, (p : ℚ) ^ b p

theorem modulus_pos {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (b : ℕ → ℕ) :
    0 < modulus S b :=
  prod_pos fun p h => pow_pos (Nat.cast_pos.mpr (hp p h).pos) _

theorem finite_modulus (w : FinPlace ℚ) {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (b : ℕ → ℕ) :
    w.abv (modulus S b) =
      if w.resPrime.val ∈ S then w.abv (w.resPrime.val : ℚ) ^ b w.resPrime.val else 1 := by
  rw [modulus, map_prod]
  simp only [map_pow]
  split
  · next h =>
    exact prod_eq_single _ (fun p h' hn => by rw [other_prime w (hp p h') hn, one_pow])
      (fun hn => (hn h).elim)
  · next h =>
    exact prod_eq_one fun p h' => by
      rw [other_prime w (hp p h') (by rintro rfl; exact h h'), one_pow]

/-- The rational modulus supplies a log gauge of mean zero. Subtract the saving
only at infinity. No tensor product-formula comparison is a premise. -/
def errorGauge (d : ℚ) (r : ℝ) (v : Place ℚ) := Real.log (v.abv d) - Gauge.arch v r

theorem gauge_mean (d : ℚ) (r : ℝ) : Gauge.HasMean (errorGauge d r) (0 - r) :=
  (Gauge.hasMean_log (P := Place ℚ) d).sub (Gauge.hasMean_arch r)

theorem local_errors {Z : Type} [Finite Z] (L : Layout Plane Z) (T : Z → ℚ)
    {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (b : ℕ → ℕ) (Y : ℕ → Z → ℚ)
    (q r : ℝ) (hi : ∀ z, ∃ n : ℤ, T z = n)
    (hd : ∀ p ∈ S, ∀ z, ∃ n : ℤ, T z - Y p z = (p : ℚ) ^ b p * n)
    (hq : ∀ p ∈ S, P.val L (Y p) ≤ ↑q)
    (hs : ∀ z, |(T z : ℝ)| * Real.exp r ≤ ∏ p ∈ S, (p : ℝ) ^ b p)
    (v : Place ℚ) : ∃ U, P.val L U ≤ ↑q ∧
      ∀ z, v.abv ((T - U) z) ≤ Real.exp (errorGauge (modulus S b) r v) := by
  have h0 : P.val L 0 ≤ ↑q := by rw [P.val_zero]; exact bot_le
  have hpos := (modulus_pos hp b).ne'
  cases v with
  | inf w =>
    refine ⟨0, h0, fun z => ?_⟩
    rw [sub_zero, arch_abs, errorGauge, Gauge.arch_eq (by simp), Real.exp_sub,
      Real.exp_log ((Place.inf w).abv.pos hpos), le_div_iff₀ (Real.exp_pos _), arch_abs,
      abs_of_pos (show (0 : ℝ) < (modulus S b : ℝ) from Rat.cast_pos.mpr (modulus_pos hp b))]
    simpa [modulus] using hs z
  | fin w =>
    have he : Real.exp (errorGauge (modulus S b) r (.fin w)) =
        if w.resPrime.val ∈ S then w.abv (w.resPrime.val : ℚ) ^ b w.resPrime.val else 1 := by
      rw [errorGauge, Gauge.arch_eq_zero (by simp), sub_zero, Real.exp_log ((Place.fin w).abv.pos hpos),
        Place.abv_fin, finite_modulus w hp]
    by_cases hw : w.resPrime.val ∈ S
    · refine ⟨Y w.resPrime.val, hq _ hw, fun z => ?_⟩
      obtain ⟨n, hn⟩ := hd _ hw z
      rw [he, ite_eq_left hw, Place.abv_fin, Pi.sub_apply, hn, map_mul, map_pow]
      exact mul_le_of_le_one_right (pow_nonneg (w.abv.nonneg _) _) (finite_int w n)
    · refine ⟨0, h0, fun z => ?_⟩
      obtain ⟨n, hn⟩ := hi z
      rw [he, ite_eq_right hw, Place.abv_fin, sub_zero, hn]
      exact finite_int w n

theorem power_integral (x : LabelledTensor EuclideanPlane) (hi : Integral x.T)
    (m : ℕ) (z : ∀ v, Fin m → x.X v) : ∃ n : ℤ, tensorPower m x.T z = n := by
  choose a ha using hi
  refine ⟨∏ i, a (fun v => z v i), ?_⟩
  simp only [tensorPower, Int.cast_prod, ha]

theorem height_parameter (x : LabelledTensor EuclideanPlane) (N : ℝ) :
    ∃ B : ℝ, 8 * N ≤ B ∧ ∀ z, |(x.T z : ℝ)| ≤ Real.exp B := by
  let A := ∑ z, |(x.T z : ℝ)|
  refine ⟨max (8 * N) A, le_max_left .., fun z => ?_⟩
  have h : |(x.T z : ℝ)| ≤ A := single_le_sum (f := fun z => |(x.T z : ℝ)|)
    (fun _ _ => abs_nonneg _) (mem_univ z)
  exact (h.trans (le_max_right ..)).trans (by linarith [Real.add_one_le_exp (max (8 * N) A)])

theorem height_bound (x : LabelledTensor EuclideanPlane) (hi : Integral x.T) {B : ℝ}
    (hb : 0 ≤ B) (hx : ∀ z, |(x.T z : ℝ)| ≤ Real.exp B)
    (m : ℕ) (v : Place ℚ) (z : ∀ v, Fin m → x.X v) :
    v.abv (tensorPower m x.T z) ≤ Real.exp (Gauge.arch v (10 * ((m : ℝ) * B))) := by
  cases v with
  | inf w =>
    rw [arch_abs, Gauge.arch_eq (by simp)]
    calc
      _ ≤ Real.exp ((m : ℝ) * B) := by
        rw [tensorPower, Rat.cast_prod, Finset.abs_prod, Real.exp_nat_mul]
        convert prod_le_prod₀ (s := (univ : Finset (Fin m)))
          (f := fun i => |(x.T (fun v => z v i) : ℝ)|) (g := fun _ => Real.exp B)
          (fun _ _ => abs_nonneg _) (fun _ _ => hx _) using 1
        simp
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hb])
  | fin w =>
    obtain ⟨n, hn⟩ := power_integral x hi m z
    rw [Gauge.arch_eq_zero (by simp), Real.exp_zero, Place.abv_fin, hn]
    exact finite_int w n
end Arithmetic
/-- One fixed support set and one fixed toll work along the entire unbounded subsequence. -/
theorem uniform_four (hm : Menu P) : UniformFour (flat P) := by
  intro x N s H S hi hn hN hbox hp hfreq
  obtain ⟨A, ha, hc⟩ := hbox
  obtain ⟨B, hB, hx⟩ := height_parameter x N
  have hpos : 0 < B := by linarith
  let D : Finset Plane := insert 0 (univ.image x.y)
  let ζ := 8 * N / B
  have hz : 0 < ζ := div_pos (by linarith) hpos
  have hz1 : ζ ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  let toll := (Tensor.Flat.width D + 1) * 300 / ζ
  change quotePrice P x ≤ max s 0
  by_contra! hbad
  have hgap : 0 < quotePrice P x - max s 0 := sub_pos.mpr hbad
  obtain ⟨k, hk⟩ := exists_nat_gt (toll / (quotePrice P x - max s 0))
  obtain ⟨m, hm0, b, Y, hy, hs⟩ := frequently_atTop.mp hfreq (max 2 k)
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast (le_max_left 2 k).trans hm0
  have hkm : (k : ℝ) ≤ m := by exact_mod_cast (le_max_right 2 k).trans hm0
  have hlarge := (div_lt_iff₀ hgap).mp (hk.trans_le hkm)
  let h := (m : ℝ) * B
  have hzB : ζ * h = 8 * N * m := by
    unfold ζ h
    field_simp
  have ht : 16 ≤ ζ * h := by rw [hzB]; nlinarith
  have hcard : Real.log (Nat.card (Fin m → Box x A)) ≤ ζ * h / 8 := by
    rw [hzB]
    exact (box_size x A ha hn hc m).trans (le_of_eq (by ring))
  let L := (boxLayout x A).pow m
  let T := tensorPower m x.T ∘ expand x A m
  let r := 4 * N * m
  let q := (m : ℝ) * max s 0
  have hL : L.supp ⊆ (↑D : Set Plane) := by
    refine ((Layout.supp_pow _ _).trans (support _ x.y)).trans ?_
    exact fun _ hu => mem_insert_of_mem hu
  have hg := gauge_mean (modulus S b) r
  have hmean : Gauge.mean (errorGauge (modulus S b) r) ≤ -ζ * h / 2 := by
    rw [hg.eq, neg_mul, hzB]
    unfold r
    exact le_of_eq (by ring)
  have he := local_errors P L T hp b (fun p => Y p ∘ expand x A m) q r
    (fun z => power_integral x hi m (expand x A m z))
    (fun p hp' z => (hy p hp').2.2.1 (expand x A m z))
    (fun p hp' => approx_price P x A (hy p hp').2.2.2)
    (fun z => hs (expand x A m z))
  have hmenu := hm (s := D) (L := L) (T := T) (p := q)
    (insert_nonempty ..) hL hz hz1 ht hcard hg.light hmean
    (fun v z => height_bound x hi hpos.le hx m v (expand x A m z)) he
  change P.val ((boxLayout x A).pow m) (tensorPower m x.T ∘ expand x A m) ≤ ↑(q + toll) at hmenu
  rw [power_price P x A ha hn, WithBot.coe_le_coe] at hmenu
  unfold q at hmenu
  linarith

theorem singleton_closed (G : ArithmeticProofFramework.Flat) : IsClosed ({G} : Set ArithmeticProofFramework.Flat) := by
  let f : ArithmeticProofFramework.Flat → LabelledTensor EuclideanPlane → ℝ := fun H => H.val
  have hf : Continuous f := continuous_induced_dom
  have inj : Function.Injective f := by
    rintro ⟨⟨a, _, _, _, _, _, _⟩, _⟩ ⟨⟨b, _, _, _, _, _, _⟩, _⟩ h
    change a = b at h
    subst b
    rfl
  rw [← Set.preimage_image_eq {G} inj]
  exact (Set.finite_singleton G).image f |>.isClosed.preimage hf

def certificate (hm : Menu P) : LiouvilleFlatCertificate where
  K := {flat P}
  closed := singleton_closed _
  homogeneous := by
    intro G hG
    rw [Set.mem_singleton_iff.mp hG]
    exact homogeneous P
  F := flat P
  mem := Set.mem_singleton _
  minimal := fun _ hG _ => Set.mem_singleton_iff.mp hG
  liouville := by
    intro L δ κ _ hd hk
    refine ⟨4, ?_⟩
    intro x N v s H S hi hn _ hN ha hp hv hfreq
    have hl := hv (flat P) (Set.mem_singleton _) (fun _ _ => le_add_of_nonneg_right hd.le)
    exact (sub_le_self _ (mul_nonneg hk.le (by linarith : 0 ≤ N))).trans
      (hl.trans (uniform_four P hm x N s H S hi hn hN ha hp hfreq))

theorem fixed_four (hm : Menu P) : FixedFour (certificate P hm) := by
  intro L δ κ _ hd hk x N v s H S hi hn _ hN ha hp hv hfreq
  have hl := hv (flat P) (Set.mem_singleton _) (fun _ _ => le_add_of_nonneg_right hd.le)
  exact (sub_le_self _ (mul_nonneg hk.le (by linarith : 0 ≤ N))).trans
    (hl.trans (uniform_four P hm x N s H S hi hn hN ha hp hfreq))

theorem bridge : Statement :=
  fun P hm => ⟨certificate P hm, rfl, fun _ => rfl, uniform_four P hm, fixed_four P hm⟩

end ColdToLiouville
