import EffectiveMordell
import MordellPlaneCurves
import FueterPolyaExplicit
import FueterPolyaConjecture

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option autoImplicit false

private theorem plane_height_eq (G : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) :
    EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight G =
      MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight G := rfl

theorem effectiveMordell_implies_mordellPlaneCurves :
    EffectiveMordell.Statement → MordellPlaneCurves.Statement := by
  intro h
  unfold EffectiveMordell.Statement at h
  unfold MordellPlaneCurves.Statement MordellPlaneCurves.ExplicitBounds.CurveHeights.mordell_height_max_le
  intro δ K _ _ i G η hδ hG hη x y hev
  have hG' : EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight (MvPolynomial.map i G) :=
    (plane_height_eq _).mpr hG
  have hb := h.1 (Module.finrank ℚ K) δ K i G η rfl hδ hG' hη ![x, y] hev
  exact max_le (hb 0) (hb 1)

theorem mordellPlaneCurves_implies_effectiveMordell_plane :
    MordellPlaneCurves.Statement → EffectiveMordell.Arithmetic.CurveHeights.Plane := by
  intro h
  unfold MordellPlaneCurves.Statement MordellPlaneCurves.ExplicitBounds.CurveHeights.mordell_height_max_le at h
  unfold EffectiveMordell.Arithmetic.CurveHeights.Plane
  intro d δ K _ _ i G H hd hδ hG hH P hev j
  have he : ![P 0, P 1] = P := by
    funext k
    fin_cases k <;> rfl
  have hev' : MvPolynomial.eval ![P 0, P 1] G = 0 := by simpa only [he] using hev
  have hb := h δ K i G H hδ ((plane_height_eq _).mp hG) hH (P 0) (P 1) hev'
  rw [hd] at hb
  fin_cases j
  · exact le_trans (le_max_left _ _) hb
  · exact le_trans (le_max_right _ _) hb

theorem effectiveMordell_implies_jointStatement :
    EffectiveMordell.Statement → EffectiveMordell.JointStatement := by
  intro h
  unfold EffectiveMordell.Statement at h
  unfold EffectiveMordell.JointStatement
  intro d δ K _ _ i G H hd hδ hG hH P hev j
  exact h.1 d δ K i G H hd hδ ((h.2 _).mpr hG) hH P hev j

namespace DirectMordellFueter
open FueterPolyaConjecture.Arithmetic
open FueterPolyaConjecture.Arithmetic.BoundConstants
open FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily
open FueterPolyaConjecture.Arithmetic.Roth.Subspace
open FueterPolyaConjecture.Arithmetic.Deduction.RationalValues

private def pow2Tower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ pow2Tower k x

private theorem pow2Tower_eq_iterate (k x : ℕ) :
    pow2Tower k x = (fun n : ℕ => 2 ^ n)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change 2 ^ pow2Tower k x = 2 ^ ((fun n : ℕ => 2 ^ n)^[k] x)
    rw [ih]

private theorem pow2Tower_mono_right (k : ℕ) {x y : ℕ} (h : x ≤ y) :
    pow2Tower k x ≤ pow2Tower k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right (by decide : 0 < 2) ih

private theorem pow2Tower_mono_left {k m : ℕ} (h : k ≤ m) (x : ℕ) :
    pow2Tower k x ≤ pow2Tower m x := by
  induction h with
  | refl => exact le_rfl
  | @step m h ih =>
    apply ih.trans
    change pow2Tower m x ≤ 2 ^ pow2Tower m x
    exact Nat.le_of_lt (by first | exact Nat.lt_two_pow_self _ | exact Nat.lt_two_pow_self)

private theorem tower_shift (k x : ℕ) :
    pow2Tower k (2 ^ x) = pow2Tower (k + 1) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 2 ^ pow2Tower k (2 ^ x) = 2 ^ pow2Tower (k + 1) x
    rw [ih]

private theorem add_left_ge (a b : ℕ) : a ≤ b + a := by omega

private theorem add_one_pos (a : ℕ) : 1 ≤ a + 1 := by omega

private theorem left_mul_ge (a b : ℕ) (hb : 1 ≤ b) : a ≤ b * a := by
  simpa only [one_mul] using Nat.mul_le_mul_right a hb

private theorem right_mul_ge (a b : ℕ) (hb : 1 ≤ b) : a ≤ a * b := by
  simpa only [mul_one] using Nat.mul_le_mul_left a hb

private theorem mul_pos_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  simpa only [one_mul] using Nat.mul_le_mul ha hb

private theorem square_ge (a : ℕ) : a ≤ a ^ 2 := by
  cases a with
  | zero => simp
  | succ a => rw [pow_two]; exact right_mul_ge _ _ (by omega)

private theorem pow_eight_ge (a : ℕ) : a ≤ a ^ 8 := by
  cases a with
  | zero => simp
  | succ a => exact (square_ge _).trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 8))

private theorem power_sub_ge (a b : ℕ) (ha : 1 ≤ a) (h : a * 2 ≤ b) : a ≤ b - 1 := by omega

private theorem comparison_pos (k : ℕ) : 1 ≤ comparisonConstantDiagonal k := by
  unfold comparisonConstantDiagonal comparisonConstant
  dsimp only
  exact (by decide : 1 ≤ 100).trans (add_left_ge _ _)

private theorem size_ge (k : ℕ) : 1 ≤ ConstantTuple.constantSizeC k := by
  unfold ConstantTuple.constantSizeC
  apply Nat.succ_le_of_lt
  positivity

private theorem constantM_ge (m : ℕ) :
    pow2Tower 2 m ≤ constantM comparisonConstantDiagonal auxiliaryConstant m := by
  have hm : m ≤ 2 * m * comparisonConstantDiagonal (20 * m ^ 4) :=
    (left_mul_ge m 2 (by decide)).trans
      (right_mul_ge _ _ (comparison_pos _))
  have ha : m ≤ 100000 * (2 * m * comparisonConstantDiagonal (20 * m ^ 4)) + 100000 :=
    hm.trans ((left_mul_ge _ 100000 (by decide)).trans (Nat.le_add_right _ _))
  unfold constantM auxiliaryConstant
  exact pow2Tower_mono_right 2 ha

private theorem constantC_ge (k : ℕ) :
    pow2Tower 5 k ≤ constantC (constantM comparisonConstantDiagonal auxiliaryConstant) k := by
  have hs : pow2Tower 3 k ≤ ConstantTuple.constantSizeC k := by
    change pow2Tower 3 k ≤ pow2Tower 3 (k + 4)
    exact pow2Tower_mono_right 3 (by omega)
  have ht : pow2Tower 5 k ≤ constantM comparisonConstantDiagonal auxiliaryConstant (ConstantTuple.constantSizeC k) :=
    (pow2Tower_mono_right 2 hs).trans (constantM_ge _)
  unfold constantC
  exact ht.trans ((Nat.le_add_right _ 1).trans (right_mul_ge _ _ (size_ge k)))

private theorem constantZero_ge (k : ℕ) (hk : 1 ≤ k) :
    pow2Tower 5 k ≤ constantZero k := by
  have hk8 : k ≤ k ^ 8 := by
    calc
      k = k ^ 1 := by simp
      _ ≤ k ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have harg : k ≤ 1000 * k ^ 8 := hk8.trans (left_mul_ge _ _ (by decide))
  have hp : 1 ≤ 10 ^ 4 * k ^ 8 := mul_pos_one (by decide) (hk.trans hk8)
  have ht := (pow2Tower_mono_right 5 harg).trans (constantC_ge (1000 * k ^ 8))
  unfold constantZero derivativeConstant constantH
  exact ht.trans ((Nat.le_add_right _ 1).trans ((left_mul_ge _ _ hp).trans (square_ge _)))

private theorem block_ge (k : ℕ) : k ≤ blockSize k := by
  have h1 : 1 ≤ kappa1 k k := by
    unfold kappa1
    apply Nat.succ_le_of_lt
    positivity
  have h2 : 1 ≤ kappa1 k k + normFormConstant k + primitiveElementConstant k :=
    h1.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have h3 : k ≤ (k + 1) ^ 2 := (by omega : k ≤ k + 1).trans (square_ge _)
  unfold blockSize
  exact h3.trans ((left_mul_ge _ 32 (by decide)).trans (right_mul_ge _ _ h2))

-- The large input comes from kappa10, not from an extra exponential in constantZero.
private theorem kappa22_large (u : ℕ) : 2 ^ 421 ≤ kappa22 1 9 1 143 u := by
  have h8 : 4 ≤ kappa8 1 9 := by unfold kappa8; exact add_left_ge _ _
  have h9 : 9216 ≤ kappa9 1 9 143 := by
    unfold kappa9
    have hh := Nat.mul_le_mul_right 144 (Nat.mul_le_mul_left 16 h8)
    exact hh
  have he : 422 ≤ (kappa9 1 9 143 + 3 + kappa6 1 9 + 1) / 2 := by
    generalize kappa9 1 9 143 = a at h9 ⊢
    generalize kappa6 1 9 = b
    omega
  have hp : 2 ^ 422 ≤ 4 ^ ((kappa9 1 9 143 + 3 + kappa6 1 9 + 1) / 2) :=
    (Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 4) 422).trans
      (Nat.pow_le_pow_right (by decide : 0 < 4) he)
  have h10 : 2 ^ 421 ≤ kappa10 1 9 143 := by
    unfold kappa10
    have hh : (2 : ℕ) ^ 422 = 2 ^ 421 * 2 := by rw [show (422 : ℕ) = 421 + 1 by decide, pow_succ]
    have hpos : 1 ≤ (2 : ℕ) ^ 421 := by
      apply Nat.succ_le_of_lt
      positivity
    rw [hh] at hp
    exact power_sub_ge _ _ hpos hp
  unfold kappa22
  refine h10.trans (le_trans ?_ (pow_eight_ge _))
  calc
    kappa10 1 9 143 ≤ 1 + 9 + 1 + 143 + u + kappa10 1 9 143 := add_left_ge _ _
    _ ≤ 1 + 9 + 1 + 143 + u + kappa10 1 9 143 + kappa5 1 143 := Nat.le_add_right _ _
    _ ≤ 1 + 9 + 1 + 143 + u + kappa10 1 9 143 + kappa5 1 143 + kappa11 1 9 1 143 := Nat.le_add_right _ _
    _ ≤ 1 + 9 + 1 + 143 + u + kappa10 1 9 143 + kappa5 1 143 + kappa11 1 9 1 143 + kappa12 1 9 1 143 := Nat.le_add_right _ _
    _ ≤ 1 + 9 + 1 + 143 + u + kappa10 1 9 143 + kappa5 1 143 + kappa11 1 9 1 143 + kappa12 1 9 1 143 + kappa13 1 9 1 143 := Nat.le_add_right _ _
    _ ≤ 1 + 9 + 1 + 143 + u + kappa10 1 9 143 + kappa5 1 143 + kappa11 1 9 1 143 + kappa12 1 9 1 143 + kappa13 1 9 1 143 + kappa15 1 9 143 := Nat.le_add_right _ _
    _ ≤ 1 + 9 + 1 + 143 + u + kappa10 1 9 143 + kappa5 1 143 + kappa11 1 9 1 143 + kappa12 1 9 1 143 + kappa13 1 9 1 143 + kappa15 1 9 143 + kappa14 1 9 1 143 := Nat.le_add_right _ _
    _ ≤ 1 + 9 + 1 + 143 + u + kappa10 1 9 143 + kappa5 1 143 + kappa11 1 9 1 143 + kappa12 1 9 1 143 + kappa13 1 9 1 143 + kappa15 1 9 143 + kappa14 1 9 1 143 + kappa16 1 9 1 143 := Nat.le_add_right _ _
    _ ≤ 1 + 9 + 1 + 143 + u + kappa10 1 9 143 + kappa5 1 143 + kappa11 1 9 1 143 + kappa12 1 9 1 143 + kappa13 1 9 1 143 + kappa15 1 9 143 + kappa14 1 9 1 143 + kappa16 1 9 1 143 + kappa17 1 9 1 143 u := Nat.le_add_right _ _
    _ ≤ 1 + 9 + 1 + 143 + u + kappa10 1 9 143 + kappa5 1 143 + kappa11 1 9 1 143 + kappa12 1 9 1 143 + kappa13 1 9 1 143 + kappa15 1 9 143 + kappa14 1 9 1 143 + kappa16 1 9 1 143 + kappa17 1 9 1 143 u + kappa18 1 9 1 143 u (1 + 1) := Nat.le_add_right _ _
    _ ≤ 1 + 9 + 1 + 143 + u + kappa10 1 9 143 + kappa5 1 143 + kappa11 1 9 1 143 + kappa12 1 9 1 143 + kappa13 1 9 1 143 + kappa15 1 9 143 + kappa14 1 9 1 143 + kappa16 1 9 1 143 + kappa17 1 9 1 143 u + kappa18 1 9 1 143 u (1 + 1) + kappa19 1 9 1 143 u (1 + 1) := Nat.le_add_right _ _
    _ ≤ 1 + 9 + 1 + 143 + u + kappa10 1 9 143 + kappa5 1 143 + kappa11 1 9 1 143 + kappa12 1 9 1 143 + kappa13 1 9 1 143 + kappa15 1 9 143 + kappa14 1 9 1 143 + kappa16 1 9 1 143 + kappa17 1 9 1 143 u + kappa18 1 9 1 143 u (1 + 1) + kappa19 1 9 1 143 u (1 + 1) + kappa21 1 9 1 143 := Nat.le_add_right _ _
    _ ≤ 1 + 9 + 1 + 143 + u + kappa10 1 9 143 + kappa5 1 143 + kappa11 1 9 1 143 + kappa12 1 9 1 143 + kappa13 1 9 1 143 + kappa15 1 9 143 + kappa14 1 9 1 143 + kappa16 1 9 1 143 + kappa17 1 9 1 143 u + kappa18 1 9 1 143 u (1 + 1) + kappa19 1 9 1 143 u (1 + 1) + kappa21 1 9 1 143 + kappa20 1 9 143 := Nat.le_add_right _ _
    _ ≤ 1 + 9 + 1 + 143 + u + kappa10 1 9 143 + kappa5 1 143 + kappa11 1 9 1 143 + kappa12 1 9 1 143 + kappa13 1 9 1 143 + kappa15 1 9 143 + kappa14 1 9 1 143 + kappa16 1 9 1 143 + kappa17 1 9 1 143 u + kappa18 1 9 1 143 u (1 + 1) + kappa19 1 9 1 143 u (1 + 1) + kappa21 1 9 1 143 + kappa20 1 9 143 + 10 := Nat.le_add_right _ _

private theorem kappa41_large (u : ℕ) : pow2Tower 6 421 ≤ kappa41 1 9 1 143 u := by
  let k := 5 * kappa22 1 9 1 143 u ^ 2
  have hk : 2 ^ 421 ≤ k :=
    (kappa22_large u).trans ((square_ge _).trans (left_mul_ge _ 5 (by decide)))
  have hb : 2 ^ 421 ≤ blockSize k := hk.trans (block_ge k)
  have hp : 1 ≤ blockSize k := by
    have hpos : 1 ≤ (2 : ℕ) ^ 421 := by
      apply Nat.succ_le_of_lt
      positivity
    exact hpos.trans hb
  have hz : pow2Tower 6 421 ≤ constantZero (blockSize k) := by
    rw [← tower_shift 5 421]
    exact (pow2Tower_mono_right 5 hb).trans (constantZero_ge _ hp)
  have h31 : pow2Tower 6 421 ≤ kappa31 constantZero blockSize k := by
    unfold kappa31
    exact hz.trans ((Nat.le_add_right _ 1).trans (right_mul_ge _ _ (add_one_pos _)))
  have h29 : pow2Tower 6 421 ≤ kappa29 (kappa31 constantZero blockSize) kappa28 1 9 1 143 u := by
    unfold kappa29
    exact h31.trans ((Nat.le_add_right _ 1).trans (right_mul_ge _ _ (add_one_pos _)))
  unfold kappa41 kappa30
  exact h29.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

private theorem kappa37_large (u : ℕ) :
    pow2Tower 6 421 ≤ kappa37 kappa41 kappa34 (kappa33 kappa32) 2 3 1 11 u := by
  let f : ℕ → ℕ := fun j => kappa41 ((2 : ℕ).choose j) (3 ^ 2) 1 (2 * (2 + 3 + 1) * (11 + 1) - 1) u
  have hsingle : f 0 ≤ ∑ j ∈ Finset.range 2, f j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (by simp)
  have h0 : pow2Tower 6 421 ≤ f 0 := by
    change pow2Tower 6 421 ≤ kappa41 1 9 1 143 u
    exact kappa41_large u
  have hsum := h0.trans hsingle
  unfold kappa37
  have hcoef : 1 ≤ (kappa34 2 3 1 + kappa33 kappa32 2 3 1 + 1) *
      (2 + 3 + 2) ^ 2 * (1 + 1) * ((2 : ℕ).factorial + 1) * (11 + 1) := by
    generalize (kappa34 2 3 1 + kappa33 kappa32 2 3 1) = X
    exact Nat.succ_le_of_lt (by positivity)
  exact hsum.trans ((add_left_ge (∑ j ∈ Finset.range 2, f j) 1).trans
    (left_mul_ge _ _ hcoef))

private theorem kappa38_ge_G (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ)
    (Cₚ : ℕ → ℕ) (n R d t s u : ℕ) (hn : 1 ≤ n)
    (hs : n ^ 2 * (t + 1) - 1 = s)
    (hu : 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1 = u) :
    G n R d s u ≤ kappa38 G C₃ C₇ Cₛ Cₚ n R d t := by
  unfold kappa38
  rw [hs, hu]
  have hcoef : 1 ≤ 8 * n ^ 2 * (t + 1) *
      ((C₃ n R d + C₇ n R d + Cₚ d + 1) *
       (Cₛ n R d + 1) * (n + R + 1) * (d + 1) * (R ^ n + 1)) := by
    apply Nat.succ_le_of_lt
    have hn2 : 0 < n ^ 2 := Nat.pow_pos (by omega)
    positivity
  exact (Nat.le_add_right _ 1).trans ((left_mul_ge _ _ hcoef).trans (Nat.le_add_right _ _))

private theorem kappa39_large : pow2Tower 6 421 ≤
    kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36 2 1 2 := by
  unfold kappa39
  have hG := kappa37_large 1295
  exact hG.trans (kappa38_ge_G _ _ _ _ _ 2 (2 + 1) 1 2 11 1295 (by decide) (by decide) (by decide))

private theorem kappa40_ge_A (A : ℕ → ℕ → ℕ → ℕ) (n d t k : ℕ)
    (hk : (t + 1) * (n.choose 2 + 1) = k) :
    A n d k ≤ kappa40 A n d t := by
  unfold kappa40
  rw [hk]
  exact Nat.le_add_right _ _

private theorem sumOfTwoBounds_ge_first (A : ℕ → ℕ → ℕ → ℕ) :
    A 2 1 0 ≤ sumOfTwoBounds A :=
  Nat.le_add_right _ _

private theorem terms_large : pow2Tower 6 421 ≤ termsConst := by
  have hs : pow2Tower 6 421 ≤ subspaceConstant 2 1 0 :=
    kappa39_large.trans (kappa40_ge_A _ 2 1 0 2 (by decide))
  exact hs.trans (sumOfTwoBounds_ge_first subspaceConstant)

end DirectMordellFueter

open FueterPolyaConjecture.Arithmetic.Deduction.RationalValues in
theorem fueterPolya_termsConst_ge_tower6_421 :
    (fun x : ℕ => 2 ^ x)^[6] 421 ≤
      24 + 2 * FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst := by
  rw [← DirectMordellFueter.pow2Tower_eq_iterate]
  exact DirectMordellFueter.terms_large.trans
    ((DirectMordellFueter.left_mul_ge _ 2 (by decide)).trans (DirectMordellFueter.add_left_ge _ _))

theorem fueterPolyaExplicit_implies_ratInjective :
    FueterPolyaExplicit.Statement →
    FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective
      (24 + 2 * FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst) := by
  intro h
  unfold FueterPolyaExplicit.Statement FueterPolyaExplicit.Arithmetic.Deduction.RationalValues.InjectiveFrom at h
  unfold FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective
  intro n hn hgt
  exact h n hn (fueterPolya_termsConst_ge_tower6_421.trans (Nat.le_of_lt hgt))

#print axioms effectiveMordell_implies_mordellPlaneCurves
#print axioms mordellPlaneCurves_implies_effectiveMordell_plane
#print axioms effectiveMordell_implies_jointStatement
#print axioms fueterPolya_termsConst_ge_tower6_421
#print axioms fueterPolyaExplicit_implies_ratInjective
