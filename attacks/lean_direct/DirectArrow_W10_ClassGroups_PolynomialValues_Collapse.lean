import Mathlib
import PolynomialValues
import FueterPolyaConjecture
import ClassGroupsAndFields

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace W10Collapse

open PolynomialValues.Arithmetic.Deduction.BinaryValues in
theorem landauFew_not_nat_subset
    (f : PolynomialValues.Arithmetic.Deduction.BinaryValues.BinaryPolynomial)
    (hL : PolynomialValues.Arithmetic.Deduction.BinaryValues.LandauFew f) :
    ¬ (Set.range (Nat.cast : ℕ → ℚ) ⊆
      Set.range (PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation f)) := by
  intro hsub
  obtain ⟨C, hC⟩ := hL
  obtain ⟨n, hn2, hnlog⟩ : ∃ n : ℕ, 2 ≤ n ∧ C ^ 2 < Real.log (n : ℝ) := by
    refine ⟨⌈Real.exp (C ^ 2)⌉₊ + 2, by omega, ?_⟩
    have h1 : Real.exp (C ^ 2) ≤ (⌈Real.exp (C ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (0 : ℝ) < ((⌈Real.exp (C ^ 2)⌉₊ + 2 : ℕ) : ℝ) := by positivity
    rw [Real.lt_log_iff_exp_lt h2]
    push_cast
    linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT := hC (n : ℝ) (by exact_mod_cast hn2)
    ((Finset.range (n + 1)).image (Nat.cast : ℕ → ℚ)) (by
      intro r hr
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
      refine ⟨hsub ⟨m, rfl⟩, ?_⟩
      have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hm')
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hT
  have hs : |C| < Real.sqrt (Real.log n) := by
    rw [Real.lt_sqrt (abs_nonneg C), sq_abs]; exact hnlog
  have hs0 : 0 < Real.sqrt (Real.log n) := lt_of_le_of_lt (abs_nonneg C) hs
  have hCs : C < Real.sqrt (Real.log n) := lt_of_le_of_lt (le_abs_self C) hs
  have hlt : C * n / Real.sqrt (Real.log n) < n := by
    rw [div_lt_iff₀ hs0, mul_comm (n : ℝ)]
    exact mul_lt_mul_of_pos_right hCs hn0
  push_cast at hT
  linarith

theorem polynomialValues_implies_notOntoNat (h : PolynomialValues.Statement) :
    FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NotOntoNat := by
  intro f hrange
  have hbdd : BddBelow (Set.range
      (PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation f)) := by
    refine ⟨0, ?_⟩
    rintro r hr
    have hr' : r ∈ Set.range (Nat.cast : ℕ → ℚ) := by rw [← hrange]; exact hr
    obtain ⟨n, rfl⟩ := hr'
    exact Nat.cast_nonneg n
  exact landauFew_not_nat_subset f (h.1 f hbdd) (fun r hr => by rw [← hrange] at hr; exact hr)

section ClassGroups

open ClassGroupsAndFields ClassGroupsAndFields.CountingFields
open ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds
open ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants

theorem atMost_subset {S T : Set Subfields} {x : ℝ} (hST : S ⊆ T) (h : AtMost T x) : AtMost S x :=
  ⟨h.1.subset hST, le_trans (by exact_mod_cast Set.ncard_le_ncard hST h.1) h.2⟩

theorem six_unramified_implies_discriminantMultiplicity (C : ℕ → ℕ)
    (h : CountingFields.UnramifiedOutsideWith C) : CountingFields.DiscriminantMultiplicityWith C := by
  intro g d hdg D hD
  refine atMost_subset ?_ (h g d hdg D hD)
  rintro K ⟨hK, hdisc⟩
  exact ⟨hK, fun p _ hp => by rw [← hdisc]; exact Int.natCast_dvd.mp hp⟩

theorem six_malleUpper_implies_nearlyLinear (C : ℕ → ℕ)
    (h : CountingFields.MalleUpperWith C) : CountingFields.NearlyLinearWith C := by
  intro g d hdg X hX
  have h1 := h g d 1 hdg Nat.one_pos X hX
  simp only [Nat.cast_one, div_one] at h1
  refine atMost_subset ?_ h1
  rintro K ⟨hK, hX'⟩
  exact ⟨hK, hX', fun σ => Nat.eq_zero_or_pos _⟩

theorem classGroups_allCountsWith_iff_three (C : ℕ → ℕ) :
    ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.AllCountsWith C ↔
      ClassGroupsAndFields.CountingFields.UnramifiedOutsideWith C ∧
      ClassGroupsAndFields.CountingFields.MalleUpperWith C ∧
      ClassGroupsAndFields.CountingFields.ClassGroupTorsionWith C :=
  ⟨fun ⟨hU, _, _, hM, hT⟩ => ⟨hU, hM, hT⟩,
    fun ⟨hU, hM, hT⟩ => ⟨hU, six_unramified_implies_discriminantMultiplicity C hU,
      six_malleUpper_implies_nearlyLinear C hM, hM, hT⟩⟩

open ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities in
theorem five_unramified_implies_discriminantMultiplicity (C : ℕ → ℕ → ℕ)
    (h : Torsion.UnramifiedOutsideWith C) : Torsion.DiscriminantMultiplicityWith C := by
  intro d g D hD
  refine atMost_subset ?_ (h d g D hD)
  rintro K ⟨hK, hdisc⟩
  exact ⟨hK, fun p _ hp => by rw [← hdisc]; exact Int.natCast_dvd.mp hp⟩

open ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities in
theorem five_malleUpper_implies_nearlyLinear (C : ℕ → ℕ → ℕ)
    (h : Torsion.MalleUpperWith C) : Torsion.NearlyLinearWith C := by
  intro d g X hX
  have h1 := h d 1 g Nat.one_pos X hX
  simp only [Nat.cast_one, div_one] at h1
  refine atMost_subset ?_ h1
  rintro K ⟨hK, hX'⟩
  exact ⟨hK, hX', fun σ => Nat.eq_zero_or_pos _⟩

open ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities in
theorem classGroups_countsFive_iff_three :
    CountsFiveExponentials ↔
      Torsion.UnramifiedOutsideWith fiveExponentialsConstant ∧
      Torsion.MalleUpperWith fiveExponentialsConstant ∧
      Torsion.ClassGroupTorsionWith (fun d l g => fiveExponentialsConstant ((d + 1) * l) g) :=
  ⟨fun ⟨hU, _, _, hM, hT⟩ => ⟨hU, hM, hT⟩,
    fun ⟨hU, hM, hT⟩ => ⟨hU, five_unramified_implies_discriminantMultiplicity _ hU,
      five_malleUpper_implies_nearlyLinear _ hM, hM, hT⟩⟩

theorem tower_mono_right (h : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    AbcStatement.tower h x ≤ AbcStatement.tower h y := by
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right (by decide) ih

theorem tower_shift (h x : ℕ) :
    AbcStatement.tower h (2 ^ x) = AbcStatement.tower (h + 1) x := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg (fun n : ℕ => 2 ^ n) ih

theorem le_succ_mul_self_of_le {d g : ℕ} (hd : d ≤ g) : d ≤ (g + 1) * g := by
  nlinarith

theorem fiveExp_le_towerConst {k g : ℕ} (hk : k ≤ (g + 1) * g) :
    fiveExponentialsConstant k g ≤ towerConst g := by
  have hk2 : k + 4 ≤ (g + 2) ^ 2 := by nlinarith
  have hk8 : (k + 4) ^ 4 ≤ (g + 2) ^ 8 := by
    calc
      (k + 4) ^ 4 ≤ ((g + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left hk2 4
      _ = (g + 2) ^ 8 := by rw [← pow_mul]
  have hg8 : g + 1 ≤ (g + 2) ^ 8 := by
    calc
      g + 1 ≤ (g + 2) ^ 1 := by simp
      _ ≤ (g + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have h13 : 13 ≤ (g + 2) ^ 19 := by
    calc
      13 ≤ 2 ^ 19 := by norm_num
      _ ≤ (g + 2) ^ 19 := Nat.pow_le_pow_left (by omega) 19
  have hexp : 7 * (k + 4) ^ 4 + 6 * (g + 1) ≤ (g + 2) ^ 27 := by
    calc
      7 * (k + 4) ^ 4 + 6 * (g + 1) ≤ 13 * (g + 2) ^ 8 := by omega
      _ ≤ (g + 2) ^ 19 * (g + 2) ^ 8 := Nat.mul_le_mul_right _ h13
      _ = (g + 2) ^ 27 := by rw [← pow_add]
  have hgpow : (g + 1) ^ 6 ≤ 2 ^ (6 * (g + 1)) := by
    calc
      (g + 1) ^ 6 ≤ (2 ^ (g + 1)) ^ 6 :=
        Nat.pow_le_pow_left (show g + 1 ≤ 2 ^ (g + 1) from Nat.le_of_lt Nat.lt_two_pow_self) 6
      _ = 2 ^ (6 * (g + 1)) := by rw [← pow_mul, Nat.mul_comm (g + 1) 6]
  have hbase : 2 ^ (7 * (k + 4) ^ 4) * (g + 1) ^ 6 ≤ 2 ^ ((g + 2) ^ 27) := by
    calc
      2 ^ (7 * (k + 4) ^ 4) * (g + 1) ^ 6 ≤
          2 ^ (7 * (k + 4) ^ 4) * 2 ^ (6 * (g + 1)) := Nat.mul_le_mul_left _ hgpow
      _ = 2 ^ (7 * (k + 4) ^ 4 + 6 * (g + 1)) := by rw [pow_add]
      _ ≤ 2 ^ ((g + 2) ^ 27) := Nat.pow_le_pow_right (by decide) hexp
  calc
    fiveExponentialsConstant k g ≤ AbcStatement.tower 5 (2 ^ ((g + 2) ^ 27)) :=
      tower_mono_right 5 hbase
    _ = towerConst g := tower_shift 5 ((g + 2) ^ 27)

theorem atMost_mono {S : Set Subfields} {x y : ℝ} (h : AtMost S x) (hxy : x ≤ y) :
    AtMost S y := ⟨h.1, h.2.trans hxy⟩

theorem fiveExponentials_implies_sixExponentials (h : CountsFiveExponentials) :
    countsSixExponentials := by
  apply (classGroups_allCountsWith_iff_three towerConst).2
  refine ⟨?_, ?_, ?_⟩
  · intro g d hd m hm
    apply atMost_mono (h.1 d g m hm)
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast fiveExp_le_towerConst (le_succ_mul_self_of_le hd)
    · exact Real.rpow_nonneg (Nat.cast_nonneg m) _
  · intro g d a hd ha X hX
    apply atMost_mono (h.2.2.2.1 d a g ha X hX)
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast fiveExp_le_towerConst (le_succ_mul_self_of_le hd)
    · exact Real.rpow_nonneg (by linarith) _
  · intro g l hl hlg K _ _ hd
    have hkl : (Module.finrank ℚ K + 1) * l ≤ (g + 1) * g :=
      Nat.mul_le_mul (Nat.add_le_add_right hd 1) hlg
    apply le_trans (h.2.2.2.2 (Module.finrank ℚ K) l g hl K rfl)
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast fiveExp_le_towerConst hkl
    · exact Real.rpow_nonneg (abs_nonneg _) _

theorem classGroups_statement_iff_three_leaves :
    ClassGroupsAndFields.Statement ↔
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith
        (fun d l g =>
          ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
            ((d + 1) * l) g) := by
  constructor
  · intro h
    exact classGroups_countsFive_iff_three.mp h.1
  · intro h
    have h5 := classGroups_countsFive_iff_three.mpr h
    exact ⟨h5, fiveExponentials_implies_sixExponentials h5⟩

end ClassGroups

theorem card_le_of_values_le (e : ℕ × ℕ ≃ ℕ) (n : ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ z ∈ S, e z ≤ n) : S.card ≤ n + 1 := by
  have h := Finset.card_le_card_of_injOn (s := S) (t := Finset.range (n + 1)) (fun z => e z)
    (fun z hz => Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hS z (Finset.mem_coe.mp hz)))))
    (fun x _ y _ hxy => e.injective hxy)
  simpa using h

theorem card_ge_of_cover (e : ℕ × ℕ ≃ ℕ) (n : ℕ) (T : Finset (ℕ × ℕ))
    (hT : ∀ z, e z ≤ n → z ∈ T) : n + 1 ≤ T.card := by
  have h := Finset.card_le_card_of_injOn (s := Finset.range (n + 1)) (t := T) (fun m => e.symm m)
    (fun m hm => Finset.mem_coe.mpr (hT _ (by
      rw [Equiv.apply_symm_apply]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hm)))))
    (fun x _ y _ hxy => e.symm.injective hxy)
  simpa using h

open PolynomialValues.Arithmetic.Deduction.BinaryValues in
noncomputable def halfQuadratic (a b c d e' g : ℤ) : BinaryPolynomial :=
  MvPolynomial.C ((a : ℚ) / 2) * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C (b : ℚ) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
    MvPolynomial.C ((c : ℚ) / 2) * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.C ((d : ℚ) / 2) * MvPolynomial.X 0 +
    MvPolynomial.C ((e' : ℚ) / 2) * MvPolynomial.X 1 + MvPolynomial.C ((g : ℚ) / 2)

open PolynomialValues.Arithmetic.Deduction.BinaryValues in
theorem halfQuadratic_eval (a b c d e' g : ℤ) (x y : ℤ) :
    2 * integerEvaluation (halfQuadratic a b c d e' g) (x, y) =
      ((a * x ^ 2 + 2 * b * x * y + c * y ^ 2 + d * x + e' * y + g : ℤ) : ℚ) := by
  simp [integerEvaluation, evaluation, halfQuadratic]
  ring

theorem definite_lower_bound (a b c d e' g : ℤ) (ha : 0 < a) (hdisc : b ^ 2 < a * c) (x y : ℤ) :
    -|(4 * a * (a * c - b ^ 2) * g - (a * c - b ^ 2) * d ^ 2 - (a * e' - b * d) ^ 2)| ≤
      a * x ^ 2 + 2 * b * x * y + c * y ^ 2 + d * x + e' * y + g := by
  set M : ℤ := 4 * a * (a * c - b ^ 2) * g - (a * c - b ^ 2) * d ^ 2 - (a * e' - b * d) ^ 2 with hM
  set V : ℤ := a * x ^ 2 + 2 * b * x * y + c * y ^ 2 + d * x + e' * y + g with hV
  have hδ : 0 < a * c - b ^ 2 := by linarith
  have hK : 1 ≤ 4 * a * (a * c - b ^ 2) := by nlinarith
  have hid : 4 * a * (a * c - b ^ 2) * V =
      (a * c - b ^ 2) * (2 * (a * x + b * y) + d) ^ 2 +
        (2 * (a * c - b ^ 2) * y + (a * e' - b * d)) ^ 2 + M := by
    simp only [hM, hV]; ring
  have h1 : 0 ≤ (a * c - b ^ 2) * (2 * (a * x + b * y) + d) ^ 2 :=
    mul_nonneg hδ.le (sq_nonneg _)
  have h2 : 0 ≤ (2 * (a * c - b ^ 2) * y + (a * e' - b * d)) ^ 2 := sq_nonneg _
  have h3 : -|M| ≤ M := neg_abs_le M
  have h4 : 0 ≤ |M| := abs_nonneg M
  by_contra hlt
  have hlt' : V + |M| + 1 ≤ 0 := by omega
  have h5 : 4 * a * (a * c - b ^ 2) * (V + |M| + 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hlt'
  nlinarith

open PolynomialValues.Arithmetic.Deduction.BinaryValues in
theorem definite_excluded (e : ℕ × ℕ ≃ ℕ) (a b c d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      a * (x : ℤ) ^ 2 + 2 * b * (x : ℤ) * (y : ℤ) + c * (y : ℤ) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + g)
    (hfew : FewIfBelow) (ha : 0 < a) (hdisc : b ^ 2 < a * c) : False := by
  have hbdd : BddBelow (Set.range (integerEvaluation (halfQuadratic a b c d e' g))) := by
    refine ⟨-((|(4 * a * (a * c - b ^ 2) * g - (a * c - b ^ 2) * d ^ 2 - (a * e' - b * d) ^ 2)| : ℤ) : ℚ) / 2, ?_⟩
    rintro _ ⟨⟨x, y⟩, rfl⟩
    have hV := halfQuadratic_eval a b c d e' g x y
    have hge := definite_lower_bound a b c d e' g ha hdisc x y
    have hcast : ((-|(4 * a * (a * c - b ^ 2) * g - (a * c - b ^ 2) * d ^ 2 - (a * e' - b * d) ^ 2)| : ℤ) : ℚ) ≤
        ((a * x ^ 2 + 2 * b * x * y + c * y ^ 2 + d * x + e' * y + g : ℤ) : ℚ) := by
      exact_mod_cast hge
    rw [← hV] at hcast
    push_cast at hcast ⊢
    linarith
  have hL := hfew _ hbdd
  apply landauFew_not_nat_subset _ hL
  rintro _ ⟨n, rfl⟩
  refine ⟨(((e.symm n).1 : ℤ), ((e.symm n).2 : ℤ)), ?_⟩
  have h := hval (e.symm n).1 (e.symm n).2
  have hV := halfQuadratic_eval a b c d e' g ((e.symm n).1 : ℤ) ((e.symm n).2 : ℤ)
  have he : e ((e.symm n).1, (e.symm n).2) = n := by simp
  rw [he] at h
  have h2 : 2 * integerEvaluation (halfQuadratic a b c d e' g)
      (((e.symm n).1 : ℤ), ((e.symm n).2 : ℤ)) = 2 * (n : ℚ) := by
    rw [hV, ← h]; push_cast; ring
  linarith


/-! ## Sign and degenerate cases by exact collisions -/

def quadraticValue (a b c d e' g x y : ℤ) : ℤ :=
  a * x ^ 2 + 2 * b * x * y + c * y ^ 2 + d * x + e' * y + g

theorem quadraticValue_nonneg (e : ℕ × ℕ ≃ ℕ) (a b c d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) = quadraticValue a b c d e' g x y)
    (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ quadraticValue a b c d e' g x y := by
  have h := hval x.toNat y.toNat
  rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy] at h
  rw [← h]
  positivity

theorem quadraticValue_inj (e : ℕ × ℕ ≃ ℕ) (a b c d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) = quadraticValue a b c d e' g x y)
    (x y u v : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (heq : quadraticValue a b c d e' g x y = quadraticValue a b c d e' g u v) :
    x = u ∧ y = v := by
  have h1 := hval x.toNat y.toNat
  have h2 := hval u.toNat v.toNat
  rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy] at h1
  rw [Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hv] at h2
  have hE : e (x.toNat, y.toNat) = e (u.toNat, v.toNat) := by omega
  have hP := e.injective hE
  have hX := congrArg (fun p : ℕ × ℕ => (p.1 : ℤ)) hP
  have hY := congrArg (fun p : ℕ × ℕ => (p.2 : ℤ)) hP
  simp only [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy,
    Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hv] at hX hY
  exact ⟨hX, hY⟩

theorem quadratic_leading_nonneg (A B C : ℤ)
    (h : ∀ n : ℕ, 0 ≤ A * (n : ℤ) ^ 2 + B * n + C) : 0 ≤ A := by
  by_contra hA
  have hA' : A ≤ -1 := by omega
  have hN : 0 ≤ |B| + |C| + 1 := by positivity
  have hq := h (|B| + |C| + 1).toNat
  rw [Int.toNat_of_nonneg hN] at hq
  have h1 := mul_le_mul_of_nonneg_right hA' (sq_nonneg (|B| + |C| + 1))
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self B) hN
  nlinarith [abs_nonneg B, abs_nonneg C, le_abs_self C,
    mul_nonneg (abs_nonneg B) (abs_nonneg C), sq_nonneg (|C|)]

theorem linear_slope_nonneg (B C : ℤ)
    (h : ∀ n : ℕ, 0 ≤ B * (n : ℤ) + C) : 0 ≤ B := by
  by_contra hB
  have hB' : B ≤ -1 := by omega
  have hN : 0 ≤ |C| + 1 := by positivity
  have hq := h (|C| + 1).toNat
  rw [Int.toNat_of_nonneg hN] at hq
  have h1 := mul_le_mul_of_nonneg_right hB' hN
  nlinarith [le_abs_self C]

theorem quadratic_axes_nonneg (e : ℕ × ℕ ≃ ℕ) (a b c d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      a * (x : ℤ) ^ 2 + 2 * b * (x : ℤ) * (y : ℤ) + c * (y : ℤ) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + g) :
    0 ≤ a ∧ 0 ≤ c := by
  constructor
  · apply quadratic_leading_nonneg a d g
    intro n
    have h := hval n 0
    norm_num at h
    nlinarith [Int.natCast_nonneg (e (n, 0))]
  · apply quadratic_leading_nonneg c e' g
    intro n
    have h := hval 0 n
    norm_num at h
    nlinarith [Int.natCast_nonneg (e (0, n))]

theorem zero_first_coefficient_excluded (e : ℕ × ℕ ≃ ℕ) (b c d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      0 * (x : ℤ) ^ 2 + 2 * b * (x : ℤ) * (y : ℤ) + c * (y : ℤ) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + g) :
    False := by
  have hd0 : 0 ≤ d := by
    apply linear_slope_nonneg d g
    intro n
    have h := hval n 0
    norm_num at h
    nlinarith [Int.natCast_nonneg (e (n, 0))]
  have hd : 0 < d := by
    by_contra hn
    have hd' : d = 0 := by omega
    have heq := quadraticValue_inj e 0 b c d e' g hval 0 0 1 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [quadraticValue, hd'])
    omega
  have hrow : 0 ≤ 2 * b * d + d := by
    apply linear_slope_nonneg (2 * b * d + d) (c * d ^ 2 + e' * d + g)
    intro n
    have h := quadraticValue_nonneg e 0 b c d e' g hval n d
      (Int.natCast_nonneg n) hd.le
    convert h using 1
    dsimp [quadraticValue]
    ring
  have hb : 0 ≤ b := by
    by_contra hn
    have hb' : b ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_right hb' hd.le]
  let x : ℤ := |c * d + e'|
  let u : ℤ := (2 * b + 1) * x + c * d + e'
  have hx : 0 ≤ x := abs_nonneg _
  have hu : 0 ≤ u := by
    have hp := mul_nonneg (by omega : 0 ≤ 2 * b) hx
    have hn := neg_abs_le (c * d + e')
    dsimp [u, x] at *
    nlinarith
  have heq := quadraticValue_inj e 0 b c d e' g hval x d u 0 hx hd.le hu
    (by norm_num) (by dsimp [quadraticValue, u]; ring)
  omega

theorem quadratic_axes_pos (e : ℕ × ℕ ≃ ℕ) (a b c d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      a * (x : ℤ) ^ 2 + 2 * b * (x : ℤ) * (y : ℤ) + c * (y : ℤ) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + g) :
    0 < a ∧ 0 < c := by
  have hnn := quadratic_axes_nonneg e a b c d e' g hval
  have ha : a ≠ 0 := by
    intro ha
    subst a
    exact zero_first_coefficient_excluded e b c d e' g hval
  have hc : c ≠ 0 := by
    intro hc
    subst c
    let E : ℕ × ℕ ≃ ℕ := (Equiv.prodComm ℕ ℕ).trans e
    apply zero_first_coefficient_excluded E b a e' d g
    intro x y
    have h := hval y x
    dsimp [E]
    nlinarith [h]
  omega

theorem negative_cross_discriminant_le (e : ℕ × ℕ ≃ ℕ) (a b c d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      a * (x : ℤ) ^ 2 + 2 * b * (x : ℤ) * (y : ℤ) + c * (y : ℤ) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + g)
    (ha : 0 < a) (hb : b < 0) : b ^ 2 ≤ a * c := by
  have hA : 0 ≤ a * (a * c - b ^ 2) := by
    apply quadratic_leading_nonneg _ (a * e' - b * d) g
    intro n
    have h := quadraticValue_nonneg e a b c d e' g hval (-b * n) (a * n)
      (mul_nonneg (by omega) (Int.natCast_nonneg n))
      (mul_nonneg ha.le (Int.natCast_nonneg n))
    convert h using 1
    dsimp [quadraticValue]
    ring
  by_contra hn
  have hneg : a * c - b ^ 2 < 0 := by omega
  have := mul_neg_of_pos_of_neg ha hneg
  omega

theorem negative_cross_rank_one_excluded (e : ℕ × ℕ ≃ ℕ) (a b c d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      a * (x : ℤ) ^ 2 + 2 * b * (x : ℤ) * (y : ℤ) + c * (y : ℤ) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + g)
    (ha : 0 < a) (hb : b < 0) (hdisc : b ^ 2 = a * c) : False := by
  let L : ℤ := a * e' - b * d
  have hid (t i : ℤ) : quadraticValue a b c d e' g (-b * t + i) (a * t) =
      L * t + a * i ^ 2 + d * i + g := by
    have hzero : a * c - b ^ 2 = 0 := by omega
    calc
      _ = a * (a * c - b ^ 2) * t ^ 2 + L * t + a * i ^ 2 + d * i + g := by
        dsimp [quadraticValue, L]; ring
      _ = _ := by rw [hzero]; ring
  have hL0 : 0 ≤ L := by
    apply linear_slope_nonneg L g
    intro n
    have h := quadraticValue_nonneg e a b c d e' g hval (-b * n) (a * n)
      (mul_nonneg (by omega) (Int.natCast_nonneg n))
      (mul_nonneg ha.le (Int.natCast_nonneg n))
    have heq : quadraticValue a b c d e' g (-b * n) (a * n) = L * n + g := by
      simpa using hid n 0
    rwa [heq] at h
  have hL : 0 < L := by
    by_contra hn
    have hL' : L = 0 := by omega
    have heq := quadraticValue_inj e a b c d e' g hval (-b) a 0 0
      (by omega) ha.le (by norm_num) (by norm_num) (by
        have h1 := hid 1 0
        have h0 := hid 0 0
        simp only [mul_one, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), hL'] at h1 h0
        exact h1.trans h0.symm)
    omega
  let D : ℤ := a * L + d
  let t : ℤ := |D|
  have ht : 0 ≤ t := abs_nonneg _
  have htD : 0 ≤ t + D := by dsimp [t]; linarith [neg_abs_le D]
  have heq := quadraticValue_inj e a b c d e' g hval
    (-b * t + L) (a * t) (-b * (t + D)) (a * (t + D))
    (add_nonneg (mul_nonneg (by omega : 0 ≤ -b) ht) hL.le) (mul_nonneg ha.le ht)
    (mul_nonneg (by omega) htD) (mul_nonneg ha.le htD) (by
      have h1 := hid t L
      have h0 := hid (t + D) 0
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h0
      rw [h1, h0]
      dsimp [D]
      ring)
  have hD : D = 0 := by
    have hz : a * D = 0 := by nlinarith [heq.2]
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt ha)
  rw [hD, add_zero] at heq
  omega

theorem pairing_positive_coefficients (e : ℕ × ℕ ≃ ℕ) (a b c d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      a * (x : ℤ) ^ 2 + 2 * b * (x : ℤ) * (y : ℤ) + c * (y : ℤ) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + g)
    (hfew : PolynomialValues.Arithmetic.Deduction.BinaryValues.FewIfBelow) :
    1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c := by
  obtain ⟨ha, hc⟩ := quadratic_axes_pos e a b c d e' g hval
  have hdisc : a * c ≤ b ^ 2 := by
    by_contra hn
    exact definite_excluded e a b c d e' g hval hfew ha (by omega)
  have hb : 0 < b := by
    by_contra hn
    have hb0 : b ≤ 0 := by omega
    rcases lt_or_eq_of_le hb0 with hb | hb
    · have hle := negative_cross_discriminant_le e a b c d e' g hval ha hb
      exact negative_cross_rank_one_excluded e a b c d e' g hval ha hb (by omega)
    · have hp := mul_pos ha hc
      rw [hb] at hdisc
      norm_num at hdisc
      omega
  omega

noncomputable def pairingTriangle (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1)).biUnion Finset.HasAntidiagonal.antidiagonal

theorem mem_pairingTriangle (m : ℕ) (z : ℕ × ℕ) :
    z ∈ pairingTriangle m ↔ z.1 + z.2 ≤ m := by
  simp only [pairingTriangle, Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
  constructor
  · rintro ⟨n, hn, hnz⟩
    omega
  · intro hz
    exact ⟨z.1 + z.2, by omega, rfl⟩

theorem card_pairingTriangle (m : ℕ) :
    2 * (pairingTriangle m).card = (m + 1) * (m + 2) := by
  have hd : (↑(Finset.range (m + 1)) : Set ℕ).PairwiseDisjoint Finset.HasAntidiagonal.antidiagonal := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hp1 hp2
    exact hij ((Finset.HasAntidiagonal.mem_antidiagonal.mp hp1).symm.trans (Finset.HasAntidiagonal.mem_antidiagonal.mp hp2))
  rw [pairingTriangle, Finset.card_biUnion hd]
  simp only [Finset.Nat.card_antidiagonal, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hs := Finset.sum_range_id_mul_two (m + 1)
  simp only [Nat.add_sub_cancel] at hs
  nlinarith

theorem quadratic_ge_sum_sq (a b c x y : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ 2 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  have h1 := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg x)
  have h2 := mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg hx hy)
  have h3 := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg y)
  nlinarith

theorem quadratic_ge_extra_sq (a b c x y u : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hlarge : 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c)
    (hu : 0 ≤ u) (hx : u ≤ x) (hy : u ≤ y) :
    (x + y) ^ 2 + u ^ 2 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  have hx0 : 0 ≤ x := hu.trans hx
  have hy0 : 0 ≤ y := hu.trans hy
  rcases hlarge with hlarge | hlarge | hlarge
  · have h1 := mul_nonneg (sub_nonneg.mpr hlarge) (sq_nonneg x)
    have h2 := mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg hx0 hy0)
    have h3 := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg y)
    nlinarith
  · have h1 := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg x)
    have h2 := mul_nonneg (sub_nonneg.mpr hlarge) (mul_nonneg hx0 hy0)
    have h3 := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg y)
    have hxy := mul_le_mul hx hy hu hx0
    nlinarith
  · have h1 := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg x)
    have h2 := mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg hx0 hy0)
    have h3 := mul_nonneg (sub_nonneg.mpr hlarge) (sq_nonneg y)
    nlinarith

theorem positive_coefficients_eq_one (e : ℕ × ℕ ≃ ℕ) (a b c d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      a * (x : ℤ) ^ 2 + 2 * b * (x : ℤ) * (y : ℤ) + c * (y : ℤ) ^ 2 +
        d * (x : ℤ) + e' * (y : ℤ) + g)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) : a = 1 ∧ b = 1 ∧ c = 1 := by
  by_contra hn
  have hlarge : 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c := by omega
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = d.natAbs + e'.natAbs + g.natAbs := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t : ℕ, t = 1000 * (K + 1) := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = 100 * t + K + 1 := ⟨_, rfl⟩
  let R : Finset (ℕ × ℕ) := (Finset.Ico (49 * t) (50 * t)) ×ˢ (Finset.Ico (49 * t) (50 * t))
  have hK : (K : ℤ) = |d| + |e'| + |g| := by simp [hKdef]
  have hd : -(K : ℤ) ≤ d := by rw [hK]; nlinarith [neg_abs_le d, abs_nonneg e', abs_nonneg g]
  have he' : -(K : ℤ) ≤ e' := by rw [hK]; nlinarith [neg_abs_le e', abs_nonneg d, abs_nonneg g]
  have hg : -(K : ℤ) ≤ g := by rw [hK]; nlinarith [neg_abs_le g, abs_nonneg d, abs_nonneg e']
  have ht : (t : ℤ) = 1000 * ((K : ℤ) + 1) := by exact_mod_cast htdef
  have hm : (m : ℤ) = 100 * (t : ℤ) + K + 1 := by exact_mod_cast hmdef
  have hlinear (x y : ℕ) :
      -(K : ℤ) * ((x : ℤ) + y) - K ≤ d * x + e' * y + g := by
    have h1 := mul_nonneg (show 0 ≤ d + (K : ℤ) by omega) (Int.natCast_nonneg x)
    have h2 := mul_nonneg (show 0 ≤ e' + (K : ℤ) by omega) (Int.natCast_nonneg y)
    nlinarith
  have hcover (z : ℕ × ℕ) (hz : e z ≤ 5000 * t ^ 2) : z ∈ pairingTriangle m := by
    apply (mem_pairingTriangle m z).2
    have hq := quadratic_ge_sum_sq a b c (z.1 : ℤ) (z.2 : ℤ) ha hb hc
      (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hl := hlinear z.1 z.2
    have hv := hval z.1 z.2
    have hz' : (e z : ℤ) ≤ 5000 * (t : ℤ) ^ 2 := by exact_mod_cast hz
    by_contra hs
    have hs' : (m : ℤ) + 1 ≤ (z.1 : ℤ) + z.2 := by exact_mod_cast (by omega : m + 1 ≤ z.1 + z.2)
    have hs0 : 0 ≤ (z.1 : ℤ) + z.2 := by positivity
    have hprod := mul_nonneg (show 0 ≤ (z.1 : ℤ) + z.2 - (100 * (t : ℤ) + K + 2) by omega)
      (show 0 ≤ (z.1 : ℤ) + z.2 + 100 * (t : ℤ) + 2 by positivity)
    have hKt := mul_nonneg (Int.natCast_nonneg K) (Int.natCast_nonneg t)
    nlinarith only [hq, hl, hv, hz', hprod, hKt, Int.natCast_nonneg K, Int.natCast_nonneg t]
  have hexclude (z : ℕ × ℕ) (hz : z ∈ R) : ¬ e z ≤ 5000 * t ^ 2 := by
    change z ∈ (Finset.Ico (49 * t) (50 * t)) ×ˢ (Finset.Ico (49 * t) (50 * t)) at hz
    have hzp : z.1 ∈ Finset.Ico (49 * t) (50 * t) ∧
        z.2 ∈ Finset.Ico (49 * t) (50 * t) :=
      (Finset.mem_product (s := Finset.Ico (49 * t) (50 * t))
        (t := Finset.Ico (49 * t) (50 * t)) (p := z)).mp hz
    have hz := And.intro (Finset.mem_Ico.mp hzp.1) (Finset.mem_Ico.mp hzp.2)
    have hxlo : 49 * (t : ℤ) ≤ z.1 := by exact_mod_cast hz.1.1
    have hxhi : (z.1 : ℤ) < 50 * (t : ℤ) := by exact_mod_cast hz.1.2
    have hylo : 49 * (t : ℤ) ≤ z.2 := by exact_mod_cast hz.2.1
    have hyhi : (z.2 : ℤ) < 50 * (t : ℤ) := by exact_mod_cast hz.2.2
    have hq := quadratic_ge_extra_sq a b c (z.1 : ℤ) (z.2 : ℤ) (49 * (t : ℤ))
      ha hb hc hlarge (by positivity) hxlo hylo
    have hl := hlinear z.1 z.2
    have hv := hval z.1 z.2
    have hsquare : (98 * (t : ℤ)) ^ 2 ≤ ((z.1 : ℤ) + z.2) ^ 2 := by nlinarith
    have hls : -(K : ℤ) * (100 * (t : ℤ)) ≤ -(K : ℤ) * ((z.1 : ℤ) + z.2) := by
      have h := mul_nonneg (Int.natCast_nonneg K)
        (show 0 ≤ 100 * (t : ℤ) - ((z.1 : ℤ) + z.2) by omega)
      nlinarith
    intro he
    have hez : (e z : ℤ) ≤ 5000 * (t : ℤ) ^ 2 := by exact_mod_cast he
    rw [ht] at hq hsquare hls hez
    nlinarith only [hq, hl, hv, hsquare, hls, hez, sq_nonneg (K : ℤ), Int.natCast_nonneg K]
  have hsub : R ⊆ pairingTriangle m := by
    intro z hz
    apply (mem_pairingTriangle m z).2
    change z ∈ (Finset.Ico (49 * t) (50 * t)) ×ˢ (Finset.Ico (49 * t) (50 * t)) at hz
    have hzp : z.1 ∈ Finset.Ico (49 * t) (50 * t) ∧
        z.2 ∈ Finset.Ico (49 * t) (50 * t) :=
      (Finset.mem_product (s := Finset.Ico (49 * t) (50 * t))
        (t := Finset.Ico (49 * t) (50 * t)) (p := z)).mp hz
    have hz := And.intro (Finset.mem_Ico.mp hzp.1) (Finset.mem_Ico.mp hzp.2)
    rw [hmdef]
    omega
  have hR : R.card = t ^ 2 := by
    change ((Finset.Ico (49 * t) (50 * t)) ×ˢ (Finset.Ico (49 * t) (50 * t))).card = t ^ 2
    rw [Finset.card_product, Nat.card_Ico]
    have heq : 50 * t - 49 * t = t := by omega
    rw [heq]
    ring
  have hcovers := card_ge_of_cover e (5000 * t ^ 2) (pairingTriangle m \ R) (by
    intro z hz
    exact Finset.mem_sdiff.mpr ⟨hcover z hz, fun hzR => hexclude z hzR hz⟩)
  have hcards := Finset.card_sdiff_add_card_eq_card hsub
  have htriangle := card_pairingTriangle m
  rw [hR] at hcards
  have hnumeric : 2 * (5000 * t ^ 2 + 1) + 2 * t ^ 2 ≤ (m + 1) * (m + 2) := by
    nlinarith only [hcovers, hcards, htriangle]
  rw [hmdef, htdef] at hnumeric
  nlinarith only [hnumeric, Nat.zero_le K, Nat.zero_le (K ^ 2)]


theorem cantor_integer_injective (e : ℕ × ℕ ≃ ℕ) (d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      ((x : ℤ) + (y : ℤ)) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + g)
    (x y u v : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : (x + y) ^ 2 + d * x + e' * y = (u + v) ^ 2 + d * u + e' * v) :
    x = u ∧ y = v := by
  have hxy := hval x.toNat y.toNat
  have huv := hval u.toNat v.toNat
  rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy] at hxy
  rw [Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hv] at huv
  have heq : e (x.toNat, y.toNat) = e (u.toNat, v.toNat) := by omega
  have hp := e.injective heq
  have h₁ := congrArg (fun z : ℕ × ℕ => (z.1 : ℤ)) hp
  have h₂ := congrArg (fun z : ℕ × ℕ => (z.2 : ℤ)) hp
  simpa only [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy,
    Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hv] using And.intro h₁ h₂

theorem cantor_rigidity_ordered (e : ℕ × ℕ ≃ ℕ) (d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      ((x : ℤ) + (y : ℤ)) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + g)
    (hed : e' ≤ d) : g = 0 ∧ d = 3 ∧ e' = 1 := by
  let k : ℤ := e (0, 0)
  let r : ℤ := (e (0, 1) : ℤ) - k
  let h : ℤ := (e (1, 0) : ℤ) - e (0, 1)
  have hk0 : 0 ≤ k := Int.natCast_nonneg _
  have hg : g = 2 * k := by
    have h₀ := hval 0 0
    norm_num at h₀
    exact h₀.symm
  have he' : e' = 2 * r - 1 := by
    have h₁ := hval 0 1
    norm_num at h₁
    dsimp [r]
    omega
  have hd : d = e' + 2 * h := by
    have h₁ := hval 1 0
    have h₂ := hval 0 1
    norm_num at h₁ h₂
    dsimp [h]
    omega
  have hh : 1 ≤ h := by
    have hne : e (1, 0) ≠ e (0, 1) := by
      intro heq
      have hp := e.injective heq
      have hp₁ := congrArg Prod.fst hp
      norm_num at hp₁
    dsimp [h] at *
    omega
  have hh1 : h = 1 := by
    by_contra hnot
    have hh2 : 2 ≤ h := by omega
    let j : ℤ := |r| + 1
    let s : ℤ := h * j - r
    have hj : 1 ≤ j := by dsimp [j]; have := abs_nonneg r; omega
    have hjr : r < j := by dsimp [j]; have := le_abs_self r; omega
    have hjs : j ≤ s := by
      dsimp [s]
      nlinarith only [hjr,
        mul_nonneg (show 0 ≤ h - 2 by omega) (show 0 ≤ j by omega)]
    have hc := cantor_integer_injective e d e' g hval 0 (s + 1) j (s - j)
      (by omega) (by omega) (by omega) (by omega) (by
        rw [hd, he']
        dsimp [s]
        ring)
    omega
  have hr : 1 ≤ r := by
    by_contra hnot
    have hr0 : r ≤ 0 := by omega
    have hc := cantor_integer_injective e d e' g hval 0 (-r) 0 (1-r)
      (by omega) (by omega) (by omega) (by omega) (by
        rw [he']
        ring)
    omega
  have hform (x y : ℕ) : 2 * (e (x, y) : ℤ) =
      ((x : ℤ) + y) ^ 2 + (2*r - 1) * ((x : ℤ) + y) + 2*(x : ℤ) + 2*k := by
    rw [hval, hg, hd, he', hh1]
    ring
  have hk : k = 0 := by
    obtain ⟨⟨x,y⟩, hz⟩ := e.surjective 0
    have hz' := hform x y
    rw [hz] at hz'
    norm_num at hz'
    have hx : (0 : ℤ) ≤ x := Int.natCast_nonneg _
    have hy : (0 : ℤ) ≤ y := Int.natCast_nonneg _
    have hpos : 0 ≤ (2*r - 1) * ((x : ℤ) + y) := mul_nonneg (by omega) (by omega)
    nlinarith only [hz', hx, hk0, hpos, sq_nonneg ((x : ℤ) + y)]
  have hr1 : r = 1 := by
    by_contra hnot
    have hr2 : 2 ≤ r := by omega
    obtain ⟨⟨x,y⟩, ho⟩ := e.surjective 1
    have ho' := hform x y
    rw [ho, hk] at ho'
    norm_num at ho'
    have hx : (0 : ℤ) ≤ x := Int.natCast_nonneg _
    have hy : (0 : ℤ) ≤ y := Int.natCast_nonneg _
    have hs : 1 ≤ (x : ℤ) + y := by
      by_contra hnot
      have hzero : (x : ℤ) + y = 0 := by omega
      rw [hzero] at ho'
      norm_num at ho'
      omega
    have hpos : 0 ≤ (2*r - 1) * ((x : ℤ) + y - 1) :=
      mul_nonneg (by omega) (by omega)
    nlinarith only [ho', hx, hr2, hpos, sq_nonneg ((x : ℤ) + y)]
  exact ⟨by omega, by omega, by omega⟩

theorem cantor_rigidity (e : ℕ × ℕ ≃ ℕ) (d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      ((x : ℤ) + (y : ℤ)) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + g) :
    g = 0 ∧ ((d = 3 ∧ e' = 1) ∨ (d = 1 ∧ e' = 3)) := by
  rcases le_total e' d with hed | hde
  · obtain ⟨hg, hd, he'⟩ := cantor_rigidity_ordered e d e' g hval hed
    exact ⟨hg, Or.inl ⟨hd, he'⟩⟩
  · have hswap : ∀ x y : ℕ, 2 * (((Equiv.prodComm ℕ ℕ).trans e) (x, y) : ℤ) =
        ((x : ℤ) + (y : ℤ)) ^ 2 + e' * (x : ℤ) + d * (y : ℤ) + g := by
      intro x y
      change 2 * (e (y, x) : ℤ) = _
      rw [hval]
      ring
    obtain ⟨hg, he', hd⟩ := cantor_rigidity_ordered ((Equiv.prodComm ℕ ℕ).trans e)
      e' d g hswap hde
    exact ⟨hg, Or.inr ⟨hd, he'⟩⟩



open PolynomialValues.Arithmetic.Deduction.AnySector in
theorem quadrant_sector_iff (x y : ℝ) :
    (x, y) ∈ sector 0 (Real.pi / 2) ↔ 0 ≤ x ∧ 0 ≤ y := by
  constructor
  · rintro ⟨r, θ, hr, hθ0, hθπ, hxy⟩
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθπ⟩
    have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
    cases hxy
    exact ⟨mul_nonneg hr hc, mul_nonneg hr hs⟩
  · rintro ⟨hx, hy⟩
    let r := Real.sqrt (x ^ 2 + y ^ 2)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    by_cases hr0 : r = 0
    · have hx0 : x = 0 := by nlinarith
      have hy0 : y = 0 := by nlinarith
      exact ⟨0, 0, le_rfl, le_rfl, by positivity, by simp [hx0, hy0]⟩
    · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hxr : 0 ≤ x / r := div_nonneg hx hr
      have hxle : x / r ≤ 1 := by
        rw [div_le_one hrp]
        nlinarith
      refine ⟨r, Real.arccos (x / r), hr, Real.arccos_nonneg _,
        Real.arccos_le_pi_div_two.mpr hxr, ?_⟩
      apply Prod.ext
      · simp only [Real.cos_arccos (by linarith : -(1 : ℝ) ≤ x / r) hxle]
        field_simp
      · rw [Real.sin_arccos]
        have h1 : 0 ≤ 1 - (x / r) ^ 2 := by nlinarith
        have hs2 := Real.sq_sqrt h1
        have hs0 := Real.sqrt_nonneg (1 - (x / r) ^ 2)
        have hid : (r * Real.sqrt (1 - (x / r) ^ 2)) ^ 2 = y ^ 2 := by
          rw [mul_pow, hs2]
          field_simp
          nlinarith
        nlinarith [mul_nonneg hr hs0]

theorem pairing_totalDegree_two (h : PolynomialValues.Statement)
    (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ)
    (hval : ∀ x y : ℕ, MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) :
    f.totalDegree = 2 := by
  apply h.2.1 0 (Real.pi / 2) f Real.pi_div_two_pos
  have hz : ∀ z : ℤ × ℤ,
      ((z.1 : ℝ), (z.2 : ℝ)) ∈ PolynomialValues.Arithmetic.Deduction.AnySector.sector 0 (Real.pi / 2) ↔
        0 ≤ z.1 ∧ 0 ≤ z.2 := by
    intro z
    rw [quadrant_sector_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have heval : ∀ z : ℤ × ℤ, 0 ≤ z.1 → 0 ≤ z.2 →
      MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f = (e (z.1.toNat, z.2.toNat) : ℝ) := by
    intro z hx hy
    have hx' : (z.1.toNat : ℝ) = (z.1 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hx
    have hy' : (z.2.toNat : ℝ) = (z.2 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hy
    simpa only [hx', hy'] using hval z.1.toNat z.2.toNat
  refine ⟨?_, ?_, ?_⟩
  · intro z hzs
    have hzn := (hz z).mp hzs
    exact ⟨e (z.1.toNat, z.2.toNat), (heval z hzn.1 hzn.2).symm⟩
  · intro z hzs w hws heq
    have hzn := (hz z).mp hzs
    have hwn := (hz w).mp hws
    change MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f =
      MvPolynomial.eval ![(w.1 : ℝ), (w.2 : ℝ)] f at heq
    rw [heval z hzn.1 hzn.2, heval w hwn.1 hwn.2] at heq
    have hnat : e (z.1.toNat, z.2.toNat) = e (w.1.toNat, w.2.toNat) := by exact_mod_cast heq
    have hp := e.injective hnat
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    apply Prod.ext <;> omega
  · rintro _ ⟨n, rfl⟩
    refine ⟨(((e.symm n).1 : ℤ), ((e.symm n).2 : ℤ)), ?_, ?_⟩
    · exact (hz _).mpr ⟨by positivity, by positivity⟩
    · simpa using hval (e.symm n).1 (e.symm n).2

open MvPolynomial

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
theorem pairing_normal_form (f : MvPolynomial (Fin 2) ℝ) (hdeg : f.totalDegree = 2)
    (e : ℕ × ℕ ≃ ℕ)
    (hval : ∀ x y : ℕ, MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) :
    ∃ a b c d e' g : ℤ,
      (∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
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
  have hv (x y : ℕ) : (e (x, y) : ℝ) =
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



/-! ## Complete quadratic classification and archive endpoints -/

theorem pairing_values_classification (e : ℕ × ℕ ≃ ℕ) (a b c d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      a * (x : ℤ) ^ 2 + 2 * b * (x : ℤ) * (y : ℤ) + c * (y : ℤ) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + g)
    (hfew : PolynomialValues.Arithmetic.Deduction.BinaryValues.FewIfBelow) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ g = 0 ∧ ((d = 3 ∧ e' = 1) ∨ (d = 1 ∧ e' = 3)) := by
  obtain ⟨ha, hb, hc⟩ := pairing_positive_coefficients e a b c d e' g hval hfew
  obtain ⟨rfl, rfl, rfl⟩ := positive_coefficients_eq_one e a b c d e' g hval ha hb hc
  refine ⟨rfl, rfl, rfl, cantor_rigidity e d e' g ?_⟩
  intro x y
  rw [hval]
  ring

theorem polynomialValues_implies_pairingUnique (h : PolynomialValues.Statement) :
    FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique := by
  intro f e hval
  obtain ⟨a, b, c, d, e', g, hv, hp⟩ :=
    pairing_normal_form f (pairing_totalDegree_two h f e hval) e hval
  obtain ⟨ha, hb, hc, hg, hcases⟩ := pairing_values_classification e a b c d e' g hv h.1
  rcases hcases with ⟨hd, he⟩ | ⟨hd, he⟩
  · left
    rw [hp]
    norm_num [ha, hb, hc, hd, he, hg]
    simp only [map_ofNat]
    ring
  · right
    rw [hp]
    norm_num [ha, hb, hc, hd, he, hg]
    simp only [map_ofNat]
    ring

theorem polynomialValues_implies_two_integer_conjuncts (h : PolynomialValues.Statement) :
    FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique ∧
    FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NotOntoNat :=
  ⟨polynomialValues_implies_pairingUnique h, polynomialValues_implies_notOntoNat h⟩

end W10Collapse

#print axioms W10Collapse.landauFew_not_nat_subset
#print axioms W10Collapse.polynomialValues_implies_notOntoNat
#print axioms W10Collapse.atMost_subset
#print axioms W10Collapse.six_unramified_implies_discriminantMultiplicity
#print axioms W10Collapse.six_malleUpper_implies_nearlyLinear
#print axioms W10Collapse.classGroups_allCountsWith_iff_three
#print axioms W10Collapse.five_unramified_implies_discriminantMultiplicity
#print axioms W10Collapse.five_malleUpper_implies_nearlyLinear
#print axioms W10Collapse.classGroups_countsFive_iff_three
#print axioms W10Collapse.tower_mono_right
#print axioms W10Collapse.tower_shift
#print axioms W10Collapse.le_succ_mul_self_of_le
#print axioms W10Collapse.fiveExp_le_towerConst
#print axioms W10Collapse.atMost_mono
#print axioms W10Collapse.fiveExponentials_implies_sixExponentials
#print axioms W10Collapse.classGroups_statement_iff_three_leaves
#print axioms W10Collapse.card_le_of_values_le
#print axioms W10Collapse.card_ge_of_cover
#print axioms W10Collapse.halfQuadratic_eval
#print axioms W10Collapse.definite_lower_bound
#print axioms W10Collapse.definite_excluded
#print axioms W10Collapse.quadraticValue_nonneg
#print axioms W10Collapse.quadraticValue_inj
#print axioms W10Collapse.quadratic_leading_nonneg
#print axioms W10Collapse.linear_slope_nonneg
#print axioms W10Collapse.quadratic_axes_nonneg
#print axioms W10Collapse.zero_first_coefficient_excluded
#print axioms W10Collapse.quadratic_axes_pos
#print axioms W10Collapse.negative_cross_discriminant_le
#print axioms W10Collapse.negative_cross_rank_one_excluded
#print axioms W10Collapse.pairing_positive_coefficients
#print axioms W10Collapse.mem_pairingTriangle
#print axioms W10Collapse.card_pairingTriangle
#print axioms W10Collapse.quadratic_ge_sum_sq
#print axioms W10Collapse.quadratic_ge_extra_sq
#print axioms W10Collapse.positive_coefficients_eq_one
#print axioms W10Collapse.cantor_integer_injective
#print axioms W10Collapse.cantor_rigidity_ordered
#print axioms W10Collapse.cantor_rigidity
#print axioms W10Collapse.quadrant_sector_iff
#print axioms W10Collapse.pairing_totalDegree_two
#print axioms W10Collapse.quadratic_coeff_expansion
#print axioms W10Collapse.pairing_normal_form
#print axioms W10Collapse.pairing_values_classification
#print axioms W10Collapse.polynomialValues_implies_pairingUnique
#print axioms W10Collapse.polynomialValues_implies_two_integer_conjuncts
