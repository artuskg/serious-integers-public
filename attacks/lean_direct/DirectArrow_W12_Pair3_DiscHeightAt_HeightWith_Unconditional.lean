import Mathlib
import SharpMordellConjecture

/-!
# The disc-height to forms-height implication

The archive's disc-height bound implies its forms-height bound at every positive genus.
At finite places a valuation on the Laurent field bounds all coefficients of the transported
integral form. At complex embeddings the pole window gives a holomorphic disc of distinct
characters. Its fibre-counted area bounds the central value with constant π/256.

The reduction through `regularOff`, the constant estimate, and the two valuation charts
for the three-point lattice follow Wave 11 module 82. The Laurent product rule is the
one recorded in the Gate-B 26 audit. The disc mean and sheet estimate adapt the Wave 11
genus-two mass argument to arbitrary character rings. The three-point theorem proves
sufficiency for the archive's ring-side integrality test.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

set_option synthInstance.maxHeartbeats 100000

noncomputable section
open scoped LaurentSeries
open NumberField Module
open SharpMordellConjecture.Arithmetic.MilnorWood
namespace Wave12Pair3

section ScalarExtension
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
variable {A : Subalgebra F F⸨X⸩} (ι : A →ₐ[F] E⸨X⸩)

/-- Group a linear combination of disc expansions by a basis of the coefficient extension. -/
private theorem basis_expansion {x : E⸨X⸩} (hx : x ∈ Submodule.span E (Set.range ι)) :
    ∃ a : Fin (finrank F E) → A, x = ∑ i, (finBasis F E i) • ι (a i) := by
  classical
  obtain ⟨l, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  let b := finBasis F E
  refine ⟨fun i => ∑ a ∈ l.support, (b.repr (l a) i) • a, ?_⟩
  change (∑ a ∈ l.support, l a • ι a) = _
  simp only [map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [← b.sum_repr (l a)]
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def (b.repr (l a) i) a, map_mul, ι.commutes,
    HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  ext j
  simp only [HahnSeries.coeff_smul, Algebra.smul_def, Algebra.algebraMap_self_apply,
    HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
  change _ = b i * _
  ring

/-- A nonzero scalar linear combination has the order of a function defined over the base field. -/
theorem disc_span_order_realized {g : ℕ} {v : AbsoluteValue E ℝ} {μ : E}
    (hd : IsDisc g v ι μ) {x : E⸨X⸩} (hx : x ∈ Submodule.span E (Set.range ι)) (hx0 : x ≠ 0) :
    ∃ a : A, a.val.order = x.order := by
  classical
  obtain ⟨a, ha⟩ := basis_expansion ι hx
  let b := finBasis F E
  let s := Finset.univ.filter fun i => a i ≠ 0
  have hn : s.Nonempty := by
    by_contra he
    have hz (i) : a i = 0 := by
      by_contra hh
      exact he ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩⟩
    exact hx0 (by simp [ha,hz])
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun j => (a j).1.order) hn
  let n := (a i).1.order
  have hc (j) : (ι (a j)).coeff n = μ ^ n * algebraMap F E ((a j).1.coeff n) := by
    by_cases hz : a j = 0
    · simp [hz]
    have hj := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    rcases eq_or_lt_of_le hj with h | h
    · change n = (a j).1.order at h
      rw [h, ← (hd.2.1 (a j)).1, ← HahnSeries.leadingCoeff_eq, (hd.2.1 (a j)).2,
        (hd.2.1 (a j)).1, ← HahnSeries.leadingCoeff_eq]
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (h.trans_eq (hd.2.1 (a j)).1.symm),
        HahnSeries.coeff_eq_zero_of_lt_order h, map_zero, mul_zero]
  have hnz : x.coeff n ≠ 0 := by
    intro hzero
    rw [ha, HahnSeries.coeff_sum] at hzero
    simp only [HahnSeries.coeff_smul, smul_eq_mul, hc] at hzero
    have hsum : μ ^ n * (∑ j, ((a j).1.coeff n) • b j) = 0 := by
      rw [Finset.mul_sum]
      convert hzero using 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Algebra.smul_def]
      ring
    have hdep := (mul_eq_zero.mp hsum).resolve_left (zpow_ne_zero _ hd.1)
    have he := congrArg (fun z => b.repr z i) hdep
    rw [b.repr_sum_self] at he
    have : (a i).1 = 0 := HahnSeries.coeff_order_eq_zero.mp (by simpa [n] using he)
    exact (Finset.mem_filter.mp hi).2 (Subtype.ext this)
  refine ⟨a i, le_antisymm ((HahnSeries.le_order_iff_forall hx0).mpr ?_)
    (HahnSeries.order_le_of_coeff_ne_zero hnz)⟩
  intro k hk
  rw [ha,HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [HahnSeries.coeff_smul]
  by_cases hz : a j = 0
  · simp [hz]
  have hj := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
  rw [HahnSeries.coeff_eq_zero_of_lt_order ((hk.trans_le hj).trans_eq (hd.2.1 (a j)).1.symm),smul_zero]

/-- Passing to the scalar span of a disc preserves pointedness. -/
theorem disc_span_order_le {g : ℕ} {v : AbsoluteValue E ℝ} {μ : E}
    (hA : ∀ a ∈ A, a.order ≤ 0) (hd : IsDisc g v ι μ) :
    ∀ x ∈ Submodule.span E (Set.range ι), x.order ≤ 0 := by
  intro x hx
  by_cases hz : x = 0
  · simp [hz]
  obtain ⟨a,ha⟩ := disc_span_order_realized ι hd hx hz
  exact ha ▸ hA _ a.property
end ScalarExtension

section PoleWindow
variable {E : Type} [Field E] (C : Subalgebra E E⸨X⸩)

/-- Cancellation of successive leading coefficients in a pointed Laurent algebra. -/
private theorem span_by_poles (hp : ∀ x : C, x.1.order ≤ 0) (W : Submodule E C)
    (hw : ∀ x : C, x ≠ 0 → ∃ y ∈ W, (y : E⸨X⸩) ≠ 0 ∧ y.1.order = x.1.order) :
    W = ⊤ := by
  apply top_unique
  intro x _
  generalize hk : (-x.1.order).toNat = k
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases hz : x = 0
    · simp [hz]
    obtain ⟨y, hy, hy0, he⟩ := hw x hz
    let c := x.1.leadingCoeff / y.1.leadingCoeff
    let z : C := x - algebraMap E C c * y
    have hzc : (z : E⸨X⸩) = x.1 - algebraMap E E⸨X⸩ c * y.1 := rfl
    have hc : z ∈ W := by
      by_cases zero : z = 0
      · simp [zero]
      have hz0 : (z : E⸨X⸩) ≠ 0 := fun h => zero (Subtype.ext h)
      have ht : x.1.order + 1 ≤ z.1.order := by
        apply (HahnSeries.le_order_iff_forall hz0).mpr
        intro i hi
        rw [hzc, HahnSeries.coeff_sub, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
        rcases lt_or_eq_of_le (show i ≤ x.1.order by omega) with hl | rfl
        · rw [HahnSeries.coeff_eq_zero_of_lt_order hl,
            HahnSeries.coeff_eq_zero_of_lt_order (hl.trans_eq he.symm), mul_zero, sub_self]
        · rw [← HahnSeries.leadingCoeff_eq, ← he, ← HahnSeries.leadingCoeff_eq,
            div_mul_cancel₀ _ (HahnSeries.leadingCoeff_ne_zero.mpr hy0), sub_self]
      exact ih _ (by have := hp z; omega) (x := z) trivial rfl
    have hsum := W.add_mem hc (W.smul_mem c hy)
    simpa [z, Algebra.smul_def] using hsum

/-- The initial window gives a representative at every pole order from its left endpoint on. -/
private theorem all_large_poles {N : ℕ} (hN : 0 < N) (T : Subalgebra E C)
    (h : ∀ k ∈ Set.Icc N (2*N), ∃ a : T, (a.1 : E⸨X⸩).order = -(k : ℤ)) :
    ∀ k ≥ N, ∃ a : T, (a.1 : E⸨X⸩).order = -(k : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases h₂ : k ≤ 2*N
    · exact h k ⟨hk, h₂⟩
    obtain ⟨x, hx⟩ := h N ⟨le_rfl, by omega⟩
    obtain ⟨y, hy⟩ := ih (k-N) (by omega) (by omega)
    have x0 : (x.1 : E⸨X⸩) ≠ 0 := by intro hz; rw [hz, HahnSeries.order_zero] at hx; omega
    have y0 : (y.1 : E⸨X⸩) ≠ 0 := by intro hz; rw [hz, HahnSeries.order_zero] at hy; omega
    refine ⟨x*y, ?_⟩
    change (x.1.1 * y.1.1).order = _
    rw [HahnSeries.order_mul x0 y0, hx, hy, Nat.cast_sub hk]
    ring

/-- Only the pole orders below the window are needed as additional vector space generators. -/
private theorem finite_complement (hp : ∀ x : C, x.1.order ≤ 0) {N : ℕ}
    (T : Subalgebra E C)
    (hbig : ∀ k ≥ N, ∃ a : T, (a.1 : E⸨X⸩).order = -(k : ℤ)) :
    ∃ s : Finset C, T.toSubmodule ⊔ Submodule.span E (s : Set C) = ⊤ := by
  classical
  let P (i : Fin N) (y : C) := y ≠ 0 ∧ y.1.order = -(i : ℤ)
  let rep (i : Fin N) : C := if h : ∃ y, P i y then h.choose else 0
  let s := Finset.univ.image rep
  refine ⟨s, span_by_poles C hp _ ?_⟩
  intro x hx
  let k := (-x.1.order).toNat
  have he : -(k : ℤ) = x.1.order := by dsimp [k]; have := hp x; omega
  by_cases hl : k < N
  · let i : Fin N := ⟨k, hl⟩
    have hex : ∃ y, P i y := ⟨x, hx, he.symm⟩
    have hy : P i (rep i) := by simpa only [rep, dite_eq_left hex] using hex.choose_spec
    exact ⟨rep i, Submodule.mem_sup_right (Submodule.subset_span (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ _, rfl⟩)), fun hz => hy.1 (Subtype.ext hz), hy.2.trans he⟩
  · obtain ⟨y, hy⟩ := hbig k (by omega)
    by_cases h0 : k = 0
    · have h1 : (1 : C).1.order = 0 := HahnSeries.order_one
      exact ⟨1, Submodule.mem_sup_left T.one_mem, one_ne_zero, by rw [h0] at he; simpa using h1.trans (by simpa using he)⟩
    · exact ⟨y.1, Submodule.mem_sup_left y.2,
        fun hz => by rw [hz, HahnSeries.order_zero] at hy; omega, hy.trans he⟩

/-- The scalar span is integral over the window subalgebra. Each element also has a nonzero
denominator there. The denominator follows from the finite-dimensional quotient and a pole. -/
private theorem integral_and_denominator (hp : ∀ x : C, x.1.order ≤ 0) {N : ℕ} (hN : 0 < N)
    (T : Subalgebra E C)
    (h : ∀ k ∈ Set.Icc N (2*N), ∃ a : T, (a.1 : E⸨X⸩).order = -(k : ℤ))
    (x : C) : IsIntegral T x ∧ ∃ d : T, d ≠ 0 ∧ d.1*x ∈ T := by
  classical
  obtain ⟨s, hs⟩ := finite_complement C hp T (all_large_poles C hN T h)
  let V := Submodule.span E (s : Set C)
  let W := Submodule.span T ((insert (1 : C) s : Finset C) : Set C)
  have hbase : T.toSubmodule ≤ W.restrictScalars E := by
    intro a ha
    have h1 : (1 : C) ∈ W := Submodule.subset_span (Finset.mem_insert_self _ _)
    change a ∈ W
    simpa only [Algebra.smul_def, Subalgebra.algebraMap_def, Algebra.algebraMap_self_apply, mul_one] using W.smul_mem (⟨a, ha⟩ : T) h1
  have hv : V ≤ W.restrictScalars E :=
    Submodule.span_le.mpr fun _ hz => Submodule.subset_span (Finset.mem_insert_of_mem hz)
  have hW : W = ⊤ := top_unique fun y _ =>
    (sup_le hbase hv) (x := y) (hs ▸ Submodule.mem_top)
  have : Module.Finite T C := ⟨⟨_, hW⟩⟩
  refine ⟨IsIntegral.of_finite T x, ?_⟩
  let q := T.toSubmodule.mkQ
  have : Module.Finite E V := Module.Finite.span_finset E s
  have hsur : Function.Surjective (q.comp V.subtype) := by
    intro z
    obtain ⟨y, rfl⟩ := T.toSubmodule.mkQ_surjective z
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hs.ge (Submodule.mem_top (x := y)))
    refine ⟨⟨b, hb⟩, ?_⟩
    simpa [q] using ha
  have : Module.Finite E (C ⧸ T.toSubmodule) := Module.Finite.of_surjective _ hsur
  let L : T →ₗ[E] C ⧸ T.toSubmodule := q.comp ((LinearMap.mul E C x).comp T.val.toLinearMap)
  by_contra! H
  have hinj : Function.Injective L := by
    intro a b he
    by_contra hne
    apply H (a - b) (sub_ne_zero.mpr hne)
    have h0 : L (a-b) = 0 := by
      apply add_right_cancel (b := L b)
      rw [zero_add, ← L.map_add]
      have hab : a - b + b = a := by
        apply Subtype.ext
        apply Subtype.ext
        exact sub_add_cancel a.1.1 b.1.1
      exact (congrArg L hab).trans he
    have hmem := (Submodule.Quotient.mk_eq_zero T.toSubmodule).mp
      (show q (x * ((a-b : T) : C)) = 0 from h0)
    rwa [mul_comm] at hmem
  have : FiniteDimensional E T := FiniteDimensional.of_injective (K := E)
    (V := T) (V₂ := C ⧸ T.toSubmodule) L hinj
  obtain ⟨t, ht⟩ := h N ⟨le_rfl, by omega⟩
  have tn : (t.1 : E⸨X⸩) ≠ 0 := by intro tz; rw [tz, HahnSeries.order_zero] at ht; omega
  have tin : t ≠ 0 := fun hz => tn (hz ▸ rfl)
  have inj : Function.Injective (LinearMap.mul E T t) := fun _ _ he => mul_left_cancel₀ tin he
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective (K := E) (f := LinearMap.mul E T t)).mp inj (1 : T)
  have prod : t.1.1 * u.1.1 = 1 := congrArg (fun z : T => z.1.1) hu
  have un : u.1.1 ≠ 0 := by intro hz; simp [hz] at prod
  have ord := HahnSeries.order_mul tn un
  rw [prod, HahnSeries.order_one, ht] at ord
  have := hp u.1
  omega
end PoleWindow

section Normalization
variable {E : Type} [Field E]

/-- Localizing at the nonzero integral monomials allows a scalar denominator and a finite pole. -/
private def monomials (O : ValuationSubring E) : Submonoid (PowerSeries O) where
  carrier := {p | ∃ (i : ℕ) (c : O), c ≠ 0 ∧ p = PowerSeries.monomial i c}
  one_mem' := ⟨0, 1, one_ne_zero, by simp [PowerSeries.monomial_zero_eq_C_apply]⟩
  mul_mem' := by
    rintro _ _ ⟨i, c, hc, rfl⟩ ⟨j, d, hd, rfl⟩
    exact ⟨i+j, c*d, mul_ne_zero hc hd, PowerSeries.monomial_mul_monomial _ _ _ _⟩

/-- A normal subalgebra containing all coefficientwise integral Laurent series, in which
every element has bounded coefficients. This construction works over the uncompleted DVR. -/
private theorem normal_bounded_algebra (v : AbsoluteValue E ℝ) (O : ValuationSubring E)
    [IsPrincipalIdealRing O] (hv : ∀ c, c ∈ O ↔ v c ≤ 1) :
    ∃ B : Subalgebra E E⸨X⸩, IsIntegrallyClosed B ∧
      (∀ f : E⸨X⸩, (∀ n, v (f.coeff n) ≤ 1) → f ∈ B) ∧
      ∀ f ∈ B, BddAbove (Set.range fun n : ℤ => v (f.coeff n)) := by
  classical
  let S := PowerSeries O
  let M := monomials O
  let φ : S →+* E⸨X⸩ := (HahnSeries.ofPowerSeries ℤ E).comp (PowerSeries.map O.subtype)
  have inj : Function.Injective φ := (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := E)).comp
    (PowerSeries.map_injective O.subtype Subtype.val_injective)
  have hM : M ≤ nonZeroDivisors S := by
    rintro _ ⟨k, c, hc, rfl⟩
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro h0
    exact hc (by simpa using congrArg (PowerSeries.coeff k) h0)
  have units (s : M) : IsUnit (φ s.1) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ inj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp (hM s.2)))
  let ψ : Localization M →+* E⸨X⸩ := IsLocalization.lift units
  have injψ : Function.Injective ψ := (IsLocalization.lift_injective_iff units).mpr fun _ _ =>
    (IsLocalization.injective (Localization M) hM).eq_iff.trans inj.eq_iff.symm
  have mon (i : ℕ) (c : O) :
      φ (PowerSeries.monomial i c) = HahnSeries.single (i : ℤ) (c : E) := by
    ext j
    change ((HahnSeries.ofPowerSeries ℤ E) ((PowerSeries.map O.subtype) _)).coeff j = _
    rw [PowerSeries.coeff_coe, HahnSeries.coeff_single]
    cases j with
    | ofNat k =>
      simp only [Int.ofNat_eq_natCast, ite_eq_right (Int.natCast_nonneg k).not_gt,
        Int.natAbs_natCast, PowerSeries.coeff_map, PowerSeries.coeff_monomial, Int.natCast_inj]
      split_ifs <;> simp_all
    | negSucc k => simp
  have clear (z : E⸨X⸩) (p : S) (n : ℕ) (c : O) (hc : c ≠ 0)
      (he : φ p = HahnSeries.single (n : ℤ) (c : E) * z) : z ∈ ψ.range := by
    let d : M := ⟨PowerSeries.monomial n c, ⟨n, c, hc, rfl⟩⟩
    refine ⟨IsLocalization.mk' (Localization M) p d, (IsLocalization.lift_mk'_spec units p z d).mpr ?_⟩
    exact he.trans (congrArg (· * z) (mon n c).symm)
  have ofInt (f : E⸨X⸩) (hf : ∀ i, f.coeff i ∈ O) : f ∈ ψ.range := by
    let n := (-f.order).toNat
    let p : PowerSeries O := PowerSeries.mk fun k => ⟨f.coeff ((k : ℤ)-n), hf _⟩
    apply clear f p n 1 one_ne_zero
    ext j
    change ((HahnSeries.ofPowerSeries ℤ E) ((PowerSeries.map O.subtype) p)).coeff j = _
    rw [PowerSeries.coeff_coe, HahnSeries.coeff_single_mul]
    by_cases h : j < 0
    · rw [ite_eq_left h, HahnSeries.coeff_eq_zero_of_lt_order (show j - (n : ℤ) < f.order by dsimp [n]; omega), mul_zero]
    · simp only [ite_eq_right h, PowerSeries.coeff_map, p, PowerSeries.coeff_mk, OneMemClass.coe_one, one_mul]
      change f.coeff ((j.natAbs : ℤ) - n) = _
      rw [Int.natAbs_of_nonneg (by omega : 0 ≤ j)]
  have constants (a : E) : algebraMap E E⸨X⸩ a ∈ ψ.range := by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    rcases O.mem_or_inv_mem a with h | h
    · apply ofInt
      intro i
      rw [HahnSeries.coeff_single]
      split_ifs <;> simp_all
    · by_cases hz : a = 0
      · simp [hz]
      apply clear _ 1 0 ⟨a⁻¹, h⟩ (fun e => inv_ne_zero hz (congrArg Subtype.val e))
      simp [HahnSeries.single_mul_single, hz]
  let B : Subalgebra E E⸨X⸩ := {ψ.range with algebraMap_mem' := constants}
  have : IsIntegrallyClosed (Localization M) :=
    isIntegrallyClosed_of_isLocalization _ M hM
  have norm : IsIntegrallyClosed B := IsIntegrallyClosed.of_equiv
    (RingEquiv.ofBijective ψ.rangeRestrict ⟨fun _ _ he => injψ (congrArg Subtype.val he), ψ.rangeRestrict_surjective⟩)
  refine ⟨B, norm, fun f hf => ofInt f fun n => (hv _).mpr (hf n), ?_⟩
  rintro z ⟨u, rfl⟩
  obtain ⟨⟨p, d⟩, hu⟩ := IsLocalization.surj M u
  obtain ⟨n, c, hc, hdc⟩ := d.2
  have he := congrArg ψ hu
  change ψ (u * _) = ψ _ at he
  rw [map_mul, IsLocalization.lift_eq units, IsLocalization.lift_eq units, hdc, mon] at he
  have hc' : (c : E) ≠ 0 := fun h => hc (Subtype.ext h)
  refine ⟨1 / v c, ?_⟩
  rintro _ ⟨j, rfl⟩
  apply (le_div_iff₀ (v.pos hc')).mpr
  rw [← map_mul]
  have hj := congrArg (fun f : E⸨X⸩ => f.coeff (j + n)) he
  rw [HahnSeries.coeff_mul_single, add_sub_cancel_right] at hj
  rw [hj]
  apply (hv _).mp
  change ((HahnSeries.ofPowerSeries ℤ E) ((PowerSeries.map O.subtype) p)).coeff _ ∈ O
  rw [PowerSeries.coeff_coe]
  split
  · exact O.zero_mem
  · rw [PowerSeries.coeff_map]
    exact (PowerSeries.coeff _ p).property

/-- The absolute value of a finite place cuts out the underlying (uncompleted) DVR. -/
private theorem finite_normal_bounded [NumberField E] (v : FinitePlace E) :
    ∃ B : Subalgebra E E⸨X⸩, IsIntegrallyClosed B ∧
      (∀ f : E⸨X⸩, (∀ n, v (f.coeff n) ≤ 1) → f ∈ B) ∧
      ∀ f ∈ B, BddAbove (Set.range fun n : ℤ => v (f.coeff n)) := by
  let p := v.maximalIdeal
  let O := (p.valuation E).valuationSubring
  have : IsPrincipalIdealRing O := inferInstanceAs (IsPrincipalIdealRing (p.valuation E).integer)
  apply normal_bounded_algebra v.1 O
  intro c
  change p.valuation E c ≤ 1 ↔ v c ≤ 1
  rw [← v.norm_embedding_eq, FinitePlace.norm_embedding']
  exact (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal p)).symm

end Normalization

section FiniteWindow
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {A : Subalgebra F F⸨X⸩}

private theorem scalar_mul_series (r : E) (f : E⸨X⸩) :
    r • f = algebraMap E E⸨X⸩ r * f := by
  ext i
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_smul, sub_zero, smul_eq_mul]

/-- The scalar span of the image of an algebra homomorphism is closed under multiplication. -/
def imageSpan (ι : A →ₐ[F] E⸨X⸩) : Subalgebra E E⸨X⸩ := by
  let V := Submodule.span E (Set.range ι)
  have hi (a : A) : ι a ∈ V := Submodule.subset_span ⟨a, rfl⟩
  have h1 : (1 : E⸨X⸩) ∈ V := map_one ι ▸ hi 1
  refine { carrier := V, add_mem' := V.add_mem, zero_mem' := V.zero_mem, one_mem' := h1,
           mul_mem' := ?_, algebraMap_mem' := ?_ }
  · intro x y hx hy
    change x*y ∈ V
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, rfl⟩ := hy
        exact map_mul ι a b ▸ hi (a*b)
      | zero => simp
      | add a b _ _ ha hb => simpa [mul_add] using V.add_mem ha hb
      | smul r f _ hf =>
        simpa only [scalar_mul_series, mul_left_comm] using V.smul_mem r hf
    | zero => simp
    | add a b _ _ ha hb => simpa [add_mul] using V.add_mem ha hb
    | smul r f _ hf =>
      simpa only [scalar_mul_series, mul_assoc] using V.smul_mem r hf
  · intro r
    change algebraMap E E⸨X⸩ r ∈ V
    simpa only [scalar_mul_series, mul_one] using V.smul_mem r h1

/-- Integrality and an actual fraction representation over a normal subalgebra imply membership. -/
private theorem mem_of_integral_fraction (B : Subalgebra E E⸨X⸩) [IsIntegrallyClosed B]
    (x : E⸨X⸩) (hx : IsIntegral B x) (d : B) (hd : (d : E⸨X⸩) ≠ 0) (hn : d.1*x ∈ B) :
    x ∈ B := by
  let K := FractionRing B
  let j : K →ₐ[B] E⸨X⸩ := IsFractionRing.liftAlgHom (g := Algebra.ofId B E⸨X⸩) Subtype.val_injective
  let y := algebraMap B K (⟨d.1*x, hn⟩ : B) / algebraMap B K d
  have hxy : j y = x := by
    change j (_ / _) = _
    rw [map_div₀, j.commutes, j.commutes]
    change d.1 * x / d.1 = x
    exact mul_div_cancel_left₀ x hd
  have hy : IsIntegral B y := (isIntegral_algHom_iff j j.injective).mp (hxy ▸ hx)
  obtain ⟨b, hb⟩ := (isIntegrallyClosed_iff K).mp ‹IsIntegrallyClosed B› hy
  have eq := congrArg j hb
  rw [j.commutes, hxy] at eq
  exact eq ▸ b.2

/-- Every element of the full scalar span in an archive finite-place disc has bounded Laurent
coefficients. The bound may depend on the element. -/
theorem finitePlace_disc_span_coeff_bdd (F E : Type) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] (g : ℕ) (hg : 0 < g) (A : Subalgebra F F⸨X⸩)
    (v : FinitePlace E) (ι : A →ₐ[F] E⸨X⸩) (μ : E)
    (hp : ∀ a ∈ A, a.order ≤ 0) (hd : IsDisc g v.1 ι μ) :
    ∀ f ∈ Submodule.span E (Set.range ι), BddAbove (Set.range fun n : ℤ => v (f.coeff n)) := by
  classical
  obtain ⟨B, hnormal, hunit, hbound⟩ := finite_normal_bounded v
  let C := imageSpan ι
  let T := B.comap C.val
  have hlarge (k : ℕ) (hk : k ∈ Set.Icc (2*g) (2*(2*g))) :
      ∃ a : T, (a.1 : E⸨X⸩).order = -(k : ℤ) := by
    obtain ⟨f, hf, horder, -, hcoeff⟩ := hd.2.2 k ⟨hk.1, by have := hk.2; omega⟩
    exact ⟨⟨⟨f, hf⟩, hunit f hcoeff⟩, horder⟩
  intro f hf
  let x : C := ⟨f, hf⟩
  obtain ⟨hi, d, hd0, hdmem⟩ := integral_and_denominator C
    (fun z => disc_span_order_le ι hp hd z.1 z.2) (by omega : 0 < 2*g) T hlarge x
  let i : T →+* B := (C.val.comp T.val).toRingHom.codRestrict B fun z => z.property
  have hbf : IsIntegral B f := IsIntegral.map_of_comp_eq i C.val.toRingHom rfl hi
  exact hbound f (mem_of_integral_fraction B f hbf (i d)
    (fun hz => hd0 (Subtype.ext (Subtype.ext hz))) hdmem)
end FiniteWindow

section ProductRule
variable {F : Type} [Field F]
private def mono (i : ℤ) : F⸨X⸩ := HahnSeries.single i 1
local notation "mon" => mono (F := F)
local notation "D" => LaurentSeries.derivative F (V := F)
private theorem mon_mul (i j : ℤ) : mon i * mon j = mon (i+j) := by simp [mono]
private theorem D_coeff (f : F⸨X⸩) (n : ℤ) : (D f).coeff n =
    ((n:F)+1)*f.coeff (n+1) := by
  simp [zsmul_eq_mul]

private theorem D_shift (i : ℤ) (f : F⸨X⸩) :
    D (mon i * f) = (i:F) • (mon (i-1)*f) + mon i * D f := by
  ext n
  simp only [D_coeff, HahnSeries.coeff_add, HahnSeries.coeff_smul, mono,
    HahnSeries.coeff_single_mul, one_mul, smul_eq_mul]
  rw [show n+1-i = n-(i-1) by omega, show n-i+1 = n-(i-1) by omega]
  push_cast
  ring

private theorem D_series (p : PowerSeries F) :
    D (p : F⸨X⸩) = (PowerSeries.derivative p : PowerSeries F) := by
  ext n
  rcases n with n|n
  · simp only [D_coeff, Int.ofNat_eq_natCast, ← Nat.cast_one (R:=ℤ),
      ← Nat.cast_add, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative]
    push_cast; ring
  · cases n with
    | zero => simp [PowerSeries.coeff_coe]
    | succ n => simp [PowerSeries.coeff_coe, show Int.negSucc (n+1)+1 < 0 by omega]

theorem derivative_mul (f g : F⸨X⸩) : D (f*g) = f*D g + g*D f := by
  have pure (p q : PowerSeries F) : D ((p : F⸨X⸩)*(q : F⸨X⸩)) =
      (p : F⸨X⸩)*D (q : F⸨X⸩)+(q : F⸨X⸩)*D (p : F⸨X⸩) := by
    rw [← PowerSeries.coe_mul, D_series, Derivation.leibniz]
    simp only [smul_eq_mul, PowerSeries.coe_add, PowerSeries.coe_mul, D_series]
  have aux (i j : ℤ) (p q : PowerSeries F) :
      D ((mon i * (p:F⸨X⸩))*(mon j*(q:F⸨X⸩))) =
        (mon i * (p:F⸨X⸩))*D (mon j*(q:F⸨X⸩))+(mon j*(q:F⸨X⸩))*D (mon i * (p:F⸨X⸩)) := by
    rw [mul_mul_mul_comm,mon_mul,D_shift,D_shift,D_shift,pure]
    have H (q : F) (v : F⸨X⸩) : q • v = HahnSeries.C q * v := by
      ext n; simp only [HahnSeries.C_apply, HahnSeries.coeff_single_mul, HahnSeries.coeff_smul,
        sub_zero, smul_eq_mul]
    simp only [H,Int.cast_add,map_add]
    have h1 : (mon i : F⸨X⸩)*mon (j-1) = mon (i+j-1) := by rw [mon_mul]; congr 1; omega
    have h2 : (mon j : F⸨X⸩)*mon (i-1) = mon (i+j-1) := by rw [mon_mul]; congr 1; omega
    linear_combination -(HahnSeries.C (j:F))*(p:F⸨X⸩)*(q:F⸨X⸩)*h1 -
      (HahnSeries.C (i:F))*(p:F⸨X⸩)*(q:F⸨X⸩)*h2 -
      ((p:F⸨X⸩)*D (q:F⸨X⸩)+(q:F⸨X⸩)*D (p:F⸨X⸩))*(mon_mul (F := F) i j)
  simpa only [mono,LaurentSeries.single_order_mul_powerSeriesPart] using
    aux f.order g.order f.powerSeriesPart g.powerSeriesPart
end ProductRule

section GaussBound
open scoped NNReal
variable {E : Type} [Field E]
local notation "K" => E⸨X⸩
local notation "D" => LaurentSeries.derivative E (V := E)
local notation "L" => algebraMap E E⸨X⸩

private theorem scaled_coeff (r : E) (z : K) (i : ℤ) : (L r*z).coeff i = r*z.coeff i := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
  rfl

private def formalD : Derivation ℤ K K where
  toFun := D
  map_add' := (D).map_add
  map_smul' n f := by
    rw [Algebra.smul_def]
    change D (algebraMap ℤ K n * f) = n • D f
    rw [show algebraMap ℤ K n = (n : K) from map_intCast _ n]
    have hn : (n : K) = HahnSeries.single 0 (n : E) :=
      (map_intCast (HahnSeries.C : E →+* K) n).symm
    have hz : D (n : K) = 0 := by rw [hn]; simp [LaurentSeries.derivative]
    rw [derivative_mul, hz, mul_zero, add_zero, zsmul_eq_mul]
  map_one_eq_zero' := by
    have h := derivative_mul (1 : K) (1 : K)
    simp only [one_mul] at h
    linear_combination -h
  leibniz' := derivative_mul
private def integralSeries (O : Subring E) : Subring E⸨X⸩ where
  carrier := {f | ∀ n, f.coeff n ∈ O}
  zero_mem' n := by simp
  one_mem' n := by rw [HahnSeries.coeff_one]; split_ifs <;> simp
  neg_mem' h n := by rw [HahnSeries.coeff_neg]; exact O.neg_mem (h n)
  add_mem' h j n := O.add_mem (h n) (j n)
  mul_mem' h j n := by rw [HahnSeries.coeff_mul]; exact O.sum_mem fun t _ => O.mul_mem (h t.1) (j t.2)

private theorem constant_integral (O : Subring E) (c : E) (hc : c ∈ O) : L c ∈ integralSeries O := by
  intro n
  rw [LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single]
  split_ifs <;> simp_all

variable [NumberField E]

private def coefficientVal (v : FinitePlace E) : Valuation E ℝ≥0 where
  toFun q := ⟨v q,v.1.nonneg q⟩
  map_zero' := NNReal.eq (map_zero v.1)
  map_one' := NNReal.eq (map_one v.1)
  map_mul' a b := NNReal.eq (map_mul v.1 a b)
  map_add_le_max' a b := v.add_le a b

/-- The ring homomorphism obtained by mapping every Laurent coefficient. -/
def seriesMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    HahnSeries ℤ R →+* HahnSeries ℤ S where
  toFun a := a.map f
  map_zero' := HahnSeries.map_zero f.toMonoidWithZeroHom.toZeroHom
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

private theorem dominate_reduction {k₀ k₁ : Type} [Field k₀] [Field k₁] (R : Subring k₀) (r : R →+* k₁) :
    ∃ B : ValuationSubring k₀, R ≤ B.toSubring ∧ ∀ z : R, B.valuation z.val = 1 ↔ r z ≠ 0 := by
  let P := RingHom.ker r
  have : P.IsPrime := RingHom.ker_isPrime r
  let M := LocalSubring.ofPrime R P
  obtain ⟨B,hB⟩ := M.exists_le_valuationSubring
  let i := Subring.inclusion hB.1
  have : IsLocalHom i := hB.2
  refine ⟨B,(LocalSubring.le_ofPrime R P).trans hB.1,fun z => ?_⟩
  have h := B.valuation_eq_one_iff (i (algebraMap R M.toSubring z))
  exact h.symm.trans ((isUnit_map_iff i _).trans (IsLocalization.AtPrime.isUnit_to_map_iff _ P _))

private abbrev localSeries (v : FinitePlace E) :=
  integralSeries (coefficientVal v).valuationSubring.toSubring

private theorem coefficient_valuation (v : FinitePlace E) :
    ∃ B : ValuationSubring E⸨X⸩,
      (∀ q, L q ∈ B ↔ v q ≤ 1) ∧ localSeries v ≤ B.toSubring ∧
      ∀ z : localSeries v, B.valuation z.val = 1 ↔ ∃ i, v (z.val.coeff i) = 1 := by
  let V := (coefficientVal v).valuationSubring
  let R := localSeries v
  let incl := seriesMap V.subtype
  have inj : Function.Injective incl := by
    intro a b e
    apply HahnSeries.ext; funext i; apply Subtype.ext
    exact congrArg (fun f : E⸨X⸩ => f.coeff i) e
  let liftF (z : R) : HahnSeries ℤ V :=
    ⟨fun i => ⟨z.val.coeff i,z.property i⟩,z.val.isPWO_support.mono (fun n hn he => hn (Subtype.ext he))⟩
  have left (z : R) : incl (liftF z) = z.val := rfl
  let j : R →+* HahnSeries ℤ V := {
    toFun := liftF
    map_zero' := inj ((left 0).trans (map_zero incl).symm)
    map_one' := inj ((left 1).trans (map_one incl).symm)
    map_add' a b := inj (by rw [map_add,left,left,left]; rfl)
    map_mul' a b := inj (by rw [map_mul,left,left,left]; rfl) }
  let r := (seriesMap (IsLocalRing.residue V)).comp j
  obtain ⟨B,hB,unit⟩ := dominate_reduction R r
  have units (z : R) : B.valuation z.val = 1 ↔ ∃ i, v (z.val.coeff i) = 1 := by
    rw [unit]
    have coef (i : ℤ) : (r z).coeff i ≠ 0 ↔ v (z.val.coeff i)=1 := by
      change IsLocalRing.residue V ((liftF z).coeff i) ≠ 0 ↔ _
      rw [IsLocalRing.residue_ne_zero_iff_isUnit,V.valuation_eq_one_iff,
        ← (coefficientVal v).isEquiv_valuation_valuationSubring.eq_one_iff_eq_one]
      exact NNReal.coe_inj.symm
    constructor
    · intro h; by_contra! n
      apply h; ext i; exact not_ne_iff.mp (fun hi => n i ((coef i).mp hi))
    · rintro ⟨i,hi⟩ he
      have := (coef i).mpr hi; simp [he] at this
  have constIn (q : E) (hq : v q ≤ 1) : L q ∈ R := by
    intro n
    change v ((L q).coeff n) ≤ 1
    by_cases hn : n=0
    · subst n; simpa only [LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single_same] using hq
    · rw [show (L q).coeff n=0 by simp only [LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single,ite_eq_right hn],map_zero]; norm_num
  refine ⟨B,fun q => ⟨?_,fun h => hB (constIn q h)⟩,hB,units⟩
  intro hq
  by_contra! H
  have ne : q ≠ 0 := by rintro rfl; rw [map_zero] at H; linarith
  have hi : v q⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ H
  let z : R := ⟨L q⁻¹,constIn _ hi.le⟩
  have hu : B.valuation z.val = 1 := by
    apply (B.valuation_eq_one_iff ⟨z.val,hB z.property⟩).mp
    exact IsUnit.of_mul_eq_one ⟨L q,hq⟩ (Subtype.ext (show L q⁻¹*L q=1 by rw [←map_mul,inv_mul_cancel₀ ne,map_one]))
  obtain ⟨i,he⟩ := (units z).mp hu
  change v ((L q⁻¹).coeff i)=1 at he
  by_cases e : i=0
  · subst i; rw [LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single_same] at he; exact hi.ne he
  · rw [LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single,ite_eq_right e,map_zero] at he; exact zero_ne_one he

private theorem bounded_coeff_max (v : FinitePlace E) {f : K}
    (hf : BddAbove (Set.range fun j : ℤ => v (f.coeff j))) (hn : f ≠ 0) :
    ∃ i, f.coeff i ≠ 0 ∧ ∀ j, v (f.coeff j) ≤ v (f.coeff i) := by
  let p : ℝ := (v.maximalIdeal.asIdeal.absNorm:ℝ)
  have hp : 1 < p := by dsimp [p]; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have discrete (q : E) (hq : q ≠ 0) : ∃ n : ℤ, v q = p^n := by
    rw [←FinitePlace.norm_embedding_eq,FinitePlace.norm_embedding',
      WithZeroMulInt.toNNReal_neg_apply _ ((v.maximalIdeal.valuation E).ne_zero_iff.mpr hq),NNReal.coe_zpow]
    exact ⟨_,rfl⟩
  let P := fun n : ℤ => ∃ i, v (f.coeff i) = p^n
  have nz : f.coeff f.order ≠ 0 := by rwa [←HahnSeries.leadingCoeff_eq,HahnSeries.leadingCoeff_ne_zero]
  obtain ⟨n,he⟩ := discrete _ nz
  obtain ⟨b, hb⟩ := hf
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt b hp
  obtain ⟨k,⟨i,hi⟩,maximal⟩ := Int.exists_greatest_of_bdd (P:=P)
    ⟨t, fun k ⟨j,hj⟩ => (zpow_le_zpow_iff_right₀ hp).mp (by rw [←hj, zpow_natCast]; exact (hb ⟨j,rfl⟩).trans ht.le)⟩ ⟨n,_,he⟩
  refine ⟨i,fun hz => ?_,fun j => ?_⟩
  · rw [hz,map_zero] at hi; exact (zpow_ne_zero _ (zero_lt_one.trans hp).ne') hi.symm
  · by_cases hz : f.coeff j=0
    · rw [hz,map_zero]; exact v.1.nonneg _
    obtain ⟨l,hl⟩ := discrete _ hz
    rw [hl,hi]
    exact zpow_le_zpow_right₀ hp.le (maximal l ⟨j,hl⟩)
private theorem bounded_derivative (v : FinitePlace E) {f : E⸨X⸩} (h : f ∈ localSeries v) :
    D f ∈ localSeries v := by
  let V := (coefficientVal v).valuationSubring
  intro n
  rw [D_coeff]
  exact V.toSubring.mul_mem (V.toSubring.add_mem (intCast_mem _ _) V.one_mem) (h _)

private def boundedSeries (v : FinitePlace E) : Subalgebra E K where
  carrier := {z | BddAbove (Set.range fun i : ℤ => v (z.coeff i))}
  zero_mem' := ⟨0, by rintro _ ⟨j,rfl⟩; simp⟩
  one_mem' := ⟨1, by rintro _ ⟨j,rfl⟩; change v ((1 : K).coeff j) ≤ 1; rw [HahnSeries.coeff_one]; split_ifs <;> simp⟩
  algebraMap_mem' c := ⟨v c, by
    rintro _ ⟨j,rfl⟩
    change v ((L c).coeff j) ≤ v c
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> simp⟩
  add_mem' := by
    rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨max p q, by rintro _ ⟨j,rfl⟩; exact (v.add_le _ _).trans (max_le_max (hp ⟨j,rfl⟩) (hq ⟨j,rfl⟩))⟩
  mul_mem' := by
    rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    have p0 : 0 ≤ p := (v.1.nonneg _).trans (hp ⟨0,rfl⟩)
    have q0 : 0 ≤ q := (v.1.nonneg _).trans (hq ⟨0,rfl⟩)
    refine ⟨p*q, ?_⟩
    rintro _ ⟨j,rfl⟩
    change v ((a*b).coeff j) ≤ p*q
    rw [HahnSeries.coeff_mul]
    classical
    have boundSum (s : Finset (ℤ × ℤ)) :
        v (∑ i ∈ s, a.coeff i.1 * b.coeff i.2) ≤ p*q := by
      induction s using Finset.induction_on with
      | empty => simpa using mul_nonneg p0 q0
      | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        apply (v.add_le _ _).trans (max_le _ ih)
        rw [map_mul]
        exact mul_le_mul (hp ⟨i.1,rfl⟩) (hq ⟨i.2,rfl⟩) (v.1.nonneg _) p0
    exact boundSum _

private theorem bounded_D (v : FinitePlace E) {f : K} (hf : f ∈ boundedSeries v) :
    D f ∈ boundedSeries v := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨p, ?_⟩
  rintro _ ⟨j,rfl⟩
  change v ((D f).coeff j) ≤ p
  rw [D_coeff, map_mul]
  have h : v ((j:E)+1) ≤ 1 := by
    rw [← Int.cast_one, ← Int.cast_add]
    exact (show IsNonarchimedean v.1 from v.add_le).apply_intCast_le_one
      (map_zero_le v.1 1) (map_one v.1) (map_neg_eq_map v.1)
  exact (mul_le_of_le_one_left (v.1.nonneg _) h).trans (hp ⟨j+1,rfl⟩)

private theorem bounded_form (v : FinitePlace E) (A : Subalgebra E K) (m : ℕ) {η : K}
    (hA : A ≤ boundedSeries v) (h : IsPluriform m A η) : η ∈ boundedSeries v := by
  apply Submodule.span_induction (p := fun z _ => z ∈ boundedSeries v) _ _ _ _ h.2
  · rintro _ ⟨f,rfl⟩
    exact (boundedSeries v).prod_mem fun i _ => bounded_D v (hA (f i).property)
  · exact (boundedSeries v).zero_mem
  · exact fun _ _ _ _ i j => (boundedSeries v).add_mem i j
  · exact fun r _ _ i => (boundedSeries v).mul_mem (hA r.property) i

private theorem integral_coeff_le (v : FinitePlace E) (A : Subalgebra E K)
    (hA : A ≤ boundedSeries v) (m : ℕ) {η : K} (hη : η ∈ boundedSeries v)
    (H : IsIntegralForm m A η v.1) : ∀ i, v (η.coeff i) ≤ 1 := by
  let R := localSeries v
  obtain ⟨B,hc,inc,units⟩ := coefficient_valuation v
  let val := B.valuation
  have gauss (z : K) (hz : z∈boundedSeries v) (nz : z≠0) : ∃ i, z.coeff i≠0 ∧ val z=val (L (z.coeff i)) ∧
      ∀ j, v (z.coeff j)≤v (z.coeff i) := by
    obtain ⟨i,hi,bd⟩ := bounded_coeff_max v hz nz
    let r := (z.coeff i)⁻¹
    have hr : L r*z ∈ R := by
      intro j
      change v ((L r*z).coeff j) ≤ 1
      rw [scaled_coeff,map_mul,show v r = (v (z.coeff i))⁻¹ from map_inv₀ v.1 _,
        inv_mul_le_iff₀ (show 0 < v (z.coeff i) from v.1.pos hi),mul_one]
      exact bd j
    have unit := (units ⟨L r*z,hr⟩).mpr ⟨i,by
      change v ((L r*z).coeff i)=1
      rw [scaled_coeff,inv_mul_cancel₀ hi,map_one]⟩
    change val (L (z.coeff i)⁻¹*z)=1 at unit
    rw [map_mul,map_inv₀,map_inv₀,inv_mul_eq_one₀ ((val.ne_zero_iff).mpr ((map_ne_zero L).mpr hi))] at unit
    exact ⟨i,hi,unit.symm,bd⟩
  have dz (z : K) (hz : z∈R) : val (D z) ≤ val z := by
    by_cases h0 : z=0
    · subst z; change val (formalD (E:=E) 0) ≤ _; simp
    obtain ⟨i,hi,bd⟩ := bounded_coeff_max v ⟨1, by rintro _ ⟨i,rfl⟩; exact hz i⟩ h0
    let r := (z.coeff i)⁻¹
    let Z := L r*z
    have vpos : 0 < v (z.coeff i) := v.1.pos hi
    have hZ : Z ∈ R := by
      intro j
      change v ((L r*z).coeff j) ≤ 1
      rw [scaled_coeff,map_mul,show v r = (v (z.coeff i))⁻¹ from map_inv₀ v.1 _,inv_mul_le_iff₀ vpos,mul_one]
      exact bd j
    have unitZ : val Z = 1 := (units ⟨Z,hZ⟩).mpr ⟨i,by
      change v ((L r*z).coeff i) = 1
      rw [scaled_coeff,show r*z.coeff i=1 from inv_mul_cancel₀ hi,map_one]⟩
    have zbound := (B.valuation_le_one_iff _).mpr (inc (bounded_derivative v hZ))
    have dv : D Z = L r * D z := by
      ext k; change (D (L r*z)).coeff k = _
      rw [D_coeff,scaled_coeff,scaled_coeff,D_coeff]; ring
    change val (D Z) ≤ 1 at zbound
    rw [←unitZ,dv,show Z = L r*z from rfl,map_mul,map_mul] at zbound
    exact (mul_le_mul_iff_right₀ (val.pos_iff.mpr ((_root_.map_ne_zero L).mpr (inv_ne_zero hi)))).mp zbound

  let T := Subfield.closure (R : Set K)
  have scalar (a : E) : L a ∈ T := by
    let O := (coefficientVal v).valuationSubring
    rcases O.mem_or_inv_mem a with ha | ha
    · exact Subfield.subset_closure (constant_integral O.toSubring a ha)
    · simpa only [map_inv₀, inv_inv] using T.inv_mem
        (Subfield.subset_closure (constant_integral O.toSubring a⁻¹ ha) : L a⁻¹ ∈ T)
  have inS : Subfield.closure (A : Set K) ≤ T := by
    apply Subfield.closure_le.mpr
    intro z hz
    by_cases h0 : z=0
    · exact h0 ▸ T.zero_mem
    obtain ⟨i,hi,b⟩ := bounded_coeff_max v (hA hz) h0
    let a := (z.coeff i)⁻¹
    have ha : L a*z ∈ R := by
      intro j
      change v ((L a*z).coeff j) ≤ 1
      rw [scaled_coeff,map_mul,show v a = (v (z.coeff i))⁻¹ from map_inv₀ v.1 _,
        inv_mul_le_iff₀ (show 0 < v (z.coeff i) from v.1.pos hi), mul_one]
      exact b j
    have hquot := T.div_mem (Subfield.subset_closure ha : L a*z ∈ T) (scalar a)
    have hc0 : L a ≠ 0 := (map_ne_zero L).mpr (inv_ne_zero hi)
    exact (mul_div_cancel_left₀ z hc0) ▸ hquot
  obtain ⟨u,hu,he⟩ := H B hc
  have rate (a : E⸨X⸩) (ha : a ∈ R) : val (D a/a) ≤ 1 := by
    by_cases e : a=0
    · simp [e]
    rw [map_div₀,div_le_one₀ (val.pos_iff.mpr e)]
    exact dz a ha
  have vr : val (D u/u) ≤ 1 := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Subfield.mem_closure_iff.mp (inS hu)
    have sub : Subring.closure (R : Set K) ≤ R := Subring.closure_le.mpr fun _ h => h
    rcases eq_or_ne a 0 with rfl|hna
    · simp
    rcases eq_or_ne b 0 with rfl|hnb
    · simp
    have eq : D (a/b)/(a/b) = D a/a-D b/b := by
      change formalD (E:=E) (a/b)/(a/b)=formalD a/a-formalD b/b
      rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp [hna,hnb]
    rw [eq]
    exact (val.map_sub _ _).trans (max_le (rate a (sub ha)) (rate b (sub hb)))

  have le : val η ≤ 1 := he.trans (pow_le_one₀ zero_le vr)
  intro j
  by_cases nz : η=0
  · simp [nz,show v 0=0 from map_zero v.1]

  obtain ⟨i,_,heq,hmax⟩ := gauss η hη nz
  exact (hmax j).trans ((hc _).mp ((B.valuation_le_one_iff _).mp (heq ▸ le)))

/-- In the coordinates of a finite-place disc, every coefficient of an integral pluriform
on the entire scalar span belongs to the valuation ring. -/
theorem integralForm_disc_image_coeff (F E : Type) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] (g : ℕ) (hg : 0 < g) (A : Subalgebra F F⸨X⸩)
    (v : FinitePlace E) (ι : A →ₐ[F] E⸨X⸩) (μ : E)
    (hp : ∀ a ∈ A, a.order ≤ 0) (hd : IsDisc g v.1 ι μ) (m : ℕ) {η : E⸨X⸩}
    (hη : IsPluriform m (imageSpan ι) η) (hi : IsIntegralForm m (imageSpan ι) η v.1) :
    ∀ n, v (η.coeff n) ≤ 1 := by
  have h := finitePlace_disc_span_coeff_bdd F E g hg A v ι μ hp hd
  exact integral_coeff_le v _ h m (bounded_form v _ m h hη) hi
end GaussBound

section AdelicDescent
open IsDedekindDomain
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Restriction of a finite place, using the prime of the ring of integers below it. -/
def finiteBelow (K : Type) [Field K] [NumberField K] {L : Type} [Field L] [NumberField L]
    [Algebra K L] (w : FinitePlace L) : FinitePlace K :=
  FinitePlace.mk (w.maximalIdeal.under (𝓞 K))

private def finiteFiber (v : FinitePlace K) :
    {w : FinitePlace L // finiteBelow K w = v} ≃ v.maximalIdeal.asIdeal.primesOver (𝓞 L) where
  toFun w := ⟨w.1.maximalIdeal.asIdeal, w.1.maximalIdeal.isPrime, by
    have h := congrArg FinitePlace.maximalIdeal w.2
    simp only [finiteBelow, FinitePlace.maximalIdeal_mk] at h
    exact ⟨congrArg HeightOneSpectrum.asIdeal h.symm⟩⟩
  invFun q := ⟨FinitePlace.mk ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver v.maximalIdeal.ne_bot q.2⟩, by
    apply FinitePlace.maximalIdeal_injective
    simp only [finiteBelow, FinitePlace.maximalIdeal_mk]
    exact HeightOneSpectrum.ext_iff.mpr (Ideal.LiesOver.over (P := q.1) (p := v.maximalIdeal.asIdeal)).symm⟩
  left_inv w := Subtype.ext (FinitePlace.mk_maximalIdeal _)
  right_inv q := Subtype.ext (by simp [FinitePlace.maximalIdeal_mk])

private def localDegree (w : FinitePlace L) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)

private theorem fiber_degree (v : FinitePlace K) [Fintype {w : FinitePlace L // finiteBelow K w = v}] :
    ∑ w : {w : FinitePlace L // finiteBelow K w = v}, localDegree (K := K) w.1 = finrank K L := by
  classical
  let e := finiteFiber (L := L) v
  calc
    _ = ∑ q : v.maximalIdeal.asIdeal.primesOver (𝓞 L),
        q.1.ramificationIdx (𝓞 K) * q.1.inertiaDeg (𝓞 K) := e.sum_comp _
    _ = finrank (𝓞 K) (𝓞 L) := Ideal.sum_ramification_inertia_eq_finrank ..
    _ = finrank K L := (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm

private theorem finite_log_over (a : K) (w : FinitePlace L) :
    Real.log (w (algebraMap K L a)) =
      (localDegree (K := K) w : ℝ) * Real.log (finiteBelow K w a) := by
  let u := w.maximalIdeal.under (𝓞 K)
  have : w.maximalIdeal.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have he := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap u w.maximalIdeal a
  change FinitePlace.mk w.maximalIdeal _ = FinitePlace.mk u a ^ _ at he
  rw [FinitePlace.mk_maximalIdeal] at he
  rw [he, Real.log_pow]
  rfl

private theorem finite_fiber_set (v : FinitePlace K) :
    {w : FinitePlace L | finiteBelow K w = v}.Finite := by
  exact @Set.toFinite _ _ ((finiteFiber (L := L) v).finite_iff.mpr (inferInstance : Finite _))

private theorem log_pull_finite (a : FinitePlace K → K) (ha : {v : FinitePlace K | v (a v) ≠ 1}.Finite) :
    (Function.support (fun w : FinitePlace L => Real.log (w (algebraMap K L (a (finiteBelow K w)))))).Finite := by
  apply (ha.preimage' (f := finiteBelow K (L := L)) (fun v _ => finite_fiber_set (L := L) v)).subset
  intro w hw
  by_contra H
  apply hw
  have he : (finiteBelow K w) (a (finiteBelow K w)) = 1 := not_not.mp H
  change Real.log (w (algebraMap K L _)) = 0
  rw [finite_log_over, he, Real.log_one, mul_zero]

private theorem finite_log_descent (a : FinitePlace K → K) (ha : {v : FinitePlace K | v (a v) ≠ 1}.Finite) :
    ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap K L (a (finiteBelow K w)))) =
      finrank K L * ∑ᶠ v : FinitePlace K, Real.log (v (a v)) := by
  classical
  let f (w : FinitePlace L) := Real.log (w (algebraMap K L (a (finiteBelow K w))))
  let S := ha.toFinset
  let T := (ha.preimage' (f := finiteBelow K (L := L)) (fun v _ => finite_fiber_set (L := L) v)).toFinset
  have hT (w : FinitePlace L) : w ∈ T ↔ finiteBelow K w ∈ S := by simp [T,S]
  have ss : Function.support f ⊆ T := by
    intro w hw
    apply (hT w).mpr
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    intro he
    exact hw (by simp [f, finite_log_over, he])
  have sb : Function.support (fun v : FinitePlace K => Real.log (v (a v))) ⊆ S := by
    intro v hv
    exact ha.mem_toFinset.mpr (fun e => hv (by simp [e]))
  change ∑ᶠ w, f w = _
  rw [finsum_eq_sum_of_support_subset _ ss, finsum_eq_sum_of_support_subset _ sb, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (fun w hw => (hT w).mp hw) f]
  refine Finset.sum_congr rfl fun v hv => ?_
  let U := T.filter fun w => finiteBelow K w = v
  have mem (w : FinitePlace L) : w ∈ U ↔ finiteBelow K w = v := by
    rw [Finset.mem_filter, hT]; exact ⟨And.right, fun h => ⟨h ▸ hv, h⟩⟩
  have hdeg : ∑ w ∈ U, localDegree (K := K) w = finrank K L := by
    let e : ↥U ≃ {w : FinitePlace L // finiteBelow K w = v} := Equiv.subtypeEquivRight mem
    let _ := Fintype.ofEquiv ↥U e
    rw [← fiber_degree (L := L) v, ← e.sum_comp (fun w => localDegree (K := K) w.1)]
    simp [e]
    exact (Finset.sum_attach _ _).symm
  change ∑ w ∈ U, f w = _
  calc
    _ = ∑ w ∈ U, (localDegree (K := K) w : ℝ) * Real.log (v (a v)) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [f, finite_log_over, (mem w).mp hw]
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, hdeg]

private theorem arch_sum_embeddings (u : InfinitePlace K → ℝ) :
    ∑ σ : K →+* ℂ, u (InfinitePlace.mk σ) = ∑ v, v.mult * u v := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun σ : K →+* ℂ => InfinitePlace.mk σ)]
  refine Finset.sum_congr rfl fun v _ => ?_
  calc
    _ = ∑ _σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = v), u v :=
      Finset.sum_congr rfl fun σ hσ => congrArg u (Finset.mem_filter.mp hσ).2
    _ = _ := by simp [InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

private theorem embedding_log_descent (u : InfinitePlace K → ℝ) :
    ∑ σ : L →+* ℂ, u (InfinitePlace.mk (σ.comp (algebraMap K L))) =
      finrank K L * ∑ v, v.mult * u v := by
  classical
  let res (σ : L →+* ℂ) := σ.comp (algebraMap K L)
  rw [← arch_sum_embeddings, Finset.mul_sum]
  rw [← Finset.univ.sum_fiberwise res]
  refine Finset.sum_congr rfl fun τ _ => ?_
  let _ := τ.toAlgebra
  let e : {σ : L →+* ℂ // res σ = τ} ≃ (L →ₐ[K] ℂ) :=
    { toFun := fun σ => ⟨σ.1, fun a => RingHom.congr_fun σ.2 a⟩
      invFun := fun σ => ⟨σ.toRingHom, RingHom.ext σ.commutes⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have card : (Finset.univ.filter (fun σ : L →+* ℂ => res σ = τ)).card = finrank K L := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, AlgHom.card]
  change ∑ σ ∈ Finset.univ.filter (fun σ : L →+* ℂ => res σ = τ), u (InfinitePlace.mk (res σ)) = _
  calc
    _ = ∑ _σ ∈ Finset.univ.filter (fun σ : L →+* ℂ => res σ = τ), u (InfinitePlace.mk τ) :=
      Finset.sum_congr rfl fun σ hσ => congrArg (fun x => u (InfinitePlace.mk x)) (Finset.mem_filter.mp hσ).2
    _ = _ := by simp [card, nsmul_eq_mul]

end AdelicDescent

section LiftDisc
variable {F P L : Type} [Field F] [Field P] [Field L] [Algebra F P] [Algebra F L]
  [Algebra P L] [IsScalarTower F P L]

/-- The coefficientwise extension as a homomorphism over the base field. -/
def mapSeriesAlg : P⸨X⸩ →ₐ[F] L⸨X⸩ where
  __ := seriesMap (algebraMap P L)
  commutes' a := by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
    ext i
    change algebraMap P L ((HahnSeries.single 0 (algebraMap F P a)).coeff i) = (HahnSeries.single 0 _).coeff i
    simp only [HahnSeries.coeff_single]
    split_ifs <;> simp [IsScalarTower.algebraMap_apply F P L]

private theorem mapped_order (x : P⸨X⸩) :
    ((seriesMap (algebraMap P L)) x).order = x.order := by
  let j := seriesMap (algebraMap P L)
  by_cases h : x = 0
  · simp [h]
  have hj : j x ≠ 0 := (map_ne_zero j).mpr h
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    change algebraMap P L (x.coeff x.order) ≠ 0
    exact (map_ne_zero _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr h)
  · apply (HahnSeries.le_order_iff_forall hj).mpr
    intro k hk
    change algebraMap P L (x.coeff k) = 0
    rw [HahnSeries.coeff_eq_zero_of_lt_order hk, map_zero]

private theorem mapped_lead (x : P⸨X⸩) :
    ((seriesMap (algebraMap P L)) x).leadingCoeff = algebraMap P L x.leadingCoeff := by
  simp only [HahnSeries.leadingCoeff_eq, mapped_order]
  rfl

private theorem finite_abs_over [NumberField P] [NumberField L] (w : FinitePlace L) (a : P) :
    w (algebraMap P L a) = (finiteBelow P w a) ^ (localDegree (K := P) w) := by
  let p := w.maximalIdeal.under (𝓞 P)
  have : w.maximalIdeal.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have H := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap p w.maximalIdeal a
  change FinitePlace.mk w.maximalIdeal _ = FinitePlace.mk p a ^ _ at H
  rw [FinitePlace.mk_maximalIdeal] at H
  exact H

/-- A coefficient-field extension lifts a disc whenever it preserves the closed absolute-value unit ball. -/
private theorem lift_disc {A : Subalgebra F F⸨X⸩} (g : ℕ)
    {v : AbsoluteValue P ℝ} {w : AbsoluteValue L ℝ}
    (hw : ∀ c, v c ≤ 1 → w (algebraMap P L c) ≤ 1)
    (ι : A →ₐ[F] P⸨X⸩) (μ : P) (hd : IsDisc g v ι μ) :
    IsDisc g w ((mapSeriesAlg (F := F) (L := L)).comp ι) (algebraMap P L μ) := by
  let j := mapSeriesAlg (F := F) (P := P) (L := L)
  refine ⟨(map_ne_zero _).mpr hd.1, fun a => ⟨(mapped_order _).trans (hd.2.1 a).1, ?_⟩, ?_⟩
  · change ((seriesMap (algebraMap P L)) (ι a)).leadingCoeff = _
    rw [mapped_lead, (hd.2.1 a).2, map_mul, map_zpow₀, ← IsScalarTower.algebraMap_apply]
  · intro k hk
    obtain ⟨f, hf, ho, hl, hc⟩ := hd.2.2 k hk
    refine ⟨j f, ?_, (mapped_order f).trans ho, (mapped_lead f).trans (by rw [hl, map_one]), fun n => ?_⟩
    · clear ho hl hc
      induction hf using Submodule.span_induction with
      | mem z hz => obtain ⟨a, rfl⟩ := hz; exact Submodule.subset_span ⟨a,rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      | smul c x _ ih =>
        have eq : j (c • x) = (algebraMap P L c) • j x := by
          ext i
          change algebraMap P L (c * x.coeff i) = algebraMap P L c * algebraMap P L (x.coeff i)
          rw [map_mul]
        exact eq ▸ Submodule.smul_mem _ _ ih
    · exact hw _ (hc n)

/-- A finite-place archive disc lifts to every finite extension place above it. This also
transports the window when its functions are arbitrary scalar linear combinations. -/
theorem isDisc_finite_baseChange [NumberField P] [NumberField L] {A : Subalgebra F F⸨X⸩}
    (g : ℕ) (w : FinitePlace L) (ι : A →ₐ[F] P⸨X⸩) (μ : P) (hd : IsDisc g (finiteBelow P w).1 ι μ) :
    IsDisc g w.1 ((mapSeriesAlg (F := F) (L := L)).comp ι) (algebraMap P L μ) := by
  apply lift_disc g (v := (finiteBelow P w).1) _ ι μ hd
  intro c hc
  change w (algebraMap P L c) ≤ 1
  rw [finite_abs_over]
  exact pow_le_one₀ ((finiteBelow P w).1.nonneg _) hc

end LiftDisc

section Substitution
variable {k : Type} [Field k]
local notation "K" => k⸨X⸩
local notation "PS" => PowerSeries k
local notation "D" => LaurentSeries.derivative k (V := k)

private def firstCoeff : K →*₀ k where
  toFun := HahnSeries.leadingCoeff
  map_one' := HahnSeries.leadingCoeff_one
  map_zero' := HahnSeries.leadingCoeff_zero
  map_mul' x y := HahnSeries.leadingCoeff_mul x y

private theorem ord_inv {x : K} (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have h := HahnSeries.order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx,HahnSeries.order_one] at h
  omega

private theorem ord_zpow {x : K} (hx : x ≠ 0) (n : ℤ) : (x^n).order = n*x.order := by
  cases n with
  | ofNat n => simp [HahnSeries.order_pow]
  | negSucc n =>
    rw [show (Int.negSucc n) = -((n+1:ℕ):ℤ) by omega, zpow_neg, zpow_natCast,
      ord_inv (pow_ne_zero _ hx), HahnSeries.order_pow, nsmul_eq_mul, neg_mul]

private theorem lc_zpow (x : K) (n : ℤ) : (x^n).leadingCoeff = x.leadingCoeff^n :=
  map_zpow₀ firstCoeff x n

private theorem lc_div (x y : K) : (x/y).leadingCoeff = x.leadingCoeff/y.leadingCoeff :=
  map_div₀ firstCoeff x y

private theorem coeffs_give_order {x : K} (n : ℤ) (hn : x.coeff n ≠ 0)
    (hl : ∀ i < n, x.coeff i = 0) : x.order = n := by
  have hx : x ≠ 0 := fun h => hn (h ▸ HahnSeries.coeff_zero)
  exact le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) ((HahnSeries.le_order_iff_forall hx).mpr hl)

private theorem ps_zero_order (p : PS) (hp : p.constantCoeff ≠ 0) :
    (p : K).order = 0 ∧ (p : K).leadingCoeff = p.constantCoeff := by
  have hc : (p : K).coeff 0 = p.constantCoeff := by simp [PowerSeries.coeff_coe, PowerSeries.constantCoeff_eq]
  have h := coeffs_give_order 0 (hc.trans_ne hp) (fun i hi => by simp [PowerSeries.coeff_coe,hi])
  exact ⟨h, by rw [HahnSeries.leadingCoeff_eq,h,hc]⟩

private theorem ps_one_order (p : PS) (h0 : p.constantCoeff = 0) (h1 : p.coeff 1 ≠ 0) :
    (p : K).order = 1 ∧ (p : K).leadingCoeff = p.coeff 1 := by
  have hc : (p : K).coeff 1 = p.coeff 1 := by simp [PowerSeries.coeff_coe]
  have h := coeffs_give_order 1 (hc.trans_ne h1) (fun i hi => by
    by_cases hn : i < 0
    · simp [PowerSeries.coeff_coe,hn]
    · have : i = 0 := by omega
      simpa [this,PowerSeries.coeff_coe,PowerSeries.constantCoeff_eq] using h0)
  exact ⟨h, by rw [HahnSeries.leadingCoeff_eq,h,hc]⟩

private theorem ps_repr {x : K} (ho : 0 ≤ x.order) :
    ∃ p : PS, (p : K) = x := by
  refine ⟨PowerSeries.mk fun n => x.coeff n, ?_⟩
  ext i
  by_cases hi : i < 0
  · simp [PowerSeries.coeff_coe,hi,HahnSeries.coeff_eq_zero_of_lt_order (hi.trans_le ho)]
  · simp [PowerSeries.coeff_coe,hi,Int.natAbs_of_nonneg (le_of_not_gt hi)]

/-- Formal substitution by an order-one power series, localized at the powers of X. -/
def laurentSubst (q : PS) (h0 : q.constantCoeff = 0) (h1 : q.coeff 1 ≠ 0) : K →+* K := by
  let α := (HahnSeries.ofPowerSeries ℤ k).comp (PowerSeries.substAlgHom
    (R := k) (PowerSeries.HasSubst.of_constantCoeff_zero h0)).toRingHom
  apply IsLocalization.lift (M := Submonoid.powers (PowerSeries.X : PS)) (S := K) (g := α)
  rintro ⟨_, n, rfl⟩
  change IsUnit (α (PowerSeries.X^n))
  rw [map_pow]
  apply IsUnit.pow
  change IsUnit (HahnSeries.ofPowerSeries ℤ k ((PowerSeries.substAlgHom _) PowerSeries.X))
  rw [PowerSeries.substAlgHom_X,isUnit_iff_ne_zero]
  exact fun he => h1 ((congrArg (PowerSeries.coeff 1) ((map_eq_zero_iff (HahnSeries.ofPowerSeries ℤ k) HahnSeries.ofPowerSeries_injective).mp he)).trans (map_zero _))

private theorem sub_ps (q : PS) (h0 : q.constantCoeff = 0) (h1 : q.coeff 1 ≠ 0) (p : PS) :
    laurentSubst q h0 h1 p = (p.subst q : PS) := by
  let α := (HahnSeries.ofPowerSeries ℤ k).comp (PowerSeries.substAlgHom (R := k) (PowerSeries.HasSubst.of_constantCoeff_zero h0)).toRingHom
  change (IsLocalization.lift (M := Submonoid.powers (PowerSeries.X : PS)) (S := K) (g := α) _) (algebraMap PS K p) = _
  rw [IsLocalization.lift_eq]
  exact congrArg (HahnSeries.ofPowerSeries ℤ k) (congrFun (PowerSeries.coe_substAlgHom (R := k) (PowerSeries.HasSubst.of_constantCoeff_zero h0)) p)

private theorem sub_scale (q : PS) (h0 : q.constantCoeff = 0) (h1 : q.coeff 1 ≠ 0) (x : K) :
    ((laurentSubst q h0 h1) x).order = x.order ∧
      ((laurentSubst q h0 h1) x).leadingCoeff = (q.coeff 1)^x.order * x.leadingCoeff := by
  by_cases hx : x = 0
  · simp [hx]
  let J := laurentSubst q h0 h1
  have qn : (q : K) ≠ 0 := fun h => h1 ((congrArg (PowerSeries.coeff 1) ((map_eq_zero_iff (HahnSeries.ofPowerSeries ℤ k) HahnSeries.ofPowerSeries_injective).mp h)).trans (map_zero _))
  have Xmap : J (HahnSeries.single 1 1) = (q : K) := by
    rw [←PowerSeries.coe_X,sub_ps,PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero h0)]
  let p : PS := x.powerSeriesPart.subst q
  have const : p.constantCoeff = x.leadingCoeff := by
    change MvPowerSeries.constantCoeff (x.powerSeriesPart.subst q) = _
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0,Algebra.algebraMap_self_apply]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [LaurentSeries.powerSeriesPart_coeff,Nat.cast_zero,add_zero,HahnSeries.leadingCoeff_eq]
  have pn := const.trans_ne (HahnSeries.leadingCoeff_ne_zero.mpr hx)
  have pk : (p : K) ≠ 0 := fun he => pn (by
    rw [(map_eq_zero_iff (HahnSeries.ofPowerSeries ℤ k) HahnSeries.ofPowerSeries_injective).mp he,map_zero])
  have hxq : J x = (q : K)^x.order * (p : K) := by
    conv_lhs => rw [←x.single_order_mul_powerSeriesPart]
    rw [map_mul,RatFunc.single_zpow,map_zpow₀,Xmap,sub_ps]
  change (J x).order = _ ∧ (J x).leadingCoeff = _
  rw [hxq,HahnSeries.order_mul (zpow_ne_zero _ qn) pk,ord_zpow qn,(ps_one_order q h0 h1).1,
    (ps_zero_order p pn).1,HahnSeries.leadingCoeff_mul,lc_zpow,(ps_one_order q h0 h1).2,
    (ps_zero_order p pn).2,const,mul_one,add_zero]
  exact ⟨rfl,rfl⟩

private theorem sub_chain (q : PS) (h0 : q.constantCoeff = 0) (h1 : q.coeff 1 ≠ 0) (x : K) :
    D (laurentSubst q h0 h1 x) = laurentSubst q h0 h1 (D x) * (PowerSeries.derivative q : PS) := by
  let J := laurentSubst q h0 h1
  let δ : K := (PowerSeries.derivative q : PS)
  have ps (p : PS) : D (J p) = J (D (p : K))*δ := by
    rw [sub_ps,D_series,D_series,sub_ps,PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero h0),
      PowerSeries.coe_mul]
  obtain ⟨a,b,hb,eq⟩ := IsFractionRing.div_surjective PS x
  have bn : (b:K) ≠ 0 := ((map_eq_zero_iff (HahnSeries.ofPowerSeries ℤ k) HahnSeries.ofPowerSeries_injective).not.mpr (nonZeroDivisors.coe_ne_zero ⟨b,hb⟩))
  have prod : x*(b:K)=(a:K) := (eq_div_iff bn).mp eq.symm
  have mult := congrArg (fun z => D (J z)) prod
  simp only [map_mul,derivative_mul,ps] at mult
  have ori := congrArg (fun z => J (D z)*δ) prod
  simp only [derivative_mul,map_add,map_mul] at ori
  apply mul_left_cancel₀ ((map_ne_zero J).mpr bn)
  change J (b:K)*D (J x) = J (b:K)*(J (D x)*δ)
  linear_combination mult - ori
end Substitution

section FractionParameter
variable {F L : Type} [Field F] [Field L] [Algebra F L]
local notation "C₀" => algebraMap F F⸨X⸩
local notation "C₁" => algebraMap L L⸨X⸩

private theorem lc_constant {k : Type} [Field k] (c : k) :
    (algebraMap k k⸨X⸩ c).leadingCoeff = c := by
  by_cases h : c = 0
  · simp [h]
  rw [LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.leadingCoeff_eq,
    HahnSeries.order_single h,HahnSeries.coeff_single_same]

private theorem ord_constant {k : Type} [Field k] (c : k) :
    (algebraMap k k⸨X⸩ c).order = 0 := by
  by_cases h : c = 0
  · simp [h]
  rw [LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.order_single h]

private theorem ord_div {k : Type} [Field k] {x y : k⸨X⸩} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x/y).order = x.order-y.order := by
  rw [div_eq_mul_inv,HahnSeries.order_mul hx (inv_ne_zero hy),ord_inv hy,sub_eq_add_neg]

/-- Lift the archive embedding to the function field. The window yields a base-field
uniformizer by dividing functions of two consecutive pole orders. -/
private theorem fraction_parameter [FiniteDimensional F L] {A : Subalgebra F F⸨X⸩}
    {ι : A →ₐ[F] L⸨X⸩} {v : AbsoluteValue L ℝ} {μ : L} {g : ℕ} (hg : 0 < g)
    (hd : IsDisc g v ι μ) :
    ∃ (s : FractionRing A →ₐ[F] F⸨X⸩) (d : FractionRing A →ₐ[F] L⸨X⸩) (t : FractionRing A),
      (∀ a : A, s (algebraMap A _ a) = a.val ∧ d (algebraMap A _ a) = ι a) ∧
      (s t).order = 1 ∧ ∀ x, (d x).order = (s x).order ∧
        (d x).leadingCoeff = μ^(s x).order * algebraMap F L (s x).leadingCoeff := by
  classical
  have ker (a : A) : ι a = 0 → a = 0 := by
    intro h
    have e := (hd.2.1 a).2
    rw [h,HahnSeries.leadingCoeff_zero] at e
    have z := (mul_eq_zero.mp e.symm).resolve_left (zpow_ne_zero _ hd.1)
    exact Subtype.ext (HahnSeries.leadingCoeff_eq_zero.mp ((map_eq_zero _).mp z))
  have inj : Function.Injective ι := (injective_iff_map_eq_zero ι).mpr ker
  let s : FractionRing A →ₐ[F] F⸨X⸩ := IsFractionRing.liftAlgHom (g:=A.val) Subtype.val_injective
  let d : FractionRing A →ₐ[F] L⸨X⸩ := IsFractionRing.liftAlgHom (g:=ι) inj
  have sa (a : A) : s (algebraMap A _ a) = a.val := IsFractionRing.lift_algebraMap Subtype.val_injective _
  have da (a : A) : d (algebraMap A _ a) = ι a := IsFractionRing.lift_algebraMap inj _
  have win (k : ℕ) (hk : k ∈ Set.Icc (2*g) (4*g)) : ∃ a : A, a.val.order = -(k:ℤ) := by
    obtain ⟨z,hz,ho,-,-⟩ := hd.2.2 k hk
    have nz : z ≠ 0 := by intro he; rw [he,HahnSeries.order_zero] at ho; have := hk.1; omega
    obtain ⟨a,ha⟩ := disc_span_order_realized ι hd hz nz
    exact ⟨a,ha.trans ho⟩
  obtain ⟨a,ha⟩ := win (2*g) ⟨le_rfl,by omega⟩
  obtain ⟨b,hb⟩ := win (2*g+1) ⟨by omega,by omega⟩
  refine ⟨s,d,algebraMap A _ a/algebraMap A _ b,fun c => ⟨sa c,da c⟩,?_,?_⟩
  · have an : a.val ≠ 0 := by intro h; rw [h,HahnSeries.order_zero] at ha; omega
    have bn : b.val ≠ 0 := by intro h; rw [h,HahnSeries.order_zero] at hb; omega
    rw [map_div₀,sa,sa,ord_div an bn,ha,hb]; push_cast; ring
  · intro x
    obtain ⟨a,b,b₀,rfl⟩ := IsFractionRing.div_surjective A x
    by_cases haz : a = 0
    · simp [haz]
    have hbz : b ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b,b₀⟩
    have av : a.val ≠ 0 := fun z => haz (Subtype.ext z)
    have bv : b.val ≠ 0 := fun z => hbz (Subtype.ext z)
    have ai : ι a ≠ 0 := fun z => haz (ker a z)
    have bi : ι b ≠ 0 := fun z => hbz (ker b z)
    rw [map_div₀,map_div₀,da,da,sa,sa,ord_div ai bi,ord_div av bv,
      lc_div,lc_div,(hd.2.1 a).1,(hd.2.1 b).1,(hd.2.1 a).2,(hd.2.1 b).2,
      zpow_sub₀ hd.1,map_div₀,mul_div_mul_comm]
    exact ⟨rfl,rfl⟩

omit [Algebra F L] in
/-- Agreement on an order-one parameter determines the whole homomorphism. The induction
cancels one leading term at a time in the source fraction field. -/
private theorem compare_expansions {K : Type} [Field K] [Algebra F K]
    (s : K →ₐ[F] F⸨X⸩) (j d : K →+* L⸨X⸩) (t : K) (ht : (s t).order = 1)
    (hj : ∀ x, (j x).order = (s x).order) (hd : ∀ x, (d x).order = (s x).order)
    (hc : ∀ c : F, j (algebraMap F K c) = d (algebraMap F K c)) (he : j t = d t) :
    ∀ x, j x = d x := by
  intro x
  ext i
  generalize hN : (i - (s x).order + 1).toNat = N
  induction N using Nat.strong_induction_on generalizing x with
  | h N ih =>
    by_cases h0 : x = 0
    · simp [h0]
    have sx := (map_ne_zero s).mpr h0
    by_cases hi : i < (s x).order
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (hi.trans_eq (hj x).symm),
        HahnSeries.coeff_eq_zero_of_lt_order (hi.trans_eq (hd x).symm)]
    let n := (s x).order
    let T := s t
    have tn : T ≠ 0 := by intro hz; change T.order = 1 at ht; rw [hz,HahnSeries.order_zero] at ht; omega
    let c := (s x).leadingCoeff / T.leadingCoeff^n
    let z := algebraMap F K c * t^n
    have so : s z = C₀ c * T^n := by
      dsimp only [z,T]; rw [map_mul,s.commutes,map_zpow₀]
    have cn : c ≠ 0 := div_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr sx)
      (zpow_ne_zero _ (HahnSeries.leadingCoeff_ne_zero.mpr tn))
    have zo : (s z).order = n := by
      rw [so,HahnSeries.order_mul ((map_ne_zero _).mpr cn) (zpow_ne_zero _ tn),ord_constant,ord_zpow tn,ht,zero_add,mul_one]
    have zc : (s z).leadingCoeff = (s x).leadingCoeff := by
      rw [so,HahnSeries.leadingCoeff_mul,lc_constant,lc_zpow,div_mul_cancel₀ _ (zpow_ne_zero _ (HahnSeries.leadingCoeff_ne_zero.mpr tn))]
    have jz : j z = d z := by dsimp only [z]; rw [map_mul,map_mul,map_zpow₀,map_zpow₀,he,hc]
    by_cases eq : x-z=0
    · exact congrArg (fun a : L⸨X⸩ => a.coeff i) ((sub_eq_zero.mp eq) ▸ jz)
    have ho : n+1 ≤ (s (x-z)).order := by
      apply (HahnSeries.le_order_iff_forall ((map_ne_zero s).mpr eq)).mpr
      intro l hl
      rw [map_sub,HahnSeries.coeff_sub,sub_eq_zero]
      rcases lt_or_eq_of_le (show l ≤ n by omega) with h | rfl
      · rw [HahnSeries.coeff_eq_zero_of_lt_order h,HahnSeries.coeff_eq_zero_of_lt_order (h.trans_eq zo.symm)]
      · change (s x).coeff (s x).order = (s z).coeff n
        rw [←HahnSeries.leadingCoeff_eq,←zo,←HahnSeries.leadingCoeff_eq,zc]
    have hlt : (i - (s (x-z)).order + 1).toNat < N := by dsimp [n] at ho; omega
    have hrec := ih _ hlt (x-z) rfl
    simp only [map_sub,HahnSeries.coeff_sub,jz,sub_left_inj] at hrec
    exact hrec
end FractionParameter

section Coordinates
variable {F L : Type} [Field F] [Field L] [Algebra F L]

private theorem seriesTower : @IsScalarTower F L L⸨X⸩ (inferInstance : Algebra F L).toSMul
    (inferInstance : Algebra L L⸨X⸩).toSMul (inferInstance : Algebra F L⸨X⸩).toSMul :=
  IsScalarTower.of_algebraMap_eq (R:=F) (S:=L) (A:=L⸨X⸩) fun c => by
    first | rfl | rw [HahnSeries.algebraMap_apply' (Γ:=ℤ) c,PowerSeries.algebraMap_apply,HahnSeries.ofPowerSeries_C,LaurentSeries.algebraMap_apply]

attribute [local instance] seriesTower

private theorem subst_linear_coeff (p q : PowerSeries L) (h : q.constantCoeff = 0) :
    PowerSeries.coeff 1 (p.subst q) = p.coeff 1 * q.coeff 1 := by
  have e := congrArg PowerSeries.constantCoeff (PowerSeries.derivative_subst (f:=p)
    (PowerSeries.HasSubst.of_constantCoeff_zero h))
  have ec (f : PowerSeries L) : PowerSeries.constantCoeff (f.subst q) = f.constantCoeff :=
    (PowerSeries.constantCoeff_subst_of_constantCoeff_zero h f).trans (Algebra.algebraMap_self_apply _)
  rw [map_mul,ec] at e
  simpa only [←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_derivative,zero_add,Nat.cast_zero,mul_one] using e

private theorem match_parameter {p u : L⸨X⸩} {μ : L} (hp : p.order=1) (hu : u.order=1)
    (hμ : μ ≠ 0) (hl : u.leadingCoeff = μ*p.leadingCoeff) :
    ∃ (q : PowerSeries L) (h0 : q.constantCoeff=0) (h1 : q.coeff 1 ≠ 0),
      q.coeff 1 = μ ∧ laurentSubst q h0 h1 p = u := by
  obtain ⟨P,rfl⟩ := ps_repr (by omega : 0 ≤ p.order)
  obtain ⟨U,rfl⟩ := ps_repr (by omega : 0 ≤ u.order)
  have of_order (p : PowerSeries L) (h : (p : L⸨X⸩).order=1) :
      p.constantCoeff=0 ∧ p.coeff 1 ≠ 0 ∧ (p : L⸨X⸩).leadingCoeff = p.coeff 1 := by
    have lo := HahnSeries.coeff_eq_zero_of_lt_order (by omega : (0:ℤ)<(p : L⸨X⸩).order)
    have nz : (p : L⸨X⸩) ≠ 0 := by intro e; rw [e,HahnSeries.order_zero] at h; omega
    have lc := HahnSeries.leadingCoeff_ne_zero.mpr nz
    have eq : (p : L⸨X⸩).leadingCoeff = p.coeff 1 := by
      rw [HahnSeries.leadingCoeff_eq,h,PowerSeries.coeff_coe]; simp
    exact ⟨by simpa [PowerSeries.coeff_coe,PowerSeries.constantCoeff_eq] using lo,eq ▸ lc,eq⟩
  obtain ⟨p0,p1,pl⟩ := of_order P hp
  obtain ⟨u0,_,ul⟩ := of_order U hu
  let I := P.substInvOfIsUnit (isUnit_iff_ne_zero.mpr p1)
  let q : PowerSeries L := I.subst U
  have i0 : I.constantCoeff=0 := PowerSeries.constantCoeff_substInvOfIsUnit _ _
  have hU := PowerSeries.HasSubst.of_constantCoeff_zero u0
  have eq : P.subst q = U := by
    change PowerSeries.subst (PowerSeries.subst U I) P = U
    rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero i0) hU,
      PowerSeries.subst_substInvOfIsUnit_right _ p0 _, PowerSeries.subst_X hU]
  have q0 : q.constantCoeff=0 := PowerSeries.constantCoeff_subst_eq_zero u0 _ i0
  have lead := (congrArg (PowerSeries.coeff 1) eq).symm.trans (subst_linear_coeff P q q0)
  rw [ul,pl,mul_comm μ] at hl
  have e := mul_left_cancel₀ p1 (lead.symm.trans hl)
  have q1 := e.trans_ne hμ
  exact ⟨q,q0,q1,e,(sub_ps q q0 q1 P).trans (congrArg (HahnSeries.ofPowerSeries ℤ L) eq)⟩

private theorem mapped_constant {E : Type} [Field E] [Algebra E L] (a : E) :
    seriesMap (algebraMap E L) (algebraMap E E⸨X⸩ a) = algebraMap L L⸨X⸩ (algebraMap E L a) := by
  ext i
  rw [LaurentSeries.algebraMap_apply,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.C_apply]
  change algebraMap E L ((HahnSeries.single 0 a).coeff i) = _
  simp only [HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem sub_constant {q : PowerSeries L} {h0 h1} (a : L) :
    laurentSubst q h0 h1 (algebraMap L L⸨X⸩ a) = algebraMap L L⸨X⸩ a := by
  rw [LaurentSeries.algebraMap_apply,←PowerSeries.coe_C,sub_ps,PowerSeries.subst_C]
  rfl

/-- The archive disc is induced on every base function by one order-one formal change of
Laurent coordinate, with linear term equal to its archive scale. -/
theorem disc_formal_coordinate [FiniteDimensional F L] {A : Subalgebra F F⸨X⸩}
    {ι : A →ₐ[F] L⸨X⸩} {v : AbsoluteValue L ℝ} {μ : L} {g : ℕ}
    (hg : 0 < g) (hd : IsDisc g v ι μ) :
    ∃ (q : PowerSeries L) (h0 : q.constantCoeff=0) (h1 : q.coeff 1 ≠ 0), q.coeff 1 = μ ∧
      ∀ a : A, laurentSubst q h0 h1 (seriesMap (algebraMap F L) a.val) = ι a := by
  obtain ⟨s,d,t,ha,ht,hx⟩ := fraction_parameter hg hd
  let M := seriesMap (algebraMap F L)
  obtain ⟨q,h0,h1,linear,mapt⟩ := match_parameter ((mapped_order (s t)).trans ht)
    ((hx t).1.trans ht) hd.1 (by
      rw [(hx t).2,ht,zpow_one,mapped_lead])
  let J := laurentSubst q h0 h1
  let j := (J.comp M).comp s.toRingHom
  have ord (x : FractionRing A) : (j x).order = (s x).order :=
    ((sub_scale q h0 h1 _).1).trans (mapped_order _)
  have hc (a : F) : j (algebraMap F _ a) = d (algebraMap F _ a) := by
    change J (M (s (algebraMap F _ a))) = _
    rw [s.commutes,d.commutes,mapped_constant,sub_constant]
    rw [←IsScalarTower.algebraMap_apply F L L⸨X⸩]
  have agree := compare_expansions s j d.toRingHom t ht ord (fun x => (hx x).1) hc mapt
  refine ⟨q,h0,h1,linear,fun a => ?_⟩
  have e := agree (algebraMap A _ a)
  change J (M (s _)) = d _ at e
  rw [(ha a).1,(ha a).2] at e
  exact e
end Coordinates

section IntegralTransport
attribute [local instance] seriesTower
variable {F E L : Type} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L] [Algebra E L]
    [IsScalarTower F E L]

private theorem mapped_derivative (x : E⸨X⸩) :
    LaurentSeries.derivative L ((seriesMap (algebraMap E L)) x) =
      seriesMap (algebraMap E L) (LaurentSeries.derivative E x) := by
  ext n
  rw [D_coeff]
  change _ * algebraMap E L (x.coeff _) = algebraMap E L ((LaurentSeries.derivative E x).coeff n)
  rw [D_coeff,map_mul,map_add,map_intCast,map_one]

private theorem mapped_tower (x : F⸨X⸩) :
    seriesMap (algebraMap E L) (seriesMap (algebraMap F E) x) = seriesMap (algebraMap F L) x := by
  ext i
  exact (IsScalarTower.algebraMap_apply F E L (x.coeff i)).symm

/-- The formal pullback, including its differential chain rule, extended algebra,
regularity and exact leading coefficient. This construction applies at every place. -/
private theorem disc_pluriform_coordinates [FiniteDimensional F L]
    {A : Subalgebra F F⸨X⸩} {g : ℕ} (hg : 0 < g) {v : AbsoluteValue L ℝ}
    (ι : A →ₐ[F] L⸨X⸩) {μ : L} (hd : IsDisc g v ι μ)
    (m : ℕ) {θ : E⸨X⸩} (hθ : IsPluriform m (extend A E) θ) (hn : θ.coeff 0 ≠ 0) :
    ∃ (j : E⸨X⸩ →ₐ[E] L⸨X⸩) (δ : L⸨X⸩),
      (∀ a : A, j (seriesMap (algebraMap F E) a.val) = ι a) ∧
      (extend A E ≤ ((imageSpan ι).restrictScalars E).comap j) ∧
      (∀ x, LaurentSeries.derivative L (j x) = j (LaurentSeries.derivative E x)*δ) ∧
      IsPluriform m (imageSpan ι) (j θ*δ^m) ∧
      (j θ*δ^m).coeff 0 = μ^m * algebraMap E L (θ.coeff 0) := by
  classical
  obtain ⟨q,q0,q1,linear,agree⟩ := disc_formal_coordinate hg hd
  let J := (laurentSubst q q0 q1).comp (seriesMap (algebraMap E L))
  let δ : L⸨X⸩ := (PowerSeries.derivative q : PowerSeries L)
  have const (c : E) : J (algebraMap E E⸨X⸩ c) = algebraMap L L⸨X⸩ (algebraMap E L c) := by
    change laurentSubst q q0 q1 _ = _
    rw [mapped_constant,sub_constant]
  let j : E⸨X⸩ →ₐ[E] L⸨X⸩ := {
    __ := J
    commutes' c := (const c).trans (IsScalarTower.algebraMap_apply E L L⸨X⸩ c).symm }
  let C := imageSpan ι
  let A' := extend A E
  have inC : A' ≤ (C.restrictScalars E).comap j := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a,ha,rfl⟩
    change laurentSubst q q0 q1 (seriesMap (algebraMap E L) (seriesMap (algebraMap F E) a)) ∈ C
    rw [mapped_tower,agree ⟨a,ha⟩]
    exact Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩
  have chain (f : E⸨X⸩) : LaurentSeries.derivative L (J f) = J (LaurentSeries.derivative E f)*δ := by
    change LaurentSeries.derivative L (laurentSubst q q0 q1 _) = _
    rw [sub_chain,mapped_derivative]; rfl
  have dc : (PowerSeries.derivative q).constantCoeff = μ := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_derivative]
    simpa using linear
  have hdlt := ps_zero_order (PowerSeries.derivative q) (dc.trans_ne hd.1)
  have dn : δ ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hdlt.2.trans_ne (dc.trans_ne hd.1))
  have θo := coeffs_give_order 0 hn hθ.1
  have θn : θ ≠ 0 := fun h => hn (h ▸ HahnSeries.coeff_zero)
  have Jo : (J θ).order = θ.order := ((sub_scale q q0 q1 _).1).trans (mapped_order _)
  have Jc : (J θ).leadingCoeff = algebraMap E L (θ.coeff 0) := by
    change (laurentSubst q q0 q1 (seriesMap (algebraMap E L) θ)).leadingCoeff = _
    rw [(sub_scale q q0 q1 _).2,mapped_order,θo,zpow_zero,one_mul,mapped_lead,HahnSeries.leadingCoeff_eq,θo]
  have dord : δ.order=0 := hdlt.1
  have dlc : δ.leadingCoeff=μ := hdlt.2.trans dc
  let ω := J θ*δ^m
  have wo : ω.order=0 := by
    change (J θ*δ^m).order=0
    rw [HahnSeries.order_mul ((map_ne_zero J).mpr θn) (pow_ne_zero _ dn),
      Jo,θo,HahnSeries.order_pow,dord,nsmul_zero,add_zero]
  refine ⟨j,δ,?_,inC,chain,⟨fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hn.trans_eq wo.symm),?_⟩,?_⟩
  · intro a
    change laurentSubst q q0 q1 (seriesMap (algebraMap E L) (seriesMap (algebraMap F E) a.val)) = _
    rw [mapped_tower,agree]
  · let W := Submodule.span C (Set.range fun a : Fin m → C => ∏ i, LaurentSeries.derivative L (a i).val)
    apply Submodule.span_induction (p := fun z _ => J z*δ^m ∈ W) _ _ _ _ hθ.2
    · rintro _ ⟨a,rfl⟩
      let b (i : Fin m) : C := ⟨J (a i).val,inC (a i).property⟩
      have e : (∏ i, LaurentSeries.derivative L (b i).val) = J (∏ i, LaurentSeries.derivative E (a i).val)*δ^m := by
        simp only [b,chain,Finset.prod_mul_distrib,map_prod,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      exact e ▸ (Submodule.subset_span ⟨b,rfl⟩ : (∏ i, LaurentSeries.derivative L (b i).val) ∈ W)
    · simp
    · intro x y _ _ hx hy
      rw [map_add,add_mul]; exact W.add_mem hx hy
    · intro c x _ hx
      change J (c.val*x)*δ^m ∈ W
      rw [map_mul,mul_assoc]
      exact W.smul_mem (⟨J c.val,inC c.property⟩ : C) hx
  · change ω.coeff 0 = _
    rw [show ω.coeff 0 = ω.leadingCoeff by rw [HahnSeries.leadingCoeff_eq,wo]]
    change (J θ*δ^m).leadingCoeff = _
    rw [HahnSeries.leadingCoeff_mul,show (δ^m).leadingCoeff=δ.leadingCoeff^m from map_pow firstCoeff δ m,
      dlc,Jc,mul_comm]

/-- Pull an integral pluriform through an archive disc after changing its coefficient
field. Its degree-zero Laurent coefficient acquires precisely the m-th power of the disc scale. -/
theorem integralForm_disc_transport [NumberField E] [NumberField L] [NumberField F]
    {A : Subalgebra F F⸨X⸩} {g : ℕ} (hg : 0 < g) (w : FinitePlace L)
    (ι : A →ₐ[F] L⸨X⸩) {μ : L} (hd : IsDisc g w.1 ι μ)
    (m : ℕ) {θ : E⸨X⸩} (hθ : IsPluriform m (extend A E) θ) (hn : θ.coeff 0 ≠ 0)
    (H : IsIntegralForm m (extend A E) θ (finiteBelow E w).1) :
    ∃ ω : L⸨X⸩, IsPluriform m (imageSpan ι) ω ∧ IsIntegralForm m (imageSpan ι) ω w.1 ∧
      ω.coeff 0 = μ^m * algebraMap E L (θ.coeff 0) := by
  obtain ⟨j,δ,_,inC,chain,pf,coef⟩ := disc_pluriform_coordinates hg ι hd m hθ hn
  let J := j.toRingHom
  let A' := extend A E
  let C := imageSpan ι
  have const (c : E) : J (algebraMap E E⸨X⸩ c) = algebraMap L L⸨X⸩ (algebraMap E L c) :=
    (j.commutes c).trans (IsScalarTower.algebraMap_apply E L L⸨X⸩ c)
  have rat : Subfield.closure (A' : Set E⸨X⸩) ≤ (Subfield.closure (C : Set L⸨X⸩)).comap J := by
    exact Subfield.closure_le.mpr fun _ ha => Subfield.subset_closure (show J _ ∈ C from inC ha)
  refine ⟨j θ*δ^m,pf,?_,coef⟩
  intro V hV
  let O := V.comap J
  have hr (c : E) : algebraMap E E⸨X⸩ c ∈ O ↔ finiteBelow E w c ≤ 1 := by
    change J _ ∈ V ↔ _
    rw [const,hV]
    change w (algebraMap E L c) ≤ 1 ↔ finiteBelow E w c ≤ 1
    rw [finite_abs_over]
    apply pow_le_one_iff_of_nonneg (a := finiteBelow E w c) ((finiteBelow E w).1.nonneg c)
    exact (Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 E)) (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 E))).ne'
  obtain ⟨u,hu,le⟩ := H O hr
  refine ⟨J u,rat hu,?_⟩
  rw [←map_pow O.valuation] at le
  rw [←map_pow V.valuation]
  obtain ⟨b,hb⟩ := (O.valuation_le_iff _ _).mp le
  apply (V.valuation_le_iff _ _).mpr
  refine ⟨⟨J b.val,b.property⟩,?_⟩
  change J b.val * (LaurentSeries.derivative L (J u)/J u)^m = J θ*δ^m
  have ch : LaurentSeries.derivative L (J u) = J (LaurentSeries.derivative E u)*δ := chain u
  rw [ch,show J (LaurentSeries.derivative E u)*δ/J u = J (LaurentSeries.derivative E u/u)*δ by rw [map_div₀]; ring,
    mul_pow,←mul_assoc,←map_pow,←map_mul,hb]
end IntegralTransport

section WindowFractions
variable {L : Type} [Field L]

/-- The algebra generated by those functions whose coefficients lie in the closed unit ball.
At an infinite place the generators, after removing their finitely many negative powers,
are holomorphic on the open unit disc. -/
def windowAlgebra (v : AbsoluteValue L ℝ) (C : Subalgebra L L⸨X⸩) : Subalgebra L C :=
  Algebra.adjoin L {f : C | ∀ n, v (f.val.coeff n) ≤ 1}

/-- The full algebra admits one common window denominator for all its elements. Every
element also satisfies a monic polynomial over the window algebra. -/
theorem window_integral_common_denominator (g : ℕ) (hg : 0 < g) (C : Subalgebra L L⸨X⸩)
    (v : AbsoluteValue L ℝ) (hp : ∀ z ∈ C, z.order ≤ 0)
    (hw : ∀ k ∈ Set.Icc (2*g) (4*g), ∃ f ∈ C, f.order = -(k:ℤ) ∧ f.leadingCoeff = 1 ∧
      ∀ n, v (f.coeff n) ≤ 1) :
    (∀ x : C, IsIntegral (windowAlgebra v C) x) ∧
    ∃ d : windowAlgebra v C, d ≠ 0 ∧ ∀ x : C, d.val*x ∈ windowAlgebra v C := by
  classical
  let T := windowAlgebra v C
  have p (x:C) : x.val.order ≤ 0 := hp _ x.property
  have large (k : ℕ) (hk : k ∈ Set.Icc (2*g) (2*(2*g))) :
      ∃ a : T, a.val.val.order = -(k:ℤ) := by
    obtain ⟨f,hf,ho,-,hc⟩ := hw k ⟨hk.1,by have := hk.2; omega⟩
    exact ⟨⟨⟨f,hf⟩,Algebra.subset_adjoin hc⟩,ho⟩
  have hN : 0 < 2*g := by omega
  have rel := integral_and_denominator C p hN T large
  refine ⟨fun a => (rel a).1,?_⟩
  obtain ⟨S,hS⟩ := finite_complement C p T (all_large_poles C hN T large)
  choose d nz numerator using fun a : C => (rel a).2
  let D : T := ∏ a ∈ S, d a
  have non : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => nz a
  refine ⟨D,non,?_⟩
  let U := T.toSubmodule.comap (LinearMap.mul L C D.val)
  have ht : T.toSubmodule ≤ U := fun z hz => T.mul_mem D.property hz
  have hs : Submodule.span L (S : Set C) ≤ U := by
    apply Submodule.span_le.mpr
    intro a ha
    let b : T := ∏ i ∈ S.erase a, d i
    have eq : D = b*d a := (Finset.prod_erase_mul S d ha).symm
    change D.val*a ∈ T
    rw [eq]
    change b.val*(d a).val*a ∈ T
    rw [mul_assoc]; exact T.mul_mem b.property (numerator a)
  exact fun x => (sup_le ht hs) (x:=x) (hS ▸ Submodule.mem_top)
end WindowFractions

section WindowAnalysis
open Set Metric
open scoped ENNReal

/-- The sum of the normalized Taylor coefficients of a window function. -/
def windowValue (a : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n, a n*z^n

/-- A bounded window converges holomorphically throughout the open unit disc. -/
theorem analytic_windowValue (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    AnalyticOnNhd ℂ (windowValue a) (ball 0 1) := by
  let P := FormalMultilinearSeries.ofScalars ℂ a
  have rad : (1 : ℝ≥0∞) ≤ P.radius := by
    apply P.le_radius_of_bound (r:=1) 1
    intro n
    simp [P,ha]
  have eq : P.sum = windowValue a := by
    funext z
    simpa only [P,FormalMultilinearSeries.ofScalarsSum,windowValue,smul_eq_mul] using FormalMultilinearSeries.ofScalars_sum_eq a z
  rw [←eq]
  apply (P.hasFPowerSeriesOnBall (zero_lt_one.trans_le rad)).analyticOnNhd.mono
  intro z hz
  apply lt_of_lt_of_le _ rad
  change z ∈ eball (0:ℂ) 1
  rwa [←ENNReal.ofReal_one,Metric.eball_ofReal]

private theorem window_lipschitz (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) {z w : ℂ}
    (hz : ‖z‖ ≤ 1/16) (hw : ‖w‖ ≤ 1/16) :
    ‖windowValue a z-windowValue a w‖ ≤ 2*‖z-w‖ := by
  let r := (1/16:ℝ)
  let s := (1/8:ℝ)
  have gr := summable_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num : r < 1)
  have gs := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ s) (by norm_num : s < 1)
  have summ (v : ℂ) (hv : ‖v‖ ≤ r) : Summable (fun n => a n*v^n) := by
    refine gr.of_norm_bounded fun n => ?_
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (ha _)).trans (pow_le_pow_left₀ (norm_nonneg _) hv n)
  let tail (v : ℂ) (n : ℕ) := a (n+1)*v^(n+1)
  have st (v : ℂ) (hv : ‖v‖ ≤ r) : Summable (tail v) := (summable_nat_add_iff 1).mpr (summ v hv)
  have decomp (v : ℂ) (hv : ‖v‖ ≤ r) : windowValue a v = a 0 + ∑' n, tail v n := by
    simpa [windowValue,tail] using (summ v hv).tsum_eq_zero_add
  have pd (n : ℕ) : ‖z^(n+1)-w^(n+1)‖ ≤ s^n*‖z-w‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have wp : ‖w‖^(n+1) ≤ s^n*r := by
        rw [pow_succ]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) (hw.trans (by norm_num [s])) n) hw (norm_nonneg w) (by positivity)
      calc
        _ = ‖z*(z^(n+1)-w^(n+1))+(z-w)*w^(n+1)‖ := by congr 1; ring
        _ ≤ ‖z‖*‖z^(n+1)-w^(n+1)‖+‖z-w‖*‖w‖^(n+1) := by simpa only [norm_mul,norm_pow] using norm_add_le (z*(z^(n+1)-w^(n+1))) ((z-w)*w^(n+1))
        _ ≤ r*(s^n*‖z-w‖)+‖z-w‖*(s^n*r) := by gcongr
        _ = _ := by rw [pow_succ]; dsimp [r,s]; ring
  rw [decomp z hz,decomp w hw,add_sub_add_left_eq_sub,←(st z hz).tsum_sub (st w hw)]
  calc
    _ ≤ (1-s)⁻¹*‖z-w‖ := by
      apply tsum_of_norm_bounded (gs.mul_right ‖z-w‖)
      intro n
      dsimp only [tail]
      rw [←mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans (pd n)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [s]) (norm_nonneg _)

private theorem window_norm_bounds (a : ℕ → ℂ) (h0 : a 0=1) (ha : ∀ n, ‖a n‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1/16) : 7/8 ≤ ‖windowValue a z‖ ∧ ‖windowValue a z‖ ≤ 2 := by
  have at0 : windowValue a 0=1 := by
    rw [windowValue,tsum_eq_single 0,h0]; simp
    intro n hn; simp [zero_pow hn]
  have lip := window_lipschitz a ha hz (w:=0) (by norm_num)
  rw [at0,sub_zero] at lip
  have hi := norm_sub_norm_le (windowValue a z) 1
  have lo := norm_sub_norm_le 1 (windowValue a z)
  rw [norm_sub_rev] at lo
  simp only [norm_one] at hi lo
  constructor <;> linarith

/-- Ratios of two normalized monic windows separate points of the closed disc of radius
1/16. The proof estimates differences directly by geometric series. -/
theorem monic_window_ratio_injective (a b : ℕ → ℂ) (a0 : a 0=1) (b0 : b 0=1)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
    InjOn (fun z => z*windowValue a z/windowValue b z) (closedBall 0 (1/16:ℝ)) := by
  intro z hz w hw he
  have zn : ‖z‖ ≤ 1/16 := by simpa using hz
  have wn : ‖w‖ ≤ 1/16 := by simpa using hw
  obtain ⟨azl,az⟩ := window_norm_bounds a a0 ha zn
  obtain ⟨bzl,bz⟩ := window_norm_bounds b b0 hb zn
  obtain ⟨bwl,_⟩ := window_norm_bounds b b0 hb wn
  have bnz := norm_pos_iff.mp ((by norm_num : (0:ℝ)<7/8).trans_le bzl)
  have bnw := norm_pos_iff.mp ((by norm_num : (0:ℝ)<7/8).trans_le bwl)
  have cross := (div_eq_div_iff bnz bnw).mp he
  let A := windowValue a
  let B := windowValue b
  have e : (z-w)*A z*B w = w*((A w-A z)*B z + A z*(B z-B w)) := by
    change z*A z*B w=w*A w*B z at cross
    linear_combination cross
  have al := window_lipschitz a ha wn zn
  rw [norm_sub_rev w z] at al
  have bl := window_lipschitz b hb zn wn
  have bound : ‖z-w‖*(7/8)*(7/8) ≤ (1/16)*(2*‖z-w‖*2+2*(2*‖z-w‖)) := calc
    _ ≤ ‖z-w‖*‖A z‖*‖B w‖ := by gcongr
    _ = ‖w‖*‖(A w-A z)*B z + A z*(B z-B w)‖ := by simpa only [norm_mul] using congrArg norm e
    _ ≤ ‖w‖*(‖A w-A z‖*‖B z‖ + ‖A z‖*‖B z-B w‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [norm_mul] using norm_add_le ((A w-A z)*B z) (A z*(B z-B w))
    _ ≤ _ := by dsimp only [A,B]; gcongr
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith only [bound]) (norm_nonneg _)))
end WindowAnalysis

section ArchiveWindowRatio
open Set Metric

/-- The positive-genus archive window supplies the consecutive pole orders whose ratio
separates all complex points of the radius-1/16 parameter disc. -/
theorem arch_window_separation {L : Type} [Field L] {C : Subalgebra L L⸨X⸩} (σ : L →+* ℂ)
    (g : ℕ) (hg : 0 < g)
    (hw : ∀ k ∈ Set.Icc (2*g) (4*g), ∃ f ∈ C, f.order = -(k:ℤ) ∧ f.leadingCoeff = 1 ∧
      ∀ n, ‖σ (f.coeff n)‖ ≤ 1) :
    ∃ p ∈ C, ∃ q ∈ C, p.order = -((2*g:ℕ):ℤ) ∧ q.order = -((2*g+1:ℕ):ℤ) ∧
      let P := windowValue (fun n : ℕ => σ (p.coeff (p.order+n)))
      let Q := windowValue (fun n : ℕ => σ (q.coeff (q.order+n)))
      AnalyticOnNhd ℂ P (ball 0 1) ∧ AnalyticOnNhd ℂ Q (ball 0 1) ∧
      (∀ z ∈ closedBall (0:ℂ) (1/16:ℝ), Q z ≠ 0) ∧
      InjOn (fun z => z*P z/Q z) (closedBall (0:ℂ) (1/16:ℝ)) := by
  obtain ⟨p,hp,po,pl,pb⟩ := hw (2*g) ⟨le_rfl,by omega⟩
  obtain ⟨q,hq,qo,ql,qb⟩ := hw (2*g+1) ⟨by omega,by omega⟩
  let a (n : ℕ) := σ (p.coeff (p.order+n))
  let b (n : ℕ) := σ (q.coeff (q.order+n))
  have a0 : a 0 = 1 := by dsimp [a]; rw [add_zero,←HahnSeries.leadingCoeff_eq,pl,map_one]
  have b0 : b 0 = 1 := by dsimp [b]; rw [add_zero,←HahnSeries.leadingCoeff_eq,ql,map_one]
  have ha (n) : ‖a n‖ ≤ 1 := pb _
  have hb (n) : ‖b n‖ ≤ 1 := qb _
  refine ⟨p,hp,q,hq,po,qo,analytic_windowValue a ha,analytic_windowValue b hb,?_,monic_window_ratio_injective a b a0 b0 ha hb⟩
  intro z hz
  have he := (window_norm_bounds b b0 hb (show ‖z‖ ≤ 1/16 by simpa using hz)).1
  exact norm_pos_iff.mp ((by norm_num : (0:ℝ)<7/8).trans_le he)
end ArchiveWindowRatio

section ChartArea
open Real MeasureTheory Set Filter Metric
open scoped Real Topology ENNReal
private theorem mean_power {f : ℂ → ℂ} {r p : ℝ} (hr : 0<r) (hp : 0<p)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (h0 : f 0≠0)
    (hn : ∀ z ∈ sphere (0:ℂ) r, f z≠0) :
    ‖f 0‖^p ≤ circleAverage (fun z => ‖f z‖^p) 0 r := by
  let l := fun z => Real.log ‖f z‖
  let A₀ := ‖f 0‖^p
  have hA : 0<A₀ := Real.rpow_pos_of_pos (norm_pos_iff.mpr h0) _
  have J := (show AnalyticOnNhd ℂ f (closedBall 0 |r|) by simpa [abs_of_pos hr] using hf).circleAverage_log_norm hr.ne' h0
  have jpos : l 0≤circleAverage l 0 r := by
    change Real.log ‖f 0‖ ≤ circleAverage (fun z => Real.log ‖f z‖) 0 r
    rw [J]; apply le_add_of_nonneg_left
    classical
    by_cases fin : (Function.support (fun z : ℂ => ((MeromorphicOn.divisor f (closedBall 0 |r|)) z : ℝ)*
        Real.log (r*‖0-z‖⁻¹))).Finite
    · rw [finsum_eq_sum _ fin]
      apply Finset.sum_nonneg
      intro z _
      by_cases h : z∈closedBall (0:ℂ) r
      · by_cases e : z=0
        · subst z; simp
        · have hz : 0<‖z‖ := norm_pos_iff.mpr e
          have bd : ‖z‖≤r := by simpa using h
          rw [abs_of_pos hr]
          have v := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf z
          apply mul_nonneg (by exact_mod_cast v) (Real.log_nonneg ?_)
          rw [zero_sub,norm_neg,←div_eq_mul_inv,one_le_div hz]; exact bd
      · have hz : z ∉ closedBall (0:ℂ) |r| := by simpa only [abs_of_pos hr] using h
        have he := Function.locallyFinsuppWithin.apply_eq_zero_of_notMem (MeromorphicOn.divisor f (closedBall 0 |r|)) hz
        simp only [he,Int.cast_zero,zero_mul,le_refl]
    · rw [finsum_of_infinite_support fin]
  have cont := hf.continuousOn.mono (sphere_subset_closedBall (x:=0) (ε:=r))
  have il : CircleIntegrable l 0 r := ((cont.norm).log (fun z hz => norm_ne_zero_iff.mpr (hn z hz))).circleIntegrable hr.le
  have ip : CircleIntegrable (fun z => ‖f z‖^p) 0 r :=
    (cont.norm.rpow_const (fun _ _ => Or.inr hp.le)).circleIntegrable hr.le
  let T := fun z => A₀+(A₀*p)*(l z-l 0)
  have iT : CircleIntegrable T 0 r := (circleIntegrable_const ..).add
    ((il.sub (circleIntegrable_const ..)).const_smul (a := A₀*p))
  have mono := circleAverage_mono iT ip (fun z hz => show T z≤‖f z‖^p by
    have nz := norm_pos_iff.mpr (hn z (abs_of_pos hr ▸ hz))
    have eq : Real.exp (p*(l z-l 0)) = ‖f z‖^p/A₀ := by
      rw [mul_sub,Real.exp_sub]; dsimp [l,A₀]; rw [mul_comm p,mul_comm p,←Real.rpow_def_of_pos nz,
        ←Real.rpow_def_of_pos (norm_pos_iff.mpr h0)]
    have low := Real.add_one_le_exp (p*(l z-l 0))
    rw [eq,le_div_iff₀ hA] at low
    dsimp [T]; linarith)
  have avg : circleAverage T 0 r = A₀+A₀*p*(circleAverage l 0 r-l 0) := by
    change circleAverage ((fun _ : ℂ => A₀) + (A₀*p) • (l-(fun _ => l 0))) 0 r = _
    rw [circleAverage_add (circleIntegrable_const ..) ((il.sub (circleIntegrable_const ..)).const_smul (a := A₀*p)),
      circleAverage_const,circleAverage_smul,circleAverage_sub il (circleIntegrable_const ..),circleAverage_const,smul_eq_mul]
  rw [avg] at mono
  exact (le_add_of_nonneg_right (mul_nonneg (mul_pos hA hp).le (sub_nonneg.mpr jpos))).trans mono

private theorem polar_order {f g : ℂ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (H : ∀ᵐ r : ℝ, 0<r → (∫⁻ t : ℝ in Ioo (-π) π, f (circleMap 0 r t)) ≤
      ∫⁻ t : ℝ in Ioo (-π) π, g (circleMap 0 r t)) : (∫⁻ z, f z) ≤ ∫⁻ z, g z := by
  have form (F : ℂ → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ z, F z) = ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal r * (∫⁻ t : ℝ in Ioo (-π) π, F (circleMap 0 r t)) := by
    rw [← Complex.lintegral_comp_polarCoord_symm]
    change (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * F (Complex.polarCoord.symm p)) = _
    have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * F (Complex.polarCoord.symm p)) :=
      (by apply Measurable.mul (by fun_prop); apply hF.comp; change Measurable (fun t : ℝ × ℝ => Complex.polarCoord.symm t); simp_rw [Complex.polarCoord_symm_apply]; fun_prop)
    rw [show (volume : Measure (ℝ×ℝ))=volume.prod volume from rfl, setLIntegral_prod _ hmeas.aemeasurable]
    apply setLIntegral_congr_fun measurableSet_Ioi; intro r _
    dsimp only
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioo; intro t _
    simp [Complex.polarCoord_symm_apply,circleMap,Complex.exp_mul_I]
  rw [form _ hf,form _ hg]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae H,ae_restrict_mem measurableSet_Ioi] with r hr hpos
  exact mul_le_mul_right (hr hpos) _

private theorem disk_mean {f : ℂ → ℂ} (R p : ℝ) (hR : 0<R) (hp : 0<p)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (h0 : f 0≠0) (bad : Set ℂ) (hb : bad.Finite)
    (nz : ∀ z ∈ ball (0:ℂ) R, z ∉ bad → f z≠0) :
    ENNReal.ofReal (π*R^2*‖f 0‖^p) ≤ ∫⁻ z in ball (0:ℂ) R, ‖f z‖ₑ^p := by
  classical
  let B := ball (0:ℂ) R
  let C := ‖f 0‖^p
  let G := fun z => ‖f z‖^p
  have non (z) : 0≤G z := Real.rpow_nonneg (norm_nonneg _) _
  have hc : ContinuousOn G (closedBall 0 R) := hf.continuousOn.norm.rpow_const (fun _ _ => Or.inr hp.le)
  have mg : Measurable (B.indicator (fun z => ENNReal.ofReal (G z))) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (hc.mono ball_subset_closedBall)).measurable_piecewise continuousOn_const measurableSet_ball
  have root : ∀ᵐ r : ℝ, r∉ (fun z : ℂ => ‖z‖) '' bad :=
    compl_mem_ae_iff.mpr ((hb.image _).measure_zero volume)
  have cmp := polar_order (measurable_const.indicator measurableSet_ball) mg (f:=B.indicator (fun _ => ENNReal.ofReal C)) (by
    filter_upwards [root] with r hbad
    intro hr
    have inc (t : ℝ) : circleMap 0 r t∈B ↔ r<R := by simp [B,abs_of_pos hr]
    by_cases small : r<R
    · have mean := mean_power hr hp (hf.mono (closedBall_subset_closedBall small.le)) h0 (fun z hz => nz z
        (sphere_subset_ball small hz) (fun he => hbad ⟨z,he,by simpa using hz⟩))
      have ic : Continuous (fun t : ℝ => G (circleMap 0 r t)) :=
        (hc.comp_continuous (continuous_circleMap ..) (fun t => ball_subset_closedBall ((inc t).mpr small)))
      have he := Real.circleAverage_eq_integral_add (f:=G) (c:=0) (R:=r) (-π)
      rw [intervalIntegral.integral_comp_add_right (fun t => G (circleMap 0 r t))] at he
      change C ≤ circleAverage G 0 r at mean
      rw [he,smul_eq_mul,inv_mul_eq_div,le_div_iff₀ two_pi_pos] at mean
      have angle : C*(2*π) ≤ ∫ t in Ioo (-π) π, G (circleMap 0 r t) := by
        rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith [pi_pos] : -π≤π)]
        simpa only [zero_add,show 2*π+-π=π by ring] using mean
      simp only [Set.indicator_of_mem ((inc _).mpr small)]
      rw [←ofReal_integral_eq_lintegral_ofReal (ic.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (.of_forall fun t => non _),setLIntegral_const,Real.volume_Ioo,←ENNReal.ofReal_mul (non 0)]
      exact ENNReal.ofReal_le_ofReal (by simpa only [sub_neg_eq_add,←two_mul] using angle)
    · simp only [Set.indicator_of_notMem (fun h => small ((inc _).mp h)),lintegral_zero,le_refl])
  rw [lintegral_indicator measurableSet_ball,lintegral_indicator measurableSet_ball,setLIntegral_const,
    Complex.volume_ball] at cmp
  have measure : volume B=ENNReal.ofReal (π*R^2) := by
    rw [Complex.volume_ball,ENNReal.ofReal_mul pi_pos.le,ENNReal.ofReal_pow hR.le,mul_comm,←NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]
  calc
    _ = ENNReal.ofReal C * volume B := by rw [measure,← ENNReal.ofReal_mul (non 0)]; congr 1; ring
    _ ≤ ∫⁻ z in B, ENNReal.ofReal (G z) := by simpa only [B,Complex.volume_ball] using cmp
    _ = _ := by apply setLIntegral_congr_fun measurableSet_ball; intro z _; change ENNReal.ofReal (‖f z‖^p) = ‖f z‖ₑ^p
                rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

private theorem complex_chart_jacobian {f d : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasDerivAt f (d x) x) (hi : InjOn f s) (g : ℂ → ℝ≥0∞) :
    ∫⁻ t in f '' s, g t = ∫⁻ x in s, ENNReal.ofReal (‖d x‖^2)*g (f x) := by
  let L := fun x => (ContinuousLinearMap.toSpanSingleton ℂ (d x)).restrictScalars ℝ
  have D (x : ℂ) (hx : x ∈ s) : HasFDerivWithinAt f (L x) s x :=
    ((hd x hx).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs D hi]
  apply setLIntegral_congr_fun hs
  intro x _
  have he : (L x).det=‖d x‖^2 := by
    change LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℂ (d x)).toLinearMap.restrictScalars ℝ) = _
    rw [LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
    change Complex.normSq ((ContinuousLinearMap.toSpanSingleton ℂ (d x)).det)=_
    rw [ContinuousLinearMap.det_toSpanSingleton,Complex.normSq_eq_norm_sq]
  dsimp only
  rw [he,abs_of_nonneg (sq_nonneg _)]

private theorem tsum_lintegral_lower (G : ℕ → ℂ → ℝ≥0∞) :
    ∑' n, ∫⁻ t, G n t ≤ ∫⁻ t, ∑' n, G n t := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  have b : ∑ i ∈ Finset.range n, ∫⁻ t, G i t ≤ ∫⁻ t, ∑ i ∈ Finset.range n, G i t := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact (add_le_add ih (le_refl _)).trans (le_lintegral_add _ _)
  exact b.trans (lintegral_mono fun _ => ENNReal.sum_le_tsum _)

/-- Counting all branches gives at least the integral in each source chart.
The weights in the fibres may be arbitrary nonnegative functions. -/
private theorem sheet_area {f d : ℂ → ℂ} (s : Set ℂ) (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasStrictDerivAt f (d x) x ∧ d x ≠ 0) (w : ℂ → ℝ≥0∞) :
    (∫⁻ x in s, ENNReal.ofReal (‖d x‖^2)*w x) ≤
      ∫⁻ t : ℂ, ∑' x : {x : ℂ // x∈s ∧ f x=t}, w x := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|hse
  · simp
  let : Nonempty s := hse.to_subtype
  have localInj (x : s) : ∃ U : Set ℂ, IsOpen U ∧ x.val ∈ U ∧ InjOn f U := by
    let D := hd x x.property
    have loc := D.1.eventually_left_inverse D.2
    obtain ⟨U,hu,ho,hx⟩ := _root_.mem_nhds_iff.mp loc
    exact ⟨U,ho,hx,fun a ha b hb e => (hu ha).symm.trans ((congrArg _ e).trans (hu hb))⟩
  choose U openU hU injU using localInj
  obtain ⟨seq,cover⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover U openU
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hU _⟩)
  let V := fun n => U (seq n) ∩ s
  let P := disjointed V
  have mP (n : ℕ) : MeasurableSet (P n) := MeasurableSet.disjointed (fun i => (openU _).measurableSet.inter hs) n
  have sub (n : ℕ) : P n ⊆ V n := disjointed_subset _ _
  have inc (n : ℕ) : P n ⊆ s := (sub n).trans inter_subset_right
  have inj (n : ℕ) : InjOn f (P n) := (injU _).mono ((sub n).trans inter_subset_left)
  have cov : (⋃ n, P n) = s := by
    rw [show P=disjointed V from rfl,iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_right) ?_
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp (cover hx)
    exact mem_iUnion.mpr ⟨n,hn,hx⟩
  let G := fun (n : ℕ) (t : ℂ) => ∑' x : {x : ℂ // x∈P n ∧ f x=t}, w x
  have row (n : ℕ) : (∫⁻ x in P n, ENNReal.ofReal (‖d x‖^2)*w x) ≤ ∫⁻ t, G n t := by
    apply le_trans _ (setLIntegral_le_lintegral (f '' P n) (G n))
    rw [complex_chart_jacobian (mP n) (fun x hx => (hd x (inc n hx)).1.hasDerivAt) (inj n)]
    apply le_of_eq
    apply setLIntegral_congr_fun (mP n)
    intro x hx
    dsimp only
    congr 1
    let q : {z : ℂ // z∈P n ∧ f z=f x} := ⟨x,hx,rfl⟩
    have all (z : {z : ℂ // z∈P n ∧ f z=f x}) : z=q := Subtype.ext (inj n z.property.1 hx z.property.2)
    change w x = ∑' z : {z : ℂ // z∈P n ∧ f z=f x}, w z
    symm
    exact tsum_eq_single q fun z h => (h (all z)).elim
  calc
    _ = ∑' n, ∫⁻ x in P n, ENNReal.ofReal (‖d x‖^2)*w x := by
      conv_lhs => rw [← cov]
      exact lintegral_iUnion mP (disjoint_disjointed V) _
    _ ≤ ∑' n, ∫⁻ t, G n t := ENNReal.tsum_le_tsum row
    _ ≤ ∫⁻ t, ∑' n, G n t := tsum_lintegral_lower G
    _ ≤ _ := by
      apply lintegral_mono
      intro t
      let lift : (Σ n, {x : ℂ // x∈P n ∧ f x=t}) → {x : ℂ // x∈s ∧ f x=t} :=
        fun ⟨n,x⟩ => ⟨x.val,inc n x.property.1,x.property.2⟩
      have injLift : Function.Injective lift := by
        rintro ⟨n,x⟩ ⟨k,y⟩ eq
        have ex : x.val=y.val := congrArg Subtype.val eq
        have nk : n=k := by
          by_contra h
          exact disjoint_left.mp (disjoint_disjointed V h) x.property.1 (ex ▸ y.property.1)
        subst k
        congr 1
        exact Subtype.ext ex
      dsimp only [G]
      rw [← ENNReal.tsum_sigma]
      exact ENNReal.tsum_comp_le_tsum_of_injective injLift (fun x => w x)

/-- Once an injective disc of characters realizes a Laurent form holomorphically, the
archive's fibre integral dominates its central value with the ordinary planar area factor.
Only the characters must separate points. The mass parameter can have multiple sheets. -/
theorem mass_lower_of_holomorphic_chart {E R : Type} [Field E] [CommRing R] [Algebra E R]
    (σ : E →+* ℂ) (m : ℕ) (hm : 0 < m) (radius : ℝ) (hr : 0 < radius)
    (φ a b : R) (χ : ℂ → (R →+* ℂ)) (f d : ℂ → ℂ) (bad : Set ℂ) (hb : bad.Finite)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 radius)) (hn : f 0 ≠ 0)
    (hfz : ∀ z ∈ ball (0:ℂ) radius, z ∉ bad → f z ≠ 0)
    (hi : InjOn χ (ball (0:ℂ) radius \ bad))
    (hχ : ∀ z ∈ ball (0:ℂ) radius \ bad, (χ z).comp (algebraMap E R) = σ)
    (hd : ∀ z ∈ ball (0:ℂ) radius \ bad, HasStrictDerivAt (fun t => χ t φ) (d z) z ∧ d z ≠ 0)
    (hrel : ∀ z ∈ ball (0:ℂ) radius \ bad, χ z b ≠ 0 ∧ χ z b * f z = χ z a * (d z)^m) :
    ENNReal.ofReal (π*radius^2*‖f 0‖^(2/(m:ℝ))) ≤
      ∫⁻ t : ℂ, ∑' x : {x : R →+* ℂ // x.comp (algebraMap E R) = σ ∧ x φ = t},
        ‖x.val a / x.val b‖ₑ ^ (2/(m:ℝ)) := by
  classical
  let B := ball (0:ℂ) radius
  let S := B \ bad
  let W (c : R →+* ℂ) := ‖c a/c b‖ₑ^(2/(m:ℝ))
  have ms : MeasurableSet S := measurableSet_ball.diff hb.measurableSet
  have full : B =ᵐ[volume] S := by
    filter_upwards [compl_mem_ae_iff.mpr (hb.measure_zero volume)] with z hz
    apply propext
    exact ⟨fun h => ⟨h,hz⟩,And.left⟩
  have hmean := disk_mean radius (2/(m:ℝ)) hr (by positivity) hf hn bad hb hfz
  have jac := sheet_area S ms hd (fun z => W (χ z))
  have power (z : ℂ) (hz : z ∈ S) : ENNReal.ofReal (‖d z‖^2)*W (χ z) = ‖f z‖ₑ^(2/(m:ℝ)) := by
    have rel : (χ z a/χ z b) * (d z)^m = f z := by
      rw [div_mul_eq_mul_div,div_eq_iff (hrel z hz).1,mul_comm (f z)]
      exact (hrel z hz).2.symm
    have eq := congrArg (fun w : ℂ => ‖w‖^(2/(m:ℝ))) rel
    simp only [norm_mul,norm_pow,Real.mul_rpow (norm_nonneg _) (pow_nonneg (norm_nonneg _) _),
      ←Real.rpow_natCast_mul (norm_nonneg _),show (m:ℝ)*(2/m)=2 by
        have ne : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
        field_simp,Real.rpow_two] at eq
    dsimp only [W]
    rw [←ofReal_norm,←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),←ENNReal.ofReal_mul (sq_nonneg _),
      mul_comm,eq]
  calc
    _ ≤ ∫⁻ z in B, ‖f z‖ₑ^(2/(m:ℝ)) := hmean
    _ = ∫⁻ z in S, ENNReal.ofReal (‖d z‖^2)*W (χ z) := by
      rw [Measure.restrict_congr_set full]
      exact setLIntegral_congr_fun ms fun z hz => (power z hz).symm
    _ ≤ _ := jac
    _ ≤ _ := by
      apply lintegral_mono
      intro t
      let J (z : {z : ℂ // z∈S ∧ χ z φ=t}) :
          {x : R →+* ℂ // x.comp (algebraMap E R)=σ ∧ x φ=t} := ⟨χ z.val,hχ _ z.property.1,z.property.2⟩
      have inj : Function.Injective J := fun x y he =>
        Subtype.ext (hi x.property.1 y.property.1 (congrArg Subtype.val he))
      exact ENNReal.tsum_comp_le_tsum_of_injective inj (fun x => W x.val)

end ChartArea

section ComplexArea
open MeasureTheory
open scoped ENNReal
attribute [local instance] seriesTower

/-- Disc mean-value and area comparison for the mass counted over algebra homomorphisms.
Everything is expressed in the disc coordinate. The bounded, monic window gives the radius
1/16. The right-hand side is the mass integral for the given presentation of the form. -/
def ArchimedeanDiscArea : Prop :=
  ∀ (E L R : Type) [Field E] [Field L] [CommRing R] [Algebra E L] [Algebra E R]
    (σ : L →+* ℂ) (j : R →ₐ[E] L⸨X⸩) (g : ℕ), 0 < g →
    let C := Algebra.adjoin L (Set.range j)
    (∀ f ∈ C, f.order ≤ 0) →
    (∀ k ∈ Set.Icc (2*g) (4*g), ∃ f ∈ C, f.order = -(k:ℤ) ∧ f.leadingCoeff = 1 ∧
      ∀ n, ‖σ (f.coeff n)‖ ≤ 1) →
    ∀ (m : ℕ), 0 < m → ∀ (ω : L⸨X⸩), IsPluriform m C ω → ω.coeff 0 ≠ 0 →
    ∀ φ a b : R, j b ≠ 0 → j b * ω = j a * LaurentSeries.derivative L (j φ)^m →
    ENNReal.ofReal (Real.pi/256 * ‖σ (ω.coeff 0)‖ ^ (2/(m:ℝ))) ≤
      ∫⁻ T : ℂ, ∑' x : {x : R →+* ℂ // x.comp (algebraMap E R) = σ.comp (algebraMap E L) ∧ x φ = T},
        ‖x.val a / x.val b‖ₑ ^ (2/(m:ℝ))

/-- Algebraic scalar extension, coordinate transport and the archive mass presentation
reduce the archimedean place at a common embedding to one disc-coordinate area inequality. -/
private theorem arch_place_of_area (area : ArchimedeanDiscArea)
    {F P E L : Type} [Field F] [NumberField F] [Field P] [NumberField P] [Field E]
    [NumberField E] [Field L] [NumberField L] [Algebra F P] [Algebra F E] [Algebra F L]
    [Algebra P L] [Algebra E L] [IsScalarTower F P L] [IsScalarTower F E L]
    {g : ℕ} (hg : 0 < g) {A : Subalgebra F F⸨X⸩} (hp : ∀ f ∈ A, f.order ≤ 0)
    (σ : L →+* ℂ) (ι : A →ₐ[F] P⸨X⸩) {μ : P}
    (disc : IsDisc g (InfinitePlace.mk (σ.comp (algebraMap P L))).1 ι μ)
    (m : ℕ) (hm : 0 < m) {θ : E⸨X⸩} (pf : IsPluriform m (extend A E) θ)
    (nθ : θ.coeff 0 ≠ 0) (mass : HasUnitMass m (extend A E) θ (σ.comp (algebraMap E L))) :
    Real.pi/256*(InfinitePlace.mk (σ.comp (algebraMap P L)) μ)^2*
      (InfinitePlace.mk (σ.comp (algebraMap E L)) (θ.coeff 0))^(2/(m:ℝ)) ≤ 1 := by
  classical
  let i := (mapSeriesAlg (F:=F) (L:=L)).comp ι
  let ν := algebraMap P L μ
  have hd : IsDisc g (InfinitePlace.mk σ).1 i ν := lift_disc g (fun _ h => h) ι μ disc
  obtain ⟨J,δ,agree,inC,chain,pω,coef⟩ := disc_pluriform_coordinates hg i hd m pf nθ
  let R := extend A E
  let j := J.comp R.val
  let C := imageSpan i
  let ω := J θ*δ^m
  have eq : Algebra.adjoin L (Set.range j) = C := by
    apply le_antisymm
    · exact Algebra.adjoin_le (by rintro _ ⟨a,rfl⟩; exact inC a.property)
    · intro z hz
      let T := Algebra.adjoin L (Set.range j)
      change z ∈ Submodule.span L (Set.range i) at hz
      apply Submodule.span_induction (p := fun z _ => z ∈ T) _ _ _ _ hz
      · rintro _ ⟨a,rfl⟩
        let a' : R := ⟨seriesMap (algebraMap F E) a.val,Algebra.subset_adjoin ⟨a.val,a.property,rfl⟩⟩
        exact Algebra.subset_adjoin (show i a ∈ Set.range j from ⟨a',agree a⟩)
      · exact T.zero_mem
      · exact fun _ _ _ _ ha hb => T.add_mem ha hb
      · intro c a _ ha
        rw [scalar_mul_series]; exact T.mul_mem (T.algebraMap_mem c) ha
  obtain ⟨φ,a,b,bn,be,hmass⟩ := mass
  have jb : j b ≠ 0 := (map_ne_zero J).mpr (fun h => bn (Subtype.ext h))
  have je : j b * ω = j a * LaurentSeries.derivative L (j φ)^m := by
    change J b.val * (J θ*δ^m) = J a.val * LaurentSeries.derivative L (J φ.val)^m
    rw [chain,mul_pow,←mul_assoc,←mul_assoc,←map_pow,←map_mul,←map_mul,be]
  have nz : ω.coeff 0 ≠ 0 := coef.trans_ne (mul_ne_zero (pow_ne_zero _ hd.1) ((map_ne_zero _).mpr nθ))
  have ar := area E L R σ j g hg
  dsimp only at ar
  rw [eq] at ar
  have bound := (ar (fun z hz => disc_span_order_le i hp hd z hz) (fun k hk => hd.2.2 k hk)
    m hm ω pω nz φ a b jb je).trans hmass
  have hR : Real.pi/256 * ‖σ (ω.coeff 0)‖ ^ (2/(m:ℝ)) ≤ 1 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1)).mp (by simpa only [ENNReal.ofReal_one] using bound)
  change Real.pi/256 * ‖σ ν‖^2 * ‖σ (algebraMap E L (θ.coeff 0))‖ ^ (2/(m:ℝ)) ≤ 1
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [coef,map_mul,map_pow,norm_mul,norm_pow,Real.mul_rpow (by positivity) (norm_nonneg _),
    ←Real.rpow_natCast_mul (norm_nonneg _) ,show (m:ℝ)*(2/(m:ℝ)) = 2 by field_simp,Real.rpow_two,←mul_assoc] at hR
  exact hR

end ComplexArea

section Assembly
open SharpMordellConjecture.Arithmetic.SmoothCurve

private theorem common_extension (F P E : Type) [Field F] [NumberField F] [Field P] [NumberField P]
    [Field E] [NumberField E] [Algebra F P] [Algebra F E] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
      (_ : Algebra P L) (_ : Algebra E L), IsScalarTower F P L ∧ IsScalarTower F E L := by
  let M := AlgebraicClosure F
  let p : P →ₐ[F] M := IsAlgClosed.lift
  let e : E →ₐ[F] M := IsAlgClosed.lift
  let L := p.fieldRange ⊔ e.fieldRange
  have : FiniteDimensional F p.fieldRange :=
    Module.Finite.equiv p.equivFieldRange.toLinearEquiv
  have : FiniteDimensional F e.fieldRange :=
    Module.Finite.equiv e.equivFieldRange.toLinearEquiv
  have : FiniteDimensional F L := IntermediateField.finiteDimensional_sup p.fieldRange e.fieldRange
  have : NumberField L := NumberField.of_module_finite F L
  let p' : P →ₐ[F] L := p.codRestrict L.toSubalgebra fun x => (show p.fieldRange ≤ L from le_sup_left) ⟨x,rfl⟩
  let e' : E →ₐ[F] L := e.codRestrict L.toSubalgebra fun x => (show e.fieldRange ≤ L from le_sup_right) ⟨x,rfl⟩
  let _ := p'.toRingHom.toAlgebra
  let _ := e'.toRingHom.toAlgebra
  exact ⟨L, inferInstance, inferInstance, inferInstance, p'.toRingHom.toAlgebra, e'.toRingHom.toAlgebra,
    IsScalarTower.of_algebraMap_eq (fun x => (p'.commutes x).symm),
    IsScalarTower.of_algebraMap_eq (fun x => (e'.commutes x).symm)⟩

private theorem log_of_disc_area {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m : ℕ} (hm : 0 < m)
    (H : Real.pi/256*a^2*b^(2/(m:ℝ)) ≤ 1) :
    Real.log b ≤ -(m:ℝ)*Real.log a + m*(Real.log (256/Real.pi)/2) := by
  have hp := Real.pi_pos
  have ht := Real.log_le_log (by positivity) H
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div hp.ne' (by norm_num), Real.log_pow, Real.log_rpow hb, Real.log_one] at ht
  rw [Real.log_div (by norm_num) hp.ne']
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have := (mul_nonpos_of_nonneg_of_nonpos hm'.le ht)
  field_simp [hm'.ne'] at this
  norm_num at this
  linarith only [this]

/-- The full nonarchimedean inequality for R on the original form and independent
number-field extensions, at each place of any common number field. -/
theorem finitePlace_disc_form_log_bound {F P E L : Type}
    [Field F] [NumberField F] [Field P] [NumberField P] [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra F P] [Algebra F E] [Algebra F L] [Algebra P L] [Algebra E L]
    [IsScalarTower F P L] [IsScalarTower F E L] {g : ℕ} (hg : 0 < g)
    {A : Subalgebra F F⸨X⸩} (hp : ∀ a ∈ A, a.order ≤ 0) (w : FinitePlace L)
    (j : A →ₐ[F] P⸨X⸩) {μ : P} (hj : IsDisc g (finiteBelow P w).1 j μ)
    (m : ℕ) {θ : E⸨X⸩} (hform : IsPluriform m (extend A E) θ) (hnz : θ.coeff 0 ≠ 0)
    (hint : IsIntegralForm m (extend A E) θ (finiteBelow E w).1) :
    Real.log (w (algebraMap E L (θ.coeff 0))) ≤ -(m:ℝ)*Real.log (w (algebraMap P L μ)) := by
  let i := (mapSeriesAlg (F := F) (L := L)).comp j
  have hi := isDisc_finite_baseChange g w j μ hj
  obtain ⟨ω, hw, wint, he⟩ := integralForm_disc_transport hg w i hi m hform hnz hint
  have hloc := integralForm_disc_image_coeff F L g hg A w i _ hp hi m hw wint 0
  rw [he, map_mul, map_pow] at hloc
  have ha : 0 < w (algebraMap P L μ) := w.1.pos ((map_ne_zero _).mpr hj.1)
  have hb : 0 < w (algebraMap E L (θ.coeff 0)) := w.1.pos ((map_ne_zero _).mpr hnz)
  have ht := Real.log_le_log (mul_pos (pow_pos ha _) hb) hloc
  rw [Real.log_mul (pow_pos ha _).ne' hb.ne', Real.log_pow, Real.log_one] at ht
  change Real.log (w (algebraMap E L (θ.coeff 0))) ≤ -(m:ℝ)*Real.log (w (algebraMap P L μ))
  linarith

/-- The ring estimate R from the single archimedean area comparison. -/
theorem ring_of_disc_area (area : ArchimedeanDiscArea)
    (g : ℕ) (hg : 0 < g) (F : Type) [Field F] [NumberField F] (A : Subalgebra F F⸨X⸩) (h : ℝ)
    (hp : ∀ a ∈ A, a.order ≤ 0) (H : HeightLe g A h)
    (E : Type) [Field E] [NumberField E] [Algebra F E] (m : ℕ) (hm : 0 < m) :
    FormsLe m (extend A E) (m * finrank F E * (h + (Real.log (256/Real.pi)/2) * finrank ℚ F)) := by
  classical
  obtain ⟨P, _, _, _, μ, ν, hμ, hν, hsν, hHt⟩ := H
  obtain ⟨L, _, _, _, _, _, _, _⟩ := common_extension F P E
  intro η θ hη hθ hsθ
  let c := Real.log (256/Real.pi)/2
  let u (v : InfinitePlace E) := Real.log (v ((η v).coeff 0))
  let a (v : InfinitePlace P) := Real.log (v (μ v))
  let f (v : FinitePlace E) := (θ v).coeff 0
  have hloc (σ : L →+* ℂ) :
      u (InfinitePlace.mk (σ.comp (algebraMap E L))) ≤
        -(m:ℝ)*a (InfinitePlace.mk (σ.comp (algebraMap P L))) + m*c := by
    let s := σ.comp (algebraMap P L)
    let t := σ.comp (algebraMap E L)
    let p := InfinitePlace.mk s
    let v := InfinitePlace.mk t
    obtain ⟨j, hj⟩ := hμ p
    exact log_of_disc_area (p.1.pos hj.1) (v.1.pos (hη v).2.1) hm
      (arch_place_of_area area hg hp σ j hj m hm (hη v).1 (hη v).2.1 ((hη v).2.2 t rfl))
  have hlfin (w : FinitePlace L) :
      Real.log (w (algebraMap E L (f (finiteBelow E w)))) ≤
        -(m:ℝ)*Real.log (w (algebraMap P L (ν (finiteBelow P w)))) := by
    let p := finiteBelow P w
    let v := finiteBelow E w
    obtain ⟨j, hj⟩ := hν p
    exact finitePlace_disc_form_log_bound hg hp w j hj m (hθ v).1 (hθ v).2.1 (hθ v).2.2
  have af := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => hloc σ)
  rw [embedding_log_descent, Finset.sum_add_distrib, ← Finset.mul_sum, embedding_log_descent,
    Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul] at af
  have ff := finsum_le_finsum (log_pull_finite (L := L) f hsθ)
    ((log_pull_finite (L := L) ν hsν).subset (Function.support_mul_subset_right _ _)) hlfin
  rw [← mul_finsum, finite_log_descent (L := L) f hsθ, finite_log_descent (L := L) ν hsν] at ff
  have rank (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K L] [IsScalarTower F K L] :
      (finrank F K : ℝ)*finrank K L = finrank F L := by exact_mod_cast finrank_mul_finrank F K L
  have top : (finrank ℚ F : ℝ)*finrank F L = finrank ℚ L := by exact_mod_cast finrank_mul_finrank ℚ F L
  have pos : 0 < (finrank E L : ℝ) := by exact_mod_cast Module.finrank_pos
  change (∑ v : InfinitePlace E, v.mult * u v) + (∑ᶠ v : FinitePlace E, Real.log (v (f v))) ≤ _
  apply (le_of_mul_le_mul_left _ pos)
  calc
    _ = (finrank E L : ℝ)*(∑ v : InfinitePlace E, v.mult * u v) +
          (finrank E L : ℝ)*(∑ᶠ v : FinitePlace E, Real.log (v (f v))) := by ring
    _ ≤ _ := add_le_add af ff
    _ = (m:ℝ)*finrank P L*(-((∑ v : InfinitePlace P, v.mult*a v) + ∑ᶠ v : FinitePlace P, Real.log (v (ν v)))) +
        m*c*finrank ℚ L := by ring
    _ ≤ (m:ℝ)*finrank P L*(finrank F P*h) + m*c*finrank ℚ L :=
      add_le_add_left (mul_le_mul_of_nonneg_left hHt (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg (finrank P L)))) _
    _ = _ := by
      change _ = (finrank E L : ℝ)*((m:ℝ)*finrank F E*(h+c*finrank ℚ F))
      linear_combination (m*h)*(rank P) - (m*h+m*c*finrank ℚ F)*(rank E) - m*c*top
end Assembly

open SharpMordellConjecture.Arithmetic.SmoothCurve

section RegularOff
variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- No nonzero Laurent series of positive order is algebraic over the coefficient field. -/
private theorem not_integral_of_pos_order {s : k⸨X⸩} (hs : 0 < s.order) : ¬ IsIntegral k s := by
  intro hint
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  -- the subalgebra of series without negative coefficients
  let T : Subalgebra k k⸨X⸩ :=
    { carrier := {t | ∀ n : ℤ, n < 0 → t.coeff n = 0}
      mul_mem' := by
        intro a b ha hb n hn
        rw [HahnSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ij hij => ?_
        have hsum := (Finset.mem_antidiagonal.mp hij).2.2
        by_cases h1 : ij.1 < 0
        · rw [ha _ h1, zero_mul]
        · rw [hb _ (by omega), mul_zero]
      one_mem' := by
        intro n hn
        rw [HahnSeries.coeff_one, ite_eq_right (by omega)]
      add_mem' := by
        intro a b ha hb n hn
        rw [HahnSeries.coeff_add, ha n hn, hb n hn, add_zero]
      zero_mem' := fun n _ => HahnSeries.coeff_zero
      algebraMap_mem' := by
        intro c n hn
        rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)] }
  have hsT : s ∈ T := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hn.trans hs)
  have hinv : s⁻¹ ∈ T := hint.inv_mem hsT
  have hi0 : s⁻¹ ≠ 0 := inv_ne_zero hs0
  have hord : s.order + (s⁻¹).order = 0 := by
    rw [← HahnSeries.order_mul hs0 hi0, mul_inv_cancel₀ hs0, HahnSeries.order_one]
  have hlead : (s⁻¹).coeff (s⁻¹).order ≠ 0 := by
    rwa [← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_ne_zero]
  exact hlead (hinv _ (by omega))

/-- The generating set of `regularOff j` as a subalgebra of the function field. -/
private def regularFunctions (j : K →ₐ[k] k⸨X⸩) : Subalgebra k K where
  carrier := {f | ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∃ y ∈ P, (j y).order < 0) → f ∈ P}
  mul_mem' ha hb P h1 h2 := P.mul_mem _ _ (ha P h1 h2) (hb P h1 h2)
  one_mem' P _ _ := P.one_mem
  add_mem' ha hb P h1 h2 := P.add_mem _ _ (ha P h1 h2) (hb P h1 h2)
  zero_mem' P _ _ := P.zero_mem
  algebraMap_mem' c _ h1 _ := h1 c

/-- **`regularOff j` is the image of a subalgebra of the function field.** -/
theorem regularOff_eq_map (j : K →ₐ[k] k⸨X⸩) : regularOff j = (regularFunctions j).map j := by
  unfold regularOff
  rw [← Algebra.adjoin_eq (regularFunctions j), Algebra.adjoin_image]
  rfl

/-- **`regularOff j` is pointed: no element has positive order.**  A function regular away from the
point and vanishing at the point lies in every valuation ring of the function field over the
constants, so it is algebraic over the constants, and a Laurent series of positive order is not. -/
theorem regularOff_order_le (j : K →ₐ[k] k⸨X⸩) : ∀ f ∈ regularOff j, f.order ≤ 0 := by
  intro f hf
  rw [regularOff_eq_map] at hf
  obtain ⟨y, hy, rfl⟩ := hf
  by_contra hpos
  have hpos : 0 < (j y).order := not_le.mp hpos
  have hjy : j y ≠ 0 := by intro h; rw [h] at hpos; simp at hpos
  have hy0 : y ≠ 0 := by rintro rfl; exact hjy (map_zero j)
  refine not_integral_of_pos_order hpos ((isIntegral_algHom_iff j j.injective).mpr ?_)
  by_contra hni
  have hmem : y ∉ (integralClosure k K).toSubring := hni
  obtain ⟨V, hV, hyV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hmem
  refine hyV ?_
  have hk : ∀ a, algebraMap k K a ∈ V := fun a => hV ((integralClosure k K).algebraMap_mem a)
  by_cases hex : ∃ z ∈ V, (j z).order < 0
  · exact hy V hk hex
  · rcases V.mem_or_inv_mem y with h | h
    · exact h
    · exfalso
      refine hex ⟨y⁻¹, h, ?_⟩
      have hi0 : j y⁻¹ ≠ 0 := by rw [map_inv₀]; exact inv_ne_zero hjy
      have hord : (j y).order + (j y⁻¹).order = 0 := by
        rw [← HahnSeries.order_mul hjy hi0, ← map_mul, mul_inv_cancel₀ hy0, map_one,
          HahnSeries.order_one]
      omega

end RegularOff

/-- A forms bound can be weakened. -/
theorem formsLe_mono {F : Type} [Field F] [NumberField F] {m : ℕ} {A : Subalgebra F F⸨X⸩} {h h' : ℝ}
    (H : FormsLe m A h) (hh : h ≤ h') : FormsLe m A h' :=
  fun η θ h1 h2 h3 => (H η θ h1 h2 h3).trans hh

/-- The constant `½ log (256 / π)` of the paper proof of discs-bound-forms is at most `4`. -/
theorem half_log_const_le_four : Real.log (256 / Real.pi) / 2 ≤ 4 := by
  have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h1 : Real.log (256 / Real.pi) ≤ Real.log 256 :=
    Real.log_le_log (by positivity) (div_le_self (by norm_num) hπ)
  have h2 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h3 := Real.log_two_lt_d9
  linarith

namespace DiscAnalysis

open Filter Set Metric
open scoped Topology ENNReal

section TaylorGerms

abbrev K := ℂ⸨X⸩
abbrev U := ball (0:ℂ) 1
abbrev Hol (f : ℂ → ℂ) := AnalyticOnNhd ℂ f U
theorem center_mem : (0:ℂ) ∈ U := by norm_num [U]
/-- The ordinary Taylor series, including factorial denominators. -/
def taylorPS (f : ℂ → ℂ) (z : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f z / (n.factorial:ℂ)
/-- The Taylor series at the specified centre as an element of the Laurent field. -/
def jet (f : ℂ → ℂ) (z : ℂ) : K := (taylorPS f z : K)

theorem jet_coeff0 (f : ℂ → ℂ) (z : ℂ) : (jet f z).coeff 0 = f z := by
  simp [jet,taylorPS,PowerSeries.coeff_coe]

theorem jet_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : jet f z = jet g z := by
  apply congrArg (HahnSeries.ofPowerSeries ℤ ℂ)
  ext n
  simp only [taylorPS, PowerSeries.coeff_mk, h.iteratedDeriv_eq n]

theorem jet_const (c z : ℂ) : jet (fun _ => c) z = algebraMap ℂ K c := by
  rw [LaurentSeries.algebraMap_apply,←PowerSeries.coe_C]
  apply congrArg (HahnSeries.ofPowerSeries ℤ ℂ)
  ext n
  simp [taylorPS,PowerSeries.coeff_C,iteratedDeriv_const]
  split_ifs with h <;> simp_all

theorem jet_add {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    jet (f+g) z = jet f z + jet g z := by
  change _ = (HahnSeries.ofPowerSeries ℤ ℂ) (taylorPS f z) + (HahnSeries.ofPowerSeries ℤ ℂ) (taylorPS g z)
  rw [←map_add (HahnSeries.ofPowerSeries ℤ ℂ)]
  apply congrArg (HahnSeries.ofPowerSeries ℤ ℂ)
  ext n
  rw [map_add]
  simp [taylorPS,iteratedDeriv_add hf.contDiffAt hg.contDiffAt,add_div]

theorem jet_mul {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    jet (f*g) z = jet f z * jet g z := by
  change _ = (HahnSeries.ofPowerSeries ℤ ℂ) (taylorPS f z) * (HahnSeries.ofPowerSeries ℤ ℂ) (taylorPS g z)
  rw [←map_mul (HahnSeries.ofPowerSeries ℤ ℂ)]
  apply congrArg (HahnSeries.ofPowerSeries ℤ ℂ)
  ext n
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [taylorPS,PowerSeries.coeff_mk,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have h : (n.choose i:ℂ) * (i.factorial:ℂ) * ((n-i).factorial:ℂ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have h0 (l:ℕ) : (l.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  have hc : (n.choose i:ℂ)/n.factorial = 1/((i.factorial:ℂ)*(n-i).factorial) :=
    (div_eq_div_iff (h0 n) (mul_ne_zero (h0 i) (h0 (n-i)))).mpr (by simpa only [one_mul,mul_assoc] using h)
  calc
    _ = (n.choose i / (n.factorial:ℂ)) * (iteratedDeriv i f z * iteratedDeriv (n-i) g z) := by ring
    _ = _ := by rw [hc]; simp only [div_eq_mul_inv,mul_inv,one_mul]; ring

theorem jet_sub {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    jet (f-g) z = jet f z - jet g z := by
  apply eq_sub_of_add_eq
  rw [←jet_add (hf.sub hg) hg,sub_add_cancel]

theorem jet_pow (n : ℕ) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    jet (f^n) z = (jet f z)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact (jet_const 1 z).trans (map_one _)
  | succ n ih => rw [pow_succ,pow_succ,jet_mul (hf.pow _) hf,ih]

theorem jet_id_center (z : ℂ) : jet (fun t => t-z) z = (PowerSeries.X : PowerSeries ℂ) := by
  apply congrArg (HahnSeries.ofPowerSeries ℤ ℂ)
  ext n
  change (taylorPS (id - fun _ => z) z).coeff n = _
  have eq : jet (id - fun _ => z) z = jet id z - jet (fun _ => z) z := jet_sub analyticAt_id analyticAt_const
  have e : taylorPS (id - fun _ => z) z = taylorPS id z - taylorPS (fun _ => z) z :=
    HahnSeries.ofPowerSeries_injective (Γ:=ℤ) (by simpa only [jet, PowerSeries.coe_sub] using eq)
  rw [e,map_sub]
  simp [taylorPS,PowerSeries.coeff_X,iteratedDeriv_id,iteratedDeriv_const]
  split_ifs <;> simp_all

theorem jet_deriv (f : ℂ → ℂ) (z : ℂ) :
    jet (deriv f) z = LaurentSeries.derivative ℂ (jet f z) := by
  change _ = LaurentSeries.derivative ℂ ((taylorPS f z : PowerSeries ℂ) : K)
  rw [D_series]
  apply congrArg (HahnSeries.ofPowerSeries ℤ ℂ)
  ext n
  rw [PowerSeries.coeff_derivative]
  simp only [taylorPS,PowerSeries.coeff_mk,←iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
  have h : (n:ℂ)+1≠0 := by exact_mod_cast n.succ_ne_zero
  field_simp

theorem jet_inj_germ {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (he : jet f z = jet g z) : f =ᶠ[𝓝 z] g := by
  have e := HahnSeries.ofPowerSeries_injective he
  have ec (n : ℕ) : iteratedDeriv n f z / (n.factorial:ℂ) = iteratedDeriv n g z / n.factorial := by
    simpa only [taylorPS,PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) e
  have p := hf.hasFPowerSeriesAt.eventually_hasSum_sub
  have q := hg.hasFPowerSeriesAt.eventually_hasSum_sub
  filter_upwards [p,q] with w hw hw'
  have seq : (fun n : ℕ => iteratedDeriv n f z/(n.factorial:ℂ)) =
      (fun n : ℕ => iteratedDeriv n g z/(n.factorial:ℂ)) := funext ec
  rw [seq] at hw
  exact hw.unique hw'

theorem jet_identity {f g : ℂ → ℂ} (hf : Hol f) (hg : Hol g) {z : ℂ} (hz : z∈U)
    (he : jet f z = jet g z) : EqOn f g U :=
  hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_ball (0:ℂ) 1).isPreconnected hz
    (jet_inj_germ (hf _ hz) (hg _ hz) he)

theorem jets_agree {f g : ℂ → ℂ} (hf : Hol f) (hg : Hol g) {z : ℂ} (hz : z∈U)
    (he : jet f z = jet g z) {w : ℂ} (hw : w∈U) : jet f w = jet g w :=
  jet_congr (Filter.mem_of_superset (isOpen_ball.mem_nhds hw) fun _ h => jet_identity hf hg hz he h)

theorem jet_window (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    taylorPS (windowValue a) 0 = PowerSeries.mk a := by
  let P := FormalMultilinearSeries.ofScalars ℂ a
  have rad : (1 : ℝ≥0∞) ≤ P.radius := by
    apply P.le_radius_of_bound (r:=1) 1
    intro n
    simp [P,ha]
  have eq : P.sum = windowValue a := by
    funext z
    simpa only [P,FormalMultilinearSeries.ofScalarsSum,windowValue,smul_eq_mul] using FormalMultilinearSeries.ofScalars_sum_eq a z
  have hP := (P.hasFPowerSeriesOnBall (zero_lt_one.trans_le rad)).hasFPowerSeriesAt
  rw [eq] at hP
  have hA := (analytic_windowValue a ha _ center_mem).hasFPowerSeriesAt
  have ec := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ (hA.eq_formalMultilinearSeries hP)
  exact congrArg PowerSeries.mk ec

end TaylorGerms

section MeromorphicQuotients

/-- Laurent germs of one quotient of holomorphic functions on the unit disc. -/
def Rep (F : ℂ → K) : Prop := ∃ a b : ℂ → ℂ, Hol a ∧ Hol b ∧
  (∀ z∈U, jet b z≠0) ∧ ∀ z∈U, F z = jet a z/jet b z

theorem rep_jet {f : ℂ → ℂ} (h : Hol f) : Rep (jet f) := by
  refine ⟨f,fun _ => 1,h,analyticOnNhd_const,?_,?_⟩ <;> intro z hz <;> simp [jet_const]

theorem Rep.congr {F G : ℂ → K} (hf : Rep F) (he : EqOn G F U) : Rep G := by
  obtain ⟨a,b,ha,hb,h,e⟩ := hf
  exact ⟨a,b,ha,hb,h,fun z hz => (he hz).trans (e z hz)⟩

theorem rep_const (c : ℂ) : Rep (fun _ => algebraMap ℂ K c) :=
  (rep_jet (f:=fun _ => c) analyticOnNhd_const).congr fun z _ => (jet_const c z).symm

theorem rep_zero : Rep (0:ℂ → K) := by change Rep (fun _ => (0:K)); simpa using rep_const 0
theorem rep_one : Rep (1:ℂ → K) := by change Rep (fun _ => (1:K)); simpa using rep_const 1

theorem Rep.add {F G : ℂ → K} (hf : Rep F) (hg : Rep G) : Rep (F+G) := by
  obtain ⟨a,b,ha,hb,h,ef⟩ := hf
  obtain ⟨c,d,hc,hd,k,eg⟩ := hg
  refine ⟨a*d+c*b,b*d,(ha.mul hd).add (hc.mul hb),hb.mul hd,fun z hz => ?_, fun z hz => ?_⟩
  · rw [jet_mul (hb _ hz) (hd _ hz)]; exact mul_ne_zero (h _ hz) (k _ hz)
  · simp only [Pi.add_apply,ef z hz,eg z hz,jet_add (f:=a*d) (g:=c*b) ((ha.mul hd) _ hz) ((hc.mul hb) _ hz),
      jet_mul (ha _ hz) (hd _ hz),jet_mul (hc _ hz) (hb _ hz),jet_mul (hb _ hz) (hd _ hz)]
    field_simp [h z hz,k z hz]

theorem Rep.mul {F G : ℂ → K} (hf : Rep F) (hg : Rep G) : Rep (F*G) := by
  obtain ⟨a,b,ha,hb,h,ef⟩ := hf
  obtain ⟨c,d,hc,hd,k,eg⟩ := hg
  refine ⟨a*c,b*d,ha.mul hc,hb.mul hd,fun z hz => ?_,fun z hz => ?_⟩
  · rw [jet_mul (hb _ hz) (hd _ hz)]; exact mul_ne_zero (h _ hz) (k _ hz)
  · simp only [Pi.mul_apply,ef z hz,eg z hz,jet_mul (ha _ hz) (hc _ hz),jet_mul (hb _ hz) (hd _ hz),div_mul_div_comm]

theorem Rep.neg {F : ℂ → K} (hf : Rep F) : Rep (-F) := by
  apply ((rep_const (-1)).mul hf).congr
  intro z _; change -F z = algebraMap ℂ K (-1) * F z; rw [map_neg,map_one]; ring

theorem Rep.agree {F G : ℂ → K} (hf : Rep F) (hg : Rep G) {z : ℂ} (hz : z∈U)
    (he : F z=G z) : EqOn F G U := by
  obtain ⟨a,b,ha,hb,h,ef⟩ := hf
  obtain ⟨c,d,hc,hd,k,eg⟩ := hg
  rw [ef _ hz,eg _ hz,div_eq_div_iff (h z hz) (k z hz)] at he
  have e : jet (a*d) z = jet (c*b) z := by rw [jet_mul (ha _ hz) (hd _ hz),jet_mul (hc _ hz) (hb _ hz)]; exact he
  intro w hw
  rw [ef _ hw,eg _ hw,div_eq_div_iff (h _ hw) (k _ hw),←jet_mul (ha _ hw) (hd _ hw),←jet_mul (hc _ hw) (hb _ hw)]
  exact jets_agree (ha.mul hd) (hc.mul hb) hz e hw

theorem Rep.inv {F : ℂ → K} (hf : Rep F) : Rep F⁻¹ := by
  by_cases fn : F 0=0
  · apply rep_zero.congr
    intro z hz; simp [hf.agree rep_zero center_mem fn hz]
  obtain ⟨a,b,ha,hb,h,e⟩ := hf
  have an (z : ℂ) (hz : z∈U) : jet a z ≠ 0 := by
    intro az
    have eq := (rep_jet ha).agree rep_zero hz az center_mem
    exact fn (by rw [e 0 center_mem,show jet a 0=0 from eq,zero_div])
  exact ⟨b,a,hb,ha,an,fun z hz => by simp [e z hz]⟩

theorem Rep.differentiate {F : ℂ → K} (hf : Rep F) : Rep (fun z => LaurentSeries.derivative ℂ (F z)) := by
  obtain ⟨a,b,ha,hb,h,e⟩ := hf
  let da := deriv a
  let db := deriv b
  have hda : Hol da := fun z hz => (ha _ hz).deriv
  have hdb : Hol db := fun z hz => (hb _ hz).deriv
  refine ⟨da*b-a*db,b^2,(hda.mul hb).sub (ha.mul hdb),hb.pow _,?_,?_⟩
  · intro z hz; rw [jet_pow _ (hb _ hz)]; exact pow_ne_zero _ (h _ hz)
  · intro z hz
    let D := LaurentSeries.derivative ℂ (V:=ℂ)
    have rel : F z * jet b z = jet a z := (eq_div_iff (h z hz)).mp (e z hz)
    have der := congrArg D rel
    change D (F z * jet b z) = D (jet a z) at der
    rw [Wave12Pair3.derivative_mul] at der
    rw [jet_sub (f:=da*b) (g:=a*db) ((hda.mul hb) _ hz) ((ha.mul hdb) _ hz),jet_mul (hda _ hz) (hb _ hz),jet_mul (ha _ hz) (hdb _ hz),
      jet_pow 2 (hb _ hz),eq_div_iff (pow_ne_zero 2 (h _ hz))]
    change D (F z) * jet b z ^ 2 = jet (deriv a) z * jet b z - jet a z * jet (deriv b) z
    rw [jet_deriv,jet_deriv]
    change D (F z) * jet b z ^ 2 = D (jet a z) * jet b z - jet a z * D (jet b z)
    linear_combination jet b z * der - D (jet b z) * rel

/-- Meromorphic functions embedded by their Laurent expansion at the centre. -/
def merField : Subfield K where
  carrier := {x | ∃ F, Rep F ∧ F 0=x}
  zero_mem' := ⟨0,rep_zero,rfl⟩
  one_mem' := ⟨1,rep_one,rfl⟩
  add_mem' := fun ⟨F,hf,ef⟩ ⟨G,hg,eg⟩ => ⟨F+G,hf.add hg,congrArg₂ (·+·) ef eg⟩
  mul_mem' := fun ⟨F,hf,ef⟩ ⟨G,hg,eg⟩ => ⟨F*G,hf.mul hg,congrArg₂ (·*·) ef eg⟩
  neg_mem' := fun ⟨F,hf,e⟩ => ⟨-F,hf.neg,congrArg Neg.neg e⟩
  inv_mem' := fun _ ⟨F,hf,e⟩ => ⟨F⁻¹,hf.inv,congrArg Inv.inv e⟩

def sectionAt (x : merField) : ℂ → K := x.property.choose

theorem section_rep (x : merField) : Rep (sectionAt x) := x.property.choose_spec.1
theorem section_zero (x : merField) : sectionAt x 0 = x.val := x.property.choose_spec.2

theorem section_eq {x : merField} {F : ℂ → K} (hf : Rep F) (h : F 0=x.val) {z : ℂ} (hz : z∈U) :
    sectionAt x z=F z := (section_rep x).agree hf center_mem ((section_zero x).trans h.symm) hz

/-- Re-expand a meromorphic quotient at a second point of the same disc. -/
def recenter (z : ℂ) (hz : z∈U) : merField →+* K where
  toFun x := sectionAt x z
  map_one' := section_eq rep_one rfl hz
  map_zero' := section_eq rep_zero rfl hz
  map_mul' x y := section_eq ((section_rep x).mul (section_rep y))
    (congrArg₂ (·*·) (section_zero x) (section_zero y)) hz
  map_add' x y := section_eq ((section_rep x).add (section_rep y))
    (congrArg₂ (·+·) (section_zero x) (section_zero y)) hz

def diff (x : merField) : merField :=
  ⟨LaurentSeries.derivative ℂ x.val,fun z => LaurentSeries.derivative ℂ (sectionAt x z),
    (section_rep x).differentiate,congrArg (LaurentSeries.derivative ℂ) (section_zero x)⟩
theorem recenter_diff (x : merField) {z : ℂ} (hz : z∈U) :
    recenter z hz (diff x) = LaurentSeries.derivative ℂ (recenter z hz x) :=
  section_eq (section_rep x).differentiate (congrArg (LaurentSeries.derivative ℂ) (section_zero x)) hz

def ofHol (f : ℂ → ℂ) (hf : Hol f) : merField := ⟨jet f 0,jet f,rep_jet hf,rfl⟩
theorem recenter_hol {f : ℂ → ℂ} (hf : Hol f) {z : ℂ} (hz : z∈U) :
    recenter z hz (ofHol f hf) = jet f z := section_eq (rep_jet hf) rfl hz

end MeromorphicQuotients

section RegularValues

abbrev regular : Subring K := (HahnSeries.ofPowerSeries ℤ ℂ).range

theorem regular_iff {x : K} : x∈regular ↔ 0≤x.order := by
  constructor
  · rintro ⟨p,rfl⟩
    by_cases h : (p:K)=0
    · simp [h]
    · exact (HahnSeries.le_order_iff_forall h).mpr fun i hi => by simp [PowerSeries.coeff_coe,hi]
  · intro ho
    refine ⟨PowerSeries.mk (fun n => x.coeff n),?_⟩
    ext i
    by_cases hi : i<0
    · simp [PowerSeries.coeff_coe,hi,HahnSeries.coeff_eq_zero_of_lt_order (hi.trans_le ho)]
    · simp [PowerSeries.coeff_coe,hi,Int.natAbs_of_nonneg (le_of_not_gt hi)]

theorem regular_zero_coeff_mul {x y : K} (hx : x∈regular) (hy : y∈regular) :
    (x*y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  have cv (u : PowerSeries ℂ) : ((HahnSeries.ofPowerSeries ℤ ℂ) u).coeff 0 = u.constantCoeff := by
    simp [PowerSeries.coeff_coe,PowerSeries.constantCoeff_eq]
  rw [←map_mul,cv,cv,cv,map_mul]

theorem deriv_regular {x : K} (hx : x∈regular) : LaurentSeries.derivative ℂ x∈regular := by
  obtain ⟨p,rfl⟩ := hx
  exact ⟨_,(D_series p).symm⟩

theorem jet_ne_of_value {f : ℂ → ℂ} {z : ℂ} (h : f z ≠ 0) : jet f z ≠0 := by
  intro e
  exact h (by rw [←jet_coeff0 f z,e]; simp)

theorem jet_unit_order {f : ℂ → ℂ} {z : ℂ} (h : f z ≠ 0) : (jet f z).order=0 :=
  le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ((jet_coeff0 f z).trans_ne h))
    (regular_iff.mp ⟨_,rfl⟩)

theorem jet_div_unit {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hn : g z≠0) : jet (f/g) z = jet f z / jet g z := by
  apply (eq_div_iff (jet_ne_of_value hn)).mpr
  rw [←jet_mul (f:=f/g) (hf.div hg hn) hg]
  apply jet_congr
  filter_upwards [hg.continuousAt.eventually_ne hn] with w hw
  change f w/g w*g w=f w
  exact div_mul_cancel₀ _ hw

def shift (z : ℂ) : ℂ → ℂ := fun t => t-z
theorem shift_analytic (z w : ℂ) : AnalyticAt ℂ (shift z) w := analyticAt_id.sub analyticAt_const

theorem shift_nz (z w : ℂ) : jet (shift z) w ≠0 := by
  by_cases e : w=z
  · subst w
    rw [show jet (shift z) z=(PowerSeries.X:PowerSeries ℂ) from jet_id_center z,PowerSeries.coe_X]
    exact HahnSeries.single_ne_zero one_ne_zero
  · exact jet_ne_of_value (sub_ne_zero.mpr e)

theorem jet_factor {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hn : jet f z ≠0) :
    ∃ n : ℕ, ∃ u : ℂ → ℂ, AnalyticAt ℂ u z ∧ u z ≠0 ∧
       ∀ᶠ w in 𝓝 z, jet f w = jet (shift z) w ^ n * jet u w := by
  have nz : ¬∀ᶠ t in 𝓝 z, f t=0 := fun e => hn ((jet_congr (g:=fun _ => 0) e).trans ((jet_const 0 z).trans (map_zero _)))
  obtain ⟨n,u,hu,uz,e⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr nz
  refine ⟨n,u,hu,uz,?_⟩
  have eq : f =ᶠ[𝓝 z] (shift z)^n * u := e
  filter_upwards [eq.eventually_nhds, hu.eventually_analyticAt] with w ew aw
  rw [jet_congr ew, jet_mul (f:=(shift z)^n) ((shift_analytic z w).pow _) aw,jet_pow n (shift_analytic z w)]

theorem local_order {f u : ℂ → ℂ} {z : ℂ} {n : ℕ} (uz : u z≠0)
    (he : jet f z = jet (shift z) z ^ n * jet u z) : (jet f z).order=(n:ℤ) := by
  rw [he,HahnSeries.order_mul (pow_ne_zero _ (shift_nz z z)) (jet_ne_of_value uz),
    HahnSeries.order_pow,show jet (shift z) z=(PowerSeries.X:PowerSeries ℂ) from jet_id_center z,PowerSeries.coe_X,
    HahnSeries.order_single one_ne_zero,jet_unit_order uz,nsmul_eq_mul,mul_one,add_zero]

def value (x : merField) (z : ℂ) : ℂ := (sectionAt x z).coeff 0

/-- A meromorphic function whose local Laurent expansion has no pole has a holomorphic
value at this point, with exactly that Taylor series. This includes zeros of the denominator. -/
theorem analytic_value (x : merField) {z : ℂ} (hz : z∈U) (hr : recenter z hz x ∈ regular) :
    AnalyticAt ℂ (value x) z ∧ jet (value x) z = recenter z hz x := by
  by_cases hx : x=0
  · subst x
    have eq : value 0 =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      change (recenter w hw 0).coeff 0=0
      rw [map_zero,HahnSeries.coeff_zero]
    exact ⟨(analyticAt_congr eq).mpr analyticAt_const,(jet_congr eq).trans (by rw [jet_const,map_zero,map_zero])⟩
  obtain ⟨a,b,ha,hb,bn,e⟩ := section_rep x
  have sz : recenter z hz x ≠ 0 := (map_ne_zero (recenter z hz)).mpr hx
  have an : jet a z≠0 := by intro az; apply sz; change sectionAt x z=0; rw [e z hz,az,zero_div]
  obtain ⟨n,u,hu,uz,eu⟩ := jet_factor (ha z hz) an
  obtain ⟨m,v,hv,vz,ev⟩ := jet_factor (hb z hz) (bn z hz)
  have rel : recenter z hz x * jet b z = jet a z := (eq_div_iff (bn z hz)).mp (e z hz)
  have eqo := congrArg HahnSeries.order rel
  rw [HahnSeries.order_mul sz (bn z hz),local_order vz ev.self_of_nhds,local_order uz eu.self_of_nhds] at eqo
  have mn : m ≤ n := by have := regular_iff.mp hr; omega
  let f := ((shift z)^(n-m)*u)/v
  have hf : AnalyticAt ℂ f z := (((shift_analytic z z).pow _).mul hu).div hv vz
  have eq : ∀ᶠ w in 𝓝 z, sectionAt x w = jet f w := by
    filter_upwards [isOpen_ball.mem_nhds hz,eu,ev,hu.eventually_analyticAt,hv.eventually_analyticAt,
      hv.continuousAt.eventually_ne vz] with w hw uw vw huw hvw vn
    rw [e _ hw,uw,vw]
    dsimp only [f]
    rw [jet_div_unit (f:=(shift z)^(n-m)*u) (((shift_analytic z w).pow _).mul huw) hvw vn,
      jet_mul (f:=(shift z)^(n-m)) ((shift_analytic z w).pow _) huw,jet_pow (n-m) (shift_analytic z w)]
    conv_lhs => rw [show n=(n-m)+m by omega,pow_add]
    field_simp [shift_nz z w,jet_ne_of_value vn]
  have same : value x =ᶠ[𝓝 z] f := by
    filter_upwards [eq] with w hw
    exact (congrArg (fun t : K => t.coeff 0) hw).trans (jet_coeff0 f w)
  exact ⟨(analyticAt_congr same).mpr hf,(jet_congr same).trans eq.self_of_nhds.symm⟩

theorem value_hasDeriv (x : merField) {z : ℂ} (hz : z∈U) (hr : recenter z hz x ∈ regular) :
    HasStrictDerivAt (value x) (value (diff x) z) z := by
  obtain ⟨han,hj⟩ := analytic_value x hz hr
  have eq : deriv (value x) z = value (diff x) z := by
    rw [←jet_coeff0 (deriv (value x)) z,jet_deriv,hj]
    exact congrArg (fun t : K => t.coeff 0) (recenter_diff x hz).symm
  rw [←eq]
  exact han.hasStrictDerivAt

theorem finite_exceptions (x : merField) (hn : x≠0) (r : ℝ) (hr : r<1) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ (z : ℂ) (_hz : z∈closedBall 0 r) (hU : z∈U), z∉S →
      recenter z hU x ∈ regular → value x z≠0 := by
  obtain ⟨a,b,ha,hb,bn,e⟩ := section_rep x
  have an : jet a 0≠0 := by
    intro az; apply hn; apply Subtype.ext; rw [←section_zero x,e 0 center_mem,az,zero_div]; rfl
  have ne : ¬EqOn a 0 U := by
    intro he; apply an
    have eg : a =ᶠ[𝓝 0] (fun _ => 0) := mem_of_superset (isOpen_ball.mem_nhds center_mem) (fun _ hw => he hw)
    rw [jet_congr eg,jet_const,map_zero]
  have ev := (ha.eqOn_zero_or_eventually_ne_zero_of_preconnected (convex_ball (0:ℂ) 1).isPreconnected).resolve_left ne
  let B := closedBall (0:ℂ) r
  let N := {z : ℂ | a z ≠ 0}
  have sub : B ⊆ U := closedBall_subset_ball hr
  have evB : N ∈ codiscreteWithin B := (codiscreteWithin_mono sub) ev
  refine ⟨B\N,(isCompact_closedBall 0 r).finite_sdiff_of_mem_codiscreteWithin evB,?_⟩
  intro z hz hU out reg vn
  have az : a z≠0 := by by_contra! az; apply out; exact ⟨hz,fun nz => nz az⟩
  have eq := (eq_div_iff (bn z hU)).mp (e z hU)
  have coef := congrArg (fun t : K => t.coeff 0) eq
  change (recenter z hU x * jet b z).coeff 0 = (jet a z).coeff 0 at coef
  rw [regular_zero_coeff_mul (y:=jet b z) reg ⟨_,rfl⟩,jet_coeff0,jet_coeff0] at coef
  exact az (by rw [←coef,show (recenter z hU x).coeff 0=0 from vn,zero_mul])

end RegularValues

section PointedAlgebra

def coord : merField := ofHol id analyticOnNhd_id
theorem coord_series : coord.val = HahnSeries.single 1 1 := by
  change jet id 0=_
  rw [←PowerSeries.coe_X]
  convert jet_id_center 0 using 2
  funext t; simp

theorem jet_zpow {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hn : f z≠0) (n : ℤ) :
    jet (fun w => f w^n) z = (jet f z)^n := by
  cases n with
  | ofNat n => exact jet_pow n hf
  | negSucc n =>
    let g := f^(n+1)
    have p : (fun w => f w^(Int.negSucc n)) = (fun _ => 1)/g := by
      funext w; simp [g,one_div]
    rw [p,jet_div_unit (f:=fun _ => 1) (g:=g) analyticAt_const (hf.pow _) (pow_ne_zero _ hn),
      jet_const,map_one,one_div,show jet g z=jet f z^(n+1) from jet_pow _ hf,zpow_negSucc]

variable {L : Type} [Field L] (σ : L →+* ℂ)

theorem smap_constant (c : L) :
    seriesMap σ (algebraMap L L⸨X⸩ c) = algebraMap ℂ K (σ c) := by
  rw [LaurentSeries.algebraMap_apply,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.C_apply]
  ext i
  change σ ((HahnSeries.single 0 c).coeff i) = _
  simp only [HahnSeries.coeff_single]; split_ifs <;> simp

theorem smap_deriv (x : L⸨X⸩) :
    seriesMap σ (LaurentSeries.derivative L x) = LaurentSeries.derivative ℂ (seriesMap σ x) := by
  ext i
  change σ ((LaurentSeries.derivative L x).coeff i) = _
  simp [seriesMap,zsmul_eq_mul]; exact Or.inl rfl

/-- Laurent series with a meromorphic representative regular on the punctured unit disc. -/
def discFunctions : Subalgebra L L⸨X⸩ where
  carrier := {x | ∃ y : merField, y.val = seriesMap σ x ∧
    ∀ (z:ℂ) (hz : z∈U), z≠0 → recenter z hz y ∈ regular}
  algebraMap_mem' c := by
    let h : merField := ofHol (fun _ => σ c) analyticOnNhd_const
    refine ⟨h,(jet_const _ _).trans (smap_constant σ c).symm,fun z hz _ => ?_⟩
    rw [show recenter z hz h=jet (fun _ => σ c) z from recenter_hol analyticOnNhd_const hz]
    exact ⟨_,rfl⟩
  zero_mem' := ⟨0,(map_zero _).symm,fun z hz _ => by rw [map_zero]; exact regular.zero_mem⟩
  one_mem' := ⟨1,(map_one _).symm,fun z hz _ => by rw [map_one]; exact regular.one_mem⟩
  add_mem' := by
    rintro a b ⟨x,hx,rx⟩ ⟨y,hy,ry⟩
    exact ⟨x+y,(congrArg₂ (·+·) hx hy).trans (map_add _ a b).symm,fun z hz nz => by
      rw [map_add]; exact regular.add_mem (rx z hz nz) (ry z hz nz)⟩
  mul_mem' := by
    rintro a b ⟨x,hx,rx⟩ ⟨y,hy,ry⟩
    exact ⟨x*y,(congrArg₂ (·*·) hx hy).trans (map_mul _ a b).symm,fun z hz nz => by
      rw [map_mul]; exact regular.mul_mem (rx z hz nz) (ry z hz nz)⟩

def realize : discFunctions σ →+* merField where
  toFun a := a.property.choose
  map_zero' := Subtype.ext ((0:discFunctions σ).property.choose_spec.1.trans (map_zero _))
  map_one' := Subtype.ext (by exact (1:discFunctions σ).property.choose_spec.1.trans (map_one _))
  map_add' a b := Subtype.ext (by
    change _ = a.property.choose.val+b.property.choose.val
    rw [a.property.choose_spec.1,b.property.choose_spec.1]
    exact (a+b).property.choose_spec.1.trans (map_add _ a.val b.val))
  map_mul' a b := Subtype.ext (by
    change _ = a.property.choose.val*b.property.choose.val
    rw [a.property.choose_spec.1,b.property.choose_spec.1]
    exact (a*b).property.choose_spec.1.trans (map_mul _ a.val b.val))

theorem realize_series (a : discFunctions σ) : (realize σ a).val = seriesMap σ a.val := a.property.choose_spec.1
theorem realize_regular (a : discFunctions σ) {z : ℂ} (hz : z∈U) (nz : z≠0) :
    recenter z hz (realize σ a) ∈ regular := a.property.choose_spec.2 _ hz nz

theorem diff_mem {x : L⸨X⸩} (h : x∈discFunctions σ) : LaurentSeries.derivative L x ∈ discFunctions σ := by
  obtain ⟨a,e,r⟩ := h
  refine ⟨diff a, (congrArg (LaurentSeries.derivative ℂ) e).trans (smap_deriv σ x).symm,?_⟩
  intro z hz nz; rw [recenter_diff]; exact deriv_regular (r z hz nz)

theorem realize_derivative (a : discFunctions σ) :
    realize σ ⟨_,diff_mem σ a.property⟩ = diff (realize σ a) := by
  apply Subtype.ext
  rw [realize_series,smap_deriv]
  exact congrArg (LaurentSeries.derivative ℂ) (realize_series σ a).symm

def normalized (f : L⸨X⸩) : ℂ → ℂ := windowValue (fun n : ℕ => σ (f.coeff (f.order+n)))
def windowSection (f : L⸨X⸩) (h : ∀ i, ‖σ (f.coeff i)‖ ≤ 1) : merField :=
  coord^f.order * ofHol (normalized σ f) (analytic_windowValue _ (fun _ => h _))

theorem window_series (f : L⸨X⸩) (h : ∀ i, ‖σ (f.coeff i)‖ ≤ 1) :
    (windowSection σ f h).val = seriesMap σ f := by
  let a (n:ℕ) := σ (f.coeff (f.order+n))
  have hv : (taylorPS (normalized σ f) 0) = PowerSeries.mk a := jet_window a (fun _ => h _)
  have pp : seriesMap σ ((f.powerSeriesPart:PowerSeries L) : L⸨X⸩) =
      ((PowerSeries.mk a : PowerSeries ℂ):K) := by
    ext i
    change σ (((f.powerSeriesPart:PowerSeries L) : L⸨X⸩).coeff i) = _
    simp only [PowerSeries.coeff_coe,PowerSeries.coeff_mk,LaurentSeries.powerSeriesPart_coeff]
    split_ifs <;> simp [a]
  have mm : seriesMap σ (HahnSeries.single f.order 1) = (HahnSeries.single f.order 1:K) := by
    ext i
    change σ ((HahnSeries.single f.order 1).coeff i) = _
    simp only [HahnSeries.coeff_single]; split_ifs <;> simp
  change coord.val^f.order*(taylorPS (normalized σ f) 0:K) = _
  rw [coord_series,hv,←RatFunc.single_zpow,←pp,←mm,←map_mul,f.single_order_mul_powerSeriesPart]

theorem window_germ (f : L⸨X⸩) (h : ∀ i, ‖σ (f.coeff i)‖ ≤ 1) {z : ℂ} (hz : z∈U) (nz : z≠0) :
    recenter z hz (windowSection σ f h) = jet (fun t => t^f.order * normalized σ f t) z := by
  have hW : Hol (normalized σ f) := analytic_windowValue _ (fun _ => h _)
  change recenter z hz (coord^f.order * ofHol (normalized σ f) hW) = jet ((fun t : ℂ => t^f.order)*normalized σ f) z
  rw [map_mul,map_zpow₀,recenter_hol hW hz,show recenter z hz coord=jet id z from recenter_hol analyticOnNhd_id hz,
    jet_mul (f:=(fun t : ℂ => t^f.order)) (g:=normalized σ f) (analyticAt_id.zpow (n:=f.order) nz)
      (analytic_windowValue _ (fun n => h _) z hz)]
  exact congrArg (fun u : K => u*jet (normalized σ f) z) (jet_zpow (f:=id) analyticAt_id nz f.order).symm

/-- A bounded Laurent series is a monomial times a convergent Taylor series. -/
theorem bounded_mem (f : L⸨X⸩) (h : ∀ i, ‖σ (f.coeff i)‖ ≤ 1) : f∈discFunctions σ :=
  ⟨windowSection σ f h,window_series σ f h,fun _ hz nz => (window_germ σ f h hz nz) ▸ ⟨_,rfl⟩⟩

/-- A single window denominator controls every power at every off-centre point. A pole
would make their orders tend to minus infinity, contradicting regularity of the numerators. -/
theorem pointed_mem (C : Subalgebra L L⸨X⸩) (g : ℕ) (hg : 0<g) (hp : ∀ a ∈ C, a.order≤0)
    (hw : ∀ k ∈ Set.Icc (2*g) (4*g), ∃ f ∈ C, f.order=-(k:ℤ) ∧ f.leadingCoeff=1 ∧ ∀ i, ‖σ (f.coeff i)‖≤1) :
    C ≤ discFunctions σ := by
  let v := (InfinitePlace.mk σ).1
  let T := windowAlgebra v C
  have good : T ≤ (discFunctions σ).comap C.val := Algebra.adjoin_le fun f hf => bounded_mem σ f.val hf
  obtain ⟨_,d,dn,hd⟩ := window_integral_common_denominator g hg C v hp hw
  let d₀ := d.val.val
  obtain ⟨D,de,rd⟩ := good d.property
  have dn' : d₀ ≠ 0 := fun e => dn (Subtype.ext (Subtype.ext e))
  have Dn : D≠0 := fun e => ((map_ne_zero (seriesMap σ)).mpr dn') (de ▸ (congrArg Subtype.val e))
  intro u hu
  let x : C := ⟨u,hu⟩
  obtain ⟨a,ae,_⟩ := good (hd x)
  let y := a/D
  have ye : y.val=seriesMap σ u := by
    change a.val/D.val=_
    rw [ae,de]
    change seriesMap σ (d₀*u)/seriesMap σ d₀=_
    rw [map_mul]; exact mul_div_cancel_left₀ _ ((map_ne_zero _).mpr dn')
  refine ⟨y,ye,fun z hz nz => ?_⟩
  let J := recenter z hz
  by_cases yn : y=0
  · rw [yn,map_zero]; exact regular.zero_mem
  have hn := (map_ne_zero J).mpr yn
  have hd' := (map_ne_zero J).mpr Dn
  have power (n:ℕ) : J D * (J y)^n ∈ regular := by
    obtain ⟨v,ve,rv⟩ := good (hd (x^n))
    have e : v=D*y^n := by
      apply Subtype.ext
      change v.val = D.val*y.val^n
      rw [ve,de,ye]
      change seriesMap σ (d₀*u^n)=_
      rw [map_mul,map_pow]; rfl
    rw [←map_pow,←map_mul,←e]
    exact rv z hz nz
  apply regular_iff.mpr
  by_contra! neg
  let n := (J D).order.toNat+1
  have ord := regular_iff.mp (power n)
  rw [HahnSeries.order_mul hd' (pow_ne_zero _ hn),HahnSeries.order_pow,nsmul_eq_mul] at ord
  have no : (J y).order ≤ -1 := by change (J y).order < 0 at neg; omega
  have b := mul_le_mul_of_nonneg_left no (show 0≤(n:ℤ) by positivity)
  simp only [mul_neg,mul_one] at b
  dsimp [n] at ord b
  omega

end PointedAlgebra

section Characters

def coefficientValue : regular →+* ℂ where
  toFun a := a.val.coeff 0
  map_zero' := HahnSeries.coeff_zero
  map_one' := by change (1:K).coeff 0=1; simp [HahnSeries.coeff_one]
  map_add' _ _ := HahnSeries.coeff_add ..
  map_mul' a b := regular_zero_coeff_mul a.property b.property

variable {L : Type} [Field L] (σ : L →+* ℂ)

def evalHom (z : ℂ) (hz : z∈U) (nz : z≠0) : discFunctions σ →+* ℂ :=
  coefficientValue.comp (((recenter z hz).comp (realize σ)).codRestrict regular (fun a => realize_regular σ a hz nz))

theorem eval_constant {z : ℂ} (hz : z∈U) (nz : z≠0) (c : L) :
    evalHom σ z hz nz (algebraMap L (discFunctions σ) c) = σ c := by
  let f : ℂ → ℂ := fun _ => σ c
  have A : Hol f := analyticOnNhd_const
  have e : realize σ (algebraMap L (discFunctions σ) c) = ofHol f A := by
    apply Subtype.ext
    exact (realize_series σ _).trans ((smap_constant σ c).trans (jet_const (σ c) 0).symm)
  change (recenter z hz (realize σ _)).coeff 0=_
  rw [e,recenter_hol A hz,jet_coeff0]

theorem eval_window {z : ℂ} (hz : z∈U) (nz : z≠0) (f : L⸨X⸩) (h : ∀ i, ‖σ (f.coeff i)‖ ≤1)
    (hf : f∈discFunctions σ) :
    evalHom σ z hz nz ⟨f,hf⟩ = z^f.order * normalized σ f z := by
  have e : realize σ ⟨f,hf⟩=windowSection σ f h :=
    Subtype.ext ((realize_series σ _).trans (window_series σ f h).symm)
  change (recenter z hz (realize σ _)).coeff 0=_
  rw [e,window_germ σ f h hz nz,jet_coeff0]

theorem form_mem {m : ℕ} {C : Subalgebra L L⸨X⸩} (hc : C ≤ discFunctions σ)
    {ω : L⸨X⸩} (pf : IsPluriform m C ω) : ω∈discFunctions σ := by
  apply Submodule.span_induction (p := fun z _ => z∈discFunctions σ) _ _ _ _ pf.2
  · rintro _ ⟨f,rfl⟩
    exact (discFunctions σ).prod_mem fun i _ => diff_mem σ (hc (f i).property)
  · exact (discFunctions σ).zero_mem
  · exact fun _ _ _ _ i j => (discFunctions σ).add_mem i j
  · exact fun r _ _ i => (discFunctions σ).mul_mem (hc r.property) i

theorem ratio_cancel {z : ℂ} (nz : z≠0) (n : ℤ) (p q : ℂ) :
    (z^n*p)/(z^(n-1)*q)=z*p/q := by
  rw [zpow_sub₀ nz,zpow_one]
  by_cases qn : q=0
  · simp [qn]
  · field_simp [zpow_ne_zero n nz,nz,qn]

variable {R : Type} [CommRing R] (j : R →+* L⸨X⸩)
variable (hc : Algebra.adjoin L (Set.range j) ≤ discFunctions σ)
def liftCharacterRing : R →+* discFunctions σ :=
  j.codRestrict (discFunctions σ).toSubring (fun a => hc (Algebra.subset_adjoin ⟨a,rfl⟩))

/-- Restricting characters to the original ring still separates points, since the windows
belong to the algebra generated by that ring together with the coefficient field. -/
theorem characters_separate (g : ℕ) (hg : 0<g)
    (hw : ∀ k ∈ Set.Icc (2*g) (4*g), ∃ f ∈ Algebra.adjoin L (Set.range j),
      f.order=-(k:ℤ) ∧ f.leadingCoeff=1 ∧ ∀ i, ‖σ (f.coeff i)‖≤1)
    {z w : ℂ} (hz : z∈closedBall 0 (1/16:ℝ)) (hw' : w∈closedBall 0 (1/16:ℝ))
    (zu : z∈U) (wu : w∈U) (zn : z≠0) (wn : w≠0)
    (he : (evalHom σ z zu zn).comp (liftCharacterRing σ j hc) =
      (evalHom σ w wu wn).comp (liftCharacterRing σ j hc)) : z=w := by
  let Z := evalHom σ z zu zn
  let W := evalHom σ w wu wn
  let C := Algebra.adjoin L (Set.range j)
  have agree (x : L⸨X⸩) (hx : x∈C) : Z ⟨x,hc hx⟩=W ⟨x,hc hx⟩ := by
    apply Algebra.adjoin_induction (p:=fun x hx => Z ⟨x,hc hx⟩=W ⟨x,hc hx⟩) _ _ _ _ hx
    · rintro t ⟨r,rfl⟩; exact DFunLike.congr_fun he r
    · intro r; exact (eval_constant σ zu zn r).trans (eval_constant σ wu wn r).symm
    · intro a b ha hb ea eb
      change Z (⟨a,hc ha⟩+⟨b,hc hb⟩) = W (⟨a,hc ha⟩+⟨b,hc hb⟩)
      rw [map_add,map_add,ea,eb]
    · intro a b ha hb ea eb
      change Z (⟨a,hc ha⟩*⟨b,hc hb⟩) = W (⟨a,hc ha⟩*⟨b,hc hb⟩)
      rw [map_mul,map_mul,ea,eb]
  obtain ⟨p,hp,po,pl,pb⟩ := hw (2*g) ⟨le_rfl,by omega⟩
  obtain ⟨q,hq,qo,ql,qb⟩ := hw (2*g+1) ⟨by omega,by omega⟩
  let P (n:ℕ) := σ (p.coeff (p.order+n))
  let Q (n:ℕ) := σ (q.coeff (q.order+n))
  have p0 : P 0=1 := by dsimp [P]; rw [add_zero,←HahnSeries.leadingCoeff_eq,pl,map_one]
  have q0 : Q 0=1 := by dsimp [Q]; rw [add_zero,←HahnSeries.leadingCoeff_eq,ql,map_one]
  have ratio (y : ℂ) (yu : y∈U) (yn : y≠0) :
      evalHom σ y yu yn ⟨p,hc hp⟩ / evalHom σ y yu yn ⟨q,hc hq⟩ =
      y*windowValue P y/windowValue Q y := by
    rw [eval_window σ yu yn p pb, eval_window σ yu yn q qb,po,qo,
      show -((2*g+1:ℕ):ℤ) = -((2*g:ℕ):ℤ)-1 by omega]
    exact ratio_cancel yn _ _ _
  apply monic_window_ratio_injective P Q p0 q0 (fun _ => pb _) (fun _ => qb _) hz hw'
  exact (ratio z zu zn).symm.trans ((congrArg₂ (·/·) (agree p hp) (agree q hq)).trans (ratio w wu wn))

end Characters

end DiscAnalysis

section DiscAreaProof
open DiscAnalysis Filter Set Metric MeasureTheory
open scoped Topology ENNReal

/-- The bounded pole window supplies the characters and the holomorphic pluriform needed
for the fibre-counted area inequality, including at zeros of a window denominator. -/
theorem archimedeanDiscArea : ArchimedeanDiscArea := by
  classical
  intro E L R _ _ _ _ _ σ j g hg
  dsimp only
  intro hp hw m hm ω pf wn φ a b bn eq
  let C := Algebra.adjoin L (Set.range j)
  let D := discFunctions σ
  have hc : C ≤ D := pointed_mem σ C g hg hp hw
  let J := liftCharacterRing σ j.toRingHom hc
  let ωD : D := ⟨ω,form_mem σ hc pf⟩
  let dφ : D := ⟨LaurentSeries.derivative L (j φ), diff_mem σ (J φ).property⟩
  have ide : J b*ωD=J a*dφ^m := Subtype.ext eq
  let Y := realize σ ωD
  let Yb := realize σ (J b)
  let Yd := realize σ dφ
  let Yφ := realize σ (J φ)
  have de : Yd=diff Yφ := realize_derivative σ (J φ)
  have nz (x : D) (hn : x.val≠0) : realize σ x ≠ 0 := by
    intro e
    exact ((map_ne_zero (seriesMap σ)).mpr hn) ((realize_series σ x).symm.trans (congrArg Subtype.val e))
  have w_ne : ω≠0 := fun e => wn (e ▸ HahnSeries.coeff_zero)
  have yn : Y ≠ 0 := nz ωD w_ne
  have ybn : Yb ≠ 0 := nz _ bn
  have yd : Yd≠0 := by
    intro h
    have me := congrArg (realize σ) ide
    rw [map_mul,map_mul,map_pow,show realize σ dφ=0 from h,zero_pow hm.ne',mul_zero] at me
    exact mul_ne_zero ybn yn me
  let r : ℝ := 1/16
  have rp : 0<r := by norm_num [r]
  have ru : r<1 := by norm_num [r]
  have sub : closedBall (0:ℂ) r ⊆ U := closedBall_subset_ball ru
  have f0 : value Y 0=σ (ω.coeff 0) := by
    change (sectionAt (realize σ ωD) 0).coeff 0=_
    rw [section_zero,realize_series]; rfl
  have center : recenter 0 center_mem Y ∈ regular := by
    change sectionAt (realize σ ωD) 0 ∈ regular
    rw [section_zero,realize_series]
    change seriesMap σ ω ∈ regular
    apply regular_iff.mpr
    have nn : seriesMap σ ω≠0 := (map_ne_zero _).mpr (fun e => wn (e ▸ HahnSeries.coeff_zero))
    apply (HahnSeries.le_order_iff_forall nn).mpr
    intro i hi
    change σ (ω.coeff i)=0
    rw [pf.1 _ hi,map_zero]
  have hf : AnalyticOnNhd ℂ (value Y) (closedBall 0 r) := by
    intro z hz
    by_cases e : z=0
    · subst z; exact (analytic_value Y center_mem center).1
    · exact (analytic_value Y (sub hz) (realize_regular σ ωD (sub hz) e)).1
  obtain ⟨Sw,fw,exw⟩ := finite_exceptions Y yn r ru
  obtain ⟨Sb,fb,exb⟩ := finite_exceptions Yb ybn r ru
  obtain ⟨Sd,fd,exd⟩ := finite_exceptions Yd yd r ru
  let bad := insert (0:ℂ) (Sw ∪ (Sb ∪ Sd))
  have finite : bad.Finite := (fw.union (fb.union fd)).insert 0
  have clean (z:ℂ) (hz : z∉bad) : z≠0 ∧ z∉Sw ∧ z∉Sb ∧ z∉Sd := by
    simpa only [bad,mem_insert_iff,mem_union,not_or] using hz
  have hu0 : (1/2:ℂ) ∈ U := by norm_num [U,mem_ball,dist_zero_right,norm_div]
  let χ (z:ℂ) : R →+* ℂ := if h : z∈U ∧ z≠0 then (evalHom σ z h.1 h.2).comp J
    else (evalHom σ (1/2) hu0 (by norm_num)).comp J
  have sel {z:ℂ} (hz : z∈U) (nn : z≠0) : χ z = (evalHom σ z hz nn).comp J := dite_eq_left ⟨hz,nn⟩
  have mass := mass_lower_of_holomorphic_chart (σ.comp (algebraMap E L)) m hm r rp φ a b χ
    (value Y) (value Yd) bad finite hf (f0.trans_ne ((map_ne_zero σ).mpr wn))
  have hzero : ∀ z∈ball (0:ℂ) r, z∉bad → value Y z≠0 := by
    intro z hz out
    have cl := ball_subset_closedBall hz
    exact exw z cl (sub cl) (clean z out).2.1 (realize_regular σ ωD (sub cl) (clean z out).1)
  have hinj : InjOn χ (ball (0:ℂ) r \ bad) := by
    intro z hz w hw' e
    have cz := ball_subset_closedBall hz.1
    have cw := ball_subset_closedBall hw'.1
    have zn := (clean z hz.2).1
    have wn' := (clean w hw'.2).1
    rw [sel (sub cz) zn,sel (sub cw) wn'] at e
    exact characters_separate σ j.toRingHom hc g hg hw cz cw (sub cz) (sub cw) zn wn' e
  have hbase : ∀ z∈ball (0:ℂ) r \ bad, (χ z).comp (algebraMap E R) = σ.comp (algebraMap E L) := by
    intro z hz
    have hu := sub (ball_subset_closedBall hz.1)
    have nn := (clean z hz.2).1
    ext c
    rw [sel hu nn]
    change evalHom σ z hu nn (J (algebraMap E R c)) = σ (algebraMap E L c)
    have sc : J (algebraMap E R c) = algebraMap L D (algebraMap E L c) := by
      apply Subtype.ext
      change j (algebraMap E R c)=algebraMap L L⸨X⸩ (algebraMap E L c)
      rw [j.commutes]
      first | rfl | rw [HahnSeries.algebraMap_apply' (Γ:=ℤ) c, PowerSeries.algebraMap_apply,HahnSeries.ofPowerSeries_C,LaurentSeries.algebraMap_apply]
    rw [sc,eval_constant]
  have hder : ∀ z∈ball (0:ℂ) r \ bad, HasStrictDerivAt (fun t => χ t φ) (value Yd z) z ∧ value Yd z≠0 := by
    intro z hz
    have cz := ball_subset_closedBall hz.1
    have hu := sub cz
    obtain ⟨nn,_,_,out⟩ := clean z hz.2
    refine ⟨?_,exd z cz hu out (realize_regular σ dφ hu nn)⟩
    rw [de]
    apply (value_hasDeriv Yφ hu (realize_regular σ (J φ) hu nn)).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hu, isOpen_compl_singleton.mem_nhds nn] with w hw nw
    rw [sel hw nw]; rfl
  have hrel : ∀ z∈ball (0:ℂ) r \ bad, χ z b≠0 ∧ χ z b*value Y z = χ z a*(value Yd z)^m := by
    intro z hz
    have cz := ball_subset_closedBall hz.1
    have hu := sub cz
    obtain ⟨nn,_,out,_⟩ := clean z hz.2
    rw [sel hu nn]
    refine ⟨exb z cz hu out (realize_regular σ (J b) hu nn),?_⟩
    have me := congrArg (evalHom σ z hu nn) ide
    rw [map_mul,map_mul,map_pow] at me
    exact me
  have bound := mass hzero hinj hbase hder hrel
  rw [f0,show Real.pi*r^2=Real.pi/256 by dsimp [r]; ring] at bound
  exact bound

end DiscAreaProof

/-- Ring statement R for arbitrary coefficient extensions and every positive tensor degree. -/
theorem ring_disc_to_forms
    (g : ℕ) (hg : 0 < g) (F : Type) [Field F] [NumberField F] (A : Subalgebra F F⸨X⸩) (h : ℝ)
    (hp : ∀ a ∈ A, a.order ≤ 0) (H : HeightLe g A h)
    (E : Type) [Field E] [NumberField E] [Algebra F E] (m : ℕ) (hm : 0 < m) :
    FormsLe m (extend A E) (m * finrank F E * (h + (Real.log (256/Real.pi)/2) * finrank ℚ F)) :=
  ring_of_disc_area archimedeanDiscArea g hg F A h hp H E m hm

/-- The general positive-genus form of archive Pair 3. -/
theorem discHeightAt_to_heightWith
    (g r : ℕ) (hg : 0 < g) (ε B : ℝ) :
    DiscHeightAt g r ε B → HeightWith g r (1+ε) (1+ε) (B+4*r) := by
  intro hD F E _ _ _ _ _ C x j S hr hgen hexp hgood m hm
  have H := ring_disc_to_forms g hg F (regularOff j) _
    (regularOff_order_le j) (hD F C x j S hr hgen hexp hgood) E m hm
  apply formsLe_mono H
  have h1 : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have h3 : Real.log (256/Real.pi)/2 * finrank ℚ F ≤ 4*r :=
    (mul_le_mul_of_nonneg_right half_log_const_le_four (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h1 (by norm_num))
  unfold bound
  nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ (m:ℝ)*finrank F E by positivity)]

/-- Exact order of the outer quantifiers and hypotheses in the paired conjunct
of the archive's HeightAckermannBounds at a positive genus. -/
theorem heightAckermann_pair3 :
    ∀ s g : ℕ, 0 < g → g ≤ s →
      DiscHeightAt g s (1/(s+1)) (ack 19 (s+5)) →
      HeightWith g s (1+1/(s+1)) (1+1/(s+1)) (ack 19 (s+5)+4*s) := by
  intro s g hg _hgs
  exact discHeightAt_to_heightWith g s hg _ _

/-- The two clauses of the positive-genus archive conjunction, from its disc clause. -/
theorem heightAckermann_pair3_conjunct :
    ∀ s g : ℕ, 0 < g → g ≤ s →
      DiscHeightAt g s (1 / (s + 1)) (ack 19 (s + 5)) →
      DiscHeightAt g s (1 / (s + 1)) (ack 19 (s + 5)) ∧
        HeightWith g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s) :=
  fun s g hg hgs hD => ⟨hD,heightAckermann_pair3 s g hg hgs hD⟩

section Lattice
variable {k K M : Type} [CommRing k] [Field K] [Algebra k K] [AddCommGroup M] [Module K M] [Module k M]

/-- Logarithmic derivative of `t / (1 - t)`. -/
private theorem dlog_ratio (δ : Derivation k K M) (t : K) (ht0 : t ≠ 0) (ht1 : 1 - t ≠ 0) :
    (t / (1 - t))⁻¹ • δ (t / (1 - t)) = (t * (1 - t))⁻¹ • δ t := by
  have h1 : δ (1 - t) = -δ t := by rw [map_sub, Derivation.map_one_eq_zero, zero_sub]
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, h1, smul_neg, neg_smul, neg_neg,
    smul_smul, ← add_smul, smul_smul]
  congr 1
  field_simp
  ring

/-- Logarithmic derivative of `1 - t`. -/
private theorem dlog_one_sub (δ : Derivation k K M) (t : K) :
    (1 - t)⁻¹ • δ (1 - t) = (-(1 - t)⁻¹) • δ t := by
  rw [map_sub, Derivation.map_one_eq_zero, zero_sub, smul_neg, neg_smul]

/-- A polynomial of degree at most `m` with coefficients in a valuation ring, divided by `t ^ m`,
lies in the ring when `t⁻¹` does. -/
private theorem aeval_div_pow_mem (W : ValuationSubring K) (t : K) (ht0 : t ≠ 0) (ht : t⁻¹ ∈ W)
    (P : Polynomial k) (m : ℕ) (hdeg : P.natDegree ≤ m) (hc : ∀ i, algebraMap k K (P.coeff i) ∈ W) :
    Polynomial.aeval t P * t⁻¹ ^ m ∈ W := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e : P.coeff i • t ^ i * t⁻¹ ^ m = algebraMap k K (P.coeff i) * t⁻¹ ^ (m - i) := by
    rw [Algebra.smul_def, mul_assoc]
    congr 1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le him
    rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, one_mul]
  rw [e]
  exact W.mul_mem _ _ (hc i) (pow_mem ht _)

/-- A polynomial with coefficients in a valuation ring takes values in the ring on its elements. -/
private theorem aeval_mem (W : ValuationSubring K) (t : K) (ht : t ∈ W) (P : Polynomial k)
    (hc : ∀ i, algebraMap k K (P.coeff i) ∈ W) : Polynomial.aeval t P ∈ W := by
  rw [Polynomial.aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact W.mul_mem _ _ (hc i) (pow_mem ht _)

end Lattice

section ThreePointForms
variable {k : Type} [Field k]
local notation "K" => k⸨X⸩
local notation "D" => LaurentSeries.derivative k (V:=k)

/-- The ring-side three-point lattice, in the sufficiency direction, for the archive's
integrality test on the entire Laurent field. The parameter may be any element of the
fraction field generated by the subalgebra. -/
theorem isIntegralForm_three_point (m : ℕ) (A : Subalgebra k K) (v : AbsoluteValue k ℝ)
    (t : K) (ht : t ∈ Subfield.closure (A : Set K)) (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (P : Polynomial k) (hdeg : P.natDegree ≤ m) (hint : ∀ i, v (P.coeff i) ≤ 1) :
    IsIntegralForm m A ((Polynomial.aeval t P / (t*(1-t))^m) * (D t)^m) v := by
  intro W hW
  have hd (z : K) : formalD (E:=k) z = D z := rfl
  have hc (i) : algebraMap k K (P.coeff i) ∈ W := (hW _).mpr (hint i)
  have h1t : 1-t ≠ 0 := sub_ne_zero.mpr ht1.symm
  let K₀ := Subfield.closure (A : Set K)
  have su : 1-t ∈ K₀ := K₀.sub_mem K₀.one_mem ht
  by_cases h : t ∈ W
  · refine ⟨t/(1-t),K₀.div_mem ht su,?_⟩
    rw [←map_pow W.valuation,W.valuation_le_iff]
    refine ⟨⟨Polynomial.aeval t P,aeval_mem W t h P hc⟩,?_⟩
    have dlog : D (t/(1-t))/(t/(1-t)) = (t*(1-t))⁻¹*D t := by
      simpa only [smul_eq_mul,div_eq_inv_mul,hd] using dlog_ratio (formalD (E:=k)) t ht0 h1t
    change Polynomial.aeval t P * _ = _
    rw [dlog,mul_pow,inv_pow,div_eq_mul_inv,mul_assoc]
  · have ti := (W.mem_or_inv_mem t).resolve_left h
    let b := (-1)^m * (Polynomial.aeval t P * t⁻¹^m)
    have ib : b ∈ W := W.mul_mem _ _ (pow_mem (W.neg_mem _ W.one_mem) _) (aeval_div_pow_mem W t ht0 ti P m hdeg hc)
    refine ⟨1-t,su,?_⟩
    rw [←map_pow W.valuation,W.valuation_le_iff]
    refine ⟨⟨b,ib⟩,?_⟩
    have dlog : D (1-t)/(1-t) = (-(1-t)⁻¹)*D t := by
      simpa only [smul_eq_mul,div_eq_inv_mul,hd] using dlog_one_sub (formalD (E:=k)) t
    have e : ((-1:K)^m)*(-1)^m = 1 := by rw [←mul_pow]; norm_num
    change (-1)^m * (Polynomial.aeval t P*t⁻¹^m) * _ = _
    rw [dlog,mul_pow,show (-(1-t)⁻¹)^m = (-1:K)^m*((1-t)^m)⁻¹ by rw [neg_pow,inv_pow],
      div_eq_mul_inv,mul_pow,mul_inv,inv_pow]
    linear_combination (Polynomial.aeval t P * (t^m)⁻¹ * ((1-t)^m)⁻¹ * (D t)^m) * e
end ThreePointForms

end Wave12Pair3
