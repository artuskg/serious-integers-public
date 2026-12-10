# Stage-B Wave 10 Campaign W10-08 (`6 Pro`, Live Lean `4.34.1`): Second Graph Collapse — `ClassGroupsAndFields.Statement` ⟺ Three Leaf Clauses, `PolynomialValues` ⟹ `NotOntoNat`, and the Fueter–Pólya Quadratic Classification Behind `PairingUnique`

## 0. Custody, Environment & Strict Delivery Contract
- Attached archive: `statements_only.tar` (41 unmodified Lean `4.34.1` files; expected SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).
- **Verify the TAR SHA-256 first**, extract read-only, and keep all 41 extracted `.lean` files byte-for-byte unchanged throughout. Read `PolynomialValues.lean` (58 lines), `FueterPolyaConjecture.lean` (lines 1–46 and 262–284) and `ClassGroupsAndFields.lean` (142 lines) completely before writing anything.
- **No external network / tool bans:** NEVER run `lake`, `elan`, or `curl`; NEVER invoke any external repo connector; NEVER deliver `.zip` bundles. Call the local `lean` executable directly.
- **Live Lean `4.34.1` compilation:** Use the local pinned Lean `4.34.1` + Mathlib `v4.34.1` (`d13f23b7`) environment in your sandbox to compile your module against the three unmodified archive files with **zero errors, zero warnings, zero `sorry`, zero `admit`, zero custom `axiom`**, and every heartbeat setting positive with **`maxHeartbeats ≤ 1600000`** (never `maxHeartbeats 0`).
- **Imports:** exactly `Mathlib`, `PolynomialValues`, `FueterPolyaConjecture`, `ClassGroupsAndFields`. Earlier campaign modules are unavailable; every helper must come from these imports or from your single file.
- **Gate-A v3 concrete-type contract:** the signatures in §1.2 are locked character for character: fully qualified archive names, no local copy of an archive predicate, no added hypothesis, no weakened conclusion. Every exported theorem may depend ONLY on subsets of `{propext, Classical.choice, Quot.sound}` and NEVER on `PolynomialValues.statement`, `FueterPolyaConjecture.statement` or `ClassGroupsAndFields.statement`.
- **Pure-Mathematical Filter Rule:** Only compiled proofs, exact counterexamples and proved obstructions count. Never argue from human engineering timelines or library availability.
- **Single-fence inline delivery (MANDATORY):** End your reply with **EXACTLY ONE** closed ```` ```lean ```` code block containing the complete, self-contained Lean file `DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean`, including `#print axioms` for every locked theorem you export. No other Lean fence may appear in your reply.

---

## 1. Exact Mission & Locked `[lean-direct]` Target Signatures

### 1.1 Pre-flight verdicts
- **`ClassGroupsAndFields.Statement`** (`ClassGroupsAndFields.lean` line 137) is `CountsFiveExponentials ∧ countsSixExponentials` (lines 131 and 96): ten leaf clauses. Kernel-verified in pre-flight: at each level `DiscriminantMultiplicityWith` follows from `UnramifiedOutsideWith` (a field with `|discr| = D` is unramified outside `m = D`; same bound), `NearlyLinearWith` follows from `MalleUpperWith` at `a = 1` (the index condition is vacuous and the exponent is `1/1 + 1/(g+1)`), and the six-exponential level follows from the five-exponential level. **The ten clauses are equivalent to three** (A2).
- **`PolynomialValues.Statement`** (`PolynomialValues.lean` line 53) is `FewValues ∧ Sectors`. `FueterPolyaConjecture.Statement` (`FueterPolyaConjecture.lean` line 279) is `IntegerStatement ∧ RationalCase` with `IntegerStatement = PairingUnique ∧ NotOntoNat ∧ NoIntPairing` (line 267). Kernel-verified in pre-flight: `PolynomialValues.Statement → NotOntoNat` (A1). `PairingUnique` (line 23 of the same file) reduces to the classification of quadratic pairing polynomials (Priority B). No route was found from `PolynomialValues` or `FueterPolyaExplicit` to `NoIntPairing` (line 27) or `NoRatPairing` (line 37): a bijection `ℤ² → ℤ` is unbounded below, so `FewIfBelow` is silent, and the sector clauses concern `ℕ`-valued bijections. They are not targets, and no full-file edge into `FueterPolyaConjecture` is claimed.

### 1.2 Locked signatures
**Priority A (MANDATORY) — all four theorems.** The seed of §3 already proves A1a, A1b and A2a; A2b remains (about 100 further lines in the reference).
```lean
-- A1a
theorem landauFew_not_nat_subset
    (f : PolynomialValues.Arithmetic.Deduction.BinaryValues.BinaryPolynomial)
    (hL : PolynomialValues.Arithmetic.Deduction.BinaryValues.LandauFew f) :
    ¬ (Set.range (Nat.cast : ℕ → ℚ) ⊆
      Set.range (PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation f))

-- A1b
theorem polynomialValues_implies_notOntoNat (h : PolynomialValues.Statement) :
    FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NotOntoNat

-- A2a
theorem classGroups_allCountsWith_iff_three (C : ℕ → ℕ) :
    ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.AllCountsWith C ↔
      ClassGroupsAndFields.CountingFields.UnramifiedOutsideWith C ∧
      ClassGroupsAndFields.CountingFields.MalleUpperWith C ∧
      ClassGroupsAndFields.CountingFields.ClassGroupTorsionWith C

-- A2b
theorem classGroups_statement_iff_three_leaves :
    ClassGroupsAndFields.Statement ↔
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith
        (fun d l g =>
          ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
            ((d + 1) * l) g)
```

**Priority B (STRETCH, the main effort of this run once A compiles; in this order).** These four statements type-check against the archive. They were **not** compiled in pre-flight; §2.3 says exactly what was.
```lean
-- B1
theorem cantor_rigidity (e : ℕ × ℕ ≃ ℕ) (d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      ((x : ℤ) + (y : ℤ)) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + g) :
    g = 0 ∧ ((d = 3 ∧ e' = 1) ∨ (d = 1 ∧ e' = 3))

-- B2
theorem pairing_values_classification (e : ℕ × ℕ ≃ ℕ) (a b c d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      a * (x : ℤ) ^ 2 + 2 * b * (x : ℤ) * (y : ℤ) + c * (y : ℤ) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + g)
    (hfew : PolynomialValues.Arithmetic.Deduction.BinaryValues.FewIfBelow) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ g = 0 ∧ ((d = 3 ∧ e' = 1) ∨ (d = 1 ∧ e' = 3))

-- B3
theorem polynomialValues_implies_pairingUnique (h : PolynomialValues.Statement) :
    FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique

-- B4
theorem polynomialValues_implies_two_integer_conjuncts (h : PolynomialValues.Statement) :
    FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique ∧
    FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NotOntoNat
```

**Honest fallback.** If a Priority B theorem does not close, deliver A in full plus the largest compiled subset of the case lemmas of §2.3 with zero `sorry`, and say exactly which named endpoints compiled. Never weaken a locked signature to make it compile.

---

## 2. Pre-Flight Verified Architecture / Roadmap

### 2.1 What the seed already proves (kernel replay, axioms `propext`, `Classical.choice`, `Quot.sound` only)
- `landauFew_not_nat_subset`, `polynomialValues_implies_notOntoNat` (A1a, A1b): if the value set of `f` on `ℤ²` contains `ℕ`, then at least `N + 1` values lie in `[−N, N]`, against `C·N/√(log N)`.
- `atMost_subset`, `six_unramified_implies_discriminantMultiplicity`, `six_malleUpper_implies_nearlyLinear`, `classGroups_allCountsWith_iff_three` (A2a), `five_unramified_implies_discriminantMultiplicity`, `five_malleUpper_implies_nearlyLinear`, `classGroups_countsFive_iff_three`.
- `card_le_of_values_le`, `card_ge_of_cover`: for a bijection `e : ℕ × ℕ ≃ ℕ`, a finite set on which `e ≤ n` has at most `n + 1` points, and a finite set containing every point with `e ≤ n` has at least `n + 1`.
- `halfQuadratic`, `halfQuadratic_eval`, `definite_lower_bound`, `definite_excluded`: if `2·e(x, y) = a x² + 2b xy + c y² + d x + e' y + g` on `ℕ²` with `0 < a` and `b² < ac`, then `FewIfBelow` gives a contradiction. This is the only place where the hypothesis `FewIfBelow` is needed.

### 2.2 Priority A: the remaining step (A2b)
Statements compiled in the pre-flight reference (265 lines in total), inside the seed's `section ClassGroups`:
```lean
theorem tower_mono_right (h : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    AbcStatement.tower h x ≤ AbcStatement.tower h y

theorem tower_shift (h x : ℕ) : AbcStatement.tower h (2 ^ x) = AbcStatement.tower (h + 1) x

theorem le_succ_mul_self_of_le {d g : ℕ} (hd : d ≤ g) : d ≤ (g + 1) * g

theorem fiveExp_le_towerConst {k g : ℕ} (hk : k ≤ (g + 1) * g) :
    fiveExponentialsConstant k g ≤ towerConst g

theorem fiveExponentials_implies_sixExponentials (h : CountsFiveExponentials) :
    countsSixExponentials
```
- `tower_shift` is an induction on `h` from the defining equation `AbcStatement.tower (h + 1) x = 2 ^ AbcStatement.tower h x` (`ClassGroupsAndFields.lean` line 14).
- `fiveExp_le_towerConst`: `fiveExponentialsConstant k g = tower 5 (2 ^ (7 * (k + 4) ^ 4) * (g + 1) ^ 6)` (line 129) and `towerConst g = tower 6 ((g + 2) ^ 27)` (line 90), which equals `tower 5 (2 ^ ((g + 2) ^ 27))` by `tower_shift`. Use `(g + 1) ^ 6 ≤ 2 ^ (6 * (g + 1))` and `7 * (k + 4) ^ 4 + 6 * (g + 1) ≤ (g + 2) ^ 27`, which holds for `k ≤ (g + 1) * g` because `k + 4 ≤ (g + 2) ^ 2` and `13 ≤ (g + 2) ^ 19`.
- `fiveExponentials_implies_sixExponentials`: the counting clauses use `d ≤ g ⟹ d ≤ (g + 1) * g`; the torsion clause uses `d = finrank ℚ K ≤ g`, `l ≤ g`, hence `(d + 1) * l ≤ (g + 1) * g`. Enlarging a bound needs monotonicity of `AtMost` in its real argument, and of `C * x` in the natural number `C`.
- A2b: `Statement ↔ CountsFiveExponentials` by the previous item, then `classGroups_countsFive_iff_three`.
- Verified pitfall: `ring` did not finish within ten minutes on an identity between powers of a three-term sum with exponents `32` and `48`. Never expand `(g + 2) ^ 27`; argue with `Nat.pow_le_pow_left`, `Nat.pow_le_pow_right` and `Nat.lt_two_pow_self`.

### 2.3 Priority B: route, with its exact verification status
**Status.** Compiled in pre-flight: the seed lemmas of §2.1 only. Type-checked but not proved: B1–B4 and the two statements below. Checked on paper and by exhaustive search: the case analysis. The search covered all `27,216` tuples with `a, c ∈ [0, 3]`, `b ∈ [−3, 3]`, `d, e' ∈ [−3, 5]`, `g ∈ {0, 2, 4}`; requiring even, non-negative, pairwise distinct values on `0 ≤ x, y ≤ 70` that attain every `n ≤ 24` leaves exactly `(1,1,1,3,1,0)` and `(1,1,1,1,3,0)`. The same search for `a = b = c = 1`, `d, e' ∈ [−9, 11]`, `g ∈ [−6, 8]` leaves `(3,1,0)` and `(1,3,0)`.
```lean
-- I1
theorem pairing_totalDegree_two (h : PolynomialValues.Statement)
    (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ)
    (hval : ∀ x y : ℕ, MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) :
    f.totalDegree = 2

-- I2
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
        MvPolynomial.C (e' : ℝ) * MvPolynomial.X 1 + MvPolynomial.C (g : ℝ)
```
Write `q(x, y) = a x² + 2b xy + c y² + d x + e' y + g`, so `2·e(x, y) = q(x, y)` on `ℕ²`. Then `q ≥ 0`, `q` is injective on `ℕ²`, and exactly `n + 1` points have `q ≤ 2n` (seed).
1. **I1.** Apply `h.2.1` (`DegreeTwo`, `PolynomialValues.lean` line 41) with `s = 0`, `t = π/2`. The lattice points of `sector 0 (π/2)` (line 38) are exactly `0 ≤ z.1 ∧ 0 ≤ z.2`: one direction by `Real.cos_nonneg_of_mem_Icc` and `Real.sin_nonneg_of_mem_Icc`, the other with `r = √(x² + y²)` and `θ = Real.arccos (x / r)` (`Real.arccos_nonneg`, `Real.arccos_le_pi_div_two`, `Real.cos_arccos`, `Real.sin_arccos`). The campaign corpus holds a kernel-verified proof of this step.
2. **I2.** A polynomial of total degree `2` in two variables is the sum of its six monomials (`MvPolynomial.as_sum`, `MvPolynomial.coeff_eq_zero_of_totalDegree_lt`). The six values `F(x, y) = e (x, y)` at `(0,0), (1,0), (2,0), (0,1), (0,2), (1,1)` are natural numbers and determine the coefficients: `a = F(2,0) − 2F(1,0) + F(0,0)`, `b = F(1,1) − F(1,0) − F(0,1) + F(0,0)`, `d = −F(2,0) + 4F(1,0) − 3F(0,0)`, `g = 2F(0,0)`, and symmetrically `c`, `e'`.
3. **Sign and degenerate cases.** `a < 0` or `c < 0`: `q` is negative far out on an axis. `a = 0`: `q(x, 0) = d x + g` forces `d ≥ 1`; if `b < 0` a row `y` with `2b y + d < 0` becomes negative; if `b ≥ 0` the rows `y = 0, …, K` are arithmetic progressions with steps `2b y + d`, and `Σ_{y ≤ K} 2/(2b y + d) > 1` for suitable `K` (`K = d` if `b = 0`; divergence of the harmonic series if `b ≥ 1`, `Real.tendsto_sum_range_one_div_nat_succ_atTop`), so more than `n + 1` points have `q ≤ 2n` for large `n`. `c = 0` is symmetric (`Equiv.prodComm`).
4. **`a, c ≥ 1`, `b² < ac`:** `definite_excluded` (seed).
5. **`a, c ≥ 1`, `b < 0`, `b² ≥ ac`:** exact identities `q(−b t, a t) = a (ac − b²) t² + (a e' − b d) t + g` and `q(−b t + i, a t) = a (ac − b²) t² + (a e' − b d) t + a i² + d i + g`. If `b² > ac` the first is negative for large `t`. If `b² = ac`, each line `i` is an arithmetic progression with step `λ = a e' − b d`; `λ ≤ 0` contradicts injectivity or positivity, and for `λ ≥ 1` the lines `i = 0, …, λ` contain more than `n + 1` points with `q ≤ 2n` for large `n`.
6. **`a, c ≥ 1`, `b ≥ 1`, `(a, b, c) ≠ (1, 1, 1)`:** with `s = x + y`, `q ≥ s² − L s + g` on `ℕ²` (`L = max(|d|, |e'|)`), and `q ≥ (10/9) s² − L s + g` when `x, y ≥ s/3`. For `2n = 2500 j²` every point with `q ≤ 2n` has `s ≤ 50 j + O(1)`, and the points with `x, y ≥ s/3` and `48 j ≤ s ≤ 50 j` are excluded for large `j`: fewer than `n + 1` points remain.
7. **`(a, b, c) = (1, 1, 1)` (B1).** Parity at `(0,0), (1,0), (0,1)` gives `g` even and `d, e'` odd. Assume `e' ≤ d` (otherwise swap the coordinates) and put `h = (d − e')/2`, `r = (1 + e')/2`, `m_s = (s² + e' s + g)/2`. Then `e(x, s − x) = m_s + h x` and `m_{s+1} − m_s = s + r`. `h = 0` is not injective. `h ≥ 2`: for `s = h j − r` with `j` large, `e(0, s + 1) = e(j, s − j)`. `h = 1`: `r ≤ 0` gives `e(0, s + 1) = e(s + r, −r)` for `s ≥ −r`; `r ≥ 2` leaves `m_0 + 1` unattained; so `r = 1`, the anti-diagonals tile `[m_0, ∞)`, and surjectivity at `0` gives `g = 0`.
8. **B3, B4.** Combine I1, I2 and B2 with `h.1` (`FewValues`, which unfolds to `FewIfBelow`), then rewrite the polynomial identity of I2 with `a = b = c = 1`, `g = 0`; B4 adds A1b.

### 2.4 Mathlib `v4.34.1` names verified by live `#check`
`Finset.card_le_card_of_injOn`, `Finset.card_image_of_injective`, `Finset.card_range`, `Finset.card_le_card`, `Finset.card_product`, `Finset.card_filter_le`, `Finset.sum_range_id_mul_two`, `Set.ncard_le_ncard`, `Set.Finite.subset`, `Set.BijOn`, `MvPolynomial.as_sum`, `MvPolynomial.coeff_eq_zero_of_totalDegree_lt`, `MvPolynomial.eval_monomial`, `MvPolynomial.eval_X`, `MvPolynomial.eval_C`, `MvPolynomial.funext`, `MvPolynomial.ext`, `MvPolynomial.totalDegree`, `MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`, `Real.tendsto_sum_range_one_div_nat_succ_atTop`, `Real.pi_div_two_pos`, `Real.cos_nonneg_of_mem_Icc`, `Real.sin_nonneg_of_mem_Icc`, `Real.sin_nonneg_of_nonneg_of_le_pi`, `Real.arccos_nonneg`, `Real.arccos_le_pi_div_two`, `Real.cos_arccos`, `Real.sin_arccos`, `Real.sq_sqrt`, `Real.sqrt_nonneg`, `Real.lt_log_iff_exp_lt`, `Real.lt_sqrt`, `Real.rpow_nonneg`, `Nat.le_ceil`, `div_lt_iff₀`, `Equiv.prodComm`, `Nat.pow_le_pow_left`, `Nat.pow_le_pow_right`, `Nat.pow_lt_pow_right`, `Nat.lt_two_pow_self`, `Nat.le_self_pow`, `Int.natCast_dvd`, `Int.emod_two_eq_zero_or_one`, `Int.even_or_odd`, `Fin.sum_univ_two`.

---

## 3. Quality, Verification & Formatting Checklist
1. Keep the proof modular and fast (`maxHeartbeats 1600000` maximum; NEVER `maxHeartbeats 0`).
2. Compile cleanly with `0` errors and `0` warnings on your sandbox's Lean `4.34.1` + Mathlib `d13f23b7` against unmodified `PolynomialValues.lean`, `FueterPolyaConjecture.lean` and `ClassGroupsAndFields.lean`.
3. Run `#print axioms` on every locked theorem you export and verify zero `sorryAx` and zero dependency on an archive `statement`.
4. Report the measured TAR SHA-256, the compiler version, the compile exit code, the warning and error counts, the axiom union, and exactly which of A1a, A1b, A2a, A2b, B1, B2, B3, B4 compiled.
5. Keep the prose concise and factual, and put the complete compiled module inside **EXACTLY ONE** closed ```` ```lean ```` fence at the end of your response.

**Compiled starting file.** The seed below compiles as it stands with the four allowed imports (`0` errors, `0` warnings). Extend it; you may reorganise it, but keep every locked signature exact.
```lean
import Mathlib
import PolynomialValues
import FueterPolyaConjecture
import ClassGroupsAndFields

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace W10Collapse

/-! ## A1. Few values exclude `ℕ ⊆ range` -/

open PolynomialValues.Arithmetic.Deduction.BinaryValues in
theorem landauFew_not_nat_subset
    (f : PolynomialValues.Arithmetic.Deduction.BinaryValues.BinaryPolynomial)
    (hL : LandauFew f) :
    ¬ (Set.range (Nat.cast : ℕ → ℚ) ⊆ Set.range (integerEvaluation f)) := by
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

/-! ## A2. `ClassGroupsAndFields`: ten leaves reduce to three -/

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
    AllCountsWith C ↔ CountingFields.UnramifiedOutsideWith C ∧ CountingFields.MalleUpperWith C ∧
      CountingFields.ClassGroupTorsionWith C :=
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

end ClassGroups

/-! ## Counting lemmas for a pairing `e : ℕ × ℕ ≃ ℕ` (used by the stretch tier) -/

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

/-! ### The positive definite case: `FewIfBelow` replaces the transcendence step -/

open PolynomialValues.Arithmetic.Deduction.BinaryValues in
/-- The rational binary polynomial whose value at an integer point is half of
`a x² + 2 b x y + c y² + d x + e' y + g`. -/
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

/-- Completing the square: a positive definite integral quadratic polynomial is bounded below. -/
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
/-- The positive definite case of the quadratic classification is excluded by `FewIfBelow`. -/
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

end W10Collapse

#print axioms W10Collapse.polynomialValues_implies_notOntoNat
#print axioms W10Collapse.classGroups_allCountsWith_iff_three
#print axioms W10Collapse.classGroups_countsFive_iff_three
#print axioms W10Collapse.card_le_of_values_le
#print axioms W10Collapse.card_ge_of_cover
#print axioms W10Collapse.definite_excluded
```
