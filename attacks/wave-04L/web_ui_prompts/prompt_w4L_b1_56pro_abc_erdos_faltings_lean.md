# Stage-B Wave 4L-b1 (`GPT-5.6-Pro` `[lean-direct]` Bundle #1: `R1` + `B34` + `R4`)

## 0. Sandbox & Protocol Rules (MANDATORY — Read First!)
1. **Offline Sandbox — NO External Tools or Connectors:** Your sandbox does NOT have `lean`/`lake` installed and has NO outbound internet. **Do NOT attempt to install `elan`/`lean`, run `curl`/`git`, or invoke ANY GitHub connector or external repository action.** Simply read the attached `statements_only.tar` locally, write the complete self-contained `.lean` file to `/mnt/data/DirectArrow_AbcRel_Erdos_Faltings.lean`, and return it as a downloadable file (NO `.zip` bundles!). Our local pinned Lean `4.34.1` + full Mathlib (`d13f23b7`) harness will compile your file unchanged and send exact compiler diagnostics if a Turn-2 polish is needed.
2. **Zero Spec Drift (`[lean-direct]`):** Import the unmodified archive modules verbatim:
   ```lean
   import AbcInequalityRelative
   import AbcInequalityFields
   import ErdosSzemeredi
   import EffectiveFaltingsCosets
   import EffectiveFaltings
   ```
   - **NEVER** re-declare or alter any archive `Statement` type.
   - **NEVER** reference any `Foo.statement` (`sorry` placeholder), `sorry`, `admit`, or custom `axiom`.
   - Avoid `whnf` blowup: NEVER ask `decide`, `norm_num`, or `exact_mod_cast` to unfold giant `tower`/`2^2^x`/`ack` terms — generalize numeric bounds over abstract `(a b x : ℕ)`!
   - Include `#print axioms` for all 3 top-level target theorems at the bottom of the file.

## 1. Gate-A Locked Target Signatures (ALL THREE MUST APPEAR VERBATIM AT TOP LEVEL)

```lean
theorem abcRelative_implies_abcFields :
    AbcInequalityRelative.Statement → AbcInequalityFields.Statement

theorem erdosSzemeredi_threeSets_implies_manyTerms :
    ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets →
    ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms

theorem effectiveFaltingsCosets_implies_effectiveFaltings :
    EffectiveFaltingsCosets.Statement → EffectiveFaltings.Statement
```

## 2. Exact Proof Blueprints (Verified Against the Attached TAR)

### Target 1 (`R1`): `AbcInequalityRelative.Statement → AbcInequalityFields.Statement`
Read `AbcInequalityRelative.lean` and `AbcInequalityFields.lean` from `statements_only.tar`. Note that `absoluteLogHeight` and `logarithmicRadical` are definitionally equal (`rfl`) across the two namespaces.
- **`SharpInequalityFixedDegree` (`d n : ℕ`):**
  - If `d = 0`, `finrank ℚ F = 0` contradicts `0 < Module.finrank ℚ F` (`Module.finrank_pos` since `NumberField F` implies `Nontrivial F` and `FiniteDimensional ℚ F`).
  - For `d ≥ 1`, specialize `h.1 d n` (`AbcRelativeFixedDegree`) to `k = ℚ`, `F = F` (using `Algebra ℚ F`), where `finrank ℚ F = d`, `finrank ℚ ℚ = 1`, `Real.log |(discr ℚ : ℝ)| = 0` (via `NumberField.rootDiscr_def` and `NumberField.rootDiscr_rat`), and `(1 + Real.log 1) ^ E = 1`.
- **`SharpInequalityAllDegrees` (`d n : ℕ`):**
  - Follows from `SharpInequalityFixedDegree` plus `2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) ≤ 2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))` for `d ≥ 1` (since `160 ≤ 80 * (d + 1)` and `2 ≤ d + 1` and `m ≤ 2 ^ m`). Handle `d = 0` vacuously as above.
- **`InequalityFixedDegree` (`t : ℕ`):**
  - Specialize `h.2.2 t` (`SlopeOneExplicit`). Note `tower 2 x = 2 ^ 2 ^ x` by `rfl`, `B t = 2 ^ (2 ^ 13 * (t + 2)) ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) = C t`, and `0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F` because `discr F ≠ 0` (`NumberField.discr_ne_zero F`) implies `(1 : ℝ) ≤ |(discr F : ℝ)|` (`Int.one_le_abs`). Hence `B t * D + C t * L ≤ C t * (D + L)`.

### Target 2 (`B34`): `ErdosSzemeredi.ThreeSets → ErdosSzemeredi.ManyTerms`
Read `ErdosSzemeredi.lean` from `statements_only.tar`.
- Given `h3 : ThreeSets`, `h d n : ℕ`, `hh : 2 ≤ h`, `F` with `finrank ℚ F ≤ d`, `A : Finset F` nonempty:
  - Let `A0 := A.erase 0`, `m := #A0`.
  - If `m = 0`, then `A ⊆ {0}` so `#A = 1` (since `A.Nonempty`); both `sums h A` and `prods h A` are nonempty (`≥ 1`), and `1 ^ (h - 1/(n+1)) = 1 ≤ c * max ...`.
  - Define the parameter `n' := (h - 1) ^ 2 * (n + 1) - 1`, so `n' + 1 = (h - 1) ^ 2 * (n + 1)`, and threshold `T := tower 9 (10 ^ 9 * (n' + 1) ^ 2 + d)`.
  - First prove the **abstract tower inequality** (WITHOUT unfolding `tower 9`!):
    - `10 ^ 9 * (n' + 1) ^ 2 + d = 10 ^ 9 * (h - 1) ^ 4 * (n + 1) ^ 2 + d ≤ 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d`,
    - hence `2 ^ h * T ^ h ≤ tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)` (using `a + 1` at the base of `tower 9` so `tower 9 (K + 1) ≥ (tower 9 K) ^ h * 2 ^ h` for `h ≤ K`, since `2 ^ (2 ^ (K+1)) = (2 ^ (2 ^ K)) ^ 2` — even simpler: prove `tower_succ_base : ∀ k x, 1 ≤ k → 2 ≤ x → (tower k x) ^ 2 ≤ tower k (x + 1)` and iterate, or show `x ≥ 2` gives `tower 1 (x+1) = 2 * tower 1 x`, `tower 2 (x+1) = (tower 2 x)^2`, `tower 3 (x+1) ≥ (tower 3 x) ^ (tower 2 x)` where `tower 2 x ≥ 2 * h`!).
  - **Small case `m < T`:** Then `#A ≤ m + 1 ≤ T`, so `(#A : ℝ) ^ (h - 1/(n+1)) ≤ (#A : ℝ) ^ h ≤ (T : ℝ) ^ h ≤ (c h d n : ℝ) * 1 ≤ c h d n * max ...` (since `sums h A` is nonempty, `1 ≤ max (#(sums h A)) (#(prods h A))`).
  - **Large case `T ≤ m`:** Note `#A ≤ m + 1 ≤ 2 * m`, so it suffices to bound `m ^ (h - 1/(n+1))` and pay a factor `2 ^ h` (absorbed by `c h d n`!).
    - By contradiction, assume BOTH `#(sums h A0) < m ^ (h - 1 / ((h - 1) * (n + 1)))`? Even cleaner: let `δ := 1 / ((n' + 1 : ℝ)) = 1 / ((h - 1) ^ 2 * (n + 1))`. Wait: `(#A : ℝ) ^ (h - 1/(n+1)) ≤ 2 ^ h * m ^ (h - 1/(n+1))`, and `2 ^ h ≤ c h d n`! So if `max (#(sums h A0)) (#(prods h A0)) < m ^ (h - 1/(n+1))` (using `sums h A0 ⊆ sums h A`, `prods h A0 ⊆ prods h A`):
      - Telescope `∏_{k=1}^{h-1} (#(sums (k+1) A0) / #(sums k A0)) = #(sums h A0) / m < m ^ (h - 1 - 1/(n+1))`, so by pigeonhole there exists `1 ≤ i ≤ h - 1` with `#(sums (i+1) A0) < m ^ (1 - 1/((h-1)*(n+1))) * #(sums i A0)`.
      - Similarly there exists `1 ≤ j ≤ h - 1` with `#(prods (j+1) A0) < m ^ (1 - 1/((h-1)*(n+1))) * #(prods j A0)`.
      - Note `sums (i+1) A0 = A0 + sums i A0` (or at least `#(A0 + sums i A0) = #(sums (i+1) A0)`) and `#(A0 * prods j A0) = #(prods (j+1) A0)`.
      - Also `0 ∉ A0` and `0 ∉ prods j A0` (since `F` is a field, product of nonzero elements is nonzero!), and `#A0, #(sums i A0), #(prods j A0) ≤ m ^ (h - 1) =: N`, with `T ≤ m ≤ m ^ (h - 1) = N`!
      - Apply `h3 d n' F hF A0 (sums i A0) (prods j A0) N`! Since `N ^ (-(1 / (n' + 1))) = (m ^ (h - 1)) ^ (-1 / ((h - 1)^2 * (n + 1))) = m ^ (-1 / ((h - 1) * (n + 1)))`, `h3` forces EITHER `#(A0 + sums i A0) > m * #(sums i A0) * m ^ (-1/((h-1)*(n+1)))` OR `#(A0 * prods j A0) > m * #(prods j A0) * m ^ (-1/((h-1)*(n+1)))`, contradicting the pigeonhole choices!

### Target 3 (`R4`): `EffectiveFaltingsCosets.Statement → EffectiveFaltings.Statement`
Read `EffectiveFaltingsCosets.lean` and `EffectiveFaltings.lean` from `statements_only.tar`.
- Write explicit 1-to-1 structural transport maps (and roundtrip `rfl` lemmas) between the identically defined structures in the two namespaces:
  - `EffectiveFaltingsCosets.AbelianSetting.AbelianVariety F` ↔ `EffectiveFaltings.AbelianSetting.AbelianVariety F`
  - `EffectiveFaltingsCosets.AbelianSetting.AbelianVariety.Charts` ↔ `EffectiveFaltings.AbelianSetting.AbelianVariety.Charts`
  - Verify `Coordinates`, `IsLawOn`, `Homogeneous`, `coeffHeight`, `OffCosetsWith`, and `AdditionLawsExist` transport across the equivalence!
- From `h.1` (`ExplicitWith vojtaConst`), instantiate `a := EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump^[5] EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst`:
  - `Computable a` from `h.1.1 5`
  - `OffCosetsWith a (fun g d => a (g + d))` by transporting `h.1.2.2.2.1`
  - `∀ b, a b ≤ ack 17 (b + 5)` from `h.1.2.1 5` (since `12 + 5 = 17`!)
  - `AdditionLawsExist` by transporting `h.1.2.2.1`!

## 3. Compiler-Verified Mathlib `v4.34.1` Signatures (Live `#check` Output)

```lean
NumberField.rootDiscr_def : ∀ (K : Type u_1) [inst : Field K] [inst_1 : NumberField K],
  NumberField.rootDiscr K = ↑|NumberField.discr K| ^ (↑(Module.finrank ℚ K))⁻¹
NumberField.rootDiscr_rat : NumberField.rootDiscr ℚ = 1
NumberField.discr_ne_zero : ∀ (K : Type u_1) [inst : Field K] [inst_1 : NumberField K], NumberField.discr K ≠ 0
Module.finrank_self : ∀ (R : Type u_1) [inst : Semiring R] [StrongRankCondition R], Module.finrank R R = 1
Real.log_one : Real.log 1 = 0
@Real.log_nonneg : ∀ {x : ℝ}, 1 ≤ x → 0 ≤ Real.log x
ack_mono_left : ∀ (n : ℕ), Monotone fun m => ack m n
ack_mono_right : ∀ (m : ℕ), Monotone (ack m)
lt_ack_right : ∀ (m n : ℕ), n < ack m n
@Finset.card_image_le : ∀ {α : Type u_1} {β : Type u_2} {s : Finset α} {f : α → β} [inst : DecidableEq β],
  (Finset.image f s).card ≤ s.card
@Finset.card_erase_of_mem : ∀ {α : Type u_1} {s : Finset α} {a : α} [inst : DecidableEq α],
  a ∈ s → (s.erase a).card = s.card - 1
```

## 4. Deliverables (NO `.zip` files!)
1. `/mnt/data/DirectArrow_AbcRel_Erdos_Faltings.lean` — complete, self-contained, zero-`sorry`, zero-custom-axiom Lean `4.34.1` file implementing all 3 locked top-level theorems + `#print axioms`.
2. Short summary in your reply listing all helper lemmas and confirming zero `sorry` / zero external connectors.
