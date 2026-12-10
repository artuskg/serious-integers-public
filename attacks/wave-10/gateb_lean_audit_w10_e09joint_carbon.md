# Stage-B Gate-B Audit #20 · Historic E09-Joint Full Closure (`33 → 32` Generating SCCs)

**Gate-B Verdict: `PASS` (`[lean-direct]` certified without qualification)** at pinned `HEAD` `30448bedf7290ede47186793c4d38b2343268752`.

Candidate Module #70 ([DirectArrow_E09Joint_Complete.lean](../lean_direct/DirectArrow_E09Joint_Complete.lean), authored in [astra_w10_e09_badindex_attempt.md](astra_w10_e09_badindex_attempt.md)) compiles unchanged on pinned **Lean `4.34.1`** (`commit 5045d0056413266e57c625dcd7c365b10e377c52`) + **Mathlib `v4.34.1`** (`commit d13f23b723b8a846827a245b89c10fc7d3f11612`), passes `leanchecker -v` kernel replay with bit-identical `.olean` digest, passes an exhaustive `212/212` stored-declaration `#print axioms` + `Lean.collectAxioms` audit (`0` `sorryAx`, `0` custom axioms, `0` archive `.statement` dependencies across `68,166` transitive kernel constants, `3/3` positive `sorryAx` controls), and passes an independent Gate-A v3 fresh consumer type-check confirming literal kernel `Expr` equality:

```lean
AbcInequalityFields.Statement → AbcInequalityRationals.Statement → SzpiroConjectureSharp.Statement
```

All Kodaira bad-prime cases (`I_n` for $n \ge 1$ split and nonsplit, `II`, `III`, `IV`, `I_0*`, `I_m*` for $m \ge 1$, `IV*`, `III*`, `II*`) are proved unconditionally at **all primes $p$, including wild primes $p = 2, 3$**, closing `W1010.BadIndexGoal` and collapsing the 41-file campaign hypergraph from **`33` to `32` generating SCCs**.

---

## 1. Custody, Unmodified Archive & SHA-256 Receipts

All 41 regular Lean files in [statements_only/](../../statements_only/statements_only/) were compared byte-for-byte against the immutable `346,624`-byte source TAR and against their pinned `HEAD` Git blobs before and after verification: **`41/41` matched byte-for-byte (`0` diffs)**. Candidate Module #70 and its three local Wave-10 prerequisites also matched their `HEAD` Git blobs byte-for-byte before and after all compiler, replay, and consumer runs.

| Object | Lines / Bytes | Git Blob (`HEAD`) | SHA-256 |
|---|---:|---|---|
| Immutable source archive (`statements_only.tar`, `41` files) | `41` files / `346,624` B | — | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| [AbcInequalityFields.lean](../../statements_only/statements_only/AbcInequalityFields.lean) | `89` / `2,266` B | `HEAD` verified | `6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9` |
| [AbcInequalityRationals.lean](../../statements_only/statements_only/AbcInequalityRationals.lean) | `51` / `926` B | `HEAD` verified | `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` |
| [SzpiroConjectureSharp.lean](../../statements_only/statements_only/SzpiroConjectureSharp.lean) | `255` / `9,400` B | `HEAD` verified | `b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9` |
| [SzpiroConjecture.lean](../../statements_only/statements_only/SzpiroConjecture.lean) (R3 composition check) | `195` / `7,103` B | `HEAD` verified | `5b263260bd27c4c5df723b5ad31f7bdfaf741e150e8454b59d168a8b76e0c77d` |
| [DirectArrow_E09Joint_Complete.lean](../lean_direct/DirectArrow_E09Joint_Complete.lean) (**Module #70**, before & after) | `1,297` / `64,495` B | `ae75379a4ec8c15978c10bcf1fb8d2114ebd8665` | `e127a3da74ddf3f796a0b86e76bbfa8bf88e5e9df5a4410a58ad31c770bfb2d1` |
| `DirectArrow_E09Joint_Complete.olean` (kernel-replayed, both runs) | — | — | `5a7176499d75cd27b3a3977eda14c66e79de656da5314a0c033a7ed0019feb54` |
| [DirectArrow_W10_E09_OverField_Complete.lean](../lean_direct/DirectArrow_W10_E09_OverField_Complete.lean) (`W10-01`) | `1,635` / `76,931` B | `1c7c492526e61fc81cfc27fb2969082bc758ad89` | `aae29e6f5184fa170577482c0222f082cd64e5afcca7e9e16897941b27a59567` |
| `DirectArrow_W10_E09_OverField_Complete.olean` (freshly replayed) | — | — | `0c4f95b28057419c410a1e5a2ac4db4f8f86e8e7b78d63dc7368a46c1da6d6f1` |
| [DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean](../lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean) (`W10-09`) | `2,639` / `121,865` B | `2fcb4b30d0a0c40c87caa56e4adc8a789d26a4bb` | `047ed7bcffe602b416ff1955e677a26a98b2fc086e6292ccae2b0355275197d7` |
| `DirectArrow_W10_E09_OverRationals_Conj12_Complete.olean` (freshly replayed) | — | — | `a0119b19485dbc80721d4a9fec7266ceb28bb21c7803ff9cb6451b02d49e8b66` |
| [DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean) (`W10-10`) | `1,276` / `59,998` B | `27e08b66382e68f367f459368f650eae5faf47dc` | `86e0761049125c8eac9d19f4a324d7a38ec9524cee3b9ee132934ad948571f5e` |
| `DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.olean` (freshly replayed) | — | — | `7c2c9f4d9e8afde9d7d9b51add8f4632c02aec625e7ac346812c06b777525dc4` |
| [astra_w10_e09_badindex_attempt.md](astra_w10_e09_badindex_attempt.md) (author report) | `43` / `6,611` B | `fd33314a859f3dd972d2860334f0528e28dd95e1` | `b7372c64227de31d670702d081dea66fc20f2771b2784c701b16b3d6dfc7846c` |
| [gateb_lean_audit_w10_batch2a_astra.md](gateb_lean_audit_w10_batch2a_astra.md) (Audit #19) | `120` / `20,723` B | `c405abdda6121f42de134c6b90c2762a2c4366bc` | `9a1e989e230e8c737b26db6996f56a83bd733698c3896a7f6833f5b220662bfa` |

---

## 2. Independent Lean `4.34.1` Compile, Kernel Replay & Exhaustive Axiom Scan

Module #70 sets `set_option autoImplicit false` and `set_option maxHeartbeats 1000000` ([DirectArrow_E09Joint_Complete.lean#L17-L18](../lean_direct/DirectArrow_E09Joint_Complete.lean#L17-L18)), strictly within the positive heartbeat ceiling `0 < 1,000,000 ≤ 1,600,000`. Stripping comments and strings across Module #70 (and across all `70` tracked modules in `attacks/lean_direct/`) found **`0` occurrences** of `sorry`, `sorryAx`, `admit`, custom `axiom`, `unsafe`, `partial`, `implemented_by`, `@[extern]`, or `maxHeartbeats 0`.

We executed both full topological `verify-all --timeout 180` (rebuilding `W10-01`, `W10-10`, `W10-09`, and `DirectArrow_E09Joint_Complete` in a clean isolated directory) and direct `python3 tools/lean_4341_toolkit.py compile --timeout 180` on `DirectArrow_E09Joint_Complete.lean` unchanged (*lean_4341_toolkit.py#L669-L776* *(private archive)*). Both runs produced the identical `.olean` digest `5a7176499d75cd27b3a3977eda14c66e79de656da5314a0c033a7ed0019feb54`.

| Verification Run | Compile Exit / Wall `s` | Warnings / Errors | `leanchecker -v` Exit / Wall `s` | Axiom Audit Exit / Wall `s` | Stored Decls / Theorems | Positive `sorryAx` Controls |
|---|---:|---:|---:|---:|---:|---:|
| `W10-01` (`OverField_Complete`, prereq) | `0` / `14.045s` | `0` / `0` | `0` / `5.021s` | `0` / `6.668s` | `263` / `256` | `2/2` |
| `W10-10` (`BadPrime_LocalIndex_Partial`, prereq) | `0` / `6.402s` | `0` / `0` | `0` / `4.337s` | `0` / `6.064s` | `98` / `89` | `1/1` |
| `W10-09` (`OverRationals_Conj12_Complete`, prereq) | `0` / `13.578s` | `0` / `0` | `0` / `5.414s` | `0` / `6.652s` | `319` / `310` | `2/2` |
| **Module #70 (`verify-all --timeout 180`)** | **`0` / `20.485s`** | **`0` / `0`** | **`0` / `4.425s`** | **`0` / `6.922s`** | **`212` / `174`** | **`3/3`** |
| **Module #70 (`compile --timeout 180` direct)** | **`0` / `22.377s`** | **`0` / `0`** | **`0` / `4.592s`** | **`0` / `8.010s`** | **`212` / `174`** | **`3/3`** |

An independent non-exporting kernel inspector (`modifyEnv (·.setExporting false)`) enumerated all **`212` stored kernel constants** owned by `DirectArrow_E09Joint_Complete` (`174` theorems, `32` definitions, `2` inductive structures `OriginSection` and `DifferenceChord`, `2` constructors, `2` recursors; `0` axioms, `0` unsafe, `0` partial), ran a real `#print axioms` command on every single one of the `212` constants, and cross-checked its output against `Lean.collectAxioms`:

- **Exact `#print axioms` vs `Lean.collectAxioms` agreement:** `212/212` (`0` mismatches; all `19` explicit `#print axioms` commands in [DirectArrow_E09Joint_Complete.lean#L1279-L1297](../lean_direct/DirectArrow_E09Joint_Complete.lean#L1279-L1297) also printed `[propext, Classical.choice, Quot.sound]`).
- **Transitive archive-placeholder scan:** Traversing the full `getUsedConstantsAsSet` closure (`68,166` distinct kernel constants) against all `41` archive `.statement` names (`AbcInequalityFields.statement`, `AbcInequalityRationals.statement`, `SzpiroConjectureSharp.statement`, and the remaining `38` archive placeholders) found **`0` dependencies**.
- **Positive `sorryAx` controls (`3/3`, `100%`):** Both `Lean.collectAxioms` and `#print axioms` detected `[propext, sorryAx, Classical.choice, Quot.sound]` on `AbcInequalityFields.statement`, `AbcInequalityRationals.statement`, and `SzpiroConjectureSharp.statement`.

| Exact Per-Declaration Axiom Set (`DirectArrow_E09Joint_Complete`) | Count |
|---|---:|
| `∅` (none) | `0` |
| `{propext}` | `20` |
| `{propext, Quot.sound}` | `31` |
| `{propext, Quot.sound, Classical.choice}` | `161` |
| **Total stored declarations audited** | **`212`** |

---

## 3. Gate-A v3 Independent Fresh Consumer Type-Check

In an isolated `tempfile.TemporaryDirectory()`, a fresh Lean `4.34.1` consumer (`GateAv3FreshConsumer.lean`) imported unmodified `AbcInequalityFields`, `AbcInequalityRationals`, `SzpiroConjectureSharp`, `SzpiroConjecture`, `DirectArrow_E09Joint_Complete`, and [DirectArrow_Szpiro_UnifMordell.lean](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean) (`R3`), compiled with **`exit 0` in `4.291s` (`0` warnings, `0` errors)**, and passed **`leanchecker -v GateAv3FreshConsumer` with `exit 0` in `4.784s`** (`.olean` SHA-256 `cc22167716d0562211700ff243aaa115a4580d99acd6208885f08672bdb93a49`):

1. **Literal Kernel `Expr` AST Check (`LITERAL_KERNEL_AST_MATCH=TRUE`):** Inspected `(← getEnv).find? ``abc_fields_and_rationals_implies_szpiroSharp` directly in the kernel environment and verified its `Expr` is literally `.forallE _ (Const AbcInequalityFields.Statement) (.forallE _ (Const AbcInequalityRationals.Statement) (Const SzpiroConjectureSharp.Statement) .default) .default` with zero loose bound variables, zero extra implicit/typeclass binders, and zero local redefinitions.
2. **All Exported Signatures & Unpacked Archive Projections (`#print axioms` = `{propext, Classical.choice, Quot.sound}` on all `8/8`):**
   - `fresh_gateA_curried : AbcInequalityFields.Statement → AbcInequalityRationals.Statement → SzpiroConjectureSharp.Statement`
   - `fresh_gateA_conj : AbcInequalityFields.Statement ∧ AbcInequalityRationals.Statement → SzpiroConjectureSharp.Statement`
   - `fresh_gateA_overRationals : AbcInequalityRationals.Statement → SzpiroConjectureSharp.OverRationals`
   - `fresh_gateA_badIndex : ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W → ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ W.Δ → SzpiroConjectureSharp.Corollaries.localIndex (W.baseChange ℤ_[p]) ≤ W.Δ.natAbs.factorization p`
   - `fresh_gateA_unpacked`: Unpacked all `3` number-field sharp bounds (`SzpiroFieldSharpWith`, `JInvariantHeightFieldSharpWith`, `GeneralisedSzpiroFieldSharpWith` at `C d m = 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72`) and all `3` rational sharp bounds (`max(max(|c₄|³, c₆²), 1728|Δ|) ≤ B¹²`, `faltingsHeightInt W ≤ Real.log B`, and `∀ k ≥ 1, (tamagawaProduct W : ℝ) ≤ (2*k)^(2^k) * B^(12/k)` at the literal `sInf (oggValues _)` conductor) directly from unmodified [SzpiroConjectureSharp.lean#L237-L252](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L237-L252).
   - `fresh_gateA_ordinary_szpiro : AbcInequalityFields.Statement → AbcInequalityRationals.Statement → SzpiroConjecture.Statement` (composing with `szpiroSharp_implies_szpiro` from `R3`).
   - `wildCurve2_typeIII_bound` and `wildCurve3_typeIII_bound`: Kernel-replayed `localIndex ≤ 2` via `W1011.index_typeIII` on both unnormalized globally minimal wild-prime Type III counterexample charts identified in Audit #19 (`(0, 1, 0, 2, 0)` at $p = 2$, $\Delta = -448$, $2 \nmid a_2$; and `(2, -1, 0, 3, 0)` at $p = 3$, $\Delta = -1728$, $3 \nmid a_1$).
3. **Adversarial Negative Type-Perturbation Controls (`4/4` rejected with `rc = 1`):** Lean `4.34.1` rejected dropping `AbcInequalityFields.Statement`, dropping `AbcInequalityRationals.Statement`, dropping `IsGloballyMinimal W` from `W1011.badIndex`, and strengthening `≤` to `<` in `W1011.badIndex`.

---

## 4. Mathematical & Specification Audit of `W1011.badIndex`

**Mathematical Specification Verdict: `PASS` (zero gaps, zero wild-prime exceptions, zero vacuity).**

1. **Zero `Nat.card = 0` Infinite-Index Loophole:** In Mathlib, `AddSubgroup.index H = Nat.card (G ⧸ H)` evaluates to `0` if `G ⧸ H` is infinite, which would make `H.index ≤ n` vacuously true if finiteness were omitted. Every index bound in `W1010` and `W1011` excludes this completely:
   - `index_le_of_origin_labels` ([DirectArrow_E09Joint_Complete.lean#L303-L327](../lean_direct/DirectArrow_E09Joint_Complete.lean#L303-L327)) calls `W1010.index_le_of_labels` ([DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L24-L33](../lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean#L24-L33)) with explicit `[Finite L]` on `Option L` and applies `Nat.card_le_card_of_injective`, proving `G ⧸ H` injects into a finite type (so `G ⧸ H` is finite and `1 ≤ localIndex W`).
   - `index_le_four_of_two_classes` ([DirectArrow_E09Joint_Complete.lean#L687-L728](../lean_direct/DirectArrow_E09Joint_Complete.lean#L687-L728)) proves surjectivity of `![0, o, i, o + i] : Fin 4 → G ⧸ H` and applies `Nat.card_le_card_of_surjective` from `Fin 4`, again forcing `G ⧸ H` to be finite.
   - Index-one cases (`II`, `II*`, `NoSingularIntegralPoint`) prove `nonsingularPoints W = Set.univ`, giving `localIndex W = 1` literally.
2. **Exactness of the Archive's `localIndex` and Unit-Change Invariance:** Over `ℚ_[p]`, `changePointEquiv` and `padicChangeEquiv` ([DirectArrow_E09Joint_Complete.lean#L99-L186](../lean_direct/DirectArrow_E09Joint_Complete.lean#L99-L186)) verify the full Weierstrass chord-and-tangent group-law covariance (including vertical, tangent, and distinct-abscissa cases) to establish an additive group isomorphism `((C • W).baseChange ℚ_[p]).toAffine.Point ≃+ (W.baseChange ℚ_[p]).toAffine.Point` for every `C : VariableChange ℤ_[p]` (`C.u ∈ ℤ_[p]ˣ`). Because `pointUnitChangePadic_mem_iff` preserves `nonsingularPoints` in both directions, `localIndex (C • W) = localIndex W`.
3. **Unit-Scale Tate Chart via `IsGloballyMinimal W` (All $p$, Including $p = 2, 3$):** `minimal_unit_tate_chart` ([DirectArrow_E09Joint_Complete.lean#L770-L864](../lean_direct/DirectArrow_E09Joint_Complete.lean#L770-L864)) tracks `C.u = 1` through every translation/shear step of Tate's algorithm (`cuspShift_lift`, `tate_vertical_orders`, `tate_cubic_step`, and the terminating `chart_star` loop with measure `W.Δ.valuation - (j + 6)`), where the underlying $\mathbb{F}_p$ double-root and cusp shifts in `W1009` ([DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean#L15-L122](../lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean#L15-L122)) explicitly cover $p = 2$ and $p = 3$ by exhaustive finite decision and $p \ge 5$ algebraically. Any branch reaching `HasCoefficientOrders (C • U) 1 2 3 4 6` with `C = (1, r, s, t)` is lifted mod $p^6$ via `W1009.integer_approx_chart` to an integer translation `(1, r₀, s₀, t₀) • W` divisible by $(p, p^2, p^3, p^4, p^6)$, whose $p$-scaling produces an integral model of discriminant $|W.\Delta| / p^{12} < |W.\Delta|$, contradicting `IsGloballyMinimal W`.
4. **Division-Free Origin & Chord Identities Across All Kodaira Symbols (Including $p = 2, 3$):**
   - **Universal `SingularOrigin` reduction ([DirectArrow_E09Joint_Complete.lean#L208-L235](../lean_direct/DirectArrow_E09Joint_Complete.lean#L208-L235)):** When $p \mid a_3, a_4, a_6$, the $\mathbb{Z}$-polynomial syzygy $2(y^2 + a_1 x y - x^3 - a_2 x^2) - x(a_1 y - 3x^2 - 2a_2 x) - y(2y + a_1 x) = x^3$ has leading coefficient $+1$, forcing $\bar{x}^3 = 0 \implies \bar{x} = 0$ and $\bar{y}^2 = 0 \implies \bar{y} = 0$ in **every** characteristic (including $p = 2, 3$). Every point outside `nonsingularPoints W` is therefore an `OriginSection` with $p \mid x, y$, and any bad difference $A - B \notin \mathtt{nonsingularPoints}(W)$ yields an integral `DifferenceChord A B` via monic quadratic integrality of $\ell^2 + a_1 \ell = A.x + B.x + D.x + a_2$.

| Kodaira Chart $\kappa$ | Proved `localIndex` Bound | Valuation Lower Bound $v_p(\Delta)$ | Mechanism & Wild-Prime ($p = 2, 3$) Verification |
|---|---:|---:|---|
| `I_0` | — (excluded) | $0$ (contradicts $p \mid \Delta$) | Eliminated immediately by `ht.2.1` ([L1222-L1224](../lean_direct/DirectArrow_E09Joint_Complete.lean#L1222-L1224)). |
| `I_n` ($n \ge 1$, split & nonsplit) | $\le n$ | $= n$ | If `NoSingularIntegralPoint W`, index is `1 ≤ n`. Otherwise translation to a singular lift gives $p \nmid b_2$ (even at $p = 2$, $c_4 = b_2^2 - 24 b_4 \equiv b_2^2 \pmod 2$, so $2 \nmid c_4 \implies b_2 \in \mathbb{Z}_2^\times$). Hensel Jacobian $-b_2 \in \mathbb{Z}_p^\times$ centers $p^{n+1} \mid a_3, a_4$ (`node_center`, [L871-L943](../lean_direct/DirectArrow_E09Joint_Complete.lean#L871-L943)). Each section has unique depth $1 \le k \le \lfloor n/2 \rfloor$; `2k = n` admits no bad chord (`constant_depth` $\implies p^{n+1} \mid a_6$, `1` label), while `2k < n` gives opposite distinct tangent roots $\bar{\ell} \ne -\bar{a}_1 - \bar{\ell}$ (`(2\ell + a_1)^2 - 4(\ell^2 + a_1\ell - a_2) = b_2 \not\equiv 0`, valid at $p = 2$ since $\bar{b}_2 = \bar{a}_1^2 \ne 0$, `2` labels), totaling $(n - 1) + 1 = n$ ([L1071-L1135](../lean_direct/DirectArrow_E09Joint_Complete.lean#L1071-L1135)). |
| `II` | $= 1$ | $\ge 2$ (`≥ 1` used) | `W1010.index_one_of_typeII`: cusp coordinates force $p \mid x, y \implies p^2 \mid a_6$, contradiction ([L1226-L1228](../lean_direct/DirectArrow_E09Joint_Complete.lean#L1226-L1228)). |
| `III` | $\le 2$ | $\ge 3$ | `shear_cusp` ([L547-L577](../lean_direct/DirectArrow_E09Joint_Complete.lean#L547-L577)) applies unit shear `(1, 0, s, 0)` solving $s^2 + a_1 s - a_2 \equiv 0, 2s + a_1 \equiv 0 \pmod p$ (resolving Audit #19's unnormalized $p = 2, 3$ charts!), preserving $b_8$ and forcing $p^2 \nmid a_4'$, so `W1010.normalized_index_le_two` applies. |
| `IV` | $\le 3$ | $\ge 4$ | `shear_cusp` + `tate_a4_order_two` gives orders `(1, 1, 1, 2, 2)` with $p^3 \nmid b_6$; `quadratic_index 1` ([L475-L539](../lean_direct/DirectArrow_E09Joint_Complete.lean#L475-L539), [L579-L586](../lean_direct/DirectArrow_E09Joint_Complete.lean#L579-L586)) labels by roots of $Y^2 + \bar{c} Y - \bar{e} \in \mathbb{F}_p[Y]$ using the division-free identity $(\bar{c} + 2\bar{y}_B)(2\bar{y}_B + \bar{c}) - 4(\bar{y}_B^2 + \bar{c}\bar{y}_B - \bar{e}) = \bar{c}^2 + 4\bar{e} \ne 0$ (separable at $p = 2$ as $\bar{c}^2 \ne 0$). |
| `I_0*` | $\le 4$ | $\ge 6$ | `index_typeIStar_zero` ([L658-L685](../lean_direct/DirectArrow_E09Joint_Complete.lean#L658-L685)): `y_two` gives $p^2 \mid y$, and `starDigit` $(x/p \bmod p)$ is a root of the separable degree-3 cubic $X^3 + \bar{b} X^2 + \bar{d} X + \bar{e}$ (`cubicD ≠ 0`); equal labels on a bad chord force $3\bar{x}^2 + 2\bar{b}\bar{x} + \bar{d} = 0 \implies \mathrm{cubicD} = 0$ by ring identity (valid at $p = 2, 3$). |
| `I_m*` ($m = n + 1 \ge 1$) | $\le 4$ | $\ge m + 6 \ge 7$ | `index_typeIStar_succ` ([L730-L765](../lean_direct/DirectArrow_E09Joint_Complete.lean#L730-L765)): orders `(1, 1, ≥2, ≥3, ≥4)` with $p^2 \nmid a_2$ reduce the cubic to $X^2(X + \bar{b}) = 0$ ($\bar{b} \ne 0$). Outer sections ($\bar{x} = -\bar{b}$) lie in one coset $o$ (since $3(-\bar{b})^2 + 2\bar{b}(-\bar{b}) = \bar{b}^2 \ne 0$ with coefficient $3 - 2 = 1$ in all characteristics!), and bad differences of inner sections ($\bar{x} = 0$) have third root $-\bar{b}$ (`outer`), so `![0, o, i, o + i]` surjects onto $G/H$. |
| `IV*` | $\le 3$ | $\ge 8$ | `star_coordinates` gives $p^2 \mid x, y$; `quadratic_index 2` ([L541-L545](../lean_direct/DirectArrow_E09Joint_Complete.lean#L541-L545)) uses $p^5 \nmid b_6$ to separate labels into $\le 2 + 1 = 3$ cosets at all $p$. |
| `III*` | $\le 2$ | $\ge 9$ | `deep_coordinates` gives $p^2 \mid x, p^3 \mid y$; any bad chord has $p \mid \mathrm{slope}, p^3 \mid \mathrm{intercept}$, forcing $p^4 \mid a_4$ via `pair_eq`, contradicting $p^4 \nmid a_4$ ([L436-L455](../lean_direct/DirectArrow_E09Joint_Complete.lean#L436-L455)). |
| `II*` | $= 1$ | $\ge 10$ (`≥ 1` used) | `deep_coordinates` ($p^2 \mid x, p^3 \mid y$) forces $p^6 \mid a_6$, contradicting $p^6 \nmid a_6$; `OriginSection W` is empty ([L414-L434](../lean_direct/DirectArrow_E09Joint_Complete.lean#L414-L434)). |

5. **Same-File Layer-2 Witnesses ([DirectArrow_E09Joint_Complete.lean#L1144-L1214](../lean_direct/DirectArrow_E09Joint_Complete.lean#L1144-L1214)):** `exists_nontrivial_satisfier` exhibits a nonsingular 5-adic `I_3` curve $y^2 + xy + 5y = x^3$ ($\Delta = -16750, c_4 = -119$) with distinct `OriginSection`s $(0,0)$ and $(0,-5)$ (exact depth $1$) and a nonempty `DifferenceChord`; `exists_counterexample_without_key_hyp` exhibits $y^2 = x^3 + 5^6$ and $(0, 125)$ breaking `OriginSection` emptiness when `¬ p^6 ∣ a₆` is dropped in `II*` and proving `IsEmpty (DifferenceChord A A)`.

---

## 5. Hypergraph Generating SCC Collapse (`33 → 32`) & 70-Module Census

### Hypergraph Condensation & Irredundancy (`33 → 32`)

Across all `41` released `statements_only` modules, the `9` audited unary full-file implications (`R1–R9`, [webui_audit_w4_08_carbon_check.py#L377-L427](../checks/webui_audit_w4_08_carbon_check.py#L377-L427)) condense `EffectiveMordell ⇔ MordellPlaneCurves` (`R2`, `R8`) into the unique 2-file SCC, yielding **`40` SCCs** and `7` inter-SCC unary edges landing on `6` distinct target SCCs (`AbcInequalityFields`, `SzpiroConjecture`, `EffectiveFaltings`, `UniformMordellCount`, `DedekindConjecture`, `EffectiveRidout`).

- **Prior hypergraph (`E08-Joint` only):** `E08-Joint` (`(BombieriLangHeights, BombieriLangConjecture) ⇒ BombieriLangHypersurface`) eliminates `{BombieriLangHypersurface}`, leaving `40 - 6 - 1 = 33` generating SCCs.
- **Updated hypergraph (`E08-Joint` + `E09-Joint`):** `abc_fields_and_rationals_implies_szpiroSharp` certifies `E09-Joint` (`(AbcInequalityFields, AbcInequalityRationals) ⇒ SzpiroConjectureSharp`), whose two premises are reached from `{AbcInequalityRelative}` (via `R1`) and `{AbcInequalityRationals}` respectively, and whose target `{SzpiroConjectureSharp}` is disjoint from the `7` previous target SCCs (while transitively feeding `{SzpiroConjecture}` via `R3`).
- **Closure & Minimality Certificate:** Forward hypergraph closure from the resulting **`32` source-minimal SCCs** reaches **`41/41` archive statements (`100%`)**. Dropping **any single one** of the `32` generating SCCs strictly loses coverage (`32/32` irredundant).

### 70-Module Cumulative Tracked Lean `4.34.1` Census (`HEAD` `30448bedf7290ede47186793c4d38b2343268752`)

All `70` tracked `.lean` proof modules in `attacks/lean_direct/` end in LF (`100%`) and contain zero forbidden tokens:

| Tracked Census Stratum | Modules | Physical Lines | Stored Declarations | Path-Sorted TSV Ledger SHA-256 |
|---|---:|---:|---:|---|
| Audit #18 baseline (*gate-b-v13.tsv* *(private archive)*) | `65` | `54,206` | `8,157` | `1a40eb9ad04e8d0f29c1a1f961821cdd657ee1331627ae7eca9a738d8185b318` |
| Audit #19 cross-family PASS (`W10-09`, `W10-10`) | `+2` | `+3,915` | `+417` | — |
| Audit #19 tracked mechanical receipts (`Wave10_BMY_*`, `Wave10_CoreEngine_IsDisc_*`) | `+2` (`69`) | `+2,768` (`60,889`) | `+479` (`9,053`) | `47476bd9066c33e79c08cbc8a5e6858d1b1781ee94a24480446eeaa9d37fe6f8` |
| **Audit #20 cross-family PASS (`DirectArrow_E09Joint_Complete.lean`)** | **`+1`** | **`+1,297`** | **`+212`** | — |
| **Cumulative Tracked Census at `30448bed...`** | **`70`** | **`62,186`** | **`9,265`** | `2f758c68ecf371fa76344c5fb1e30c2fcaa1f441068a38b8b26d9589cd40ddcb` |
