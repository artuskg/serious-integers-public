# Verified Cross-Library Interface Lemma: `ColdPrice ℚ + Menu P → LiouvilleFlatCertificate` (`C = 4`)

- **Status:** `[implication | kernel_verified | universal]` · Two-lineage (`Lean 4.34.1` empty-kernel replay + independent blind cross-family specification alignment **`PASS · GAP LABELS: NONE`**) · **Interface lemma** (`Gate C/D +0/+0`).
- **Provenance (Zone 2 — informed cross-library interface, NOT independent discovery):**
  - `[trusted_external_import | openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2]` (Lean `4.34.1`, Apache-2.0)
  - `[authoritative_source | alpoge-anon-claude@d4095ece07abc1a29b3b774a14932f72dc158b13]` (Lean `4.34.1`, Apache-2.0)
  - Built directly against pinned read-only upstream interfaces with zero copied or adapted upstream declarations and zero `v4.36.0` `.olean` mixing.
- **Explicit Scope & Non-Priority Guardrails:**
  - **Narrow premise:** Assumes `P : ColdPrice ℚ` and `OAI.NumberTheory.ABC.HeightPrice.Menu P` **alone** (zero dependence on `exists_price`, `ProductFormulaAt`, or `ArchOnly`).
  - **Scope limits:** $\mathbb{Q}$ only; universal constant `C = 4` is **not** claimed optimal; **no converse** is proved; **no Gate C or Gate D row credit** (`0/6` anchors, `0/41` rows).
  - **Prior art (no priority claim):** Stronger-premise singleton Liouville certificate bridges over $\mathbb{Q}$ were published earlier in December 2026 (`[EXTERNAL-HYP] [unchecked]`): Tau Ceti `T8` ($C = 1$), Tokuhiro Eto (`2612.04265v2` Theorem 5.9, $C = 2$), and Jose Brox `AP-001` (any $C > 1/2$). This landing contributes the clean, two-lineage kernel-verified `Menu P`-only Lean `4.34.1` interface binding both pinned upstream trees, serving as the exact verified base hypothesis for Milestone `M0★`.

## 1. LOAD-BEARING PROVED

### 1.1 Main Interface Theorem (`ColdToLiouville.bridge`, `audited`, `model_of_menu`, `checked_application`)

For every `P : OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ColdPrice ℚ` satisfying `OAI.NumberTheory.ABC.HeightPrice.Menu P`, [`BridgeColdPriceLiouvilleBridge.lean`](BridgeColdPriceLiouvilleBridge.lean) constructs a witness-preserving singleton `C : ArithmeticProofFramework.LiouvilleFlatCertificate` with:
1. **Exact price preservation (`Result P C`):** `C.K = {C.F}`, and on every labelled tensor `x`, `C.F.val x = quotePrice P x` (literally `P.real` on the exact one-atom-per-leg layout).
2. **Universal constant `4` (`FixedFour`):** Chosen before `x, N, v, s, H, S`. For every nonzero integral labelled tensor `x` in a support box of parameter `N ≥ 1`, arbitrary `s, H : ℝ`, and finite prime set `S`, the imported frequent $S$-adic approximation hypothesis at cost `4N` implies the stronger bound `C.F.val x ≤ max s 0`, hence the exact `LiouvilleFlatCertificate` inequality `v - κ * N ≤ max s 0`.
3. **Unchanged consumer application ([`BridgeColdPriceLiouvilleApply.lean`](BridgeColdPriceLiouvilleApply.lean)):** `ColdToLiouville.model_of_menu` feeds the constructed certificate directly into the unchanged Project-11 constructor `FlatRealization.nonempty_binaryGaussianModel_of_liouvilleFlat` to produce `Nonempty BinaryGaussianModel` (without invoking `exists_price`). A separate instantiation `ColdToLiouville.realized` / `ColdToLiouville.model` applies `ABC.HeightPrice.exists_price` strictly outside the conditional interface theorem.

### 1.2 Proof Mechanism Summary

- **Flat laws:** Monotonicity, Kronecker reindexing, arbitrary leg pushforwards (including merged and unused sites), positive dilation plus zero, shared-bit cost `width * log 2`, and two-site Euclidean metric matching are proved directly from `ColdPrice` and `OAI` flat/sum lemmas.
- **Box restriction & scalar gauge:** Pulling back to the finite support box preserves the power price `m F(x)` and bounds log cardinality by `m N`. Taking `D = insert 0 (image y)`, `B = max(8N, ∑ |T(z)|)`, `h = mB`, `ζ = 8N/B` yields `ζh = 8Nm ≥ 16` for `m ≥ 2`. For `d = ∏_{p∈S} p^(b p)` and `r = 4Nm`, the gauge `a(w) = log |d|_w - arch(w, r)` has finite support and mean `-r` by the **scalar** product formula alone; applying `Menu P` at `p = m max(s, 0)` gives `m F(x) ≤ m max(s, 0) + (width(D) + 1) * 300 / ζ`, and the original `Frequently atTop` quantifier forces `F(x) ≤ max(s, 0)`.

### 1.3 Guardrail #2 Controls (`BridgeColdPriceLiouvilleFreeze.lean` & `BridgeColdPriceLiouvilleAudit.lean`)

- **Nontrivial satisfier:** `ColdToLiouville.satisfier` (`Menu` witness) and `full_test` (scalar `1` at one origin leg, `S = {2}`, `H = 0`, `N = 1`, `s = 0`, `c = 4`, `2^b > exp(4m)`).
- **Proved exclusions:** `scalar_excluded` (`s = -1` forces all approximants to vanish and `b = 0`, contradicting saving) and `zero_excluded` (`bit_control` at unit distance has value `log 2 > 0`, ruling out zero evaluation).
- **Threshold boundary:** At `B = 8, ζ = 1`, `m = 2` achieves `ζh = 16 ≥ 16` while `m = 1` fails the `16` threshold.

### 1.4 Two-Lineage Independent Verification Receipts

1. **Author Lean `4.34.1` build & Gate-1 Freeze:** Sealed `BridgeColdPriceLiouvilleFreeze.lean` before proof work; compiled `247` `openai/math@25d68c07` + `639` `alpoge-anon-claude@d4095ece` + `4` strict SI modules (`-DautoImplicit=false -DwarningAsError=true`, zero diagnostics), `6/6` negative fixtures rejected.
2. **Independent Zero-Trust Empty-Kernel Coordinator Replay:** Rebuilt all `886/886` pinned upstream modules from scratch on Lean `4.34.1` (`5045d0056413266e57c625dcd7c365b10e377c52`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`) plus all `4/4` SI modules, matching all four `.olean` SHA-256 digests **byte-for-byte**:
   - `BridgeColdPriceLiouvilleFreeze.olean`: `8f51c1cc83571c7c84e140a5b6ede09f6b325ec65905ed60fa59bb36648e3f0a`
   - `BridgeColdPriceLiouvilleBridge.olean`: `1d42ad0e2b951794c10a2ca5983a280d41acee9e738c251b4449b641fbc935e9`
   - `BridgeColdPriceLiouvilleApply.olean`: `92c4da79bf54fa41c4b3650b45829375eab9816dc3c12882d45c2d6f1cb60475`
   - `BridgeColdPriceLiouvilleAudit.olean`: `d00a08889025216c5cc82cd583eb53e3711314a32c0e4bd4fcd8cf1029e17c33`
   - **Fresh kernel checker (`4/4`):** `leanchecker -v --fresh` passed (`rc = 0`, `stderr = 0` bytes) on all four modules.
   - **Axiom & dependency audit:** `85` SI declarations (`28 + 50 + 4 + 3`), `107,028` reachable declarations audited; axiom union strictly `{propext, Classical.choice, Quot.sound}`; `UNEXPECTED_AXIOMS = 0`, `SORRY_AX = 0`, `FORBIDDEN = 0`; route audit confirms `exists_price = false` and `legacy_route = false` on `ColdToLiouville.bridge`, `audited`, `model_of_menu`, and `checked_application`.
3. **Independent Blind Cross-Family Specification Alignment (`SI_BLIND_WORKER=1`):** **`VERDICT: PASS · GAP LABELS: NONE`** (report SHA-256 `d4c760af2ef65b83e74f3e34f551a1355b351ee3ef28bbe6dbe3fbf2c07fbfb1`), confirming all `25/25` replay artifacts, `886` upstream pins, literal alignment of `Freeze`/`Audit` against both upstream repositories, universal `P` and `C = 4` quantifier order, `exists_price = false` on all conditional roots, and unchanged Project-11 consumer invocation.

## 2. CONDITIONAL / PARTIAL / NUMERIC

- **Triviality pre-gate (`T`):** Under the post-Reset scorecard, this interface lemma holds gates `K`, `A`, and `P`; because stronger-premise paper bridges already exist publicly (Tau Ceti `T8`, Eto 5.9, Brox `AP-001`), it is explicitly recorded as a **verified cross-library interface lemma** (`Gate C/D +0/+0`) rather than a frontier claim.
- **Unconditional instantiation (`ColdToLiouville.model`):** Depends on upstream `ABC.HeightPrice.exists_price` (`openai/math@25d68c07`) and carries zero Gate D credit.

## 3. HUNCHES & UNEXPLORED BRIDGES

- This exact `ColdPrice ℚ + Menu P` interface defines the fixed-`H` ambient setting of post-Reset Milestone **`M0★`** (whether operational multiplicity `b_p` is additive under `⊗` on the mixed-square packet, and whether witness-preserving round-trip maps exist across all three authoritative trees).

## 4. FAILED / REFUTED / NEGATIVE REGISTER

- No contradiction found in the `Menu P → LiouvilleFlatCertificate (C = 4)` implication.
- Proved exclusions (`scalar_excluded` at `s = -1`, `zero_excluded` via unit-distance bit `log 2 > 0`, and `m = 1` threshold miss) guard against vacuity or degenerate constant evaluations.
- Stronger unclipped slope bound `C.F.val x ≤ s` remains paper-only for `s < 0` and is **not** exported by the Lean files.

## 5. DO-NOT-REDO & KILL CRITERIA

- **Reuse at exact pins:** Do not re-prove or re-replay this bridge unless `BridgeColdPriceLiouvilleFreeze.lean`, `openai/math@25d68c07`, or `alpoge-anon-claude@d4095ece` changes.
- **No Gate C/D credit:** Do not count this interface lemma toward frozen legacy `k/41` tallies or Gate D.
- **Rebuilding locally:** Using pinned read-only `external/openai-math` (`25d68c07`), `external/alpoge-anon-claude` (`d4095ece`), Lean `4.34.1`, and Mathlib `d13f23b7`, compile the `247` `OAI` + `639` Project-11 dependencies followed by `BridgeColdPriceLiouville{Freeze,Bridge,Apply,Audit}.lean` with `-DautoImplicit=false -DwarningAsError=true` and run `leanchecker -v --fresh` on each module.

## 6. Source File Checksums

| File | SHA-256 |
|---|---|
| [`BridgeColdPriceLiouvilleFreeze.lean`](BridgeColdPriceLiouvilleFreeze.lean) | `4bce505250729ead77ea7a922c121d92e768ab01996e540ddd80a8402c2ff19e` |
| [`BridgeColdPriceLiouvilleBridge.lean`](BridgeColdPriceLiouvilleBridge.lean) | `ccba94a21ada66ed75a92d094660c3fa640b3979b6fe673bf0e35831e439c436` |
| [`BridgeColdPriceLiouvilleApply.lean`](BridgeColdPriceLiouvilleApply.lean) | `6f8db7e6b2fffa533efd2d1a1b4d1b048fbc5eb5e572c023a971cef465dd3e3c` |
| [`BridgeColdPriceLiouvilleAudit.lean`](BridgeColdPriceLiouvilleAudit.lean) | `ee79ae38b12d4bdca279403e14dbca44e75864a07f25bd2f54f3a6fa95f49d99` |

```yaml
completion_record:
  schema_version: 2
  proved: "[implication | kernel_verified | universal] Two-lineage Lean 4.34.1 interface lemma: every P : ColdPrice Q satisfying ABC.HeightPrice.Menu P alone supplies a witness-preserving singleton LiouvilleFlatCertificate (C.F.val = quotePrice P, universal C = 4) feeding unchanged FlatRealization.nonempty_binaryGaussianModel_of_liouvilleFlat (exists_price=false, 886+4 byte-identical empty-kernel replay, 4/4 leanchecker --fresh, blind spec alignment PASS)."
  open_assumptions: "Q only; C = 4 not optimal; no converse; stronger-premise public bridges exist (Tau Ceti T8, Eto Thm 5.9, Brox AP-001); no priority claim; Gate C/D +0/+0."
  hunches: "Provides the exact verified hypothesis space (ColdPrice Q + Menu P) for post-Reset Milestone M0*."
  refuted: "Scalar slope s = -1 excluded; zero evaluation excluded by unit-distance bit (log 2 > 0); m = 1 misses the 16 threshold."
  do_not_redo: "Do not re-prove or re-replay while pins openai/math@25d68c07 and alpoge-anon-claude@d4095ece are unchanged; never claim Gate C/D credit or independent discovery."
  gate_c_delta: "0/6 anchors, 0/41 rows; Gate D +0/41 (interface lemma only)"
  research_leverage: "HIGH — Verified Lean 4.34.1 cross-library bridge anchoring post-Reset Milestone M0*."
  audit_needed: "None for the bridge itself (empty-kernel replay + blind cross-family spec alignment complete)."
  next_attack: "Launch post-Reset Milestone M0* (mixed-square tangent additivity & static footprint cut) directly on top of this interface."
  deliverables_sha256:
    freeze: "BridgeColdPriceLiouvilleFreeze.lean 4bce505250729ead77ea7a922c121d92e768ab01996e540ddd80a8402c2ff19e"
    bridge: "BridgeColdPriceLiouvilleBridge.lean ccba94a21ada66ed75a92d094660c3fa640b3979b6fe673bf0e35831e439c436"
    apply: "BridgeColdPriceLiouvilleApply.lean 6f8db7e6b2fffa533efd2d1a1b4d1b048fbc5eb5e572c023a971cef465dd3e3c"
    audit: "BridgeColdPriceLiouvilleAudit.lean ee79ae38b12d4bdca279403e14dbca44e75864a07f25bd2f54f3a6fa95f49d99"
```
