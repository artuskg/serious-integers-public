# Gate-B Audit #32 · Module #95 passes · 95 of 95 pinned modules certified

This is an independent cross-family audit by Opus 5.5 (max). It covers Astra's Wave 17 Module #95 and its author consumer at pin `a345d3fdd84c76b0f6ec8ef6885ffab22a9cb57a`, using Lean `4.34.1` and Mathlib `v4.34.1`. The audit made no commit. It modified, staged or removed no tracked file. It wrote three untracked files: this report, the check script [`opus55_gateb_audit32_m95_check.py`](../checks/opus55_gateb_audit32_m95_check.py) (SHA-256 `7c58e60c1baf7073f75b93058953ac3ec2575d37d222f474160e87d24be290d1`, 139,009 bytes, 2,365 lines) and one wiki inbox entry. All Lean work ran in temporary directories created by Python's `tempfile.TemporaryDirectory()` and in a scratch area outside the repository. Receipts were kept there.

## 0. Verdicts

| Object | Gate A custody | Gate B mechanical | Specification |
|---|---|---|---|
| Module #95 `Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode` | **PASS** | **PASS** | Blocks 1–4: **PASS + QUALIFY** |
| Author consumer `Wave17_M95_Consumer` | **PASS** | **PASS** | Restates all 218 source-level public theorems; adds 14 boundary theorems |

| Block | Content | Verdict | Main qualification |
|---|---|---|---|
| 1 | Value groups, DVR top-wedge 1-bit | **PASS + QUALIFY** | Needs top degree, finite-dimensional $\Omega$ and a DVR. The bound $\le1$ is not shown to be attained. `four_lattice_exact` is generic module algebra. |
| 2 | Moving frame, sharp $d_0(E_1)=6$ | **PASS + QUALIFY** | The costs are the module's fixed-field tensor costs over $\mathbb Q_2$, not `finLogNorm`; Astra's List A #2 is confirmed. The chart engine is conditional, while $E_1$ is unconditional; List A #3 is confirmed. |
| 3 | Archimedean $J_{q,d}=J_q^d$, real factor, counterexample | **PASS + QUALIFY** | The counterexample is a sound theorem about Mathlib's total `Measure.prod`, whose junk value on the non-s-finite inputs is the same for $\mu$ and $2\mu$. It is not an obstruction for product measures. |
| 4 | Split node, `IsDualising`, four-lattice sequence | **PASS + QUALIFY** | `nodeSum_single` assumes a unique node and empty fibres elsewhere; List A #5 is confirmed. No model in the module discharges those hypotheses. |

Passing #95 takes the certified inventory from 94/94 to **95/95** pinned modules.

## 1. Executive table

| Quantity | Module #95 | Author consumer |
|---|---|---|
| Source bytes / lines | 398,486 / 7,491 | 132,857 / 2,140 |
| Source SHA-256 | `2cf347278db0342e8b327510b34f1fe1885f23e5b79427fff30b25fc0692879d` | `7777b1e7480877169069a2d69bb5fdf6d2f7725a61dc5327594d0b55406e74c0` |
| Toolkit compile / replay / stored-declaration audit (s) | 68.095 / 24.488 / 5.803 | 11.41 / 4.163 / 5.742 |
| Fresh strict compile / `leanchecker -v` replay (s) | 52.924 / 24.501 | 11.58 / 3.93 |
| `.olean` SHA-256 (toolkit = fresh = author) | `d57a1ebbc14c2b62e3b250de2b94101e52138710d6aaff2fc96ee7e6f71b109d` | `00669063731b44c0da71cf61f868a6cc97a3b61c823a121ee97049a8a022c6da` |
| Stored declarations / theorem constants | 934 / 700 | 237 / 235 |
| Kinds | def 219, theorem 700, inductive 5, constructor 5, recursor 5 | def 2, theorem 235 |
| Closure via `getUsedConstantsAsSet` (closure A = superset closure B) | 64,386 | 64,635 |
| Axiom union | `propext`, `Classical.choice`, `Quot.sound` | `propext`, `Classical.choice`, `Quot.sound` |
| `sorryAx` / custom axioms / `.statement` / `Lean.ofReduceBool` / `Lean.trustCompiler` / `native_decide` | 0 / 0 / 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 / 0 / 0 |
| Archive placeholders reaching `sorryAx` (positive controls) | 8/8 | 8/8 |
| Arrow scan: patterns × theorem constants | 744 × 700 = 520,800; 0 hits, 0 undecided | 744 × 235 = 174,840; 0 hits, 0 undecided |
| Independent walker time (s) | 77.998 | 72.59 |
| Gate-B verdict | **PASS** | **PASS** |

| Run | Result | Time (s) |
|---|---|---:|
| Toolkit `init-statements` + `verify-all`, 10 modules | 10/10 pass | 12.13 + 642.635 |
| Fresh clean-room rebuild, attempt 2, 18 objects | 18/18; strict flag proven effective | 438.968 wall |
| Bad-module controls | 6/6 behave as expected | 63.51 |
| Auditor consumer `GateB32FreshM95`, strict | exit 0, 0 warnings, 0 errors; replay exit 0 | 5.998 + 3.885 |
| Exact arithmetic (SymPy 1.14.0) | 40/40 | 0.211 |
| Source specification anchors | 122 module + 14 boundary + 10 archive + 8 Mathlib, all good | 1.168 |
| `--selftest` (Python) | 32/32, exit 0 | under 1 |
| `--selftest --work` (Python and the six Lean controls, separate work directory) | 32/32 and 6/6, exit 0 | 88.3 wall |

## 2. Scope, pin and toolchain

- Pinned base: `a345d3fdd84c76b0f6ec8ef6885ffab22a9cb57a`. Every corpus input was read with `git cat-file` at the pin or compared byte for byte with the pin.
- Lean `4.34.1` at `5045d0056413266e57c625dcd7c365b10e377c52`, Mathlib `v4.34.1` at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The `lean` binary has SHA-256 `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554` and `leanchecker` has `cfde41cb11dde58c84e9c60c551fd104bb2fc1104ad44dca932a923120272a35`. The script reads the toolchain paths at run time from the pinned toolkit's defaults, and no path is stored.
- Inputs of the brief: the TAR *`statements_only.tar`* *(private archive)*, Module [#95](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean), the [author consumer](Wave17_M95_Consumer.lean), the [author report](astra_w17_m95_stabilization_valuegroup_archimedean_bmy_lean.md), the prior audit [#31](opus55_gateb_audit31_m91_m94.md) and the *toolkit* *(private archive)*.
- Module #95 imports `Mathlib.FieldTheory.Differential.Basic`, `LangSilvermanConjecture`, `BogomolovMiyaokaYau` and Module #94. Its local closure is #94, #93, #91 (`Wave16_LaneA_…`), #90 (`DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1`), `DirectArrow_W12_AllDiscToForms_RemainingPairs`, `DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional` and the Wave 11 and Wave 10 engines, with all eight archive files. Every prerequisite was compiled again here.

## 3. Gate A — custody

Four snapshots were taken: `c1_before_lean` before the Lean work, `c2_before_write` before the deliverables were written, `c3_before_publish` before the inbox entry was drafted and `c4_before_submit` immediately before it was submitted. Two more were taken by the repository copy of the script: `c2r_repo_copy`, and `c3r_default_run` in the final default run, which also wrote the SymPy and spec receipts quoted in §16. Each one checked the same items, and each passed. A first `c3` attempt failed on the reference ledger, as explained below. [Custody stage](../checks/opus55_gateb_audit32_m95_check.py#L260)

- **TAR.** 346,624 bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. It has 41 regular members, all `.lean`, plus one directory entry. All 41 members equal their pinned blobs and their working-tree files (41/41 each). They total 314,896 bytes and 7,424 lines, with inventory digest `1ebeaff7def9bf84b9a34c2c96b91c24495a208fdb82042fd36c6a631174c336`.
- **Brief digests.** Module #95, the consumer and the author report match the brief's byte counts and SHA-256 values and equal their pinned blobs. The toolkit (`ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9`), `wiki/tools/validate_wiki.py`, `wiki/tools/submit_inbox.py` and the Audit #31 report also equal the pin.
- **Reference document.** `STRENGTH_LEDGER.md`, read only for Gate C, equalled the pin at `c1_before_lean` and `c2_before_write`. The curator's commit `0a754b3` then modified it. The first `c3` run therefore failed; its receipt `custody_c3_attempt1_ledger_drift.json` is kept. The custody stage now records the ledger as a reference: it reports the ledger's drift without failing, and it fails instead if any commit since the pin touches an audited input. §11 checks the ledger rows that this report cites.
- **Author base.** The author ran at `1527e6b67c2f4a85be0f396639e70ff5501bbf55`. That commit is an ancestor of the pin, 21 commits earlier, and the archive, the TAR and Module #94 are unchanged between the two.
- **Moving HEAD.** HEAD was `422b4603e4ec`, two commits after the pin, at `c1_before_lean`. It was `46f55d93da19`, seven commits after the pin, at `c2_before_write`, and `776d4e88df0c`, 10 commits after the pin, at `c3_before_publish`. At `c4_before_submit` it was `39e59bb3dd4b`, 11 commits after the pin. The intervening commits add 34 files, modify 28 and rename 15. The modifications are `STATUS.md`, `STRENGTH_LEDGER.md`, `timestamps/README.md`, `wiki/INDEX.md`, `wiki/ledger/merge_log.jsonl` and 23 pages under `wiki/pages`. They come from the curator's wiki v21 pass and its timestamp receipts. The renames move 15 inbox entries to `wiki/archive_inbox`, Astra's #95 entry among them. No commit touches an audited input: the module, the consumer, the author report, the archive, the TAR, the toolkit, the wiki tools or `attacks/lean_direct`, which holds 95 modules at the pin and at HEAD.

## 4. Gate B — the pinned toolkit, byte for byte

The toolkit was taken from a `git archive` export of the pin and run unmodified: `init-statements` (12.13 s), then `verify-all` (642.635 s) on a staging copy of the pinned `attacks/lean_direct` blobs plus the consumer. Each row compiles the module, replays it with `leanchecker -v` and audits every stored declaration with `Lean.collectAxioms`. Each row also requires every imported archive placeholder to reach `sorryAx`. The toolkit's generated audit command uses `maxHeartbeats 0`; the template digest is `1de5019b960ac2e4410a22778d05ca1f01ca66d9203a34679e46c0c0a1f7621c`. The independent walker of §6 reran the same closures under a finite cap of 1,600,000. All 10 rows pass. [Toolkit stage](../checks/opus55_gateb_audit32_m95_check.py#L381)

| Module | Compile s | Replay s | Audit s | Stored declarations | Theorems | Controls | `.olean` SHA-256 (prefix) |
|---|---:|---:|---:|---:|---:|---:|---|
| `DirectArrow_W12_AllDiscToForms_RemainingPairs` | 36.568 | 7.531 | 7.0 | 659 | 550 | 1 | `0226d360d38a6feb` |
| `Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow` | 34.815 | 8.162 | 7.196 | 723 | 632 | 3 | `1f0e7b4173c75b0f` |
| `Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc` | 5.785 | 4.192 | 6.131 | 63 | 61 | 3 | `d6687904194644b4` |
| `DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional` | 28.357 | 6.379 | 6.859 | 447 | 370 | 1 | `39a8ee18f5ef782b` |
| `DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1` | 29.417 | 10.79 | 7.356 | 510 | 429 | 3 | `522248b4c4063c52` |
| `Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation` (#91) | 8.931 | 4.674 | 6.602 | 150 | 127 | 4 | `3bed0a5ee857c5ba` |
| `Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian` (#93) | 56.283 | 12.078 | 5.122 | 498 | 415 | 6 | `86371d649ac6f62b` |
| `Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78` (#94) | 163.81 | 52.373 | 6.151 | 781 | 683 | 8 | `2ebfc05269797141` |
| **`Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode` (#95)** | **68.095** | **24.488** | **5.803** | **934** | **700** | **8** | `d57a1ebbc14c2b62` |
| **`Wave17_M95_Consumer`** | **11.41** | **4.163** | **5.742** | **237** | **235** | **8** | `00669063731b44c0` |

All ten objects are byte-identical to the fresh rebuild of §5. The eight prerequisite objects equal the digests certified by Audit #31.

## 5. Gate B — independent clean-room rebuild

The script rebuilds everything inside `tempfile.TemporaryDirectory()`. It unpacks the archive files from the TAR bytes and takes the local modules from the pinned blobs. It links only the eight official packages (Mathlib and its dependencies) from the toolchain cache; nothing local or archive-derived comes from the cache. [Fresh stage](../checks/opus55_gateb_audit32_m95_check.py#L494) · [Official packages](../checks/opus55_gateb_audit32_m95_check.py#L246)

- **Warning control.** A one-line file with an unused variable compiles with exit 0 and one warning plainly, and with exit 1 and one error under `-DwarningAsError=true`. The strict flag is therefore effective.
- **Archives.** The eight archive files compile plainly with exit 0, each emitting exactly its one `sorry` warning.
- **Local modules.** The eight local prerequisites, Module #95 and the consumer compile with `-DwarningAsError=true`: exit 0, 0 warnings and 0 errors each. Each object then replays with `leanchecker -v`, exit 0.
- **Objects.** All 16 prerequisite objects equal the Audit #31 digests. Module #95 (52.924 s compile, 24.501 s replay) and the consumer (11.58 s, 3.93 s) give `d57a1ebb…` and `00669063…`, equal to the toolkit run and to the author report. The wall time was 438.968 s, with 3 parallel compiles of 4 threads each.
- **Attempt 1.** The first attempt (receipt `fresh_attempt_1.json`, kept) stopped at the archive step. The driver expected the quoted form `'sorry'`, but Lean `4.34.1` prints the warning as ``declaration uses `sorry` `` with backticks. This was a driver bug, not a module failure. Attempt 2 accepts both forms and is the receipt used here.

## 6. Gate B — independent kernel walker

The walker is a Lean program embedded in the script and written for this audit. It runs on the fresh objects and checks 23 conditions; an empty problem list is a pass. [Walker source](../checks/opus55_gateb_audit32_m95_check.py#L1529) · [Closure A edges](../checks/opus55_gateb_audit32_m95_check.py#L1564) · [Closure B edges](../checks/opus55_gateb_audit32_m95_check.py#L1567) · [The 23 conditions](../checks/opus55_gateb_audit32_m95_check.py#L675)

1. **Ownership.** The owned constants are read from the kernel map and must equal the module's header table, which must be self-consistent. #95 has 934 and the consumer 237, as the author reported.
2. **Closures.** Closure A follows exactly `ConstantInfo.getUsedConstantsAsSet`, as the brief requires. Closure B is a superset: it also follows constructors, recursor rules and inductive families. Both are computed to a fixed point and must resolve every name. Both have 64,386 constants for #95 and 64,635 for the consumer.
3. **Axioms.** The axiom union of each closure, and of the closure of the safe roots, must lie in {`propext`, `Classical.choice`, `Quot.sound`}. A fixed-point pass computes every stored declaration's own axiom set, which must also lie there and must agree with `Lean.collectAxioms` declaration by declaration. The fixed point took 11 passes, and there were 0 disagreements. The #95 distribution is: all three axioms 684, `propext`+`Quot.sound` 128, `propext` 104, none 17, `Quot.sound` 1.
4. **Forbidden names.** There must be no `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat` or `Lean.trustCompiler` in either closure. There must be no archive `.statement` constant, no constant whose last component is `statement`, and no `native_decide` auxiliary name.
5. **Flags.** No owned constant may be an axiom, `opaque`, `unsafe`, `@[implemented_by]`, `@[extern]` or a native auxiliary.
6. **Partial twins.** #95 stores five compiler-generated `_unsafe_rec` definitions with partial safety: `Arch.iteratedMass`, `Arch.power`, `Arch.purePower`, `E1.factors` and `Arch.RealForm.power`. None has a referrer. The closure of the 929 safe roots has 64,381 constants with the standard axioms and contains no non-safe constant.
7. **Archive namespaces.** #95 owns one constant in an archive namespace, `BogomolovMiyaokaYau.Arithmetic.SmoothCurve.jacobianWith.eq_1`. It is the equation lemma that Lean generates when an archive definition is unfolded. The walker checks that the name is generated, that its base is an archive definition, and that `forallTelescope` with `isDefEq lhs rhs` proves it by unfolding. It is harmless.
8. **Positive controls.** The archive placeholders `AbcInequalityRationals.statement` … `SzpiroConjectureSharp.statement` of all eight imported archives must reach `sorryAx` in closures A and B and in `collectAxioms`, and must lie outside the module's closure. The result is 8/8 for both targets.
9. **Arrow scan.** Every stored theorem's type is compared with 744 patterns built from the eight archive `Statement`s: $S$, $\lnot S$, $S\to T$, $S\to T\to U$ and $S\wedge T\to U$ with distinct names. The comparison is syntactic first, then `isDefEq` under `tryCatchRuntimeEx`. There were 520,800 comparisons for #95 and 174,840 for the consumer, with 0 hits and 0 undecided.
10. **Type mentions.** 35 #95 declarations mention archive constants in their stored types. 25 mention `InLogLattice`. The other 10 are node declarations, which mention `NodeRing` (6), `IsDualising` (4), `IsThick` (4), `Node` (4), `IsNode`, `nodeSum` and `PlaneRing` (1 each), together with archive-generated `_proof_1` constants. These are the literal bindings examined in §9.

### 6.1 Consumer restatements and coverage

In consumer mode the walker matches each consumer theorem's type against the reference module's theorems. It finds 219 restatements of 218 distinct #95 theorems: 216 are alpha-equivalent and 3 are reducible-definitionally equal (`Frame.check_full_good_minor`, `Frame.check_tail_determinant` and `Frame.check_tail_valuation_bound`, stated in unfolded form). `Arch.arbitrary_measure_counterexample` is restated twice: by `check_arbitrary_measure_counterexample` and by the boundary theorem `unrestricted_product_fails`. [Coverage classifier](../checks/opus55_gateb_audit32_m95_check.py#L740)

#95 has 263 kernel-public theorem constants. The source census has 218 public `theorem` declarations, and the consumer restates exactly those 218. The other 45 = 20 Prop structure fields + 23 generated lemmas (`mk.inj`, `mk.injEq`, `mk.sizeOf_spec`, `eq_def`, `congr_simp`) + 2 instances (`Arch.power_sfinite` and an anonymous local `CharZero` instance on Laurent series). The consumer's 232 public theorems are the 218 restatements plus the 14 boundary theorems. All of the author's figures (934/700/64,386; 237/235/64,635; 218 + 14) agree.

## 7. Positive and negative controls of the walker

The same embedded walker ran on six modules written by the auditor. The clean module must pass, and every violation planted in a bad module must be detected. [Control modules](../checks/opus55_gateb_audit32_m95_check.py#L800) · [Controls stage](../checks/opus55_gateb_audit32_m95_check.py#L836)

| Control | Planted | Detected |
|---|---|---|
| `GateB32CtlClean` | nothing | no problem |
| `GateB32CtlSorry` | a `sorry` proof | `sorryAx` forbidden and nonstandard in every closure; declaration axioms |
| `GateB32CtlAxiom` | a custom `axiom` and its use | nonstandard axiom in every closure; flagged `axiom`; declaration axioms |
| `GateB32CtlNative` | `by native_decide`; `Lean.ofReduceBool` | auxiliary axiom `gateb32_bad_native._native.native_decide.ax_1_1`; `Lean.ofReduceBool` and `Lean.trustCompiler` forbidden; native name; flagged |
| `GateB32CtlStatement` | archive `.statement` use, an arrow `LangSilvermanConjecture.Statement → BogomolovMiyaokaYau.Statement`, a declaration in an archive namespace | archive statement; statement-named; arrow hits; archive-namespace; failed placeholder controls; `sorryAx` |
| `GateB32CtlCompiler` | `@[implemented_by]`, `partial`, `unsafe` | all three flagged |

Two behaviours of Lean `4.34.1` matter for any audit that relies on name lists:

- `native_decide` no longer puts `Lean.ofReduceBool` into the closure. It adds a dedicated auxiliary axiom `<theorem>._native.native_decide.ax_1_1`. The axiom-union test and the native-name scan both catch it.
- `Lean.ofReduceBool` is deprecated ("in-kernel native reduction is deprecated"), and `Lean.ofReduceBool _ _ rfl` no longer elaborates, because the opaque `Lean.reduceBool` does not unfold. The control therefore plants it through a hypothesis. Its closure then also contains `Lean.trustCompiler`.

The first two control runs exposed these behaviours, and their receipts are kept: `controls_attempt1_native_expectation.json` and `controls_attempt2_ofreducebool_rfl.json`.

## 8. Auditor consumer `GateB32FreshM95`

This consumer was written for this audit and is embedded in the script; its source SHA-256 is `53bb3f6bb755ea6b12a6b3825f0ec71901ab215d40f65adc5a15bd7d724b0344`. It imports #95, the author consumer and `Lean`. It compiled with `-DwarningAsError=true` against the fresh objects in 5.998 s, with exit 0, 0 warnings and 0 errors. Its object `4386177136ed6b06cf84c836bc466ea378f935d87818e1638b1379c58f0f650e` replays with `leanchecker -v` (3.885 s, exit 0). [Embedded source](../checks/opus55_gateb_audit32_m95_check.py#L1919)

- **30 literal-type gates.** Each gate prints `GATEB32-LITERAL-OK`. It succeeds only if the stored type of a #95 theorem equals the auditor's handwritten statement up to binder names, or failing that up to reducible-and-instance unfolding; the level reached is printed. All 30 match syntactically: 7 identical and 23 identical up to binder names, so none needs the fallback. The gated theorems are: `ordinary_le_logarithmic`, `canonicalValueMap_surjective`, `tame_equality`, `uniformizer_sandwich`, `archive_wedge`, `top_wedge_one_bit`, `Frame.determinant`, `Frame.ramp`, `Frame.defect_ramp`, `tensor_one_archive`, `sharp_divisor`, `power_scalar_exact`, `one_cost`, `power_cost`, `sharp_profile`, `exact_defect_ramp`, `stabilization_is_least`, `fivefold_integral_cut`, `sixfold_all_valuations`, `stabilized_exact`, `Arch.tensorization`, `iterated_tensorization`, `real_bounds`, `real_power_eq`, `arbitrary_measure_counterexample`, `Node.split_derivation`, `split_length`, `dualising_cokernel_length`, `nodeSum_single` and `four_lattice_exact`. [Gate on `stabilization_is_least`](../checks/opus55_gateb_audit32_m95_check.py#L2128)
- **5 rejections** (`GATEB32-LITERAL-REJECT-OK`) show that the gate is not vacuous. It refuses each of these altered statements:
  - stabilization at 5 instead of 6;
  - the cut `15*k` instead of `16*k`;
  - `tensorization` without `[SFinite S.μ]`;
  - `nodeSum_single` without the uniqueness hypothesis `one`;
  - `real_bounds` without the factor $2^{\max(1-q,0)}$. [Rejections](../checks/opus55_gateb_audit32_m95_check.py#L2321)
- **Stored-proof scans.** 20 scans (`GATEB32-NO-STORED-PROOF-OK`) use `isDefEq` under `tryCatchRuntimeEx`. They find no stored declaration whose type is any archive `Statement` or its negation: 16 scans over all 934 declarations of #95, and 4 over all 237 of the consumer for `LangSilvermanConjecture` and `BogomolovMiyaokaYau`. Two positive scans (`GATEB32-STORED-PROOF-FOUND-OK`) find `stabilization_is_least` and `arbitrary_measure_counterexample` by type, so the scanner can see what it is looking for. [Scans](../checks/opus55_gateb_audit32_m95_check.py#L2296)
- **Definitional checks (`rfl`).** These confirm the following definitions:
  - `Gamma`, `logarithmic`, `ordinary`, `Frame.jacobian`, `tensorLattice` and `fixedFieldCost`;
  - `dyadicTest (n+2)` and `dyadicTest 0 = False`, `costSet` and `defect`;
  - `curve = ⟨0,0,0,-1,0⟩`, `Arch.mass`, `Arch.J` and `(prod S T).μ = S.μ.prod T.μ`;
  - `Node.Ring = NodeRing` and `Node.relation`, together with `jacobianWith`.
- **Threshold examples.** These are kernel-checked on both sides of each cut $(d,m,k)$: $(2,4,5)$, $(3,16,27)$, $(4,8,17)$, $(5,16,41)$, $(6,1,3)$ and $(9,2,9)$. Each $k-1$ is rejected. [Fivefold cut at degree 16](../checks/opus55_gateb_audit32_m95_check.py#L2174)
- **Tensor degree one alone.** The new example `dyadicTest 5 1 3 ∧ ¬dyadicTest 5 1 2 ∧ dyadicTest 7 1 4 ∧ ¬dyadicTest 7 1 3` shows that tensor degree one sees only the integral cost; see §9.2. [Degree-one example](../checks/opus55_gateb_audit32_m95_check.py#L2183)
- **Further cost checks.** These cover:
  - $\mathrm{cost}(5)=41/16>5/2$ with $\mathrm{defect}(5)\ne0$;
  - $\mathrm{cost}(d)=d/2$ for $d\ge6$;
  - the sixfold place, which accepts $8\Omega_6$ and rejects $4\Omega_6$.
- **Non-vacuity at $\mathbb Z_2$.** A dualising derivation on $uv=2^3$ has cokernel length 3, and `Coker (2^3)` has length 3.
- **A concrete real form.** Neither #95 nor its consumer constructs any `RealForm`. The auditor's `gateb32RealForm` builds one on `atomSystem (Measure.dirac 0)`, using complex conjugation, the identity base map and `MeasurePreserving.id`, and applies `real_bounds` to it. The hypotheses of the real bound are therefore satisfiable. [Real form](../checks/opus55_gateb_audit32_m95_check.py#L2349)

## 9. Specification audit

### 9.1 Block 1 — value groups and the DVR top-wedge 1-bit: PASS + QUALIFY

**What is proved.** Fix a field extension $F/K$ and a valuation subring $W\subseteq F$ of arbitrary rank. Write `ordinary` $M_W$ for the $W$-span of $dx$, $x\in W$, and `logarithmic` $\Lambda_W$ for the $W$-span of $d\log u$, $u\in F^\times$. [Definitions](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L24-L27)

- **Canonical surjection.** `canonicalValueMap_surjective` gives a canonical surjection $W\otimes_{\mathbb Z}(\Gamma_W/\Gamma_K)\twoheadrightarrow\Lambda_W/M_W$. Here `RelativeGamma` is $F^\times$ modulo $W^\times$ and the image of $K^\times$, and `relativeEquiv` identifies it with the quotient of the value group by the base value group. [Surjection](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L220-L221) · [Relative group](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L102)
- **Tame equality.** `tame_equality` gives $\Lambda_W=M_W$ when every relative class is killed by an integer invertible in $W$. `prime_to_residue_equality` is the prime-to-residue-characteristic case. [Tame equality](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L140-L142) · [Prime-to-residue](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L609-L611)
- **DVR case.** For a DVR with uniformizer $\pi$:
  - `dvr_generators` gives $\Lambda_W=M_W+W\,d\log\pi$;
  - `uniformizer_sandwich` gives $\pi\Lambda_W\subseteq M_W\subseteq\Lambda_W$;
  - `log_residue_dimension` bounds the quotient by dimension one over the residue field. [Generators](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L250-L252) · [Sandwich](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L269-L270)
- **Literal archive binding.** `archive_wedge` states `InLogLattice W 1 z ↔ z ∈ image (wedgeMap W d) (logarithmic W)` in every degree $d$, against the archive definition. [Archive identification](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L472-L473) · [Archive `InLogLattice`](../../statements_only/statements_only/LangSilvermanConjecture.lean#L53-L58)
- **The 1-bit.** `dvr_wedge_killed` gives $\pi z\in N_d$ for every archive-lattice $z$. `top_wedge_one_bit` gives $\mathrm{length}_W(L_d/N_d)\le1$ in the top degree $d=\dim_F\Omega^1_{F/K}$. [Killed](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L491-L493) · [Top wedge](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L564-L567)

**Qualifications.**

1. The 1-bit needs a DVR, `FiniteDimensional F Ω[F⁄K]` and the top degree. Astra's List A #4 says so, and B380 already records that intermediate degrees can be larger.
2. The bound is an upper bound only. No stored theorem exhibits a top-wedge quotient of length exactly one. The consumer's boundary theorem `length_one_realized` proves only $\mathrm{length}_{\mathbb Z_2}(\mathbb Z_2/\mathfrak m)=1$. [Boundary theorem](Wave17_M95_Consumer.lean#L1581-L1584)
3. `four_lattice_exact` is the exact sequence $0\to L/M\to E/M\to E/L\to0$ for arbitrary nested submodules. It is correct and generic, and nothing in it is specific to lattices. [Sequence](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L336-L339)
4. `base_uniformizer_equality` and `component_comparison` assume $\pi\in K$. Then $d\log\pi=0$ in $\Omega_{F/K}$, and the conclusions are immediate. [Comparison](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L2217-L2223)

### 9.2 Block 2 — moving frame and sharp $d_0(E_1)=6$: PASS + QUALIFY

**Moving frame.** These results are proved:

- the frame determinant $3a_3^2-2a_1a_2a_3+a_1^2a_4$, and its congruence to $-a_3^2$ modulo the maximal ideal at the dyadic centre;
- the ordered-group loss bound $2\sigma+2t-\sum\tau_i\le(4-n)t\le0$ for $n\ge4$, `stabilization_loss`;
- the ramp $\delta_d\le(6-d)\delta_2/4$, `defect_ramp`. [Determinant](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L684-L685) · [Congruence](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L698-L700) · [Loss](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L753-L756) · [Ramp](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L770-L772)

SymPy confirms the determinant, the congruence and both branches of the ramp for $d=2,\dots,6$.

**The objects.** `Factors ι` is a characteristic-zero $\mathbb Q_2$-field with points $(x_i,y_i)$ on $E_1:y^2=x^3-x$ and the invariant derivations $D_j$. `powerFactors n` is the subfield generated by those points of an iterated Laurent construction, the generated function field of $E_1^{2+n}$; `power_generation` proves that it is generated. $\Omega_d$ is the wedge of the invariant differentials $(2y_i)^{-1}dx_i$. [Factors](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L5005-L5016) · [Power field](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L5196-L5199)

The cost uses these definitions:

- `tensorLattice V D m` is the $V$-span of products of $m$ log-Jacobian determinants. `tensor_one_archive` proves that its degree-one case is the literal archive `InLogLattice V 1 (a • ω)`. [Tensor lattice](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L1898-L1899) · [Degree one](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L1934-L1936)
- For $d=n+2$, `dyadicTest d m k` holds if $2^k$ lies in the degree-$m$ tensor lattice for **every** valuation subring $V$ of `P.K` with $v(2)<1$, of any rank, with no compatibility condition with the base. [Test](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L7411-L7418)
- For $d=1$, `dyadicTest 1 m k` is Module #93's native `logTest` on Module #94's curve, with the 2-adic absolute value.
- `fixedFieldCost d` is $\inf\{k/m: m>0,\ \texttt{dyadicTest}\ d\ m\ k\}$, and `defect d` is the cost minus $d/2$. [Cost and defect](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L7438-L7457)

**The theorems.** These are proved unconditionally:

- `power_scalar_exact` shows that `dyadicTest (n+2) m k` holds if and only if $N(d)\,m\le16k$, with $N(d)=8d+\max(6-d,0)$. [Exact test](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L7420-L7421)
- `one_cost` and `power_cost` give the costs. [Costs](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L7451-L7455)
- `sharp_profile` gives the six defects. [Profile](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L7459-L7461)
- `stabilization_is_least` gives `IsLeast {a | ∀ d, a ≤ d → 1 ≤ d → defect d = 0} 6`. [Least dimension](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L7477)

| $d$ | 1 | 2 | 3 | 4 | 5 | 6 | $d\ge6$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $N(d)$ | (7 over 8) | 20 | 27 | 34 | 41 | 48 | $8d$ |
| Cost | $7/8$ | $5/4$ | $27/16$ | $17/8$ | $41/16$ | $3$ | $d/2$ |
| Defect | $3/8$ | $1/4$ | $3/16$ | $1/8$ | $1/16$ | $0$ | $0$ |
| Least $k$ at tensor degree 1 | 1 | 2 | 2 | 3 | 3 | 3 | $\lceil d/2\rceil$ |

**Thresholds.** At degree 16 the fivefold accepts $2^{41}$ and rejects $2^{40}$, and at degree 2 it rejects $2^5$. These are the consumer's `fivefold_scalar_cut` and the auditor's examples. The sixfold accepts $8\Omega_6$ at every dyadic $V$ (`sixfold_all_valuations`), in the literal archive predicate. At the sharp place of `stabilized_exact`, $a\Omega_6$ passes exactly when $v(a)^2\le v(2)^6$, so $4\Omega_6$ is rejected; this is the consumer's `actual_sixfold_cut`. [Sixfold, all valuations](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L6611-L6615) · [Sharp place](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L6885-L6890) · [Boundary cuts](Wave17_M95_Consumer.lean#L2125-L2126)

**List A #2 (`InLogLattice` versus `finLogNorm`): confirmed and sharpened.**

1. The archive `InLogLattice O c ω` has no tensor-power argument: the `1` in `InLogLattice V 1 (a • ω)` is the archive's scalar $c$. Only the degree-one test is literal.
2. The fractional costs come from the module's own tensor degrees $m\ge2$. At $m=1$ the literal test sees only the integral cost $\lceil N/16\rceil$: 2, 2, 3, 3, 3 for $d=2,\dots,6$, and $\lceil d/2\rceil$ beyond. This is the last table row. `fivefold_integral_cut` makes it explicit for the fivefold, $41\le16k$, so $k\ge3$; it cannot separate $2^{41}$ from $2^{40}$. [Degree-one cut](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L7340-L7344)
3. With degree one alone the defect would be $1/2$ in every odd dimension, and there would be no stabilization. The auditor's kernel example at $d=7$ needs $2^4>2^{7/2}$, and SymPy checks $d\le12$. So $d_0(E_1)=6$ is a statement about the tensor-power cost.
4. The archive `finLogNorm` obtains fractional values in a different way. It takes an infimum over number-field extensions $L'/L$ with places $w'$ above $w$, then a supremum over valuation subrings $O$ that are compatible with $w'$ and satisfy a bounded-denominator condition, of `sInf` of `normalizedLogAbs`. [Archive `finLogNorm`](../../statements_only/statements_only/LangSilvermanConjecture.lean#L75-L84)
5. #95 works over $\mathbb Q_2$ rather than a number field, uses tensor powers instead of field extensions, and stores no theorem that relates `fixedFieldCost` or `defect` to `finLogNorm`. Astra's wording, "identifying that global infimum remains open here", is accurate.
6. One robustness point favours the module. The rejecting place of `sharp_divisor` and `stabilized_exact` extends $\mathbb Z_2$: $c\in V$ if and only if $\|c\|\le1$ for $c\in\mathbb Q_2$. The cover holds at every $V$. The costs are therefore unchanged if the quantifier is restricted to valuation subrings that extend $\mathbb Z_2$. [Sharp divisor](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L7371-L7375)

**List A #3 (chart hypotheses versus unconditional $E_1$): confirmed.**

`dyadic_stabilization` takes a full set of hypotheses:

- a field map;
- a `ProductChart` and a `RawModel`;
- residue characteristic 2 and $n\ge4$;
- integral coefficients with $\bar a_1=0$ and $\bar a_3\ne0$, a supersingular good chart;
- compatible derivations, the frame and the scalar bound. [Chart theorem](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L6276-L6288)

For $E_1$, `stabilized_power` discharges all of them internally. `finite_flex` supplies a finite extension containing $u^2=2$, $3r^4-6r^2-1=0$ and $b^2=r^3-r$, and `prolong_ring`, `good_chart` and `good_integral` supply the rest. [Unconditional $E_1$ power](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L6555-L6560) · [Finite flex](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L6379-L6381) · [Good chart](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L6529-L6539)

`stabilization_is_least` has no hypotheses at all, and its closure contains only the three standard axioms. The least dimension of $E_1$ is therefore unconditional. A universal theorem over all elliptic curves is not in #95: B381's $d_0=1,4,6$ for $p\ge5,3,2$ stays `[derived]` beyond this $E_1$ instance.

**Further qualifications.**

- `sharp_values` is conditional arithmetic. It applies to any $\alpha$ that satisfies hypothesised bounds, and the unconditional profile is `sharp_profile`. [Conditional arithmetic](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L782-L786)
- The $d=1$ entry comes from Module #93's native `logTest`, which uses ℕ scalars as qualified in Audit #31. It is not the archive predicate.

### 9.3 Block 3 — archimedean masses: PASS + QUALIFY

**What is proved.** A `System` carries:

- a measure $\mu$;
- a complex space $V$ of measurable sections;
- an evaluation $\mathrm{ev}$.

The mass is $\mathrm{mass}_q(v)=\int^-\lVert s_x(v)\rVert^q\,d\mu$, a lower integral that may be infinite, and $J_q=\inf\{\mathrm{mass}_q(v):\mathrm{ev}\,v=1\}$. [System, mass, J](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L992-L1008)

- **Tensorization.** `tensorization` gives $J(\texttt{power}\ S\ n)=J_q^{\,n+1}$ for $q>0$ under `[SFinite S.μ]`, on the algebraic tensor power. This is $J_{q,d}=J_q^d$ with $d=n+1$. The consumer's `truly_mixed` exhibits a tensor that is not pure. [Tensorization](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L1123-L1124)
- **Iterated integrals.** `iterated_tensorization` gives the same law for **every** measure when the product mass is computed by iterated one-coordinate lower integrals. `iterated_eq_product` identifies those with the product-measure integral under s-finiteness. [Iterated law](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L2607-L2608)
- **Real forms.** A `RealForm` consists of a conjugation of $V$ compatible with $\mathrm{ev}$ and with the sections through a measure-preserving base map. For it, `real_bounds` gives $J\le J_{\mathbb R}\le2^{\max(1-q,0)}J$. `real_power_bounds` applies the factor once to the whole power, and `real_power_eq` gives equality for $q\ge1$. [Real form](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L1152-L1158) · [Real bounds](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L1225-L1226) · [Real powers](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L1246-L1253)
- **Exact arithmetic.** SymPy confirms $2^{-q}\cdot2\cdot2^{\max(q-1,0)}=2^{\max(1-q,0)}$, and the constant $2^{1-2/m}$ at $q=2/m$.

**The counterexample is a real theorem.** `arbitrary_measure_counterexample` states $\exists\mu,\ J(\texttt{power}(\texttt{atomSystem}\ \mu)\ 1)\ne J(\texttt{atomSystem}\ \mu)^2$ at $q=1$, $d=2$. [Counterexample](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L1620-L1623) · [Ingredients](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L1549-L1591)

1. **A non-Borel set $s\subseteq\mathbb R$.** It exists by cardinality, since there are at most continuum-many Borel sets. The argument is classical, uses only the standard axioms and is not vacuous.
2. **The measures.** $\mu=\mathrm{count}+\mathrm{count}|_s$ has $\mu\{x\}=2$ on $s$ and $1$ off it, and $\nu=2\mu$. Neither is s-finite: an s-finite measure has at most countably many atoms of positive mass. The example therefore lies outside the hypothesis of `tensorization`, as it must.
3. **The kernel.** `bad_kernel` shows that $x\mapsto\mu.\mathrm{map}(\mathrm{Prod.mk}\,x)$ is not even AE-measurable. Evaluated on the diagonal it is $x\mapsto\mu\{x\}$, whose fibre over 2 is $s$, and $\mathrm{count}\le\mu$ turns a.e. equality into equality everywhere. The non-measurability is genuine.
4. **The fallback.** Mathlib defines $\mu.\mathrm{prod}\,\nu=\mathrm{bind}\,\mu\,(x\mapsto\mathrm{map}(\mathrm{Prod.mk}\,x)\,\nu)$ (`Mathlib/MeasureTheory/Measure/Prod.lean`, L169–L172). For a non-AE-measurable map and a nonzero measure, `Measure.map` returns `dirac Classical.ofNonempty` (`Measure/Map.lean`, L99–L106 and `map_of_not_aemeasurable_of_ne_zero` at L125). `join_dirac` (`GiryMonad.lean` L155) then gives `prod_fallback`: $\mu.\mathrm{prod}\,\mu=\texttt{Classical.ofNonempty}=\nu.\mathrm{prod}\,\nu$.
5. **The contradiction.** `atom_J` gives $J(\texttt{atomSystem}\ \mu)=\mu\{0\}\in\{1,2\}$. The two product masses agree, so the law would force $\mu\{0\}^2=(2\mu\{0\})^2$.

**It is a formalization artifact, not a mathematical obstruction.** On `atomSystem` every section vanishes off the origin. Hence for **any** measure $\rho$ on $\mathbb R^2$ that is multiplicative on measurable rectangles,
$$J=\rho\{(0,0)\}=\mu\{0\}^2=J(\texttt{atomSystem}\ \mu)^2 .$$
The failure exists only because Mathlib's total `Measure.prod` assigns the same arbitrary measure to $\mu\otimes\mu$ and $(2\mu)\otimes(2\mu)$. It is not degenerate in the sense of a trivial $J$: both $J$ values are finite and positive, and the module's definitions behave as intended. `iterated_tensorization` confirms the point positively, because the law holds for every measure once the product mass is defined by iterated integrals.

The author's wording is transparent: "Mathlib gives the same product in both cases", "the unrestricted Mathlib product-measure identity". Downstream text should keep the word *Mathlib* and should not cite the theorem as a limitation of product measures.

**Further qualification.** No concrete `RealForm` is constructed in #95 or the consumer. The auditor's `gateb32RealForm` shows that the hypotheses can be met. The consumer's `asymmetric_real_fails` shows that without compatibility the real infimum (1) can exceed the complex one (0). [Boundary controls](Wave17_M95_Consumer.lean#L1541-L1549)

### 9.4 Block 4 — split nodes and lattices: PASS + QUALIFY

**What is proved.** Let $R=A[u,v]/(uv-a)$ be `Node.Ring a`, which is definitionally the archive `NodeRing a`.

- **Literal `IsDualising`.** `split_derivation` gives a derivation $\delta$ with the literal archive `IsDualising δ`, $\delta u=u$, $\delta v=-v$, and range of $\Omega_{R/A}\to R$ equal to $(u,v)$. The archive's `IsDualising` asks for some presentation whose `jacobianWith` determinant, with the test polynomial in the first row, equals $\delta$. With relation $XY-a$ this gives $\delta(p)=X\partial_0p-Y\partial_1p$, and SymPy confirms the row order. [Split derivation](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L1361-L1364) · [Archive `jacobianWith`, `IsDualising`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L105-L109)
- **Cokernel length.** `cokerEquiv` identifies the cokernel with $A/(a)$. `split_length` gives length $m$ for $a=\pi^m$ over a DVR, over both $R$ and $A$. `closed_stalk_length` gives the same length $m$ at the closed origin. [Length](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L1444-L1445) · [Closed stalk](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L2189-L2194)
- **Existential form.** `dualising_cokernel_length` is existential in $\delta$. This is harmless, because $\delta$ is pinned by $\delta u=u$ and $\delta v=-v$: a derivation of a quotient of $A[X,Y]$ is determined by its values on $X$ and $Y$. [Dualising length](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L1521-L1525)
- **Archive nodes.** `isNode_at_origin`, `geometric_node` and `dvr_geometric_node` produce an archive `Node` of thickness $m$ on the split model. `nodeSum_summand` reads its weight $m\log N\mathfrak p$; its second conjunct follows from the first by rewriting. [Geometric node](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L1487-L1490) · [Summand](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L1531-L1535)

**List A #5: confirmed.** `nodeSum_single` evaluates the archive `nodeSum` as $m\log N\mathfrak p$ under these hypotheses:

- `one`: every `Node f P` equals the given one;
- `away`: there are no nodes over the other primes.

The proof is a three-line `finsum` evaluation. [Single-node total](../lean_direct/Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.lean#L5807-L5812) · [Archive `nodeSum`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L250-L251)

Three points sharpen List A #5:

1. The archive `Node` pairs a geometric point with a thickness, and `IsThick` is existential. Uniqueness of the thickness is part of the archive identity `NodeIdentities`, which is a proposition and is not proved anywhere. [Archive `Node`, `NodeIdentities`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L222-L234)
2. `geometric_node` proves existence only.
3. `nodeSum_single` is applied to no concrete model in #95 or the consumer. `one` and `away` are never discharged, so `nodeSum` of an actual model is not computed.

The relative slope assertion uses a component whose uniformizer comes from the base; see §9.1, item 4.

## 10. Author-report reconciliation

- **Counts.** The author's 934/700/64,386 for #95 and 237/235/64,635 for the consumer agree with the toolkit and with the independent walker. Both objects are byte-identical to the author's (`d57a1ebb…`, `00669063…`). The author's timings (52.075 s and 11.484 s compile) agree with the fresh strict compile to within 2%.
- **Coverage.** "Restates all 218 named public theorems" holds at the source level. The kernel has 263 public theorem constants, and the 45 extra ones are explained in §6.1.
- **Anchors.** The report has 57 relative links, 51 of them with line anchors. 49 land on Lean declarations; one lands on a Python `def` in the toolkit (L537, `audit_source`). One lands on a blank line: `STRENGTH_LEDGER.md#L13`, between the anchor heading (L12) and the anchor table (L14). That last one is a minor nit. [Spec stage](../checks/opus55_gateb_audit32_m95_check.py#L1162)
- **Lists.** List B's seven items and List A's five items are accurate descriptions of the stored theorems. §9 adds the sharpenings: List A #2 points 1–6, List A #5 points 1–3, and the Mathlib reading of List A #1.
- **Protocol witnesses.** #93–#95 carry none of the protocol-named witnesses `exists_nontrivial_satisfier` and `exists_counterexample_without_key_hyp`; 14 of the 95 modules have them. Substantive non-vacuity witnesses exist instead:
  - `fivefold_scalar_cut` and `actual_sixfold_cut`;
  - `node_three` and `unrestricted_product_fails`;
  - `asymmetric_real_fails`;
  - the auditor's real form.

## 11. Gate C

**Zero conjectural anchors.** No closure contains an archive `.statement` or any constant named `statement`. No stored type matches any of the 744 arrow patterns between archive statements. No stored declaration has an archive `Statement` or its negation as its type. The axiom union is the standard three. No result of #95 is an arrow to or from ABC, Axiom D, ERH, Artin, Dedekind or the geometric anchors, so no anchor moves. [Anchors](../../STRENGTH_LEDGER.md#L14-L21)

**The author's Gate C table is accurate, with this report's qualifications.**

- Kähler and logarithmic lattices: ZFC ⇒ relative value-group surjection; vertical DVR ⇒ top quotient length $\le1$.
- Elliptic powers: ZFC ⇒ $d_0(E_1)=6$ for the module's fixed-field tensor cost on the generated dyadic field. Compatible dyadic supersingular good charts ⇒ the six-dimensional upper bound.
- Tensor masses: s-finiteness ⇒ $J_{q,d}=J_q^d$; compatible real form ⇒ the uniform factor. The universal identity for Mathlib's `Measure.prod` is refuted.
- Dualising line: split node of thickness $m$ over a DVR ⇒ cokernel length $m$.

**Ledger.** At HEAD the ledger differs from the pin. The v21 pass rewrote rows L29, L32, L33 and L35 and added a v21 section. The anchor table (L14–L21) is unchanged, and so are the line positions of the rows cited here. `OBL-GEOM` states, at the pin and at HEAD, "the top log/Kähler quotient at a vertical DVR has length at most one" and "elliptic stabilization is sharp at six". [OBL-GEOM](../../STRENGTH_LEDGER.md#L35)

- #95 now gives `[lean-direct]` evidence for the first statement, within §9.1's scope.
- For the second, #95 certifies the $E_1$ witness within §9.2's scope.
- The universal-curve statement of B381 and its $p=3$ and $p\ge5$ values remain `[derived]`.
- In `OBL-Z1-LATTICE`, #95 adds the sharp dyadic power costs of $E_1$. [OBL-Z1-LATTICE](../../STRENGTH_LEDGER.md#L29)
- The ledger's v21 section records 94/95 with Audit #32 pending; with this audit it becomes 95/95. [v21 census](../../STRENGTH_LEDGER.md#L76)

## 12. List A — qualifications

1. **Costs are the module's** (`fixedFieldCost`, `defect`): tensor degrees $m\ge1$ over the generated field over $\mathbb Q_2$, at every dyadic $V$. They are not `finLogNorm`, and no comparison theorem is stored (§9.2, List A #2).
2. **Tensor degrees carry the stabilization.** Tensor degree one, the literal archive predicate, gives the integral costs $\lceil N/16\rceil$ and a defect of $1/2$ in every odd dimension.
3. **$d=1$ uses #93's `logTest`** (ℕ scalars) on #94's curve. Dimensions $d\ge2$ use the generated function field of $E_1^d$.
4. **The six-dimensional engine is conditional** on dyadic supersingular good charts. Only $E_1$ is unconditional (List A #3).
5. **`sharp_values` is conditional arithmetic.** `sharp_profile` carries the unconditional values.
6. **The product-measure counterexample concerns Mathlib's total `Measure.prod`.** It is not a statement about product measures (§9.3).
7. **No concrete `RealForm` in #95 or the consumer.** The auditor supplies one.
8. **`nodeSum_single`** assumes `one` and `away`, and neither is discharged for any model. Uniqueness of thickness is the unproved archive `NodeIdentities` (List A #5).
9. **Trivial or generic statements.** `four_lattice_exact` is generic, `component_comparison` and `base_uniformizer_equality` are immediate for $\pi\in K$, and the second conjunct of `nodeSum_summand` is a rewrite.
10. **The 1-bit is an upper bound.** The consumer's `length_one_realized` is a residue-field length, not an attained top-wedge quotient.
11. **`dualising_cokernel_length` is existential in $\delta$.** This is harmless: $\delta$ is pinned by its values on $u$ and $v$.
12. **Five partial `_unsafe_rec` twins.** They have no referrers and lie outside every theorem closure.
13. **One generated equation lemma in an archive namespace,** `jacobianWith.eq_1`. It is defeq-unfolding and harmless.
14. **Three consumer restatements are reducible-defeq,** not alpha-equivalent.
15. **No protocol-named witness theorems.** Substantive witnesses exist instead.
16. **Heartbeats.** One local `set_option maxHeartbeats 450000 in` (L3061) governs elaboration only, below the 1,600,000 cap; the kernel replay passed. The toolkit's audit command runs with `maxHeartbeats 0`, and the independent walker reproduced its results under 1,600,000.

## 13. List B — load-bearing verified results

1. **`canonicalValueMap_surjective`.** Canonical surjection $W\otimes_{\mathbb Z}(\Gamma_W/\Gamma_K)\twoheadrightarrow\Lambda_W/M_W$ at arbitrary rank.
2. **`archive_wedge` and `top_wedge_one_bit`.** The archive `InLogLattice W 1` equals the wedge image of $\Lambda_W$ in every degree, and the top-degree DVR quotient has length at most one.
3. **`power_scalar_exact`.** `dyadicTest (n+2) m k` ↔ $N(d)m\le16k$ for all $n,m,k$.
4. **`sharp_profile`, `power_cost` and `one_cost`.** The costs $7/8, 5/4, 27/16, 17/8, 41/16, 3, d/2$ and the defects $3/8,1/4,3/16,1/8,1/16,0$.
5. **`stabilization_is_least`.** $d_0(E_1)=6$, unconditionally, for the module's cost.
6. **`sixfold_all_valuations` and `stabilized_exact`.** In the literal archive predicate, $8\Omega_6$ passes at every dyadic $V$, and $a\Omega_6$ passes exactly when $v(a)^2\le v(2)^6$ at a place extending $\mathbb Z_2$.
7. **`dyadic_stabilization` and `stabilized_power`.** The chart theorem, and its unconditional $E_1$ instance.
8. **`tensorization` and `iterated_tensorization`.** $J_{q,d}=J_q^d$ under s-finiteness, and for every measure with iterated integrals.
9. **`real_bounds`, `real_power_bounds` and `real_power_eq`.** $J\le J_{\mathbb R}\le2^{\max(1-q,0)}J$, with the factor applied once per power and equality for $q\ge1$.
10. **`arbitrary_measure_counterexample`.** A sound theorem about Mathlib's `Measure.prod` on non-s-finite measures.
11. **`split_derivation`, `split_length`, `closed_stalk_length` and `dualising_cokernel_length`.** The literal `IsDualising` on $uv=\pi^m$, with cokernel length $m$ on the affine model and at the closed origin.

## 14. Corpus status

The pin tracks 95 modules. Audit #31 left 94/94 certified (#1–#94), and this audit adds #95. All objects of the #95 closure that were compiled here equal the Audit #31 digests, and #95 and its consumer pass every Gate-B check. The census is therefore **95/95 pinned modules** through Audit #32. That is **118,426 certified lines and 17,071 certified stored declarations**: Audit #31's 110,935 and 16,137 plus #95's 7,491 and 934. The separate consumer is outside the count, as before. The qualifications of earlier audits stand, and #95 adds the qualifications of §12.

## 15. Wiki delivery

The brief names `wiki/tools/publish_inbox.py` as the publisher. That file does not exist at the pin, at HEAD or anywhere in the repository history. The repository's publisher is `wiki/tools/submit_inbox.py`; its pinned SHA-256 is `997703b9745d72b294dc735fb2d5b9e4c2cb107f8f59d2248c352ef27e763c8b`, and the audit used it. The entry was first dry-run against `validate_wiki.py`'s `entry()` and `markdown()` checks. It was then submitted on standard input under agent slug `opus55-audit-32`. The entry is `wiki/inbox/20261212-062317_opus55-audit-32_m95-gateb_7add.md` (17,495 bytes, SHA-256 `b8097ec4b98232c1c819b14ca3b5df894aef1f3d37975b7bfcc165116fc2405d`). After submission, `uv run --offline --with sympy python3 -B wiki/tools/validate_wiki.py --math` exited 0 in 19 s. Its 13 attack checks passed, and it reported 26 pages, 41 Lean inventory rows, 0 broken internal links, 207 valid ledger/archive pairs and 3 pending entries, with the curator lock absent. The entry adds a pending inbox note. Wiki v21 (commit `0a754b3`) already records Module #95 as awaiting Audit #32. At HEAD `39e59bb3dd4b` the census 94/95 or the pending #32 appears in `wiki/INDEX.md` (L3, L184), `STATUS.md` (L5), `STRENGTH_LEDGER.md` (L76) and these pages under `wiki/pages`: `00-executive-synthesis.md` (L210), `01-executive-summary.md` (L3), `01-overview.md` (L3), `01-lean-forensics-catalog.md` (L196), `08-lean-inventory.md` (L3, L349, L353), `09-changelog.md` (L401), `09-open-problems-queue.md` (L5, L221), B423 of `10-verified-building-blocks.md` (L2232) and `12-stage-b-plan-review.md` (L341). Older current-tense text still says 94/94 in `00-executive-synthesis.md` (L7), `wiki/INDEX.md` (L29), `09-open-problems-queue.md` (L210), `10-verified-building-blocks.md` (L3, a link label) and `11-spec-tests-and-proof-attacks.md` (L454); the ledger's v20 paragraph (L72) is historical. After this audit the census is 95/95.

## 16. Receipts, privacy, H1 and repository state

| Receipt | SHA-256 |
|---|---|
| `custody_c1_before_lean.json` | `39973c777aa763c6336cb3dc08ccd6f6667b281aa03b9fd675958c8a88f285d9` |
| `custody_c2_before_write.json` | `25bb86d2db460f321e76363516aa53c6532e7716dab295319a94dd2a4ee8ba56` |
| `custody_c2r_repo_copy.json` | `b60ae5015d45958375fe45a5d226bfecfc2e88439f46cd3dbf5d7a4b00e5da58` |
| `custody_c3_before_publish.json` | `f5bac1300e6f6c1fb125f1c64e6fd21cae4eed64da83a42c8595e9148d382196` |
| `custody_c4_before_submit.json` | `d5dddac09de522f7ee23633cca0389a8ed80844c295cf4136907aa6ae6883b49` |
| `custody_c3r_default_run.json` | `38aa9e4c25ede48120378ead1210a8b861b2c44023b7d50d3cafbd808d05dc99` |
| `toolkit_verify_all.json` | `f0df744f790ae01426035673716e629049ef03cbb3c8c8a5ef856f0a131b35a2` |
| `toolkit_meta.json` | `4767e9e983cbfb7093d5b052fdd9a247e4281574487981d396626e3e362ea04b` |
| `fresh_attempt_2.json` | `540d2e18c7a91941e57a01c8621d3ea373c34071db38589eb338d16c24dd3024` |
| `walker_Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode.json` | `9c5c605729e05ea064e5428ac4e9e865e66b93e6ccad7b6e6ede89ea61de9b84` |
| `walker_Wave17_M95_Consumer.json` | `28d76f1c3169ae889d4ca0cce3a8009b1620d1ff713f0a973ede81da9fffa0a3` |
| `controls.json` | `dcf5730e6edfbf0d41566f4cdcda23b478bc813da0ef7b6528e2aae2ace24dc1` |
| `auditor_consumer.json` | `302e42d2ab59baaffbd144ae46eca234b61bfc658fa9250e940184336d8c9e32` |
| `spec.json` | `62adea1b332f6ccc90f01e385df2c531fb95e924554df43c00c1434e3a520e0d` |
| `sympy.json` | `3a69a614b8bfde9c74f9a26f0a856e3c4a4d2393090d2657d0ee46b883dfb5f9` |

The embedded walker sources have SHA-256 `5b959598ec678b80863f19e394d43cd60c1da66e66f2880424e423fdf9a1ad38` for #95 and `38a99662fea3fd32d8411909f89efdc8a2f2a96357b7932880040a9788c949aa` for the consumer. The `receipts` stage re-reads every receipt and compares it with the figures quoted here. [Expected figures](../checks/opus55_gateb_audit32_m95_check.py#L1506) · [Receipts stage](../checks/opus55_gateb_audit32_m95_check.py#L1277)

- **Privacy.** The brief's case-insensitive privacy grep returns 0 hits over this report, the script and the inbox entry. The script assembles its own pattern from fragments, so it does not match itself. [Deliverables stage](../checks/opus55_gateb_audit32_m95_check.py#L1350)
- **H1.** No H1 holdout curve was evaluated, compared or written. The guard builds its spellings at run time from the pinned source line, prints only counts and finds 0 hits in every deliverable. Its positive control on the pinned source is non-zero. No H1 curve was displayed during this audit. Commit subjects and wiki lines that were displayed mention only the H1 score, not any curve. [H1 guard](../checks/opus55_gateb_audit32_m95_check.py#L1298)
- **Repository state.** HEAD moved from the pin to `39e59bb3dd4b` (11 commits; 34 files added, 28 modified and 15 renamed, as in §3; none touches an audited input). The deliverables are untracked. No command named `rm` was used.

## 17. Reproduction

From the repository root (`--work` names any empty scratch directory outside the repository):

```sh
python3 -B attacks/checks/opus55_gateb_audit32_m95_check.py --selftest
python3 -B attacks/checks/opus55_gateb_audit32_m95_check.py --work "$WORK" --stage custody --stage toolkit --stage fresh
python3 -B attacks/checks/opus55_gateb_audit32_m95_check.py --work "$WORK" --stage walker --stage controls --stage consumer
uv run --offline --with sympy python3 -B attacks/checks/opus55_gateb_audit32_m95_check.py --work "$WORK"
```

With `--work`, `--selftest` also compiles and walks the six control modules; the audit ran it in a separate work directory (receipt `90353d53212e3dd3f20b1cfa03394f455f05e67d14a9c2c794a1ebc68a70fcd5`), so the quoted controls receipt was not overwritten. The last command runs the default stages: custody, SymPy, spec, receipts and deliverables. The `receipts` stage only passes on the auditor's receipts or on a run that reproduces their figures; timings will differ on another run.
