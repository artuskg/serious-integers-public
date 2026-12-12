# Gate-B Audit #33 · Module #96 passes · 96 of 96 pinned modules certified

This is an independent cross-family audit by Opus 5.5 (max). It covers Astra's Wave 19 Module #96 and its author consumer at pin `b3b45605bab5ad8cdb3af3a6818b7d3318ea8951`, using Lean `4.34.1` and Mathlib `v4.34.1`. The audit made no commit. It modified, staged or removed no tracked file. It wrote three untracked files: this report, the check script [`opus55_gateb_audit33_m96_check.py`](../checks/opus55_gateb_audit33_m96_check.py) (SHA-256 `cf60bc84d733c021810cbc1efc7666caff30250339e1fbb3ea590e7d4f9ff490`, 193,643 bytes, 3,250 lines) and one wiki inbox entry. All Lean work ran in a scratch area outside the repository, mostly in temporary directories created by Python's `tempfile.TemporaryDirectory()`. Receipts and the kept fresh objects stayed there.

## 0. Verdicts

| Object | Gate A custody | Gate B mechanical | Specification |
|---|---|---|---|
| Module #96 `Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct` | **PASS** | **PASS** | Blocks 1–4: **PASS + QUALIFY** |
| Author consumer `Wave19_M96_Consumer` | **PASS** | **PASS** | Restates the 203 source-level public theorems and all 551 non-private stored theorem signatures; adds 20 boundary theorems |

| Block | Content | Verdict | Main qualification |
|---|---|---|---|
| 1 | Character cones, faithful-image thresholds, $A_5$ and $\mathrm{SL}_2(5)$ orders | **PASS + QUALIFY** | The general theorems concern genuine Mathlib representations of every finite group. The $A_5$ and $\mathrm{SL}_2(5)$ results use tabulated characters with values in $\mathbb Z[\varphi]$, read through kernel-checked conjugacy-class tags. Lean proves their orthogonality and tensor products on the actual groups. It constructs no representation affording them, and the cone columns are encoded tables. The auditor's exact recomputation identifies the tables, the columns and the cut-offs (§9.1). |
| 2 | Twelvefold $E^{12}$ Faltings height | **PASS + QUALIFY** | `least_universal_exponent`, the dyadic arithmetic and the archimedean power law are unconditional; the power law assumes only geometric integrality. The finite-place equalities assume determinant covers, frames and an attained one-copy cover, which no stored theorem constructs for any model. The height identity is stated for the module's ground-branch `fixedRelativeHeight`. The auditor's corollary transfers it to the archive's `relFaltingsHeight` under the same hypotheses (§9.2). |
| 3 | Torsor shear, mixed-Raynaud index | **PASS + QUALIFY** | The shear $T^{m+1}\cong T\times A^m$ is unconditional and uses no rational point. The cost and index theorems are order-theoretic. Their geometric comparisons are hypotheses, and no Néron or Raynaud model is built. The bound is dimension-free because no dimension parameter enters the hypotheses (§9.3). |
| 4 | `Z5` localization and sum–product | **PASS + QUALIFY** | Localization assumes its arithmetic estimates. The $10/11$ and $12/11$ exponents are conditional on `QuarticBound`. The module obtains that bound only from the archive's `UniformMordellCount.Statement` plus chart data. The author report records Fable's unconditional Elekes calibration ($3/4$, $5/4$) at `a02aeb2` correctly. No anchor moves: 0/6 (§9.4, §11). |

Passing #96 takes the certified inventory from 95/95 to **96/96** pinned modules.

## 1. Executive table

| Quantity | Module #96 | Author consumer |
|---|---|---|
| Source bytes / lines | 279,556 / 5,186 | 1,144,167 / 49,994 |
| Source SHA-256 | `2c27ca04cbd88e09b4093436e56e2030b61304e77f9f1383deb5358dc217d84f` | `99ed85533af7155e346f9c4672effd51384729e36e47e9cc71cafe4d8f69204b` |
| Toolkit compile / replay / stored-declaration audit (s) | 67.935 / 33.162 / 6.851 | 10.522 / 4.315 / 6.771 |
| Strict compile / replay in the toolkit environment (s) | 55.25 / 31.303 | 10.204 / 4.623 |
| Fresh strict compile / `leanchecker -v` replay (s) | 57.587 / 33.247 | 10.373 / 4.114 |
| `.olean` bytes | 28,016,488 | 2,872,496 |
| `.olean` SHA-256 (toolkit = strict pass = fresh = author) | `dede9d092ab8b77ff496237193f690d5fd3dbf883f81246c4c7a87f1ad3c783a` | `0836995555df3ae2f975911f7a70e0ea920db97954f44c6e318076fe7ab0f28a` |
| Stored declarations / theorem constants | 1,025 / 721 | 780 / 775 |
| Kinds | def 286, theorem 721, inductive 6, constructor 6, recursor 6 | def 5, theorem 775 |
| Closure via `getUsedConstantsAsSet` (closure A = superset closure B) | 87,145 | 87,881 |
| Axiom union | `propext`, `Classical.choice`, `Quot.sound` | `propext`, `Classical.choice`, `Quot.sound` |
| `sorryAx` / custom axioms / `.statement` / `Lean.ofReduceBool` / `Lean.trustCompiler` / `native_decide` | 0 / 0 / 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 / 0 / 0 |
| Archive placeholders reaching `sorryAx` (positive controls) | 11/11 | 11/11 |
| Arrow scan: patterns × theorem constants | 2,112 × 721 = 1,522,752; 0 hits, 0 undecided | 2,112 × 775 = 1,636,800; 0 hits, 0 undecided |
| Independent walker time (s) | 103.596 | 104.312 |
| Gate-B verdict | **PASS** | **PASS** |

| Run | Result | Time (s) |
|---|---|---:|
| Toolkit `init-statements` (11 archives) + `verify-all` (11 modules) | 11/11 pass | 35.53 + 767.007 |
| Strict pass of #96 and the consumer in the toolkit environment | 2/2; 0 warnings, 0 errors, empty logs; objects equal `verify-all` | 55.25 + 31.303, 10.204 + 4.623 |
| Fresh clean-room rebuild, attempt 1, 22 objects | 22/22; strict flag proven effective | 559.644 wall |
| Independent walker on #96 and the consumer | 0 problems each | 103.596 + 104.312 |
| Bad-module controls, final run (from `--selftest --work`) | 7/7 behave as expected | 45.073 compile + walk |
| Auditor consumer `GateB33FreshM96`, strict | exit 0, 0 warnings, 0 errors; replay exit 0 | 4.752 + 3.891 |
| #96 with `set_option autoImplicit false`, strict | exit 0, 0 warnings, 0 errors | 82.101 |
| Exact arithmetic (SymPy 1.14.0) | 50/50, including 22 finite-group checks | 0.47 |
| Source specification anchors | 189 module + 20 boundary + 26 archive, all good; 29 definitional facts | 1.988 |
| `--selftest` (Python part, with SymPy) | 42/42, exit 0 | 1.52 wall, including `uv` start-up |

## 2. Scope, pin and toolchain

- Pinned base: `b3b45605bab5ad8cdb3af3a6818b7d3318ea8951`. The pin commit adds exactly four files: Module #96, the consumer, the author report and Astra's inbox entry. Every corpus input was read with `git cat-file` at the pin or compared byte for byte with the pin.
- Lean `4.34.1` at `5045d0056413266e57c625dcd7c365b10e377c52`, Mathlib `v4.34.1` at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The `lean` binary has SHA-256 `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554` and `leanchecker` has `cfde41cb11dde58c84e9c60c551fd104bb2fc1104ad44dca932a923120272a35`. The script reads the toolchain paths at run time from the pinned toolkit's defaults, and no path is stored.
- Inputs of the brief: the TAR *`statements_only.tar`* *(private archive)*, Module [#96](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean), the [author consumer](Wave19_M96_Consumer.lean) and the [author report](astra_w19_m96_analytic_e12_torsors_z5_sumproduct_lean.md). The audit also read the prior audit [#32](../wave-17/opus55_gateb_audit32_m95.md), the *toolkit* *(private archive)*, and, for Gate C only, [`STRENGTH_LEDGER.md`](../../STRENGTH_LEDGER.md) and Fable's [report](fable_audit_w19_6p2_four_chasms.md).
- Module #96 imports `Mathlib`, `LangSilvermanConjecture`, `UniformMordellCount`, `ErdosSzemeredi`, `ArtinHolomorphy` and Module #95. [Imports](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1-L6)
  - Its local closure is #95, #94, #93, #91 (`Wave16_LaneA_…`), #90 (`DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1`), `DirectArrow_W12_AllDiscToForms_RemainingPairs`, `DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional` and the Wave 11 and Wave 10 engines.
  - It reaches 11 archive files: the eight in Audit #32's closure, plus `UniformMordellCount`, `ErdosSzemeredi` and `ArtinHolomorphy`, which that closure did not include.
  - Every prerequisite was compiled again here.

## 3. Gate A — custody

Five snapshots were taken:

- `c1_before_lean` before the Lean work;
- `c2_before_write` before the deliverables were written;
- `c3r_repo_copy`, by the repository copy of the script;
- `c3_before_publish` before the inbox entry was drafted;
- `c4_before_submit` immediately before the entry was submitted, in the run that also wrote the SymPy and spec receipts quoted in §16.

Each one checked the same items, and each passed. [Custody stage](../checks/opus55_gateb_audit33_m96_check.py#L283)

- **TAR.** 346,624 bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. It has 41 regular members, all `.lean`, plus one directory entry. All 41 members equal their pinned blobs and their working-tree files (41/41 each). They total 314,896 bytes and 7,424 lines, with inventory digest `1ebeaff7def9bf84b9a34c2c96b91c24495a208fdb82042fd36c6a631174c336`.
- **Brief digests.** Module #96 (279,556 bytes), the consumer (1,144,167 bytes) and the author report (30,109 bytes, `6651b1339e9213fc7cd3bd80c52e5735a337fdd27b90be5a040f40080b7cd5f0`) match the brief's byte counts and SHA-256 values and equal their pinned blobs. These files also equal the pin:
  - the toolkit (`ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9`);
  - `wiki/tools/validate_wiki.py` (`dd5e327602abb10b5c67e68b3df8e89d1903b6ffa05b11657c19efd80d42011c`);
  - `wiki/tools/submit_inbox.py`;
  - the Audit #32 report (`3943c6d51a3b150e899d539dfc45899d805f992f824ef395886e735416bd46a2`).
- **Reference documents.** `STRENGTH_LEDGER.md` (`36420b3d24bcfd028ea50267e024f90ef37bdf5857520259879ae7983a60eb3b`) and Fable's report (`06c2bede4fd0cd6bb0d306a771673fa36b3a155c7caf7b98340f3c21bef7b203`) are read only for Gate C. They equal the pin at every snapshot. The custody stage reports reference drift without failing. It fails if any commit since the pin touches an audited input.
- **Author base.** The author report names three commits:
  - the source base `afb9997e9d7ec52b17a0af1fbd5b48b4b15a0e0d`, an ancestor of the pin, 13 commits earlier;
  - the validation checkout `ed95d3c54df2cd42c9e36a86499f49dc2b02680a`, the pin's parent;
  - the comparison pin `a02aeb20f0c955f653db33df5ee3c30e747b103c`, an ancestor, 4 commits earlier.

  Between each of them and the pin, the audited inputs differ only by Module #96 itself and, since `afb9997`, Fable's report. The archive, the TAR, the toolkit, the wiki tools, the ledger and the 95 earlier modules are unchanged.
- **Moving HEAD.** HEAD moved while the audit ran:
  - `893bf1ddad8b`, one commit after the pin, at `c1_before_lean`;
  - `42a1d4660103`, four commits after the pin, at `c2_before_write` and `c3r_repo_copy`;
  - `030196b1062b`, eight commits after the pin, at `c3_before_publish`;
  - `16deeb9cff65`, 13 commits after the pin, at `c4_before_submit`.

  The 13 commits since the pin add 45 files (20 under `attacks/persistent`, 12 under `attacks/wave-20`, 8 under `wiki/inbox`, 3 under `attacks/checks`, 1 under `attacks/h4_blind` and 1 under `attacks/wave-19`), modify `timestamps/20261211T230811Z_1a13809/manifest.txt.ots`, and rename none. No commit touches an audited input: the module, the consumer, the author report, the archive, the TAR, the toolkit, the wiki tools or `attacks/lean_direct`, which holds 96 modules at the pin and at HEAD.
- **Working tree.** `git status` lists no modification to any audited input. It lists exactly one tracked modification, ` M private-session-ledger` (SHA-256 `a481c92960844bfaee2385bc786d08a8944a141125812a209dfa73331a415211`). That modification predates the audit and is unrelated to it, and every snapshot confirms it is unchanged.

## 4. Gate B — the pinned toolkit, byte for byte

The toolkit was taken from a `git archive` export of the pin and run unmodified. [Toolkit stage](../checks/opus55_gateb_audit33_m96_check.py#L420)

- **Archives.** `init-statements` built the 11 archive files of the closure (35.53 s).
- **Verification.** `verify-all` (767.007 s) ran on a staging copy of all pinned `attacks/lean_direct` blobs plus the consumer. It selected the consumer together with its local closure.
- **Each row.** A row compiles the module, replays it with `leanchecker -v` and audits every stored declaration with `Lean.collectAxioms`. It also requires every imported archive placeholder to reach `sorryAx`.
- **Heartbeats.** The toolkit's generated audit command uses `maxHeartbeats 0`; the template digest is `1de5019b960ac2e4410a22778d05ca1f01ca66d9203a34679e46c0c0a1f7621c`. The independent walker of §6 reran the same closures under a finite cap of 1,600,000. [Walker cap](../checks/opus55_gateb_audit33_m96_check.py#L148)

All 11 rows pass.

| Module | Compile s | Replay s | Audit s | Stored declarations | Theorems | Controls | `.olean` SHA-256 (prefix) |
|---|---:|---:|---:|---:|---:|---:|---|
| `DirectArrow_W12_AllDiscToForms_RemainingPairs` | 42.414 | 8.309 | 9.427 | 659 | 550 | 1 | `0226d360d38a6feb` |
| `Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow` | 34.039 | 7.945 | 6.952 | 723 | 632 | 3 | `1f0e7b4173c75b0f` |
| `Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc` | 5.43 | 4.042 | 6.093 | 63 | 61 | 3 | `d6687904194644b4` |
| `DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional` | 28.381 | 6.598 | 6.979 | 447 | 370 | 1 | `39a8ee18f5ef782b` |
| `DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1` (#90) | 29.167 | 10.803 | 7.4 | 510 | 429 | 3 | `522248b4c4063c52` |
| `Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation` (#91) | 8.709 | 4.673 | 6.586 | 150 | 127 | 4 | `3bed0a5ee857c5ba` |
| `Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian` (#93) | 55.898 | 12.286 | 5.134 | 498 | 415 | 6 | `86371d649ac6f62b` |
| `Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78` (#94) | 167.406 | 54.504 | 5.33 | 781 | 683 | 8 | `2ebfc05269797141` |
| `Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode` (#95) | 70.394 | 26.038 | 6.08 | 934 | 700 | 8 | `d57a1ebbc14c2b62` |
| **`Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct` (#96)** | **67.935** | **33.162** | **6.851** | **1,025** | **721** | **11** | `dede9d092ab8b77f` |
| **`Wave19_M96_Consumer`** | **10.522** | **4.315** | **6.771** | **780** | **775** | **11** | `0836995555df3ae2` |

All 11 objects are byte-identical to the fresh rebuild of §5, and so are the 11 archive objects the toolkit built. The nine prerequisite objects equal the digests certified by Audit #32.

**Strict pass in the toolkit environment.** The toolkit's `verify-all` compiles with `-j2` and without `-DwarningAsError`. The `kitstrict` stage therefore compiled #96 and the consumer again with `-j4 -DwarningAsError=true` and replayed both with `leanchecker -v`. It used the toolkit's own archive objects and its `verify-all` build of the prerequisites. Both compiles had exit 0, 0 warnings, 0 errors and empty logs. #96 compiled in 55.25 s and replayed in 31.303 s; the consumer took 10.204 s and 4.623 s. Both objects equal the `verify-all` objects. [Strict pass](../checks/opus55_gateb_audit33_m96_check.py#L487)

## 5. Gate B — independent clean-room rebuild

The script rebuilt everything inside one `tempfile.TemporaryDirectory()`. [Fresh stage](../checks/opus55_gateb_audit33_m96_check.py#L589) · [Official packages](../checks/opus55_gateb_audit33_m96_check.py#L269)

- **Sources.** It unpacked the archive files from the TAR bytes and took the local modules from the pinned blobs.
- **Packages.** It linked only the eight official packages (Mathlib and its dependencies, 38 cache entries) from the toolchain cache. Nothing local or archive-derived came from the cache.
- **Kept objects.** After the build it kept a copy of the objects. Every later stage re-hashes each kept object against this receipt before using it.

The results:

- **Warning control.** A one-line file with an unused variable compiles plainly with exit 0 and one warning. Under `-DwarningAsError=true` it gives exit 1 and one error. The strict flag is therefore effective.
- **Archives.** The 11 archive files compile plainly with exit 0. Each emits exactly its one `sorry` warning, on the line of its `statement` theorem.
  - Eight objects equal the Audit #32 digests.
  - The three archives outside Audit #32's closure give `UniformMordellCount` `48bace15017da0382b30bbc130960ca307c1f44c89135f6d4d882aff9d54b338`, `ErdosSzemeredi` `e2ce728b528981ba04fc905ef95ffad161f5957e4b2cb46e2965200fa972f4bb` and `ArtinHolomorphy` `ccfe5073403cac155df53a91c29b936e92efb90655536eb012812bd384ccb1cf`. These equal the toolkit's objects.
- **Local modules.** The nine local prerequisites, Module #96 and the consumer compile with `-DwarningAsError=true`: exit 0, 0 warnings and 0 errors each. Each object then replays with `leanchecker -v`, exit 0. The Wave 10 engine's compile log is not empty, but it holds only informational output: the module's own `#print axioms` results and one `ring_nf` suggestion.
- **Objects.**
  - All 17 prerequisite objects that have an Audit #32 digest equal it.
  - Module #96 (57.587 s compile, 33.247 s replay) and the consumer (10.373 s, 4.114 s) give `dede9d09…` and `08369955…`. Both equal the toolkit run and the author report.
  - The wall time was 559.644 s, with 3 parallel compiles of 4 threads each.

## 6. Gate B — independent kernel walker

The walker is a Lean program embedded in the script and written for this audit. It runs on the fresh objects and checks 23 conditions; an empty problem list is a pass. [Walker source](../checks/opus55_gateb_audit33_m96_check.py#L2309) · [Closure A edges](../checks/opus55_gateb_audit33_m96_check.py#L2344) · [Closure B edges](../checks/opus55_gateb_audit33_m96_check.py#L2347) · [The 23 conditions](../checks/opus55_gateb_audit33_m96_check.py#L770)

1. **Ownership.** The owned constants are read from the kernel map. They must equal the module's header table, which must be self-consistent. #96 has 1,025 and the consumer 780, as the author reported.
2. **Closures.** Closure A follows exactly `ConstantInfo.getUsedConstantsAsSet`, as the brief requires. Closure B is a superset: it also follows constructors, recursor rules and inductive families. Both are computed to a fixed point and must resolve every name. Both have 87,145 constants for #96 and 87,881 for the consumer.
3. **Axioms.**
   - The axiom union of each closure, and of the closure of the safe roots, must lie in {`propext`, `Classical.choice`, `Quot.sound`}.
   - A fixed-point pass computes every stored declaration's own axiom set. Each set must also lie there and must agree with `Lean.collectAxioms`, declaration by declaration. The fixed point took 11 passes, with 0 disagreements.
   - The #96 distribution is: all three axioms 763, `propext`+`Quot.sound` 105, `propext` 118, none 39.
   - The consumer's is 641, 71, 56 and 12.
4. **Forbidden names.**
   - Neither closure may contain `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat` or `Lean.trustCompiler`.
   - There must be no archive `.statement` constant and no constant whose last component is `statement`.
   - There must be no `native_decide` auxiliary name.
5. **Flags.** No owned constant may be an axiom, `opaque`, `unsafe`, `@[implemented_by]`, `@[extern]` or a native auxiliary.
6. **Partial twins.** #96 stores four compiler-generated `_unsafe_rec` definitions with partial safety: `Arch.prodModel`, `Icosahedral.powerOrder`, `Icosahedral.wordOrder` and the private `Icosahedral.powerLinear`. None has a referrer. The closure of the 1,021 safe roots has 87,141 constants with the standard axioms and contains no non-safe constant.
7. **Archive namespaces.** #96 owns seven constants in the archive namespace `LangSilvermanConjecture.Arithmetic.AbelianHeights`. They are lemmas that Lean realizes for archive definitions:
   - four equation lemmas: `normalizedLogAbs.eq_1`, `placeOrder.eq_1`, `TopFormModel.finLogNormSum.eq_1` and `TopFormModel.relFaltingsHeight.eq_1`;
   - three congruence lemmas: `normalizedLogAbs.congr_simp`, `placeOrder.congr_simp` and `TopFormModel.finLogNorm.congr_simp`.

   The walker checks that each name is generated and that its base is an archive definition. Each equation lemma must be proved by unfolding: `forallTelescope`, then `isDefEq lhs rhs`. Each congruence lemma is regenerated with Lean's own `mkCongrSimpCore?` and compared with the stored type and universes; the regenerated lemma of every other base must differ. All seven are harmless. [Realized-lemma check](../checks/opus55_gateb_audit33_m96_check.py#L2473)
8. **Positive controls.** The archive placeholders `AbcInequalityRationals.statement` … `UniformMordellCount.statement` of all 11 imported archives must reach `sorryAx` in closures A and B and in `collectAxioms`. They must also lie outside the module's closure. The result is 11/11 for both targets.
9. **Arrow scan.** Every stored theorem's type is compared with 2,112 patterns built from the 11 archive `Statement`s. The patterns are $S$, $\lnot S$, $S\to T$, $S\to T\to U$ and $S\wedge T\to U$ with distinct names: 11 + 11 + 110 + 990 + 990.
   - The comparison is syntactic first, then `isDefEq` under `tryCatchRuntimeEx`.
   - There were 1,522,752 comparisons for #96 and 1,636,800 for the consumer, with 0 hits and 0 undecided.
10. **Type mentions.** 139 #96 declarations mention archive constants in their stored types. These are the literal bindings examined in §9.
    - 128 mention `LangSilvermanConjecture` constants (`TopFormModel`, `archSqNorm`, `finLogNorm`, `relFaltingsHeight`, `InLogLattice`, `placeOrder` and others).
    - 6 mention `UniformMordellCount`. Five of them are theorems that take `UniformMordellCount.Statement` as a hypothesis; the sixth is `pointsOfAffineChart`.
    - 5 mention `ErdosSzemeredi`, but only its `sums` and `prods`.
    - One mentions `ArtinHolomorphy`: `scalar_frobenius_factor`, through `IsEulerFactor`.
    - `uniform_twofold_archive` mentions two archives.

### 6.1 Consumer restatements and coverage

In consumer mode the walker matches each consumer theorem's type against the reference module's theorems. It finds 755 restatements of 551 distinct #96 theorem constants. [Coverage classifier](../checks/opus55_gateb_audit33_m96_check.py#L830)

- **Named restatements.** The 203 named `check_…` theorems restate the 203 source-level public theorems. 199 are alpha-equivalent. Four are reducible-definitionally equal: `check_cyclic_inversion`, `CyclicDual.check_cyclic_mass`, `CyclicDual.check_fourier_deficit` and `CyclicDual.check_identity_expansion`. Their types use the consumer's own local `CommGroup` instances on `Subgroup.zpowers x`; those instances are the consumer's five definitions. [Local instance](Wave19_M96_Consumer.lean#L14)
- **Signature table.** The consumer's `run_cmd` block checks a structural signature table and stores one theorem per row as `Wave19.M96.Consumer.CheckedSignature.*`. Its 551 rows restate every non-private theorem constant of #96, all alpha-equivalent. The block also requires exactly 203 named restatements. [Signature table](Wave19_M96_Consumer.lean#L1640-L1648) · [Stored rows](Wave19_M96_Consumer.lean#L49987-L49994)
- **Boundary restatement.** The boundary theorem `orientation_rank_four` restates `Torsor.jacobian_one` at `ℤ` and `Fin 2`, without its universe parameters. [Boundary restatement](Wave19_M96_Consumer.lean#L1568-L1569)

#96 has 244 kernel-public theorem constants. The source census has 203 public `theorem` declarations, and the consumer restates exactly those 203 by name. The other 41 are:

- 13 Prop structure fields: `CyclicDual.expansion`, `mean_zero` and `nonneg`; `ProductChart.coefficient`, `first` and `next`; `DeterminantBounds.divisor`; `SmoothLift.factor`, `regular`, `viaF` and `viaS`; `UpperDeterminantCover.cover` and `volume`;
- one instance, `Slice.scalarGroup_normal`;
- 27 generated lemmas: 6 `congr_simp`, 6 `mk.inj`, 6 `mk.injEq`, 6 `mk.sizeOf_spec` and 3 `eq_def`.

Three of the `congr_simp` lemmas are the archive-namespace lemmas of §6 item 7. One lies in a Mathlib namespace, `Finset.addEnergy.congr_simp`. The other two are `Ground.Admissible.congr_simp` and `Ground.changeWedge.congr_simp`.

#96 also has 307 auxiliary non-private theorem constants: 121 `_proof_N`, 58 `_proof_N_N`, 69 `_simp_N_N`, 58 `eq_N` and one `_abel_N_N`. With them, #96 has 551 non-private theorem constants, and the structural table restates every one.

The consumer's 775 theorems split as follows:

- 467 public: the 203 `check_` restatements, the 20 boundary theorems and the 244 table rows with public-style names;
- 307 with auxiliary-style names: the remaining table rows;
- one private: `middle_neutral`.

All of the author's figures (1,025/721/87,145; 780/775/87,881; 203, 551 and 20) agree.

## 7. Positive and negative controls of the walker

The same embedded walker ran on seven modules written by the auditor. The clean module must pass, and every violation planted in a bad module must be detected. [Control modules](../checks/opus55_gateb_audit33_m96_check.py#L892) · [Controls stage](../checks/opus55_gateb_audit33_m96_check.py#L940)

| Control | Planted | Detected |
|---|---|---|
| `GateB33CtlClean` | nothing | no problem |
| `GateB33CtlSorry` | a `sorry` proof | `sorryAx` nonstandard in all three closures and forbidden in closures A and B; declaration axioms |
| `GateB33CtlPrivate` | a `sorry` in a private theorem; a well-founded definition closed by `decreasing_by sorry` | `sorryAx` in every closure; declaration axioms of the private theorem, of the definition and of its generated `eq_def` |
| `GateB33CtlAxiom` | a custom `axiom` and its use | nonstandard axiom in every closure; flagged `axiom`; declaration axioms |
| `GateB33CtlNative` | `by native_decide`; `Lean.ofReduceBool` through a hypothesis | auxiliary axiom `gateb33_bad_native._native.native_decide.ax_1_1`; `Lean.ofReduceBool` and `Lean.trustCompiler` forbidden; native name; flagged |
| `GateB33CtlStatement` | `ErdosSzemeredi.statement` and `ArtinHolomorphy.statement` used as proofs; an arrow `UniformMordellCount.Statement → ErdosSzemeredi.Statement`; a declaration in an archive namespace | archive statements; statement-named constants; arrow hits; archive namespace; failed placeholder controls; `sorryAx` |
| `GateB33CtlCompiler` | `@[implemented_by]`, `partial`, `unsafe` | all three flagged (the `partial` definition as `opaque`) |

`GateB33CtlStatement` plants the three archives that #96 adds to the closure.

Three behaviours of Lean `4.34.1` matter for any audit that relies on name lists:

- `native_decide` no longer puts `Lean.ofReduceBool` into the closure. Instead it adds a dedicated auxiliary axiom, `<theorem>._native.native_decide.ax_1_1`. The axiom-union test and the native-name scan both catch it.
- `Lean.ofReduceBool _ _ rfl` no longer elaborates, so the control plants the axiom through a hypothesis. Its closure then also contains `Lean.trustCompiler`.
- A proof that carries `sorry` is not abstracted into a `_proof_N` auxiliary. The private-sorry control therefore detects the generated carrier through the `eq_def` of a well-founded definition.

The controls ran three times, and all three receipts are accounted for:

1. The first run, kept as `controls_attempt1.json`, gave 6/7. It expected a `_proof_` auxiliary in `GateB33CtlPrivate`, which the third behaviour above rules out.
2. After the control was revised, the second run gave 7/7.
3. `--selftest --work` then reran the controls in the same work directory, also 7/7. Its receipt replaced the second run's and is the one quoted in §16.

## 8. Auditor consumer `GateB33FreshM96`

This consumer was written for this audit and is embedded in the script; its source SHA-256 is `9af5a434ae8e296175f93b8ff893160e329359f1b04071be5a702a98f0e40a93`. It imports #96, the author consumer and `Lean`. It compiled with `-DwarningAsError=true` against the fresh objects in 4.752 s, with exit 0, 0 warnings and 0 errors. Its object `b0809c805629d4d75ab90d49bb83253e340c52521c8b1618de61a98c970c58ca` replays with `leanchecker -v` (3.891 s, exit 0). [Embedded source](../checks/opus55_gateb_audit33_m96_check.py#L2724)

- **39 literal-type gates.** Each gate prints `GATEB33-LITERAL-OK`. A gate succeeds only if the stored type of a #96 theorem equals the auditor's handwritten statement up to binder names, or failing that up to reducible-and-instance unfolding. All 39 match syntactically: 18 are identical and 21 identical up to binder names, so none needs the fallback. The gated theorems, by block:
  - Block 1: `strict_interior_coordinates`, `regular_mem_interior`, `faithful_image_threshold`, `four_eq_induced_minus_one`, `sharp_entire_and_projected`, `sharp_spin_threshold`, `spin_eleven`, `a5_raw_simple_pole`, `binary_raw_simple_pole`, `critical_self_squares`, `cyclic_three_counterexample`, `all_reducible_squares`, `a5_orthogonal`, `sl_orthogonal`, `actual_power_threshold` and `actual_pole_coordinates`;
  - Block 2: `twelvefold_arch`, `least_universal_exponent`, `e0_at_two`, `e0_invariants`, `e0_slope`, `typeII_slope`, `two_curve_denominators`, `literal_determinant_ceiling` and `twelvefold_fixed_relative_height`;
  - Block 3: `jacobian_one`, `shear_log_lattice`, `torsor_wedge_cost`, `mixed_raynaud_index` and `mixed_dyadic_examples`;
  - Block 4: `integral_short_exact`, `quotient_card`, `abc_localization`, `asymmetric`, `balanced`, `quartic_bound_of_uniform`, `uniform_from_quartic_charts`, `uniform_twofold_archive` and `manyfold_growth`.

  [Gate on `least_universal_exponent`](../checks/opus55_gateb_audit33_m96_check.py#L2929)
- **5 rejections.** Each prints `GATEB33-LITERAL-REJECT-OK`, and together they show that the gate is not vacuous. It refuses these altered statements:
  - least exponent 6 instead of 12;
  - $\lceil6\cdot3/4\rceil=4$ instead of 5;
  - the asymmetric loss with exponent $3/4$ instead of $10/11$;
  - spin threshold 11 instead of 12;
  - `twelvefold_fixed_relative_height` without its hypothesis `lower`.

  [Rejections](../checks/opus55_gateb_audit33_m96_check.py#L3224)
- **Stored-proof scans.** 44 scans (`GATEB33-NO-STORED-PROOF-OK`) use `isDefEq` under `tryCatchRuntimeEx`. Over all 1,025 declarations of #96 and over all 780 of the consumer, they find no stored declaration whose type is any of the 11 archive `Statement`s or its negation. Four positive scans (`GATEB33-STORED-PROOF-FOUND-OK`) show that the scanner can see what it is looking for. They find, by type:
  - `mixed_dyadic_examples` and `spin_eleven` in #96;
  - `check_e0_at_two` and its signature-table row in the consumer;
  - the archive's own `ErdosSzemeredi.statement` placeholder.

  [Scans](../checks/opus55_gateb_audit33_m96_check.py#L3165)
- **Height definitions (`rfl`).** These confirm three definitions:
  - the archive's `relFaltingsHeight` is $-(\texttt{signedFiniteSum}\ \texttt{finLogNorm}+\sum_s\tfrac12\log\texttt{archSqNorm}_s)$, so `signedFiniteSum` is the archive's own finite term;
  - the module's `fixedRelativeHeight` is the same expression with `cost` in place of `finLogNorm`;
  - `IntegralAfterFieldChange` is as stated in §9.2.
- **Auditor corollary.** Under the hypotheses of `twelvefold_fixed_relative_height`, the archive's own `relFaltingsHeight` of the twelvefold is also $12\cdot$`one.relFaltingsHeight`. The proof rewrites with the module's theorem. It then uses `fixed_twelve_at_place` to replace `finLogNorm` by `cost` at every place; this applies because `UpperDeterminantCover` and `ProlongedFrames` are given at every place. [Corollary](../checks/opus55_gateb_audit33_m96_check.py#L3076)
- **Both sides of each cut.**
  - `exact_twelfths` fails at 6 and 18 and holds at 24.
  - The sixfold defect is $1/2$ at $n=3$.
  - `e0` and `typeIIAtFive` are definitionally the displayed curves.
  - The $A_5$ cut-off tables are $[4,4,2,1]$ and $[4,4,1,1]$, by `decide`.
  - In the entire cone, the reduced power of the third nontrivial character (the 4) lies in the cone for $d\ge2$ but not at $d=1$.
  - For the binary doublet, the twelfth power lies in the cone and the eleventh does not.
  - The attainer $(0,-1,1,1,0)$ reaches the compensation bound 2.
- **Torsors and lattices.**
  - `raynaudBudget` unfolds to its definition, with fresh values 20 and 9.
  - `abelianShear ℤ ℤ 2` sends $(5,7,11)$ to $(5,(2,6))$, and its inverse sends it back.
  - $\#\bigl(2\mathbb Z/(2\mathbb Z\cap12\mathbb Z)\bigr)=6$.
- **Sum–product non-vacuity.** `lossConstant` and `QuarticBound` unfold to their definitions. The auditor proves `gateb33_quartic_bound_zmod5 : QuarticBound (ZMod 5) 25`: every subset of the 25-point plane has at most 25 points. It then applies `asymmetric` over `ZMod 5`, so the hypothesis of the sum–product theorems is satisfiable. Over a finite field the bound is trivial, so this shows only that the hypothesis is consistent. [Finite-field bound](../checks/opus55_gateb_audit33_m96_check.py#L3153)

## 9. Specification audit

### 9.1 Block 1 — character cones and universal analytic stabilization: PASS + QUALIFY

**General theorems, for genuine representations.** Let $G$ be a finite group. These theorems use Mathlib's `Representation`, `IsIrreducible`, `Equiv` and `character`:

- **Cyclic tests.** A `CyclicDual f` is a mean-zero function $f$ on $G$ whose restriction to each cyclic subgroup is a constant plus a nonnegative combination of that subgroup's characters. `strict_interior_coordinates` takes functions $\chi_i:G\to\mathbb C$ that are linearly independent over $\mathbb R$, with $\sum w_i\chi_i$ a cyclic dual vanishing at 1, and concludes that every $w_i=0$. For pairwise inequivalent irreducibles:
  - `recover_order_coordinates` recovers the coordinates by orthogonality;
  - `strict_irreducible_dual` derives $w=0$ from the cyclic tests and $f(1)=0$.

  [Linear independence](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L118-L121) · [Coordinates](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L182-L184) · [Irreducibles](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L202-L207)
- **Strict interiority.**
  - `integral_restriction` shows that an actual character has natural-number Fourier multiplicities on every cyclic subgroup.
  - `regular_mem_interior` places the reduced regular vector $(\dim V_i)_i$ in the Euclidean interior of the cone of cyclic restrictions. It uses `interior_of_strict_dual` and `interior_of_cyclic_inductions`.

  [Integral restriction](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1013-L1015) · [Regular interior](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1059-L1062) · [Strict dual](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L968-L970) · [Cyclic inductions](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L785-L791)
- **Faithful-image thresholds.** Write $C$ for the scalar subgroup and $N=[F:C]$.
  - `faithful_image_threshold` works at the level of class functions. If $(N^2-1)\gamma^d\le1$ and $\gamma$ bounds the normalized trace off $C$, the projected $d$-th power pairs nonnegatively with every admissible $f$.
  - For an actual positive-dimensional representation, reducible or not, `representation_threshold` and `canonical_threshold` produce some $0\le\gamma<1$.
  - `image_abelian_threshold`, `positive_faithful_slice` and `all_abelian_image_tests` work on the faithful image. There, abelian induced-character tests give the margin, and the matching nonzero slice is strictly positive.

  [Class functions](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L287-L293) · [Representation](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L507-L515) · [Canonical](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L610-L616) · [Faithful image](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1102-L1113) · [Strict slice](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1138-L1147) · [All abelian tests](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1438-L1446)
- **Boundaries and the Euler factor.**
  - `sign_image_even_boundary` and `faithful_sign_zero_pair`: the faithful sign character of $\mathbb Z^\times$ pairs to zero with its projected square.
  - `sign_not_projected_induction` gives the sign obstruction on the actual $S_5$.
  - `scalar_frobenius_factor` specializes the archive's `IsEulerFactor` at a scalar Frobenius to $(1-za)$ raised to the dimension of the inertia invariants.

  [Sign boundary](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1478-L1481) · [Zero pair](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1509-L1511) · [On $S_5$](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L690-L693) · [Euler factor](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1412-L1418) · [Archive `IsEulerFactor`](../../statements_only/statements_only/ArtinHolomorphy.lean#L34-L40)

**The icosahedral cone model.** The characters are ordered $3a,3b,4,5$.

- **$A_5$ thresholds.**
  - `step` is the fusion recurrence.
  - `cutoff` stores $[4,4,2,1]$ for the entire cone and $[4,4,1,1]$ for the projected cone.
  - `combine` and `InCone` give five irredundant nonnegative columns per cone.
  - `primal_iff_dual` is the exact Farkas alternative.
  - `sharp_threshold` and `sharp_entire_and_projected` prove that the cut-off is the least positive tail threshold of `reducedPower`.

  [Recurrence and cut-offs](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1529-L1537) · [Least threshold](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1652-L1654) · [Columns](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1731-L1736) · [Farkas](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1742-L1743) · [Reduced powers](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1792-L1793) · [Four thresholds](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1803-L1804)
- **Binary doublets.**
  - `spin` holds the two doublet fusion matrices, and `columns` the 20 reduced inductions.
  - `InCone` uses a common positive denominator.
  - `spin_tail` puts every power from 12 on in the cone.
  - `separator` and `spin_eleven` reject power 11.
  - `sharp_spin_threshold` gives threshold 12 for both doublets.

  [Spin matrices](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1829) · [Columns and cone](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1834-L1839) · [Tail](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1900) · [Power 11](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1912-L1914) · [Threshold 12](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1927-L1928)
- **Compensation.**
  - In the raw tests `a5Raw` and `binaryRaw`, a simple $3a$ pole with zero base order forces at least two compensating zeros. Both $(0,-1,1,1,0)$ and $(0,-1,1,0,1)$ attain that bound.
  - A $2a$ pole in the binary table forces at least one.
  - The witness $(0,-1,1,0,1)$ survives every tensor word of length at least two (`nonlinear_words`) and every $\mathrm{Sym}^d$ with $d\ge2$ (`symmetric_powers`).

  [Raw tests](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1937-L1954) · [Minimum two](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2002-L2003) · [Attainers](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2006-L2008) · [Minimum one](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2014-L2015) · [Binary attainer](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2018-L2020) · [Pole](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1663-L1665) · [Words](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1682-L1683) · [Symmetric powers](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2561-L2562)
- **Self-squares.**
  - `tables_self_dual` and `critical_self_squares`: in the two self-dual tables, nonnegative self-squares and zero base order remove every negative coordinate.
  - `all_reducible_squares` gives $b(\rho)+b(\bar\rho)\ge0$ in any based representation semiring with base regularity.
  - `no_self_dual_pole` gives $b(\rho)\ge0$ for self-dual $\rho$.
  - `cyclic_three_counterexample` is the boundary: on $C_3$ the order vector $(0,-1,1)$ vanishes on every square (`cyc3_all_squares`).

  [Self-dual tables](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2045-L2047) · [Critical squares](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2084-L2088) · [Reducible squares](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2583-L2586) · [Self-dual pole](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2597-L2600) · [$C_3$ squares](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2607-L2610) · [$C_3$ counterexample](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4162-L4164)

**What is tied to the actual groups.**

- **The deleted permutation character.** `A5` is Mathlib's `alternatingGroup (Fin 5)`, and `point_stabilizer_is_A4` identifies its point stabilizer. `four_eq_induced_minus_one` proves that the fixed-point count minus one, computed from the action, equals the induced trivial character minus one. It is the one character that Lean computes from a group action. No theorem identifies it with the tabulated row of degree 4. [Groups](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1690-L1694) · [Deleted permutation character](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L1715-L1718)
- **The two tables.**
  - `alternatingElement` enumerates the 60 even permutations from encoded swap words, and `binaryElement` the 120 elements of `SL(2, ZMod 5)` from encoded matrices.
  - `a5_class_iff` and `sl_class_iff` prove, by `decide +kernel`, that the encoded class tags are exactly conjugacy.
  - `a5Character` and `slCharacter` read the tabulated values `a5Values` and `slValues` through these tags. The values lie in `Golden` $=\mathbb Z[\varphi]$.
  - `a5_tensor_values` and `sl_tensor_values` prove that pointwise products decompose by the fusion tables.
  - `a5_orthogonal` and `sl_orthogonal` prove the orthogonality relations over the actual groups.

  [Golden](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2105-L2106) · [Even permutations](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2135-L2136) · [Matrices](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2244) · [$A_5$ classes](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2186-L2187) · [$\mathrm{SL}_2(5)$ classes](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2311-L2312) · [$A_5$ table](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2201-L2210) · [$\mathrm{SL}_2(5)$ table](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2326-L2339) · [Tensor values](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2212-L2214) · [Binary tensor values](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2341-L2343) · [Orthogonality](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2218-L2219) · [Binary orthogonality](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2347-L2348)
- **Real class functions.**
  - `goldenReal` sends $\varphi$ to $(1+\sqrt5)/2$.
  - `actual_projected_powers` proves that the mean-removed $d$-th power of each real table character, on the 60 actual elements, is the reduced class function of `reducedPower`.
  - `actual_power_threshold` restates the cut-offs for these class functions. Its cone `a5ColumnCone` is the image of the encoded columns.
  - `actual_pole_coordinates` computes the pole vector's coordinates by orthogonality.

  [Golden embedding](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2362-L2365) · [Projected powers](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2417-L2419) · [Actual thresholds](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2435-L2440) · [Pole coordinates](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2451-L2453)

**Qualifications.**

1. **Tabulated, not constructed.** Orthogonality on the actual group shows that the 5 (respectively 9) tabulated functions are an orthonormal basis of the class functions. Together with the fusion tables, they behave like a character table. Lean neither constructs representations affording them nor proves that they are characters. The author's List A says so: "The construction of all complex irreducible representations with these tabulated characters is a further identification". The deleted permutation character is computed from the action, but no theorem connects it to the table. [Author List A](astra_w19_m96_analytic_e12_torsors_z5_sumproduct_lean.md#L24)
2. **Encoded columns.** The cone columns are encoded tables: `combine`, `Binary.columns`, `a5Raw` and `binaryRaw`. Lean proves the Farkas alternative and the threshold certificates for these tables. It does not prove inside #96 that the columns are the induced characters of subgroups. For that identification the author reports two standalone Lean checks, and the repository has the author's tracked Python checker `astra_w19_universal_analytic_tensor_stabilization_check.py`. Neither is part of #96's kernel content, and this audit did not rerun them.
3. **Independent identification.** The auditor recomputed every table exactly, with SymPy 1.14.0: Burnside–Dixon character tables, every subgroup, every linear character, induced columns and an exact rational simplex. The recomputation confirms:
   - the encodings enumerate 60 and 120 distinct elements of the actual groups;
   - the class tags are constant on the 5 and 9 conjugacy classes and separate them;
   - every tabulated row is exactly one genuine irreducible character, bijectively, and the fusion tables are the genuine tensor decompositions;
   - over all 59 subgroups of $A_5$ and all 76 of $\mathrm{SL}_2(5)$, with all linear characters, the raw columns are exactly the 17 rows of `a5Raw` and the 32 of `binaryRaw`;
   - the 8 entire and 15 projected $A_5$ columns and the 20 binary columns are as encoded;
   - the least tail thresholds, recomputed for $d\le30$, are $[4,4,2,1]$, $[4,4,1,1]$ and 12 for both doublets, with 11 outside;
   - the compensation minima, recomputed over a bounded box of orders, are 2 and 1.

   The `--selftest` mutation tests show that the recomputation rejects an altered table entry, cut-off, raw inequality and spin entry. The identification of the tables with the groups is therefore computed evidence, not kernel-checked. [Finite-group checks](../checks/opus55_gateb_audit33_m96_check.py#L1280)
4. **Thresholds, not values.** For actual representations the module proves only that some $\gamma<1$ exists; it does not compute $\gamma$. The thresholds concern pairings in a finite cone model. They do not realize an order vector as an Artin divisor, and they do not continue an Euler product. The author's List A says so. [Author List A](astra_w19_m96_analytic_e12_torsors_z5_sumproduct_lean.md#L23)
5. **Non-self-dual pairs.** The square test sees only $b(\rho)+b(\bar\rho)$, so a non-self-dual pair escapes it, as the $C_3$ counterexample shows. `no_self_dual_pole` needs self-duality. This is sound and recorded by the author.

**Consumer boundaries.** The consumer adds these boundary theorems:

- the nonlinear witness keeps its simple pole;
- the third power of $3a$ fails the entire cone while the fourth passes;
- the encoded 4 at $d=1$ is rejected by the entire cone and accepted by the projected cone;
- both compensation bounds are sharp;
- both doublets stop at 12.

[Boundaries](Wave19_M96_Consumer.lean#L1521-L1549) · [Doublets](Wave19_M96_Consumer.lean#L1618-L1619)

### 9.2 Block 2 — twelvefold $E^{12}$ Faltings height: PASS + QUALIFY

**Archimedean multiplicativity.** These results hold on the archive's own `TopFormModel` and `archSqNorm`:

- **Product charts.** A `ProductChart` is an $L$-algebra isomorphism of coordinate rings that matches coordinates and coefficients. With AE-measurable densities it gives `density_product` and `archSqNorm_step`, and hence `archSqNorm_power` and `archSqNorm_prodModel`. [Product chart](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2635-L2640) · [Densities](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2703-L2704) · [One step](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2715-L2718) · [Towers](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2738-L2743) · [Chart atlas](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2894-L2898) · [Archive `archSqNorm`](../../statements_only/statements_only/LangSilvermanConjecture.lean#L30-L33)
- **Affine models.** `affineModel` builds the archive's literal top-form record from an affine finite-type domain with a transcendence basis. For it, `affine_product_norm` multiplies the norms, using the measurability from `density_measurable`. [Affine model](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L2981-L2983) · [Affine product](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3029-L3030)
- **Twelve copies.** `IntegralAfterFieldChange m` says that $m.\mathrm{ring}\otimes_LU$ is a domain for every field $U/L$. Under it, `tensorPowerModel` builds the tensor chart at every stage, and `twelvefold_arch` gives $\mathrm{archSqNorm}$ of the twelvefold $=(\mathrm{archSqNorm})^{12}$. [Integrality](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3041-L3042) · [Tensor powers](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3052-L3057) · [Twelvefold](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3063-L3064)

**Twelfths and the two curves.**

- **The exponent.**
  - `exact_twelfths`: $\lceil dn/12\rceil=dn/12$ for all $n\in\mathbb Z$ if and only if $12\mid d$.
  - `least_universal_exponent` is `IsLeast {d | 6 ≤ d ∧ …} 12`. The guard $6\le d$ only excludes $d=0$, which satisfies the identity trivially. The least positive exponent is also 12.
  - `sixfold_rounding`: the defect at six is $1/2$ exactly for odd $n$.

  [Twelfths](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3073-L3074) · [Least exponent](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3086-L3087) · [Sixfold](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3091-L3092)
- **The dyadic curve.** `e0` is $y^2=x^3-2x$, with $\Delta=2^9$ and $c_4=96$ (`e0_invariants`). `e0_slope` computes the dyadic drop $v_2(\Delta)-\max(0,-v_2(c_4^3/\Delta))=9$, a slope of $9/12=3/4$. `e0_at_two` gives $\lceil6\cdot3/4\rceil=5>9/2$, while $12\cdot3/4=9$. [Dyadic curve](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3331-L3337) · [Rounding at two](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3105-L3106)
- **Type II at five.** `typeIIAtFive` is $y^2=x^3+5$, with $\Delta=-10800$, $c_4=0$ and $v_5(\Delta)=2$, a slope of $2/12=1/6$. `two_curve_denominators` shows that clearing both $3/4$ and $1/6$ forces $12\mid d$. [Type II](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4176-L4179) · [Two denominators](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4187-L4188)

SymPy confirms every figure above: the twelfths for $d\le240$, the invariants, the drops, the two denominators and the defect pattern.

**The literal lattice over the ground field.**

- **Ground branch.** `Admissible w W` describes valuation subrings $W$ of $K$ that are compatible with $w$ on $L$ and have bounded denominators. `cost m w` is $\sup_W$ of the infimum of `logNormSet`. It is the ground branch ($L'=L$) of the archive's `finLogNorm`, which takes a further infimum over all finite extensions. [Admissible and cost](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3155-L3161) · [Archive `finLogNorm`](../../statements_only/statements_only/LangSilvermanConjecture.lean#L75-L84)
- **Ceilings.**
  - `literal_ceiling` gives cost $=\lceil gs\rceil\log Nw$ under a cover and a sharp functional.
  - `DeterminantBounds` is an upper determinant cover plus a lower divisor. Under it, `literal_determinant_ceiling` shows that a ground scalar $b\ne0$ lies in the literal archive `InLogLattice` at every admissible $W$ if and only if $\lceil gn/12\rceil\le-\mathrm{placeOrder}_w(b)$.

  [Ceiling](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3165-L3175) · [Determinant data](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3434-L3444) · [Upper cover](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3458-L3462) · [Literal cut](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3490-L3494)
- **The $E_1$ field.** For Module #95's $E_1$ field at tensor degree one, `e1_degree_one` and `e1_all_valuations` give the all-valuation scalar cut-off $\lceil d/2\rceil$ for $d\ge6$, in the literal archive predicate. [Degree one](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3195-L3196) · [All valuations](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4136-L4141)

**Twelve copies at the finite places.**

- **Local equality.** Take a 12-dimensional model with an upper cover. Component divisors (`geometric_twelvefold`), vertical frames (`twelvefold_from_frames`) or prolonged frames (`fixed_twelve_at_place`) then give `finLogNorm w = cost w` $=n\log Nw$: the archive's extension infimum equals its ground value. Under its factorization and regularity hypotheses, `vertical_integrality` shows that the determinant coordinate of every logarithmic wedge is integral; this is the author's lower bound on every rational logarithmic tuple. [Components](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3692-L3695) · [Vertical frames](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3805-L3811) · [Prolonged frames](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4094-L4097) · [Integrality](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3730-L3733)
- **Global formula.** `global_twelvefold` and `tensor_power_global_height` write the archive's `relFaltingsHeight` of the twelvefold through these ground values and $12\log$ of the one-copy archimedean norm. [Global formula](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3350-L3362) · [Tensor-power height](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3703-L3711) · [Archive height](../../statements_only/statements_only/LangSilvermanConjecture.lean#L86-L91)
- **The height identity.** `twelvefold_fixed_relative_height` takes six hypotheses:
  - `integral`, geometric integrality of the one-copy model;
  - `unit`, a uniformizer at every place;
  - `ground`, an `UpperDeterminantCover` of the twelvefold at every place;
  - `frames`, its `ProlongedFrames` at every place;
  - `upper`, an `AttainedCover` of the one-copy model with value $(n_w/12)\log Nw$;
  - `lower`, `ProlongedFrames` of the one-copy model.

  Under these, the twelvefold's `fixedRelativeHeight` equals $12\cdot$`one.relFaltingsHeight`. The theorem is proved through `fixed_height_power`. [Fixed height](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4054-L4055) · [Power law](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4063-L4067) · [Height identity](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4108-L4115) · [Attained cover](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4012-L4023) · [Prolonged frames](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L3941-L3954)

**Qualifications.**

1. **The hypotheses are never discharged.** No stored declaration of #96 or the consumer constructs a `TopFormModel`. `UpperDeterminantCover`, `DeterminantBounds`, `ComponentDivisors`, `VerticalFrames`, `ProlongedFrames`, `AttainedCover` and `IntegralAfterFieldChange` occur only as definitions and hypotheses. The finite-place results are therefore conditional for every elliptic curve, every reduction type and every place. The author's List A says so: "Constructing these data for every elliptic curve, every reduction type and every place remains a geometric obligation". [Author List A](astra_w19_m96_analytic_e12_torsors_z5_sumproduct_lean.md#L25)
2. **Which height.** The theorem is about `fixedRelativeHeight`, built from the ground-branch `cost`. The archive's `relFaltingsHeight` is built from the extension infimum `finLogNorm`. The auditor's consumer proves the same identity for the archive height under the same hypotheses (§8): `fixed_twelve_at_place` gives `finLogNorm = cost` at every place of the twelvefold, so the two heights coincide there. The author's wording, "the twelvefold fixed-field relative height equals twelve times the archive one-factor relative height", is accurate.
3. **`upper` presupposes the one-copy value.** `AttainedCover one w` $((n_w/12)\log Nw)$ asserts that a single admissible extension attains the fractional one-copy value. Together with `lower`, it pins `one.finLogNorm w` to $(n_w/12)\log Nw$. The theorem turns known one-copy local values into the integral twelvefold value; it does not compute them.
4. **The unconditional part.** These carry no geometric hypothesis:
   - `exact_twelfths`, `least_universal_exponent` and `sixfold_rounding`;
   - the `e0` facts, `typeII_slope` and `two_curve_denominators`;
   - `e1_all_valuations`;
   - `twelvefold_arch`, given `IntegralAfterFieldChange`.

   The two curves enter only through Weierstrass arithmetic. No Néron model or semistable reduction is computed.
5. **Elaboration options.** `archSqNorm_step` carries `set_option backward.isDefEq.respectTransparency false in` (L2715). It affects elaboration only, and the kernel replay passed.

**Consumer boundaries.** The consumer adds `e0_odd_at_two`, `negative_slope`, `e1_six_and_seven` and `two_actual_slopes_exclude_six`. The last one shows that exponent 6 cannot clear the two actual slopes. [Boundaries](Wave19_M96_Consumer.lean#L1571-L1584) · [Two slopes](Wave19_M96_Consumer.lean#L1627-L1629)

### 9.3 Block 3 — torsors and mixed-Raynaud stabilization: PASS + QUALIFY

**What is proved.**

- **The shear.** `shear` uses only the two torsor identities. It sends $(t_0,\dots,t_m)$ to $(t_0,(t_j-t_0)_j)$ and is an equivalence $T^{m+1}\simeq T\times E^m$, even when $T$ has no point. `abelianShear` is the same map for Mathlib's `AddTorsor`, and `shear_natural` gives naturality. [Shear](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4210-L4216) · [Abelian shear](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4218-L4220) · [Naturality](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4222-L4226)
- **Determinant one.** `jacobian_one`: the block unipotent Jacobian has determinant 1. `wedge_lattice_preserved` and `shear_log_lattice` show that alternating maps, and with them the literal archive `InLogLattice`, are invariant under the row shear. [Jacobian](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4228-L4233) · [Wedge](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4258-L4261) · [Log lattice](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4328-L4331)
- **Over the base.** `productIso` works in any category with finite products. `archiveTorsorPower` takes the archive's `AbelianVariety L` and an object $T$ over $\mathrm{Spec}\,L$ with an action isomorphism $A\times T\cong T\times T$ over the second factor. It gives $T^{m+1}\cong T\times A^m$ with no rational point. [Categorical shear](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4343-L4347) · [Archive torsor power](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4461-L4463) · [Archive `AbelianVariety`](../../statements_only/statements_only/LangSilvermanConjecture.lean#L105-L109)
- **Cost.** `torsor_wedge_cost` derives $b=a+ms$ from a lift and a generic comparison of sup–inf costs. [Torsor cost](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4478-L4486)
- **Stabilization.** `raynaudBudget u e eK v Np` is $(u-1)+N_p\,e(e-1)\max(1,u\,e_Kv)$.
  - `mixed_raynaud_index` bounds the least stabilization index by $(e-1)+N_p\,e(e-1)\max(1,e\,e_Kv)$.
  - `semistable_torsor` gives $\alpha(m+1)=a+ms$ from the budget on, and $\alpha(d)-ds\to a-s$.
  - The supporting results are `mixed_budget_covers`, `mixed_index_bound`, `tame_index_one` and `tame_stabilization`.
  - `mixed_dyadic_examples` evaluates the budget at 17 and 5,383, and SymPy confirms both values.

  [Budget](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4281-L4284) · [Index bound](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4293-L4296) · [Tame index](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4306-L4308) · [Examples](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4318-L4319) · [Mixed index](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4413-L4421) · [Tame stabilization](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4437-L4442) · [Semistable torsor](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4504-L4512)

**Qualifications.**

1. **Order-theoretic.** The cost and index theorems are about index types and real-valued functions. `supremum`, `generic`, `interpolate`, `descend` and `lift` are hypotheses. No Néron or Raynaud model, no torsor valuation and no actual $N_p$ is constructed. The author's List A says so: "Obtaining those data and $N_p$ from the Néron and Raynaud models of every input torsor remains outside the kernel result". [Author List A](astra_w19_m96_analytic_e12_torsors_z5_sumproduct_lean.md#L26)
2. **Dimension-free by interface.** The bound has no dimension parameter because the hypotheses are stated per index $m$ with constants that do not depend on dimension. SymPy confirms that the printed bound is `raynaudBudget e e eK v Np`, with no dimension variable. Whether real torsors satisfy the interpolation estimate with such constants is the open geometric input.
3. **No torsor is constructed.** `archiveTorsorPower` takes the action isomorphism and its compatibility as inputs.
4. **Truncated subtraction.** `raynaudBudget` subtracts in ℕ, so `u - 1` and `e - 1` are 0 at 0. The theorems assume $1<e$.

**Consumer boundaries.**

- `affine_shear_integer` sends $(7,11,-1)$ to $(7,(4,-8))$.
- `index_independent_of_dimension` evaluates the budget at 17, 5,383 and 9.
- `orientation_rank_four` restates `jacobian_one` (§6.1).

[Boundaries](Wave19_M96_Consumer.lean#L1558-L1569)

### 9.4 Block 4 — `Z5` localization and sum–product: PASS + QUALIFY

`Z5` is the project's label for the Wave 1 carrier problem (B20–B22). It does not mean $\mathbb Z/5$.

**Localization.**

- **The exact sequence.** `multiples n` is $n\mathbb Z$, and `within g n` is $g\mathbb Z\cap n\mathbb Z$ as a submodule of $g\mathbb Z$. For $g\mid h\mid U$, `lattice_sequence` and `integral_short_exact` give the exact sequence $0\to h\mathbb Z/U\mathbb Z\to g\mathbb Z/U\mathbb Z\to g\mathbb Z/h\mathbb Z\to0$. The proof goes through Module #95's `four_lattice_exact`. [Lattices](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4572-L4573) · [Sequence](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4575-L4580) · [Short exact](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4676-L4679)
- **Indices.** `quotient_card` gives $\#\bigl(g\mathbb Z/(g\mathbb Z\cap U\mathbb Z)\bigr)=U/g$. `index_factorization`, `branch_indices` and `modular_degree` give $U/g=(h/g)(U/h)$ and the degree identity. [Quotient size](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4643-L4644) · [Factorization](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4651-L4656) · [Branch indices](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4587-L4589) · [Degree](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4602-L4604)
- **The localization bound.** `abc_localization` takes four estimates:
  - `growth`: $N^{1+\delta}\le c$;
  - `upper`: $\mathrm{comp}\cdot\mathrm{old}\le C_1c^{\varepsilon}$;
  - `lower`: $C_2Nc/(\log c)^2\le m$;
  - `factorization`: $m=\mathrm{comp}\cdot\mathrm{old}\cdot\mathrm{newIndex}$.

  From them it derives $(C_2\eta^2/C_1)\,N^{2+\delta-(1+\delta)(\varepsilon+2\eta)}\le\mathrm{newIndex}$. SymPy confirms the exponent identity. [Localization bound](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4608-L4613)

**Quartic counts and sum–product.**

- **The hypothesis.** `QuarticBound F G` says that every finite set of affine points of $\alpha z_1^4-\beta z_2^4=t$, with $\alpha,\beta,t\ne0$, has at most $G$ points. [Quartic bound](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4703-L4705)
- **The deduction.** `quartic_collision`, `energy_bound` and `fifth_product` lead to `asymmetric`. For nonempty $A,B,C$ with $0\notin A$, $0\notin C$ and $\#A,\#B,\#C\le N$, it gives $\min\bigl(\#A\,\#B/\#(A+B),\ \#A\,\#C/\#(AC)\bigr)\le K_GN^{10/11}$, where $K_G=\max(2,(32G)^{1/11})$. [Collisions](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4709-L4711) · [Energy](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4762-L4763) · [Fifth product](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4801-L4802) · [Loss and constant](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4816-L4819) · [Asymmetric](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4841-L4844)
- **Growth.** `balanced` gives $K_G^{-1}\,\#A^{12/11}\le\max(\#(A+A),\#(AA))$. The related forms are `strict_alternative`, `manyfold_growth` (with $(\#A/2)^{12/11}$ for $h$-fold operations) and `projective_sum_product`. [Balanced](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4883-L4885) · [Strict alternative](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4993-L4997) · [Many-fold](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L5088-L5091) · [Projective](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L5051-L5056)
- **The archive bridge.** `quartic_bound_of_uniform` derives `QuarticBound F (degreeBound (3+[F:ℚ]))` from `UniformMordellCount.Statement` and `QuarticModels F`.
  - From it come `degree_quartic_bound`, `uniform_three_sets` and `uniform_twofold_archive`. The last uses the archive's `sums 2` and `prods 2`.
  - `QuarticCharts` gives `QuarticModels` through `models_of_charts`, using `pointsOfAffineChart` and `quartic_adjoint_dimension`. The result is `uniform_from_quartic_charts`.

  [Quartic models](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4908-L4911) · [Uniform Mordell bridge](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4913-L4915) · [Three sets](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4963-L4968) · [Twofold archive](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4971-L4975) · [Charts](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L5168-L5175) · [Uniform from charts](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L5181-L5183) · [Archive `Statement`](../../statements_only/statements_only/UniformMordellCount.lean#L62-L71)

**Qualifications.**

1. **`abc_localization` is arithmetic on hypotheses.** All four estimates are hypotheses, and no infinite ABC-failure family is constructed. The author's List A says so. The consumer's `localization_log_loss` instantiates the bound. [Author List A](astra_w19_m96_analytic_e12_torsors_z5_sumproduct_lean.md#L27) · [Instance](Wave19_M96_Consumer.lean#L1607-L1610)
2. **Conditional on `QuarticBound`.** Every sum–product exponent depends on `QuarticBound F G`. Over a number field the module derives it only from the archive's `UniformMordellCount.Statement`, an open conjecture that five theorems take as a hypothesis. That derivation also needs `QuarticModels` or `QuarticCharts`, which are never discharged. Elsewhere the bound is assumed directly, or in `projective_sum_product` as a projective point count. The $10/11$ and $12/11$ results over number fields are therefore conditional on Uniform Mordell plus chart data. The auditor's `QuarticBound (ZMod 5) 25` (§8) shows the hypothesis is satisfiable over a finite field. The consumer's `zero_fibre_bound_impossible` shows that $G=0$ is impossible over $\mathbb Q$. [Zero fibre](Wave19_M96_Consumer.lean#L1593)
3. **A slack constant.** The private `exponent_bound` concludes $T^{11}\le32GN^{10}$. Its hypotheses already give $T^{10}(T-1)\le GN^{10}$, and with $T\ge2$, $T^{11}\le2GN^{10}$; SymPy checks the last step. The 32 is therefore slack, which is harmless. [Exponent bound](../lean_direct/Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.lean#L4821-L4826)
4. **The Elekes calibration is recorded correctly.** Fable's report at `a02aeb2` checks the deduction and then observes that its conclusion does not need the premise. [Fable §2.1](fable_audit_w19_6p2_four_chasms.md#L106-L116) · [Fable table](fable_audit_w19_6p2_four_chasms.md#L118-L124)
   - The deduction is $T^{10}(T-1)\le16GN^{10}$, so $T\le K_dN^{10/11}$.
   - Elekes's incidence bound gives $T^4\le27C^3N^3$, that is $T\le(3C)^{3/4}N^{3/4}$, unconditionally over every number field, with growth $\gg N^{5/4}$.

   SymPy confirms $(27C^3N^3)^{1/4}=(3C)^{3/4}N^{3/4}$, $3/4<10/11$ and $5/4>12/11$. The author report records this correctly, and nothing is overclaimed:
   - List A says that the Elekes argument "already gives $T\ll N^{3/4}$ and twofold growth $\gg N^{5/4}$ unconditionally", and that the first nontrivial printed clause, $n=1$, "remains open".
   - The Gate C row says: "The unconditional Elekes exponents $3/4$ and $5/4$ are stronger. The quartic deduction transfers no strength to the printed Erdős–Szemerédi endpoint."

   [Author Gate C](astra_w19_m96_analytic_e12_torsors_z5_sumproduct_lean.md#L36) · [Author comparison](astra_w19_m96_analytic_e12_torsors_z5_sumproduct_lean.md#L38)
5. **The archive's `ErdosSzemeredi`.**
   - The archive's clause at $n$ asks for loss below $N^{1/(n+1)}$, an exponent of at most $1/2$ for $n\ge1$; both $10/11$ and $3/4$ are weaker. [Archive clauses](../../statements_only/statements_only/ErdosSzemeredi.lean#L43-L52)
   - No stored type of #96 mentions `ErdosSzemeredi.Statement` or its clause predicates. The five declarations that mention the archive use only its `sums` and `prods`.
   - `SumProductWith` requires $0\notin A$ and $0\notin C$ but not $0\notin B$, matching `asymmetric`. The consumer's `zero_allowed_in_middle` exercises $0\in B$. [Zero in the middle](Wave19_M96_Consumer.lean#L1604)

**Consumer boundaries.** `branch_nontrivial` checks $60/3=(12/3)(60/12)$ and a modular degree of 40 at $g=3$, $h=12$, $U=60$. `actual_lattice_sizes` computes the actual quotient sizes 20 and 5. [Branch indices](Wave19_M96_Consumer.lean#L1588-L1591) · [Quotient sizes](Wave19_M96_Consumer.lean#L1632-L1634)

## 10. Author-report reconciliation

- **Counts.** The author's 1,025/721/87,145 for #96 and 780/775/87,881 for the consumer agree with the toolkit and with the independent walker. Both objects are byte-identical to the author's (`dede9d09…`, `08369955…`).
- **Timings.** The author's compile times are 55.093 s and 10.294 s. They agree with this audit's strict compiles to within 5%: 55.25 s and 57.587 s for #96, 10.204 s and 10.373 s for the consumer. The author's replay times, 34.677 s and 5.979 s, are longer than this audit's 31.303–33.247 s and 4.114–4.623 s; the author notes that some phases overlapped. [Author timings](astra_w19_m96_analytic_e12_torsors_z5_sumproduct_lean.md#L74-L75)
- **Coverage.** These claims hold at the stated level:
  - "203 named public theorems" holds at the source level.
  - "551 public stored signatures" counts the non-private theorem constants: 244 kernel-public and 307 auxiliary (§6.1).
  - The consumer proves the claimed 20 boundary theorems.

  [Author coverage](astra_w19_m96_analytic_e12_torsors_z5_sumproduct_lean.md#L81)
- **Scans.** "Each union was exactly {propext, Classical.choice, Quot.sound}" holds, as do the zero counts and "Neither source invokes `native_decide`". The independent walker and the token census (12 `decide +kernel`, 0 `native_decide`) confirm them. [Author scans](astra_w19_m96_analytic_e12_torsors_z5_sumproduct_lean.md#L77)
- **Anchors.** The report has 86 relative links, 73 of them with line anchors.
  - 67 anchors land on Lean declarations. One lands on a Python `def` in the toolkit (L537, `audit_source`).
  - Two land on appropriate places in Fable's report: the heading of its §2.1 (L106) and the incidence paragraph (L112).
  - Three are minor nits. Fable L119 is the separator row of a table whose header is L118. `STRENGTH_LEDGER.md#L13` is the blank line between the anchor heading (L12) and the anchor table (L14), the same nit as in Audit #32. Module L1938 is the first body line of `a5Raw`, whose header is L1937.

  [Spec stage](../checks/opus55_gateb_audit33_m96_check.py#L1849)
- **Historical sentences.** Two sentences describe the author's validation checkout, the pin's parent, rather than the pin:
  - L3 says that "the mathematical pin contains 95 tracked Lean modules" and that the module is an "untracked … candidate";
  - L94 says that "At delivery Git lists all four files as untracked".

  At the pin, Module #96 is tracked and `attacks/lean_direct` holds 96 modules. Both sentences are accurate for the delivery moment and stale at the pin. [Author L3](astra_w19_m96_analytic_e12_torsors_z5_sumproduct_lean.md#L3) · [Author L94](astra_w19_m96_analytic_e12_torsors_z5_sumproduct_lean.md#L94)
- **Lists.** List B's nine rows and List A's five rows accurately describe the stored theorems. §9 adds these sharpenings:
  - the representation and column qualifications of Block 1;
  - which height the identity is about, and the auditor's corollary;
  - the presupposition in `upper`;
  - the interface reading of "dimension-free";
  - the slack constant.
- **Supplementary checks.** The author's standalone Lean checks report 59, 9, 23 and 17 for $A_5$ and 76, 12, 47 and 32 for $\mathrm{SL}_2(5)$: subgroups, conjugacy representatives, linear characters and distinct raw columns. They are not deliverables of #96 and were not rerun here. The auditor's independent recomputation reproduces the subgroup counts 59 and 76 and the raw-column counts 17 and 32. [Author supplementary checks](astra_w19_m96_analytic_e12_torsors_z5_sumproduct_lean.md#L61-L64)

## 11. Gate C

**Zero conjectural anchors.**

- No closure contains an archive `.statement` or any constant named `statement`.
- No stored type matches any of the 2,112 arrow patterns between archive statements.
- No stored declaration has an archive `Statement` or its negation as its type (44 scans).
- The axiom union is the standard three.
- `UniformMordellCount.Statement` occurs only as a hypothesis, in five theorems of Block 4. Those results are conditional on an archive conjecture and prove none.

No result of #96 is an arrow to or from ABC, Axiom D, ERH, Artin, Dedekind or the geometric anchors, so no anchor moves: 0/6. [Anchors](../../STRENGTH_LEDGER.md#L14-L21)

**The author's Gate C table is accurate.**

- **ANCHOR-ARTIN and ANCHOR-DED.** #96 proves statements about cone models and order vectors. The remaining endpoints are global entirety, the arithmetic realization of an order vector and the degree-one quintic quotient. `ARTIN-A5-PAIR` (pair holomorphy) and `DED-A5-RHO4` stay open. `scalar_frobenius_factor` specializes an archive Euler factor; it says nothing about entirety. [ARTIN-A5-PAIR](../../STRENGTH_LEDGER.md#L19) · [DED-A5-RHO4](../../STRENGTH_LEDGER.md#L20)
- **GEOM-INTERFACE.** #96 gives conditional interfaces: the twelvefold law, the literal ceilings and the torsor stabilization. A uniform construction of the local geometric data is still missing. [GEOM-INTERFACE](../../STRENGTH_LEDGER.md#L21)
- **ANCHOR-ABC and ANCHOR-AXD.** `abc_localization` is arithmetic on hypotheses. [ABC](../../STRENGTH_LEDGER.md#L16) · [Axiom D](../../STRENGTH_LEDGER.md#L17)
- **Uniform Mordell and Erdős–Szemerédi.** These are not among the six anchors. The deduction is conditional and calibrated honestly against Elekes (§9.4).

**Ledger.** At HEAD the ledger equals the pin. Its v21 section records 94/95 with Audit #32 pending; after Audits #32 and #33 the census is 96/96. [v21 census](../../STRENGTH_LEDGER.md#L76)

## 12. List A — qualifications

1. **Tabulated characters.** The $A_5$ and $\mathrm{SL}_2(5)$ characters are tabulated values read through kernel-checked class tags. They are orthonormal, and their tensor products are verified on the actual groups. No representation affording them is constructed, except for the deleted permutation character (§9.1).
2. **Encoded columns.** The cone columns are encoded tables. Their identification with induced characters rests on the auditor's exact recomputation: computed evidence, not kernel-checked.
3. **Thresholds exist but are not computed.** For actual representations only the existence of $\gamma<1$ is proved. All threshold statements concern the finite cone model, not $L$-functions.
4. **Height hypotheses are never discharged.** No `TopFormModel`, determinant cover, frame or attained cover is constructed. Every finite-place height statement is conditional (§9.2).
5. **Ground-branch `cost` versus the archive's `finLogNorm`.** The identity is stated for `fixedRelativeHeight`. The auditor's corollary transfers it to the archive height under the same hypotheses.
6. **`upper` presupposes the fractional one-copy value.** The theorem does not compute it.
7. **Torsor costs are order-theoretic.** The geometric comparisons are hypotheses, and "dimension-free" is a property of the interface (§9.3).
8. **`abc_localization` assumes all four estimates.**
9. **Sum–product is conditional.** It assumes `QuarticBound`, which the module obtains from `UniformMordellCount.Statement` plus chart data. It is weaker than the unconditional Elekes exponents, and it transfers no strength to `ErdosSzemeredi` (§9.4).
10. **Harmless slack.** The 32 in `exponent_bound` is slack, and the guard $6\le d$ in `least_universal_exponent` only excludes $d=0$.
11. **Elaboration options.** These options govern elaboration only, and the kernel replay passed:
    - `set_option maxRecDepth 8192` (L2101);
    - `maxRecDepth 4096` and `maxHeartbeats 1400000` (L2460–L2461), with the heartbeat value below the walker's cap of 1,600,000;
    - `backward.isDefEq.respectTransparency false in` (L2715).

    The 12 `decide +kernel` proofs are kernel-checked. [Census](../checks/opus55_gateb_audit33_m96_check.py#L1727)
12. **`autoImplicit`.** #96 does not set `autoImplicit false`. A strict compile with the option inserted after the imports succeeds (82.101 s, exit 0, 0 warnings, 0 errors), so no declaration relies on an auto-bound implicit. The consumer sets the option itself. [Auto-implicit stage](../checks/opus55_gateb_audit33_m96_check.py#L1932) · [Consumer option](Wave19_M96_Consumer.lean#L5)
13. **Four partial `_unsafe_rec` twins.** They have no referrers and lie outside every theorem closure.
14. **Realized lemmas outside the module's namespace.** Seven lie in an archive namespace: three regenerated `congr_simp` lemmas and four definitional `eq_1` lemmas. One, `Finset.addEnergy.congr_simp`, lies in a Mathlib namespace. All are generated and harmless.
15. **Consumer restatements.** Four are reducible-defeq through the consumer's local instances, and one boundary restatement drops universe parameters.
16. **Author-report nits.**
    - The sentences at L3 and L94 describe the delivery moment rather than the pin.
    - Three anchors miss their declaration or content: Fable L119, ledger L13 and module L1938.

## 13. List B — load-bearing verified results

1. **`strict_irreducible_dual`, `regular_mem_interior` and `integral_restriction`.** Strict interiority of the reduced regular character, for genuine representations of every finite group.
2. **`canonical_threshold`, `image_abelian_threshold`, `positive_faithful_slice` and `all_abelian_image_tests`.** Faithful-image thresholds for every positive-dimensional complex representation.
3. **`sharp_entire_and_projected`, `actual_power_threshold` and `four_eq_induced_minus_one`.** The thresholds $(4,4,2,1)$ and $(4,4,1,1)$ for the tabulated $A_5$ characters on the actual group.
4. **`sharp_spin_threshold`, `spin_eleven` and `spin_tail`.** Threshold 12 for both binary doublets.
5. **`a5_raw_simple_pole`, `a5_attainers`, `binary_raw_simple_pole`, `binary_attainer`, `nonlinear_words` and `symmetric_powers`.** Compensation minima 2 and 1, both attained. The witness survives every nonlinear word and symmetric power.
6. **`critical_self_squares`, `all_reducible_squares`, `no_self_dual_pole` and `cyclic_three_counterexample`.** Self-square positivity, and its $C_3$ boundary.
7. **`a5_class_iff`, `sl_class_iff`, `a5_orthogonal`, `sl_orthogonal`, `a5_tensor_values` and `sl_tensor_values`.** The tables are tied to the actual groups.
8. **`twelvefold_arch`, `archSqNorm_power` and `affine_product_norm`.** The archimedean power law on the archive's `archSqNorm`.
9. **`exact_twelfths`, `least_universal_exponent`, `sixfold_rounding`, `e0_at_two`, `e0_slope`, `typeII_slope` and `two_curve_denominators`.** The unconditional twelfths.
10. **`literal_determinant_ceiling`, `fixed_twelve_at_place` and `twelvefold_fixed_relative_height`.** The literal ceiling, and the twelvefold height identity under its hypotheses.
11. **`e1_all_valuations`.** The cut-off $\lceil d/2\rceil$ for #95's $E_1$ field, in the archive predicate.
12. **`shear`, `abelianShear`, `archiveTorsorPower`, `jacobian_one` and `shear_log_lattice`.** $T^{m+1}\cong T\times A^m$ without a rational point, with determinant one, preserving the archive lattice.
13. **`mixed_raynaud_index`, `semistable_torsor`, `tame_stabilization` and `mixed_dyadic_examples`.** Stabilization within the budget $(e-1)+N_p\,e(e-1)\max(1,e\,e_Kv)$.
14. **`integral_short_exact`, `quotient_card`, `index_factorization` and `abc_localization`.** The `Z5` lattice sequence and the localization bound.
15. **`asymmetric`, `balanced`, `manyfold_growth`, `quartic_bound_of_uniform` and `uniform_from_quartic_charts`.** $10/11$ and $12/11$ from `QuarticBound`, and `QuarticBound` from Uniform Mordell plus charts.

## 14. Corpus status

The pin tracks 96 modules. Audit #32 left 95/95 certified (#1–#95), and this audit adds #96. Every object of the #96 closure that was compiled here and has an Audit #32 digest equals it, and #96 and its consumer pass every Gate-B check. The census is therefore **96/96 pinned modules** through Audit #33. That is **123,612 certified lines and 18,096 certified stored declarations**: Audit #32's 118,426 and 17,071, plus #96's 5,186 and 1,025. The separate consumer is outside the count, as before. The qualifications of earlier audits stand, and #96 adds those of §12.

## 15. Wiki delivery

The repository's publisher is `wiki/tools/submit_inbox.py`, with pinned SHA-256 `997703b9745d72b294dc735fb2d5b9e4c2cb107f8f59d2248c352ef27e763c8b`. The entry was first dry-run against the `entry()` and `markdown()` checks of `validate_wiki.py`. It was then submitted on standard input under agent slug `opus55-audit-33`. The entry is `wiki/inbox/20261212-113234_opus55-audit-33_m96-gateb_971f.md` (16,591 bytes, SHA-256 `c567288c357c51e0827b6fa3704ccb1eba0435160d22689f866ab817b7c29601`). After submission, `uv run --offline --with sympy python3 -B wiki/tools/validate_wiki.py --math` exited 0 in 19 s. Its 13 attack checks passed, and it reported 26 pages, 41 Lean inventory rows, 0 broken internal links, 207 valid ledger/archive pairs and 26 pending entries, with the curator lock absent. The entry adds a pending inbox note.

At HEAD `16deeb9cff65`, no wiki page, `wiki/INDEX.md`, `STATUS.md` or `STRENGTH_LEDGER.md` mentions Module #96, Audit #33 or a 95/95 or 96/96 census. Wiki v21 (commit `0a754b3`) predates Audits #32 and #33:

- its 94/95 census stands in `wiki/INDEX.md` (L3, L184), `STATUS.md` (L5), `STRENGTH_LEDGER.md` (L76) and, under `wiki/pages`, `00-executive-synthesis.md` (L210), `01-executive-summary.md` (L3), `08-lean-inventory.md` (L3, L349), `09-changelog.md` (L401) and B423 of `10-verified-building-blocks.md` (L2232);
- Audit #32 is also mentioned in `01-overview.md` (L3), `01-lean-forensics-catalog.md` (L196), `08-lean-inventory.md` (L353), `09-open-problems-queue.md` (L5, L221) and `12-stage-b-plan-review.md` (L341).

The Audit #32 entry and Astra's #96 entry are pending in `wiki/inbox`. Older current-tense text still says 94/94 in `00-executive-synthesis.md` (L7), `wiki/INDEX.md` (L29), `09-open-problems-queue.md` (L210), `10-verified-building-blocks.md` (L3, a link label) and `11-spec-tests-and-proof-attacks.md` (L454). The ledger's v20 paragraph (L72) is historical. After Audits #32 and #33 the census is 96/96.

## 16. Receipts, privacy, H1 and repository state

| Receipt | SHA-256 |
|---|---|
| `custody_c1_before_lean.json` | `5a8725a87962e7535a8959c3feee763d5fa9159b3333ce4364905f0003658e32` |
| `custody_c2_before_write.json` | `39447af180d821b19f368feda0fb8bbd0cfb32b80646c6aeab94cbfd9409e8ac` |
| `custody_c3r_repo_copy.json` | `4c3db3fd1d42421bfbad65cee4d614b137772f4f7ebb80dee1113dfe3773aea4` |
| `custody_c3_before_publish.json` | `155c5c71649f3543784d5ffa973957e9ac7bd3b570e1285284bf48a6af03f653` |
| `custody_c4_before_submit.json` | `75a364afb0f2a55e0a2099904c6d179517908945c92dd14068675cf672ba189a` |
| `toolkit_verify_all.json` | `20119a390b73801327e0188eeee004a565780a694751d43818f0bea6e3755c15` |
| `toolkit_meta.json` | `b9b59264de5c4a9c78379b3af037b05b00c41cae2f00ca2bc07791262dffef1c` |
| `toolkit_strict.json` | `32ad1f98a635dad8dfd4b674b586cb4a5d44f2aa95a931710279d59ccacdd6ce` |
| `fresh_attempt_1.json` | `92105fe2d8b7c26efc3cd11df213199d406f57da7baf270162003c4f20dcdf4c` |
| `walker_Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct.json` | `28352751244cedd3b364bcc3e466758cc1e3008705a3806df6c4e5e2d345a7e3` |
| `walker_Wave19_M96_Consumer.json` | `3a1ffbb0407973feb4823784a0f574a2416f9a603a1a8c664200782649cc7960` |
| `controls.json` | `3c0f573b765770d0956c531a8cd67402d15e41f76f2144b672ed8b36762202a2` |
| `controls_attempt1.json` | `c45970a123ecef03bf5c613b1eb4b21f0446b7845039e97f2d20450f2d5e7647` |
| `auditor_consumer.json` | `48eb239f4e21a6efba498005112f9a3fc62ec37c85bae023d97eb76cb824d7c1` |
| `autoimplicit.json` | `cc5e6ac16cbb96261b6af7eebd6af92ee7bd98823547767000f18a2d92b947b1` |
| `spec.json` | `568c134b6a89a058d07859ebf82dd1d7a9531989dccdaeac9a5d2a411d6e5d8a` |
| `sympy.json` | `d6ada1fb9aaceeb729f097e925d25f90cb7b845312ce817d107ec4cfcaae937e` |

The embedded walker sources have SHA-256 `b9b4e713494bc1d3c9992095e0c711f371612652ed23cdc729cfecda39f8dd03` for #96 and `cfa773939192426bc509afad416c159dcfad7cb92f31d277adbeee0c9ba16fc1` for the consumer. The `receipts` stage re-reads every receipt and compares it with the figures quoted here. [Expected figures](../checks/opus55_gateb_audit33_m96_check.py#L2283) · [Receipts stage](../checks/opus55_gateb_audit33_m96_check.py#L2015)

- **Privacy.** The brief's case-insensitive privacy grep returns 0 hits over this report, the script and the inbox entry. The script assembles its own pattern from fragments, so it does not match itself. [Deliverables stage](../checks/opus55_gateb_audit33_m96_check.py#L2088)
- **H1.** No H1 holdout curve was evaluated, compared, written or displayed.
  - The guard builds its 14 spellings at run time from the pinned source line and reports only counts. It finds 0 hits in every deliverable, and its positive control on the pinned source is non-zero.
  - The same guard finds 0 hits in every tool output of the audit session.
  - Some displayed lines name H1 or the holdout without giving any curve: ledger status rows, a changelog line, lines of the Fable and author reports, commit subjects and wiki inbox file names. They came from unfiltered file reads and `git log` queries. Some of them state the official H1 score, among them a ledger status row, the changelog line and the subject of the curator's v21 commit.
  - After the word filter was added to the print helpers, lines printed from the wiki, the ledger and the author's files passed through the guard and the filter, which suppressed matching lines unseen. `git log` subjects were not filtered.

  [H1 guard](../checks/opus55_gateb_audit33_m96_check.py#L2036)
- **Script revision.** The toolkit, strict, fresh, walker, controls, consumer and auto-implicit stages ran with an earlier revision of the script, SHA-256 `3cd7d1c0e03d3d84729c33c3d584d1357846d0dd896fd35b4177b5e0fb98c5c4`, kept outside the repository with the receipts. The final revision differs from it only in two lines of the SymPy stage. The first four custody snapshots also used the earlier revision. The `c4_before_submit` snapshot and the SymPy, spec, receipts, self-test and deliverables runs quoted here used the final revision.
- **Repository state.** HEAD moved from the pin to `16deeb9cff65` (13 commits; see §3). None of those commits touches an audited input. The deliverables are untracked. The one tracked modification in the working tree predates the audit and is unchanged. No command named `rm` was used, and nothing was committed or pushed.

## 17. Reproduction

From the repository root (`--work` names any empty scratch directory outside the repository):

```sh
uv run --offline --with sympy python3 -B attacks/checks/opus55_gateb_audit33_m96_check.py --selftest
python3 -B attacks/checks/opus55_gateb_audit33_m96_check.py --work "$WORK" --stage custody --stage toolkit --stage kitstrict --stage fresh
python3 -B attacks/checks/opus55_gateb_audit33_m96_check.py --work "$WORK" --stage walker --stage controls --stage consumer --stage autoimplicit
uv run --offline --with sympy python3 -B attacks/checks/opus55_gateb_audit33_m96_check.py --work "$WORK"
```

Without SymPy, `--selftest` skips its five finite-group tests: the check of the pinned text and four mutations. With `--work`, it also compiles and walks the seven control modules in that directory (§7). The last command runs the default stages: custody, SymPy, spec, receipts and deliverables. The `receipts` stage passes only on the auditor's receipts or on a run that reproduces their figures. Timings will differ on another run. [Self-test](../checks/opus55_gateb_audit33_m96_check.py#L2127)
