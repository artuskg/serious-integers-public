# Stage-B Gate-B Audit #23 & Specification Audit (Fable) — Modules #73, #74, #75, #76

**Gate-B verdict: `PASS` for all four modules** pinned at commit `d054502d75440d3488d069aebd660df414a51e7b`. Each module compiles unchanged on Lean `4.34.1` with `0` errors and `0` warnings, passes `leanchecker -v`, depends only on `propext`, `Classical.choice` and `Quot.sound`, and has no dependency on any archive `.statement` placeholder. Independently certified cross-family coverage advances from `72/72` to **`76/76`** modules (authors: GPT family, `6 Pro` and `Astra`; auditor: Fable 5.2).

**Specification verdicts.** A fresh consumer compared every headline theorem with a hand-written or pre-locked literal type. Three modules prove exactly what their briefs or reports say. One is certified with a qualification.

| Module | Author | Gate-B | Specification | What is certified |
|---|---|---|---|---|
| **#73** `DirectArrow_W10_SkolemPositivity_SkolemProblem` | `6 Pro` (W10-07) | `PASS` | `PASS` | A clause-level partial arrow. `SkolemPositivity.Statement` gives clauses 1, 2, 4, 5 of `SkolemProblem.Statement` literally and clauses 3, 6, 7 only in existential computable form. No full-file arrow. |
| **#74** `DirectArrow_W10_ClassGroups_PolynomialValues_Collapse` | `6 Pro` (W10-08) | `PASS` | `PASS` | `ClassGroupsAndFields.Statement` is equivalent to three of its ten leaf clauses. `PolynomialValues.Statement` gives two of the five leaf clauses of `FueterPolyaConjecture.Statement`. No full-file arrow. |
| **#75** `DirectArrow_W11_R8_Unconditional_Complete` | `Astra` | `PASS` | **`QUALIFY`** | An exact reduction of R8 to two named lemmas, with the place and differential identifications behind it. **R8 itself is not proved.** The file name says otherwise. |
| **#76** `Wave11_BMY_GlobalModel_277a_Complete` | `Astra` | `PASS` | `PASS` | A hypothesis-free proof of the literal archive proposition `GlobalModel`, the seventh of the seven conjuncts of `BogomolovMiyaokaYau.Statement`. |

**Modules #73 to #76 leave the generating-component count of the 41-file hypergraph at `32`.** None of them stores a full-file arrow, and the count is the same with and without the `[derived]` arrow R8 (§4.2). Module #78, committed after the pin, is outside this audit; the concurrent Audit #24 reports that it moves the count to `31`.

- **Source archive TAR SHA-256:** `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` (`346,624` B; `41/41` files in `statements_only/statements_only/` match byte for byte before the first compile and after the last)
- **Pinned toolchain:** Lean `4.34.1` (`5045d0056413266e57c625dcd7c365b10e377c52`, `arm64-apple-darwin24.6.0`), Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, driven by the unchanged *lean_4341_toolkit.py* *(private archive)* (SHA-256 `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9`)
- **Added by this audit:** every candidate was also recompiled from its pinned bytes against archive objects compiled from the TAR inside `tempfile.TemporaryDirectory()`; a third axiom collector that does not read Lean's stored axiom table; and four literal-type consumers (Appendices A to F)
- **Reading guide:** §1 custody, §2 mechanical gate, §3 specification audit per module, §4 census and component count, §5 disclosures and limits

---

## 1. Custody

### 1.1 SHA-256 ledger

Every digest below was identical before the first compile and after the last run.

| Role | Path / object | Lines / bytes | Git blob (`d054502`) | SHA-256 |
|---|---|---:|---|---|
| Immutable archive TAR | `statements_only.tar` (`41` files) | `346,624` B | — | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| **Module #73 (Lean)** | [DirectArrow_W10_SkolemPositivity_SkolemProblem.lean](../lean_direct/DirectArrow_W10_SkolemPositivity_SkolemProblem.lean#L1-L1283) | `1,283` / `61,011` B | `b5459b4274cef68121cb6e8faa2a7b3bbba48975` | `67f341a48121f8362f2953c88c5b1c8cce589e7b3a294efdba167239bfcd0da2` |
| **Module #74 (Lean)** | [DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean](../lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean#L1-L1056) | `1,056` / `48,901` B | `39a04519958c15395a55d756211411e77d33b805` | `42610a9f2a642f597e79625ceb3fe03ce8858872dee52ac43104def006700b40` |
| **Module #75 (Lean)** | [DirectArrow_W11_R8_Unconditional_Complete.lean](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L1-L1116) | `1,116` / `54,568` B | `4a74b516e76d46719ff70bd646a7f6accf603c0e` | `ea1a08f1dc944ee00f3dbc3055dead06f875bf2c05c85c15c0430b3f072900ea` |
| **Module #76 (Lean)** | [Wave11_BMY_GlobalModel_277a_Complete.lean](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L1-L2829) | `2,829` / `137,584` B | `54e37923a17021e8937935b7864b8137af3fe976` | `ff5a2c724e3bba4ae326456a6a6df297f3343da0dd152b1ec341e07672e0db28` |
| Module #73 (`.olean`) | `DirectArrow_W10_SkolemPositivity_SkolemProblem.olean`, toolkit run = fresh run | — | — | `92da59e9f2c6c970177bb391ba8f6c8ec1d0f49d7c10d13a98de9be6492414b4` |
| Module #74 (`.olean`) | `DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.olean`, toolkit run = fresh run | — | — | `149b21cbdb4969d35d858472462b5e43041a038c3bfa3edcf1a72fd5660856e4` |
| Module #75 (`.olean`) | `DirectArrow_W11_R8_Unconditional_Complete.olean`, toolkit run = fresh run | — | — | `24686b8799c8d3a7d8bfe0735f35cd1211e140baf0817e9d7735e10efbae818d` |
| Module #76 (`.olean`) | `Wave11_BMY_GlobalModel_277a_Complete.olean`, toolkit run = fresh run | — | — | `e421454be125f6edcfcee7c63a22e4e216a5dfe25c436bc32d68cb7721d97818` |
| Campaign brief W10-07 (locked signatures, #73) | [prompt_w10_07_6pro_graph_collapse_lean.md](../wave-10/web_ui_prompts/prompt_w10_07_6pro_graph_collapse_lean.md#L1-L562) | `562` / `37,799` B | `c03462c62ce9f1851d46368e1a2e6cca6770bf45` | `c414c570c716a7707b63566c54fa206b8b54f69ed2f5f5fbce0977658dd19481` |
| Campaign brief W10-08 (locked signatures, #74) | [prompt_w10_08_6pro_lean_geometry_or_second_collapse.md](../wave-10/web_ui_prompts/prompt_w10_08_6pro_lean_geometry_or_second_collapse.md#L1-L381) | `381` / `28,642` B | `79872a9c710160308ee2b39407a10b6e045c7a3e` | `fb52384ea4331b9b77c389bfb91de34e27061cfade9827d1e45b0c166a2d2a84` |
| Author report (#75) | [astra_w11_r8_unconditional.md](astra_w11_r8_unconditional.md#L1-L175) | `175` / `19,366` B | `92d0d16ec0a277bf27e001968a6751107d0d8b48` | `521655b92662eff62b105f433a9e3fca808b5f1762bd7253b560ca3b5e573ea2` |
| Author report (#76) | [astra_w11_bmy_globalmodel_277a.md](astra_w11_bmy_globalmodel_277a.md#L1-L85) | `85` / `13,693` B | `906dd7afcfdae85896a4456910ec1ece400a57e6` | `b0e766868e6ba72adec2f2cf256c5263c08ba0e112b4e0446b1629b894b211f2` |
| Direct archive import | [SkolemPositivity.lean](../../statements_only/statements_only/SkolemPositivity.lean#L1-L215) | `215` / `9,236` B | `1dbfa108480528c5ecb71f020a25ede9ccff567e` | `f161819761171e2896a388ac30e9165dc46c8e72fcbc70c5ffc856c143c32fe7` |
| Direct archive import | [SkolemProblem.lean](../../statements_only/statements_only/SkolemProblem.lean#L1-L183) | `183` / `5,713` B | `90a89b8a4ed50cd3ced7b8ce78914ad581137b1e` | `5f819c7d08826e7ef3391ecaaf0547d56b1f05c4b093e170213f497bba86a19b` |
| Direct archive import | [PolynomialValues.lean](../../statements_only/statements_only/PolynomialValues.lean#L1-L58) | `58` / `2,163` B | `c1af8f2439774d391ed4b2f763dfbec5a89db317` | `d354dfbd3fbecd32f074da5291bb9b642f463c50a55f3ad24ce0c7504d61107a` |
| Direct archive import | [FueterPolyaConjecture.lean](../../statements_only/statements_only/FueterPolyaConjecture.lean#L1-L284) | `284` / `10,254` B | `59d939ca2d0b9658db1f2b9b1ef1ee37d69c5222` | `6263827cc42b657f75d30de92c543551b585b21736f2eed80823429467f42a92` |
| Direct archive import | [ClassGroupsAndFields.lean](../../statements_only/statements_only/ClassGroupsAndFields.lean#L1-L142) | `142` / `5,171` B | `f1ee20e5c984c811b721e654cbc44b17a4ea8bd6` | `f9639ab93cd0eabaa42d1cdc0296d9b809e9c266a888864785048431947370af` |
| Direct archive import | [MordellPlaneCurves.lean](../../statements_only/statements_only/MordellPlaneCurves.lean#L1-L72) | `72` / `2,276` B | `a41a3e16b5174e1c6fffbb05b6242f96ade87181` | `c13055d5ae5ec9e3734edc6b80d12c4aab876976b381642a136bb65ffc3b9b47` |
| Direct archive import | [EffectiveMordell.lean](../../statements_only/statements_only/EffectiveMordell.lean#L1-L123) | `123` / `4,884` B | `92bcb903b0caa3e4f58cb03e23d4923e3e9db544` | `ce2d991133cb7bb241af7d03752acc94153e3a9bbf44dcb7d242ba00b6bf226a` |
| Direct archive import | [BogomolovMiyaokaYau.lean](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L1-L331) | `331` / `15,849` B | `b0fb98087bd7e1a769151befeaa359f63ef9c19a` | `260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70` |
| Toolkit | *lean_4341_toolkit.py* *(private archive)* | `943` / `44,486` B | `41455dba55010d3e1eada55031b4af26b6d72a8f` | `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9` |

### 1.2 Custody results

| Check | Result |
|---|---|
| TAR | Digest equals the expected value. `42` members, one directory and `41` files, `314,896` payload bytes, `7,424` lines. Name-sorted manifest (`name<TAB>sha256<LF>`) SHA-256 `1ebeaff7def9bf84b9a34c2c96b91c24495a208fdb82042fd36c6a631174c336`. |
| `41` archive files | TAR member = blob at the pin = blob at the final `HEAD` = working tree for `41/41`, checked before the first compile and again after the last run. |
| `4` candidates | Blob at the pin = working tree = blob at the final `HEAD`. Each SHA-256 was recorded before and after every toolkit run and every fresh-pipeline attempt, always unchanged. All four files are LF-terminated UTF-8 without BOM, CR or tab bytes. |
| `72` earlier modules | For each row of the Audit #22 ledger: ledger SHA-256 = blob at `a1f8204` = blob at the pin = blob at the final `HEAD` = working tree, with equal line counts. `0` mismatches. Totals `63,693` lines (re-measured) and `9,475` stored declarations (the certified ledger values, not recounted here; see §5). The path-sorted TSV digest `52242728900531f8c0e297dbea1827679552bcaf16c2a4d7a8cd8972dd2c53b1` (`9,978` B) of [Audit #22](../wave-10/carbon_audit_astra_w10_x7_m72.md#L45-L51) is reproduced. |
| Toolkit | Identical at the pin and in the working tree. |
| Writes by this audit | Two new files: this report and one wiki inbox entry. No tracked file, no archive file and no `attacks/lean_direct/*.lean` file was modified. No commit and no push. |

The 72-row ledger is not stored as one file. It was rebuilt from the committed 70-row *gate-b-v14.tsv* *(private archive)* and the two rows of Audits #21 and #22 (§4.1 lists them). That the rebuilt ledger hashes to the published Audit #22 digest confirms the rows.

### 1.3 Discrepancies found in the audit brief and the repository state

None of these changes a verdict. They are recorded so that later ledgers use the right values.

1. **Module #76 digest in the brief.** The brief gives `ff5a2c724e3bba4ae326456a6a6df297f3343da0dd152b1ec34107672e0db28`, which has 63 hexadecimal digits. The 53rd digit, `e`, is missing. The file at the pin, in the working tree and at the final `HEAD` hashes to `ff5a2c724e3bba4ae326456a6a6df297f3343da0dd152b1ec341e07672e0db28`. The author report and the author's wiki entry give this 64-digit value.
2. **Audit #22 ledger digest in the brief.** The brief gives `52242728900531f8c0e297dbea1827679552bcaf16d51090e82b9dce034717e89`, which has 65 digits. It is the first 42 digits of the Audit #22 digest followed by the last 23 digits of the Audit #21 digest (`452edd48…34717e89`). The correct Audit #22 value is `52242728900531f8c0e297dbea1827679552bcaf16c2a4d7a8cd8972dd2c53b1`.
3. **`HEAD` moved during the audit.** Later commits by other agents added five Lean modules, announced in their commit messages as Modules #77 to #81, and several reports. The final `HEAD` seen by this audit is `452b1ef673ac6ffa93925c75abdb7b85e824e048`. Those modules are outside this audit. Between the pin and that `HEAD` no file under `attacks/lean_direct/`, `statements_only/` or `tools/` was modified or deleted. All `76` audited blobs are identical at the pin, at that `HEAD` and in the working tree. At the final check the working tree also held `1` untracked Lean file of another agent in `attacks/lean_direct/`, which this audit neither created nor read.
4. **One extra directory entry.** The working-tree archive directory contains one hidden tool directory that predates the audit, is not part of the TAR, holds no Lean file and is not tracked. It was left untouched. All `41` tracked files match.

---

## 2. Mechanical Gate-B

### 2.1 Unchanged toolkit run

Command, once per module, on the unchanged file: `python3 -B tools/lean_4341_toolkit.py compile --timeout 240 --out-dir <directory outside the repository> attacks/lean_direct/<module>.lean`.

| Check | #73 | #74 | #75 | #76 |
|---|---|---|---|---|
| Imports | `Mathlib`, `SkolemPositivity`, `SkolemProblem` | `Mathlib`, `PolynomialValues`, `FueterPolyaConjecture`, `ClassGroupsAndFields` | `Mathlib`, `MordellPlaneCurves`, `EffectiveMordell` | `Mathlib`, `BogomolovMiyaokaYau` |
| Options | `autoImplicit false`; `maxRecDepth 4096`; `maxHeartbeats` `1,600,000` | `autoImplicit false`; `maxHeartbeats` `1,600,000` | `autoImplicit false`; `relaxedAutoImplicit false`; `maxHeartbeats` `800,000` | `autoImplicit false`; `backward.isDefEq.respectTransparency false`; `maxHeartbeats` `1,600,000`, `400,000` ×14, `350,000` ×2 |
| Heartbeat settings | `1`, all positive and `≤ 1,600,000` | `1`, all positive and `≤ 1,600,000` | `1`, all positive and `≤ 1,600,000` | `17`, all positive and `≤ 1,600,000` |
| `compile --timeout 240` | exit `0`, **`36.651 s`**, `0` errors, `0` warnings | exit `0`, **`23.884 s`**, `0` errors, `0` warnings | exit `0`, **`16.477 s`**, `0` errors, `0` warnings | exit `0`, **`110.288 s`**, `0` errors, `0` warnings |
| `leanchecker -v` replay | exit `0`, **`8.446 s`** | exit `0`, **`9.024 s`** | exit `0`, **`9.393 s`** | exit `0`, **`12.882 s`** |
| Stored-declaration audit | exit `0`, **`9.612 s`** | exit `0`, **`10.750 s`** | exit `0`, **`16.125 s`** | exit `0`, **`12.322 s`** |
| Stored declarations | **`158`** (`153` theorem constants) | **`144`** (`137` theorem constants) | **`95`** (`88` theorem constants) | **`403`** (`310` theorem constants) |
| Nonstandard axioms / `sorryAx` / placeholder dependencies | `0` / `0` / `0` | `0` / `0` / `0` | `0` / `0` / `0` | `0` / `0` / `0` |
| Positive `sorryAx` controls | **`2/2`** | **`3/3`** | **`2/2`** | **`1/1`** |
| Toolkit tag | `[lean-direct]` | `[lean-direct]` | `[lean-direct]` | `[lean-direct]` |
| Wall time | `55.207 s` | `43.850 s` | `42.205 s` | `135.673 s` |

**Source hygiene, all `76` pinned modules, comments and strings stripped:** `0` occurrences of `sorry`, `sorryAx`, `admit`, an `axiom` declaration, `unsafe`, `partial`, `implemented_by`, `extern`, `csimp`, `native_decide`, `ofReduceBool` or `reduceBool`, `maxHeartbeats 0`, `debug.skipKernelTC`, `open private`, `run_cmd`, `#eval`, `initialize`, `addDecl` or `modifyEnv`. The only syntax extension is one `local notation` in the earlier certified `DirectArrow_Artin_Dedekind.lean`. The four candidates declare no notation, macro or elaborator, no declaration in an archive namespace, and no section variable that is a hypothesis: every `variable` line binds types and instances only, and there is no `include`.

Module #76 sets `backward.isDefEq.respectTransparency false` in `22` places. This is an elaborator compatibility option. It changes how the elaborator finds terms, not what the kernel accepts, and the replay re-checks the stored terms without it.

### 2.2 Independent axiom audit with a third collector

In Lean `4.34.1`, `#print axioms` and `Lean.collectAxioms` are not independent. The command calls the function (`Lean/Elab/Print.lean`), and for a declaration of an imported module the function does not walk the proof term: it looks the answer up in a table that was computed when the module's `.olean` was written (`Lean/Util/CollectAxioms.lean`). Their agreement, which the audit brief asks for, is one source read twice. I therefore added a collector that ignores that table. It reads types, values, constructors and recursor rules straight from the kernel environment, walks the whole dependency closure of the module in post-order and takes the fixpoint of the axiom sets (Appendix F). All three results were compared for every stored declaration.

| Check | #73 | #74 | #75 | #76 |
|---|---|---|---|---|
| Constants owned by the module (environment scan = header table) | `158` | `144` | `95` | `403` |
| Kinds | `153` theorems, `5` definitions | `137` theorems, `7` definitions | `88` theorems, `7` definitions | `310` theorems, `93` definitions |
| Axiom, `unsafe`, `partial`, `implemented_by`, `extern` declarations | `0` | `0` | `0` | `0` |
| Dependency closure walked | `16,958` constants | `34,479` constants | `80,207` constants | `51,502` constants |
| Axioms in the whole closure | `propext`, `Classical.choice`, `Quot.sound` | `propext`, `Classical.choice`, `Quot.sound` | `propext`, `Classical.choice`, `Quot.sound` | `propext`, `Classical.choice`, `Quot.sound` |
| Per-declaration sets: `∅` · `{propext}` · `{propext, Quot.sound}` · all three | `2` · `12` · `57` · `87` | `0` · `12` · `67` · `65` | `1` · `0` · `7` · `87` | `10` · `16` · `16` · `361` |
| Walker vs `Lean.collectAxioms` | `158/158` agree | `144/144` agree | `95/95` agree | `403/403` agree |
| Walker vs the real `#print axioms` command | `158/158` agree | `144/144` agree | `95/95` agree | `403/403` agree |
| Declarations with a nonstandard axiom | `0` | `0` | `0` | `0` |
| Placeholder controls (`sorryAx` seen by all three collectors, placeholder outside the module closure) | **`2/2`** | **`3/3`** | **`2/2`** | **`1/1`** |
| Archive constants used | `SkolemPositivity` `39`, `SkolemProblem` `29` | `ClassGroupsAndFields` `29`, `FueterPolyaConjecture` `8`, `PolynomialValues` `12` | `EffectiveMordell` `33`, `MordellPlaneCurves` `9` | `BogomolovMiyaokaYau` `34` |
| Stored constants whose type is a whole imported `Statement` or an arrow between two of them | `0` of `158` | `0` of `144` | `0` of `95` | `0` of `403` |
| Use of the other three candidate modules | none | none | none | none |
| Constants stored inside an archive namespace | `5`, all compiler-generated | `2`, all compiler-generated | `1`, all compiler-generated | `2`, all compiler-generated |

**Totals over the four modules:** `800` stored declarations (`688` theorem constants and `112` definitions). Axiom sets: `13` use none, `40` use `propext`, `147` use `propext` and `Quot.sound`, `600` use all three. `800/800` three-way agreements, `0` `sorryAx`, `0` custom axioms, `0` placeholder dependencies, **`8/8`** positive controls on the imported placeholders.

**The `10` constants stored inside archive namespaces** are unfolding equations that Lean generates on first use of `simp`, `rw` or `unfold` and stores in the using module: `SkolemPositivity.Arithmetic.Roth.Subspace.expPolySum.eq_1`, `SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence.eq_1`, `SkolemProblem.Arithmetic.Roth.Subspace.recSeq.eq_1`, `SkolemProblem.Arithmetic.Roth.Subspace.recSeqList.eq_1`, `SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep.eq_1`, `PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation.eq_1`, `PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation.eq_1`, `EffectiveMordell.Arithmetic.SmoothCurve.forms.eq_1`, `BogomolovMiyaokaYau.Arithmetic.SmoothCurve.jacobianWith.eq_1`, `BogomolovMiyaokaYau.Arithmetic.SmoothCurve.power.eq_1`. A separate probe confirmed that each is a theorem whose statement is literally `f args = body` for the archive-owned definition `f`, with `body` taken from the archive object. None redefines anything. A second probe compared the final name component of every non-auxiliary candidate constant (`88`, `49`, `56`, `264`) with those of the imported archive modules (`67`, `103`, `44`, `84` constants): **`0` collisions**, so no candidate shadows an archive name. Both probes ran against the toolkit-run objects, which are byte-identical to the fresh ones.

### 2.3 Fresh recompilation from the TAR in temporary directories

For each module, one `tempfile.TemporaryDirectory()` held the whole chain: the imported archive files extracted from the TAR and compiled with the toolkit's Lean invocation (`lean -j2 --root=<dir> -o <object> <file>`), the candidate compiled from its pinned bytes against those fresh objects, `leanchecker -v`, the independent audit of §2.2, the consumer of §3 compiled to an object, and `leanchecker -v` on that consumer object.

| Step | #73 | #74 | #75 | #76 |
|---|---|---|---|---|
| Archive objects compiled from TAR bytes | `SkolemPositivity` exit `0`, 15.026 s, identical to cache; `SkolemProblem` exit `0`, 10.230 s, identical to cache | `PolynomialValues` exit `0`, 7.418 s, see note; `FueterPolyaConjecture` exit `0`, 6.771 s, identical to cache; `ClassGroupsAndFields` exit `0`, 6.822 s, identical to cache | `MordellPlaneCurves` exit `0`, 12.341 s, identical to cache; `EffectiveMordell` exit `0`, 7.019 s, identical to cache | `BogomolovMiyaokaYau` exit `0`, 14.609 s, identical to cache |
| Candidate from pinned bytes | exit `0`, 9.815 s, `0` errors, `0` warnings, object identical to the toolkit run | exit `0`, 20.097 s, `0` errors, `0` warnings, object identical to the toolkit run | exit `0`, 14.543 s, `0` errors, `0` warnings, object identical to the toolkit run | exit `0`, 126.828 s, `0` errors, `0` warnings, object identical to the toolkit run |
| `leanchecker -v` on the fresh candidate object | exit `0`, 7.245 s | exit `0`, 6.798 s | exit `0`, 8.632 s | exit `0`, 14.064 s |
| Independent axiom audit | exit `0`, 12.908 s | exit `0`, 14.201 s | exit `0`, 17.245 s | exit `0`, 24.151 s |
| Consumer compiled to an object | exit `0`, 9.134 s, `0` errors, `0` warnings | exit `0`, 8.518 s, `0` errors, `0` warnings | exit `0`, 5.745 s, `0` errors, `0` warnings | exit `0`, 17.223 s, `0` errors, `0` warnings |
| `leanchecker -v` on the consumer object | exit `0`, 7.320 s | exit `0`, 5.777 s | exit `0`, 3.945 s | exit `0`, 9.003 s |
| Candidate SHA-256 after the run | unchanged | unchanged | unchanged | unchanged |

Each archive file compiles with its one expected warning, `declaration uses sorry`, for the `.statement` placeholder. `PolynomialValues` emits one more, a linter message, which explains the only object that is not byte-identical to the toolkit's cache.

**Note on `PolynomialValues`.** `7` of the `8` fresh archive objects are byte-identical to the shared cache objects that the toolkit uses. `PolynomialValues.olean` differs, and the cause is benign. Lean `4.34.1` stores linter messages in the object, including the source file name exactly as it was passed on the command line. `PolynomialValues.lean` is the only one of the eight imported archive files that triggers a linter (`linter.dupNamespace`, for `PolynomialValues.Arithmetic.Deduction.SectorPacking.SectorPacking`). The cache object was compiled from an absolute path and the fresh one from a relative name. Three probes settle it:

- With the relative file name the object is reproducible: `ce98aa41edcdc9e9b3927f4ed5faf9182c7c3e863582ace7438c0c6874c84e51` (`108,456` B) in every fresh-pipeline attempt and in `2` further runs, and the only path string inside it is `PolynomialValues.lean`.
- With absolute paths in `5` different temporary directories the `5` objects (`108,536` B each) differ from one another only within the `8` bytes of the random directory name.
- Compiled at an absolute path of the same length as the one recorded in the cache object (`81` bytes), two runs are byte-identical, and substituting the recorded path turns the fresh object into the cache object `4528ad36a9272fd38368f907b8c6ac55d7c30c8f24f180e88176e027fcf5e7c2` (`108,520` B) exactly. The `29` differing bytes all lie inside the path string.

The object of Module #74 is the same whether it is compiled against the fresh or the cache object (`149b21cbdb4969d35d858472462b5e43041a038c3bfa3edcf1a72fd5660856e4`).

---

## 3. Fresh consumers and specification audit

### 3.1 Method

A **gate** is a literal theorem statement that I wrote by hand in archive and Mathlib vocabulary. It is elaborated in the consumer on its own, and no consumer opens a candidate namespace. For Modules #73 and #74 the statements are instead the signatures that the campaign briefs locked before the modules existed; the driver reads them verbatim from §1.2 of each brief. For every gate the consumer does three things:

1. It proves `theorem <gate> : <literal type> := <candidate constant>`, so the kernel accepts the candidate at that type, and the consumer object is replayed.
2. It compares the stored type of the candidate constant with the independently elaborated literal type without unifying anything, so no hypothesis, implicit argument or universe parameter can be absorbed.
3. It runs the real `#print axioms` on the candidate constant.

Agreement levels: **identical** is `Expr.equal`, which includes binder names and annotations. **Identical up to binder names** means the same term with the same binder annotations; the names differ only where Lean invents hygienic names for `_` and instance binders. **Reducible** means equal after unfolding reducible abbreviations. The consumer also checks my transcriptions of the archive definitions against the stored values (`#literal_value`), scans every stored constant of the module for a proof of a given proposition (`#no_stored_proof`), and re-declares **every public theorem** of the module under a new name, so that the kernel checks each exported theorem once more against the freshly compiled archive. The same scan fails if any stored type mentions `sorryAx` or an archive placeholder.

| Consumer result | #73 | #74 | #75 | #76 |
|---|---|---|---|---|
| Consumer source lines | `422` | `568` | `377` | `492` |
| Locked signatures matched | `5` (`3` identical) | `8` (`8` identical) | none locked | none locked |
| Hand-written literal gates | `1` (`1` identical) | `3` (`1` identical) | `18` (`10` identical) | `13` (`10` identical, `1` reducible) |
| Archive definitions transcribed and matched | `2`, all identical | `3`, all identical | `2`, all identical | `2`, all identical |
| `#no_stored_proof` scans passed | `4` | `9` | `10` | `1` |
| Public theorems re-declared and kernel-checked | **`76`** | **`46`** | **`35`** | **`127`** |
| Other stored constants (public definitions / private / auxiliary) | `4` / `8` / `70` | `3` / `0` / `95` | `3` / `18` / `39` | `79` / `58` / `139` |
| Stored constants whose type mentions an archive `Statement`, all gated | `5/5` | `5/5` | `4/4` | `0/0` |
| Public theorems whose statement uses archive constants and no candidate-defined constant | `49` | `22` | `31` | `2` |
| Consumer source SHA-256 | `dc6f025ae95551763a76ebae1b7c661c721f6552b6a1362085035b13f5b535bd` | `be3432883c1c3dc336b7911ad68242497318009066e80c584ab9cf8781d4de4e` | `0922f718826ec3059a43f253e8a7c96a56874ffbe073598cb54be425a8ad511d` | `beee8dd924644351e61940f40fad052cf7d6cad56c5b8985bf6009f0935b763f` |
| Consumer output SHA-256 | `c8d0a27c419305a9e86191cae5f7f25b4108a0da23fb5194a1150ba72f09bbf4` | `cd15f146f165d74f097a240d6fd127845b17b640ae84de20cb2c1913ee24d8a8` | `7d33a93edc6c61ce4f4cfd122a5146bc0b2f9044f4251e19f273d767dcb0b6f8` | `921420aa63db25200b72e8fde018bac03824a704d89aea43038abcd64212965d` |

In total `48` gates and `284` re-declared public theorems. Every theorem of the four modules whose statement mentions an archive `Statement` is among the gates. The remaining public theorems are internal lemmas. They were re-checked by the kernel and covered by the axiom audit, but their statements were not transcribed by hand.

### 3.2 Module #73: which clauses of `SkolemProblem.Statement` follow from `SkolemPositivity.Statement`

Source: [DirectArrow_W10_SkolemPositivity_SkolemProblem.lean](../lean_direct/DirectArrow_W10_SkolemPositivity_SkolemProblem.lean#L1-L1283). Archive files: [SkolemPositivity.lean](../../statements_only/statements_only/SkolemPositivity.lean#L1-L215) (ten clauses), [SkolemProblem.lean](../../statements_only/statements_only/SkolemProblem.lean#L1-L183) (seven clauses).

| Gate | Candidate constant | Agreement | Constants in type: total / archive / candidate | Axioms |
|---|---|---|---|---|
| locked `A1` | `skolemPositivity_implies_computable_thresholds` | identical | `13` / `7` / `0` | `propext, Classical.choice, Quot.sound` |
| locked `A2` | `skolemPositivity_explicit_of_dominations` | identical up to binder names | `32` / `12` / `0` | `propext, Classical.choice, Quot.sound` |
| locked `B1` | `skolemPositivity_implies_skolemProblem_computable` | identical | `16` / `10` / `0` | `propext, Classical.choice, Quot.sound` |
| locked `B2` | `skolemPositivity_implies_skolemProblem_of_dominations` | identical up to binder names | `29` / `10` / `0` | `propext, Classical.choice, Quot.sound` |
| locked `B3` | `skolemProblem_implies_positivitySimple_and_ultimate` | identical | `4` / `3` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W10Skolem.skolemProblem_statement_iff_three` | identical | `6` / `4` / `0` | `propext, Classical.choice, Quot.sound` |

All five locked signatures of the brief are met, and no endpoint type contains a candidate-defined constant. The consumer then maps the seven target clauses one by one, each as a kernel-checked theorem. The result agrees row for row with the pre-flight table in §1.1 of the brief:

| # | Clause of `SkolemProblem.Statement` | Obtained from `SkolemPositivity.Statement` | Consumer theorem |
|---|---|---|---|
| 1 | `SkolemDecidable` | **literal** | `clause1` |
| 2 | `SkolemZeroSet` | **literal** | `clause2` |
| 3 | `skolemBound_explicit`, that is `SkolemBound skolemExplicit` | only `∃ B, Computable₂ B ∧ SkolemBound B` | `clause3_weak` |
| 4 | `computable_skolemExplicit` | **literal**, and it needs no hypothesis at all | `clause4`, `clause4_unconditional` |
| 5 | `positivityDecision` | **literal**; it is clause 9 of the source up to duplicated definitions | `clause5`, `clause5_is_source_clause9` |
| 6 | `skolemZerosPeriodic_explicit`, that is `SkolemZerosPeriodic skolemPeriod skolemExplicit` | only `∃ B, Computable₂ B ∧ SkolemZerosPeriodic skolemPeriod B` | `clause6_weak` |
| 7 | `positivity_explicit`, that is `PositivityThresholdWith signsExplicit ∧ PositivityFiniteWith signsExplicit` | only `∃ N, Computable₂ N ∧ PositivityThresholdWith N ∧ PositivityFiniteWith N` | `clause7_weak` |

**The three clauses that are not reached are the three that carry the statement.** The module's own `W10Skolem.skolemProblem_statement_iff_three` proves `SkolemProblem.Statement ↔ (3) ∧ (6) ∧ (7)`, so clauses 1, 2, 4 and 5 are consequences of the other three. `assemble_target` confirms the positions: with (3), (6) and (7) supplied as hypotheses, the anonymous constructor builds the literal archive statement.

The reason is a quantifier gap, not a missing proof step, as the brief itself states. The source asserts that some computable thresholds exist. The target fixes the explicit functions `skolemExplicit` and `signsExplicit`. Locked theorems A2 and B2 state the gap exactly: given thresholds `Nf`, `N0`, `N1` that satisfy the source's clause-level predicates and the two numeric dominations

```lean
h1 : ∀ k H j : ℕ, j ≤ k → skolemPeriod j * (Nf j H + 1) + (k - j) + skolemPeriod k ≤ skolemExplicit k H
h2 : ∀ k H : ℕ, skolemPeriod k * (N0 k H + N1 k H + 1) ≤ signsExplicit k H
```

the three explicit clauses and hence all of `SkolemProblem.Statement` follow. Whether such thresholds exist is the open explicit content, so A2 and B2 are conditional reductions. Their hypotheses are not shown to be jointly satisfiable, by the module or by this audit.

In the other direction, locked theorem B3 gives clauses 9 (`positivitySimple`) and 10 (`ultimatePositivitySimple`) of the ten source clauses from `SkolemProblem.Statement`; `assemble_source` needs the other eight as hypotheses. Four scans over the `158` stored constants find no proof of either full-file arrow or of either statement.

**Verdict #73: Gate-B `PASS`, specification `PASS`.** The module delivers exactly its locked signatures. It is a clause-level partial arrow in both directions and adds no edge to the hypergraph. The prefix `DirectArrow_` in the file name must not be read as a full-file arrow.

### 3.3 Module #74: the ten-to-three collapse and two Fueter–Pólya leaves

Source: [DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean](../lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean#L1-L1056). Archive files: [ClassGroupsAndFields.lean](../../statements_only/statements_only/ClassGroupsAndFields.lean#L1-L142), [PolynomialValues.lean](../../statements_only/statements_only/PolynomialValues.lean#L1-L58), [FueterPolyaConjecture.lean](../../statements_only/statements_only/FueterPolyaConjecture.lean#L1-L284).

| Gate | Candidate constant | Agreement | Constants in type: total / archive / candidate | Axioms |
|---|---|---|---|---|
| locked `A1a` | `W10Collapse.landauFew_not_nat_subset` | identical | `14` / `3` / `0` | `propext, Classical.choice, Quot.sound` |
| locked `A1b` | `W10Collapse.polynomialValues_implies_notOntoNat` | identical | `2` / `2` / `0` | `propext, Classical.choice, Quot.sound` |
| locked `A2a` | `W10Collapse.classGroups_allCountsWith_iff_three` | identical | `7` / `4` / `0` | `propext, Classical.choice, Quot.sound` |
| locked `A2b` | `W10Collapse.classGroups_statement_iff_three_leaves` | identical | `16` / `5` / `0` | `propext, Classical.choice, Quot.sound` |
| locked `B1` | `W10Collapse.cantor_rigidity` | identical | `27` / `0` / `0` | `propext, Classical.choice, Quot.sound` |
| locked `B2` | `W10Collapse.pairing_values_classification` | identical | `28` / `1` / `0` | `propext, Classical.choice, Quot.sound` |
| locked `B3` | `W10Collapse.polynomialValues_implies_pairingUnique` | identical | `2` / `2` / `0` | `propext, Classical.choice, Quot.sound` |
| locked `B4` | `W10Collapse.polynomialValues_implies_two_integer_conjuncts` | identical | `4` / `3` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W10Collapse.classGroups_countsFive_iff_three` | identical | `16` / `5` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W10Collapse.fiveExponentials_implies_sixExponentials` | identical up to binder names | `2` / `2` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W10Collapse.pairing_totalDegree_two` | identical up to binder names | `33` / `1` / `0` | `propext, Classical.choice, Quot.sound` |

**Ten leaves, three generators.** `statement_ten_leaves` proves by `Iff.rfl` that `ClassGroupsAndFields.Statement` unfolds to ten leaf clauses. Five are the `Torsion` predicates `UnramifiedOutsideWith`, `DiscriminantMultiplicityWith`, `NearlyLinearWith`, `MalleUpperWith` and `ClassGroupTorsionWith` at the five-exponential constant. Five are the `CountingFields` predicates of the same names at the six-exponential `towerConst`. Locked theorem A2b proves the statement equivalent to leaves 1, 4 and 5 of the first group (namespaces abbreviated here; the consumer has the full names):

```lean
ClassGroupsAndFields.Statement ↔
  Torsion.UnramifiedOutsideWith fiveExponentialsConstant ∧
  Torsion.MalleUpperWith fiveExponentialsConstant ∧
  Torsion.ClassGroupTorsionWith (fun d l g => fiveExponentialsConstant ((d + 1) * l) g)
```

`three_leaves_positions` checks that these are the projections `h.1.1`, `h.1.2.2.2.1` and `h.1.2.2.2.2`. `ten_from_three` rebuilds the statement from them through the candidate's equivalence. The content is in that direction. In the module, the discriminant-multiplicity clause follows from the unramified clause, the nearly linear clause from the upper clause at parameter `1`, and the six-exponential group from the five-exponential group because `fiveExponentialsConstant k g ≤ towerConst g` for `k ≤ (g + 1) * g`. Locked theorem A2a is the analogous collapse of `AllCountsWith C` for an arbitrary `C : ℕ → ℕ`.

**Two of five leaves of `FueterPolyaConjecture.Statement`.** `fueterPolya_shape` proves by `Iff.rfl` that the archive statement has the five leaves `PairingUnique`, `NotOntoNat`, `NoIntPairing`, `NoRatPairing` and `∀ A, A = termsConst → RatInjective (24 + 2 * A)`. From `PolynomialValues.Statement` the module proves the first two, literally (locked A1b, B3, B4). `assemble_fueterPolya` shows that the other three must be supplied. No arrow into `FueterPolyaConjecture.Statement` is stored, and the brief claims none ("no full-file edge into `FueterPolyaConjecture` is claimed"). Reading the source, the two proofs use only the clauses `FewIfBelow` (`h.1`, lines 56 and 991) and `DegreeTwo` (`h.2.1`, line 828) of the hypothesis and never `SectorPacking`. This is an observation about the proof text `[read]`, not a stored theorem.

**Non-vacuity, machine-checked in the consumer.** The hypotheses of the locked rigidity theorems B1 and B2 ask for a bijection `e : ℕ × ℕ ≃ ℕ` given by a quadratic polynomial. The consumer constructs one, `cantorEquiv`, from triangular numbers, and proves `2 * e (x, y) = (x + y)² + 3x + y`. Swapping the coordinates gives the second case, so both branches of the conclusion occur. `cantor_rigidity_exercised` and `classification_exercised` apply the candidate theorems to it; the second keeps the archive clause `FewIfBelow` as a hypothesis. `pairing_hypothesis_nonvacuous` exhibits a real polynomial and a bijection that satisfy the hypothesis of the archive clause `PairingUnique`. `rigidity_excludes_zero_linear_part` shows that the conclusion has force: no bijection has `2 * e (x, y) = (x + y)²`.

**Verdict #74: Gate-B `PASS`, specification `PASS`.** All eight locked signatures are identical to the stored types. The module proves an internal equivalence of one archive file and a clause-level partial arrow between two others. It adds no edge to the hypergraph.

### 3.4 Module #75: an exact reduction of R8, not a proof of R8

Source: [DirectArrow_W11_R8_Unconditional_Complete.lean](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L1-L1116). Archive files: [MordellPlaneCurves.lean](../../statements_only/statements_only/MordellPlaneCurves.lean#L1-L72), [EffectiveMordell.lean](../../statements_only/statements_only/EffectiveMordell.lean#L1-L123). R8 is the arrow `MordellPlaneCurves.Statement → EffectiveMordell.Statement`.

| Gate | Candidate constant | Agreement | Constants in type: total / archive / candidate | Axioms |
|---|---|---|---|---|
| hand-written | `W11R8.places_equiv_dvr_points` | identical | `73` / `9` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W11R8.forms_eq_valuation_forms` | identical | `72` / `11` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W11R8.smooth_genus_equiv` | identical up to binder names | `17` / `7` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W11R8.valuationGenus_iff_dvr_divisors` | identical | `98` / `8` / `1` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W11R8.stalk_field_or_dvr` | identical | `25` / `4` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W11R8.place_has_center` | identical | `68` / `9` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W11R8.exists_stalk_eq_valuationRing` | identical | `69` / `9` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W11R8.localRing_injective` | identical | `23` / `5` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W11R8.normalized_place_ext` | identical up to binder names | `42` / `3` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W11R8.valuationGenus_equiv` | identical up to binder names | `13` / `2` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W11R8.rational_genus_eq_zero` | identical up to binder names | `22` / `2` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W11R8.horizontal_line_not_large` | identical | `15` / `2` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W11R8.mordellPlaneCurves_iff_plane` | identical | `3` / `2` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W11R8.effectiveMordell_iff_height_and_planeGenus` | identical | `5` / `3` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W11R8.planeGenus_iff_function_fields` | identical up to binder names | `47` / `9` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W11R8.r8_iff_function_fields` | identical up to binder names | `48` / `10` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W11R8.planeGenus_iff_realization_and_comparison` | identical up to binder names | `47` / `9` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `W11R8.r8_iff_realization_and_comparison` | identical up to binder names | `48` / `10` / `0` | `propext, Classical.choice, Quot.sound` |

**What is proved, each with its literal type.**

- **Places and points.** For every archive curve `C : SmoothCurve AlgebraicNumbers` there is an equivalence between the archive's normalized places of the function field and the points whose stalk is a discrete valuation ring, and it matches the two rings inside the function field:

```lean
∀ C : SmoothCurve AlgebraicNumbers,
  ∃ e : Place C.field ≃ {p : C.X // IsDiscreteValuationRing (C.X.presheaf.stalk p)},
    ∀ v, SmoothCurve.localRing (e v).1 = v.1.valuationSubring.toSubring
```

- **Regular differentials.** `C.forms = ⨅ v : Place C.field, SmoothCurve.formsOn (K := C.field) AlgebraicNumbers {z : C.field | v.1 z ≤ 1}`: the archive's regular differentials are the differentials regular at every normalized place.
- **Genus transport.** The valuation genus `Genus K g` is invariant under isomorphism of fields over `AlgebraicNumbers`, and the differential genus `C.genus` of archive curves is invariant under isomorphism of function fields. The place-indexed divisor formula that defines `Genus C.field g` is equivalent to the same formula indexed by the discrete-valuation points. This last gate is the only one whose type contains a candidate-defined constant, `W11R8.stalkPlace`. Also gated: `Genus (RatFunc AlgebraicNumbers) g → g = 0`.
- **The reduction.** `EffectiveMordell.Statement ↔ MordellPlaneCurves.Statement ∧ PlaneGenus`, and `PlaneGenus` is equivalent to the conjunction of two lemmas:

```lean
-- Realization
∀ (K : Type) [Field K] [Algebra AlgebraicNumbers K] (t : K),
  Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ K →
  ∀ g : ℕ, 2 ≤ g → Genus K g → ∃ C : SmoothCurve AlgebraicNumbers, Nonempty (K ≃ₐ[AlgebraicNumbers] C.field)
-- Comparison
∀ (C : SmoothCurve AlgebraicNumbers) (t : C.field),
  Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ C.field →
  ((∃ g : ℕ, 2 ≤ g ∧ Genus C.field g) ↔ 2 ≤ C.genus)
```

The equivalence is exact in both forms. Without a premise, `PlaneGenus ↔ Realization ∧ Comparison`. For the arrow, `(MordellPlaneCurves.Statement → EffectiveMordell.Statement) ↔ (MordellPlaneCurves.Statement → Realization ∧ Comparison)`. The consumer derives `r8_of_two_lemmas`, `two_lemmas_of_r8` and `r8_iff_planeGenus_under_premise` from the candidate theorems.

**What is not proved.** Ten scans over the `95` stored constants find no proof of R8, of the reverse arrow, of `PlaneGenus`, of either archive statement, of `Realization`, of `Comparison`, of `MordellPlaneCurves.Statement → PlaneGenus`, and no inhabitant of `SmoothCurve AlgebraicNumbers`. The structural theorems quantify over all archive curves and the module constructs none. That does not weaken the equivalences, but it means the two lemmas remain open obligations. R8 keeps its `[derived]` status in the [Lean inventory](../../wiki/pages/08-lean-inventory.md#r8-r9-and-the-condensed-graph).

**Verdict #75: Gate-B `PASS`, specification `QUALIFY`.** Every theorem is stated exactly and proved. The qualification is about scope and naming: the file is called `…R8_Unconditional_Complete`, while the module proves a reduction of R8 and not R8. The module docstring and the [author report](astra_w11_r8_unconditional.md), which says `PARTIAL`, are accurate. The wiki should tag the place bijection, the differential identity, the genus transport and the two-lemma equivalence as `[lean-direct]`, and nothing more.

### 3.5 Module #76: a literal witness of `GlobalModel`

Source: [Wave11_BMY_GlobalModel_277a_Complete.lean](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L1-L2829). Archive file: [BogomolovMiyaokaYau.lean](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L1-L331).

| Gate | Candidate constant | Agreement | Constants in type: total / archive / candidate | Axioms |
|---|---|---|---|---|
| hand-written | `Wave11BMY277.globalModel277` | identical | `1` / `1` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `Wave11BMY277.curve277` | identical | `3` / `1` / `0` | `propext, Classical.choice, Quot.sound` |
| hand-written | `Wave11BMY277.arithmeticModel` | identical | `1` / `0` / `0` | definition; covered by §2.2 |
| hand-written | `Wave11BMY277.f277` | reducible | `11` / `0` / `2` | definition; covered by §2.2 |
| hand-written | `Wave11BMY277.genericIncl` | identical | `7` / `0` / `2` | definition; covered by §2.2 |
| hand-written | `Wave11BMY277.genus277` | identical | `8` / `1` / `1` | `propext, Classical.choice, Quot.sound` |
| hand-written | `Wave11BMY277.isStable277` | identical | `10` / `1` / `4` | `propext, Classical.choice, Quot.sound` |
| hand-written | `Wave11BMY277.isModel277` | identical | `10` / `1` / `4` | `propext, Classical.choice, Quot.sound` |
| hand-written | `Wave11BMY277.integral_generator` | identical | `14` / `1` / `8` | `propext, Classical.choice, Quot.sound` |
| hand-written | `Wave11BMY277.rationalForm_nonzero` | identical | `22` / `4` / `2` | `propext, Classical.choice, Quot.sound` |
| hand-written | `Wave11BMY277.integral_affine` | identical | `4` / `0` / `2` | `propext, Classical.choice, Quot.sound` |
| hand-written | `Wave11BMY277.finite_chart_singular_iff` | identical up to binder names | `34` / `0` / `1` | `propext, Quot.sound` |
| hand-written | `Wave11BMY277.infinity_chart_singular_iff` | identical up to binder names | `34` / `0` / `1` | `propext, Quot.sound` |

**Literal type, no hypothesis, no local redefinition.** The stored type of `Wave11BMY277.globalModel277` is the single constant `BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel`, owned by the archive module: one constant in the type, no binder, no universe parameter. My transcription of the archive definition in fully qualified archive names is identical to the stored value:

```lean
def GlobalModel : Prop := ∃ (C : SmoothCurve ℚ) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 ℚ))) (i : C.X ⟶ 𝒳),
  2 ≤ C.genus ∧ IsStable C f i
```

No candidate constant shares a name with an archive constant (§2.2). The witness is the tuple `⟨curve277, arithmeticModel, f277, genericIncl, genus277.ge, isStable277⟩`, and each component is gated above. The one `reducible` entry is `f277`: its stored type is written with the candidate's abbreviations `model (𝓞 ℚ) ⟶ aff (𝓞 ℚ)`, which unfold to `arithmeticModel ⟶ Spec (.of (𝓞 ℚ))`. `fills_clause7` puts the theorem in position seven of the seven-clause `BogomolovMiyaokaYau.Statement`, and a scan confirms that the module does not prove that whole statement.

**The five `IsModel` fields.** The consumer restates each field with its literal archive type and takes it from `isModel277`:

| Field | Literal type checked | Why it is not vacuous |
|---|---|---|
| `fibre` | `IsPullback genericIncl curve277.hom f277 (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 ℚ) ℚ)))` | `curve277.X` is by definition the fibre product of the model with `Spec ℚ`, and `curve277.hom` its projection (`curve277_X`, `curve277_hom`, both by `rfl`). |
| `proper` | `IsProper f277` | The model is the pushout of two affine charts `Spec (AdjoinRoot …)` over `𝓞 ℚ` along their overlap, and it is nonempty (`nonempty_model`). |
| `flat` | `Flat f277` | Same model. |
| `reduced` | `GeometricallyReduced f277` | Same model; the condition covers every fibre, including the singular one over `277`. |
| `nodes` | `∀ y, ∃ U δ, y ∈ U ∧ IsChart f277 U δ` | `IsChart` demands an affine open over an affine base open and a derivation that is `IsDualising` (a Jacobian determinant of a presentation) and `IsNodal` (the quotient by its range is formally unramified over the base). |

The three fields of the archive curve structure (`smooth`, `proper`, `integral`) are checked in the same way.

**Genus two.** `genus277 : curve277.genus = 2`, where the archive defines `genus` as `finrank ℚ` of the regular differentials. A `finrank` of `0` would also be returned for an infinite-dimensional space; a value of `2` rules that out, and the consumer derives `Module.Finite ℚ curve277.forms` from it (`forms_finite`).

**The stability clause.** The archive asks, at every point `y`, for a degree `n > 0`, a pluricanonical tensor `ω` and an affine open `W ∋ y` such that for every archive generator `ϑ` on an open `U` there is a section `a` with `ω = restrict a • power n ϑ` and `U ⊓ W = 𝒳.basicOpen a`. The consumer restates this literally (`s_degree`) and in the sharper form with `n = 1` at every point (`s_degree_one`). Three checks show that it is exercised and not degenerate:

- Archive generators exist on both integral charts (`integral_generator`), the charts are affine (`integral_affine`) and the generating forms are nonzero (`rationalForm_nonzero`).
- `stability_exercised` applies the clause to these generators at an arbitrary point and obtains the tensor, the open and the section with both equations.
- `stability_coefficient_nonzero` proves that any section satisfying the basic-open equation on a chart is nonzero: the basic open of `0` is empty, while two nonempty opens of the integral surface meet. So the equation cannot be met trivially, and `stability_exercised_nonzero` states the clause with `a ≠ 0`.

`reassembled` rebuilds `GlobalModel` from the parts that the consumer checked, with the anonymous constructor.

**The two chart equations have one singular point, over `277`.** Two gated theorems hold for all `x y : R` in every commutative ring `R`:

```lean
chart277 x y = 0 ∧ (3*x^2 + 2*x + 1)*y + 2*x + 1 = 0 ∧ 2*y + x^3+x^2+x+1 = 0 ↔ (277 : R) = 0 ∧ x = 22 ∧ y = 101
chartInfinity x y = 0 ∧ (3*x^2+2*x+1)*y + 4*x^3+5*x^4 = 0 ∧ 2*y+x^3+x^2+x+1 = 0 ↔ (277 : R) = 0 ∧ x = 63 ∧ y = 103
```

They use only `propext` and `Quot.sound`. So a ring carries a singular point of a chart only if `277 = 0` in it, and then the point is unique. The consumer adds the context, each item a kernel-checked theorem: `chart277` is `y² + (x³ + x² + x + 1) y = -x² - x` and equals the candidate's `equation false`, the polynomial whose root is adjoined to form the chart ring; the two side polynomials are its formal partial derivatives (first-order expansions, by `ring`); the two chart equations correspond under `u = 1/x`, `v = y/x³`; `(63, 103)` is the same point as `(22, 101)` modulo `277`; that point is singular modulo `277`; and the finite chart has no singular point over `ℚ` or over `ZMod p` for `p = 2, 3, 5`.

An independent exact computation `[computed]` agrees. Write the finite chart as `y² + h y = f` with `h = x³ + x² + x + 1` and `f = -x² - x`. The discriminant of the sextic `4f + h²` is `1,134,592` `= 2^12 · 277`, so the genus-two discriminant has absolute value `277`; a brute-force search over the `78` primes up to `397` finds rational singular points only at `277`, namely `(22, 101)` and `(63, 103)`; the Hessian determinant there is `124` modulo `277`, nonzero, so the point is an ordinary double point; and the equation takes the value `1,137,362` at `(22, 101)`, of `277`-adic valuation `1`. The identification with the database label `277.a.277.1` rests on the author report and on this discriminant; no database was queried.

**Verdict #76: Gate-B `PASS`, specification `PASS`.** The theorem has the literal archive type with no hypothesis. The five fields, the genus and the stability clause are genuine and are exercised on concrete data. The scope is the `GlobalModel` conjunct alone; the other six conjuncts of `BogomolovMiyaokaYau.Statement` are untouched, and the module adds no edge to the hypergraph.

---

## 4. Census and component count

### 4.1 Cumulative 76-module census

| Stratum | Modules | Physical lines | Stored declarations | Path-sorted TSV SHA-256 |
|---|---:|---:|---:|---|
| Audit #19 and #20 (*gate-b-v14.tsv* *(private archive)*) | `70` | `62,186` | `9,265` | `2f758c68ecf371fa76344c5fb1e30c2fcaa1f441068a38b8b26d9589cd40ddcb` |
| Audit #21 | `71` (`+1`) | `62,533` (`+347`) | `9,307` (`+42`) | `452edd489ba55d2ad5d412beddb325827ee4ffc16d51090e82b9dce034717e89` |
| Audit #22 ([report](../wave-10/carbon_audit_astra_w10_x7_m72.md#L45-L51)) | `72` (`+1`) | `63,693` (`+1,160`) | `9,475` (`+168`) | `52242728900531f8c0e297dbea1827679552bcaf16c2a4d7a8cd8972dd2c53b1` |
| Module #73 | `+1` | `+1,283` | `+158` | — |
| Module #74 | `+1` | `+1,056` | `+144` | — |
| Module #75 | `+1` | `+1,116` | `+95` | — |
| Module #76 | `+1` | `+2,829` | `+403` | — |
| **Cumulative, Gate-B #23** | **`76`** (`+4`) | **`69,977`** (`+6,284`) | **`10,275`** (`+800`) | **`bca48f7b2739e8e54a48338e6da8d66a54f7bff6d8a23ae3ced45e45748d72e6`** |

The ledger has one row per module, `path<TAB>lines<TAB>stored declarations<TAB>sha256<LF>`, sorted by path in code-point order; its digest is the SHA-256 of the `10,553` concatenated bytes. It consists of the 70 rows of `gate-b-v14.tsv` and the six rows below (tab-separated). The same procedure reproduces the published digests of Audits #21 and #22 from their 71 and 72 rows, which confirms the row format and the two rows added by those audits.

```text
attacks/lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean	1056	144	42610a9f2a642f597e79625ceb3fe03ce8858872dee52ac43104def006700b40
attacks/lean_direct/DirectArrow_W10_SkolemPositivity_SkolemProblem.lean	1283	158	67f341a48121f8362f2953c88c5b1c8cce589e7b3a294efdba167239bfcd0da2
attacks/lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean	1116	95	ea1a08f1dc944ee00f3dbc3055dead06f875bf2c05c85c15c0430b3f072900ea
attacks/lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean	347	42	ffb4366090ba0f1d56ae455bd649c73d456d301232d1900ffc809291ad444f2f
attacks/lean_direct/Wave10_Wall2_FermatSeptic_AllQuintics_And_SexticSymmetries.lean	1160	168	8b400b5a02eecc871c067022b78c260b5666832c2b10d531167305c88ade03ae
attacks/lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean	2829	403	ff5a2c724e3bba4ae326456a6a6df297f3343da0dd152b1ec341e07672e0db28
```

The concurrent [Audit #24](gateb_lean_audit_w11_m77_m79_fable.md) recompiled Modules #73 to #76 for its own census and makes no specification statement about them. Its independent run reports the same four `.olean` digests, the same stored-declaration and theorem counts and the same 76-module ledger digest.

### 4.2 Generating components of the 41-file hypergraph

None of the four modules stores a full-file arrow (§2.2 and the scans of §3), so no edge is added. I recomputed the count from the campaign's edge list, the nine unary arrows R1 to R9 of the [Lean inventory](../../wiki/pages/08-lean-inventory.md#seven-full-file-implications) and the two joint edges E08-Joint and E09-Joint of the [dependency graph](../../wiki/pages/01-dependency-graph.md#from-33-to-32-generating-sccs). R8 and R9 are tagged `[derived]` there.

| Edge set | Components | Derived | **Generating** | Closure from generators | Irredundant |
|---|---:|---:|---:|---:|---|
| With R8 (`[derived]`) | `40` | `8` | **`32`** | `41/41` | yes |
| Without R8 | `41` | `9` | **`32`** | `41/41` | yes |

The count is **`32`** either way, because `MordellPlaneCurves` is already derived from `EffectiveMordell` by the certified arrow R2. Dropping R8 only splits the one two-file component. The qualified status of Module #75 therefore does not affect the count. Removing any one generator loses coverage in both cases, and greedy minimisation from all 41 files also ends at `32`.

The count `32` is the state at this audit's pin. Module #78, committed later, is outside this audit. The concurrent Audit #24 reports that it adds the arrow `EffectiveSubspace → FueterPolyaExplicit` and moves the count to `31`. The two counts refer to different pins and do not conflict.

---

## 5. Disclosures and limits

- **Mathlib objects were not rebuilt.** The audit used the prebuilt Mathlib objects of the pinned toolchain, as every earlier audit did. Archive files, candidates and consumers were compiled fresh.
- **The 72 earlier modules were custody-matched, not recompiled.** For each of them this audit re-measured the source digest and the line count at the pin and reproduced the published ledger digests. Their stored-declaration counts are the certified ledger values. Only the `800` declarations of Modules #73 to #76 were counted here. The concurrent Audit #24 reports that it recompiled every module at its pin and obtained the same 76-row digest (§4.1).
- **Archive statements are premises.** Modules #73, #74 and #75 prove implications whose hypotheses are archive statements. Their consistency is the working premise of the campaign and is not tested here.
- **Hand-transcribed scope.** Gates cover the headline theorems and every theorem that mentions an archive `Statement`. Internal lemmas were re-checked by the kernel and audited for axioms, not transcribed.
- **Conditional theorems of #73.** A2 and B2 depend on numeric domination hypotheses whose joint satisfiability is open.
- **Curves over the algebraic numbers in #75.** No archive curve over `AlgebraicNumbers` is constructed, so the structural theorems are not exercised on an example.
- **Database label in #76.** The label `277.a.277.1` was not checked against a database; the discriminant and the singular locus were.
- **Supplementary probes.** The equation-lemma probe, the name-collision probe, the object-reproducibility probes and the computer-algebra check ran outside the temporary-directory pipeline. They support the explanations in §2 and §3 and no verdict depends on them alone.
- **Reruns.** The fresh pipeline was run 2, 3, 3, 4 times for Modules #73 to #76. Every attempt ended with status `ok`. The reruns added consumer checks (the public-theorem scan, the pairing witness, the non-degeneracy theorem) and corrected the wording of my own consumer docstrings; the tables report the last attempt. No candidate was ever changed.

## 6. Verdicts

| Module | SHA-256 | Compile / replay / audit | Stored declarations | Gate-B | Specification |
|---|---|---|---:|---|---|
| #73 `DirectArrow_W10_SkolemPositivity_SkolemProblem` | `67f341a48121f8362f2953c88c5b1c8cce589e7b3a294efdba167239bfcd0da2` | 36.651 s / 8.446 s / 9.612 s | `158` | `PASS` | `PASS` |
| #74 `DirectArrow_W10_ClassGroups_PolynomialValues_Collapse` | `42610a9f2a642f597e79625ceb3fe03ce8858872dee52ac43104def006700b40` | 23.884 s / 9.024 s / 10.750 s | `144` | `PASS` | `PASS` |
| #75 `DirectArrow_W11_R8_Unconditional_Complete` | `ea1a08f1dc944ee00f3dbc3055dead06f875bf2c05c85c15c0430b3f072900ea` | 16.477 s / 9.393 s / 16.125 s | `95` | `PASS` | **`QUALIFY`** |
| #76 `Wave11_BMY_GlobalModel_277a_Complete` | `ff5a2c724e3bba4ae326456a6a6df297f3343da0dd152b1ec341e07672e0db28` | 110.288 s / 12.882 s / 12.322 s | `403` | `PASS` | `PASS` |

Cumulative: **`76/76`** modules, **`69,977`** lines, **`10,275`** stored declarations, ledger SHA-256 `bca48f7b2739e8e54a48338e6da8d66a54f7bff6d8a23ae3ced45e45748d72e6`, **`32`** generating components.

---

## Appendix: auditor-written Lean sources

These are the exact sources compiled in the last fresh-pipeline attempt. Each consumer file is the text of its appendix with the single marker line replaced by the code of Appendix A; every file is UTF-8 and ends with one line feed. The digests of the complete files are the consumer source digests of §3.1.

### Appendix A. Consumer tools, shared by the four consumers

````lean
/-! ## Gate-B #23 consumer tools (auditor-authored) -/

namespace GateB23Tools
open Lean Elab Command Meta

def archiveModules : Array Name := #[`AbcInequalityFields, `AbcInequalityRationals, `AbcInequalityRelative, `ArtinHolomorphy, `BogomolovMiyaokaYau, `BombieriLangConjecture, `BombieriLangHeights, `BombieriLangHypersurface, `ClassGroupsAndFields, `DedekindConjecture, `EffectiveFaltings, `EffectiveFaltingsCosets, `EffectiveMordell, `EffectiveMordellSharp, `EffectiveRidout, `EffectiveRoth, `EffectiveShafarevich, `EffectiveSubspace, `ErdosSzemeredi, `ExtendedRiemannHypothesis, `FourTermEquation, `FueterPolyaConjecture, `FueterPolyaExplicit, `HeightConjecture, `LangSilvermanConjecture, `MordellPlaneCurves, `PolynomialValues, `SerreUniformityQuestion, `ShafarevichVarieties, `SharpMordellConjecture, `SkolemPositivity, `SkolemProblem, `SzpiroConjecture, `SzpiroConjectureSharp, `TorsionConjecture, `UniformBombieriLang, `UniformMordellCount, `UniformMordellCountSharp, `VojtaConjecture, `ZilberPinkConjecture, `ZilberPinkHeights]
def candidateModules : Array Name := #[`DirectArrow_W10_SkolemPositivity_SkolemProblem, `DirectArrow_W10_ClassGroups_PolynomialValues_Collapse, `DirectArrow_W11_R8_Unconditional_Complete, `Wave11_BMY_GlobalModel_277a_Complete]

def ownerOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `consumer

def kindOf (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _  => "axiom"
  | .defnInfo _   => "def"
  | .thmInfo _    => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "constructor"
  | .recInfo _    => "recursor"

/-- Structural equality that ignores binder names but compares binder annotations. -/
partial def sameUpToBinderNames : Expr → Expr → Bool
  | .forallE _ d1 b1 i1, .forallE _ d2 b2 i2 =>
      i1 == i2 && sameUpToBinderNames d1 d2 && sameUpToBinderNames b1 b2
  | .lam _ d1 b1 i1, .lam _ d2 b2 i2 =>
      i1 == i2 && sameUpToBinderNames d1 d2 && sameUpToBinderNames b1 b2
  | .letE _ t1 v1 b1 _, .letE _ t2 v2 b2 _ =>
      sameUpToBinderNames t1 t2 && sameUpToBinderNames v1 v2 && sameUpToBinderNames b1 b2
  | .app f1 a1, .app f2 a2 => sameUpToBinderNames f1 f2 && sameUpToBinderNames a1 a2
  | .mdata _ e1, .mdata _ e2 => sameUpToBinderNames e1 e2
  | .proj n1 i1 e1, .proj n2 i2 e2 => n1 == n2 && i1 == i2 && sameUpToBinderNames e1 e2
  | e1, e2 => e1.equal e2

/-- Strongest syntactic agreement level of two expressions, if any. -/
def syntacticLevel (a b : Expr) : Option String :=
  if a.equal b then some "identical"
  else if a == b && sameUpToBinderNames a b then some "identical-up-to-binder-names"
  else if a == b then some "alpha-equivalent"
  else none

def describe (env : Environment) (n : Name) (ci : ConstantInfo) : MessageData :=
  let used := (ci.type.getUsedConstantsAsSet.toArray).qsort Name.lt
  let cand := used.filter fun c => candidateModules.contains (ownerOf env c)
  let arch := used.filter fun c => archiveModules.contains (ownerOf env c)
  m!"{n} | kind={kindOf ci} | owner={ownerOf env n} | universe-params={ci.levelParams.length} | type constants: {used.size} total, {arch.size} archive-owned, {cand.size} candidate-owned {cand}"

/-- `#literal_type c : T` succeeds only if the stored type of `c` equals the freshly elaborated closed
term `T`. Nothing is unified against `c`, so no hypothesis, implicit argument or universe parameter can
be absorbed. The strongest level reached is reported. -/
elab "#literal_type " id:ident " : " t:term : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let env := (← getEnv).setExporting false
  let some ci := env.find? n | throwError "unknown constant {n}"
  unless ci.levelParams.isEmpty do throwError "{n} has universe parameters {ci.levelParams}"
  let how ← liftTermElabM do
    let e ← Term.elabType t
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar || e.hasFVar || e.hasLevelParam then throwError "expected type is not closed: {e}"
    if let some lvl := syntacticLevel ci.type e then return lvl
    if ← withReducibleAndInstances (isDefEq ci.type e) then return "reducible-defeq"
    throwError "LITERAL-MISMATCH {n}\nstored:\n{ci.type}\nexpected:\n{e}"
  logInfo m!"LITERAL-OK[{how}] {describe env n ci}"

/-- `#same_type a b` succeeds only if the stored types of the two constants coincide. -/
elab "#same_type " a:ident b:ident : command => do
  let na ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let nb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let env := (← getEnv).setExporting false
  let some ca := env.find? na | throwError "unknown constant {na}"
  let some cb := env.find? nb | throwError "unknown constant {nb}"
  unless ca.levelParams.isEmpty && cb.levelParams.isEmpty do
    throwError "universe parameters present: {ca.levelParams} {cb.levelParams}"
  let how ← match syntacticLevel ca.type cb.type with
    | some lvl => pure lvl
    | none => throwError "SAME-TYPE-MISMATCH {na} vs {nb}\nfirst:\n{ca.type}\nsecond:\n{cb.type}"
  logInfo m!"SAME-TYPE-OK[{how}] locked={na} candidate: {describe env nb cb}"

/-- `#no_stored_proof M : T` scans every constant owned by module `M` and fails if one of them has a
type definitionally equal to `T`. -/
elab "#no_stored_proof " m:ident " : " t:term : command => do
  let env := (← getEnv).setExporting false
  let some idx := env.getModuleIdx? m.getId | throwError "module {m.getId} is not imported"
  let names := env.header.moduleData[idx.toNat]!.constNames
  let hits ← liftTermElabM do
    let e ← Term.elabType t
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let mut hits : Array Name := #[]
    for n in names do
      let some ci := env.find? n | continue
      if ci.levelParams.isEmpty then
        let same ← (try withoutModifyingState (isDefEq ci.type e) catch _ => pure false)
        if ci.type == e || same then hits := hits.push n
    return hits
  unless hits.isEmpty do throwError "STORED-PROOF-FOUND {hits}"
  logInfo m!"NO-STORED-PROOF-OK module={m.getId} scanned={names.size} target={t}"

/-- `#literal_value c := T` succeeds only if the stored definitional value of `c` equals the freshly
elaborated closed term `T` (used to check the auditor's transcription of an archive definition). -/
elab "#literal_value " id:ident " := " t:term : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let env := (← getEnv).setExporting false
  let some ci := env.find? n | throwError "unknown constant {n}"
  let some v := ci.value? | throwError "{n} has no definitional value"
  unless ci.levelParams.isEmpty do throwError "{n} has universe parameters {ci.levelParams}"
  let how ← liftTermElabM do
    let e ← Term.elabTerm t (some ci.type)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar || e.hasFVar || e.hasLevelParam then throwError "expected value is not closed: {e}"
    if let some lvl := syntacticLevel v e then return lvl
    throwError "LITERAL-VALUE-MISMATCH {n}\nstored:\n{v}\nexpected:\n{e}"
  logInfo m!"LITERAL-VALUE-OK[{how}] {n} | kind={kindOf ci} | owner={ownerOf env n}"

/-- Prints the field names of a structure. -/
elab "#structure_fields " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let env := (← getEnv).setExporting false
  logInfo m!"STRUCTURE-FIELDS {n} | owner={ownerOf env n} | fields={(getStructureFields env n).toList}"

/-- `#public_theorem_scan M` classifies every constant stored by module `M` and re-declares each public
theorem in the consumer environment as `theorem GateB23Recheck.<name> : <stored type> := <name>`, so
that the kernel checks every exported theorem once more against the freshly compiled archive. It fails
if a stored type mentions `sorryAx` or an archive placeholder. -/
elab "#public_theorem_scan " m:ident : command => do
  let env := (← getEnv).setExporting false
  let some idx := env.getModuleIdx? m.getId | throwError "module {m.getId} is not imported"
  let names := env.header.moduleData[idx.toNat]!.constNames
  let mut pubThm : Array Name := #[]
  let mut pubDef : Nat := 0
  let mut privThm : Nat := 0
  let mut privDef : Nat := 0
  let mut aux : Nat := 0
  let mut endpoints : Nat := 0
  let mut stmtLevel : Array Name := #[]
  for n in names do
    let some ci := env.find? n | throwError "constant {n} of {m.getId} not found"
    let isThm := match ci with
      | .thmInfo _ => true
      | _ => false
    let user := (privateToUserName? n).getD n
    let used := ci.type.getUsedConstantsAsSet.toArray
    let arch := used.filter fun c => archiveModules.contains (ownerOf env c)
    let cand := used.filter fun c => candidateModules.contains (ownerOf env c)
    if used.contains ``sorryAx then throwError "{n} mentions sorryAx in its type"
    if arch.any (fun c => c.isStr && c.getString! == "statement" && c.getPrefix.isAtomic) then
      throwError "{n} mentions an archive placeholder in its type"
    if arch.any (fun c => c.isStr && c.getString! == "Statement" && c.getPrefix.isAtomic) then
      stmtLevel := stmtLevel.push n
    if user.isInternalDetail then
      aux := aux + 1
    else if isPrivateName n then
      if isThm then
        privThm := privThm + 1
      else
        privDef := privDef + 1
    else
      if isThm then
        pubThm := pubThm.push n
        if cand.isEmpty && !arch.isEmpty then
          endpoints := endpoints + 1
      else
        pubDef := pubDef + 1
  for n in pubThm do
    let some ci := env.find? n | throwError "constant {n} of {m.getId} not found"
    liftCoreM <| addDecl <| Declaration.thmDecl
      { name := `GateB23Recheck ++ n, levelParams := ci.levelParams, type := ci.type,
        value := mkConst n (ci.levelParams.map mkLevelParam) }
  let listed := String.intercalate "," ((stmtLevel.qsort Name.lt).toList.map toString)
  logInfo m!"PUBLIC-THEOREMS-OK module={m.getId} | stored={names.size} | public-theorems-rechecked={pubThm.size} | public-defs={pubDef} | private-theorems={privThm} | private-defs={privDef} | auxiliary={aux} | archive-vocabulary-endpoints={endpoints} | statement-level={stmtLevel.size} | names={listed}"

/-- Hand-written literal gate: a kernel-checked consumer theorem, the strict stored-type comparison and
the genuine `#print axioms`. -/
macro "#gate " nm:ident " := " c:ident " : " t:term : command =>
  `(theorem $nm : $t := $c
    #literal_type $c : $t
    #print axioms $c)

end GateB23Tools

open GateB23Tools
````

### Appendix B. Consumer for Module #73

Complete-file SHA-256 `dc6f025ae95551763a76ebae1b7c661c721f6552b6a1362085035b13f5b535bd`; output SHA-256 `c8d0a27c419305a9e86191cae5f7f25b4108a0da23fb5194a1150ba72f09bbf4`; consumer object SHA-256 `07bed2469ef6f862cb58a8473d3ec26a2cc018cd15b453400f2ccf81a57ee14e`.

````lean
import Mathlib
import SkolemPositivity
import SkolemProblem
import DirectArrow_W10_SkolemPositivity_SkolemProblem

set_option autoImplicit false

-- [consumer prelude: Appendix A is inserted here verbatim]


namespace GateB23Consumer.M73

/-! ### 1. Locked signatures, copied verbatim from section 1.2 of the W10-07 brief -/

theorem L_A1 (h : SkolemPositivity.Statement) :
    (∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound B) ∧
    SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision ∧
    (∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧
      SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic
        SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod B) ∧
    (∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧
      SkolemProblem.Arithmetic.Roth.Subspace.PositivityThresholdWith N ∧
      SkolemProblem.Arithmetic.Roth.Subspace.PositivityFiniteWith N) :=
  _root_.skolemPositivity_implies_computable_thresholds h
#same_type L_A1 skolemPositivity_implies_computable_thresholds
#print axioms skolemPositivity_implies_computable_thresholds

theorem L_A2
    (hE : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists)
    {Nf : ℕ → ℕ → ℕ} (hS : SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith Nf)
    {N0 N1 : ℕ → ℕ → ℕ}
    (hD : SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyWith
      (fun _ β Q => SkolemPositivity.Arithmetic.Roth.Positivity.IsStableClass β Q ∨
        SkolemPositivity.Arithmetic.Roth.Positivity.IsOscillatingClass β Q) N0 N1)
    (hdom : SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant)
    (h1 : ∀ k H j : ℕ, j ≤ k →
      SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod j * (Nf j H + 1) + (k - j) +
        SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod k ≤
          SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit k H)
    (h2 : ∀ k H : ℕ,
      SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod k * (N0 k H + N1 k H + 1) ≤
        SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit k H) :
    SkolemProblem.Arithmetic.Roth.Subspace.skolemBound_explicit ∧
    SkolemProblem.Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit ∧
    SkolemProblem.Arithmetic.Roth.Subspace.positivity_explicit :=
  _root_.skolemPositivity_explicit_of_dominations hE hS hD hdom h1 h2
#same_type L_A2 skolemPositivity_explicit_of_dominations
#print axioms skolemPositivity_explicit_of_dominations

theorem L_B1 (h : SkolemPositivity.Statement) :
    SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable ∧
    SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet ∧
    (∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound B) ∧
    SkolemProblem.Arithmetic.Roth.Subspace.computable_skolemExplicit ∧
    SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision ∧
    (∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧
      SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic
        SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod B) ∧
    (∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧
      SkolemProblem.Arithmetic.Roth.Subspace.PositivityThresholdWith N ∧
      SkolemProblem.Arithmetic.Roth.Subspace.PositivityFiniteWith N) :=
  _root_.skolemPositivity_implies_skolemProblem_computable h
#same_type L_B1 skolemPositivity_implies_skolemProblem_computable
#print axioms skolemPositivity_implies_skolemProblem_computable

theorem L_B2
    (hE : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists)
    {Nf : ℕ → ℕ → ℕ} (hS : SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith Nf)
    {N0 N1 : ℕ → ℕ → ℕ}
    (hD : SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyWith
      (fun _ β Q => SkolemPositivity.Arithmetic.Roth.Positivity.IsStableClass β Q ∨
        SkolemPositivity.Arithmetic.Roth.Positivity.IsOscillatingClass β Q) N0 N1)
    (hdom : SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant)
    (h1 : ∀ k H j : ℕ, j ≤ k →
      SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod j * (Nf j H + 1) + (k - j) +
        SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod k ≤
          SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit k H)
    (h2 : ∀ k H : ℕ,
      SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod k * (N0 k H + N1 k H + 1) ≤
        SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit k H) :
    SkolemProblem.Statement :=
  _root_.skolemPositivity_implies_skolemProblem_of_dominations hE hS hD hdom h1 h2
#same_type L_B2 skolemPositivity_implies_skolemProblem_of_dominations
#print axioms skolemPositivity_implies_skolemProblem_of_dominations

theorem L_B3 (h : SkolemProblem.Statement) :
    SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple ∧
    SkolemPositivity.Arithmetic.Roth.Positivity.ultimatePositivitySimple :=
  _root_.skolemProblem_implies_positivitySimple_and_ultimate h
#same_type L_B3 skolemProblem_implies_positivitySimple_and_ultimate
#print axioms skolemProblem_implies_positivitySimple_and_ultimate

/-! ### 2. The packaging equivalence (hand-written literal type) -/

#gate iff_three := W10Skolem.skolemProblem_statement_iff_three :
  SkolemProblem.Statement ↔
    SkolemProblem.Arithmetic.Roth.Subspace.skolemBound_explicit ∧
    SkolemProblem.Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit ∧
    SkolemProblem.Arithmetic.Roth.Subspace.positivity_explicit

/-! ### 3. Shape of the two archive statements (transcribed from the statement files) -/

#literal_value SkolemProblem.Statement :=
  SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable ∧
  SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet ∧
  SkolemProblem.Arithmetic.Roth.Subspace.skolemBound_explicit ∧
  SkolemProblem.Arithmetic.Roth.Subspace.computable_skolemExplicit ∧
  SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision ∧
  SkolemProblem.Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit ∧
  SkolemProblem.Arithmetic.Roth.Subspace.positivity_explicit

#literal_value SkolemPositivity.Statement :=
  SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists ∧
  SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount ∧
  SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdEffective ∧
  SkolemPositivity.Arithmetic.Roth.Positivity.PositivityStableOrOscillating ∧
  SkolemPositivity.Arithmetic.Roth.Positivity.PositivityTame ∧
  SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant ∧
  SkolemPositivity.Arithmetic.Roth.Positivity.PositivityOrderFive ∧
  SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant ∧
  SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple ∧
  SkolemPositivity.Arithmetic.Roth.Positivity.ultimatePositivitySimple

/-! ### 4. Clause map: which of the seven target clauses the hypothesis supplies literally -/

theorem clause1 (h : SkolemPositivity.Statement) :
    SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable :=
  (_root_.skolemPositivity_implies_skolemProblem_computable h).1

theorem clause2 (h : SkolemPositivity.Statement) :
    SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet :=
  (_root_.skolemPositivity_implies_skolemProblem_computable h).2.1

theorem clause4 (h : SkolemPositivity.Statement) :
    SkolemProblem.Arithmetic.Roth.Subspace.computable_skolemExplicit :=
  (_root_.skolemPositivity_implies_skolemProblem_computable h).2.2.2.1

theorem clause5 (h : SkolemPositivity.Statement) :
    SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision :=
  (_root_.skolemPositivity_implies_skolemProblem_computable h).2.2.2.2.1

/-- Clause 4 needs no hypothesis at all. -/
theorem clause4_unconditional : SkolemProblem.Arithmetic.Roth.Subspace.computable_skolemExplicit :=
  W10Skolem.skolemExplicit_primrec.to_comp

/-- Clause 5 of the target is clause 9 of the hypothesis, up to the duplicated definitions. -/
theorem clause5_is_source_clause9 (h : SkolemPositivity.Statement) :
    SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision :=
  h.2.2.2.2.2.2.2.2.1

theorem clause3_weak (h : SkolemPositivity.Statement) :
    ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound B :=
  (_root_.skolemPositivity_implies_skolemProblem_computable h).2.2.1

theorem clause6_weak (h : SkolemPositivity.Statement) :
    ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧
      SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic
        SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod B :=
  (_root_.skolemPositivity_implies_skolemProblem_computable h).2.2.2.2.2.1

theorem clause7_weak (h : SkolemPositivity.Statement) :
    ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧
      SkolemProblem.Arithmetic.Roth.Subspace.PositivityThresholdWith N ∧
      SkolemProblem.Arithmetic.Roth.Subspace.PositivityFiniteWith N :=
  (_root_.skolemPositivity_implies_skolemProblem_computable h).2.2.2.2.2.2

/-- With the three explicit-bound clauses (3, 6, 7) supplied separately, the literal archive statement is
assembled position by position; positions 1, 2, 4, 5 are filled from `SkolemPositivity.Statement`. -/
theorem assemble_target (h : SkolemPositivity.Statement)
    (h3 : SkolemProblem.Arithmetic.Roth.Subspace.skolemBound_explicit)
    (h6 : SkolemProblem.Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit)
    (h7 : SkolemProblem.Arithmetic.Roth.Subspace.positivity_explicit) : SkolemProblem.Statement :=
  ⟨clause1 h, clause2 h, h3, clause4 h, clause5 h, h6, h7⟩

/-- The conclusion of B1 is a consequence of the full target, so B1 is a weakening of the full-file
arrow and not a different claim. -/
theorem b1_conclusion_of_target (h : SkolemProblem.Statement) :
    SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable ∧
    SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet ∧
    (∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound B) ∧
    SkolemProblem.Arithmetic.Roth.Subspace.computable_skolemExplicit ∧
    SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision ∧
    (∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧
      SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic
        SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod B) ∧
    (∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧
      SkolemProblem.Arithmetic.Roth.Subspace.PositivityThresholdWith N ∧
      SkolemProblem.Arithmetic.Roth.Subspace.PositivityFiniteWith N) :=
  ⟨h.1, h.2.1,
    ⟨SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit, h.2.2.2.1, h.2.2.1⟩,
    h.2.2.2.1, h.2.2.2.2.1,
    ⟨SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit, h.2.2.2.1, h.2.2.2.2.2.1⟩,
    ⟨SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit, W10Skolem.signsExplicit_primrec.to_comp,
      h.2.2.2.2.2.2⟩⟩

/-! ### 5. Reverse direction: clauses 9 and 10 of the ten-clause hypothesis file -/

theorem rev_clause9 (h : SkolemProblem.Statement) :
    SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple :=
  (_root_.skolemProblem_implies_positivitySimple_and_ultimate h).1

theorem rev_clause10 (h : SkolemProblem.Statement) :
    SkolemPositivity.Arithmetic.Roth.Positivity.ultimatePositivitySimple :=
  (_root_.skolemProblem_implies_positivitySimple_and_ultimate h).2

theorem assemble_source (h : SkolemProblem.Statement)
    (c1 : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists)
    (c2 : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount)
    (c3 : SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdEffective)
    (c4 : SkolemPositivity.Arithmetic.Roth.Positivity.PositivityStableOrOscillating)
    (c5 : SkolemPositivity.Arithmetic.Roth.Positivity.PositivityTame)
    (c6 : SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant)
    (c7 : SkolemPositivity.Arithmetic.Roth.Positivity.PositivityOrderFive)
    (c8 : SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant) :
    SkolemPositivity.Statement :=
  ⟨c1, c2, c3, c4, c5, c6, c7, c8, rev_clause9 h, rev_clause10 h⟩

/-! ### 6. No stored declaration is a full-file arrow or a whole archive statement -/

#no_stored_proof DirectArrow_W10_SkolemPositivity_SkolemProblem :
  SkolemPositivity.Statement → SkolemProblem.Statement
#no_stored_proof DirectArrow_W10_SkolemPositivity_SkolemProblem :
  SkolemProblem.Statement → SkolemPositivity.Statement
#no_stored_proof DirectArrow_W10_SkolemPositivity_SkolemProblem : SkolemProblem.Statement
#no_stored_proof DirectArrow_W10_SkolemPositivity_SkolemProblem : SkolemPositivity.Statement

end GateB23Consumer.M73

/-! ### Every exported theorem: inventory and kernel re-check in this consumer -/

#public_theorem_scan DirectArrow_W10_SkolemPositivity_SkolemProblem

#print axioms GateB23Consumer.M73.assemble_target
#print axioms GateB23Consumer.M73.assemble_source
#print axioms GateB23Consumer.M73.b1_conclusion_of_target
#print axioms SkolemPositivity.statement
#print axioms SkolemProblem.statement
````

### Appendix C. Consumer for Module #74

Complete-file SHA-256 `be3432883c1c3dc336b7911ad68242497318009066e80c584ab9cf8781d4de4e`; output SHA-256 `cd15f146f165d74f097a240d6fd127845b17b640ae84de20cb2c1913ee24d8a8`; consumer object SHA-256 `dbf04eb823f007ceb3c19088908848fec80a50eb4028b0eca3ed3b356b44bb42`.

````lean
import Mathlib
import PolynomialValues
import FueterPolyaConjecture
import ClassGroupsAndFields
import DirectArrow_W10_ClassGroups_PolynomialValues_Collapse

set_option autoImplicit false

-- [consumer prelude: Appendix A is inserted here verbatim]


namespace GateB23Consumer.M74

/-! ### 1. Locked signatures, copied verbatim from section 1.2 of the W10-08 brief -/

theorem L_A1a
    (f : PolynomialValues.Arithmetic.Deduction.BinaryValues.BinaryPolynomial)
    (hL : PolynomialValues.Arithmetic.Deduction.BinaryValues.LandauFew f) :
    ¬ (Set.range (Nat.cast : ℕ → ℚ) ⊆
      Set.range (PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation f)) :=
  W10Collapse.landauFew_not_nat_subset f hL
#same_type L_A1a W10Collapse.landauFew_not_nat_subset
#print axioms W10Collapse.landauFew_not_nat_subset

theorem L_A1b (h : PolynomialValues.Statement) :
    FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NotOntoNat :=
  W10Collapse.polynomialValues_implies_notOntoNat h
#same_type L_A1b W10Collapse.polynomialValues_implies_notOntoNat
#print axioms W10Collapse.polynomialValues_implies_notOntoNat

theorem L_A2a (C : ℕ → ℕ) :
    ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.AllCountsWith C ↔
      ClassGroupsAndFields.CountingFields.UnramifiedOutsideWith C ∧
      ClassGroupsAndFields.CountingFields.MalleUpperWith C ∧
      ClassGroupsAndFields.CountingFields.ClassGroupTorsionWith C :=
  W10Collapse.classGroups_allCountsWith_iff_three C
#same_type L_A2a W10Collapse.classGroups_allCountsWith_iff_three
#print axioms W10Collapse.classGroups_allCountsWith_iff_three

theorem L_A2b :
    ClassGroupsAndFields.Statement ↔
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith
        (fun d l g =>
          ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
            ((d + 1) * l) g) :=
  W10Collapse.classGroups_statement_iff_three_leaves
#same_type L_A2b W10Collapse.classGroups_statement_iff_three_leaves
#print axioms W10Collapse.classGroups_statement_iff_three_leaves

theorem L_B1 (e : ℕ × ℕ ≃ ℕ) (d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      ((x : ℤ) + (y : ℤ)) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + g) :
    g = 0 ∧ ((d = 3 ∧ e' = 1) ∨ (d = 1 ∧ e' = 3)) :=
  W10Collapse.cantor_rigidity e d e' g hval
#same_type L_B1 W10Collapse.cantor_rigidity
#print axioms W10Collapse.cantor_rigidity

theorem L_B2 (e : ℕ × ℕ ≃ ℕ) (a b c d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      a * (x : ℤ) ^ 2 + 2 * b * (x : ℤ) * (y : ℤ) + c * (y : ℤ) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + g)
    (hfew : PolynomialValues.Arithmetic.Deduction.BinaryValues.FewIfBelow) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ g = 0 ∧ ((d = 3 ∧ e' = 1) ∨ (d = 1 ∧ e' = 3)) :=
  W10Collapse.pairing_values_classification e a b c d e' g hval hfew
#same_type L_B2 W10Collapse.pairing_values_classification
#print axioms W10Collapse.pairing_values_classification

theorem L_B3 (h : PolynomialValues.Statement) :
    FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique :=
  W10Collapse.polynomialValues_implies_pairingUnique h
#same_type L_B3 W10Collapse.polynomialValues_implies_pairingUnique
#print axioms W10Collapse.polynomialValues_implies_pairingUnique

theorem L_B4 (h : PolynomialValues.Statement) :
    FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique ∧
    FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NotOntoNat :=
  W10Collapse.polynomialValues_implies_two_integer_conjuncts h
#same_type L_B4 W10Collapse.polynomialValues_implies_two_integer_conjuncts
#print axioms W10Collapse.polynomialValues_implies_two_integer_conjuncts

/-! ### 2. Supporting exports (hand-written literal types) -/

#gate five3 := W10Collapse.classGroups_countsFive_iff_three :
  ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials ↔
    ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith
      ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
    ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith
      ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
    ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith
      (fun d l g =>
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
          ((d + 1) * l) g)

#gate five_six := W10Collapse.fiveExponentials_implies_sixExponentials :
  ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials →
    ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.countsSixExponentials

#gate deg2 := W10Collapse.pairing_totalDegree_two :
  PolynomialValues.Statement → ∀ (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ),
    (∀ x y : ℕ, MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) → f.totalDegree = 2

/-! ### 3. Shape of the three archive statements (transcribed from the statement files) -/

#literal_value ClassGroupsAndFields.Statement :=
  ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials ∧
  ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.countsSixExponentials

/-- The archive statement unfolds, definitionally, to exactly ten leaf clauses. -/
theorem statement_ten_leaves : ClassGroupsAndFields.Statement ↔
    (ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.DiscriminantMultiplicityWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.NearlyLinearWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith
        (fun d l g =>
          ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
            ((d + 1) * l) g)) ∧
    (ClassGroupsAndFields.CountingFields.UnramifiedOutsideWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst ∧
      ClassGroupsAndFields.CountingFields.DiscriminantMultiplicityWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst ∧
      ClassGroupsAndFields.CountingFields.NearlyLinearWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst ∧
      ClassGroupsAndFields.CountingFields.MalleUpperWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst ∧
      ClassGroupsAndFields.CountingFields.ClassGroupTorsionWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst) :=
  Iff.rfl

/-- The three leaves are literally leaves 1, 4 and 5 of the ten. -/
theorem three_leaves_positions (h : ClassGroupsAndFields.Statement) :
    ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
      ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith
        (fun d l g =>
          ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
            ((d + 1) * l) g) :=
  ⟨h.1.1, h.1.2.2.2.1, h.1.2.2.2.2⟩

/-- Round trip through the candidate's equivalence: three leaves give back all ten. -/
theorem ten_from_three
    (h1 : ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith
      ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant)
    (h4 : ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith
      ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant)
    (h5 : ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith
      (fun d l g =>
        ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
          ((d + 1) * l) g)) :
    ClassGroupsAndFields.Statement :=
  W10Collapse.classGroups_statement_iff_three_leaves.mpr ⟨h1, h4, h5⟩

#literal_value PolynomialValues.Statement := PolynomialValues.FewValues ∧ PolynomialValues.Sectors

theorem polynomialValues_shape : PolynomialValues.Statement ↔
    PolynomialValues.Arithmetic.Deduction.BinaryValues.FewIfBelow ∧
    (PolynomialValues.Arithmetic.Deduction.AnySector.DegreeTwo ∧
      PolynomialValues.Arithmetic.Deduction.SectorPacking.SectorPacking) :=
  Iff.rfl

#literal_value FueterPolyaConjecture.Statement :=
  FueterPolyaConjecture.IntegerStatement ∧ FueterPolyaConjecture.RationalCase

/-- The Fueter–Pólya archive statement has five leaf clauses. -/
theorem fueterPolya_shape : FueterPolyaConjecture.Statement ↔
    (FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique ∧
      FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NotOntoNat ∧
      FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NoIntPairing) ∧
    (FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.NoRatPairing ∧
      ∀ A : ℕ, A = FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst →
        FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective (24 + 2 * A)) :=
  Iff.rfl

/-! ### 4. Clause map into `FueterPolyaConjecture.Statement` -/

/-- Leaves 1 and 2 of five come from `PolynomialValues.Statement`; leaves 3, 4, 5 must be supplied. -/
theorem assemble_fueterPolya (h : PolynomialValues.Statement)
    (h3 : FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NoIntPairing)
    (hR : FueterPolyaConjecture.RationalCase) : FueterPolyaConjecture.Statement :=
  ⟨⟨W10Collapse.polynomialValues_implies_pairingUnique h,
      W10Collapse.polynomialValues_implies_notOntoNat h, h3⟩, hR⟩

/-- The hypothesis in leaf form: the three leaf clauses of `PolynomialValues.Statement` give
`PairingUnique`. -/
theorem pairingUnique_of_three_clauses
    (hfew : PolynomialValues.Arithmetic.Deduction.BinaryValues.FewIfBelow)
    (hdeg : PolynomialValues.Arithmetic.Deduction.AnySector.DegreeTwo)
    (hsec : PolynomialValues.Arithmetic.Deduction.SectorPacking.SectorPacking) :
    FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique :=
  W10Collapse.polynomialValues_implies_pairingUnique ⟨hfew, hdeg, hsec⟩

/-- Restates the conclusion of `cantor_rigidity` as membership in a two-element set. -/
theorem cantor_conclusion_form (e : ℕ × ℕ ≃ ℕ) (d e' g : ℤ)
    (hval : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      ((x : ℤ) + (y : ℤ)) ^ 2 + d * (x : ℤ) + e' * (y : ℤ) + g) :
    g = 0 ∧ (d, e') ∈ ({(3, 1), (1, 3)} : Set (ℤ × ℤ)) := by
  obtain ⟨hg, h | h⟩ := W10Collapse.cantor_rigidity e d e' g hval
  · exact ⟨hg, Or.inl (Prod.ext h.1 h.2)⟩
  · exact ⟨hg, Or.inr (Prod.ext h.1 h.2)⟩

/-! ### 5. Non-vacuity: a machine-checked Cantor bijection satisfies the pairing hypotheses -/

/-- Triangular numbers, defined without division. -/
def tri : ℕ → ℕ
  | 0 => 0
  | s + 1 => tri s + (s + 1)

theorem two_tri (s : ℕ) : 2 * tri s = s * (s + 1) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h : tri (s + 1) = tri s + (s + 1) := rfl
    rw [h, Nat.mul_add, ih]
    ring

theorem tri_mono : Monotone tri :=
  monotone_nat_of_le_succ fun s => by
    have h : tri (s + 1) = tri s + (s + 1) := rfl
    omega

/-- Cantor's pairing polynomial `((x + y)² + 3x + y) / 2`, written with triangular numbers. -/
def cantor (p : ℕ × ℕ) : ℕ := tri (p.1 + p.2) + p.1

theorem cantor_injective : Function.Injective cantor := by
  have key : ∀ {a b a' b' : ℕ}, a + b < a' + b' → tri (a + b) + a < tri (a' + b') + a' := by
    intro a b a' b' hlt
    have h1 : tri (a + b + 1) ≤ tri (a' + b') := tri_mono hlt
    have h2 : tri (a + b + 1) = tri (a + b) + (a + b + 1) := rfl
    omega
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  simp only [cantor] at h
  rcases lt_trichotomy (x + y) (x' + y') with hlt | heq | hgt
  · exact absurd h (ne_of_lt (key hlt))
  · rw [heq] at h
    have hx : x = x' := by omega
    have hy : y = y' := by omega
    rw [hx, hy]
  · exact absurd h.symm (ne_of_lt (key hgt))

theorem cantor_surjective : Function.Surjective cantor := by
  intro n
  induction n with
  | zero => exact ⟨(0, 0), rfl⟩
  | succ n ih =>
    obtain ⟨⟨x, y⟩, hxy⟩ := ih
    simp only [cantor] at hxy
    cases y with
    | zero =>
      refine ⟨(0, x + 1), ?_⟩
      have h : tri (0 + (x + 1)) = tri (x + 0) + (x + 1) := by
        rw [Nat.zero_add, Nat.add_zero]
        rfl
      simp only [cantor]
      omega
    | succ y =>
      refine ⟨(x + 1, y), ?_⟩
      have h : x + 1 + y = x + (y + 1) := by omega
      simp only [cantor]
      rw [h]
      omega

/-- The Cantor polynomial as an equivalence `ℕ × ℕ ≃ ℕ`. -/
noncomputable def cantorEquiv : ℕ × ℕ ≃ ℕ := Equiv.ofBijective cantor ⟨cantor_injective, cantor_surjective⟩

theorem cantor_formula (x y : ℕ) :
    2 * (cantorEquiv (x, y) : ℤ) = ((x : ℤ) + (y : ℤ)) ^ 2 + 3 * (x : ℤ) + 1 * (y : ℤ) + 0 := by
  have h : 2 * tri (x + y) = (x + y) * (x + y + 1) := two_tri _
  have h' : (2 : ℤ) * (tri (x + y) : ℤ) = ((x : ℤ) + y) * ((x : ℤ) + y + 1) := by exact_mod_cast h
  have hc : cantorEquiv (x, y) = tri (x + y) + x := rfl
  rw [hc]
  push_cast
  linarith

/-- The hypothesis of `cantor_rigidity` is satisfiable with `(d, e', g) = (3, 1, 0)`. -/
theorem rigidity_hypothesis_first : ∃ e : ℕ × ℕ ≃ ℕ, ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
    ((x : ℤ) + (y : ℤ)) ^ 2 + 3 * (x : ℤ) + 1 * (y : ℤ) + 0 :=
  ⟨cantorEquiv, cantor_formula⟩

/-- ... and, by swapping the coordinates, with `(d, e', g) = (1, 3, 0)`: both branches of the
conclusion occur. -/
theorem rigidity_hypothesis_second : ∃ e : ℕ × ℕ ≃ ℕ, ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
    ((x : ℤ) + (y : ℤ)) ^ 2 + 1 * (x : ℤ) + 3 * (y : ℤ) + 0 := by
  refine ⟨(Equiv.prodComm ℕ ℕ).trans cantorEquiv, fun x y => ?_⟩
  have h := cantor_formula y x
  have hc : ((Equiv.prodComm ℕ ℕ).trans cantorEquiv) (x, y) = cantorEquiv (y, x) := rfl
  rw [hc, h]
  ring

/-- The hypothesis of the archive clause `PairingUnique` is satisfiable: a real polynomial that
agrees with a bijection `ℕ × ℕ ≃ ℕ` on the lattice points of the quadrant. -/
theorem pairing_hypothesis_nonvacuous :
    ∃ (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ),
      (∀ x y : ℕ, MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) ∧
      2 * f = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 + 3 * MvPolynomial.X 0 + MvPolynomial.X 1 := by
  refine ⟨MvPolynomial.C (1 / 2) *
      ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 + 3 * MvPolynomial.X 0 + MvPolynomial.X 1),
    cantorEquiv, fun x y => ?_, ?_⟩
  · have h := cantor_formula x y
    have h' : (2 : ℝ) * (cantorEquiv (x, y) : ℝ) = ((x : ℝ) + y) ^ 2 + 3 * x + y := by
      have h2 := congrArg (fun z : ℤ => (z : ℝ)) h
      push_cast at h2
      linarith
    simp only [map_mul, map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · rw [← mul_assoc]
    have h2 : (2 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.C (1 / 2) = 1 := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin 2) (R := ℝ)) 2, ← map_mul]
      norm_num
    rw [h2, one_mul]

/-- The locked rigidity theorem, applied to the Cantor bijection: its hypothesis holds and the first
branch of its conclusion is the true one. -/
theorem cantor_rigidity_exercised :
    (0 : ℤ) = 0 ∧ (((3 : ℤ) = 3 ∧ (1 : ℤ) = 1) ∨ ((3 : ℤ) = 1 ∧ (1 : ℤ) = 3)) :=
  W10Collapse.cantor_rigidity cantorEquiv 3 1 0 cantor_formula

theorem cantor_formula_general (x y : ℕ) :
    2 * (cantorEquiv (x, y) : ℤ) =
      1 * (x : ℤ) ^ 2 + 2 * 1 * (x : ℤ) * (y : ℤ) + 1 * (y : ℤ) ^ 2 + 3 * (x : ℤ) + 1 * (y : ℤ) + 0 := by
  rw [cantor_formula]
  ring

/-- The locked classification theorem, applied to the Cantor bijection (the archive clause
`FewIfBelow` stays a hypothesis). -/
theorem classification_exercised
    (hfew : PolynomialValues.Arithmetic.Deduction.BinaryValues.FewIfBelow) :
    (1 : ℤ) = 1 ∧ (1 : ℤ) = 1 ∧ (1 : ℤ) = 1 ∧ (0 : ℤ) = 0 ∧
      (((3 : ℤ) = 3 ∧ (1 : ℤ) = 1) ∨ ((3 : ℤ) = 1 ∧ (1 : ℤ) = 3)) :=
  W10Collapse.pairing_values_classification cantorEquiv 1 1 1 3 1 0 cantor_formula_general hfew

/-- The conclusion of the rigidity theorem excludes other coefficients, so the hypothesis is not
satisfiable for them: for instance no bijection has `2 e(x, y) = (x + y)²`. -/
theorem rigidity_excludes_zero_linear_part :
    ¬ ∃ e : ℕ × ℕ ≃ ℕ, ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      ((x : ℤ) + (y : ℤ)) ^ 2 + 0 * (x : ℤ) + 0 * (y : ℤ) + 0 := by
  rintro ⟨e, he⟩
  obtain ⟨_, h | h⟩ := W10Collapse.cantor_rigidity e 0 0 0 he
  · exact absurd h.1 (by norm_num)
  · exact absurd h.1 (by norm_num)

/-! ### 6. No stored declaration is a full-file arrow or a whole archive statement -/

#no_stored_proof DirectArrow_W10_ClassGroups_PolynomialValues_Collapse :
  PolynomialValues.Statement → FueterPolyaConjecture.Statement
#no_stored_proof DirectArrow_W10_ClassGroups_PolynomialValues_Collapse :
  FueterPolyaConjecture.Statement → PolynomialValues.Statement
#no_stored_proof DirectArrow_W10_ClassGroups_PolynomialValues_Collapse :
  PolynomialValues.Statement → ClassGroupsAndFields.Statement
#no_stored_proof DirectArrow_W10_ClassGroups_PolynomialValues_Collapse :
  ClassGroupsAndFields.Statement → PolynomialValues.Statement
#no_stored_proof DirectArrow_W10_ClassGroups_PolynomialValues_Collapse :
  ClassGroupsAndFields.Statement → FueterPolyaConjecture.Statement
#no_stored_proof DirectArrow_W10_ClassGroups_PolynomialValues_Collapse :
  FueterPolyaConjecture.Statement → ClassGroupsAndFields.Statement
#no_stored_proof DirectArrow_W10_ClassGroups_PolynomialValues_Collapse : ClassGroupsAndFields.Statement
#no_stored_proof DirectArrow_W10_ClassGroups_PolynomialValues_Collapse : PolynomialValues.Statement
#no_stored_proof DirectArrow_W10_ClassGroups_PolynomialValues_Collapse : FueterPolyaConjecture.Statement

end GateB23Consumer.M74

/-! ### Every exported theorem: inventory and kernel re-check in this consumer -/

#public_theorem_scan DirectArrow_W10_ClassGroups_PolynomialValues_Collapse

#print axioms GateB23Consumer.M74.statement_ten_leaves
#print axioms GateB23Consumer.M74.ten_from_three
#print axioms GateB23Consumer.M74.assemble_fueterPolya
#print axioms GateB23Consumer.M74.cantor_rigidity_exercised
#print axioms GateB23Consumer.M74.pairing_hypothesis_nonvacuous
#print axioms GateB23Consumer.M74.rigidity_excludes_zero_linear_part
#print axioms PolynomialValues.statement
#print axioms FueterPolyaConjecture.statement
#print axioms ClassGroupsAndFields.statement
````

### Appendix D. Consumer for Module #75

Complete-file SHA-256 `0922f718826ec3059a43f253e8a7c96a56874ffbe073598cb54be425a8ad511d`; output SHA-256 `7d33a93edc6c61ce4f4cfd122a5146bc0b2f9044f4251e19f273d767dcb0b6f8`; consumer object SHA-256 `2f8b804c56e320a7431601b47b96637883269938d6b0baf94954ee7dad932d27`.

````lean
import Mathlib
import MordellPlaneCurves
import EffectiveMordell
import DirectArrow_W11_R8_Unconditional_Complete

set_option autoImplicit false

-- [consumer prelude: Appendix A is inserted here verbatim]


namespace GateB23Consumer.M75

-- Only archive namespaces are opened; the candidate namespace `W11R8` is never opened.
open EffectiveMordell.Arithmetic EffectiveMordell.Arithmetic.PlaneModel IntermediateField
open scoped WithZero

/-! ### 1. Places, points and regular differentials (hand-written literal types) -/

#gate places := W11R8.places_equiv_dvr_points :
  ∀ C : SmoothCurve AlgebraicNumbers,
    ∃ e : Place C.field ≃ {p : C.X // IsDiscreteValuationRing (C.X.presheaf.stalk p)},
      ∀ v, SmoothCurve.localRing (e v).1 = v.1.valuationSubring.toSubring

#gate forms := W11R8.forms_eq_valuation_forms :
  ∀ C : SmoothCurve AlgebraicNumbers,
    C.forms = ⨅ v : Place C.field, SmoothCurve.formsOn (K := C.field) AlgebraicNumbers
      {z : C.field | v.1 z ≤ 1}

#gate genus_equiv := W11R8.smooth_genus_equiv :
  ∀ (C D : SmoothCurve AlgebraicNumbers), (C.field ≃ₐ[AlgebraicNumbers] D.field) → C.genus = D.genus

#gate dvr_divisors := W11R8.valuationGenus_iff_dvr_divisors :
  ∀ (C : SmoothCurve AlgebraicNumbers) (g : ℕ),
    Genus C.field g ↔ ∃ N : ℤ,
      ∀ D : {p : C.X // IsDiscreteValuationRing (C.X.presheaf.stalk p)} →₀ ℤ, N ≤ D.degree →
        (Module.finrank AlgebraicNumbers (Submodule.span AlgebraicNumbers
          {z : C.field | ∀ p, (W11R8.stalkPlace C p).1 z ≤ WithZero.exp (D p)}) : ℤ) + g = D.degree + 1

#gate stalk := W11R8.stalk_field_or_dvr :
  ∀ (C : SmoothCurve AlgebraicNumbers) (p : C.X),
    IsField (C.X.presheaf.stalk p) ∨ IsDiscreteValuationRing (C.X.presheaf.stalk p)

#gate center := W11R8.place_has_center :
  ∀ (C : SmoothCurve AlgebraicNumbers) (v : Place C.field),
    ∃ p : C.X, SmoothCurve.localRing p ≤ v.1.valuationSubring.toSubring

#gate stalk_eq := W11R8.exists_stalk_eq_valuationRing :
  ∀ (C : SmoothCurve AlgebraicNumbers) (v : Place C.field),
    ∃ p : C.X, IsDiscreteValuationRing (C.X.presheaf.stalk p) ∧
      SmoothCurve.localRing p = v.1.valuationSubring.toSubring

#gate inj := W11R8.localRing_injective :
  ∀ C : SmoothCurve AlgebraicNumbers, Function.Injective (fun p : C.X => SmoothCurve.localRing p)

#gate ext := W11R8.normalized_place_ext :
  ∀ {K : Type} [Field K] [Algebra AlgebraicNumbers K] {v w : Place K}, v.1.IsEquiv w.1 → v = w

#gate vg_equiv := W11R8.valuationGenus_equiv :
  ∀ {K L : Type} [Field K] [Field L] [Algebra AlgebraicNumbers K] [Algebra AlgebraicNumbers L]
    (_ : K ≃ₐ[AlgebraicNumbers] L) (g : ℕ), Genus K g ↔ Genus L g

#gate rat0 := W11R8.rational_genus_eq_zero :
  ∀ {g : ℕ}, Genus (RatFunc AlgebraicNumbers) g → g = 0

#gate hline := W11R8.horizontal_line_not_large :
  ¬ HasLargeHeight (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) AlgebraicNumbers)

/-! ### 2. The reduction of R8 (hand-written literal types) -/

#gate iff_plane := W11R8.mordellPlaneCurves_iff_plane :
  MordellPlaneCurves.Statement ↔ CurveHeights.Plane

#gate em_iff := W11R8.effectiveMordell_iff_height_and_planeGenus :
  EffectiveMordell.Statement ↔ MordellPlaneCurves.Statement ∧ SmoothCurve.PlaneGenus

#gate pg_ff := W11R8.planeGenus_iff_function_fields :
  SmoothCurve.PlaneGenus ↔
    ∀ (L : Type) [Field L] [Algebra AlgebraicNumbers L] (t : L),
      Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ L →
      ((∃ g : ℕ, 2 ≤ g ∧ Genus L g) ↔ ∃ C : SmoothCurve AlgebraicNumbers,
        Nonempty (L ≃ₐ[AlgebraicNumbers] C.field) ∧ 2 ≤ C.genus)

#gate r8_ff := W11R8.r8_iff_function_fields :
  (MordellPlaneCurves.Statement → EffectiveMordell.Statement) ↔
    (MordellPlaneCurves.Statement →
      ∀ (L : Type) [Field L] [Algebra AlgebraicNumbers L] (t : L),
        Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ L →
        ((∃ g : ℕ, 2 ≤ g ∧ Genus L g) ↔ ∃ C : SmoothCurve AlgebraicNumbers,
          Nonempty (L ≃ₐ[AlgebraicNumbers] C.field) ∧ 2 ≤ C.genus))

#gate pg_two := W11R8.planeGenus_iff_realization_and_comparison :
  SmoothCurve.PlaneGenus ↔
    (∀ (K : Type) [Field K] [Algebra AlgebraicNumbers K] (t : K),
      Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ K →
      ∀ g : ℕ, 2 ≤ g → Genus K g →
      ∃ C : SmoothCurve AlgebraicNumbers, Nonempty (K ≃ₐ[AlgebraicNumbers] C.field)) ∧
    (∀ (C : SmoothCurve AlgebraicNumbers) (t : C.field),
      Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ C.field →
      ((∃ g : ℕ, 2 ≤ g ∧ Genus C.field g) ↔ 2 ≤ C.genus))

#gate r8_two := W11R8.r8_iff_realization_and_comparison :
  (MordellPlaneCurves.Statement → EffectiveMordell.Statement) ↔
    (MordellPlaneCurves.Statement →
      (∀ (K : Type) [Field K] [Algebra AlgebraicNumbers K] (t : K),
        Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ K →
        ∀ g : ℕ, 2 ≤ g → Genus K g →
        ∃ C : SmoothCurve AlgebraicNumbers, Nonempty (K ≃ₐ[AlgebraicNumbers] C.field)) ∧
      (∀ (C : SmoothCurve AlgebraicNumbers) (t : C.field),
        Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ C.field →
        ((∃ g : ℕ, 2 ≤ g ∧ Genus C.field g) ↔ 2 ≤ C.genus)))

/-! ### 3. Shape of the two archive statements (transcribed from the statement files) -/

#literal_value EffectiveMordell.Statement :=
  EffectiveMordell.Arithmetic.CurveHeights.Plane ∧ EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus

#literal_value MordellPlaneCurves.Statement :=
  MordellPlaneCurves.ExplicitBounds.CurveHeights.mordell_height_max_le

/-! ### 4. What the reduction does and does not give -/

/-- High-genus realization: the first residual lemma. -/
abbrev Realization : Prop :=
  ∀ (K : Type) [Field K] [Algebra AlgebraicNumbers K] (t : K),
    Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ K →
    ∀ g : ℕ, 2 ≤ g → Genus K g →
    ∃ C : SmoothCurve AlgebraicNumbers, Nonempty (K ≃ₐ[AlgebraicNumbers] C.field)

/-- Genus comparison on existing models: the second residual lemma. -/
abbrev Comparison : Prop :=
  ∀ (C : SmoothCurve AlgebraicNumbers) (t : C.field),
    Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ C.field →
    ((∃ g : ℕ, 2 ≤ g ∧ Genus C.field g) ↔ 2 ≤ C.genus)

/-- Sufficiency: the two lemmas give the literal full-file arrow R8. -/
theorem r8_of_two_lemmas (hR : Realization) (hC : Comparison) :
    MordellPlaneCurves.Statement → EffectiveMordell.Statement :=
  W11R8.r8_iff_realization_and_comparison.mpr (fun _ => ⟨hR, hC⟩)

/-- Necessity under the arithmetic premise. -/
theorem two_lemmas_of_r8 (arrow : MordellPlaneCurves.Statement → EffectiveMordell.Statement)
    (hm : MordellPlaneCurves.Statement) : Realization ∧ Comparison :=
  W11R8.r8_iff_realization_and_comparison.mp arrow hm

/-- Without the arithmetic premise the two lemmas are exactly the `PlaneGenus` conjunct. -/
theorem planeGenus_iff_two_lemmas : SmoothCurve.PlaneGenus ↔ Realization ∧ Comparison :=
  W11R8.planeGenus_iff_realization_and_comparison

/-- The already certified arrow R2 is a projection of the module's equivalence. -/
theorem r2_projection (h : EffectiveMordell.Statement) : MordellPlaneCurves.Statement :=
  (W11R8.effectiveMordell_iff_height_and_planeGenus.mp h).1

/-- R8 is exactly the missing `PlaneGenus` conjunct under the arithmetic premise. -/
theorem r8_iff_planeGenus_under_premise :
    (MordellPlaneCurves.Statement → EffectiveMordell.Statement) ↔
      (MordellPlaneCurves.Statement → SmoothCurve.PlaneGenus) :=
  ⟨fun arrow hm => (arrow hm).2,
    fun h hm => W11R8.effectiveMordell_iff_height_and_planeGenus.mpr ⟨hm, h hm⟩⟩

/-- The first gate yields a bijection between normalized places and discrete-valuation points. -/
theorem bijection_used (C : SmoothCurve AlgebraicNumbers) :
    Nonempty (Place C.field ≃ {p : C.X // IsDiscreteValuationRing (C.X.presheaf.stalk p)}) :=
  let ⟨e, _⟩ := W11R8.places_equiv_dvr_points C
  ⟨e⟩

/-! ### 5. The module stores no proof of R8, of `PlaneGenus`, or of either residual lemma -/

#no_stored_proof DirectArrow_W11_R8_Unconditional_Complete :
  MordellPlaneCurves.Statement → EffectiveMordell.Statement
#no_stored_proof DirectArrow_W11_R8_Unconditional_Complete :
  EffectiveMordell.Statement → MordellPlaneCurves.Statement
#no_stored_proof DirectArrow_W11_R8_Unconditional_Complete : SmoothCurve.PlaneGenus
#no_stored_proof DirectArrow_W11_R8_Unconditional_Complete : EffectiveMordell.Statement
#no_stored_proof DirectArrow_W11_R8_Unconditional_Complete : MordellPlaneCurves.Statement
#no_stored_proof DirectArrow_W11_R8_Unconditional_Complete : Realization
#no_stored_proof DirectArrow_W11_R8_Unconditional_Complete : Comparison
#no_stored_proof DirectArrow_W11_R8_Unconditional_Complete :
  MordellPlaneCurves.Statement → SmoothCurve.PlaneGenus
#no_stored_proof DirectArrow_W11_R8_Unconditional_Complete : Nonempty (SmoothCurve AlgebraicNumbers)
#no_stored_proof DirectArrow_W11_R8_Unconditional_Complete : SmoothCurve AlgebraicNumbers

end GateB23Consumer.M75

/-! ### Every exported theorem: inventory and kernel re-check in this consumer -/

#public_theorem_scan DirectArrow_W11_R8_Unconditional_Complete

#print axioms GateB23Consumer.M75.r8_of_two_lemmas
#print axioms GateB23Consumer.M75.two_lemmas_of_r8
#print axioms GateB23Consumer.M75.r8_iff_planeGenus_under_premise
#print axioms MordellPlaneCurves.statement
#print axioms EffectiveMordell.statement
````

### Appendix E. Consumer for Module #76

Complete-file SHA-256 `beee8dd924644351e61940f40fad052cf7d6cad56c5b8985bf6009f0935b763f`; output SHA-256 `921420aa63db25200b72e8fde018bac03824a704d89aea43038abcd64212965d`; consumer object SHA-256 `28daaa191f6ee2cc1ac450b1c8b6157198cc1e88e0867c3a20ba6c5a8c66febd`.

````lean
import Mathlib
import BogomolovMiyaokaYau
import Wave11_BMY_GlobalModel_277a_Complete

set_option autoImplicit false

-- [consumer prelude: Appendix A is inserted here verbatim]


namespace GateB23Consumer.M76

-- Only Mathlib namespaces are opened; archive and candidate names are written out in full.
open CategoryTheory AlgebraicGeometry NumberField KaehlerDifferential
open scoped TensorProduct

/-! ### 1. The headline: the literal archive proposition, with no hypothesis -/

#gate g1 := Wave11BMY277.globalModel277 :
  BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel

-- The archive definition, transcribed from the statement file.
#literal_value BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel :=
  ∃ (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve ℚ) (𝒳 : Scheme.{0})
    (f : 𝒳 ⟶ Spec (.of (𝓞 ℚ))) (i : C.X ⟶ 𝒳),
    2 ≤ C.genus ∧ BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsStable C f i

#literal_value BogomolovMiyaokaYau.Statement :=
  BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ComputableBounds ∧
  BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.SectionIdentities ∧
  BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.DegreeIdentities ∧
  BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeIdentities ∧
  BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.RankEq ∧
  BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.FibreIdentities ∧
  BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel

/-- The witness fills position seven of the seven-clause archive statement. -/
theorem fills_clause7
    (c1 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ComputableBounds)
    (c2 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.SectionIdentities)
    (c3 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.DegreeIdentities)
    (c4 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeIdentities)
    (c5 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.RankEq)
    (c6 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.FibreIdentities) :
    BogomolovMiyaokaYau.Statement :=
  ⟨c1, c2, c3, c4, c5, c6, Wave11BMY277.globalModel277⟩

/-! ### 2. The named witness data -/

#literal_type Wave11BMY277.curve277 : BogomolovMiyaokaYau.Arithmetic.SmoothCurve ℚ
#literal_type Wave11BMY277.arithmeticModel : Scheme.{0}
#literal_type Wave11BMY277.f277 : Wave11BMY277.arithmeticModel ⟶ Spec (.of (𝓞 ℚ))
#literal_type Wave11BMY277.genericIncl : Wave11BMY277.genericFibre ⟶ Wave11BMY277.arithmeticModel

/-- The curve's underlying scheme and structure map are the generic fibre and its projection. -/
theorem curve277_X : Wave11BMY277.curve277.X = Wave11BMY277.genericFibre := rfl
theorem curve277_hom : Wave11BMY277.curve277.hom = Wave11BMY277.genericHom := rfl
noncomputable example : Wave11BMY277.curve277.X ⟶ Wave11BMY277.arithmeticModel := Wave11BMY277.genericIncl

#gate w_genus := Wave11BMY277.genus277 :
  BogomolovMiyaokaYau.Arithmetic.SmoothCurve.genus Wave11BMY277.curve277 = 2

#gate w_stable := Wave11BMY277.isStable277 :
  BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsStable
    Wave11BMY277.curve277 Wave11BMY277.f277 Wave11BMY277.genericIncl

#gate w_model := Wave11BMY277.isModel277 :
  BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsModel
    Wave11BMY277.curve277 Wave11BMY277.f277 Wave11BMY277.genericIncl

/-! ### 3. The five `IsModel` fields, each with its literal archive type -/

#structure_fields BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsModel
#structure_fields BogomolovMiyaokaYau.Arithmetic.SmoothCurve

theorem m_fibre :
    IsPullback Wave11BMY277.genericIncl Wave11BMY277.curve277.hom Wave11BMY277.f277
      (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 ℚ) ℚ))) :=
  Wave11BMY277.isModel277.fibre

theorem m_proper : IsProper Wave11BMY277.f277 := Wave11BMY277.isModel277.proper

theorem m_flat : Flat Wave11BMY277.f277 := Wave11BMY277.isModel277.flat

theorem m_reduced : GeometricallyReduced Wave11BMY277.f277 := Wave11BMY277.isModel277.reduced

theorem m_nodes : ∀ y : Wave11BMY277.arithmeticModel,
    ∃ (U : Wave11BMY277.arithmeticModel.Opens)
      (δ : Γ(Wave11BMY277.arithmeticModel, U) → Γ(Wave11BMY277.arithmeticModel, U)),
      y ∈ U ∧ BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsChart Wave11BMY277.f277 U δ :=
  Wave11BMY277.isModel277.nodes

/-- The three structure fields of the archive curve. -/
theorem c_smooth : SmoothOfRelativeDimension 1 Wave11BMY277.curve277.hom := Wave11BMY277.curve277.smooth
theorem c_proper : IsProper Wave11BMY277.curve277.hom := Wave11BMY277.curve277.proper
theorem c_integral : GeometricallyIntegral Wave11BMY277.curve277.hom := Wave11BMY277.curve277.integral

/-! ### 4. The stability clause, literal -/

theorem s_degree : ∀ y : Wave11BMY277.arithmeticModel, ∃ n > 0,
    ∃ (ω : ⨂[Wave11BMY277.curve277.field]^n Ω[Wave11BMY277.curve277.field⁄ℚ])
      (W : Wave11BMY277.arithmeticModel.Opens), y ∈ W ∧ IsAffineOpen W ∧
      ∀ U h ϑ, BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsGenerator
          Wave11BMY277.curve277 Wave11BMY277.f277 Wave11BMY277.genericIncl U h ϑ →
        ∃ a, ω = BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.restrict
              Wave11BMY277.curve277 Wave11BMY277.genericIncl U h a •
              BogomolovMiyaokaYau.Arithmetic.SmoothCurve.power ℚ n ϑ ∧
          U ⊓ W = Wave11BMY277.arithmeticModel.basicOpen a :=
  Wave11BMY277.isStable277.2

/-- Degree one suffices at every point. -/
theorem s_degree_one : ∀ z : Wave11BMY277.arithmeticModel,
    ∃ (ω : ⨂[Wave11BMY277.curve277.field]^1 Ω[Wave11BMY277.curve277.field⁄ℚ])
      (W : Wave11BMY277.arithmeticModel.Opens), z ∈ W ∧ IsAffineOpen W ∧
      ∀ (U : Wave11BMY277.arithmeticModel.Opens)
        (hg : genericPoint Wave11BMY277.curve277.X ∈ Wave11BMY277.genericIncl ⁻¹ᵁ U)
        (θ : Ω[Wave11BMY277.curve277.field⁄ℚ]),
        BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsGenerator
            Wave11BMY277.curve277 Wave11BMY277.f277 Wave11BMY277.genericIncl U hg θ →
          ∃ a : Γ(Wave11BMY277.arithmeticModel, U),
            ω = BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.restrict
                Wave11BMY277.curve277 Wave11BMY277.genericIncl U hg a •
                BogomolovMiyaokaYau.Arithmetic.SmoothCurve.power ℚ 1 θ ∧
            U ⊓ W = Wave11BMY277.arithmeticModel.basicOpen a :=
  Wave11BMY277.degree_one277

/-! ### 5. Reassembly of the archive proposition from the parts checked above -/

theorem reassembled : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel :=
  ⟨Wave11BMY277.curve277, Wave11BMY277.arithmeticModel, Wave11BMY277.f277, Wave11BMY277.genericIncl,
    le_of_eq w_genus.symm, ⟨⟨m_fibre, m_proper, m_flat, m_reduced, m_nodes⟩, s_degree⟩⟩

/-! ### 6. Non-vacuity -/

/-- The arithmetic surface has a point. -/
theorem nonempty_model : Nonempty Wave11BMY277.arithmeticModel := ⟨Wave11BMY277.arithmeticPoint⟩

/-- The genus is a genuine dimension: the space of regular differentials is finite-dimensional. -/
theorem forms_finite :
    Module.Finite ℚ (BogomolovMiyaokaYau.Arithmetic.SmoothCurve.forms Wave11BMY277.curve277) :=
  Module.finite_of_finrank_pos (by
    have h : Module.finrank ℚ (BogomolovMiyaokaYau.Arithmetic.SmoothCurve.forms Wave11BMY277.curve277) = 2 :=
      Wave11BMY277.genus277
    omega)

-- Archive generators exist on both integral charts, so the generator clause is exercised.
#gate gen := Wave11BMY277.integral_generator :
  ∀ b : Bool, BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsGenerator
    Wave11BMY277.curve277 Wave11BMY277.f277 Wave11BMY277.genericIncl
    (Wave11BMY277.chartOpen b) (Wave11BMY277.generic_mem_integral b) (Wave11BMY277.rationalForm b)

#gate gen_nonzero := Wave11BMY277.rationalForm_nonzero :
  ∀ b : Bool, Wave11BMY277.rationalForm b ≠ 0

#gate chart_affine := Wave11BMY277.integral_affine :
  ∀ b : Bool, IsAffineOpen (Wave11BMY277.chartOpen b)

/-- The stability clause, applied to the concrete chart generators at an arbitrary point. -/
theorem stability_exercised (z : Wave11BMY277.arithmeticModel) (b : Bool) :
    ∃ n > 0, ∃ (ω : ⨂[Wave11BMY277.curve277.field]^n Ω[Wave11BMY277.curve277.field⁄ℚ])
      (W : Wave11BMY277.arithmeticModel.Opens), z ∈ W ∧ IsAffineOpen W ∧
      ∃ a : Γ(Wave11BMY277.arithmeticModel, Wave11BMY277.chartOpen b),
        ω = BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.restrict
              Wave11BMY277.curve277 Wave11BMY277.genericIncl (Wave11BMY277.chartOpen b)
              (Wave11BMY277.generic_mem_integral b) a •
              BogomolovMiyaokaYau.Arithmetic.SmoothCurve.power ℚ n (Wave11BMY277.rationalForm b) ∧
          Wave11BMY277.chartOpen b ⊓ W = Wave11BMY277.arithmeticModel.basicOpen a := by
  obtain ⟨n, hn, ω, W, hz, hW, hgen⟩ := Wave11BMY277.isStable277.2 z
  exact ⟨n, hn, ω, W, hz, hW, hgen _ _ _ (Wave11BMY277.integral_generator b)⟩

/-- The basic-open equation is not degenerate: any coefficient that satisfies it on an integral chart is a
nonzero section, because two nonempty opens of the integral surface meet. -/
theorem stability_coefficient_nonzero (z : Wave11BMY277.arithmeticModel) (b : Bool)
    (W : Wave11BMY277.arithmeticModel.Opens) (hz : z ∈ W)
    (a : Γ(Wave11BMY277.arithmeticModel, Wave11BMY277.chartOpen b))
    (h : Wave11BMY277.chartOpen b ⊓ W = Wave11BMY277.arithmeticModel.basicOpen a) : a ≠ 0 := by
  rintro rfl
  rw [Scheme.basicOpen_zero] at h
  have hgen : Wave11BMY277.arithmeticPoint ∈ Wave11BMY277.chartOpen b := Wave11BMY277.generic_mem_integral b
  obtain ⟨x, hx1, hx2⟩ := nonempty_preirreducible_inter (Wave11BMY277.chartOpen b).isOpen W.isOpen
    ⟨_, hgen⟩ ⟨z, hz⟩
  have hx : x ∈ Wave11BMY277.chartOpen b ⊓ W := ⟨hx1, hx2⟩
  rw [h] at hx
  exact hx

/-- The stability clause on the concrete generators, with the non-degeneracy made explicit. -/
theorem stability_exercised_nonzero (z : Wave11BMY277.arithmeticModel) (b : Bool) :
    ∃ n > 0, ∃ (ω : ⨂[Wave11BMY277.curve277.field]^n Ω[Wave11BMY277.curve277.field⁄ℚ])
      (W : Wave11BMY277.arithmeticModel.Opens), z ∈ W ∧ IsAffineOpen W ∧
      ∃ a : Γ(Wave11BMY277.arithmeticModel, Wave11BMY277.chartOpen b), a ≠ 0 ∧
        ω = BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.restrict
              Wave11BMY277.curve277 Wave11BMY277.genericIncl (Wave11BMY277.chartOpen b)
              (Wave11BMY277.generic_mem_integral b) a •
              BogomolovMiyaokaYau.Arithmetic.SmoothCurve.power ℚ n (Wave11BMY277.rationalForm b) ∧
          Wave11BMY277.chartOpen b ⊓ W = Wave11BMY277.arithmeticModel.basicOpen a := by
  obtain ⟨n, hn, ω, W, hz, hW, a, hω, hopen⟩ := stability_exercised z b
  exact ⟨n, hn, ω, W, hz, hW, a, stability_coefficient_nonzero z b W hz a hopen, hω, hopen⟩

/-! ### 7. The singular locus of the two chart equations: one point, over 277 -/

#gate sing_fin := Wave11BMY277.finite_chart_singular_iff :
  ∀ {R : Type} [CommRing R] (x y : R),
    Wave11BMY277.chart277 x y = 0 ∧ (3*x^2 + 2*x + 1)*y + 2*x + 1 = 0 ∧ 2*y + x^3+x^2+x+1 = 0 ↔
      (277 : R) = 0 ∧ x = 22 ∧ y = 101

#gate sing_inf := Wave11BMY277.infinity_chart_singular_iff :
  ∀ {R : Type} [CommRing R] (x y : R),
    Wave11BMY277.chartInfinity x y = 0 ∧ (3*x^2+2*x+1)*y + 4*x^3+5*x^4 = 0 ∧ 2*y+x^3+x^2+x+1 = 0 ↔
      (277 : R) = 0 ∧ x = 63 ∧ y = 103

/-- The certificate polynomial is the equation that defines the finite chart ring. -/
theorem chart277_is_chart_equation {R : Type} [CommRing R] (x y : R) :
    Wave11BMY277.chart277 x y = Wave11BMY277.equation false x y := by
  simp only [Wave11BMY277.chart277, Wave11BMY277.equation, Wave11BMY277.h, Wave11BMY277.q]
  simp
  ring

theorem chartInfinity_is_chart_equation {R : Type} [CommRing R] (u v : R) :
    Wave11BMY277.chartInfinity u v = Wave11BMY277.equation true u v := by
  simp only [Wave11BMY277.chartInfinity, Wave11BMY277.equation, Wave11BMY277.h, Wave11BMY277.q]
  simp
  ring

/-- The finite chart is the Weierstrass equation `y² + (x³ + x² + x + 1) y = -x² - x`. -/
theorem chart277_weierstrass {R : Type} [CommRing R] (x y : R) :
    Wave11BMY277.chart277 x y = y ^ 2 + (x ^ 3 + x ^ 2 + x + 1) * y - (-x ^ 2 - x) := by
  simp only [Wave11BMY277.chart277]
  ring

/-- First-order Taylor identities: the two certificate polynomials are the formal partial derivatives
of the finite chart equation. -/
theorem certificate_partial_x {R : Type} [CommRing R] (x y s : R) :
    Wave11BMY277.chart277 (x + s) y =
      Wave11BMY277.chart277 x y + s * ((3*x^2 + 2*x + 1)*y + 2*x + 1) + s^2 * (y * (3*x + s + 1) + 1) := by
  simp only [Wave11BMY277.chart277]
  ring

theorem certificate_partial_y {R : Type} [CommRing R] (x y t : R) :
    Wave11BMY277.chart277 x (y + t) =
      Wave11BMY277.chart277 x y + t * (2*y + x^3+x^2+x+1) + t^2 := by
  simp only [Wave11BMY277.chart277]
  ring

/-- The same for the chart at infinity. -/
theorem certificate_infinity_partial_u {R : Type} [CommRing R] (u v s : R) :
    Wave11BMY277.chartInfinity (u + s) v =
      Wave11BMY277.chartInfinity u v + s * ((3*u^2+2*u+1)*v + 4*u^3+5*u^4) +
        s^2 * (v * (1 + 3*u + s) + 6*u^2 + 4*u*s + s^2 + 10*u^3 + 10*u^2*s + 5*u*s^2 + s^3) := by
  simp only [Wave11BMY277.chartInfinity]
  ring

theorem certificate_infinity_partial_v {R : Type} [CommRing R] (u v t : R) :
    Wave11BMY277.chartInfinity u (v + t) =
      Wave11BMY277.chartInfinity u v + t * (2*v+u^3+u^2+u+1) + t^2 := by
  simp only [Wave11BMY277.chartInfinity]
  ring

/-- The two chart equations correspond under `u = 1/x`, `v = y/x³`. -/
theorem charts_glue {K : Type} [Field K] (x y : K) (hx : x ≠ 0) :
    Wave11BMY277.chartInfinity x⁻¹ (y * x⁻¹ ^ 3) = Wave11BMY277.chart277 x y * x⁻¹ ^ 6 := by
  simp only [Wave11BMY277.chartInfinity, Wave11BMY277.chart277]
  field_simp

/-- The singular point is the same point in both charts: `63 = 22⁻¹` and `103 = 101 · 22⁻³` modulo 277. -/
theorem singular_points_agree : (22 : ZMod 277) * 63 = 1 ∧ (101 : ZMod 277) * 63 ^ 3 = 103 := by decide

/-- The fibre over 277 really is singular: the point `(22, 101)` lies on the curve with both partials zero. -/
theorem singular_point_mod_277 :
    Wave11BMY277.chart277 (22 : ZMod 277) 101 = 0 ∧
      (3*(22 : ZMod 277)^2 + 2*22 + 1)*101 + 2*22 + 1 = 0 ∧
      2*(101 : ZMod 277) + 22^3+22^2+22+1 = 0 :=
  (Wave11BMY277.finite_chart_singular_iff (22 : ZMod 277) 101).mpr ⟨by decide, rfl, rfl⟩

/-- No rational point of the finite chart is singular; the equivalence gives the same over every ring
in which 277 is nonzero. -/
theorem smooth_in_characteristic_zero (x y : ℚ) :
    ¬ (Wave11BMY277.chart277 x y = 0 ∧ (3*x^2 + 2*x + 1)*y + 2*x + 1 = 0 ∧ 2*y + x^3+x^2+x+1 = 0) := by
  intro h
  have h277 := ((Wave11BMY277.finite_chart_singular_iff x y).mp h).1
  norm_num at h277

/-- No `ZMod p`-point of the finite chart is singular for `p = 2` (where the equation is not of the form
`y² = f(x)`), `3` and `5`. -/
theorem smooth_mod_small_primes (p : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 5) (x y : ZMod p) :
    ¬ (Wave11BMY277.chart277 x y = 0 ∧ (3*x^2 + 2*x + 1)*y + 2*x + 1 = 0 ∧ 2*y + x^3+x^2+x+1 = 0) := by
  intro h
  have h277 := ((Wave11BMY277.finite_chart_singular_iff x y).mp h).1
  rcases hp with rfl | rfl | rfl <;> revert h277 <;> decide

/-! ### 8. No stored declaration proves the whole archive statement -/

#no_stored_proof Wave11_BMY_GlobalModel_277a_Complete : BogomolovMiyaokaYau.Statement

end GateB23Consumer.M76

/-! ### Every exported theorem: inventory and kernel re-check in this consumer -/

#public_theorem_scan Wave11_BMY_GlobalModel_277a_Complete

#print axioms GateB23Consumer.M76.reassembled
#print axioms GateB23Consumer.M76.fills_clause7
#print axioms GateB23Consumer.M76.stability_exercised
#print axioms GateB23Consumer.M76.stability_exercised_nonzero
#print axioms GateB23Consumer.M76.singular_point_mod_277
#print axioms Wave11BMY277.curve277
#print axioms Wave11BMY277.degree_one277
#print axioms Wave11BMY277.unitComparison277
#print axioms BogomolovMiyaokaYau.statement
````

### Appendix F. Independent axiom audit

The same source was used for all four modules. Shown as compiled for Module #76; for the other modules only lines 1 and 80 differ, where the name of the target module is substituted. SHA-256 per module: #73 `4742ce1170ca16354d9eaa676d399bd6090b8a096fecc7a0d70639449df8bce6`, #74 `865090d360f0de7d38b828f9d56e338bcd521c1bb057370b1100e5fdb22a0a12`, #75 `63d8b2724b3b424ad34a39af31d23198cc4d8924d73e0e85aff4c129554155e2`, #76 `df7cd098c91f2eb0e274754fffae9181f3dccca50ac8c10435b8b780b18e4ec5`.

````lean
import «Wave11_BMY_GlobalModel_277a_Complete»
import Lean

/-!
Gate-B #23 independent stored-declaration audit (auditor-authored, not derived from the
repository toolkit).

For every constant owned by the audited module it compares three axiom collectors:

* `walker`  : an extension-free body walk over the kernel environment written out by cases
              below (never consults the pre-computed per-module axiom table in the `.olean`);
* `collect` : `Lean.collectAxioms`;
* `print`   : the real `#print axioms` command, run through the command elaborator.
-/

open Lean Elab Command Meta

namespace GateB23Audit

/-- Direct dependencies of a constant. Deliberately a superset of what `Lean.collectAxioms` follows:
recursor rules, quotient types and the constructor-to-inductive back edge are also traversed. -/
def directDeps (ci : ConstantInfo) : NameSet :=
  match ci with
  | .axiomInfo v  => v.type.getUsedConstantsAsSet
  | .defnInfo v   => v.type.getUsedConstantsAsSet ++ v.value.getUsedConstantsAsSet
  | .thmInfo v    => v.type.getUsedConstantsAsSet ++ v.value.getUsedConstantsAsSet
  | .opaqueInfo v => v.type.getUsedConstantsAsSet ++ v.value.getUsedConstantsAsSet
  | .quotInfo v   => v.type.getUsedConstantsAsSet
  | .inductInfo v => (v.type.getUsedConstantsAsSet ++ NameSet.ofList v.ctors) ++ NameSet.ofList v.all
  | .ctorInfo v   => v.type.getUsedConstantsAsSet.insert v.induct
  | .recInfo v    =>
      v.rules.foldl (fun acc r => acc ++ r.rhs.getUsedConstantsAsSet)
        (v.type.getUsedConstantsAsSet ++ NameSet.ofList v.all)

def kindOf (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _  => "axiom"
  | .defnInfo _   => "def"
  | .thmInfo _    => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "constructor"
  | .recInfo _    => "recursor"

def sortNames (xs : Array Name) : Array Name := xs.qsort Name.lt

/-- Run the genuine `#print axioms` command and return its message text. -/
def printAxiomsText (n : Name) : CommandElabM (Option String) := do
  let saved := (← get).messages
  modify fun s => { s with messages := {} }
  let r ← try
      elabCommand (← `(command| #print axioms $(mkIdent n)))
      let msgs := (← get).messages.toList
      let txts ← msgs.mapM fun m => m.data.toString
      pure (some (String.intercalate "\n" txts))
    catch _ => pure none
  modify fun s => { s with messages := saved }
  return r

/-- Parse the axiom list out of a `#print axioms` message. -/
def parsePrinted (txt : String) : Option (Array String) :=
  if (txt.splitOn "does not depend on any axioms").length > 1 then some #[]
  else
    match txt.splitOn "depends on axioms: [" with
    | [_, rest] =>
      match rest.splitOn "]" with
      | body :: _ =>
        some ((body.splitOn ",").map (fun s => s.trimAscii.toString) |>.filter (· ≠ "") |>.toArray)
      | [] => none
    | _ => none

end GateB23Audit

open GateB23Audit in
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let kenv := env.checked.get
  let target : Name := `«Wave11_BMY_GlobalModel_277a_Complete»
  let some idx := env.getModuleIdx? target | throwError "missing audited module {target}"
  let standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let archives : Array Name := #[`AbcInequalityFields, `AbcInequalityRationals, `AbcInequalityRelative, `ArtinHolomorphy, `BogomolovMiyaokaYau, `BombieriLangConjecture, `BombieriLangHeights, `BombieriLangHypersurface, `ClassGroupsAndFields, `DedekindConjecture, `EffectiveFaltings, `EffectiveFaltingsCosets, `EffectiveMordell, `EffectiveMordellSharp, `EffectiveRidout, `EffectiveRoth, `EffectiveShafarevich, `EffectiveSubspace, `ErdosSzemeredi, `ExtendedRiemannHypothesis, `FourTermEquation, `FueterPolyaConjecture, `FueterPolyaExplicit, `HeightConjecture, `LangSilvermanConjecture, `MordellPlaneCurves, `PolynomialValues, `SerreUniformityQuestion, `ShafarevichVarieties, `SharpMordellConjecture, `SkolemPositivity, `SkolemProblem, `SzpiroConjecture, `SzpiroConjectureSharp, `TorsionConjecture, `UniformBombieriLang, `UniformMordellCount, `UniformMordellCountSharp, `VojtaConjecture, `ZilberPinkConjecture, `ZilberPinkHeights]
  let candidates : Array Name := #[`DirectArrow_W10_SkolemPositivity_SkolemProblem, `DirectArrow_W10_ClassGroups_PolynomialValues_Collapse, `DirectArrow_W11_R8_Unconditional_Complete, `Wave11_BMY_GlobalModel_277a_Complete]

  -- (1) Independent enumeration of the constants owned by the audited module.
  let mut owned : Array Name := #[]
  for (n, _) in kenv.constants.toList do
    if env.getModuleIdxFor? n == some idx then owned := owned.push n
  owned := sortNames owned
  let data := env.header.moduleData[idx.toNat]!
  let tableNames := sortNames data.constNames
  let tableAgrees := owned == tableNames

  -- (2) Kinds and environment-side hygiene flags.
  let mut kinds : Std.HashMap String Nat := {}
  let mut unsafeDecls : Array Name := #[]
  let mut partialDecls : Array Name := #[]
  let mut implementedBy : Array Name := #[]
  let mut externDecls : Array Name := #[]
  let mut axiomDecls : Array Name := #[]
  let mut inArchiveNamespace : Array Name := #[]
  for n in owned do
    let some ci := kenv.find? n | throwError "missing stored declaration {n}"
    let k := kindOf ci
    kinds := kinds.insert k (kinds.getD k 0 + 1)
    if ci.isUnsafe then unsafeDecls := unsafeDecls.push n
    if ci.isPartial then partialDecls := partialDecls.push n
    if (Compiler.getImplementedBy? env n).isSome then implementedBy := implementedBy.push n
    if isExtern env n then externDecls := externDecls.push n
    if ci matches .axiomInfo _ then axiomDecls := axiomDecls.push n
    if archives.any (fun a => a.isPrefixOf n) then inArchiveNamespace := inArchiveNamespace.push n

  -- (3) Depth-first closure with post-order numbering (dependencies first).
  let controls : Array Name :=
    (archives.filter fun m => (env.getModuleIdx? m).isSome).map (· ++ `statement)
  let mut index : Std.HashMap Name Nat := {}
  let mut visited : Std.HashSet Name := {}
  let mut depsOf : Std.HashMap Name (Array Name) := {}
  let mut order : Array Name := #[]
  let mut moduleClosureSize := 0
  let mut phase := 0
  for roots in #[owned, controls] do
    for root in roots do
      unless visited.contains root do
        visited := visited.insert root
        let some rci := kenv.find? root | throwError "unresolved root {root}"
        depsOf := depsOf.insert root (directDeps rci).toArray
        let mut st : Array (Name × Nat) := #[(root, 0)]
        while !st.isEmpty do
          let (n, i) := st.back!
          let ds := depsOf.getD n #[]
          if h : i < ds.size then
            st := st.set! (st.size - 1) (n, i + 1)
            let d := ds[i]
            unless visited.contains d do
              visited := visited.insert d
              let some dci := kenv.find? d | throwError "unresolved transitive constant {d} (from {n})"
              depsOf := depsOf.insert d (directDeps dci).toArray
              st := st.push (d, 0)
          else
            st := st.pop
            index := index.insert n order.size
            order := order.push n
    if phase == 0 then moduleClosureSize := order.size
    phase := phase + 1

  -- (4) Axioms present in the closures.
  let mut axiomBit : Std.HashMap Name Nat := {}
  let mut closureAxioms : Array Name := #[]      -- module closure only
  let mut allAxioms : Array Name := #[]          -- including positive controls
  for i in [0:order.size] do
    let n := order[i]!
    if let some (.axiomInfo _) := kenv.find? n then
      axiomBit := axiomBit.insert n allAxioms.size
      allAxioms := allAxioms.push n
      if i < moduleClosureSize then closureAxioms := closureAxioms.push n
  if allAxioms.size > 60 then throwError "too many axioms in closure: {allAxioms.size}"

  -- (5) Per-constant axiom masks by fixpoint iteration in post-order.
  let depIdx : Array (Array Nat) := order.map fun n =>
    (depsOf.getD n #[]).map fun d => index.getD d 0
  let mut mask : Array UInt64 := order.map fun n =>
    match axiomBit.get? n with
    | some b => (1 : UInt64) <<< b.toUInt64
    | none => 0
  let mut passes := 0
  let mut changed := true
  while changed do
    changed := false
    passes := passes + 1
    for i in [0:order.size] do
      let mut m := mask[i]!
      for d in depIdx[i]! do
        m := m ||| mask[d]!
      if m != mask[i]! then
        mask := mask.set! i m
        changed := true
  let walkerAxioms (n : Name) : Array Name :=
    let m := mask[index.getD n 0]!
    sortNames (allAxioms.filter fun a => (m >>> (axiomBit.getD a 0).toUInt64) &&& 1 == 1)

  -- (6) Three-way comparison on every stored declaration.
  let mut collectMismatch : Array Name := #[]
  let mut printMismatch : Array Name := #[]
  let mut printUnresolved : Array Name := #[]
  let mut printResolved := 0
  let mut nonstandard : Array Name := #[]
  let mut distribution : Std.HashMap String Nat := {}
  for n in owned do
    let w := walkerAxioms n
    let c := sortNames (← Lean.collectAxioms n)
    unless w == c do collectMismatch := collectMismatch.push n
    unless w.all standard.contains do nonstandard := nonstandard.push n
    let key := toString w.toList
    distribution := distribution.insert key (distribution.getD key 0 + 1)
    match ← printAxiomsText n with
    | none => printUnresolved := printUnresolved.push n
    | some txt =>
      match parsePrinted txt with
      | none => printUnresolved := printUnresolved.push n
      | some p =>
        printResolved := printResolved + 1
        let ps := (p.qsort (· < ·))
        let ws := ((w.map toString).qsort (· < ·))
        unless ps == ws do printMismatch := printMismatch.push n
    IO.println s!"DECL\t{n}\t{w.toList}"

  -- (7) Positive controls on every imported archive placeholder.
  let mut controlRows : Array Json := #[]
  let mut failedControls : Array Name := #[]
  let mut placeholderDeps : Array Name := #[]
  for c in controls do
    let exists_ := (kenv.find? c).isSome
    let ownerOk := env.getModuleIdxFor? c == env.getModuleIdx? c.getPrefix
    let inModuleClosure := (index.get? c).any (· < moduleClosureSize)
    if inModuleClosure then placeholderDeps := placeholderDeps.push c
    let w := walkerAxioms c
    let cA := sortNames (← Lean.collectAxioms c)
    let pTxt := (← printAxiomsText c).getD ""
    let pOk : Bool := decide ((pTxt.splitOn "sorryAx").length > 1)
    let ok := exists_ && ownerOk && w.contains ``sorryAx && cA.contains ``sorryAx && pOk
    unless ok do failedControls := failedControls.push c
    controlRows := controlRows.push <| Json.mkObj [
      ("control", toJson c.toString), ("exists", toJson exists_), ("owner_ok", toJson ownerOk),
      ("walker", toJson (w.map toString)), ("collect", toJson (cA.map toString)),
      ("print_has_sorryAx", toJson pOk), ("in_module_closure", toJson inModuleClosure)]
    IO.println s!"CONTROL\t{c}\twalker={w.toList}\tcollect={cA.toList}\tprint={pTxt}"

  -- (8) How much of each imported archive module the stored declarations really use.
  let mut archiveUse : Array Json := #[]
  for a in archives do
    if let some aidx := env.getModuleIdx? a then
      let mut cnt := 0
      for i in [0:moduleClosureSize] do
        if env.getModuleIdxFor? order[i]! == some aidx then cnt := cnt + 1
      archiveUse := archiveUse.push <| Json.mkObj [("module", toJson a.toString), ("constants_used", toJson cnt)]
  let mut candidateUse : Array Json := #[]
  for a in candidates do
    if a != target then
      if let some aidx := env.getModuleIdx? a then
        let mut cnt := 0
        for i in [0:moduleClosureSize] do
          if env.getModuleIdxFor? order[i]! == some aidx then cnt := cnt + 1
        candidateUse := candidateUse.push <| Json.mkObj [("module", toJson a.toString), ("constants_used", toJson cnt)]

  -- (9) Scan for full-file arrows among the stored declarations.
  let stmts : Array Name :=
    (archives.filter fun m => (env.getModuleIdx? m).isSome).map (· ++ `Statement)
  let mut arrowHits : Array Json := #[]
  let mut scanned := 0
  for n in owned do
    let some ci := kenv.find? n | continue
    scanned := scanned + 1
    for a in stmts do
      let ta := mkConst a
      -- a stored proof of a whole archive statement
      let syn := ci.type == ta
      let deq ← liftTermElabM <| (try withoutModifyingState (isDefEq ci.type ta) catch _ => pure false)
      if syn || deq then
        arrowHits := arrowHits.push <| Json.mkObj [("decl", toJson n.toString), ("pattern", toJson a.toString),
          ("syntactic", toJson syn), ("defeq", toJson deq)]
      for b in stmts do
        if a != b then
          let arrow := mkForall `h .default ta (mkConst b)
          let syn := ci.type == arrow
          let deq ← liftTermElabM <| (try withoutModifyingState (isDefEq ci.type arrow) catch _ => pure false)
          if syn || deq then
            arrowHits := arrowHits.push <| Json.mkObj [("decl", toJson n.toString),
              ("pattern", toJson s!"{a} → {b}"), ("syntactic", toJson syn), ("defeq", toJson deq)]

  let kindsJson := Json.mkObj (kinds.toList.map fun (k, v) => (k, toJson v))
  let distJson := Json.mkObj (distribution.toList.map fun (k, v) => (k, toJson v))
  let report := Json.mkObj [
    ("module", toJson target.toString),
    ("owned_constants", toJson owned.size),
    ("header_table_size", toJson data.constNames.size),
    ("header_table_agrees", toJson tableAgrees),
    ("kinds", kindsJson),
    ("axiom_declarations", toJson (axiomDecls.map toString)),
    ("unsafe_declarations", toJson (unsafeDecls.map toString)),
    ("partial_declarations", toJson (partialDecls.map toString)),
    ("implemented_by", toJson (implementedBy.map toString)),
    ("extern", toJson (externDecls.map toString)),
    ("owned_in_archive_namespace", toJson (inArchiveNamespace.map toString)),
    ("module_closure_size", toJson moduleClosureSize),
    ("closure_axioms", toJson ((sortNames closureAxioms).map toString)),
    ("fixpoint_passes", toJson passes),
    ("axiom_distribution", distJson),
    ("nonstandard_declarations", toJson (nonstandard.map toString)),
    ("walker_vs_collect_mismatches", toJson (collectMismatch.map toString)),
    ("print_axioms_resolved", toJson printResolved),
    ("print_axioms_unresolved", toJson (printUnresolved.map toString)),
    ("walker_vs_print_mismatches", toJson (printMismatch.map toString)),
    ("controls", toJson controlRows),
    ("failed_controls", toJson (failedControls.map toString)),
    ("placeholder_dependencies", toJson (placeholderDeps.map toString)),
    ("archive_use", toJson archiveUse),
    ("candidate_use", toJson candidateUse),
    ("arrow_scan_declarations", toJson scanned),
    ("arrow_scan_patterns", toJson (stmts.map toString)),
    ("arrow_scan_hits", toJson arrowHits)]
  IO.println ("GATEB23_AUDIT " ++ report.compress)
````
