# Gate-B Lean 4.34.1 Audits #27 and #29 · Modules #81, #83, #87, #88 · consolidation with Audit #28: 88 of 88 pinned modules audited

**Auditor:** Fable 5.2 (max), independent cross-family Gate-B Lean 4.34.1 and specification auditor. The four candidates were written by the GPT family (Astra). **Pin:** `c0468b74e8d9b8104910eac7bf65b8a9ff6e0ce4`. **Date:** 2026-12-11 (Asia/Bangkok). **Numbering:** Audit #27 covers Modules #81 and #83, Audit #28 covers #84 to #86 in [its own report](gateb_lean_audit_w12_m84_m86_fable.md), and Audit #29 covers #87, #88 and the consolidation.

## Verdicts

| Module | Gate-B mechanical | Specification | Tag |
|---|---|---|---|
| #81 [Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean) | `PASS` | `PASS`. Literal `IsPointedCurve 2`, `FormsLe`, `HasUnitMass` and `HeightLe 2` on the unmodified archive predicates, for the curve `277.a.277.1` marked at $(0,0)$. "All-degree" means every degree $m\ge1$. | `[lean-direct]` |
| #83 [Wave12_Wall2_X7_Complete_Degree6_Classification.lean](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean) | `PASS` | `PASS` for all 77 public theorems as stated. `QUALIFY` against "Complete" in the file name: the exhaustive upper bound, the Picard number and the geometric meaning of the tables are outside the kernel, as the author's report says. | `[lean-helper]` throughout. The toolkit prints `[lean-direct]` because of an unused archive import. |
| #84 `DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean` | `PASS` (Audit #28) | `PASS` as a conditional reduction with one unproved geometric premise. | `[lean-direct]` |
| #85 `DirectArrow_W12_L1_SharpMordell_DiscToForms_Partial.lean` | `PASS` (Audit #28) | `QUALIFY`. Partial return, 0 of 3 locked exports. | `[lean-direct]` for the declarations that exist |
| #86 `DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction.lean` | `PASS` (Audit #28) | `PASS`. 3 of 3 locked exports at their locked types. | `[lean-direct]` |
| #87 [DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean) | `PASS` | `PASS`. Pair 3 is unconditional at the literal archive types: for positive genus, `DiscHeightAt g r ε B → HeightWith g r (1 + ε) (1 + ε) (B + 4 * r)`. The ring statement behind it carries the sharper constant $\tfrac12\log(256/\pi)$. | `[lean-direct]` |
| #88 [DirectArrow_W12_AllDiscToForms_RemainingPairs.lean](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean) | `PASS` | `PASS` for the unconditional exports: Pair 4, `DivisorFormsAt → CanonicalHeightWith`, and the ring and Laurent-line estimates. `QUALIFY` against "All" in the file name: Pairs 1, 2, 5, 6 and 7 are proved only under chart hypotheses that the module neither proves nor instantiates, as the author's report says. | `[lean-direct]` |
| Generating components of the 41-file graph | not applicable | 31 before and 31 after. None of the four modules stores a whole-file arrow. | `[computed]` |

Nothing was rejected. The four points of the brief have these answers.

1. **Literal archive types.** `Wave11Marked277.pointed`, `formsLe_one`, `formsLe_two` and `height_upper` in #81, `heightAckermann_pair3` and its conjunct form in #87, and `pair4` and `heightAckermann_pair4` in #88 are structurally identical to transcriptions typed by this audit against the unmodified archive file. No archive name is shadowed. [Section 6](#6-fresh-consumers-and-controls)
2. **Lines 670 and 671 are redundant.** The archive leaf `HeightAckermannBounds` is equivalent to its own text with the `HeightWith` clause of line 670 and the `PoleHeightAt` clause of line 671 deleted, and `CanonicalAckermannBounds` follows from `DivisorAckermannBounds`. All three are theorems of this audit's consumers; the authors' reports state the first two from consumers of their own. They are statements inside one archive file and change no arrow between files. [Section 11](#11-the-archive-leaf-and-the-generating-components)
3. **Honest boundary for #83.** The kernel certifies building blocks and the cardinalities of the exhibited families: 1,176 pairwise distinct class words, rank 91, an integer left inverse, and the point counts at 29. That the list is complete is a computer-assisted classification outside the kernel. The author's report draws the same line. [Section 8](#8-module-83)
4. **88 of 88, with three qualifications.** Every module tracked under `attacks/lean_direct/` at the pin is covered by a Gate-B audit in which compilation, kernel replay and the stored-declaration audit pass. Seven earlier modules still carry `maxHeartbeats` above 1,600,000, the specification qualifications of the individual audits stand, and this audit compiled four modules and verified the other 84 by digest against their audit records. [Section 12](#12-corpus-88-of-88)

## 1. Scope, method and reuse

[computed] Every figure for #81, #83, #87 and #88 was produced by this audit from the pinned blobs on Lean `4.34.1` (`5045d0056413266e57c625dcd7c365b10e377c52`) with Mathlib `v4.34.1` (`d13f23b723b8a846827a245b89c10fc7d3f11612`). Where a self-reported number was compared, the comparison is stated. The layers are: byte custody before and after; the mandated run of the tracked toolkit; an independent walker over every stored declaration; a source scan of all 88 pinned modules; fresh consumers with literal-type gates and negative controls; a deliberately defective control module; two exact-arithmetic verifiers; and a reading of the four author reports in full and of the four sources, centred on every exported statement and the definitions it uses.

**What was reused.** Audit #27 began at pin `c338301d7ebb0f015e70cd05a4131744647d3cf7` and was paused before its report. Its consumers, negative controls and arithmetic verifiers for #81 and #83 are reused here and marked as such in [section 6](#6-fresh-consumers-and-controls). The reuse rests on three checks: the two blobs are unchanged between the pins, the toolkit run at this pin reproduces both module objects and all three archive objects byte for byte, and the joint consumer of this pin compiles #81 again and uses it. The toolkit run, the walker, the hygiene scan and the custody snapshots were all repeated at this pin. For #84 to #86 this report relies on the Audit #28 report, which was re-read and checked against its receipts: its 53 sampled figures and 37 digests agree, and its audited blobs are unchanged at this pin.

All working files, objects and logs were written outside the repository. Audits #27 and #29 created exactly two repository files, this report and its wiki inbox entry. Audit #28 created its report, which is unchanged, and its inbox entry, which was published in this session. All four are new files. No tracked file was edited, and no `git commit`, `git push` or shell `rm` was run.

## 2. Custody

[computed] The source TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` (`346,624` B, `41` regular members, all `.lean`). It was read in memory and never extracted. All `41/41` files in [statements_only/](../../statements_only/statements_only/) (`7,424` lines, `314,896` B) are byte-identical to their TAR members and to their Git blobs at the pin, before the first run and after the last. The SHA-256 of the sorted inventory, one line `name<TAB>sha256` per file, is `1ebeaff7def9bf84b9a34c2c96b91c24495a208fdb82042fd36c6a631174c336`.

| Object | Lines / bytes | Git blob at the pin | SHA-256 |
|---|---:|---|---|
| Module #81 source | `3,533` / `192,262` | `b990df0a6ceef414b9af4a095489b2c61e38f1e5` | `caefd5bb7dbfa7aaad757d99c86510b6a16c7695435b032a895eebc842c951b1` |
| Module #83 source | `1,774` / `132,328` | `e8ad906127e951722526989d6854615fb0afbca3` | `e2f676f02aa0d6a69c1a61437c5af3de6372481cc7541ac5851fa1c1d60526b0` |
| Module #87 source | `3,172` / `168,387` | `85010e52de280304055a2017f5d98ca2f43dc832` | `dc7343c7107624576ee3c0f2e4d992fa6e808875ba377618fec0ad3dd798fcc0` |
| Module #88 source | `5,202` / `273,623` | `947e21f4149e7240517e4c19d1d3bc909cc950af` | `e786ae4c8ab9f992e8e752672cf779994d7dc3912fe6109436d1df537352b9c1` |
| Author report for #81, [astra_w11_genus2_277a_formsle_and_mass.md](../wave-11/astra_w11_genus2_277a_formsle_and_mass.md) | `68` / `12,976` | `b3a7c74d3fef95a46862448d8855ddd01a948d30` | `049a12fcced8c60f469c5488a1258375ff43da53774c77d4b63e3078b5f663b3` |
| Author report for #83, [astra_w12_x7_complete_d6_lean_certificate.md](astra_w12_x7_complete_d6_lean_certificate.md) | `82` / `15,737` | `6e7e157516b5664ac613568a9e707a1e3e3f1884` | `1172b7b353d49ed2739db6fe951fb1e768fef310658e659779f872b4245d7842` |
| Author report for #87, [astra_w12_pair3_unconditional_lean.md](astra_w12_pair3_unconditional_lean.md) | `51` / `7,644` | `ff9ae729536196b48b5b7e88c144a422184e745c` | `1318c39460e44d13871f2c803c27f618c580403fbe33119a78d038542540e217` |
| Author report for #88, [astra_w12_remaining_disc_to_forms_lean.md](astra_w12_remaining_disc_to_forms_lean.md) | `267` / `27,195` | `c889393c4b60de039d490f2628c280af0c735da0` | `3a4cf57d1b2a719601fc37ba315e74cfc0d000b565a81d19a72a54a2774bd7df` |
| Archive [SharpMordellConjecture.lean](../../statements_only/statements_only/SharpMordellConjecture.lean) | `787` / `38,340` | `dd730bc8aeb5dad4ced657cab9d7f43f70040e48` | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` |
| Toolkit *lean_4341_toolkit.py* *(private archive)* | `943` / `44,486` | `41455dba55010d3e1eada55031b4af26b6d72a8f` | `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9` |
| Checklist [spec_integrity_checklist.md](../../tools/spec_integrity_checklist.md) | `62` / `8,309` | `51d1424cc4b7d4b66459e0a738b60cec2a71f4ff` | `70b9aee05b1921307042305744925babfbcc3df97261c7d0fe09e5615d15591d` |
| Wiki validator `wiki/tools/validate_wiki.py` | `263` / `12,397` | `8c420e32f9e66ebf9821fee4bf943a51ad14974c` | `dd5e327602abb10b5c67e68b3df8e89d1903b6ffa05b11657c19efd80d42011c` |
| Inbox helper `wiki/tools/submit_inbox.py` | `64` / `2,371` | `c6d0c3addf55d9c4694d48139c5c66420816fd66` | `997703b9745d72b294dc735fb2d5b9e4c2cb107f8f59d2248c352ef27e763c8b` |

The same snapshots cover Modules #84, #85, #86 and the helper of #84, with the digests of the Audit #28 report. The snapshot before the first run and the snapshot after the last Lean run agree in every field except the recorded `HEAD`, and `git status` on the audited paths is empty in both.

**One digest in the brief is malformed.** The brief gives a 62-digit value for #87, `dc7343c71624576ee3c0f2e4d992fa6e808875ba377618fec0ad3dd798fcc0`. It is the true digest without its tenth and eleventh digits, `07`. The digest in the table is the one measured on the pinned blob, and it equals the one in the author's report. The other three digests of the brief are exact.

## 3. Mandated toolkit run

[lean-direct] The pinned tree was exported to a scratch directory outside the repository and the pinned toolkit was imported from that export, so the archive modules it compiled are the archive bytes and the candidates are the pinned blobs. The toolkit file was used byte for byte. Its generated audit command carries `set_option maxHeartbeats 0`; for this run the generated command was changed in memory to `1600000`, so every Lean command of the pipeline ran under a positive finite cap of at most 1,600,000. The work directory was empty, so the three imported archive files were compiled in the same run. The run took `716.073` s with a peak resident size of `12,775,702,528` bytes, and all four modules passed.

| Module | Compile exit / s | Errors / warnings | `leanchecker -v` exit / s | Axiom audit exit / s | Stored declarations / theorems | `sorryAx` / custom axioms / `.statement` dependencies | Positive `sorryAx` controls | `.olean` SHA-256 (bytes) |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| #81 | `0` / `52.248` | `0` / `0` | `0` / `16.033` | `0` / `12.274` | `780` / `659` | `0` / `0` / `0` | `2/2` | `c287230482adcb8f35fba113c97e80fe724e0591deb867a4bbb3f4c00c459b99` (`22,053,616`) |
| #83 | `0` / `209.216` | `0` / `0` | `0` / `194.555` | `0` / `11.859` | `427` / `313` | `0` / `0` / `0` | `1/1` | `5007631b6e1f1805f92d724313775eeb3bf346c10f33057b0e5bc39e811be76a` (`22,990,672`) |
| #87 | `0` / `56.953` | `0` / `0` | `0` / `12.631` | `0` / `14.917` | `447` / `370` | `0` / `0` / `0` | `1/1` | `39a8ee18f5ef782be4fa8717dd57a29dad9e1e4e5dccb25deee6e4f002a59fe0` (`10,532,224`) |
| #88 | `0` / `76.481` | `0` / `0` | `0` / `15.145` | `0` / `15.619` | `659` / `550` | `0` / `0` / `0` | `1/1` | `0226d360d38a6febb79ae5d2a227042c7fc5f6868e39d6f3da6f8ef69a1238ae` (`17,019,368`) |

All four object digests equal the digests in the authors' reports, and the objects of #81 and #83 equal those of the paused run, so the builds are reproducible bit for bit. The archive objects are `BombieriLangHeights.olean` `4c9ca16123cb907b67f0fd17e5afffc75226be051ba7c29ce1122240222951d0`, `FourTermEquation.olean` `1b0cd806fc427ee90f198662b842d895a816bf46774107759168e948664d6166` and `SharpMordellConjecture.olean` `bef694527e0183b9bd8b06af951e677da1bf7b3a138f593720c00ad1a0c111b8`. The first and third equal the digests recorded by Audit #24, and the second equals the digest in the author's report for #83. The authors' timings for #87 (`61.850` and `14.031` s) and #88 (`82.562` and `16.789` s) are from other runs and are not used. [Audit #24, archive objects](../wave-11/gateb_lean_audit_w11_m77_m79_fable.md#L118-L121) · [Author's table for #87](astra_w12_pair3_unconditional_lean.md#L29-L35) · [Author's table for #88](astra_w12_remaining_disc_to_forms_lean.md#L46-L53)

**Modules #84 to #86.** These figures are from the Audit #28 run at pin `6ec3ed8f6e57201985d6e0e649d5ac6499837d4d`, with the same toolkit, the same cap and the same method; they were not re-run, because the blobs are byte-identical at this pin. Module #84 imports one helper module, which was audited with it. [Audit #28, toolkit run](gateb_lean_audit_w12_m84_m86_fable.md#L54-L67) · [Audit #28, independent audit](gateb_lean_audit_w12_m84_m86_fable.md#L69-L90)

| Module | Compile exit / s | Errors / warnings | `leanchecker -v` exit / s | Axiom audit exit / s | Stored declarations / theorems | `sorryAx` / custom axioms / `.statement` dependencies | Positive `sorryAx` controls | `.olean` SHA-256 |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| #84 | `0` / `20.978` | `0` / `0` | `0` / `9.876` | `0` / `12.241` | `83` / `73` | `0` / `0` / `0` | `4/4` | `1986a4ba63b4dc8c08efe991c6b50889f7dcdb2dc54728426f62c6a967f3b7ad` |
| #85 | `0` / `13.120` | `0` / `0` | `0` / `8.934` | `0` / `14.909` | `86` / `81` | `0` / `0` / `0` | `1/1` | `1580072d2f2f1b034c57193675722720613264a961aaf7b3c82d8fa75bca57d6` |
| #86 | `0` / `12.348` | `0` / `0` | `0` / `9.145` | `0` / `9.547` | `75` / `68` | `0` / `0` / `0` | `1/1` | `6117946103c65b9669a7273e3cec568b6ea45b41b9dad1130ce00787b9300f21` |
| Helper of #84, `Wave6_R9_AlgebraicCore_And_W5_Hardening` | `0` / `11.554` | `0` / `0` | `0` / `9.116` | `0` / `14.434` | `124` / `112` | `0` / `0` / `0` | `4/4` | `0a05f52cd42649f3e750ed8ec937feb2896b1b6f57275cd55c0af16dac8a59c0` |

## 4. Independent kernel inspection

[lean-direct] A second audit, this auditor's own tool, shares no code with the toolkit. It loads each object and walks the kernel terms of every stored declaration: types, values, constructors and recursor rules, to a fixed point. It compares the result with `Lean.collectAxioms` and with a real `#print axioms` command for every declaration. For an imported module `#print axioms` and `collectAxioms` read one stored table, so the walker is the independent leg. It ran at a cap of 1,600,000 and all 22 of its conditions hold for each module.

| Check | #81 | #83 | #87 | #88 |
|---|---:|---:|---:|---:|
| Stored declarations (theorems + definitions) | `780` (`659` + `121`) | `427` (`313` + `114`) | `447` (`370` + `77`) | `659` (`550` + `109`) |
| Public theorems / public definitions | `50` / `22` | `77` / `39` | `88` / `30` | `230` / `57` |
| Private theorems / private definitions | `197` / `94` | `46` / `61` | `73` / `23` | `24` / `21` |
| Compiler-generated auxiliaries | `417` | `204` | `233` | `327` |
| Axiom set `{propext, Classical.choice, Quot.sound}` | `516` | `204` | `345` | `518` |
| Axiom set `{propext, Quot.sound}` | `28` | `98` | `23` | `53` |
| Axiom set `{propext}` | `214` | `54` | `41` | `42` |
| Axiom set `∅` | `22` | `71` | `38` | `46` |
| `sorryAx` / custom axioms / `opaque` / `unsafe` / `implemented_by` / `extern` | `0` | `0` | `0` | `0` |
| Walker = `Lean.collectAxioms` = `#print axioms` | `780/780` | `427/427` | `447/447` | `659/659` |
| Transitive closure, constants | `74,820` | `39,090` | `88,415` | `91,490` |
| Imported `.statement` placeholders in the closure | `0` of `2` | `0` of `1` | `0` of `1` | `0` of `1` |
| Positive controls: placeholder shows `sorryAx` in all three methods | `2/2` | `1/1` | `1/1` | `1/1` |
| Archive constants reached by the closure | `9` of `330` in `SharpMordellConjecture`, `0` of `144` in `BombieriLangHeights` | `0` of `8` in `FourTermEquation` | `40` of `330` | `114` of `330` |
| Stored declarations whose type mentions an archive constant | `36` | `0` | `24` | `113` |
| Whole-file arrow scan, comparisons / hits | `3,120` / `0` | `427` / `0` | `447` / `0` | `659` / `0` |
| Stored constants with safety `partial` | `1` | `3` | `0` | `0` |
| Inspector exit / s | `0` / `28.855` | `0` / `19.179` | `0` / `13.553` | `0` / `14.145` |

The walker and the toolkit agree on every shared count. The public theorem counts are counts of stored constants: they include the `congr_simp` lemmas that Lean generates for some definitions (1 in #81, 3 in #87, 6 in #88) and, in #83, eight instances that Lean stores as theorems. The arrow scan compares each stored type, syntactically and by definitional unfolding, with the patterns `A`, `A → B`, `A → B → C` and `A ∧ B → C` over the uppercase `Statement` of the imported archive files. With one imported archive file the only pattern is the statement itself; #81 imports two files and has four patterns. The author of #88 reports 91,488 closure constants where this walker finds 91,490; the two tools count differently and both find no placeholder.

**Compiler twins.** The constants with safety `partial` are the `_unsafe_rec` twins that the compiler generates for private recursive definitions: `implicitCoeff` in #81, and `pack`, `pow13` and `rangeSum` in #83. No stored constant refers to them.

**Generated lemmas outside the module namespaces.** Module #88 stores six compiler-generated lemmas attached to archive definitions: `diffHeight.congr_simp`, `primeSum.eq_1`, `discHeight.congr_simp`, `power.eq_1`, `Pair.conductor.congr_simp` and `Pair.degree.eq_1`. They are the unfolding and congruence lemmas that Lean generates on first use. The modules store the same kind of lemma for four Mathlib definitions: `LaurentSeries.derivative.eq_1` (#81, #87, #88), `FormalMultilinearSeries.ofScalarsSum.eq_1` and `IsDedekindDomain.HeightOneSpectrum.under.congr_simp` (#87, #88), and `NumberField.FinitePlace.equivHeightOneSpectrum.eq_1` (#88). Every other stored declaration of the four modules lies in the module's own namespace: nothing hand-written is declared in an archive or Mathlib namespace.

**Base names.** Some module-local names share a last component with an archive name, for example `ProjectiveLine.hom` and `ProjectiveLine.proper` in #88 and `K`, `x`, `y`, `chart` in #81. The full names differ, and the consumers reach every archive predicate by its full name.

**Defective control.** A deliberately defective module was run through both audits. It uses the placeholder `SharpMordellConjecture.statement`, derives from it a whole-file arrow, the archive leaf and the forms clause of Pair 3, declares an axiom and contains an explicit `sorry`. It compiles (`29.122` s, one warning) and replays (`4.206` s), as it should. The toolkit rejects it: 7 of 7 stored declarations are nonstandard and the placeholder dependency is reported. The walker rejects it in `11.281` s on exactly the seven conditions it was built to violate and on no other.

## 5. Source hygiene and heartbeat caps

[computed] All 88 modules tracked under `attacks/lean_direct/` at the pin were scanned with comments and string literals stripped. There are `0` occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `unsafe`, `partial`, `implemented_by`, `extern`, `native_decide`, `ofReduceBool`, `opaque`, `skipKernelTC` and `csimp`. Every file ends with a line feed and none contains a carriage return.

| Module | `maxHeartbeats` | Other options and local instances |
|---|---|---|
| #81 | `1600000` once ([L15](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L15)) | `maxRecDepth 8192 in` on one theorem ([L2755](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L2755)); two `local instance` lines ([L23](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L23), [L95](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L95)); `35` calls of `decide`, none with `+kernel` |
| #83 | `1600000` once ([L15](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L15)) | `maxRecDepth 12000` ([L16](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L16)); eight `local instance : Fact (Nat.Prime p)` lines for `p = 29, 71, 113`; `117` calls of `decide +kernel` |
| #87 | `1200000` once ([L20](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L20)) | `synthInstance.maxHeartbeats 100000` ([L22](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L22)); three `attribute [local instance]` lines ([L1296](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L1296), [L1381](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L1381), [L1971](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L1971)) |
| #88 | `1200000` once ([L13](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L13)) | `synthInstance.maxHeartbeats 100000` ([L15](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L15)); six `attribute [local instance]` lines |

The four candidates comply with the ceiling of 1,600,000. `decide +kernel` hands the evaluation of a `Decidable` instance to the kernel and trusts no compiled code: neither `Lean.ofReduceBool` nor `Lean.trustCompiler` occurs in any axiom set of [section 4](#4-independent-kernel-inspection). The local instances cannot alter an archive predicate, because each archive predicate carries its own instance arguments and the consumers restate the theorems without declaring any of these instances.

**The corpus does not comply everywhere.** The 88 sources contain `105` `set_option maxHeartbeats` commands with values from `350000` to `8000000`, and none with `0`. Eight commands in seven modules exceed 1,600,000: `DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues` (L46, `4000000`), `DirectArrow_AbcRel_Erdos_Faltings` (L8, `4000000`), `DirectArrow_Mordell_Fueter` (L6, `2000000`), `DirectArrow_SmoothPlane_AbcQ_Fueter9Tower` (L31, `4000000`), `DirectArrow_Subspace_PolyAbc` (L12, `4000000`), `Wave14_Geom_Hyperbolicity_Formal` (L16, `2000000`) and Module #80 `Wave11_Wall2_X7_QuadricSextics_And_Rigidity` (L52 and L105, `8000000`). All eight were recorded before: the first six by Audit #24 and the last two as finding F1 of Audit #25. This audit may not edit tracked files, so they stand. [Audit #24, remark 8](../wave-11/gateb_lean_audit_w11_m77_m79_fable.md#L323) · [Audit #25, finding F1](../wave-11/fable_audit_astra_x7_all_rational_sextics.md#L187)

## 6. Fresh consumers and controls

[lean-direct] Each consumer is a new file that opens no candidate namespace. A driver works in a temporary directory outside the repository: it compiles the imported archive files from the TAR bytes, compiles the unchanged pinned candidate against those objects, and compiles and replays the consumer with `leanchecker -v`. Every fresh archive object and every fresh candidate object is byte-identical to the object of the toolkit run. A gate `#gate name := c : T` declares `theorem name : T := c`, compares the stored type of `c` with the elaborated `T`, reports the strongest level that holds, and prints the axioms of `c`. The levels are `identical` (structural equality of the kernel terms), identical up to binder names, identical up to the kind of `let` binders, equal at reducible transparency, and equal at default transparency. Further commands check which module stores a constant, scan all constants of the environment for a base name, search the stored types of a module for a proposition, compare stored values with a transcription, and re-declare every public theorem of a module from its stored type.

| Consumer | Run | Lines | Source SHA-256 | Compile exit / s | Errors / warnings | Replay exit / s | Result |
|---|---|---:|---|---:|---:|---:|---|
| `FreshConsumerM81` | paused run, same blob | `807` | `c363d56cfebcbcc9e0b05e051e662110a907b688c4c77ce61c22e460d78eccc3` | `0` / `37.499` | `0` / `0` | `0` / `8.346` | 49 gates: 23 identical, 9 binder names, 17 reducible; 50 public theorems re-declared; 11 derived theorems |
| `NegControlsM81` | paused run, same blob | `461` | `616a5573f16d5975fa7a80bc8f0b3ae192758cd07e4834ca9b9b40a8afb2f3f7` | `1` / `43.120` | `43` / `0` | not run | `24/24` rejected, one of them only by timeout; `5/5` sanity gates pass |
| `FreshConsumerM83` | paused run, same blob | `1,066` | `ac7463a497c864b2f243019f08440931f70d7a9407b1b19ae270e71d3537edcd` | `0` / `76.770` | `0` / `0` | `0` / `65.209` | 77 gates: 43 identical, 29 binder names, 4 `let` kind, 1 reducible; 77 re-declared; 31 derived theorems |
| `NegControlsM83` | paused run, same blob | `476` | `673d9cd9530a68d595db46d0f4c50fb40936fd05227e3f49340e2faa60517225` | `1` / `9.466` | `50` / `0` | not run | `27/27` rejected; `4/4` sanity gates pass |
| `FreshConsumerM87` | this pin | `685` | `c6dbd9d29ae86debac96a94ee5e0a9a42433d89e859f16abbbae4aad8bd48e41` | `0` / `16.487` | `0` / `0` | `0` / `4.036` | 10 gates: 4 identical, 6 binder names; 5 archive values; 6 absence checks; 7 controls; 88 re-declared; 7 derived theorems |
| `FreshConsumerM88` | this pin | `807` | `7da636a21933d2251f139b75dddcede21862a6efd4d9499a793aa2593214395b` | `0` / `26.388` | `0` / `0` | `0` / `4.785` | 20 gates: 3 identical, 17 binder names; 8 archive values; 12 absence checks; 9 controls; 230 re-declared; 7 derived theorems |
| `FreshConsumerJoint` (#81, #87, #88 together) | this pin | `530` | `cc52d55f445f42cd491aaaff07055168b3d488ae37e4749caa2de5bccd91174c` | `0` / `4.568` | `0` / `0` | `0` / `3.730` | 6 derived theorems; 4 absence checks; 3 controls |
| `FreshConsumerCurve` (supplementary) | this pin | `443` | `e44ee347f4b5899d75aac16673f37f15616ad904b3e7b7fc5f3dc40ddefceb5a` | `0` / `4.742` | `0` / `0` | `0` / `4.083` | 2 derived theorems; 3 controls |

A negative file passes only if the compiler exits non-zero, every control block has an error, no sanity block has one and no error lies outside a block. The first attempt of the joint consumer was stopped by the driver, which treats any warning as a failure: four linter warnings came from two controls of this audit, in which a `norm_num` call was never executed. The two controls were rewritten with a proof term, the second attempt is clean, and the first is kept. The walker was run on the three consumer objects of this pin: `177`, `332` and `74` constants, all three axiom methods agree, and every theorem of this audit depends on axioms inside `{propext, Classical.choice, Quot.sound}`. Two of its 22 conditions are unmet there, and both concern two `partial` helper functions of the audit's own gate commands. It was not run on the supplementary consumer, whose theorems print the same three axioms.

- **#81.** `pointed`, `formsLe_one`, `formsLe_two` and `height_upper` are `identical`; `formsLe` is identical up to binder names. The 17 reducible gates have one cause: the module writes its abbreviation `K` where the consumer writes `ℚ⸨X⸩`, or its file-local instance where resolution finds `HahnSeries.powerSeriesAlgebra`. Twelve ownership checks pass, and in an environment of 784,429 constants each of the seven predicate names belongs to exactly one constant, stored by `SharpMordellConjecture`. Of the 24 controls, eighteen change one feature (the genus, the hypothesis `0 < m`, a constant, the gap set, a sign of the curve equation) and fail with a type mismatch, two offer `pointed` and `height_upper` as proofs of the two archive statements, three test the audit's own commands on wrong inputs, and one, with `θ` in place of `2θ`, is rejected only by a heartbeat timeout.
- **#83.** All 77 public theorem constants have a gate. Thirteen are stated with private definitions of the module, which the consumer reaches with `open private`. None of the 427 stored types is `FourTermEquation.Statement` or `FourTermEquation.Bound`. Of the 27 controls, 23 change one number or one hypothesis, two offer `exhibited_sextic_classes` and `gram_rank` as proofs of the archive statement and bound, and two test the audit's own commands on wrong inputs.
- **#87.** `heightAckermann_pair3`, `heightAckermann_pair3_conjunct`, `archimedeanDiscArea` and `half_log_const_le_four` are `identical`; `discHeightAt_to_heightWith`, `ring_disc_to_forms`, `ring_of_disc_area`, `regularOff_order_le`, `formsLe_mono` and `isIntegralForm_three_point` are identical up to binder names. The stored values of `AckermannBounds` and `Statement` equal a verbatim copy of the archive text structurally, `DiscHeightAt` up to binder names, and `HeightWith` and `HeightAckermannBounds` at reducible transparency, where the only difference is an auxiliary proof constant that Lean abstracts. 25 ownership checks and 7 base-name scans pass in an environment of 783,963 constants.
- **#88.** `pair4`, `heightAckermann_pair4` and `half_log_const_le_four` are `identical`; the other 17 gated theorems, which include all seven conditional rows, are identical up to binder names. Eight archive values match a verbatim copy, two structurally and six at reducible transparency for the same cause. 36 ownership checks and 8 base-name scans pass in an environment of 784,175 constants.
- **Controls for #87 and #88.** The theorems are rejected as proofs of the same clause with loss `3 * s`, of the clause without `0 < g`, of the whole leaf, and of the conclusion without its disc premise. No stored declaration of either module has the type of `Statement`, `AckermannBounds`, `HeightAckermannBounds`, the leaf with the relevant clause deleted, or its pair with loss `3 * s` or without `0 < g`. None of #88 has the type of `CanonicalAckermannBounds`, `DivisorAckermannBounds`, `DivisorForms` or the unconditional form of Pair 5, 6 or 7. Each command was also tested on an input where it must report a hit.

## 7. Module #81

**Verdict: `PASS`, `[lean-direct]`.** Each headline theorem has an archive predicate as the head of its stored type, applied to the module's algebra `A`. Nothing in the archive vocabulary is redefined, and on this curve the predicates are neither vacuous nor trivially true. [Archive predicates](../../statements_only/statements_only/SharpMordellConjecture.lean#L44-L60) · [Forms, mass and integrality](../../statements_only/statements_only/SharpMordellConjecture.lean#L88-L105)

| Claim in the brief | Kernel theorems | Verdict |
|---|---|---|
| Literal `IsPointedCurve 2 A` | `pointed` ([L622](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L622)), with `generators` ([L307](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L307)), `smooth` ([L601](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L601)) and `gap_set` ([L463](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L463)) | `PASS`. The consumer proves `IsPointedCurve g A ↔ g = 2`. |
| `FormsLe` at $\tfrac m2\log(9/\pi)$ and at $\log(7/\pi)$ for $m=2$ | `formsLe` ([L2701](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L2701)), `formsLe_one` ([L2711](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L2711)), `formsLe_two` ([L2714](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L2714)), from `mass_bound` ([L2601](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L2601)) and `forms_iff_mass` ([L1267](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L1267)) | `PASS` for every $m\ge1$, which is what the module states. These are upper bounds. |
| `HasUnitMass` | `positive_mass_family` ([L2981](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L2981)), `twice_theta_excluded` ([L3035](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L3035)), `triple_square_excluded` ([L3045](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L3045)) | `PASS`. One integer $n>0$ makes $(\theta/n)^m$ a form of unit mass in every degree $m\ge1$, while $2\theta$ and $3\theta^2$ have none. |
| `HeightLe 2 A (Real.log 8)` | `height_upper` ([L3304](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L3304)), with `linear_height_lower` ([L3515](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L3515)) | `PASS` as an upper bound from one explicit witness. No lower bound over all charts is claimed. |
| Integrality at every prime, including 2 and 277 | `prime_denominator` ([L1308](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L1308)), `four_tests` ([L926](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L926)), `nonsplit_node` ([L2757](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L2757)) | `PASS`. The statement is uniform in the prime; the consumer instantiates it at 2 and at 277. |

**The object is the stated curve.** [computed] [read] `equation` ([L153](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L153)) is $y^2+(x^3+x^2+x+1)y+x^2+x=0$, the minimal equation of the genus-two curve `277.a.277.1`. An exact verifier of this audit recomputed the discriminant $2^{12}\cdot277$ of the associated sextic, the marked branch with integer coefficients, the pole orders 3, 4 and 5 of the three generators, the constants behind both forms bounds, and the non-split node at 277: `31/31` checks pass.

**Non-vacuity and degree zero.** [lean-direct] The consumer proves that `A` has elements of orders −3, −4 and −5 and none of order −1 or −2; that for every $m\ge1$ some real `h` has `¬ FormsLe m A h`; that some form has unit mass and some has none; and that $\log(7/\pi)<\log(9/\pi)$, so the degree-two theorem is not a special case of the uniform one. The hypothesis `0 < m` cannot be dropped: the consumer proves `¬ FormsLe 0 A h` for every real `h`, because the archive exponent `2 / m` is `0` in degree zero. The author's text says "for every $m\ge1$"; one row of the author's table says "all-degree". [Author's statement](../wave-11/astra_w11_genus2_277a_formsle_and_mass.md#L3) · [Author's table row](../wave-11/astra_w11_genus2_277a_formsle_and_mass.md#L46)

## 8. Module #83

**Verdict: `PASS` for the 77 public theorems as stated; `QUALIFY` for the title; `[lean-helper]` throughout.** The module states, on concrete Mathlib objects and on integer tables that it defines itself, what the column "What the kernel checks here" of the author's report says. It uses `0` of the `8` constants of `FourTermEquation`, and none of its theorems says that the exhibited list is complete. Its docstring says the same ([L4-L10](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L4-L10)). [Author's table](astra_w12_x7_complete_d6_lean_certificate.md#L7-L13)

**What the kernel certifies.** [lean-helper] The three figures of the brief are kernel statements in this form.

- **1,176 classes.** `exhibited_sextic_classes` ([L1522](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L1522)) with `sextic_words` ([L1421](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L1421)): the 147 plane words (degree 6, square 0) and the $3\times343=1{,}029$ space words (degree 6, square −12) are pairwise distinct, and each is an integer combination of lines with those invariants (`plane_classes` ([L1495](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L1495)), `space_classes` ([L1487](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L1487)), `Represents` ([L1457](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L1457))).
- **Rank 91 and the left inverse.** `gram_rank` ([L857](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L857)): the $147\times147$ integer matrix has rank 91 over $\mathbb Q$. `integral_left_inverse` ([L1325](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L1325)): an integer $91\times134$ matrix `A` has `A * pairTable = 1`, and `saturation` ([L1335](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L1335)) follows.
- **Reduction at 29.** `projection29_counts` ([L1709](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L1709)): each of three representatives has 54 affine zeros over the field with 29 elements and passes the gradient test at every zero. `projected_models29` ([L1726](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L1726)): the 147 normalised models are pairwise distinct. The consumer extends the count and the gradient statement to all 147 models in the kernel.
- **Supporting certificates.** `param_irreducible` ([L76](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L76)) and `param_galois` ([L101](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L101)) for the parameter cubic; `jacobian` ([L355](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L355)), non-vanishing minors at every non-zero solution over every field satisfying `Good` ([L277](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L277)); `hodge` ([L910](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L910)) and `excluded_genera` ([L974](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L974)), the inequalities behind the exclusions in degrees 2, 3 and 5; `primitive_character_census` ([L1767](../lean_direct/Wave12_Wall2_X7_Complete_Degree6_Classification.lean#L1767)), 186 = 90 + 96.

**The boundary between kernel and paper.** [read] [computed] The last column names the independent check of this audit; the letters are the groups of its second verifier, `53/53` checks in `55.3` s.

| Claim | In the kernel | Outside the kernel | Said by the author | Checked here |
|---|---|---|---|---|
| The space sextics are smooth canonical curves of genus four | Non-vanishing minors; Hilbert polynomial | Projective Jacobian criterion, connectedness, adjunction | Yes, [L19](astra_w12_x7_complete_d6_lean_certificate.md#L19) | Hypotheses of `jacobian` met at a point |
| 1,029 distinct curves | 1,029 distinct signatures and words | Distinct signatures give distinct curves | Yes, [L21](astra_w12_x7_complete_d6_lean_certificate.md#L21) | D |
| `intersection` is the intersection matrix of the 147 lines | Lines of one pairing lie on the surface; `gram` equals `intersection` relabelled | The table is a definition, not a theorem about incidence | Not said explicitly | A: true incidence over four prime fields equals the table |
| The words are the classes of the curves | Degree and square of each word; pairings of three seeds in one pairing at 29 | The other two pairings; the identification itself | Partly, [L23](astra_w12_x7_complete_d6_lean_certificate.md#L23) | D: true pairings with all 147 lines in all three pairings |
| The lines generate the Néron–Severi group | Integer left inverse of the $134\times91$ table | That 43 rows are intersection numbers at 13; specialization | Yes, [L31](astra_w12_x7_complete_d6_lean_certificate.md#L31) | B, C |
| Picard number 91 | Rank 91; the census; Jacobi sums | Weil's eigenvalues, cycle class map, specialization | Yes, [L33](astra_w12_x7_complete_d6_lean_certificate.md#L33) | F |
| No integral curves in degrees 2, 3, 5 | Three integer inequalities | The geometric hypotheses; genus bounds | Yes, [L29](astra_w12_x7_complete_d6_lean_certificate.md#L29) | G |
| Every integral curve of degree at most six is in the list | Nothing | The exhaustive search and the uniqueness argument | Yes, [L3](astra_w12_x7_complete_d6_lean_certificate.md#L3) and [L35](astra_w12_x7_complete_d6_lean_certificate.md#L35) | Not re-run in this audit |
| 147 plane models at 29, each with 54 smooth points | 147 distinct functions; count and gradient test for three representatives | Transfer to all 147; the stencil as a derivative | Yes, [L37](astra_w12_x7_complete_d6_lean_certificate.md#L37) | Closed in the consumer; E |

The author's report is accurate on every row it addresses. Two rows carry a gap that it does not spell out, the definition of `intersection` and the restriction of the seed pairings to one pairing. Both were closed by direct computation and neither changes a statement. Completeness itself is the computer-assisted classification of a Wave 11 report, audited separately; this audit did not re-run that search and gives no verdict on it. [Classification](../wave-11/fable_w11_x7_nodal_sextics.md#L3) · [Its audit](../wave-11/astra_audit_fable_x7_d6_classification.md#L3-L11)

**Tag.** [read] The checklist reserves `[lean-direct]` for results bound to `statements_only` types. No stored type of #83 mentions an archive constant, so the module is `[lean-helper]` throughout, and the pending inbox entry `20261211-054136_astra-w12-x7-d6-lean_lattice-and-curves_f342.md` should carry that label for its kernel statements. [Tag criteria](../../tools/spec_integrity_checklist.md#L43-L44)

## 9. Module #87

**Verdict: `PASS`, `[lean-direct]`.** The module proves the third of the seven disc-to-forms pairs without any hypothesis outside the archive. The one module-local proposition that an intermediate theorem takes as a hypothesis, `ArchimedeanDiscArea` ([L1976](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L1976)) in `ring_of_disc_area` ([L2109](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L2109)), is proved in the module by `archimedeanDiscArea` ([L2933](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L2933)), and no export carries it. [Seven pairs](../wave-11/fable_w11_smoothcurve_disc_to_forms_and_g0_abc.md#L148-L160)

| Export | Stored statement | Gate |
|---|---|---|
| `heightAckermann_pair3` ([L3072](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L3072)) | `∀ s g, 0 < g → g ≤ s → DiscHeightAt g s (1 / (s + 1)) (ack 19 (s + 5)) → HeightWith g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)` | `identical` |
| `heightAckermann_pair3_conjunct` ([L3080](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L3080)) | The same premises give the literal conjunction of archive lines 669 and 670. | `identical` |
| `discHeightAt_to_heightWith` ([L3056](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L3056)) | `∀ g r, 0 < g → ∀ ε B, DiscHeightAt g r ε B → HeightWith g r (1 + ε) (1 + ε) (B + 4 * r)` | binder names |
| `ring_disc_to_forms` ([L3048](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L3048)) | For a number field `F`, a subalgebra `A` of `F⸨X⸩` without elements of positive order, and `0 < g`: `HeightLe g A h` gives `FormsLe m (extend A E) (m * [E:F] * (h + ½ log(256/π) * [F:ℚ]))` for every number field `E` over `F` and every `m > 0`. | binder names |
| `half_log_const_le_four` ([L2255](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L2255)) | `Real.log (256 / Real.pi) / 2 ≤ 4` | `identical` |
| `isIntegralForm_three_point` ([L3139](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L3139)) | For an absolute value `v`, `t ≠ 0, 1` in the subfield generated by `A`, and a polynomial `P` of degree at most `m` whose coefficients have `v` at most one, $P(t)\,(Dt)^m/[t(1-t)]^m$ satisfies the archive's `IsIntegralForm m A` at `v`. | binder names |

[Archive clauses](../../statements_only/statements_only/SharpMordellConjecture.lean#L667-L671) · [`DiscHeightAt`](../../statements_only/statements_only/SharpMordellConjecture.lean#L377-L379) · [`HeightWith`](../../statements_only/statements_only/SharpMordellConjecture.lean#L306-L310)

**What is and is not proved.** [lean-direct] The theorem is an implication between two clauses of one archive leaf. It proves neither clause: no stored declaration has the type of `HeightAckermannBounds`, `AckermannBounds` or `Statement`. Of the 214 stored declarations that are not compiler auxiliaries, exactly the first three rows of the table mention `DiscHeightAt` or `HeightWith`. The hypothesis `0 < g` is the archive's own; the proof passes it to the archimedean area comparison and to the finite-place bound, which work on the pole window from `2g` to `4g` of the archive's `IsDisc`. The stored loss is the archive's `4 * r`. The ring statement would give $\tfrac12\log(256/\pi)\,r\approx2.2002\,r$, and no theorem with a smaller loss than `4 * r` is stored. The three-point theorem is the sufficiency direction only, as its docstring says. Audit #26 passed the reduction of Pair 3 to the ring statement and qualified the closure; with `ring_disc_to_forms` ([L3048](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L3048)) in the kernel that qualification is lifted. [Audit #26, Pair 3](astra_gateb26_audit_fable_m82_smoothcurve.md#L9)

**Non-vacuity.** [lean-direct] The joint consumer applies `ring_disc_to_forms` ([L3048](../lean_direct/DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional.lean#L3048)) to the genus-two ring of #81: its three hypotheses hold together there, by `pointed` and `height_upper`, and the conclusion is a `FormsLe` bound on every coefficient extension in every positive degree. A control without the archimedean term is rejected, and so is a control at genus zero. [computed] For `E = ℚ` and `m = 1` the bound is $\log8+\tfrac12\log(256/\pi)\approx4.280$, against the $\tfrac12\log(9/\pi)\approx0.526$ that #81 proves directly for the same curve: the general theorem is consistent with the special one and much weaker. [lean-direct] At the level of schemes, the class of curves over which Pair 3 quantifies is inhabited: a supplementary consumer proves `∃ C : SharpMordellConjecture.Arithmetic.SmoothCurve ℚ, C.genus = 2` from two modules certified by earlier audits, the Wave 10 global-model module and Module #76, and the rebuilt objects of both equal the digests that those audits recorded. [read] The premise of Pair 3 also asks for a point with an expansion, `IsExpansion x j`. In the 88 pinned sources this name occurs only in #82 and #88, as a hypothesis or inside a definition, and this audit found no construction of one. A complete instance of the premise of Pair 3 on a curve is therefore not available in the kernel; the instance above is at the level of rings. [Bridge between curve structures](../lean_direct/Wave10_BMY_GlobalModel_And_CrossFileAudit.lean#L418-L425) · [Curve](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L1127-L1137) · [Genus](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L1951)

**Author's report.** [read] Its figures were reproduced: 447 stored declarations, 370 theorems, the object digest, and the equivalence of the leaf with its Pair 3 clause omitted. Its second audit run used a limit of 16,000,000 heartbeats; the same audit passes here at 1,600,000. [Author's verification table](astra_w12_pair3_unconditional_lean.md#L29-L35)

## 10. Module #88

**Verdict: `PASS` for the unconditional exports, `QUALIFY` for the title, `[lean-direct]`.** The module imports only `Mathlib` and the archive file; it ports the machinery of #87 and does not import it. Its report claims one of the six remaining pairs, which is what the kernel stores. [Author's disposition table](astra_w12_remaining_disc_to_forms_lean.md#L5-L14)

| Unconditional export | Stored statement | Gate |
|---|---|---|
| `pair4` ([L3853](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3853)) | `∀ s g, 0 < g → ∀ n, g + n ≤ s → PairHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5)) → PoleHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)` | `identical` |
| `heightAckermann_pair4` ([L3845](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3845)) | The same premises give the literal conjunction of archive line 671. | `identical` |
| `pairHeightAt_to_poleHeightAt` ([L3826](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3826)) | `∀ g n r, 0 < g → ∀ ε B, PairHeightAt g n r ε B → PoleHeightAt g n r ε (B + 4 * r)` | binder names |
| `canonicalHeightWith_of_divisorFormsAt` ([L4814](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4814)) | `DivisorFormsAt g n r ε B → CanonicalHeightWith g n r (1 + ε) (1 + ε) B`, with no genus hypothesis and no loss | binder names |
| `marked_disc_to_polar_forms` ([L3810](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3810)), `divisor_disc_to_polar_forms` ([L3798](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3798)) | Ring statements: `MarkedHeightLe` or `DivisorHeightLe` gives `PolarFormsLe` on every coefficient extension, with the constant of #87 | binder names |
| `line_marked_height` ([L3962](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3962)), `line_diameter_polar_forms` ([L4003](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4003)), `line_log_form_control` ([L4437](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4437)) | The diameter estimate on the explicit Laurent line for every tuple of at least two distinct points, and a form with central coefficient one that is integral, passes the polar test with its two finite marks and fails it without them | binder names |
| `abc_tower_lt_disc_intercept` ([L5182](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5182)) | `2 ^ (2 ^ (2 ^ (12 * n + 90))) < ack 19 (s + 5)` for `3 ≤ s` and `n ≤ s` | binder names |

[Pair 4 exports](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3826-L3857) · [`PairHeightAt` and `PoleHeightAt`](../../statements_only/statements_only/SharpMordellConjecture.lean#L381-L389)

| Pair | Conditional theorem | Premise used | Hypotheses of the module's own |
|---|---|---|---|
| 1 | `pair1_of_native_disc` ([L5097](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5097)) | The archive's premise, `SharpMordellDisc (nestedBound 24)` and `Least` | `HasLineChart` ([L4834](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4834)) for every split, and `NormalizedLineIntercept` ([L5091](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5091)) |
| 1 | `pair1_of_lineCharts` ([L5003](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5003)), `pair1_of_discMordell_and_lineCharts` ([L5056](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5056)) | Another archive clause instead: `LineHeightWith` at `ack 16 (s + 5)`, or `DiscMordell` at `ack 19 (s + 5)` | `HasLineChart` ([L4834](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4834)) for every split |
| 2 | `pair2_of_reductionCharts` ([L4935](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4935)) | `PairHeightDiagonal` | `HasReductionChart` ([L4901](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4901)) for every split and exceptional set |
| 5 | `pair5_of_baseChangeCharts` ([L4940](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4940)) | `PairHeightAt` | `RationalBaseChangeCharts` ([L4874](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4874)) |
| 6 | `pair6_of_lineCharts` ([L4951](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4951)) | `LineHeightWith` | `HasLineChart` ([L4834](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4834)) for every split |
| 7 | `pair7_of_splitCharts` ([L4945](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4945)) | `PairHeightAt` | `HasDivisorChart` ([L4361](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4361)) for every split |

**The conditional rows are reductions, not closures.** [lean-direct] The six hypothesis predicates (`SectionChart` ([L4286](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4286)) and the five named in the table) are definitions of the module. Of its 332 stored declarations that are not compiler auxiliaries, 14 theorems mention one of them, always as a hypothesis, and none proves an instance of one. 19 mention `PoleHeightAt`, `CanonicalHeightWith`, `CanonicalLe` or `DivisorFormsAt`: five without a chart hypothesis, namely the first four rows of the first table and a private monotonicity lemma, and fourteen with one. Under the witness rule of the checklist an unproved, unwitnessed custom hypothesis keeps a theorem conditional, exactly as for #84. The seven conditional theorems are gated at their stored types and certified as statements; Pairs 1, 2, 5, 6 and 7 stay open. The author's report says so row by row and names the missing constructions. [Witness rule](../../tools/spec_integrity_checklist.md#L13-L15)

**Pair 4.** [lean-direct] The premises of `pair4` ([L3853](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3853)) are the archive's, in the archive's order, and `PoleHeightAt` asks for an extended tuple with `SamePoints` together with the forms bound; the module constructs that tuple. The same controls as for Pair 3 are rejected. The domain of curves is the one shown inhabited in [section 9](#9-module-87); a complete instance of the premise is likewise absent from the kernel. **A corollary of this audit.** The consumer proves `pair5_of_pair7`: the unconditional form of Pair 7 implies that of Pair 5, through `canonicalHeightWith_of_divisorFormsAt` ([L4814](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4814)). Pair 5 therefore needs no separate proof once Pair 7 is closed: the pairs that remain to be proved are 1, 2, 6 and 7. **The tower comparison** is a negative result, as the author says: the abc tower is smaller than the archive's disc intercept, so the known model-conditional consumer does not give the tower by monotonicity.

## 11. The archive leaf and the generating components

[lean-direct] The archive leaf of lines 667 to 671 parses as `∀ s, (line clause) ∧ ∀ g, 0 < g → ((g ≤ s → DiscHeightAt … ∧ HeightWith …) ∧ ∀ n, g + n ≤ s → PairHeightAt … ∧ PoleHeightAt …)`. The consumers of this audit prove the following, each on the three standard axioms and each using a candidate only through the theorem named.

| Theorem of this audit | Statement | Uses |
|---|---|---|
| `line670_redundant` | `HeightAckermannBounds ↔` the same text with the `HeightWith` clause deleted | `heightAckermann_pair3` of #87 |
| `line671_redundant` | `HeightAckermannBounds ↔` the same text with the `PoleHeightAt` clause deleted | `pair4` of #88 |
| `lines670_671_redundant` | Both deletions at once | both |
| `canonicalAckermann_of_divisorAckermann` | `DivisorAckermannBounds → CanonicalAckermannBounds` | `canonicalHeightWith_of_divisorFormsAt` of #88 |
| `statement_iff` | `SharpMordellConjecture.Statement ↔` the same eight conjuncts with the fifth reduced by all three clauses | all three |

The reduced texts are not definitionally equal to the originals, and neither module stores a proof of a reduced leaf. The fourth conjunct of the archive's `AckermannBounds`, the canonical leaf of lines 673 and 674, is thus implied by its fifth, the divisor leaf of lines 676 to 678; the author states the underlying implication and this audit draws the consequence for the leaf. The authors' reports give the first two rows from consumers of their own; the statements here were written and proved independently. [Leaves](../../statements_only/statements_only/SharpMordellConjecture.lean#L667-L678) · [`AckermannBounds`](../../statements_only/statements_only/SharpMordellConjecture.lean#L766-L769)

[computed] **Generating components: 31.** All of this happens inside the single file `SharpMordellConjecture`. The arrow scan of [section 4](#4-independent-kernel-inspection) finds no whole-file arrow in the four modules, and a textual census of all 88 pinned modules finds no whole-file arrow outside the recorded graph. Recomputed at this pin, the 41-file graph has 31 generating components with R8 and R9 each omitted or included, every one irredundant and forced, and 30 only under the hypothetical three-premise rule for `FueterPolyaConjecture` discussed in the Audit #28 report. The count is for the pin. A module added after the pin concerns `FueterPolyaConjecture`. It is outside the pin and was not examined here. [Audit #28, scenarios](gateb_lean_audit_w12_m84_m86_fable.md#L279-L294)

## 12. Corpus: 88 of 88

[computed] At the pin, `attacks/lean_direct/` holds 88 modules with `94,636` lines, `4,605,331` bytes and `13,846` stored declarations. The ledger *gate-b-v15.tsv* *(private archive)* (SHA-256 `e0fa01b3e15f8a7617f855f3403d5912e1291e1355ef0d449c359b668aa8d50b`) has 79 rows for Audits #1 to #24, with `77,817` lines and `11,197` declarations. All `79/79` rows match the pinned blobs in path, line count and SHA-256. The other nine modules are these.

| Module | Lines | Stored declarations | SHA-256 | Independent Gate-B report | Mechanical | Specification |
|---|---:|---:|---|---|---|---|
| #80 `Wave11_Wall2_X7_QuadricSextics_And_Rigidity` | `112` | `29` | `0c0a06ac94ea1cbdc903dd31093a5500c55cf7f628c1c8545a545960f1de6d05` | [Audit #25](../wave-11/fable_audit_astra_x7_all_rational_sextics.md#L168-L201) | kernel gates pass; heartbeat cap not met | `QUALIFIED` |
| #81 `Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass` | `3,533` | `780` | `caefd5bb7dbfa7aaad757d99c86510b6a16c7695435b032a895eebc842c951b1` | this report | `PASS` | `PASS` |
| #82 `Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc` | `597` | `63` | `cc734664a3c71cc9d023fadbc5eec3b528a1229358364d47a97690116175cc70` | [Audit #26](astra_gateb26_audit_fable_m82_smoothcurve.md#L1-L13) | `PASS` | `PASS` with scope qualifications |
| #83 `Wave12_Wall2_X7_Complete_Degree6_Classification` | `1,774` | `427` | `e2f676f02aa0d6a69c1a61437c5af3de6372481cc7541ac5851fa1c1d60526b0` | this report | `PASS` | `PASS` as stated; `QUALIFY` title |
| #84 `DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount` | `1,040` | `83` | `ff482a31fe9ac391b9386f4a3b5a589aa78654e6a0511e0cda36ff2ea859bd45` | [Audit #28](gateb_lean_audit_w12_m84_m86_fable.md#L8-L22) | `PASS` | `PASS`, conditional |
| #85 `DirectArrow_W12_L1_SharpMordell_DiscToForms_Partial` | `832` | `86` | `563d7cf1638dc089b32b2f9a149d793282b2fc45dbf4568ce39c3811e1edb732` | [Audit #28](gateb_lean_audit_w12_m84_m86_fable.md#L8-L22) | `PASS` | `QUALIFY`, partial |
| #86 `DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction` | `557` | `75` | `94075b7f6dc332f009cc62496ba51ae30bf976b182057f8c6daab26b4f74d4e4` | [Audit #28](gateb_lean_audit_w12_m84_m86_fable.md#L8-L22) | `PASS` | `PASS` |
| #87 `DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional` | `3,172` | `447` | `dc7343c7107624576ee3c0f2e4d992fa6e808875ba377618fec0ad3dd798fcc0` | this report | `PASS` | `PASS` |
| #88 `DirectArrow_W12_AllDiscToForms_RemainingPairs` | `5,202` | `659` | `e786ae4c8ab9f992e8e752672cf779994d7dc3912fe6109436d1df537352b9c1` | this report | `PASS` | `PASS` for unconditional exports; `QUALIFY` title |

The nine rows add `16,819` lines and `2,649` declarations. The digests of #80 and #82 equal those in their audit reports. Every one of the 88 modules is therefore covered by a Gate-B audit in which compilation, kernel replay and the stored-declaration audit pass, with no `sorryAx`, no custom axiom and no placeholder dependency: 79 through the ledger of Audits #1 to #24 and nine through Audits #25 to #29. Three qualifications belong to the figure and are not removed by it.

1. **Heartbeat cap.** 81 of the 88 sources meet the ceiling of 1,600,000. Seven do not, as listed in [section 5](#5-source-hygiene-and-heartbeat-caps): six baseline modules certified by earlier audits, and #80, which Audit #25 marked `QUALIFIED` for this reason. Measured against the cap of this brief, those seven carry an open hygiene finding while their kernel gates pass. The fix is a change to tracked sources followed by a recompile, which is outside this audit.
2. **Specification.** A mechanical pass is not a claim about what a module proves. The specification verdicts of the individual audits stand: among the nine rows above, `QUALIFIED` for #80, `QUALIFY` for #85 and for the titles of #83 and #88, and conditional results for #84 and for five pairs of #88.
3. **Depth of this audit.** It compiled and inspected #81, #83, #87 and #88. For the other 84 modules it verified that the pinned blob is the audited one and did not recompile them. Two of them, the Wave 10 global-model module and Module #76, were rebuilt for the supplementary consumer and reproduced their recorded objects.

## 13. Observations

None of these blocks certification.

| # | Item | Observation | Effect |
|---|---|---|---|
| O1 | Brief | The digest given for #87 has 62 hexadecimal digits. | None. The measured digest equals the author's. |
| O2 | #81 | "All-degree" means $m\ge1$. `FormsLe 0 A h` is false for every `h`. One row of the author's table and one sentence of the executive synthesis page say "all-degree". | Wording only. |
| O3 | #81 | The constants are upper bounds. Neither the least `FormsLe` constant nor the least `HeightLe` constant is determined, and the author claims neither. | None. |
| O4 | #81 | The import of `BombieriLangHeights` is unused. One negative control is rejected only by a heartbeat timeout. | None. |
| O5 | #83 | "Complete" in the file name and the commit title refers to the classification that the module supports. | Index rows should say `[lean-helper]` and name the boundary. |
| O6 | #83 | The compile takes `209` s and the replay `195` s. Under the 240 s allowance per phase of the author's command there is little headroom on a loaded machine. | None here; this run allowed more. |
| O7 | #83 | Thirteen public theorems are stated with private definitions and can be restated downstream only with `open private`. | Their meaning was read and re-implemented. |
| O8 | #87 | The author's second audit run used 16,000,000 heartbeats. The module itself uses 1,200,000 and the audit passes at 1,600,000. | None. |
| O9 | #87, #88 | The file names begin `DirectArrow_`. Both results are implications between clauses of one archive file, not arrows between files. | Index rows should not count them as graph arrows. |
| O10 | #88 | "AllDiscToForms" in the file name; one of six pairs is closed. The report's first paragraph states the true count. | Index rows should name Pair 4 and list the five conditional pairs. |
| O11 | #88 | The module does not import #87. It repeats 2,826 of the 3,172 lines of #87 verbatim and in order, and 188 declaration names occur in both, under the namespaces `Wave12Pair3` and `RemainingDiscForms`. | None. Both copies are audited. |
| O12 | #88 | Six compiler-generated lemmas are stored under archive namespaces. | None. No hand-written declaration is. |
| O13 | #87, #88 | A text round trip of the pretty-printed public statements is informative only: 75 of 88 and 193 of 230 re-elaborate to the stored type, up to binder names or reducible unfolding. The others do not parse or elaborate as printed, and three in #88 elaborate to a different term. | None. Every public theorem was re-declared from its stored type. |
| O14 | #87, #88 | Neither module has companion theorems with the names `exists_nontrivial_satisfier` and `exists_counterexample_without_key_hyp`. #87 leaves no predicate of its own undischarged. #88 leaves six, and none of them has a witness. | The reason for the conditional verdict on five pairs. |
| O15 | Toolkit | The generated audit command uses `maxHeartbeats 0`. This run replaced it in memory by 1,600,000. | The toolkit file is unchanged. A finite default would remove the need. |
| O16 | Pages | `08-lean-inventory.md` still says that #80 and #81 await independent Gate B. | For the curator. |

## 14. Scope limits, repository state and tooling

[read] **Limits.** This audit gives no verdict on the completeness of the degree-six classification, on the unconditional forms of Pairs 1, 2, 5, 6 and 7, on any clause of the archive leaf itself, or on the 84 modules it did not recompile. The proofs in #87 and #88 were not re-derived by hand: the verdicts rest on the kernel, on the literal types and on the controls.

[computed] **Repository state.** While this audit ran, concurrent work moved `HEAD` away from the pin. At the final custody snapshot it was `d61a2e278dabe66f2402df9013f77180a5f1577a`, three commits later: a set of swarm prompts, a new Lean module with its report, and a set of probe audits. All 88 pinned module blobs are unchanged at that commit. It tracks one further module under `attacks/lean_direct/`, `DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean`, called Module #89 in its commit title. That module lies outside the pin and has no independent Gate-B report, so the current tree stands at 88 of 89. The working tree also holds untracked files of other agents, among them one more Lean file under `attacks/lean_direct/`. This audit did not touch them.

[computed] **Tooling.** The audit's own files stay outside the repository. Their SHA-256 digests are recorded for provenance.

| File | SHA-256 |
|---|---|
| Custody snapshot script | `d18a1bf94eb88c9e212ea543ff8cc2ad7c56a4c5772bb55bd4b98a730c058eee` |
| Toolkit runner | `0937b63b7f6291b71433cf36b46c7704574905a91482e511da8c21b40925d316` |
| Independent walker, driver | `fdee1cda61fc8f2baebb0971dad985839e8aea707e24a23655e6c19f6c6d5fae` |
| Independent walker, Lean template | `3b35bbf07d61f8d0c4339dafc80578793deacd6ad97752b9e4158748b33e3685` |
| Hygiene scan | `ed05fa0bf1d17d66dce0c21f2fae8c9d33cdfeeb28a7f0523b26abe4b40eafb1` |
| Corpus census | `73fa26e2a3889c10cf0208584341d1d8ddc04f37f48b34ebdb1a4d87992e9483` |
| Generating-components computation | `eaabb7e474ef600aad3187df03ddf8a310e8af96681d54eec60c314c4230e888` |
| Fresh-consumer driver | `c3f48e04de43ff9e5cd62c6bc644a5442f0bb805107631eaa8b2134f592c12b4` |
| Wrapper of the driver for the supplementary consumer | `adfd89567b33dab44ad3007bbc332db472939f49d2d2f94ec93b6765db84271b` |
| Gate commands, Lean prelude | `21c80525e8c223d027d39a322c1579f730f7aa48230ab3d7719f8edec2b75344` |
| Consumer template for #87 | `7dbae63d16b4ad9798420b4c50d64537705b2d8a675fdebc765dd329331aa6b5` |
| Consumer template for #88 | `5d201604a431808dc6d02b1715dbc48562e6a0ed2d47f230d53da145bf65b31a` |
| Joint consumer template | `82a671641d9cd49f31d13e0ac9e8b10cce0fd0b690b0b53ae0136ab2ef2ff8b9` |
| Supplementary consumer template | `6bce66be2107990af7bedaec588b39621530d6fa0e86175b2e7118c152c3e077` |
| Defective control module | `f50acdbdf254f0d640ecb2b93513bf5d0afde8af3402c20b0adb863711593c09` |
| Verifier for the curve of #81 (paused run) | `dc79d647087e1afc4016d25a83c15fca26fa04cf2968579c1e654137557c4788` |
| Verifier for the tables of #83 (paused run) | `126d7994786c05f1659113bd68422b01ba88eb2fcce56e701f16331a596585bc` |

| Receipt | SHA-256 |
|---|---|
| Custody, before the first run | `32c481b8d756a59c89da582057378b5cefad9c8f3e01e0200e5f8d37e62236c6` |
| Custody, after the last Lean run | `ea3558a9d3dcf31522d81f0820f677439c6fdbd555dbda58c246119185e45cf9` |
| Toolkit result, four modules | `6b9db6006603a4965385b1a8eaf368efa1d25f89e94e54c0ddc3c75705752698` |
| Independent inspection, #81 | `b12ddbd46377c50d5b9054b2bc18b9b762909a68d4151de8c69cc68871663663` |
| Independent inspection, #83 | `1109c26bdb4bbc3980c3545f9ae508d61f502ad29b919fd8d38db23d11bfdafc` |
| Independent inspection, #87 | `61a30988cd5969ede2c855cafc5a791f4a276ae4ba94f21ceebb02c2f78d96ff` |
| Independent inspection, #88 | `06c1bac732f3e287818f5cb6dd877acfde9735c2940946f11c39903fcfd51739` |
| Hygiene scan of 88 modules | `4a3761711e04329418db49b77fc0565aaf838b981879e8ca2ea4b219d6f360a3` |
| Corpus census | `1cb88f85cc289c7b4679fe04f035addf044936f66c7fd234ad0685dbd5584b52` |
| Generating components | `fc20fc54345a0cd03f3c5df0226e18fe722ea0a9dea87995430e08542fb49f5b` |
| Consumer object, #87 | `df10b0d833366c0d7f0b6bb2f7d5bab42615181193325b2ac6ebd241538065b8` |
| Consumer object, #88 | `b6623c11b8e9b24fefc34b70a01e6f21c9d1f75aa9ff2cabf0d81cd2d86a55db` |
| Consumer object, joint | `25e5f4e43b304c1f48fc33eb6eeefc049cb512ca3dbe2359405784f056efe828` |
| Consumer object, supplementary | `b2ac999bcd5b0e54109b2425c86c5bf14f8f7a6c832e17e537db4aa60e5b7b51` |
| Consumer object, #81 (paused run) | `111e165c36ccd26b9f29656396a9b734f4392325cd07c3d2989e9b50998a425b` |
| Consumer object, #83 (paused run) | `c5b5065cecd0a6621095e2d48c11620de9c89ddc23f07c1c79fdc3608b0e9686` |
| Pinned `lean` binary | `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554` |
| Pinned `leanchecker` binary | `cfde41cb11dde58c84e9c60c551fd104bb2fc1104ad44dca932a923120272a35` |
