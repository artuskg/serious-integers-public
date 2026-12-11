# Gate-B Lean 4.34.1 Audit #28 · Modules #84, #85 and #86 (R9 reduction, W12-L1, W12-L2)

**Auditor:** Fable 5.2 (max), cross-family review sub-agent.
**Pin:** `6ec3ed8f6e57201985d6e0e649d5ac6499837d4d`.
**Date:** 2026-12-11 (Asia/Bangkok).
**Toolchain:** Lean 4.34.1 (`5045d0056413266e57c625dcd7c365b10e377c52`), Mathlib v4.34.1 (`d13f23b723b8a846827a245b89c10fc7d3f11612`).

## Verdicts

| Item | Gate-B mechanical | Specification | Tag |
|---|---|---|---|
| Module #84, `DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean` (Astra) | `PASS` | `PASS` as a conditional reduction. The stored headline is exactly `UniformBombieriLang.Statement → W12R9.TricanonicalQuadraticEmbeddingHypothesis → UniformMordellCount.Statement`. The extra premise has no Lean proof, so this is not an arrow between archive files. | `[lean-direct]` |
| Module #85, `DirectArrow_W12_L1_SharpMordell_DiscToForms_Partial.lean` (6 Pro, W12-L1) | `PASS` | `QUALIFY`. Partial return: none of the three locked exports is declared. The 44 named public theorems are certified as building blocks. The only target-level theorem is the seed's `assemble_six`, conditional on the two open targets. | `[lean-direct]` for the declarations that exist |
| Module #86, `DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction.lean` (6 Pro, W12-L2) | `PASS` | `PASS`. All three locked exports are stored at their locked types. `NoIntPairing` is replaced by an equivalent restricted clause, which stays open. | `[lean-direct]` |
| Helper `Wave6_R9_AlgebraicCore_And_W5_Hardening.lean` (imported by #84) | `PASS` | Not assessed here; it is a dependency of #84. | `[lean-direct]` |
| Generating components of the 41-file graph | not applicable | 31 before and 31 after, with R9 omitted or included. None of the three modules stores a whole-file arrow. | `[computed]` |

The three questions of the brief have these answers.

1. **#84 non-vacuity and the count.** The premise equals an independent transcription by `rfl`. Its cover predicate is both satisfiable and refutable in the kernel, and the module stores neither a proof nor a refutation of the premise. The premise is the classical quadric presentation of the tricanonical curve, at the right numbers; that it holds for the archived curves is a paper statement, tagged `[read]` here. The count stays 31 in all four scenarios with R8 and R9 each omitted or included.
2. **#85 proved versus omitted.** `W12Marked.positive_disc_to_forms`, `W12Marked.line_height_to_divisor_forms` and `W12Marked.six_marked_receivers` do not exist, and no stored declaration has the type `TargetPositive`, `TargetLine` or `TargetSix`. Section 6 lists every proved declaration.
3. **#86 and the step from 31 to 30.** The remaining obligation is the restricted clause of section 7: no rational polynomial that keeps `x`-degree at least 2, `y`-degree at least 2 and total degree at least 3 after every integer shear is a bijection from the integer lattice onto the integers. The kernel proves this clause equivalent to `NoIntPairing`. A step to 30 also needs a Lean proof of `NoRatPairing` from `BombieriLangConjecture.Statement`, which exists only on paper at the pin.

## 1. Custody

The source archive was read as bytes and compared member by member with the working tree and with the pinned tree. Candidate digests were taken before the first compilation and again after the last one.

| Check | Result |
|---|---|
| Archive `statements_only.tar` | 346,624 bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| Members | 41 regular members, all `.lean`, and one directory entry |
| Archive against working tree | 41 of 41 byte-identical |
| Archive against pinned tree | 41 of 41 byte-identical |
| Statement sources | 314,896 bytes, 7,424 lines; inventory SHA-256 `1ebeaff7def9bf84b9a34c2c96b91c24495a208fdb82042fd36c6a631174c336` |
| Before and after snapshots | identical in every field except the recorded `HEAD` |
| `git status` on the audited paths | empty before and after |

| File | Lines | Bytes | SHA-256 | Git blob at the pin |
|---|---:|---:|---|---|
| Module #84 | 1,040 | 52,459 | `ff482a31fe9ac391b9386f4a3b5a589aa78654e6a0511e0cda36ff2ea859bd45` | `707ffe092f99d026d752ccebae3495073bbabe28` |
| Module #85 | 832 | 38,981 | `563d7cf1638dc089b32b2f9a149d793282b2fc45dbf4568ce39c3811e1edb732` | `4972da8abfc1524b5b3b26412d755e12fffb09d0` |
| Module #86 | 557 | 23,060 | `94075b7f6dc332f009cc62496ba51ae30bf976b182057f8c6daab26b4f74d4e4` | `813a750b3c562f1b51ea5c4ef985a22e36539006` |
| Wave 6 helper | 1,045 | 42,174 | `4aa466dd80324e1b4ee7c18725b4dabe8b7267cab873dace19a5aa5066c25ffb` | `8ea7f85a8f729c7dd9be024fd8795c9ec269c007` |
| `tools/lean_4341_toolkit.py` | 943 | 44,486 | `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9` | `41455dba55010d3e1eada55031b4af26b6d72a8f` |
| Author report for #84 | 63 | 8,247 | `51668a841abc45539cd8502844a7a50e927a90897bb756bc50f74e14009b0f56` | `c711f5a6c479ac5f950305620bcb44d7aedf2d67` |
| Pre-flight | 211 | 60,626 | `56781ec9f746a9663e7e9db02bb1486b42e3b8e82b70233199ab1b8947a44705` | `ae91b07065efc1ca7aae9638d9c8dee249e2c757` |
| W12-L1 prompt | 202 | 16,597 | `dabc90f74d162be4b3353250f52ccaf073e40d82737b7cde1dd89e4916ddc89d` | `bcfe36e699a9fd11368f5f335c16d5de42d02aea` |
| W12-L2 prompt | 161 | 12,464 | `b8aa48ad39c6bfa6c94ccbe559c44f6ae4a29d5d418c8d062ab30767b48041c1` | `5c2c89f17a5a07a9bbbab868a14dd1a1d9151dc4` |

The four archive files that the candidates' headlines use have these digests: `UniformBombieriLang.lean` `67d4daeeba9253703487c9841615dcdecb04a47f4baf911fb9728593e371ede4`, `UniformMordellCount.lean` `9bc7b753e1190f9dcc3cfccf39de4b6b8d20393c76bd3db34edeb5b2646d1166`, `SharpMordellConjecture.lean` `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283`, `FueterPolyaConjecture.lean` `6263827cc42b657f75d30de92c543551b585b21736f2eed80823429467f42a92`. The last two equal the digests printed in the two prompts.

[Module #84](../lean_direct/DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean) · [Module #85](../lean_direct/DirectArrow_W12_L1_SharpMordell_DiscToForms_Partial.lean) · [Module #86](../lean_direct/DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction.lean) · [Helper](../lean_direct/Wave6_R9_AlgebraicCore_And_W5_Hardening.lean) · [Author report](astra_w12_r9_unconditional_lean.md) · [Pre-flight](w12_lean_6pro_preflight_astra.md) · [W12-L1 prompt](web_ui_prompts/prompt_w12_l1_6pro_graph_collapse_1_lean.md) · [W12-L2 prompt](web_ui_prompts/prompt_w12_l2_6pro_graph_collapse_2_lean.md)

## 2. Mandated toolkit run

The pinned tree was exported to a scratch directory outside the repository and the pinned toolkit was imported from that export, so the archive modules it compiled are the archive bytes and the candidates are the pinned blobs. The toolkit file was used byte for byte. Its generated audit command carries `set_option maxHeartbeats 0`; for this run the generated command was changed in memory to `1600000`, so every Lean file in the pipeline ran under a positive finite cap of at most 1,600,000. The run took 200.355 s, from 07:05:18 to 07:08:39 local time, with a peak resident size of 6,363,430,912 bytes.

| Module | Compile exit / s | Errors / warnings | Replay exit / s | Audit exit / s | Stored declarations / theorems | Nonstandard / placeholder dependencies | Controls | Object SHA-256 | Result |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| #84 | 0 / 20.978 | 0 / 0 | 0 / 9.876 | 0 / 12.241 | 83 / 73 | 0 / 0 | 4 of 4 | `1986a4ba63b4dc8c08efe991c6b50889f7dcdb2dc54728426f62c6a967f3b7ad` | `PASS` |
| #85 | 0 / 13.120 | 0 / 0 | 0 / 8.934 | 0 / 14.909 | 86 / 81 | 0 / 0 | 1 of 1 | `1580072d2f2f1b034c57193675722720613264a961aaf7b3c82d8fa75bca57d6` | `PASS` |
| #86 | 0 / 12.348 | 0 / 0 | 0 / 9.145 | 0 / 9.547 | 75 / 68 | 0 / 0 | 1 of 1 | `6117946103c65b9669a7273e3cec568b6ea45b41b9dad1130ce00787b9300f21` | `PASS` |
| Helper | 0 / 11.554 | 0 / 0 | 0 / 9.116 | 0 / 14.434 | 124 / 112 | 0 / 0 | 4 of 4 | `0a05f52cd42649f3e750ed8ec937feb2896b1b6f57275cd55c0af16dac8a59c0` | `PASS` |

The object digest of #84 equals the digest in the author's report. Replay is `leanchecker -v` by module name. The compile log of #84 has no messages. The logs of #85, #86 and the helper contain only the output of their own `#print axioms` commands (52, 30 and 45 of them).

Source hygiene, with comments and strings stripped: the four files contain none of `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `implemented_by`, `extern`, `native_decide`, `opaque` or `csimp`. Their only options are `autoImplicit false`, `relaxedAutoImplicit false` and `maxHeartbeats` at 1,200,000 (#84), 800,000 (#85), 800,000 (#86) and 1,600,000 (helper). Module #84 uses `attribute [local instance] Algebra.TensorProduct.rightAlgebra in` twice, each scoped to one theorem. Module #85 tags one of its own theorems `@[simp]`. No file declares an instance, notation, macro or syntax.

## 3. Independent stored-declaration audit

A second audit, the auditor's own tool, which shares no code with the toolkit, loads each object and walks the kernel terms of every stored declaration: types, values, constructors, recursor rules and inductive back edges, to a fixed point. It compares the result with `Lean.collectAxioms` and with `#print axioms` for every declaration. `#print axioms` shares a stored table with `collectAxioms` for imported modules, so the walker is the independent leg. It ran at a cap of 1,600,000.

| Module | Seconds | Owned constants | Definitions / theorems | Public theorems / private theorems / auxiliary | Closure size | Axiom sets: none / `propext` / `propext, Quot.sound` / all three | Conditions |
|---|---:|---:|---:|---:|---:|---:|---:|
| #84 | 23.285 | 83 | 10 / 73 | 39 / 8 / 26 | 53,906 | 4 / 1 / 9 / 69 | 22 of 22 |
| #85 | 22.056 | 86 | 5 / 81 | 45 / 3 / 33 | 75,682 | 0 / 8 / 10 / 68 | 22 of 22 |
| #86 | 11.662 | 75 | 7 / 68 | 30 / 0 / 38 | 17,322 | 0 / 9 / 15 / 51 | 22 of 22 |
| Helper | 21.190 | 124 | 12 / 112 | 45 / 29 / 38 | 61,972 | 0 / 7 / 34 / 83 | 22 of 22 |

For all four modules the closure axioms are exactly `propext`, `Classical.choice` and `Quot.sound`. The walker, `collectAxioms` and `#print axioms` agree on every declaration: 83 of 83, 86 of 86, 75 of 75 and 124 of 124. There is no `sorryAx`, no custom axiom, no dependency on an archive lowercase `statement`, and no `opaque`, `unsafe`, `partial`, `implemented_by` or `extern` declaration.

**Positive controls.** Every imported archive placeholder registers `sorryAx` under the walker, `collectAxioms` and `#print axioms`: `BombieriLangHeights.statement`, `EffectiveMordellSharp.statement`, `UniformBombieriLang.statement` and `UniformMordellCount.statement` for #84 and the helper, `SharpMordellConjecture.statement` for #85, and `FueterPolyaConjecture.statement` for #86. None lies in a module closure.

**End-to-end control.** A deliberately defective module was built outside the repository. It uses an archive placeholder directly and indirectly, states the forbidden arrow `UniformBombieriLang.Statement → UniformMordellCount.Statement`, declares a custom axiom and contains a `sorry`. Kernel replay accepts it with exit 0, as expected, since replay does not judge axioms. The toolkit reports `FAIL`, with 5 of 5 stored declarations nonstandard and the placeholder dependency named. The independent audit fails exactly the seven expected conditions and no other.

**Archive use.** The closure of #84 reaches 15 of the 16 constants of `UniformBombieriLang`, 26 of 40 of `UniformMordellCount`, and none of `BombieriLangHeights` or `EffectiveMordellSharp`, which enter only through the helper's import list. It reaches 29 constants of the helper. Module #85 reaches 95 of 330 constants of `SharpMordellConjecture`. Module #86 reaches 73 of 76 of `FueterPolyaConjecture`.

**Whole-file arrows.** Each stored type was compared, syntactically and by definitional unfolding, with the patterns `A`, `A → B`, `A → B → C` and `A ∧ B → C` over the uppercase `Statement` of every imported archive file: 5,312 comparisons for #84, 86 for #85, 75 for #86 and 7,936 for the helper. There are no hits. The stored types that mention an archive `Statement` at all are `count_of_quadratic_cover` and the headline in #84, and `file_of_shears` and `statement_iff_shear_restricted` in #86, the last two after unfolding `TargetFile`. None in #85.

**Generated theorems in archive namespaces.** Three compiler-generated lemmas attached to archive definitions are stored by the candidates: `SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight.congr_simp` in #85, and `FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.evaluation.eq_1` and `integerEvaluation.eq_1` in #86. The helper stores `BombieriLangHeights.Arithmetic.Brody.value.eq_1`. They are the definitional unfolding and congruence lemmas that Lean generates on first use. Nothing else is declared in an archive namespace. Module #85 also stores one such lemma for a Mathlib definition, `FormalMultilinearSeries.ofScalarsSum.eq_1`.

## 4. Fresh consumers

For each candidate a driver worked inside a temporary directory outside the repository. It compiled the imported archive files from the archive bytes, compiled the unchanged pinned candidate against those objects, and compiled, replayed and audited a consumer written for this review. Every fresh archive object and every fresh candidate object is byte-identical to the object of the toolkit run. The fresh objects of `SharpMordellConjecture` and `FueterPolyaConjecture` also equal the digests recorded in the pre-flight. No consumer opens a candidate namespace. [Pre-flight digests](w12_lean_6pro_preflight_astra.md#L197-L208)

| Consumer for | Compile exit / s | Errors / warnings | Replay exit / s | Hand-written type gates (syntactic / reducible) | Definition gates (syntactic / reducible) | Absence and negative checks | `#print axioms` lines | Consumer audit |
|---|---:|---:|---:|---:|---:|---|---:|---|
| #84 | 0 / 19.885 | 0 / 0 | 0 / 6.703 | 21 (19 / 2) | 14 (11 / 3) | 6 no-stored-proof scans, 4 must-fail, 2 not-defeq | 27 | 135 constants, 20 of 22 |
| #85 | 0 / 20.987 | 0 / 0 | 0 / 7.256 | 15 (15 / 0) | 12 (6 / 6) | 3 absent names, 9 no-stored-proof scans, 4 must-fail, 4 not-defeq | 26 | 144 constants, 20 of 22 |
| #86 | 0 / 16.789 | 0 / 0 | 0 / 15.554 | 14 (14 / 0) | 18 (12 / 6) | 5 no-stored-proof scans, 3 must-fail, 5 not-defeq | 28 | 136 constants, 20 of 22 |

A type gate succeeds only if the stored type of the named constant equals a closed term elaborated afresh from text in the consumer. Nothing is unified against the constant, so no hypothesis or implicit argument can be absorbed. A definition gate does the same for a stored value. "Syntactic" means equal node by node up to binder names; for `tricanonical_budgets` it also ignores the flag that records whether a `let` in the statement is stored as a dependent or a non-dependent binder. The reducible cases are these and no others: the two controls of #84, whose stored types go through two private abbreviations; `HasQuadraticOpenCover`, written in the consumer with the raw quotient ring in place of the reducible `ChartRing`; and definitions in which Lean stored an abstracted auxiliary proof of an instance side condition (`Nat.AtLeastTwo`, `NeZero`, one `SMulCommClass`) where a fresh elaboration carries the instance inline. Those proofs are of propositions, so the difference carries no content.

The hand-written gates cover every signature that the pre-flight locked or type-checked on the two seeds: the six target specifications, `avoids_bounded_mark`, `arch_loss_lt_four`, `assemble_six`, `shears_of_collision` and `file_of_shears`. [Pre-flight receipts](w12_lean_6pro_preflight_astra.md#L186-L210)

Every `#print axioms` line in the three consumers reports a subset of the three standard axioms. The audit of the consumer objects confirms this for all of their theorems, with the six archive placeholders again registering `sorryAx` as controls. The two conditions that the consumer objects do not meet concern only two `partial` expression-comparison helpers in the consumer's own tool code.

Each consumer also re-declares every public theorem of its candidate under a new name with the stored type, which the kernel checks against the fresh archive objects: 39, 45 and 30 theorems. An informative round-trip scan prints each stored public type, parses and elaborates the printed text again, and compares: 31 of 39, 41 of 45 and 25 of 30 return syntactically. Every theorem that does not return through the round trip has a hand-written gate, so each public theorem type of the three modules is confirmed in at least one of the two ways. The round trip fails where printed text does not parse or elaborate back to the same term, for example at private names and at numerals printed without their type. The hand-written gates settle each of those cases.

## 5. Module #84: exact statement, premise, non-vacuity

### What the kernel has

```lean
theorem uniformBombieriLang_implies_uniformMordellCount_of_tricanonical :
    UniformBombieriLang.Statement → TricanonicalQuadraticEmbeddingHypothesis →
      UniformMordellCount.Statement
```

The gate for this type passes at the strictest level. A consumer theorem restates it with both archive statements replaced by their verbatim bodies: from the three conjuncts `Uniform`, `Lang` and `Count` and the premise it concludes, for every number field `F` and archived curve `C` over `F` with `2 ≤ C.genus`, that `ENat.card C.Point` is at most `(jump^[16] fun b => ack (4 * b + 21) (b + 5)) (C.genus + Module.finrank ℚ F)`. That is the archive text of `UniformMordellCount`. [Headline](../lean_direct/DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean#L979-L984) · [Archive conclusion](../../statements_only/statements_only/UniformMordellCount.lean#L62-L71) · [Archive premise](../../statements_only/statements_only/UniformBombieriLang.lean#L86-L100)

The claimed ingredients are each stored and gated.

| Ingredient | Declaration | Content |
|---|---|---|
| Prime dichotomy | `tuple_prime_dichotomy` | For a finite-type domain `A` of Krull dimension at most 1 over an algebraically closed field and a map onto the algebra generated by a tuple, the kernel is zero and the fraction field is the field generated by the tuple, or the kernel is maximal and that field is the base field. |
| Chart specialization | `chart_specialization` | The general-type property of the generic point of a chart passes to the field generated by any tuple at which every polynomial vanishing on the chart's points over `k` vanishes. |
| Closed-centre DVR equality | `dvr_eq_closed_localRing` | Every discrete valuation ring of the function field that contains the constants equals the archive `localRing` at a closed point. |
| Generic general type | `geometric_generic_generalType` | For an archived curve with `2 ≤ C.genus`, the pushout of its function field with an algebraically closed field `k` of characteristic zero is of general type over `k` in the archive sense. |
| Rational-section injection | `section_embedding` | The rational points inject into the `points` of the tagged union of the charts over the coefficient field. |
| Single-budget count | `count_of_quadratic_cover` | Under `UniformBombieriLang.Statement`, one cover of one curve gives `ENat.card C.Point ≤ ack 23 (5 * (C.genus + Module.finrank ℚ F) + 1)`. |
| Strict Ackermann bound | `ack_budget`, `ack_lt_degreeBound` | For `b ≥ 2`, `ack 23 (5 * b + 1) < ack 27 (b + 5) ≤ degreeBound b`. |
| Numbers | `tricanonical_budgets` | With `M = 5g − 6`, `q = M + 1` and `D = 6g − 6`: `q = 5g − 5`, `D + 1 − g = q`, `2g + 2 ≤ D` with equality exactly at `g = 2`, and the three margins in the budget `5 (g + d)`. |

[Dichotomy](../lean_direct/DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean#L169-L173) · [DVR equality](../lean_direct/DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean#L415-L418) · [Section embedding](../lean_direct/DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean#L724-L730) · [Count](../lean_direct/DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean#L944-L947) · [Ackermann bound](../lean_direct/DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean#L41-L52) · [Numbers](../lean_direct/DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean#L58-L66)

### The premise

`TricanonicalQuadraticEmbeddingHypothesis` says: for every number field `F` and every archived smooth curve `C` over `F` with `g = C.genus ≥ 2` there are `5g − 5` sets `T i` of polynomials of total degree at most 2 in `5g − 6` variables over `F`, and open immersions `Spec (F[x] / (T i)) ⟶ C.X` over `Spec F`, whose images cover `C.X`. [Cover predicate and premise](../lean_direct/DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean#L914-L926)

| Question | Finding | Evidence |
|---|---|---|
| Is the premise what it appears to be? | It equals the auditor's transcription, written with raw Mathlib constants and the fully qualified archive curve, by `rfl`. | `[lean-direct]` consumer |
| Is the cover predicate trivially true? | No. It is refuted for the affine parabola `y = x²` over ℚ with zero coordinates. | `[lean-direct]`, gated control |
| Is it trivially false? | No. It holds for the same parabola with two coordinates. | `[lean-direct]`, gated control |
| Does the module prove or refute the premise? | Neither. No stored declaration of #84 has the premise, its negation, the unconditional arrow or either archive statement as its type. The helper has no unconditional arrow either. | `[lean-direct]`, scans over 83 and 124 declarations |
| Does the premise carry arithmetic content? | No. The predicate is stated for an arbitrary morphism `X ⟶ Spec F`. It mentions no rational point, height or bound. | `[lean-direct]`, definition gate |
| How is the premise used? | Pointwise. The count for a curve needs a cover of that curve only. | `[lean-direct]`, `count_of_quadratic_cover` |
| Is the premise true for the archived curves? | Classical on paper. The archive `genus` is the dimension of the space of differentials regular at every point, the usual genus. For `g ≥ 2` the tricanonical system has degree `6g − 6 ≥ 2g + 2` and dimension `5g − 5`, the image in projective space of dimension `5g − 6` is cut out by quadrics, and its `5g − 5` standard affine charts give the cover over the field of definition. No Lean proof exists at the pin. | `[read]`, `[derived]` |
| Does the kernel exhibit an archived curve of genus at least 2? | No. The two controls use an affine curve, which is not an archived `SmoothCurve`. They test the predicate, not the premise. Both the premise and the archive conclusion quantify over such curves, so this limits what the kernel shows about either, and is not a defect of the reduction. | `[read]` |

The consumer's negative gates behave as they should: supplying the headline where the unconditional arrow is expected fails, discharging the premise by `trivial` fails, and offering the parabola control as a proof of the premise fails.

### Verdict for #84

Mechanical `PASS`. Specification `PASS` as a conditional reduction: the claimed headline is exactly what is stored, the premise is a genuine geometric statement with no arithmetic content, and the module claims no more. R9 remains a derived arrow without a kernel proof. The author's report says so in its opening sentence, and its figures were reproduced: 83 stored declarations, 73 theorems, 53,906 reachable constants, the object digest, and the unchanged count. One difference in method: the author's audit and consumer commands ran at a cap of 8,000,000, while every command here ran at 1,600,000 or less and passed. [Author's opening sentence](astra_w12_r9_unconditional_lean.md#L3) · [Author's count and figures](astra_w12_r9_unconditional_lean.md#L30-L42)

## 6. Module #85: what is proved and what is omitted

### The three locked exports

The prompt locks three fresh-consumer gates. All three fail, because the named theorems do not exist. The module's own header says the same.

| Locked gate | Result |
|---|---|
| `example : W12Marked.TargetPositive := W12Marked.positive_disc_to_forms` | fails; the constant is absent |
| `example : W12Marked.TargetLine := W12Marked.line_height_to_divisor_forms` | fails; the constant is absent |
| `example : W12Marked.TargetSix := W12Marked.six_marked_receivers` | fails; the constant is absent |

The absence is not a naming matter. No constant with one of those last name components is stored by the module, and none of its 86 stored declarations has a type definitionally equal to `TargetPositive`, `TargetLine`, `TargetSix`, `TargetLine → TargetSix` or `TargetPositive → TargetSix`, or to the archive leaves `DivisorForms`, `DivisorAckermannBounds` or `CanonicalAckermannBounds`. [Locked gates](web_ui_prompts/prompt_w12_l1_6pro_graph_collapse_1_lean.md#L9-L11) · [Module header](../lean_direct/DirectArrow_W12_L1_SharpMordell_DiscToForms_Partial.lean#L1-L29)

### The three target specifications are intact

The three abbreviations are retained byte for byte from the seed, whose fence has the recorded SHA-256 `5015d0a73fdfc63e0f1adbf6923501be7b4fddb24b5e6ca681cb0d5ec5e9f76e`; all 17 blocks of the seed occur unchanged in the module. Each abbreviation equals an independent transcription by `rfl`, and each stored value matches a fresh elaboration of the locked text. Their relation to the archive is as follows. [Targets](../lean_direct/DirectArrow_W12_L1_SharpMordell_DiscToForms_Partial.lean#L47-L67)

| Target | Relation to the archive | Evidence |
|---|---|---|
| `TargetSix` | Its two hypothesis families are literal projections of the archive leaf `HeightAckermannBounds`, lines 668 and 671. Its four outputs are literal sub-conjuncts of the archive statement: the pole family of line 671, `CanonicalAckermannBounds` at 674, `DivisorAckermannBounds` at 677 to 678 and `DivisorForms` at 593 to 594. | `[lean-direct]` consumer |
| `TargetPositive` | Its three outputs are the archive leaves at lines 671, 674 and 678, at the archive budget `ack 19 (s + 5) + 4 * s`. | `[lean-direct]` consumer |
| `TargetLine` | Its output is stronger than the archive leaf at line 677: budget `ack 16 (s + 5)` where the archive prints `ack 16 (s + 5) + 4 * s`. The consumer proves that it implies the form at the archive budget. | `[lean-direct]` consumer |

A control target that starts the line statement at three marks is not definitionally equal to `TargetLine`, and neither is the form at the archive budget. [Archive leaves](../../statements_only/statements_only/SharpMordellConjecture.lean#L667-L678) · [Archive `DivisorForms`](../../statements_only/statements_only/SharpMordellConjecture.lean#L592-L594)

### Proved declarations

The module stores 86 declarations: 5 definitions, 44 named public theorems, 1 generated congruence lemma, 3 private theorems and 33 auxiliary theorems. All depend only on the three standard axioms.

| Group | Declarations | Bearing on the archive |
|---|---|---|
| Target-level, from the seed | `assemble_six : TargetPositive → TargetLine → TargetSix` | Conditional on both open targets. By the proof text, the pole family and lines 674, 678 and 594 come from `TargetPositive`, and lines 677 and 593 come from `TargetLine`. |
| Seed lemmas with archive types | `reindex_divisor_disc`, `diameter_at_glb`, `ack_le_nested` | `IsDivisorDisc` is invariant under permuting marks. Under the archive leaf `Least`, for a pair given by a polynomial that splits over `E`, `diffHeight α / finrank ℚ E ≤ discHeight`. `ack m (s + 5) ≤ nestedBound r s` for `m ≤ 21`. |
| Seed lemmas over Mathlib only | `avoids_bounded_mark`, `arch_loss_lt_four` | A bounded mark is avoided on the disc of radius 1/16. `log (256 / π) / 2 < 4`. |
| Seed private lemmas | `jump_ge`, `iterated_jump_ge`, `forms_mono` | The archive `jump` and its iterates dominate their argument. `DivisorFormsAt` is monotone in its additive budget. |
| New: coefficient extension | `coefficientEmbedding`, `coefficientEmbedding_apply`, `coefficientBaseChange`, `coefficientBaseChange_injective`, `coefficientBaseChange_range` | The base change `E ⊗[F] A → E⸨X⸩` is injective with range the archive `extend A E`. |
| New: same points | `exists_samePoints`, `exists_unique_samePoints`, `samePoints_unique`, `samePoints_injective` | Every family of marks on `A` has exactly one family on `extend A E` in the archive relation `SamePoints`, and injectivity is preserved. |
| New: forgetting marks | `divisor_disc_is_disc`, `marked_disc_is_disc`, `divisor_height_is_height`, `divisor_disc_two_witnesses` | `IsDivisorDisc` and `IsMarkedDisc` imply `IsDisc`. `DivisorHeightLe` implies `HeightLe`. A divisor disc of positive genus has witnesses of pole orders `2g` and `2g + 1`. |
| New: forms | `pluriform_is_polarForm`, `polarForm_no_marks_iff` | A pluriform is a polar form. With no marks the two notions agree. |
| New: transport | `divisor_disc_transport`, `divisor_disc_transport_rpow`, `laurent_map_order`, `laurent_map_leadingCoeff` | A divisor disc moves along a field map that preserves the unit ball, or scales the absolute value by a positive power. |
| New: difference height | `diffHeight_affine`, `diffHeight_reindex` | The archive `diffHeight` is invariant under affine maps and under permutation. |
| New: complex analysis over Mathlib only | `bounded_coefficients_summable`, `bounded_coefficients_tail`, `bounded_coefficients_analytic`, `normalized_series_tail`, `normalized_laurent_analytic_tail`, `normalized_tail_le_one_seventh`, `normalized_ratio_le_one_twenty_fourth`, `ratio_of_consecutive_pole_values`, `cauchy_derivative_error`, `injective_on_inner_disc` | Bounded-coefficient series are analytic on the unit disc with tail at most `‖z‖ / (1 − ‖z‖)`. The ratio of two consecutive pole values is within 1/24 of `z` on radius 1/8. A map within 1/24 of the identity there is injective on radius 1/16. |
| New: other lemmas over Mathlib only | `nonarchimedean_avoids_bounded_mark`, `line_chart_injective`, `line_chart_avoids_marks`, `exists_maximal_difference`, `global_scalar_log_cancellation` | The nonarchimedean mark exclusion, the chart `z ↦ a + l / z`, a maximal pairwise difference, and the product formula in logarithmic form. |
| New: witnesses | `marked_exclusion_nontrivial`, `marked_exclusion_counterexample_without_tail`, `irreducible_X_sq_add_one_rat`, `nonsplit_cubic_polynomial_certificate` | The exclusion lemma has an instance and fails without its tail hypothesis. `X (X² + 1)` splits over a quadratic field and not over ℚ. |

Of the 44 named public theorems, 18 mention an archive constant directly in their type, 25 are stated over Mathlib and the module's own two definitions, and one is `assemble_six`. The seed supplied 6 of the 44; the other 38 are new.

### Omitted

The module's header names the two open implications, and the audit agrees with that description of what is missing.

1. **Positive genus.** `PairHeightAt` must imply `PoleHeightAt`, `CanonicalHeightWith` and `DivisorFormsAt` at the locked budget. Missing are the scheme expansion and reduced vanishing ideal with the residue-degree identity, and the comparison of the scheme and ring masses and logarithmic derivatives on a common field with local degrees and finite support. The proved `SamePoints` results construct the extended marks and supply no estimate.
2. **Line.** From `P.C.genus = 0` one needs a coordinate and a reduced monic polynomial satisfying `P.IsPolynomial`, and then the `CanonicalLe` family must meet the diameter bound, including the proof that the two-mark family is empty. The polynomial certificate does not prove that bridge.

Among the 81 stored theorems, only two have a type that mentions `PairHeightAt`, `PoleHeightAt`, `LineHeightWith`, `CanonicalHeightWith` or `DivisorFormsAt`: `assemble_six`, through the three target abbreviations, and the private `forms_mono`. None of the six marked receivers is therefore derived, even from the two leaf families.

### Verdict for #85

Mechanical `PASS`: the file compiles, replays and audits cleanly as it stands. Specification `QUALIFY`: 0 of 3 locked exports, by the module's own accurate label. The 44 named theorems are sound building blocks and carry `[lean-direct]` individually. They are not a proof of any locked target, and the module is not a whole-file arrow. The module is not vacuous or tautological: its witnesses are gated, and the one conditional theorem takes exactly the two locked targets as premises.

## 7. Module #86: locked exports and the remaining obligation

### The three locked exports

| Locked gate, verbatim from the prompt | Result |
|---|---|
| `example : W12Signed.TargetCollision := W12Signed.collision_of_low_degree` | compiles; type gate syntactic |
| `example : W12Signed.TargetShears := W12Signed.all_shears_of_bijOn` | compiles; type gate syntactic |
| `example : W12Signed.TargetFile := W12Signed.statement_iff_shear_restricted` | compiles; type gate syntactic |

The seed fence has the recorded SHA-256 `c393095c4f11f481f9af5f23ab18d504a73e91d70a9ac45ca1c1c89537d65b4c`, and all 16 of its blocks, including `shear` and the three abbreviations, occur unchanged in the module. Each abbreviation equals an independent transcription by `rfl`. The transcription of `TargetFile` unfolds the archive statement to its leaves, so the equivalence is checked against the literal archive text. [Locked gates](web_ui_prompts/prompt_w12_l2_6pro_graph_collapse_2_lean.md#L9-L11) · [Targets](../lean_direct/DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction.lean#L32-L52) · [Exports](../lean_direct/DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction.lean#L267-L295) · [Archive leaves](../../statements_only/statements_only/FueterPolyaConjecture.lean#L15-L27) · [Archive statement](../../statements_only/statements_only/FueterPolyaConjecture.lean#L267-L280)

Write `f_t(x, y) = f(x + t y, y)` for the integer shear, and call `f` *thresholded* when `deg_x ≥ 2`, `deg_y ≥ 2` and total degree `≥ 3`.

| Export | Content |
|---|---|
| `collision_of_low_degree` | A rational polynomial with `deg_x ≤ 1`, or `deg_y ≤ 1`, or total degree `≤ 2`, takes the same value at two distinct integer points. |
| `all_shears_of_bijOn` | If `f` is a bijection from the integer lattice onto the integers, then `f_t` is thresholded for every integer `t`. |
| `statement_iff_shear_restricted` | `FueterPolyaConjecture.Statement` holds if and only if the same file holds with `NoIntPairing` replaced by: no `f` whose every `f_t` is thresholded is such a bijection. `PairingUnique`, `NotOntoNat` and `RationalCase` are unchanged. |

### No hidden vacuity or tautology

| Question | Finding | Evidence |
|---|---|---|
| Is `TargetFile` an identity in disguise? | No. It is not definitionally equal to `Statement ↔ Statement`, and `Iff.rfl` does not prove it. | `[lean-direct]` consumer |
| Is the restricted class empty, which would make the restricted clause trivially true? | No. The module's quartic `foldedPairing` is thresholded after every integer shear. It is injective on the integer lattice and misses −1. | `[lean-direct]` consumer |
| What do the thresholds exclude? | Only polynomials that are not injective. Injectivity on the integer lattice alone implies the thresholds after every integer shear. | `[lean-direct]` consumer |
| Does the shear matter? | Yes. The cubic `(x − y)³ + y` is thresholded on the original axes, and after the shear `t = 1` it is `x³ + y`, with `deg_y = 1`. A file target that checks the original axes only is a different proposition; it is also true, by the collision theorem at `t = 0`. | `[lean-direct]` consumer and module |
| Is `TargetShears` vacuous? | Its premise is a bijection, which the conjecture says never exists. That is inherent in a reduction lemma for a non-existence statement. The consumer's form from injectivity alone has satisfiable premises. | `[lean-direct]` consumer |
| Is the low-degree hypothesis of the collision theorem satisfiable and necessary? | Yes. The module exhibits a nonzero polynomial with `deg_x ≤ 1` and an explicit collision, and an injective quartic, for which the conclusion fails without the hypothesis. | `[lean-direct]`, gated |

### The exact remaining obligation

**Restricted clause.** For every `f` in `ℚ[x, y]` such that, for every integer `t`, the polynomial `f(x + t y, y)` has degree at least 2 in `x`, degree at least 2 in `y` and total degree at least 3: the map `(a, b) ↦ f(a, b)` is not a bijection from `ℤ × ℤ` onto `ℤ`.

The consumer proves three statements about it in the kernel.

1. `NoIntPairing` holds if and only if the restricted clause holds.
2. The restricted clause is equivalent to: every `f` that is injective on `ℤ × ℤ` misses an integer or takes a value that is not an integer.
3. `FueterPolyaConjecture.Statement` follows from `PairingUnique ∧ NotOntoNat`, the restricted clause, `NoRatPairing` and `RatInjective (24 + 2 * termsConst)`, and conversely implies all four.

So #86 removes the cases below the thresholds and nothing else. What remains is the full signed pairing problem for injective polynomials. On paper the `x`-degree and the total degree do not change under the shear, so the premise reads: `deg_x f ≥ 2`, total degree at least 3, and `deg_y f(x + t y, y) ≥ 2` for every integer `t`. That simplification is `[derived]` and has no Lean proof here.

### From 31 to 30

`FueterPolyaConjecture` is one of the 31 generating components. It leaves that list when a whole-file rule with premises `PolynomialValues`, `EffectiveSubspace` and `BombieriLangConjecture` is proved in Lean. Statement 3 above reduces that rule to four leaf groups.

| Leaf group | Status at the pin |
|---|---|
| `PairingUnique ∧ NotOntoNat` | Pinned Lean theorem from `PolynomialValues.Statement`. Not recompiled in this audit. |
| `RatInjective (24 + 2 * termsConst)` | Pinned Lean theorem from `FueterPolyaExplicit.Statement`, which follows from `EffectiveSubspace.Statement` by Module #78, certified in Gate-B #24. Not recompiled in this audit. |
| `NoRatPairing` | Paper deduction from `BombieriLangConjecture.Statement`. No pinned module mentions `NoRatPairing`. A Lean proof is owed. |
| Restricted clause | Open. It must be proved outright or from the three premises. |

Two obligations therefore remain after #86: the restricted clause, which is open mathematics, and the formalization of the paper deduction of `NoRatPairing`. The assembly of the four groups is already kernel-checked in the consumer. [Two integer leaves](../lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean#L1004-L1007) · [Power-sum leaf](../lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean#L1228-L1231) · [Module #78](../lean_direct/DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean#L1913-L1914) · [Gate-B #24](../wave-11/gateb_lean_audit_w11_m77_m79_fable.md#L10) · [Pre-flight on the rational leaf](w12_lean_6pro_preflight_astra.md#L49)

### Verdict for #86

Mechanical `PASS`. Specification `PASS`: all three locked signatures are met exactly against the unmodified archive file, with no weakened hypothesis and no added one. The module closes no archive leaf, and it claims none.

## 8. Generating components

Vertices are the 41 archive files. Unary arrows give the condensation, and a rule with several premises fires once all are reached. For each scenario the closure from the generators covers 41 of 41, every generator is irredundant, and no generator is derivable from all other files together.

| Scenario | Unary components | Generating components |
|---|---:|---:|
| Recorded graph: R1 to R10, E08-Joint, E09-Joint | 40 | 31 |
| Recorded graph with R9 omitted | 40 | 31 |
| Recorded graph with R8 omitted | 41 | 31 |
| Kernel-proved whole-file arrows only, R8 and R9 omitted | 41 | 31 |
| Recorded graph plus the hypothetical three-premise rule for `FueterPolyaConjecture` | 40 | 30 |
| The same with R9 omitted | 40 | 30 |

R9 does not change the count because R5 already reaches `UniformMordellCount` from `UniformMordellCountSharp`, and nothing reaches `UniformBombieriLang`, which is a generator either way. The author's statement, 31 with R9 omitted and 31 with R9 included, is confirmed. The hypothetical rule removes exactly the generator `FueterPolyaConjecture`. Modules #84, #85 and #86 add no whole-file arrow, so the graph at the pin is unchanged: 31 before and 31 after. A complete W12-L1 would not change it either, since its six receivers are leaves inside the single file `SharpMordellConjecture`. [R5](../lean_direct/DirectArrow_Szpiro_UnifMordell.lean#L244)

A textual census of the 86 pinned modules for statements of the form `A.Statement → B.Statement`, with one or two premises, finds no pair outside the recorded list. This census is `[read]`. The kernel-level arrow scan of this audit covers the four modules compiled here.

## 9. Observations

| # | Module | Observation | Effect |
|---|---|---|---|
| O1 | #84 | The file name begins `DirectArrow_` and the author report's file name contains `unconditional`, while the result is conditional. The theorem name ends `_of_tricanonical`, and the report's opening sentence states that unconditional R9 remains open. | None on the verdict. Index rows should record the premise. |
| O2 | #84 | The premise's non-vacuity for archived curves rests on a classical paper theorem. The kernel controls use an affine curve. | Recorded in section 5. |
| O3 | #84 | The author's audit and consumer commands ran at a heartbeat cap of 8,000,000. | All checks here passed at 1,600,000 or less. |
| O4 | #85 | The header reports 75,489 transitive dependencies. The independent walker, which also follows constructors and recursor rules, visits 75,682. The header's figure was not reproduced. For #84 and #86 the walker's sizes equal the authors' figures, 53,906 and 17,322. | None. |
| O5 | #85, #86 | Both headers cite the authors' own consumer modules, which are not in the repository. The statement in the header of #85 that the three export checks fail was reproduced here. | None. |
| O6 | #85 | `TargetLine` asks for the budget `ack 16 (s + 5)`, smaller than the archive leaf at line 677. The prompt intends this and calls it zero additive loss. `assemble_six` weakens it at once, so the assembly would hold with the archive budget. | A complete L1 could use the weaker line target without loss for the six receivers. |
| O7 | #85 | The two witness theorems carry descriptive names, not the names `exists_nontrivial_satisfier` and `exists_counterexample_without_key_hyp` of the prompt's witness rule. The module adds no predicate or structure of its own, so the rule is not triggered. | None. |
| O8 | #85, #86 | The repository file names differ from the module names in the headers, `Wave12_Marked_Disc_To_Forms` and `Wave12_Signed_Pairing_Shear_Reduction`. The contents were audited as stored. | None. |
| O9 | #85, #86, helper | Generated lemmas are stored inside archive namespaces (section 3). | Benign. |
| O10 | Toolkit | The generated audit command uses `maxHeartbeats 0`. This run replaced it in memory by 1,600,000. | The toolkit file is unchanged. A finite default in the tool would remove the need. |

## 10. Scope, limits and repository state

- Compiled, replayed and audited here: Modules #84, #85, #86 and the Wave 6 helper, with the six archive files they import. The pinned theorems cited in section 7 for the other Fueter–Pólya leaves were read and not recompiled.
- The truth of `TricanonicalQuadraticEmbeddingHypothesis`, of `TargetPositive` and `TargetLine`, and of the restricted clause is not decided by this audit.
- The consumer theorems of sections 5 to 7 are kernel-checked in the consumer objects described in section 4. Those consumers and the audit tools live outside the repository and are not part of it.
- This audit created exactly two repository files: this report and one wiki inbox entry. It edited no tracked file and ran no `git commit`, no `git push` and no `rm`. Temporary build directories were Python `tempfile.TemporaryDirectory` objects in a scratch area outside the repository.
- `HEAD` moved during the audit from the pin to `b10e530b2a3ca5e3eff6e423b527641cc8157d9e`, one commit by another agent that adds Module #87, its report and a wiki entry. It changes none of the audited paths. Every mechanical step above read the pinned tree.

| Tool or generated source | SHA-256 |
|---|---|
| Custody script | `d18a1bf94eb88c9e212ea543ff8cc2ad7c56a4c5772bb55bd4b98a730c058eee` |
| Toolkit driver | `0937b63b7f6291b71433cf36b46c7704574905a91482e511da8c21b40925d316` |
| Independent audit, Lean template | `3b35bbf07d61f8d0c4339dafc80578793deacd6ad97752b9e4158748b33e3685` |
| Independent audit, driver | `fdee1cda61fc8f2baebb0971dad985839e8aea707e24a23655e6c19f6c6d5fae` |
| Consumer driver | `48cef512540883752c377a2f77dd23f863fac0fb522cc7f2d6760857c12ed8e9` |
| Consumer tool prelude | `21c80525e8c223d027d39a322c1579f730f7aa48230ab3d7719f8edec2b75344` |
| Generated consumer for #84, 742 lines | `7b355a9e1cc3ccbe324e83d1097b610d55ec25245233c15089c33555761b1880` |
| Generated consumer for #85, 752 lines | `78885e07d11c82bce8980730fa09786e52ec68cf5d407aaa59815573648b9e7a` |
| Generated consumer for #86, 774 lines | `d453679374ca37441f21ce3cff9e27828e7f69e1c605031222dec1cc603a96b5` |
| Consumer object for #84 | `12b430cf7e79d5023d91e2cc5d2fd025f24ae4fa918e37f144fe59cc0a0989cf` |
| Consumer object for #85 | `a7cf08fc916bc8c45f3d78385ea4a0dbffe99f243387cf41e8650c35712f0f73` |
| Consumer object for #86 | `633e51e10f43922ef182a809d963417db20c836d57cc00314eb3fc7767129954` |
| Defective control module | `1a7e961497f0b6d52ffb2bffb29819cf214f6bb30b23df415025298a17bb822c` |
| Hygiene script | `ed05fa0bf1d17d66dce0c21f2fae8c9d33cdfeeb28a7f0523b26abe4b40eafb1` |
| Seed-retention script | `ffb74aa8fe663899f17d50fa1596ac2769047b2b245df55e66f7975d59042a9b` |
| Component script | `eaabb7e474ef600aad3187df03ddf8a310e8af96681d54eec60c314c4230e888` |
