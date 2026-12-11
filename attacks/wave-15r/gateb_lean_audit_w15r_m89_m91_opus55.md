# Gate-B Lean 4.34.1 Audit #30 · Modules #89 and #90 pass · the W15R-6P3 return fails verbatim compilation and is not promoted

**Auditor:** Opus 5.5 (max), an independent cross-family Gate-B Lean 4.34.1 and specification auditor. Astra (GPT family) wrote Modules #89 and #90. GPT-6 Pro wrote the W15R-6P3 return, which was proposed as Module #91. **Pin:** `254e8ffffabdce2014ef35a21c2c9045d2f505b8`. **Date:** 2026-12-11 (Asia/Bangkok). **Scope:** Step A compiles the W15R-6P3 return verbatim. Step B applies the full Gate-B protocol to #89 and #90 and audits their specifications. W15R-6P3 does not reach Step B because Step A fails.

## Verdicts

| Item | Gate-B mechanical | Specification | Tag |
|---|---|---|---|
| #89 [DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean) | `PASS` | `PASS` for the 31 public theorems as stated. `QUALIFY` against "4of5" in the file name. Three clauses follow from archive premises alone. `NoRatPairing` follows only from the unproved module hypothesis `BoundedPencilSections`. `NoIntPairing` is shown equivalent to a residual exclusion that remains open. | `[lean-direct]` |
| #90 [DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean) | `PASS` | `PASS` for the five exports in the brief: a literal genus-zero `SmoothCurve F`, the attained disc height `log c`, rational abc for every ε from Sharp Mordell, the strict constant comparison, and Pairs 1 and 6 on every split of the explicit line. `QUALIFY` against "To_AbcRationals" in the file name. The literal `SharpMordellConjecture.Statement → AbcInequalityRationals.Statement` is not proved. Arbitrary genus-zero curves require the unproved `RationalGenusZeroTheorem`. | `[lean-direct]` |
| W15R-6P3 return, proposed as #91 | **`VERBATIM_COMPILE_FAIL`**: 12 errors, the first at return line 248. Not promoted. Replay and axiom audit are impossible without an object. | `FAIL` against the prompt: 0 of 4 export gates, $D-P=-1$, and 0 of 2 Weil comparisons. Rival 2 is undecided. Rival 1 is cut only for readouts that factor through the valuation profile or through `fValue`. The return calls itself a partial, uncompiled candidate, and that description is accurate. | none |
| Generating components of the 41-file graph | not applicable | 31 at the pin. Either proposed whole-file rule would give 30, but neither rule is proved. | `[computed]` |

These are the answers to the brief's questions.

1. **The 15/15 verbatim streak does not hold.** The return was compiled byte for byte against fresh archive objects. Lean exited `1` with 12 errors and 3 warnings. The first compiler error begins `response.lean:248:41: error: Application type mismatch: The argument`. It continues on further lines, which [section 3](#3-step-a-verbatim-compilation-of-the-w15r-6p3-return) gives exactly: `hc` has type `c ∈ O` of sort `Prop` but is expected to have type `K` of sort `Type` in the application `ValuationSubring.mul_mem O hc`. On the brief's count the streak stops at 14 of 15. This audit did not re-verify the 14 earlier returns. No file was promoted, and `attacks/lean_direct/Wave15R_6P3_UnifiedAdelicValuation_And_EllipticBenchmark.lean` was not created. [Section 3](#3-step-a-verbatim-compilation-of-the-w15r-6p3-return)
2. **#89.**
   - `PairingUnique`, `NotOntoNat` and the quantified `RatInjective` clause follow from `PolynomialValues.Statement` and `EffectiveSubspace.Statement` alone.
   - `NoRatPairing` follows from `BombieriLangConjecture.Statement` and the module hypothesis `BoundedPencilSections`. No stored declaration proves or inhabits that hypothesis.
   - `NoIntPairing ↔ PolynomialShearRestricted` holds for every polynomial shear in ℤ[Y]. It excludes $(X-Y^2)^2+Y$, which passes every linear shear.

   The fresh consumer restates each of these at the auditor's types. [Section 8](#8-module-89)
3. **#90.**
   - `curve F` is a literal `SharpMordellConjecture.Arithmetic.SmoothCurve F` of genus `0` with a rational point.
   - On every primitive triple, `discHeight ℚ (triplePair a c) = Real.log c`, and the infimum is attained.
   - Sharp Mordell gives `∃ K > 0, NaturalInequalityAt ε K` for every `ε > 0`.
   - $\mathrm{tower}(3,12n+90)<\exp(\mathrm{ack}(16,s+5))$ for $s\ge\max(3,n)$.
   - Pairs 1 and 6 hold on every split of every pair whose curve is the explicit line.

   The literal archive arrow is not proved. The consumer checks that the stored theorem does not typecheck against it. [Section 9](#9-module-90)
4. **W15R-6P3 content, read from a repaired diagnostic copy that is never promoted.** The five repairs are syntactic. In the diagnostic copy every declared lemma compiles, replays and uses only the three standard axioms. The return still recovers none of the four receivers, and its own primitive count is $D-P=0-1=-1$. It constructs no archive `SmoothCurve`, `Pair` or `PointedFamily` for $y^2=x^3-2x$, so neither Weil comparison is tested at the archive types. Its two sign theorems are correct, and they are as restricted as the return says. [Section 10](#10-w15r-6p3-specification-reading)
5. **Corpus: 90 of 90 at the pin, with qualifications.** #89 and #90 pass here, and the 88 rows of the Gate-B ledger match their pinned blobs. Eight `maxHeartbeats` commands in seven earlier modules still exceed `1600000`, and the specification qualifications of the individual audits stand. A module added after the pin has no independent Gate-B audit yet, so the current tree stands at 90 of 91. [Section 12](#12-corpus-90-of-90) · [Section 14](#14-receipts-timings-and-repository-state)

## 1. Scope, method and reuse

[computed] This audit produced every figure for #89, #90 and the W15R-6P3 return. It used the pinned blobs on Lean `4.34.1` (`5045d0056413266e57c625dcd7c365b10e377c52`) with Mathlib `v4.34.1` (`d13f23b723b8a846827a245b89c10fc7d3f11612`). The `lean` binary has SHA-256 `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554` and `leanchecker` has `cfde41cb11dde58c84e9c60c551fd104bb2fc1104ad44dca932a923120272a35`. The audit has these layers:

- six custody snapshots: before the first run, after the Lean runs, before writing, and three before publication;
- the verbatim compilation of the return, twice by independent routes;
- the mandated toolkit run over #89, #90 and their six helper modules;
- an independent walker over every stored declaration;
- a source scan of all 90 pinned modules;
- fresh importing consumers with literal-type gates and negative controls;
- a deliberately defective control module;
- the generating-component computation;
- a reading of the two author reports, the W15R-6P3 prompt, the preflight and the return.

**What was reused.** The hygiene scanner, the two toolkit drivers, the walker's driver and the component computation are the Audit #29 scripts, byte for byte. Three Audit #29 files were changed for this audit:

- The walker's Lean template now sets `maxRecDepth 12000`. Its arrow scan catches runtime exceptions such as recursion depth and heartbeats, and records the comparison as undecided instead of stopping the audit.
- The consumer prelude's `#no_stored_proof` also catches runtime exceptions and fails on an undecided comparison. Its round-trip scan catches them too.
- The consumer driver gained the configurations for #89 and #90.

All digests are in [section 14](#14-receipts-timings-and-repository-state). The toolkit is the pinned blob. As in Audits #27 to #29, only the heartbeat cap of its generated audit command was changed in memory, from `0` to `1600000`. No figure of an earlier audit is used for #89 or #90. The six helper modules were compiled again here, and their objects equal those recorded by Audits #23, #24, #26, #28 and #29.

**Files.** All working files, objects and logs were written outside the repository. This audit created exactly two repository files, this report and its wiki inbox entry. No tracked file was edited. That includes the two read-only module sources, the archive directory and the web-UI outputs. No `git commit`, `git push` or shell `rm` was run.

## 2. Custody

[computed] The source TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` (`346,624` B). It has `41` regular members, all `.lean`, and one directory entry. It was read in memory and never extracted into the repository. All `41/41` files in [statements_only/](../../statements_only/statements_only/) (`7,424` lines, `314,896` B) are byte-identical to their TAR members and to their Git blobs at the pin. This held in all six custody snapshots. The SHA-256 of the sorted inventory (one `name<TAB>sha256` line per file) is `1ebeaff7def9bf84b9a34c2c96b91c24495a208fdb82042fd36c6a631174c336`.

| Object | Lines / bytes | Git blob | SHA-256 |
|---|---:|---|---|
| Module #89 source | `537` / `26,930` | `f91e825c4e47bdd0802a4497b38e333cd46b02d3` | `191b6da74422f7bdddfc277c8b59e6c597effea418a3a2e78bd9edfbf4c41c3d` |
| Module #90 source | `4,497` / `225,528` | `319b0acd8bde45778a6bedf0c909b1123e98142e` | `5d65d9e775e06e427dc51c8f6609190211e854d0d0603864851fce6b3ac01dc9` |
| W15R-6P3 return, untracked and bound by digest | `625` / `29,463` | not in the pin tree | `d573ea8a32a048b5f2e46d0d9737703e1f605c35025ccec736d3186f57a202f3` |
| Prompt [prompt_w15r_6p3_6pro_lane_a_unified_adelic_pseudonorm_lean.md](web_ui_prompts/prompt_w15r_6p3_6pro_lane_a_unified_adelic_pseudonorm_lean.md) | `260` / `22,179` | `09de21e0d7227406f108e04baf69c3f7b2cbb535` | `d1cea47ae092ffe06cb55ca4b57377b00bdb39f914931c25354770d57a1e789f` |
| Preflight [w15r_6pro_preflight_astra.md](w15r_6pro_preflight_astra.md) | `146` / `13,068` | `842a0ac08d160561c61b3ed2e2f8a398b0ce1dba` | `aeb9a88e4c665b4744485684a730e434e461e543ceced3e0929b1a6ba11f5ca7` |
| Author report for #89, [astra_w12_fueterpolya_4of5_lean.md](../wave-12/astra_w12_fueterpolya_4of5_lean.md) | `40` / `7,670` | `256c12789a9b195bdf93d118f38cce8612cf429c` | `9cef9c8a4c4008efa3c1f045364c627bc9e2bc93a621eeb190e6a07b7493528e` |
| Author report for #90, [astra_w12_p1_sharp_mordell_to_abc_lean.md](../wave-12/astra_w12_p1_sharp_mordell_to_abc_lean.md) | `58` / `9,814` | `a0dbad8db1b9d9bdfbfa51a92f01e704edf56496` | `95e98228dc8a45e36f2d401d7dda336094b050aad3aad1b4cc1d9b2e2ee43e73` |
| Helper #74 `DirectArrow_W10_ClassGroups_PolynomialValues_Collapse` | `1,056` / `48,901` | `39a04519958c15395a55d756211411e77d33b805` | `42610a9f2a642f597e79625ceb3fe03ce8858872dee52ac43104def006700b40` |
| Helper #78 `DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit` | `2,025` / `91,793` | `e4860b77efce8feb016bc4602b5958227972e284` | `ef17c856da1d1fe8fbf499bb4c32f1873aea2df85557fdd44ee5b6aaf2215b90` |
| Helper #86 `DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction` | `557` / `23,060` | `813a750b3c562f1b51ea5c4ef985a22e36539006` | `94075b7f6dc332f009cc62496ba51ae30bf976b182057f8c6daab26b4f74d4e4` |
| Helper #82 `Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc` | `597` / `30,697` | `8a03325a38524e29afd46f14e537ff39810bcdaf` | `cc734664a3c71cc9d023fadbc5eec3b528a1229358364d47a97690116175cc70` |
| Helper #87 `DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional` | `3,172` / `168,387` | `85010e52de280304055a2017f5d98ca2f43dc832` | `dc7343c7107624576ee3c0f2e4d992fa6e808875ba377618fec0ad3dd798fcc0` |
| Helper #88 `DirectArrow_W12_AllDiscToForms_RemainingPairs` | `5,202` / `273,623` | `947e21f4149e7240517e4c19d1d3bc909cc950af` | `e786ae4c8ab9f992e8e752672cf779994d7dc3912fe6109436d1df537352b9c1` |
| Archive [FueterPolyaConjecture.lean](../../statements_only/statements_only/FueterPolyaConjecture.lean) | `284` / `10,254` | `59d939ca2d0b9658db1f2b9b1ef1ee37d69c5222` | `6263827cc42b657f75d30de92c543551b585b21736f2eed80823429467f42a92` |
| Archive [AbcInequalityRationals.lean](../../statements_only/statements_only/AbcInequalityRationals.lean) | `51` / `926` | `d8cda33add567d0deb86d966a8572eb39fe2c4db` | `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` |
| Archive [SharpMordellConjecture.lean](../../statements_only/statements_only/SharpMordellConjecture.lean) | `787` / `38,340` | `dd730bc8aeb5dad4ced657cab9d7f43f70040e48` | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` |
| Archive [BombieriLangHeights.lean](../../statements_only/statements_only/BombieriLangHeights.lean) | `428` / `19,290` | `47c221f568fb9807ffc97f68a4d59bfcc3c6f4ca` | `4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d` |
| Archive [HeightConjecture.lean](../../statements_only/statements_only/HeightConjecture.lean) | `312` / `14,124` | `4b50fafcd66441db2288956df00f97e2f3b2233b` | `0ae41a03687473843492c08245cd240257787bbc67f46e0eead8e643570f56a1` |
| Toolkit *lean_4341_toolkit.py* *(private archive)* | `943` / `44,486` | `41455dba55010d3e1eada55031b4af26b6d72a8f` | `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9` |
| Checklist [spec_integrity_checklist.md](../../tools/spec_integrity_checklist.md) | `62` / `8,309` | `51d1424cc4b7d4b66459e0a738b60cec2a71f4ff` | `70b9aee05b1921307042305744925babfbcc3df97261c7d0fe09e5615d15591d` |
| Wiki validator `wiki/tools/validate_wiki.py` | `263` / `12,397` | `8c420e32f9e66ebf9821fee4bf943a51ad14974c` | `dd5e327602abb10b5c67e68b3df8e89d1903b6ffa05b11657c19efd80d42011c` |
| Inbox helper `wiki/tools/submit_inbox.py` | `64` / `2,371` | `c6d0c3addf55d9c4694d48139c5c66420816fd66` | `997703b9745d72b294dc735fb2d5b9e4c2cb107f8f59d2248c352ef27e763c8b` |

The return is the file `attacks/wave-15r/private-response-archive/6b1b7a1b-54d8-83ec-abc3-72c875b5c434/response.lean`. Its digest is the one the brief gives. The TAR copy used is `attacks/wave-15r/statements_only.tar`. It is untracked and bound by its digest. The six snapshots agree in every field except their label and the recorded `HEAD`, which was:

- `254e8ff`, the pin, before the first run;
- `9daacd5` after the Lean runs;
- `e524ad0` before the report was written;
- `2ad7dc8`, `9e0cb89` and `d5eb131` before publication.

`git status` on the audited paths is empty in all four.

## 3. Step A: verbatim compilation of the W15R-6P3 return

[lean-direct] **Method.** A driver created a fresh temporary directory outside the repository. It read the TAR in memory and checked its digest. It wrote only the three imported archive members (`SharpMordellConjecture`, `BombieriLangHeights` and `HeightConjecture`), after checking each against the repository copy byte for byte. It compiled them against the eight official cached packages. Each compiled with exit `0` and one `sorry` warning, in `34.408` s, `4.772` s and `4.835` s. The objects are:

| Archive | Object SHA-256 |
|---|---|
| `SharpMordellConjecture` | `bef694527e0183b9bd8b06af951e677da1bf7b3a138f593720c00ad1a0c111b8` |
| `BombieriLangHeights` | `4c9ca16123cb907b67f0fd17e5afffc75226be051ba7c29ce1122240222951d0` |
| `HeightConjecture` | `30077cd15a35b767816f120ddce4c65da207134f3c2ad4f483222d3e347c514d` |

The driver then copied the return byte for byte, checked its digest before and after, and compiled it under its own file name.

**Result: `VERBATIM_COMPILE_FAIL`.** Lean exited `1` in `4.951` s with `12` errors and `3` warnings. The output has 58 lines and SHA-256 `d0b8e7c32a906452cb4d896c6df38523b022d3ea22f42033a633164234295b68`. As a second, independent route, the pinned toolkit ran on a byte-identical copy (same digest) in its own work directory, and its archive objects were built in that run. It reported `COMPILE FAILED (rc=1, 12 errors, 5.06s)`. The 15 diagnostic positions are the same in both logs. After the absolute path prefix that the toolkit prints is removed, its log is byte-identical to the first. Without an object there is nothing to replay with `leanchecker -v` and nothing for the axiom audit to read. The complete compiler output, with its 12 errors and 3 `unnecessarySimpa` linter warnings, is:

```text
response.lean:236:4: warning: try 'simp' instead of 'simpa'

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
response.lean:240:4: warning: Try `simp at hc` instead of `simpa using hc`

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
response.lean:248:41: error: Application type mismatch: The argument
  hc
has type
  c ∈ O
of sort `Prop` but is expected to have type
  K
of sort `Type` in the application
  ValuationSubring.mul_mem O hc
response.lean:384:47: error: unexpected token ']'; expected '⁄'
response.lean:397:26: error: Application type mismatch: The argument
  ValuationSubring.one_mem W
has type
  1 ∈ W
of sort `Prop` but is expected to have type
  K
of sort `Type` in the application
  ValuationSubring.add_mem W (ValuationSubring.one_mem W)
response.lean:402:43: error: unexpected token ']'; expected '⁄'
response.lean:413:42: error: unexpected token ']'; expected '⁄'
response.lean:426:21: error: unexpected token ']'; expected '⁄'
response.lean:435:29: error: unexpected token ']'; expected '⁄'
response.lean:445:29: error: unexpected token ']'; expected '⁄'
response.lean:456:21: error: unexpected token ']'; expected '⁄'
response.lean:476:2: warning: Try `simp at h` instead of `simpa using h`

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
response.lean:505:16: error: Application type mismatch: The argument
  Eq.symm h₀₁
has type
  c * u 0 * u 1 =
    ((fun i j => if j = 0 then if i = 0 then 1 else 0 else 0) + fun i j => if j = 1 then if i = 1 then 1 else 0 else 0)
      0 1
but is expected to have type
  c * u 0 * u 1 = 0
in the application
  And.intro (Eq.symm h₀₁)
response.lean:506:6: error: Type mismatch: After simplification, term
  Eq.symm h₀₀
 has type
  c * (u 0 * u 0) =
    ((fun i j => if j = 0 then if i = 0 then 1 else 0 else 0) + fun i j => if j = 1 then if i = 1 then 1 else 0 else 0)
      0 0
but is expected to have type
  c * (u 0 * u 0) = 1
response.lean:507:6: error: Type mismatch: After simplification, term
  Eq.symm h₁₁
 has type
  c * (u 1 * u 1) =
    ((fun i j => if j = 0 then if i = 0 then 1 else 0 else 0) + fun i j => if j = 1 then if i = 1 then 1 else 0 else 0)
      1 1
but is expected to have type
  c * (u 1 * u 1) = 1
```

**Where the errors are.** The return has 625 lines. It contains 139 of the 140 lines of the compiled seed, whose SHA-256 `a1abe8cef3e0d4c263073d59bd5ee1d2e7a9f33a45781bc1b74e067b9f13bccd` is checked against the prompt. The seed lines appear as lines 1 to 4, 27 to 37, 46 to 168 and 625. All 12 errors lie in the new text, in 10 of its declarations:

| Return position | Declaration (first line) | Cause |
|---|---|---|
| 248:41 | `unitMultiples_smul` (L243) | In Mathlib `v4.34.1`, `ValuationSubring.mul_mem` takes the two elements as explicit arguments, so the membership proof `hc` lands in an element slot. |
| 397:26 | `no_extending_ring_of_two_large` (L391) | The same arity error for `ValuationSubring.add_mem`. |
| 384:47, 402:43, 413:42, 426:21, 435:29, 445:29, 456:21 | `logarithmic_zero` (L382), `logarithmic_of_two_large` (L401), `regularOn_smul` (L411), `smoothMultipliers_mul_from_base` (L424), `logarithmic_neg` (L434), `logarithmic_neg_iff` (L444), `smoothMultipliers_neg` (L454) | The seed line `open WeierstrassCurve.Affine` (prompt L223, return L133) stays in force to the end of the namespace. It activates the scoped base-change notation `W⁄S`, so the Kähler notation `Ω[K⁄k]` no longer parses. |
| 505:16, 506:6, 507:6 | `square_matrices_miss_sum` (L482) | `norm_num` leaves the matrix sum unreduced in the three hypotheses, so they no longer have the expected scalar form. |

A probe file reproduces the notation clash in isolation. After `open WeierstrassCurve.Affine`, `W⁄ℝ` elaborates to `W.baseChange ℝ`, and `Ω[K⁄k]` gives the same error, `unexpected token ']'; expected '⁄'`. Without the `open`, the Kähler term parses. The prompt asks the model to "Continue in the same file, or reproduce each retained lemma there", so a return that keeps the seed inherits the `open`. [Seed instruction](web_ui_prompts/prompt_w15r_6p3_6pro_lane_a_unified_adelic_pseudonorm_lean.md#L117) · [Seed line](web_ui_prompts/prompt_w15r_6p3_6pro_lane_a_unified_adelic_pseudonorm_lean.md#L223)

**Diagnosis.** None of the 12 errors is mathematical. Two are argument-arity errors against the pinned Mathlib API. Seven come from a notation scope that the seed opened. Three come from one tactic step that leaves a term unnormalized. The return says itself that it was not compiled. Its header reads "PARTIAL SOURCE CANDIDATE, NOT LIVE-VERIFIED". It lists "pinned compilation, leanchecker -v, fresh importing consumer, Lean.collectAxioms, transitive term audit, and placeholder positive controls" as "UNEXECUTED", and states that "The accessible environment has no lean, lake, leanchecker, or Mathlib build". A live compilation would have found all three causes. The verdict is nevertheless the verbatim one, and the return is not promoted.

**Diagnostic copy, never promoted and not verbatim.** To read the content honestly, a copy outside the repository applies five syntactic repairs and changes nothing else. The diff touches 10 lines.

- R1: `O.mul_mem _ _ hc …` at L248.
- R2: `W.add_mem _ _ W.one_mem …` at L397.
- R3: the seven occurrences of `Ω[K⁄k]` and `Ω[K⁄L]` in L362 to L460 are written as `(KaehlerDifferential k K)` and `(KaehlerDifferential L K)`.
- R4: `simp only [Matrix.add_apply]` is placed before the `norm_num` call at L503, and `mul_eq_zero` and `zero_eq_mul` are removed from that call so that the off-diagonal hypothesis keeps its product form.
- R5: the `simpa` call at L397 gains `map_ofNat` and `one_add_one_eq_two`.

No statement changes its meaning: R3 writes out the term that the notation denotes, and the other repairs touch proofs only. The repair took three iterations, and all three are kept: the first copy had 17 errors, the second 1 (at L397, before R5) and the third none.

The third copy (`29,703` B, SHA-256 `dbdc1e7963db151990b88cf596306213507955ce5c755e8436ec51e83df8a6b2`) gave these results:

- compile exit `0` in `5.007` s, with four linter warnings;
- `leanchecker -v` exit `0` in `3.834` s;
- a stored-declaration audit at a cap of `1600000` over 77 stored constants, 67 of them theorems, in `6.4` s, with `0` violations;
- `3/3` positive placeholder controls;
- the axiom union `{propext, Classical.choice, Quot.sound}`;
- `0` stored names ending in any of `integral_exact`, `logarithmic_exact`, `divisorial_exact` or `smooth_exact`.

The object is `c12dc9e58954a007bce2ea560c2bb124eadcf87cc73ca74a09d8d67b003d7a15`. These figures describe the diagnostic copy only, not the return.

## 4. Mandated toolkit run

[lean-direct] The pinned tree was exported to a scratch directory, and the pinned toolkit was imported from that export. The archive modules it compiled are therefore the archive bytes, and the candidates are the pinned blobs. The toolkit file was used byte for byte. Its generated audit template (SHA-256 `1de5019b960ac2e4410a22778d05ca1f01ca66d9203a34679e46c0c0a1f7621c`) carries `set_option maxHeartbeats 0`. That line was changed in memory to `1600000` (template SHA-256 `5721d9565b66cce17fa9d3b0a4e8749e28b8fbacb9c5580cc577228db26cfeee`), so every Lean command of the pipeline ran under a positive cap of at most 1,600,000. The work directory started empty, so the nine imported archive files were compiled in the same run. The run started at 05:56:40Z and took `324.197` s. All `8/8` modules passed.

| Module | Compile exit / s | Errors / warnings | `leanchecker -v` exit / s | Axiom audit exit / s | Stored declarations / theorems | `sorryAx` / custom axioms / `.statement` dependencies | Positive controls | `.olean` SHA-256 (bytes) |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| #89 | `0` / `11.687` | `0` / `0` | `0` / `11.531` | `0` / `6.739` | `83` / `70` | `0` / `0` / `0` | `6/6` | `2e23013ced42d14d9b549d4dff855dee735ed10beede8f393068c0ed3b318be2` (`1,192,360`) |
| #90 | `0` / `29.760` | `0` / `0` | `0` / `11.572` | `0` / `7.817` | `510` / `429` | `0` / `0` / `0` | `3/3` | `522248b4c4063c52a9db4b8f396dd2aba34d540a50e496153898b9f08a5d19f1` (`12,697,760`) |
| #74 | `0` / `11.951` | `0` / `0` | `0` / `4.727` | `0` / `6.525` | `144` / `137` | `0` / `0` / `0` | `3/3` | `149b21cbdb4969d35d858472462b5e43041a038c3bfa3edcf1a72fd5660856e4` (`5,174,104`) |
| #78 | `0` / `10.435` | `0` / `0` | `0` / `4.551` | `0` / `7.638` | `155` / `152` | `0` / `0` / `0` | `2/2` | `184228f9263d169a0d8c5908b449475b89b074f4c60f67b71cde69f1b1e8d3e8` (`4,045,768`) |
| #86 | `0` / `5.869` | `0` / `0` | `0` / `4.189` | `0` / `5.387` | `75` / `68` | `0` / `0` / `0` | `1/1` | `6117946103c65b9669a7273e3cec568b6ea45b41b9dad1130ce00787b9300f21` (`1,866,376`) |
| #82 | `0` / `5.928` | `0` / `0` | `0` / `4.464` | `0` / `8.236` | `63` / `61` | `0` / `0` / `0` | `3/3` | `d6687904194644b459209058a2a143bb1cfa91dd42601cee6a484feac266275e` (`2,360,752`) |
| #87 | `0` / `28.860` | `0` / `0` | `0` / `6.638` | `0` / `8.575` | `447` / `370` | `0` / `0` / `0` | `1/1` | `39a8ee18f5ef782be4fa8717dd57a29dad9e1e4e5dccb25deee6e4f002a59fe0` (`10,532,224`) |
| #88 | `0` / `38.941` | `0` / `0` | `0` / `8.103` | `0` / `8.704` | `659` / `550` | `0` / `0` / `0` | `1/1` | `0226d360d38a6febb79ae5d2a227042c7fc5f6868e39d6f3da6f8ef69a1238ae` (`17,019,368`) |

**The objects of #89 and #90 equal the digests in the authors' reports, so both builds reproduce bit for bit.** The helper objects equal the digests recorded earlier:

- #74 by Audit #23;
- #78 by Audit #24;
- #82 by Audit #26;
- #86 by Audit #28;
- #87 and #88 by Audit #29.

The toolkit prints `[lean-direct]` for every row. The timings of the authors (#90: `29.965` s and `11.206` s) come from other runs and are not used. [Author's object for #89](../wave-12/astra_w12_fueterpolya_4of5_lean.md#L29) · [Author's object for #90](../wave-12/astra_w12_p1_sharp_mordell_to_abc_lean.md#L42-L47) · [Audit #23, #74](../wave-11/gateb_lean_audit_w11_m73_m76_fable.md#L37) · [Audit #24, #78](../wave-11/gateb_lean_audit_w11_m77_m79_fable.md#L70) · [Audit #26, #82](../wave-12/astra_gateb26_audit_fable_m82_smoothcurve.md#L28) · [Audit #28, #86](../wave-12/gateb_lean_audit_w12_m84_m86_fable.md#L62) · [Audit #29, #87 and #88](../wave-12/gateb_lean_audit_w12_m81_m83_m87_m88_fable.md#L65-L66)

The nine archive objects of this run are:

| Archive | Object SHA-256 |
|---|---|
| `PolynomialValues` | `8aaf2451e1016a44d17dc47820df859a316e88f6d1018b7e041ebc511280878c` |
| `BombieriLangConjecture` | `03c1820bfdae3820475118663a5a006d69d01375a7e09381cb81a82fd5ddda35` |
| `EffectiveSubspace` | `1a07347bac4b91f629e8f3a7f8d049e5af915b1c7a09c0596124cc2507262149` |
| `FueterPolyaExplicit` | `5ce15f0034f5cf8ab18dd8b43179b3a9a3f2db20018ffd51077b47c54e7d7b2d` |
| `FueterPolyaConjecture` | `e4ac4a2b5040df54b9cb03f3b09af09b074e351c4aa4e8748976ffb804e90192` |
| `ClassGroupsAndFields` | `31f8ce7a1019bc39cff74d3a16554a8a52520dc6e29379532be6dc0910f76496` |
| `AbcInequalityRationals` | `d6125c756d093a6c503366be4f3a68024a94689b6e7ffab9159cced9a9dfd3db` |
| `SharpMordellConjecture` | `bef694527e0183b9bd8b06af951e677da1bf7b3a138f593720c00ad1a0c111b8` |
| `BombieriLangHeights` | `4c9ca16123cb907b67f0fd17e5afffc75226be051ba7c29ce1122240222951d0` |

Of the nine, only `PolynomialValues.olean` stores the absolute path of its source file. Its digest therefore depends on the compile directory, which [section 7](#7-fresh-consumers-and-controls) shows.

## 5. Independent kernel inspection

[lean-direct] A second audit uses this auditor's own tool and shares no code with the toolkit. It loads each object and walks the kernel terms of every stored declaration to a fixed point: types, values, constructors and recursor rules. It compares the result with `Lean.collectAxioms` and with a real `#print axioms` command for every declaration. For an imported module, `#print axioms` and `collectAxioms` read one stored table, so the walker is the independent leg. It ran at a cap of 1,600,000.

| Check | #89 | #90 |
|---|---:|---:|
| Stored declarations | `83` (`70` theorems, `13` definitions) | `510` (`429` theorems, `75` definitions, `2` structures with `2` constructors and `2` recursors) |
| Public theorems / public definitions | `31` / `10` | `228` / `63`, plus the two structures with their constructors and recursors |
| Private theorems / private definitions | `18` / `1` | `31` / `4` |
| Compiler-generated auxiliaries | `23` | `178` |
| Axiom set `{propext, Classical.choice, Quot.sound}` | `69` | `443` |
| Axiom set `{propext, Quot.sound}` | `5` | `31` |
| Axiom set `{propext}` | `9` | `32` |
| Axiom set `∅` | `0` | `4` |
| `sorryAx` / custom axioms / `opaque` / `unsafe` / `implemented_by` / `extern` | `0` | `0` |
| Walker = `Lean.collectAxioms` = `#print axioms` | `83/83` | `510/510` |
| Transitive closure, constants (fixed-point passes) | `76,553` (`3`) | `95,167` (`4`) |
| Imported `.statement` placeholders in the closure | `0` of `6` | `0` of `3` |
| Positive controls: each placeholder shows `sorryAx` in all three methods | `6/6` | `3/3` |
| Archive constants reached by the closure | `BombieriLangConjecture` `52/84`, `ClassGroupsAndFields` `0/32`, `EffectiveSubspace` `13/14`, `FueterPolyaConjecture` `73/76`, `FueterPolyaExplicit` `2/3`, `PolynomialValues` `12/13` | `AbcInequalityRationals` `7/10`, `BombieriLangHeights` `0/144`, `SharpMordellConjecture` `237/330` |
| Stored types that mention an archive constant / an archive `Statement` | `61` / `10` | `232` / `8` |
| Helper constants in the closure | #74 `110`, #78 `128`, #86 `50` | #82 `20`, #87 `22`, #88 `464` |
| Whole-file arrow scan: patterns / comparisons / hits / undecided | `276` / `22,908` / `0` / `1` | `21` / `10,710` / `0` / `0` |
| Conditions met | `21` of `22` | `22` of `22` |
| Inspector exit / s | `0` / `35.603` | `0` / `41.298` |

Both closures agree with the authors' counts of 76,553 and 95,167 transitive constants. [Author, #89](../wave-12/astra_w12_fueterpolya_4of5_lean.md#L35) · [Author, #90](../wave-12/astra_w12_p1_sharp_mordell_to_abc_lean.md#L44)

**The one undecided comparison is decided by a consumer theorem.** The arrow scan compares each stored type, syntactically and by definitional unfolding, with the patterns `A`, `A → B`, `A → B → C` and `A ∧ B → C` over the uppercase `Statement` of the imported archive files. One comparison could not be decided: `effectiveSubspace_to_ratInjective` against `EffectiveSubspace.Statement → FueterPolyaExplicit.Statement`. In the first walker run it stopped the whole audit with `maximum recursion depth has been reached`. The final walker raises `maxRecDepth` to 12000, catches the runtime exception and records the comparison as undecided. That is the unmet condition `arrow_scan_without_errors`. The stored type is `EffectiveSubspace.Statement → RatInjective (24 + 2 * termsConst)`. `FueterPolyaExplicit.Statement` is `InjectiveFrom 421`.

Both unfold to `∀ n, Odd n → _ → Function.Injective (fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n)`, with these middle premises:

- `24 + 2 * termsConst < n`, which is `Nat.le (24 + 2 * termsConst + 1) n`;
- `(fun x => 2 ^ x)^[6] 421 ≤ n`, which is `Nat.le ((fun x => 2 ^ x)^[6] 421) n`.

The two types are therefore definitionally equal only if the two closed numbers are, and definitionally equal numbers would be equal by `rfl`. The consumer proves `arrow_bounds_differ : (fun x : ℕ => 2 ^ x)^[6] 421 ≠ 24 + 2 * termsConst + 1` from the module's `explicit_threshold_lt_termsConst`. No whole-file arrow is stored. [Archive `InjectiveFrom`](../../statements_only/statements_only/FueterPolyaExplicit.lean#L11-L17) · [Archive `RatInjective`](../../statements_only/statements_only/FueterPolyaConjecture.lean#L40) · [Module theorems](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L165-L182)

**Generated lemmas in archive namespaces.** Each module stores compiler-generated unfolding or congruence lemmas attached to archive definitions:

- #89: `FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa10.eq_1`;
- #90: `SharpMordellConjecture.Arithmetic.MilnorWood.PolarFormsLe.congr_simp`, `SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight.eq_1`, `SharpMordellConjecture.Arithmetic.SmoothCurve.genus.eq_1` and `SharpMordellConjecture.Arithmetic.SmoothCurve.localRing.eq_1`.

Nothing hand-written is declared in an archive namespace.

**Base names.** `W12FueterPolya.tower` shares its last component with the `tower` of `ClassGroupsAndFields`. In #90, 21 constants share a last component with an archive name:

- `SharpMordellP1.chart`, `constants`, `hom`, `point`, `proper` and `smooth`;
- 15 constructor, recursor and injectivity auxiliaries of the module's two structures `PointedLineIso` and `StalkValue`.

The full names differ, and the consumers reach every archive predicate by its full name. `StalkValue` is a Prop-valued predicate. It has the same-file companions `StalkValue.exists_nontrivial_satisfier` and `StalkValue.exists_counterexample_without_key_hyp`. `PointedLineIso` is data: an isomorphism over the base from the explicit line onto a curve, sending infinity to a given point. [`StalkValue`](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L607-L609) · [`PointedLineIso`](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L3483-L3486) · [Companions](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4257-L4265)

**Defective control.** A deliberately defective module (`31` lines, SHA-256 `e9bcc44331fe96c5d8f5a082912a25443a80b0c96843c92677239b49d4227415`) was run through both audits. It contains these declarations:

- `hidden : AbcInequalityRationals.Statement`, proved from its placeholder;
- `indirect : SharpMordellConjecture.Statement → AbcInequalityRationals.Statement`;
- `fake_norat : NoRatPairing`, proved through `FueterPolyaConjecture.statement`;
- `axiom extra : NoIntPairing`;
- a theorem that uses the axiom;
- an explicit `sorry`.

It compiles (`4.088` s, one warning) and replays (`4.757` s), as it should. The toolkit rejects it: `6/6` stored declarations are nonstandard, and the placeholder dependencies `AbcInequalityRationals.statement` and `FueterPolyaConjecture.statement` are reported. The walker rejects it in `11.519` s. It fails exactly the seven conditions the control was built to violate and no other. Its arrow scan hits `hidden` and `indirect`.

## 6. Source hygiene and heartbeat caps

[computed] All 90 modules tracked under `attacks/lean_direct/` at the pin were scanned with comments and string literals stripped. They have `99,670` lines and `4,857,789` B. There are `0` occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `unsafe`, `partial`, `implemented_by`, `extern`, `native_decide`, `ofReduceBool`, `opaque`, `skipKernelTC` and `csimp`. Every file ends with a line feed, and none contains a carriage return.

| Module | `maxHeartbeats` | Other options, instances and attributes |
|---|---|---|
| #89 | `800000` once ([L17](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L17)) | `attribute [local irreducible] kappa10 kappa14` ([L94](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L94)). No instance and no `decide +kernel`. |
| #90 | 58 commands between `700000` and `1200000`: one at 700,000, eleven at 800,000, two at 900,000, 27 at 1,000,000, one at 1,100,000 and 16 at 1,200,000. The first is at [L27](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L27). | Nine `synthInstance.maxHeartbeats` commands from 80,000 to 100,000. `maxRecDepth 4096` once ([L724](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L724)). `backward.isDefEq.respectTransparency false` on one theorem ([L3867](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L3867)). Nine `attribute [local instance] MvPolynomial.gradedAlgebra` lines. Ten global instances. |

Both candidates comply with the ceiling of 1,600,000.

**The ten global instances of #90 do not reach archive data.** Nine are instances of Prop-valued classes. A probe confirms that each of the classes is Prop-valued: `IsProper`, `IsIso`, `IsOpenImmersion`, `SmoothOfRelativeDimension`, `GeometricallyIntegral`, `IsIntegral`, `Nonempty` and `IsClosedImmersion`. `IsOpenImmersion` is a `MorphismProperty Scheme`, a family of propositions on morphisms. Eight of the nine instances are stated for the module's own schemes and morphisms. One, `polyGeometricallyIntegral` at [L230](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L230), concerns the Mathlib morphism `Spec.map (CommRingCat.ofHom Polynomial.C)`. As a proposition it cannot change any definition.

The one data instance is `baseAlgebra : Algebra F (line F).functionField` at [L637](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L637). Its value is `(SmoothCurve.constants (hom F)).toAlgebra`. That is the archive's own instance `(constants C.hom).toAlgebra` for `C = curve F`. [Archive instance](../../statements_only/statements_only/SharpMordellConjecture.lean#L266)

`respectTransparency false` relaxes an elaborator check. The kernel replay checks the resulting term in full.

**The corpus does not comply everywhere.** The 90 sources contain `164` `set_option maxHeartbeats` commands, with values from `350000` to `8000000` and none equal to `0`. Eight commands in seven earlier modules exceed 1,600,000. They are the same eight that Audit #29 lists: six baseline modules and two commands of Module #80. This audit may not edit tracked files, so they stand. [Audit #29, corpus caps](../wave-12/gateb_lean_audit_w12_m81_m83_m87_m88_fable.md#L127)

## 7. Fresh consumers and controls

[lean-direct] **How the consumers were built.** Each consumer is a new file that opens no candidate namespace. A driver works in a temporary directory outside the repository and does four things:

1. It compiles the imported archive files from the TAR bytes.
2. It compiles the unchanged pinned helpers and candidate against those objects.
3. It compiles the consumer and replays it with `leanchecker -v`.
4. It treats every warning as a failure.

**The commands.**

- A gate `#gate name := c : T` declares `theorem name : T := c`. It compares the stored type of `c` with the elaborated `T`, reports the strongest level that holds, and prints the axioms of `c`. The levels are `identical`, identical up to binder names, equal at reducible transparency and equal at default transparency.
- Further commands check which module stores a constant and scan all constants of the environment for a base name.
- Others search the stored types of a module for a proposition (`#no_stored_proof`), check that a name is absent, and compare stored archive values with a verbatim transcription.
- Others re-declare every public theorem of a module from its stored type.
- `#must_fail` wraps a command that has to fail. A wrapped declaration is an `example` with `_` placeholders, because a `theorem` body is elaborated asynchronously and its error would not be seen.

| Consumer | Lines | Source SHA-256 | Compile exit / s | Errors / warnings | Replay exit / s | Result |
|---|---:|---|---:|---:|---:|---|
| `FreshConsumerM89` (attempt 3) | `792` | `39748a2a85b89c1c4fa7e39b9e6f8302cc2762018e2b3a7c9bdd82472d0c87d1` | `0` / `11.420` | `0` / `0` | `0` / `3.721` | 22 gates: 10 identical, 12 up to binder names. 23 definition values (14 archive, 9 module) against a verbatim transcription: 18 identical, 5 reducible. 35 ownership checks, 9 base-name scans, 10 `#no_stored_proof`, 5 absence checks, 10 `#must_fail`. 31 public theorems re-declared. 10 consumer theorems. |
| `FreshConsumerM90` (attempt 3) | `690` | `657c20e069a87373ed148cb89ca7b8d04517eaaa607a937782dab52e7bd9a1c2` | `0` / `17.520` | `0` / `0` | `0` / `4.171` | 12 gates: 1 identical, 11 up to binder names. 8 definition values (6 archive, 2 module): 5 identical, 2 up to binder names, 1 reducible. 4 definitional checks. 33 ownership checks, 6 base-name scans, 5 `#no_stored_proof`, 4 absence checks, 9 `#must_fail`. 228 public theorems re-declared. 7 consumer theorems. |

**Fresh objects.**

- For #89, the driver compiled the six archive files, #74 (`12.009` s), #78 (`11.012` s), #86 (`6.124` s) and #89 (`11.962` s).
- For #90, it compiled the three archive files, #82 (`5.682` s), #87 (`28.861` s), #88 (`37.947` s) and #90 (`29.791` s).

Every fresh object equals the toolkit object except `PolynomialValues`. Compiled in the consumer's temporary directory from a relative file name, that object has SHA-256 `ce98aa41edcdc9e9b3927f4ed5faf9182c7c3e863582ace7438c0c6874c84e51` and not `8aaf2451…`. The toolkit's copy stores the absolute path of its source file, and the fresh #74, #89 and every later object are byte-identical to the toolkit's. The difference therefore does not reach any downstream object.

**Axioms.** Every consumer theorem prints axioms inside `{propext, Classical.choice, Quot.sound}`. No `#print axioms` output contains `sorryAx` or a custom axiom.

**Attempt history.** Attempts 1 and 2 of each consumer are kept.

- Attempt 1 of #89 wrapped two controls as `#must_fail theorem`. Because of asynchronous elaboration, those two passed vacuously, and the driver flagged them as `MUST-FAIL-VIOLATION`.
- Attempt 2 replaced them with `example` declarations. It had six linter warnings from tactic bodies inside `#must_fail`.
- Attempt 3 uses `_` placeholders and is clean.
- For #90, attempt 1 had a missing `noncomputable` marker and the same `#must_fail theorem` defect, attempt 2 had four linter warnings, and attempt 3 is clean.

The objects are `e4aea4f48660727c33201c9ae3be9123166d3db051b9b3f1796a85fd93021fd0` and `ce765a29cc0770fc9cbd6655e9579d04747c58b7ad4c61d7da1d8ed13a6c5c93`.

**#89 gates.**

- Identical: `explicit_threshold_lt_termsConst`, `schemeSection_iff_genericSection`, `noIntPairing_iff_shearRestricted`, `noIntPairing_iff_polynomialShearRestricted`, `polynomialShear_linear`, `quarticPencil_range`, `quarticPencil_quadratic_shear`, `quarticPencil_fails_quadratic_shear`, `quarticPencil_survives_linear_shears` and `quarticPencil_collision`.
- Identical up to binder names: the other twelve, among them `three_archive_clauses`, `explicit_to_ratInjective`, `effectiveSubspace_to_ratInjective`, `noRatPairing_of_pencil_sections`, `four_clauses_of_pencil_sections` and `joint_iff_polynomialShearRestricted`.

**#89 consumer theorems.**

- `three_clauses`;
- `ratInjective_clause`, which needs only `EffectiveSubspace.Statement`;
- `rationalCase_of_noRatPairing`;
- `integerStatement_of_noIntPairing`;
- `noRatPairing_conditional`;
- `noIntPairing_of_restricted`;
- `quartic_excluded`;
- `quartic_survives_linear`;
- `quartic_not_pairing`, which says the quartic hits every integer but is no bijection;
- `arrow_bounds_differ`.

**#89 negative searches.** No stored declaration has any of these types:

- `FueterPolyaConjecture.Statement`, `RationalCase`, `NoRatPairing` or `NoIntPairing`;
- the module's `BoundedPencilSections`, `ShearRestricted` or `PolynomialShearRestricted`;
- `BombieriLangConjecture.Statement → NoRatPairing`;
- the three-premise and two-premise whole-file arrows into `FueterPolyaConjecture.Statement`.

**#89 controls.** `#must_fail` rejects the following:

- `noRatPairing_of_pencil_sections` at the type without its pencil hypothesis;
- `three_archive_clauses` at a two-clause type;
- `noIntPairing_iff_shearRestricted` with the polynomial residual;
- the joint equivalence without `BoundedPencilSections`;
- a proof of `NoRatPairing` that omits the hypothesis;
- the claim that the quartic survives every polynomial shear;
- the claim that `BoundedPencilSections` belongs to an archive file.

Three self-tests check `#must_fail` and `#absent` themselves.

**#90 gates.**

- Identical: `literal_iff_triple_disc`.
- Identical up to binder names: `genus_zero`, `triple_discLe_upper`, `triple_discHeight`, `abc_of_sharpMordell`, `abc_for_every_epsilon`, `tower_lt_line_intercept`, `literal_of_line_bounds`, `literal_iff_finite_decisions`, `explicit_pairs_one_six`, `pair1_disc_of_genusZero` and `pair6_of_genusZero`.

**#90 definition values and definitional checks.**

- Identical to a verbatim transcription: the archive's `naturalRadical`, `NaturalInequalityAt`, `AbcInequality` and `Statement`, and the module's `three`.
- `genus`: equal at reducible transparency.
- `discHeight` and `RationalGenusZeroTheorem`: equal up to binder names.
- `tower 0 7 ≟ 7` and `tower 2 3 ≟ 256`: equal by default transparency.
- `(curve ℚ).X ≟ Proj (homogeneousSubmodule (Fin 2) ℚ)` and `(curve ℚ).hom ≟ hom ℚ`: equal at reducible transparency.

**#90 consumer theorems.** `line_genus_zero_with_point`, `disc_attained`, `abc_all_eps`, `line_conjunct`, `constants_compare`, `pair1_line` and `pair6_line`.

**#90 negative searches.** No stored declaration has any of these types:

- `SharpMordellConjecture.Statement → AbcInequalityRationals.Statement`;
- `AbcInequalityRationals.Statement`;
- `RationalGenusZeroTheorem`;
- `DivisorForms`;
- `DivisorAckermannBounds`.

**#90 controls.** `#must_fail` rejects the following:

- the literal arrow built from `abc_of_sharpMordell`;
- `abc_for_every_epsilon` at the literal arrow type;
- `pair1_disc_of_genusZero` without its classification premise;
- the reversed constant comparison;
- genus `1` for the line;
- the claim that `RationalGenusZeroTheorem` belongs to the archive.

Three self-tests check the commands themselves.

**Round trip.** The round-trip re-declaration from pretty-printed statements is informative only. For #89 it gives 15 identical results, 15 identical up to binder names, and 1 that differs: the pretty-printed statement of `quarticPencil_collision` re-elaborates to a different term, while its literal gate above is identical. For #90 it gives 5 identical, 162 up to binder names, 16 reducible, 11 different, 2 unparsed, 14 unresolved and 18 not elaborated. In every case the stored types were rechecked directly.

## 8. Module #89

**Verdict: Gate-B `PASS`; specification `PASS` for the 31 public theorems as stated, `QUALIFY` against "4of5"; `[lean-direct]`.** The module's own header claims three archive clauses without an auxiliary hypothesis and a fourth from an explicitly stated lemma. The kernel confirms both claims at the archive types. [Module header](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L11-L13) · [Archive endpoint](../../statements_only/statements_only/FueterPolyaConjecture.lean#L267-L282)

- **Three clauses from archive premises alone.** `three_archive_clauses (hp : PolynomialValues.Statement) (he : EffectiveSubspace.Statement) : PairingUnique ∧ NotOntoNat ∧ ∀ A : ℕ, A = termsConst → RatInjective (24 + 2 * A)` uses no hypothesis other than the two archive statements.
  - The third conjunct is literally the second conjunct of the archive's `RationalStatement termsConst`, so the consumer proves `rationalCase_of_noRatPairing` by pairing it with `NoRatPairing`.
  - `PairingUnique` and `NotOntoNat` come from #74.
  - `RatInjective` comes from #78 and the strict comparison $T_6(421)<T_8(99082)\le\mathrm{termsConst}$.
  - The module's `tower` is literally the archive's iterate `(fun a => 2 ^ a)^[h]`.

  [Three clauses](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L505-L509) · [Threshold](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L162-L182) · [Tower](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L27-L28) · [Archive clauses](../../statements_only/statements_only/FueterPolyaConjecture.lean#L21-L40)
- **`NoRatPairing` is conditional.** `noRatPairing_of_pencil_sections (sections : BoundedPencilSections) (h : BombieriLangConjecture.Statement) : NoRatPairing` is correct.
  - It derives the weak Bombieri–Lang assertion for surfaces from the archive.
  - It proves that an injective pencil has no generic section, because the section's first coordinate would be identically 0 and 1.
  - It proves that a scheme section is the same as a generic section.
  - It feeds a bijective `f`, with fibre bound one, into the hypothesis.

  `BoundedPencilSections` is a module definition: under weak Bombieri–Lang, every surjective pencil with uniformly bounded fibres has a scheme section. No stored declaration proves it, and the module gives no witness that it is consistent. By the theorem above it implies `BombieriLangConjecture.Statement → NoRatPairing`, so a proof of it would settle that clause modulo Bombieri–Lang. Whether it is true was not decided here. The module's docstring calls it "the outstanding geometric implication". [Hypothesis](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L282-L286) · [Deduction](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L313-L346)
- **`NoIntPairing` is reduced, not closed.** `noIntPairing_iff_polynomialShearRestricted : NoIntPairing ↔ PolynomialShearRestricted` is an exact equivalence. The residual asks for the exclusion only for `f` all of whose shears $(x,y)\mapsto(x+P(y),y)$, $P\in\mathbb Z[Y]$, have degree in $x$ and in $y$ at least 2 and total degree at least 3.
  - The quartic $(X-Y^2)^2+Y$ is excluded: the shear $P=Y^2$ turns it into $X^2+Y$, whose degree in $y$ is 1.
  - It passes every linear shear, so #86's linear residual does not exclude it.
  - It takes every integer value. It is not injective, since `(1,0)` and `(-1,0)` have the same value, so it is no counterexample.
  - `folded_control` shows that the residual is not vacuous: the injective folded pairing of #86 survives every polynomial shear and omits `-1`.

  [Equivalences](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L369-L423) · [Controls](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L425-L501)
- **The file name overstates.** "4of5" counts a clause that holds only under an unproved hypothesis. The honest count is three from archive premises, one conditional and one reduced. The author's report draws the same line: "A fourth follows given one geometric lemma, `BoundedPencilSections`. The signed bijection exclusion remains open." The two joint theorems keep the open parts explicit:
  - `joint_of_pencil_sections_and_shear` takes `BoundedPencilSections` and `ShearRestricted` as hypotheses;
  - `joint_iff_polynomialShearRestricted` takes `BoundedPencilSections` and the three archive premises, and makes `FueterPolyaConjecture.Statement` equivalent to `PolynomialShearRestricted`.

  [Author's statement](../wave-12/astra_w12_fueterpolya_4of5_lean.md#L3-L11) · [Joint theorems](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L511-L535)

## 9. Module #90

**Verdict: Gate-B `PASS`; specification `PASS` for the five exports in the brief, `QUALIFY` against "To_AbcRationals"; `[lean-direct]`.** [Module header](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L7-L21)

- **A literal genus-zero archive curve.**
  - `curve F : SharpMordellConjecture.Arithmetic.SmoothCurve F` is an `abbrev` with `X := line F`, the scheme `Proj F[X₀,X₁]`, and `hom := hom F`. Its three instance fields (smooth of relative dimension one, proper and geometrically integral) are filled by the module's theorem-instances.
  - `forms_eq_bot` shows that the archive's regular differentials vanish: by its docstring, "A regular differential has polynomial coefficients in both reciprocal coordinates".
  - `genus_zero : (curve F).genus = 0` then follows from the archive's `genus := finrank F C.forms`.
  - `point F 1 0` is a rational point.

  The consumer states both facts as `line_genus_zero_with_point`, and its definitional check identifies `(curve ℚ).X` with `Proj (homogeneousSubmodule (Fin 2) ℚ)`. [Curve and point](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L327-L332) · [Forms and genus](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L854-L897) · [Archive structure and genus](../../statements_only/statements_only/SharpMordellConjecture.lean#L251-L270)
- **The disc height is attained at `log c`.** For positive coprime `a + b = c`, `triple_discLe_iff` proves `(triplePair a c).DiscLe h ↔ Real.log c ≤ h`. So the set of feasible `h` is `Set.Ici (Real.log c)`, and `triple_discHeight` gives `discHeight ℚ (triplePair a c) = Real.log c` with the infimum attained.
  - The upper bound quantifies over every number field `E`, every polynomial coordinate and every splitting, as the archive's `Pair.DiscLe` does.
  - For the lower bound, the original rational coordinate attains the bound because `a` and `b` are coprime.
  - In genus zero the second clause of `Pair.DiscLe` has the premise `0 < P.C.genus` and is vacuous, so the polynomial-coordinate clause alone decides the disc height. This is the archive's definition and not a weakening by the module.

  The consumer's `disc_attained` restates both halves. [Disc theorems](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L2580-L2645) · [Archive `Pair.DiscLe`](../../statements_only/statements_only/SharpMordellConjecture.lean#L638-L642)
- **Rational abc for every ε from Sharp Mordell.** `abc_of_sharpMordell H s hs : NaturalInequalityAt (1 / (s+1)) (Real.exp (ack 16 (s+5)))` uses exactly one conjunct of `SharpMordellConjecture.Statement`. That conjunct is the line-height clause of `HeightAckermannBounds` at `n = 3`, which the consumer's `line_conjunct` extracts by the same projection `H.2.2.2.2.1.2.2.1`. `abc_for_every_epsilon` chooses `s = max 3 k` with `k > 1/ε` and returns `K = Real.exp (ack 16 (s+5)) > 0`. [abc theorems](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L1415-L1426) · [All ε](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4325-L4338) · [Archive line-height clause](../../statements_only/statements_only/SharpMordellConjecture.lean#L667-L671)
- **The constant is too large for the literal archive arrow.** `tower_lt_line_intercept` proves $\mathrm{tower}(3,12n+90)<\exp(\mathrm{ack}(16,s+5))$ for $3\le s$ and $n\le s$, and the consumer's `#must_fail` confirms that the reversed inequality does not typecheck against it. The archive's `AbcInequality` requires the constant `tower 3 (12 * n + 90)` at exponent `1 / (n + 1)`. The module therefore does not prove `SharpMordellConjecture.Statement → AbcInequalityRationals.Statement`, and no stored declaration has that type. What it does prove under Sharp Mordell:
  - `literal_iff_bounded`, `literal_iff_integer_checks` and `literal_iff_finite_decisions` rewrite the literal target as one decidable integer test per `n`;
  - each test runs over `tower 3 (12n+90) < c ≤ checkLimit n = 3^((4(n+1)+1) · ack 16 (2n+8))`.

  The quantifier over `n` stays infinite, and each range is of Ackermann size, so this is a reformulation and not a decision procedure in practice. `literal_iff_triple_disc` needs no premise: it states the archive abc target as a disc bound on the explicit family. [Comparison](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4305-L4323) · [Finite reformulations](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4381-L4493) · [Archive target](../../statements_only/statements_only/AbcInequalityRationals.lean#L28-L49)
- **Pairs 1 and 6 on every split of the explicit line.** `explicit_pairs_one_six` takes any pair `P` with `P.C = curve F`, any split `z : P.Split E n` with `2 ≤ n ≤ r`, `[F:ℚ] ≤ r` and good reduction outside `S`. It gives two results:
  - assuming the archive's `DiscMordell (fun s => ack 19 (s+5))`, the Pair 1 bound with intercept `nestedBound 24 r + 4 * r`;
  - assuming the line-height premise `LineHeightWith n r … (ack 16 (r+5))`, the Pair 6 bound with intercept `ack 16 (r+5) + 4 * r`.

  These are the two disc-to-forms implications, proved here only on the explicit line. The consumer restates both in the archive's `ForSplits 0 n r` format, restricted to `P.C = SharpMordellP1.curve F`, as `pair1_line` and `pair6_line`. Pair 6's intercept is the genus-zero intercept of the archive's `DivisorAckermannBounds`. [Explicit rows](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4192-L4203) · [Archive splits and forms](../../statements_only/statements_only/SharpMordellConjecture.lean#L542-L594) · [Archive `DivisorAckermannBounds`](../../statements_only/statements_only/SharpMordellConjecture.lean#L676-L678)
- **Arbitrary genus-zero curves are conditional.** `pair1_disc_of_genusZero`, `pair1_line_of_genusZero` and `pair6_of_genusZero` give the full `DivisorFormsAt 0 n s …` rows for every archive genus-zero curve, under `G : RationalGenusZeroTheorem`. That hypothesis is the classical statement that a genus-zero `SmoothCurve` over a number field with a rational point is isomorphic over the base to the explicit line. It is true classically. The module states it as a hypothesis, and no declaration in the module proves it. The consumer checks that no stored declaration proves it and that the name belongs to #90, not to the archive. [Classification hypothesis and rows](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4144-L4169)

The author's report states the same boundary: "The literal rational abc implication remains open at its prescribed constant." [Author's statement](../wave-12/astra_w12_p1_sharp_mordell_to_abc_lean.md#L3) · [Quantitative obstruction](../wave-12/astra_w12_p1_sharp_mordell_to_abc_lean.md#L28-L34)

## 10. W15R-6P3 specification reading

[read] [lean-direct] The prompt fixes four export gates, a primitive count $D-P$ with full success at $D=4$ and $D-P>0$, both Weil comparisons on $y^2=x^3-2x$ with $\Delta=\{O\}$, and the two rival predictions. The brief calls these Rival A and Rival B; the prompt calls them Rival 1 and Rival 2. This section reads the return against each point. Every Lean fact cited here holds in the diagnostic copy of [section 3](#3-step-a-verbatim-compilation-of-the-w15r-6p3-return), not in the return, which does not compile. [Gates and count](web_ui_prompts/prompt_w15r_6p3_6pro_lane_a_unified_adelic_pseudonorm_lean.md#L11-L20) · [Rivals](web_ui_prompts/prompt_w15r_6p3_6pro_lane_a_unified_adelic_pseudonorm_lean.md#L26) · [Weil comparisons](web_ui_prompts/prompt_w15r_6p3_6pro_lane_a_unified_adelic_pseudonorm_lean.md#L28-L37)

| Requirement | Return | Audit finding |
|---|---|---|
| Four receivers `integral_exact`, `logarithmic_exact`, `divisorial_exact`, `smooth_exact` | Docstring at return L38 to L45: the four gates "remain open; no weaker declarations are substituted for them" | **0 of 4.** No declaration of these names exists, and the stored-name probe of the diagnostic object finds `0` for each. `integral_iff` and `logarithmic_iff` come from the seed, which the prompt calls starting facts. The new `divisorial_valuation_iff` is likewise a presentation change, as the return says. |
| Net primitive count $D-P>0$ | $D=0$, $P=1$, $D-P=-1$; the charged primitive is the free generator family `S` of the seed's `unitMultiples` | **Not positive.** The audit agrees with $P\ge1$. The prompt charges a "choice of admissible family … wherever it is hidden, even inside a field, argument or instance", and `unitMultiples O S` takes `S` as an argument. With $D=0$, $D-P\le-1$. |
| Both disc–Weil comparisons | "FIRST OPEN ORBIT BRIDGE" at return L563 to L589: "No native Pair, Pair.Split or PointedFamily has been constructed here", and no `SmoothCurve` either | **0 of 2.** Neither `WeilOfDiscs` nor `DiscsOfWeil` is tested at the archive types, not even on the finite set $\{P,2P,3P\}$. |
| Elliptic benchmark numbers | The seed's `two_P`, `orbit_values` and `orbit_heights`, and the new `three_P_coordinates`, `third_denominator`, `first_three_nonzero` and `fValue_neg` | **Correct** in the diagnostic copy and in an independent exact-arithmetic check. $2P=(9/4,-21/8)$ and $3P=(-1/169,239/2197)$. $f=x^2/2$ takes the values $1/2$, $81/32$ and $1/57122$, and $57122=2\cdot13^4$. The normalized heights are $\log2/4$, $\log81/4$ and $\log57122/4$. The prompt says that identifying these numbers with the archive's $w_n$ "requires the presentation and fibre witnesses", and none is constructed. `elliptic_pointed_gate` and `elliptic_empty_boundary_fails` are the numeral facts $2<3$ and $\lnot(2<2)$. |
| Rival 1 (Rival A) | `no_signed_valuation_readout` and `no_signed_fValue_readout`, explicitly "not a refutation of the unrestricted Rival 1" | **Cut only for the restricted class.** Any readout that factors through the full valuation profile identifies `1` and `-1`, because every valuation forgets the unit `-1`. Any readout through `fValue` identifies `P` and `-P`. This is the prompt's "valuation-only realization of Rival 1". Both theorems are correct and elementary. They say nothing about extensions with finite modifications that do not factor through these data, and the return does not claim that they do. |
| Rival 2 (Rival B) | Docstring of `sign_obstruction_summary` at return L590 to L595: "Rival 2 remains undecided by this file" | **Undecided.** The file supplies neither the four size comparisons nor a forced signed pairing. |

**What the return adds to the seed and proves.** All of these hold in the diagnostic copy.

- Valuation laws for Mathlib's canonical `ValuationSubring.valuation`: multiplicativity, the bound through integral multiples, the ultrametric inequality, insensitivity to sign, and the quotient criterion with its falsifier at denominator zero.
- The Gate A falsifier `exists_counterexample_without_key_hyp` for the seed's `unitMultiples`. Its companion `exists_nontrivial_satisfier` is seed text.
- `axes_not_additive_subgroup`, built on the seed's `axes_miss_sum`.
- The rank-one matrix facts `tensor_square_coordinate_determinant`, `rank_one_equations_impossible` and `square_matrices_miss_sum`.
- `pure_powers_pass`, `integral_zero`, `integral_degree_zero_one` and `logarithmic_zero`.
- The vacuity lemmas `no_extending_ring_of_two_large` and `logarithmic_of_two_large` for `v 2 > 1`.
- Negation and scalar lemmas for the logarithmic and smooth-multiplier receivers: `logarithmic_neg`, `logarithmic_neg_iff`, `regularOn_smul`, `smoothMultipliers_mul_from_base` and `smoothMultipliers_neg`.

**What remains open, as the return itself says.**

- The literal tensor test on ℚ(s,t). Only `pure_powers_pass`, for the two pure powers, is proved. In the return's words, "the derivation evaluations on Q(s,t) are not constructed here".
- A nonvacuous finite place: only the vacuity when `v 2 > 1` is proved.
- The wild-rate identification: `wild_rate_arithmetic` checks only $3-4\cdot\tfrac54=-2$, $3-4\cdot\tfrac34=0$ and the two matching inequalities.

**Disposition.** The return's own accounting at L38 to L45 and its comments at L563 to L623 are accurate. Every open point is labelled open, and no weaker declaration is presented as a gate. Under the Pure-Mathematical Filter Rule of the prompt, the obstructions in the file count only against the coordinate-axis and matrix models they formalize, not against the common construction on the literal receivers. As a deliverable, the return fails. It does not compile verbatim, and even repaired it meets none of the four gates, $D-P$ is negative and neither comparison is tested. Had it compiled verbatim, the precedent of #85 would apply to its proved lemmas. #85 was a partial return that declared none of its three locked exports, and Audit #28 rated it `QUALIFY`. [Filter rule](web_ui_prompts/prompt_w15r_6p3_6pro_lane_a_unified_adelic_pseudonorm_lean.md#L39) · [Audit #28, #85](../wave-12/gateb_lean_audit_w12_m84_m86_fable.md#L13)

## 11. Generating components

[computed] The Audit #29 component computation was run again on the 41 archive files at this pin, under four variants:

- the recorded graph;
- R9 omitted;
- R8 omitted;
- kernel-proved whole-file arrows only.

Every variant gives `31` generating components. The generators reach all `41` files, `31` are irredundant and `31` are forced.

Two proposed rules were tested hypothetically:

- The Fueter–Pólya rule `{PolynomialValues, BombieriLangConjecture, EffectiveSubspace} → FueterPolyaConjecture` gives `30` in each variant in which it was tested.
- The edge `SharpMordellConjecture → AbcInequalityRationals` also gives `30` in every variant. It removes `AbcInequalityRationals` from the generators.

Neither rule is a theorem. The first needs `BoundedPencilSections` and the polynomial-shear residual, and the second fails at the constant. The count at the pin therefore stays at **31**. This agrees with both author reports. [Author, #89](../wave-12/astra_w12_fueterpolya_4of5_lean.md#L25) · [Author, #90](../wave-12/astra_w12_p1_sharp_mordell_to_abc_lean.md#L34)

**A textual false positive.** The textual census in the same script reports one joint arrow `{BombieriLangConjecture, PolynomialValues} → EffectiveSubspace` in #89. The cause is that its regular expression reads the first three `Statement` names of the chain in `joint_of_pencil_sections_and_shear`. That chain is `PolynomialValues.Statement → BombieriLangConjecture.Statement → EffectiveSubspace.Statement → FueterPolyaConjecture.Statement`, behind the two module hypotheses `BoundedPencilSections` and `ShearRestricted`. The kernel arrow scan of [section 5](#5-independent-kernel-inspection) and the consumer's `#no_stored_proof` searches find no such arrow. [The theorem](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L524-L528)

## 12. Corpus: 90 of 90

[computed] The pin tracks 90 modules under `attacks/lean_direct/`, with `99,670` lines and `14,439` stored declarations. Those are the 88 certified modules (`94,636` lines and `13,846` declarations) plus #89 (`537` and `83`) and #90 (`4,497` and `510`). All `88/88` rows of the Gate-B ledger v16 match the pinned blobs in path, line count and SHA-256, and the ledger's declaration column sums to `13,846`. The two pinned modules missing from the ledger are #89 and #90, which pass here. Every module tracked at the pin is therefore covered by a Gate-B audit whose compilation, kernel replay and stored-declaration gates pass. *Ledger* *(private archive)*

The total carries three qualifications.

1. Eight `maxHeartbeats` commands in seven earlier modules exceed `1600000`, so 83 of the 90 sources meet the cap.
2. The specification qualifications of the individual audits stand. For #89 and #90 they are the title qualifications stated in this report.
3. This audit compiled #89, #90 and six helpers. It verified the other 82 modules by the ledger digests of earlier audits.

The W15R-6P3 return is not a tracked module and is not counted. The count is for the pin. [Section 14](#14-receipts-timings-and-repository-state) describes a module added after it.

## 13. Observations

1. **Seed trap.** The prompt's compiled seed opens `WeierstrassCurve.Affine` at the level of its namespace `W15R`, so the `open` stays in force until `end W15R`, the file's last line. The prompt then says "Continue in the same file, or reproduce each retained lemma there". Any later use of `Ω[K⁄k]` in that namespace fails to parse. A future seed could open this namespace in a `section` or use `open … in`. The trap is in the seed, but a live compilation would have exposed it, so it does not excuse the return. [Instruction](web_ui_prompts/prompt_w15r_6p3_6pro_lane_a_unified_adelic_pseudonorm_lean.md#L117) · [Seed line](web_ui_prompts/prompt_w15r_6p3_6pro_lane_a_unified_adelic_pseudonorm_lean.md#L223)
2. **Size typo in Audit #26.** The table of Audit #26 gives `1,562,096` B for #82's rebuilt object. The digest it prints, `d6687904…`, is correct, but the size of that object is `2,360,752` B. The figure `1,562,096` is the size of `SharpMordellConjecture.olean`. [Audit #26, object row](../wave-12/astra_gateb26_audit_fable_m82_smoothcurve.md#L28)
3. **Path-dependent archive object.** `PolynomialValues.olean` stores its source path, so its digest differs between the toolkit run and a relative-path compile. Downstream objects do not. Digest comparisons should treat this one archive object by its downstream effect.
4. **`#must_fail theorem` is blind.** With Lean `4.34.1`'s asynchronous elaboration, a failing theorem body is reported after the `#must_fail` command has finished, so `#must_fail theorem` passes vacuously. Controls should use `example` with `_` placeholders. The consumer driver of this audit detects the vacuous case.
5. **Toolkit default.** The tracked toolkit still generates `set_option maxHeartbeats 0` in its audit command, as Audits #27 to #29 noted. This audit changed it in memory only.
6. **Runtime exceptions in audit tooling.** In Lean `4.34.1`, `try … catch` in meta code does not catch runtime exceptions such as `maximum recursion depth has been reached`. `tryCatchRuntimeEx` does. Without it, one hard `isDefEq` comparison stopped the first walker run on #89. Tools that compare types by definitional unfolding should catch these exceptions and report the comparison as undecided, as this audit's walker and consumer prelude now do.
7. **Wiki statements now superseded.** Several pages say that #89 and #90 "await" batched Gate B #30, or that it is pending: `08-lean-inventory.md` (opening paragraph and the section "Batched Gate B 30 pending"), `09-open-problems-queue.md`, `01-executive-summary.md`, `01-dependency-graph.md`, `10-verified-building-blocks.md` (B280 and B282) and `INDEX.md`. This audit agrees with the author-evidence rows on those pages, and both modules now have an independent Gate-B audit. The inbox entry proposes the updates.

## 14. Receipts, timings and repository state

**Timings (UTC, 2026-12-11).** Times marked "receipt" are the modification times of the receipt files. The other times are recorded start times.

| Stage | Start | Duration |
|---|---|---|
| Custody snapshot before the first run | 05:54:22 (receipt) | under 1 s |
| Step A, verbatim compile with three archive builds | 05:54:32 | `49.0` s (`34.408` + `4.772` + `4.835` + `4.951`) |
| Mandated toolkit run, 8 modules and 9 archive files | 05:56:40 | `324.197` s |
| Step A, toolkit route, alongside the toolkit run | 05:57:00 | `25.408` s, of which compile `5.06` s |
| Diagnostic copies d1, d2 and d3 | 05:58:46, 06:02:14 and 06:04:10 (receipts) | d3: compile `5.007` s, replay `3.834` s, audit `6.4` s |
| Walker, two earlier runs, kept | 06:03:08 and 06:05:50 (receipts) | not used |
| Walker, final runs on #89 and #90 | 06:08:04 and 06:09:33 | `35.603` s and `41.298` s |
| Consumers, attempts 1 and 2, kept | 06:19:52 to 06:23:22 (receipts) | not used |
| Defective control, toolkit and walker | 06:21:38 and 06:21:57 | `17.561` s and `11.519` s |
| Hygiene scan | 06:21:48 (receipt) | under 10 s |
| Consumer #89, attempt 3, with its fresh builds | 06:22:25 | `82` s |
| Consumer #90, attempt 3, with its fresh builds | 06:24:56 | `139` s |
| Custody snapshot after the Lean runs | 06:27:50 (receipt) | under 1 s |
| Components and the hypothetical edge | 06:30:58 and 06:31:41 (receipts) | under 40 s each |
| Custody snapshot before writing, elliptic check and notation probe | 06:51:48, 06:54:15 and 06:55:02 (receipts) | under 40 s each |
| Class probe | 07:14:41 | `23.836` s |
| Ledger check and the three custody snapshots before publication | 07:16:26, 07:16:42, 07:26:27 and 07:37:02 (receipts) | under 5 s each |

**Receipts.** Every digest below is SHA-256 over a file kept outside the repository.

| Receipt | SHA-256 |
|---|---|
| Custody before / after the Lean runs / before writing / before publication at `2ad7dc8` / at `9e0cb89` / at `d5eb131` | `b6e4163e767c98256458de3d3eccd9252eeb11eb59f3a8f3409a114bd8efeb77` / `e135e33f2cbe5a59557f3ce7e4d2dae86b759e032c7820caf42bd56a332d22a6` / `52ccc7bd9bbeba446b1da7d29b8cecccf3ca1de4236eb2f40f72da2d9b85e508` / `b06bb35d7e8fbcdc54a2b5738a93da647320aabb537a5aae1ffe54bea3aae06c` / `c5a32014d514c824dffedca4d1ab954ca48a3ac59349889358308035c67b3d0a` / `c7042f03ae9de3ada8a2cef7753975c3eb4f40f35d7d45d56c5222c00fa348cc` |
| Step A receipt / verbatim compile log | `626d914dde9322898a0d00c18d316acbcfa8f3b2662086f8abf1c3c61ccf6ec3` / `0673323206fe0cb222a39313eb9aac04bbab5ac1596f19656b970fab4d54271f` |
| Diagnostic receipts d1 / d2 / d3 | `4488b7e675dd5e80894c2f828cf6c6385e8ca81cc0ac1531af2ebbe04e223d88` / `bfc1d90e47b54832f8cfd0218cd7fc39c538402ee2a90cbe5a456b9984b4632d` / `d82f58667f02b9507a76eb53927b064f1336cc50cd3621f9432ff47a03dafdce` |
| Diagnostic diff / notation probe output | `ca4b4194b327f5ed6eb7b8486767c40a42d8516d98412f06ad36b3719fa5d91a` / `23aeb162eaf6c0c42412bc527881508de14644762384fb73a29b9e3b128d1c85` |
| Toolkit run and its metadata | `e3ec1d9e8626ed161b8a5166714dc934131cab7f074e2787205ecd0f644e29ee` / `01e47e73e9f2d03c358413e0f79c08a663d686979bc6cbb8884b37814f61f7f4` |
| Defective control, toolkit and metadata | `fb6e8e4f9e4324b610289606488a2f42b5aa67679191eb7a76d5f2dfa0555e20` / `c2ee32608ea85b6627fd3608214fa58fba6515c775e253b51c497c8dd22674f8` |
| Walker #89 / #90 / defective control | `497c6e9a0b05316c13b1c147c68b6ddbaf01ba36e01c7d7ec90472814984ab6e` / `c3f93f3ec300e4e630496e9ddebfdfc9ae8eda82828365b6d7858e8901ab8142` / `c153d4dd8083ff6a455c6ee2074700e8898bb9e258232ab3b32acae24bdde06c` |
| Consumer receipts #89 / #90 | `9a673007fab86d6cab4cfcc816965929d6fc821ab0fba6ae7e4813dd072175e4` / `3b72d60953ed88eb7ee3dcdbb47698a225e061ff20880478505afc3dbc37b814` |
| Hygiene scan / components / hypothetical edge | `1b9f3102ad72bca0586cc5854763f38a6910df5b2d9492b8d98945096b746f08` / `88a2deff32e35237acb53f400c2a8ce055795bfe557741a2b6f6452ed7791e69` / `e907b5b8c33a7c4ccb283dffc3648eb16edf5797560505b9df3f223139b8ef4c` |
| Exact elliptic arithmetic / class probe / ledger check | `80df25cdac2e4a252e43aa67bca0f534f8cb794abe106c42060aa50da1c1c4d2` / `fa248fd64fcbc29617dd018a422d7db6511d0727b286ce2e85e0a2121f662ac9` / `7caaeb9e7d5e73b01ccb2c15a1c42f9a551efe446842c73749a77332318c5b63` |

**Scripts.**

| Script | SHA-256 |
|---|---|
| Custody snapshot | `879bfa438159b587963fdfa2361d5a9ab75e1cb3332d82c62fa0094cd0b7e4f2` |
| Step A driver | `c79339310acafaafdca580709eade13ae2d5e6528df4702a497c3f02822fb189` |
| Diagnostic builder / diagnostic compiler | `6fd3e61f9ac03c4d05418ce4311f4353d87d1ffcad208fefe8620dcb3c4adaf0` / `98c67f1194fba75752ec4536c6a4e4225ac9aeb3d8f396a950b31ed84b7571fa` |
| Toolkit drivers, pinned tree / control directory | `0937b63b7f6291b71433cf36b46c7704574905a91482e511da8c21b40925d316` / `8d1e084c5006c35ec137f92681069e1195c226e59e8d480881561d2b58606b41` |
| Walker / its Lean template | `fdee1cda61fc8f2baebb0971dad985839e8aea707e24a23655e6c19f6c6d5fae` / `c386e9657a36b2b898d2ce0ca38a4df5092166fd4ce2af1729eab3e31a7d4f36` |
| Consumer driver / prelude / #89 template / #90 template | `c28a946c31e73718e5faf44f5c73b841b7ea876247747fc7cb94729948b3e16b` / `58c6d3e15ee7e2206b4bfd18c323743edbb424f65aed7609c9b38aad271e1843` / `6973af2044e61028cdb5800b1fe8c6f7a20e69141a56fac8b4bf28cd06d969b9` / `d63158b9926015f41f1b1be0c389bafdd314c03990c2605b2773c1d5ad51ec32` |
| Hygiene scanner / components / hypothetical edge | `ed05fa0bf1d17d66dce0c21f2fae8c9d33cdfeeb28a7f0523b26abe4b40eafb1` / `eaabb7e474ef600aad3187df03ddf8a310e8af96681d54eec60c314c4230e888` / `6742f898dd8d4f178559cf986f74f5c8d5a21ccebb4c0da683e154b0ccf35123` |
| Ledger check / deliverable checker | `436b416a819e0b884c4083f15b7b2643ade43b00f9b2b0206390519f15e7cbfa` / `4d3968cb3460b6c9cf1c67f9ad5c4554005b942ee9c48b64fc8d2d5651812bb1` |

**Repository state.** At the start the repository `HEAD` was the pin. While this audit ran, eleven commits landed on top of it: `00aeb5a`, `9daacd5`, `a4a4fe9`, `8fc0467`, `e524ad0`, `820c2c5`, `30a447f`, `2ad7dc8`, `9e0cb89`, `4f43998` and `d5eb131`. Together they change 26 files:

- `PLAN.md` and `STATUS.md`;
- one timestamp proof;
- the Lane E Stage-2 adjudication with its check script, and the Lane E synthesis;
- the Wave 16 attack plan, its review, and the W16-6P1 and W16-6P2 prompts;
- the Wave 13 Swarm Audit B and the Wave 15R Audit A of W15R-01 to 05, each with its check script;
- a Wave 16 Lane A module with its consumer and author report;
- the Calibration Atlas, its checker and the public export script;
- five inbox entries.

None of these is an audited path. The custody snapshots at `2ad7dc8`, `9e0cb89` and `d5eb131`, taken just before publication, match the first snapshot in every audited byte. Some of the new files mention the two modules. `STATUS.md` summarises the authors' claims for #89 and #90 and lists Gate B #30 as pending. Audit A notes independently that $\mathrm{ack}(4,n+5)$ already exceeds `tower 3 (12n+90)`, which is consistent with [section 9](#9-module-90). No new file reports a compilation of the W15R-6P3 return.

**A module added after the pin.** Commit `4f43998` adds a 91st module under `attacks/lean_direct/`, `Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean`, with its consumer, author report and inbox entry. It imports #90 directly, and its author report records the source and object digests of #90 that this audit measured. The author report states that one valuation-ring construction gives the four archive tests on their intended inputs. Its theorem table covers the four archive predicates behind the export gates of the W15R-6P3 prompt: `IsIntegralForm`, `IsLogarithmic`, `IsDivisorialForm` and `smoothMultipliers`. This audit did not examine that module. It has no independent Gate-B audit yet, so the current tree stands at 90 of 91. [Author's claim](../wave-16/astra_w16_lane_a_dlog_cone_unification_lean.md#L3) · [Theorem table](../wave-16/astra_w16_lane_a_dlog_cone_unification_lean.md#L9-L15) · [Recorded #90 digests](../wave-16/astra_w16_lane_a_dlog_cone_unification_lean.md#L58-L59)

**Privacy.** The deliverable checker scanned this report and its inbox entry for absolute paths, host and account names, email addresses and UUIDs. The only UUID allowed is the directory of the return named in the brief. The scan found `0` hits.
