# Stage-B Gate-B Audit #24 · Modules #77, #78, #79 · `32 → 31` generating SCCs

**Auditor:** Fable 5.2 (max), independent cross-family Gate-B Lean 4.34.1 and specification auditor. All three candidates were written by the GPT family (Astra; `6 Pro`). **Pin:** `c5e8720741a91cfa4da097db696bc24f65e31cef`. **Date:** 2026-12-11 (Asia/Bangkok).

## Verdicts

| Item | Gate-B mechanical | Specification | Tag |
|---|---|---|---|
| Module #77 [Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean) | **`PASS`** | **`PASS`** for all 36 headline theorems as stated. Against Fable's original wording, R5a and R5c are **`QUALIFY`**, exactly as Astra's own table reports. | `[lean-direct]` |
| Module #78 [DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean](../lean_direct/DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean) | **`PASS`** | **`PASS`**: literal `EffectiveSubspace.Statement → FueterPolyaExplicit.Statement` | `[lean-direct]` |
| Module #79 [DirectArrow_W11_Dedekind_ERH_SplittingFields.lean](../lean_direct/DirectArrow_W11_Dedekind_ERH_SplittingFields.lean) | **`PASS`** | **`PASS`** as a conditional reduction. It is not an arrow between archive files and does not change the component count. | `[lean-direct]` |
| `32 → 31` generating SCCs | n/a | **`CONFIRMED`**: 31 irredundant, forced generating components over 41/41 files | `[computed]` over `[lean-direct]` arrows |

No finding blocks certification. Nothing was rejected. The qualifications and the out-of-scope observations are listed in [section 10](#10-observations-and-qualifications).

## 1. Scope and method

[computed] Everything in this report was recomputed by this audit from the pinned sources. No number is copied from a candidate's self-report, and where a self-reported number was compared the comparison is stated. The toolchain is Lean `4.34.1` (`5045d0056413266e57c625dcd7c365b10e377c52`) with Mathlib `v4.34.1` (`d13f23b723b8a846827a245b89c10fc7d3f11612`), driven through the tracked toolkit *lean_4341_toolkit.py* *(private archive)*.

The audit ran six independent layers:

1. byte custody of the archive, the candidates and their source documents, before and after all runs;
2. the mandated unchanged `compile --timeout 240` run per candidate (compile, `leanchecker -v` replay, stored-declaration axiom audit);
3. an independent kernel inspector, written for this audit, that re-derives every count without the toolkit's audit code;
4. Gate-A v3 fresh consumers and adversarial negative controls, compiled in `tempfile.TemporaryDirectory()`;
5. a kernel-level scan of all 79 pinned modules for whole-file arrows, and an independent recomputation of the hypergraph;
6. a full recompilation, replay and audit of the 79-module corpus for the census.

All working files, objects and logs were written outside the repository. This audit created exactly two repository files: this report and one wiki inbox entry. It ran no `git commit`, no `git push` and no shell `rm`.

## 2. Custody and SHA-256 receipts

[computed] The source TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` (`346,624` B, `41` regular members, all `.lean`, one directory entry). It was read in memory and never extracted. All `41/41` files in [statements_only/](../../statements_only/statements_only/) (`7,424` lines, `314,896` B) are byte-identical to their TAR members and to their Git blobs, before and after all runs. The SHA-256 of the sorted inventory (one line `name<TAB>sha256` per file) is `1ebeaff7def9bf84b9a34c2c96b91c24495a208fdb82042fd36c6a631174c336`.

| Object | Lines / Bytes | Git blob at the pin | SHA-256 |
|---|---:|---|---|
| Source TAR, read-only | `41` files / `346,624` B | not tracked | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| [BogomolovMiyaokaYau.lean](../../statements_only/statements_only/BogomolovMiyaokaYau.lean) | `331` / `15,849` B | `b0fb98087bd7e1a769151befeaa359f63ef9c19a` | `260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70` |
| [BombieriLangHeights.lean](../../statements_only/statements_only/BombieriLangHeights.lean) | `428` / `19,290` B | `47c221f568fb9807ffc97f68a4d59bfcc3c6f4ca` | `4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d` |
| [DedekindConjecture.lean](../../statements_only/statements_only/DedekindConjecture.lean) | `26` / `848` B | `c741d2bbd560d11e56419992eabd14a05a3d25c1` | `80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4` |
| [EffectiveSubspace.lean](../../statements_only/statements_only/EffectiveSubspace.lean) | `77` / `2,929` B | `d8bac596e7258b928c189842cb234cb181e6bb5d` | `6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7` |
| [ExtendedRiemannHypothesis.lean](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean) | `16` / `452` B | `ed7830689d0f948e1b8ace711a2c34d077c04fdb` | `babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f` |
| [FueterPolyaExplicit.lean](../../statements_only/statements_only/FueterPolyaExplicit.lean) | `21` / `548` B | `96b2a1b36c424131716ec4b043b78e5b6735cccc` | `86a32ddbafe5c734f6c135d3c512ee8f8b90f5101b6bbc52ee867118e7df6849` |
| [SharpMordellConjecture.lean](../../statements_only/statements_only/SharpMordellConjecture.lean) | `787` / `38,340` B | `dd730bc8aeb5dad4ced657cab9d7f43f70040e48` | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` |
| Module #77 [source](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean) | `5,428` / `276,267` B | `b4a9b732a79f6673c6cf4056bb16bcbef91937d0` | `6df8f7e1466d3b122ac98e3caeabacf2ef3922604ba77fe539244f7ae8d62df7` |
| Module #78 [source](../lean_direct/DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean) | `2,025` / `91,793` B | `e4860b77efce8feb016bc4602b5958227972e284` | `ef17c856da1d1fe8fbf499bb4c32f1873aea2df85557fdd44ee5b6aaf2215b90` |
| Module #79 [source](../lean_direct/DirectArrow_W11_Dedekind_ERH_SplittingFields.lean) | `387` / `16,334` B | `4c2dff8bd5239beb53723fa93c67e3f288686cb4` | `e3bca13e51405189a98e3c6bf849385b0c30ac1a0e932e9a504935af486f28d9` |
| Astra's report for #77, [astra_w10_fable_isdisc_t3_reconciliation.md](../wave-10/astra_w10_fable_isdisc_t3_reconciliation.md) | `98` / `19,234` B | `cdc4842c97051cf6d68b410a7cf2d0a4f8a2545d` | `703d021ae760658ec21e31e4550f80c84f6b18621e4670c0f0b2f49c85894373` |
| Prompt W11-01, [prompt_w11_01_6pro_graph_collapse_1_lean.md](web_ui_prompts/prompt_w11_01_6pro_graph_collapse_1_lean.md) | `163` / `13,284` B | `f7d457f8e978b5e2642a8e8969f3e6073f3d5ef5` | `3f1f6acc87cd1b3f9be1a47705798766c481c7d2f282a3fb0cbefc94479082cf` |
| Prompt W11-02, [prompt_w11_02_6pro_graph_collapse_2_lean.md](web_ui_prompts/prompt_w11_02_6pro_graph_collapse_2_lean.md) | `199` / `11,982` B | `c10af350b456b7a0d35d2dc948e6a78efdbdae92` | `10fc33cb349b43143fc7d6da0a792eee186a27b7549ea7477e74b0d52b3c238d` |
| Toolkit *lean_4341_toolkit.py* *(private archive)* | `943` / `44,486` B | `41455dba55010d3e1eada55031b4af26b6d72a8f` | `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9` |

The three candidate digests equal the digests in the audit brief. The before and after snapshots of all rows above are identical.

**`HEAD` moved during the audit.** [read] By the time this report was finalised, concurrent work had added eight commits on top of the pin (`bba53f9`, `64bf3cf`, `cd5759a`, `3ce5ef6`, `f3ca309`, `4d637a7`, `0542c18`, `8442c06`). They add two further modules under `attacks/lean_direct/` (Module #80 and a genus-two module), which are outside this audit, and touch none of the files in the table above. Every corpus-wide step therefore reads the pinned tree (`git ls-tree`, `git cat-file`) and not the live index. At the final check all 79 pinned module blobs, the 41 archive blobs and the toolkit blob were byte-identical to the files in the working tree.

## 3. Mandated unchanged compiles, replays and axiom audits

[lean-direct] Each candidate was run unchanged with `python3 tools/lean_4341_toolkit.py compile --timeout 240 --out-dir <run directory outside the repository> attacks/lean_direct/<module>.lean`. The `--out-dir` option only moves the outputs.

| Module | Compile exit / s | Errors / warnings | `leanchecker -v` exit / s | Axiom audit exit / s | Stored declarations / theorems | `sorryAx` | Custom axioms | Archive `.statement` dependencies | Positive `sorryAx` controls | Tag |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| #77 | `0` / `52.683` | `0` / `0` | `0` / `12.036` | `0` / `12.617` | `723` / `632` | `0` | `0` | `0` | `3/3` | `[lean-direct]` |
| #78 | `0` / `39.754` | `0` / `0` | `0` / `6.698` | `0` / `10.769` | `155` / `152` | `0` | `0` | `0` | `2/2` | `[lean-direct]` |
| #79 | `0` / `6.433` | `0` / `0` | `0` / `5.578` | `0` / `9.070` | `44` / `38` | `0` | `0` | `0` | `2/2` | `[lean-direct]` |

| Module | `.olean` SHA-256 | Replay log | Archive imports |
|---|---|---|---|
| #77 | `1f0e7b4173c75b0f62708db67e457d8bd72bd992c765c4c307bd3c0a17f0cd92` | `replaying Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow` | `BombieriLangHeights`, `SharpMordellConjecture`, `BogomolovMiyaokaYau` |
| #78 | `184228f9263d169a0d8c5908b449475b89b074f4c60f67b71cde69f1b1e8d3e8` | `replaying DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit` | `EffectiveSubspace`, `FueterPolyaExplicit` |
| #79 | `18d64210520d36a0f2e0850c1713bde0224cd153635eab25cdeb129424f77481` | `replaying DirectArrow_W11_Dedekind_ERH_SplittingFields` | `DedekindConjecture`, `ExtendedRiemannHypothesis` |

The object digest of #77 equals the digest in Astra's report, so the build is reproducible bit for bit. Astra's timings there (`75.380` s, `15.437` s, `16.434` s) are from a different run and are not used here. [Astra's kernel table](../wave-10/astra_w10_fable_isdisc_t3_reconciliation.md#L71-L91)

## 4. Independent kernel inspection

[lean-direct] A separate inspector, written for this audit, imports each compiled module in a fresh file and walks `env.header.moduleData[idx].constNames` with exporting switched off. For every stored constant it runs `Lean.collectAxioms`, issues a real `#print axioms` command and parses its output, records kind, privacy and definition safety, and computes the transitive constant closure. It tests the closure against all 41 archive `.statement` placeholders by name and runs the positive control on every imported placeholder.

| Check | #77 | #78 | #79 |
|---|---:|---:|---:|
| Stored declarations (theorems + definitions) | `723` (`632` + `91`) | `155` (`152` + `3`) | `44` (`38` + `6`) |
| Private / public | `437` / `286` | `3` / `152` | `0` / `44` |
| Axiom set `{propext, Classical.choice, Quot.sound}` | `527` | `120` | `36` |
| Axiom set `{propext, Quot.sound}` | `47` | `23` | `7` |
| Axiom set `{propext}` | `131` | `12` | `1` |
| Axiom set `∅` | `18` | `0` | `0` |
| `sorryAx` / custom axiom declarations | `0` / `0` | `0` / `0` | `0` / `0` |
| `#print axioms` agrees with `Lean.collectAxioms` | `723/723` | `155/155` | `44/44` |
| Transitive closure, constants | `89,075` | `63,477` | `58,949` |
| `sorryAx` in the closure | no | no | no |
| Archive `.statement` placeholders in the closure, of 41 tested | `0` | `0` | `0` |
| Archive constants used | `232` | `15` | `5` |
| Positive controls (placeholder shows `sorryAx` in both methods) | `3/3` | `2/2` | `2/2` |
| `unsafe` declarations | `0` | `0` | `0` |
| Imported modules | `11,269` | `11,268` | `11,268` |
| Inspector exit / s | `0` / `27.626` | `0` / `23.364` | `0` / `22.355` |

The inspector and the toolkit agree on every shared count. The in-file `#print axioms` lists of the candidates cover `83`, `106` and `35` names; the two exhaustive audits cover all `723`, `155` and `44` stored constants.

**Two `partial` companions in #77.** Module #77 stores two constants whose safety value is `partial`: the `_unsafe_rec` companions that the compiler generates for the private well-founded definitions `E0.flexCoeff` ([L1738](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L1738)) and `WeierstrassModel.implicitCoeff` ([L3177](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3177)). Nothing refers to them. The closure seeded with the `721` safe constants has `89,073` constants, contains neither companion and contains no `sorryAx`. They are compilation artefacts and carry no logical weight.

## 5. Source hygiene and options

[computed] The 79 pinned sources were scanned with comments and string literals stripped. There are `0` occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `unsafe`, `partial def`, `implemented_by`, `@[extern]`, `native_decide`, `ofReduceBool`, `opaque`, `skipKernelTC` and `@[csimp]`. Every file ends with a line feed and contains no carriage return.

| Module | `maxHeartbeats` | Other options and attributes |
|---|---|---|
| #77 | `1600000` once ([L16](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L16)) | `autoImplicit false`, `relaxedAutoImplicit false`; `21` `local instance` lines, only `CharZero ℚ⸨X⸩` and `Algebra ℚ ℚ⸨X⸩ := HahnSeries.powerSeriesAlgebra ℤ ℚ` |
| #78 | `800000` thirteen times, `1600000` once ([L386](../lean_direct/DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean#L386)) | `exponentiation.threshold 768`; five `attribute [local irreducible]` on the archive's `singleBound` |
| #79 | `800000` once ([L24](../lean_direct/DirectArrow_W11_Dedekind_ERH_SplittingFields.lean#L24)) | one `instance boxNumberField` ([L76](../lean_direct/DirectArrow_W11_Dedekind_ERH_SplittingFields.lean#L76)), a proposition-valued `NumberField` instance |

All heartbeat values in the three candidates are positive and at most `1600000`. None of the options or attributes can change a kernel type. The local instances of #77 cannot alter an archive predicate: each archive predicate carries its own instance arguments, the kernel checks them, and the fresh consumer of [section 7.3](#73-module-77) restates all headline theorems with no local instance at all.

## 6. Integrity of the archive objects

[lean-direct] The toolkit compiles candidates against a shared cache of archive objects, so the cache was checked against the TAR. It holds `40` archive objects (`EffectiveShafarevich` is absent and nothing imports it). For `40/40` the recorded source stamp equals the SHA-256 of the TAR member, and for `40/40` the cached source copy is byte-identical to the TAR member. The seven archive modules imported by the candidates were rebuilt from TAR bytes in fresh temporary directories. Each rebuild exited `0` with `0` errors and is byte-identical to the cached object.

| Archive module | Rebuild s | `.olean` SHA-256 (fresh build = cache) |
|---|---:|---|
| `BombieriLangHeights` | `23.546` | `4c9ca16123cb907b67f0fd17e5afffc75226be051ba7c29ce1122240222951d0` |
| `SharpMordellConjecture` | `26.860` | `bef694527e0183b9bd8b06af951e677da1bf7b3a138f593720c00ad1a0c111b8` |
| `BogomolovMiyaokaYau` | `23.725` | `fff087daa6603644c2ef05c9470a55a85fe5a4078ba362c78d7e7629f60c0541` |
| `EffectiveSubspace` | `22.610` | `1a07347bac4b91f629e8f3a7f8d049e5af915b1c7a09c0596124cc2507262149` |
| `FueterPolyaExplicit` | `10.048` | `5ce15f0034f5cf8ab18dd8b43179b3a9a3f2db20018ffd51077b47c54e7d7b2d` |
| `DedekindConjecture` | `9.877` | `d741c444597d86d9933b7f0e8cea9e677e892e78e4bc6bf0d467726ed5605f88` |
| `ExtendedRiemannHypothesis` | `9.650` | `d1d782acf246344d858137d9e624014438dcd53d45e51630183850081692f5ea` |

## 7. Gate-A v3 fresh consumers

[lean-direct] Each consumer is a new file. It was copied into a fresh `tempfile.TemporaryDirectory()`, compiled there against the unmodified archive objects and the object from the mandated compile, and replayed with `leanchecker -v`. A consumer has two parts. The meta part inspects stored kernel `Expr` values with `env.checked.get.find?` and compares them by `==`. The theorem part restates results with zero extra hypotheses and no local definitions. Each negative file contains only statements that must fail. Its run passes only if every control block produces an error and no error lies outside a block.

| Consumer | Lines | Source SHA-256 | Compile exit / s | Errors / warnings | Replay exit / s | Result |
|---|---:|---|---:|---:|---:|---|
| `GateA78.lean` | `183` | `3efba638031d4511f62b07b67e2525ad0335bbc0dfe7e61220ee1a9dd9bde25b` | `0` / `10.480` | `0` / `0` | `0` / `12.392` | 8 audited theorems and one auxiliary lemma; literal checks all true |
| `GateA78Neg.lean` | `46` | `47b44da0b1bd5103fe34d36f39932e13da0694568f6aa11448d0677737aab861` | `1` / `7.198` | `7` / `0` | not run | `7/7` rejected |
| `GateA79.lean` | `277` | `4e523b281e70c4cdf867b0139e205ad6b3d0cf6fe9da5528c12693fdda9ae8ab` | `0` / `9.735` | `0` / `0` | `0` / `6.902` | 13 theorems; literal checks all true |
| `GateA79Neg.lean` | `63` | `cf01325b6fe0e0e54dc31de4855899a9f56c7846f2008463caa7148684fb3a88` | `1` / `7.164` | `8` / `0` | not run | `8/8` rejected |
| `GateA77.lean` | `407` | `f70ca6139f05215dd7f0b5dbafe84632d8dee2386384330a129f9dbd2119f688` | `0` / `14.504` | `0` / `0` | `0` / `10.554` | 38 theorems; literal checks all true |
| `GateA77Neg.lean` | `130` | `8a1f354c7bbf547f6890a6d13951ba3a4f5240cafa48d8f93e378580d5c30c77` | `1` / `9.617` | `16` / `0` | not run | `16/16` rejected |

The consumer sources stay outside the repository, as the brief requires; their digests are recorded for provenance. The three positive consumer objects have SHA-256 `31131a60bd1833e82c340b8b17dc00520ce1288b17497b0689f5a550c747d1b5` (#78), `abd13f902eada28764e701ee9f061cef9106a4c37c1478ca257a1ddf894c3ea2` (#79) and `a72a15e7321e6db70e227ce3bd908c5b3253de1eb2b61d037581a5ad293faaee` (#77). Every fresh theorem depends on axioms inside `{propext, Classical.choice, Quot.sound}`.

### 7.1 Module #78

The stored type of `W11Power.subspace_to_power` ([L1913-L1916](../lean_direct/DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean#L1913-L1916)) is literally

```lean
.forallE _ (.const `EffectiveSubspace.Statement []) (.const `FueterPolyaExplicit.Statement []) .default
```

It has no universe parameters, no other binder and no module-local constant. The checker itself was tested: it refuses the reversed arrow, a wrong premise, a wrong conclusion and the placeholder `EffectiveSubspace.statement`. This is the target locked in the prompt. [Locked target](web_ui_prompts/prompt_w11_01_6pro_graph_collapse_1_lean.md#L5-L6)

- **Conclusion, literal.** The stored value of the archive's `InjectiveFrom` equals the kernel expression elaborated from an independent restatement, and the stored value of `FueterPolyaExplicit.Statement` equals `InjectiveFrom 421`. [Archive definition](../../statements_only/statements_only/FueterPolyaExplicit.lean#L11-L17) The restatement is:

```lean
fun (z : ℕ) => ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n
```

- **Each feature is load-bearing.** Ten perturbed restatements are all distinguished from the stored value: threshold `420`, a fivefold iterate, a base-3 tower, oddness dropped, even exponents, coefficient `2`, integer pairs, swapped coordinates, a strict threshold, and the literal `420` in `Statement`. This confirms the exact threshold `421`, the sixfold iterate of `x ↦ 2^x`, the odd exponent, ordered rational pairs `ℚ × ℚ` and the coefficient `3`.
- **Premise, literal.** The stored value of `EffectiveSubspace.Statement` is the constant `EffectiveSubspace.ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound`, owned by the archive module. [Archive definition](../../statements_only/statements_only/EffectiveSubspace.lean#L61-L73)
- **Fresh theorems.** `fresh_arrow` (the arrow), `fresh_unpacked` (the arrow with the conclusion unfolded to the display above), `fresh_premise`, `fresh_pointwise`, `threshold_reached` (an odd exponent above the threshold exists, so the quantifier is not empty), `even_not_injective` and `cubic_not_injective` (the conclusion is false for even exponents and for `n = 3`, so it is not a triviality), and `module_control_agrees`.
- **Negative controls, `7/7` rejected with `Type mismatch`.** Premise dropped; arrow reversed; coefficient `2`; oddness dropped; real pairs; threshold dropped; unordered pairs.

### 7.2 Module #79

The stored type of `W11Zeta.archive_box_reduction` ([L264-L266](../lean_direct/DirectArrow_W11_Dedekind_ERH_SplittingFields.lean#L264-L266)) is literally

```lean
.forallE _ (.const `DedekindConjecture.Statement [])
  (.app (.app (.const `Iff []) (.const `ExtendedRiemannHypothesis.Statement []))
    (.const `W11Zeta.CriticalBoxes [])) .default
```

The stored type of `W11Zeta.unbounded_zero_box_reduction` ([L311-L327](../lean_direct/DirectArrow_W11_Dedekind_ERH_SplittingFields.lean#L311-L327)) equals the kernel expression elaborated from this independent restatement, and its first binder is the constant `DedekindConjecture.Quotient`:

```lean
∀ (_q : DedekindConjecture.Quotient) (S : Set ℕ), (∀ N : ℕ, ∃ m ∈ S, N ≤ m) →
  (ExtendedRiemannHypothesis.Statement ↔
    ∀ m : ℕ, m = 0 ∨ m ∈ S →
      ∃ z, W11Zeta.Regularizes (W11Zeta.boxPoly m).SplittingField z ∧ W11Zeta.Critical z)
```

Both match the results locked in the prompt, including the optional strengthening. [Locked results](web_ui_prompts/prompt_w11_02_6pro_graph_collapse_2_lean.md#L5-L25)

- **Archive definitions, literal.** The stored values of `ExtendedRiemannHypothesis.Statement` and `DedekindConjecture.Quotient` equal independent restatements of the published source, and `DedekindConjecture.Statement` is literally `And Quotient Compositum`. [ERH](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L12) · [Quotient and Statement](../../statements_only/statements_only/DedekindConjecture.lean#L10-L22) The comparison is up to alpha-equivalence and re-inlining of the auxiliary `_proof_n` constants into which Lean abstracts proof terms embedded in a stored definition (here the `Nat.AtLeastTwo` instance of the numeral `2`).
- **Module-local definitions, literal.** `Regularizes`, `Critical` and `CriticalBoxes` equal independent restatements. `boxPoly` equals the explicit product syntactically and by `rfl`. [Definitions](../lean_direct/DirectArrow_W11_Dedekind_ERH_SplittingFields.lean#L30-L74) · [`CriticalBoxes`](../lean_direct/DirectArrow_W11_Dedekind_ERH_SplittingFields.lean#L137-L138)
- **Perturbations, `8/8` distinguished.** Critical line `1/3`; half-plane `Re > 1/2`; no pole factor; holomorphy dropped; agreement only for `Re > 2`; boxes for `m ≥ 1` only; the archive statement without its zero clause; the quotient inverted.
- **Fresh theorems.** `fresh_archive_box`; `fresh_archive_box_unfolded` and `fresh_boxes_as_archive_body` (the right-hand side is literally the body of the archive statement at the field `(boxPoly m).SplittingField`); `fresh_quotient_only`; `fresh_unbounded_zero`; `fresh_even_boxes` and `fresh_univ_boxes` (the side condition on `S` is satisfiable, and the full index set returns the first reduction); `fresh_forward`; `regularization_unique` and `box_test_forall` (see [section 8.2](#82-module-79)); `boxPoly_unfolded`; `controls`; `cover`.
- **Negative controls, `8/8` rejected.** Dedekind hypothesis dropped; the compositum half offered in place of the quotient half (`Application type mismatch`); unboundedness dropped; the zero box dropped; critical line `1/3`; zero clause dropped; a single box; the reduction claimed as an unconditional proof of the archive statement. The other seven fail with `Type mismatch`.

### 7.3 Module #77

The meta part lists, for each of the 36 headline theorems, the archive constants and the module-local constants in its stored type. `31` of the 36 types contain archive constants. The five without are pure real or integer statements (`strict_forms_correction`, `fable_bound_vs_stable`, `area_bound`, `cubic_area`, `gcd_dvd_4096`). The archive constants that occur are `IsDisc` (8 types), `HeightLe` (7), `rho` (5), `FormsLe` (4), `PointHeightDiagonal` (4), `nestedBound` (3), `IsIntegralForm` (2), `IsPointedCurve` (2) and `SharpMordellConjecture.Statement` (1). All nine are definitions owned by archive modules (`9/9`). The only module-local constants in headline types are `E0.A`, `E0.w`, `E0.x`, `E0.y`, `E0.periodArea` and `scaleParameter`.

- **Literal arrows.** `statement_to_diagonal` ([L3082-L3083](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3082-L3083)) has the literal type `SharpMordellConjecture.Statement → PointHeightDiagonal`. The first binder of `FreyModel.primitive_triple` is literally the archive constant `PointHeightDiagonal`.
- **Archive predicates, restated.** `rho`, `IsDisc`, `HeightLe`, `IsIntegralForm` and `PointHeightDiagonal` equal independent restatements of the published source by `rfl` or `Iff.rfl`. [`IsDisc`, `HeightLe`, `PointHeightAt`](../../statements_only/statements_only/SharpMordellConjecture.lean#L44-L64) · [`nestedBound`, `PointHeightDiagonal`](../../statements_only/statements_only/SharpMordellConjecture.lean#L72-L75) · [`IsIntegralForm`, `FormsLe`](../../statements_only/statements_only/SharpMordellConjecture.lean#L88-L105) · [`rho`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L245-L248)
- **Independent projection.** `diagonal_is_a_conjunct` extracts `PointHeightDiagonal` from the archive statement as `h.2.2.2.2.2.2.2.1`, without the module.
- **The module-local objects are the intended ones.** `e0_curve : E0.y ^ 2 = E0.x ^ 3 - 2 * E0.x` holds in `ℚ⸨X⸩`, and the archive predicate `IsPointedCurve 1 E0.A` holds, so `E0.A` is a genus-one pointed Laurent algebra in the archive's own sense.
- **Fresh theorems (38).** Six restatements and projections as above; `r5a`, `r5a_e0_scale`, `r5a_e0_attained`, `r5a_e0_raw_radii`; `r5b`, `r5b_involution`; `t2_dyadic`, `t2_at_four`, `t2_three_quarters_fails`, `t2_five_quarters_exact`; `r5c_exact`, `r5c_fable_value_is_an_upper_bound`, `r5c_fable_value_is_not_sharp`, `r5c_nothing_below_exact`, `r5c_degree_one`, `r5c_degree_zero_is_empty`; `t3_two_sided`, `t3_bracket`, `t3_separation`, `t3_linear_chart_upper`, `t3_area`, `e0_curve`; `frey_from_diagonal`, `frey_from_statement`, `frey_from_statement'`, `frey_gcd`, `frey_general_model`; `r6_envelope`, `r6_tower`, `r6_integer_strict`, `r6_integer_attainment`, `r6_genus_one`. All 38 depend on exactly `{propext, Classical.choice, Quot.sound}`.
- **Negative controls, `16/16` rejected.** Fourteen fail with `Type mismatch`: ceiling `528` for `529`; `255` for `256`; finite-place exponent `3` for `4`; disc hypothesis dropped; dyadic slope `3m ≤ 4k`; the uncorrected exact exponent; lower end `528/96`; upper end `-log 3`; Frey constant `45`; radical exponent `2`; coprimality dropped; the diagonal clause claimed unconditionally; the open ray `Set.Ioi 1`; node coefficient `4`. The genus-one control fails with `unsolved goals` (`2 ≤ 1`). The control with nested level `21` aborts with `maximum recursion depth has been reached` while unfolding the iterated bound. It is rejected, but that error is not a diagnostic type mismatch, so this control counts as weak.

## 8. Specification audit

### 8.1 Module #78

**Verdict: `PASS`.** [lean-direct] The theorem is a whole-file arrow with the archive premise and the archive conclusion as literal constants. It adds no hypothesis, redefines nothing and weakens nothing.

- **The premise is used, and only as stated.** `integer_injective_from_subspace` ([L1877-L1882](../lean_direct/DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean#L1877-L1882)) obtains two analytic inputs from `EffectiveSubspace.Statement`: `variable_coefficient_three_term` ([L1216](../lean_direct/DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean#L1216)) and `quaternary_bounded_normal` ([L1845](../lean_direct/DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean#L1845)). The purely algebraic reduction `integer_injective_of_ternary_and_normal` ([L1649](../lean_direct/DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean#L1649)) then gives injectivity on `ℤ × ℤ`, and `integer_to_rational` ([L1884-L1911](../lean_direct/DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean#L1884-L1911)) clears denominators to reach `ℚ × ℚ`. The module never refers to the placeholder `EffectiveSubspace.statement`.
- **The threshold is consistent with the archive bound.** [lean-direct] [computed] The module applies the premise over `ℚ` to four linear forms in three variables and to three forms in two variables ([L888-L891](../lean_direct/DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean#L888-L891)). It proves `singleBound 3 4 1 0 = 2^(2^567)` and `singleBound 2 3 1 0 = 2^(96^76 · 2^14)` ([L30-L42](../lean_direct/DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean#L30-L42)). An independent exact integer computation agrees: the second exponent has `515` bits and is smaller than `2^567`, and `50000 · 2^(2^567) < 2^(2^(2^421))`, the third iterate at `421`. The sixfold iterate therefore dominates every bound the proof invokes.
- **No vacuity.** The conclusion quantifies over a nonempty set of exponents (`threshold_reached`), and it is false without its hypotheses: for even `n` the pairs `(1, 0)` and `(-1, 0)` collide, and for `n = 3` the module's own control gives `(-6)^3 + 3·(-1)^3 = (-3)^3 + 3·(-4)^3 = -219` ([L1458](../lean_direct/DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean#L1458)).
- **Bearing on the graph.** This is the tenth kernel-proved whole-file implication of the campaign and the only new one in Modules #73–#79. See [section 9](#9-the-hypergraph-32--31-generating-sccs).

### 8.2 Module #79

**Verdict: `PASS` as a conditional reduction.** [lean-direct] Both locked theorems bind to the unmodified archive constants `DedekindConjecture.Statement`, `DedekindConjecture.Quotient` and `ExtendedRiemannHypothesis.Statement`.

- **What is proved.** Under the quotient half of the archive's Dedekind statement, the archive's ERH statement for all number fields is equivalent to the same test on the countable family of splitting fields of the explicit polynomials `boxPoly m`, and already on any unbounded set of indices together with `m = 0`. Only `h.1`, the quotient half, is used ([L264-L266](../lean_direct/DirectArrow_W11_Dedekind_ERH_SplittingFields.lean#L264-L266)).
- **The proof is sound in outline.** [derived] The box at `m = 0` is `ℚ` itself (`box_zero`, [L140-L142](../lean_direct/DirectArrow_W11_Dedekind_ERH_SplittingFields.lean#L140-L142)), which supplies an entire regularisation of the rational zeta function. The quotient hypothesis transports regularisations upward (`extend_up`, [L44-L53](../lean_direct/DirectArrow_W11_Dedekind_ERH_SplittingFields.lean#L44-L53)). Every number field embeds in a box splitting field (`box_cover`, [L252-L254](../lean_direct/DirectArrow_W11_Dedekind_ERH_SplittingFields.lean#L252-L254)), and zeros descend from the larger field because the quotient is entire (`critical_descends`, [L55-L64](../lean_direct/DirectArrow_W11_Dedekind_ERH_SplittingFields.lean#L55-L64)).
- **Zero vacuity.** The existential `∃ z` in a box test is not a loophole. An entire function that agrees with `(s - 1) ζ_F(s)` on `Re s > 1` is unique (`unique_from_right`, [L36-L42](../lean_direct/DirectArrow_W11_Dedekind_ERH_SplittingFields.lean#L36-L42)), so the fresh theorem `box_test_forall` rewrites each box test as existence of a regularisation together with the zero condition for every regularisation. The forward direction is specialisation of the archive statement (`fresh_forward`). The boxes are not degenerate: `X^2 - 2` divides `boxPoly 2` and `X^3 - (3/2)X + 1/5` divides `boxPoly 5` ([L335-L348](../lean_direct/DirectArrow_W11_Dedekind_ERH_SplittingFields.lean#L335-L348)). The hypothesis is the classical conjecture that the quotient of two Dedekind zeta functions is entire, which is neither trivially true nor trivially false in the archive's form.
- **Scope.** The theorem is `Dedekind → (ERH ↔ boxes)`. It is not an implication between two archive files, so it adds no edge to the hypergraph. It leaves `DedekindConjecture` derived from `ArtinHolomorphy` (R6) and `ExtendedRiemannHypothesis` a generator, as before.

### 8.3 Module #77

**Verdict: `PASS`.** [lean-direct] Each headline theorem states what Astra's report says it states, against unmodified archive predicates, and Astra's own `QUALIFIED` and `REFUTED` rows are accurate. [Astra's claim table](../wave-10/astra_w10_fable_isdisc_t3_reconciliation.md#L5-L13) The table below gives the verdict on each of Fable's original claims. [Fable's claims](../wave-10/fable_meet_the_integers_core_definition.md#L163-L227)

| Claim | Kernel theorems | Verdict on the original claim |
|---|---|---|
| **R5a**, finite places | `finite_disc_invariants` ([L423](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L423)): for every finite place `v` and every `IsDisc 1 v ι μ`, `v(μ^4 c₄) ≤ 1` and `v(μ^12 Δ) ≤ 1`. On `E₀`: `finite_scale_bound` ([L1991](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L1991)), `v(ν)^4 · v(2)^3 ≤ 1`; `finite_scale_attained` ([L2006](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2006)), one field in which equality holds at every finite place and no disc is larger; `raw_dyadic_radii` ([L5141](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L5141)), raw radii at least `2^(n+1)` in suitable extensions. | **`PASS`** for the two integrality statements. **`QUALIFY`** for the supremum formula: it is proved on `E₀` only, and it holds per unit of local degree. In the archive's norm-normalised absolute values the raw supremum over all extensions is infinite. |
| **R5b**, infinite places, `529 / 256 / 240` | `infinite_disc_bounds` ([L448](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L448)): `v(μ)^4 · v(c₄) ≤ 529` always; `≤ 256` if the coefficients of `X^(-1)` and `X` of `ι x` vanish; `≤ 240` if also the coefficient of `X^(-1)` of `ι y` vanishes. `involution_disc_bound`, `order_four_disc_bound` and `complex_order_four_disc_bound` ([L485-L521](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L485-L521)) derive the vanishing from the symmetry. | **`PASS`** |
| **R5c**, forms | `formsLe_exact` ([L5066](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L5066)): for `m > 0`, `FormsLe m E0.A h ↔ -(m/2) log 𝒜 - ⌈5m/4⌉ log 2 ≤ h`. `fable_forms` ([L5098-L5100](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L5098-L5100)) is Fable's bound with `⌈3m/4⌉`. `strict_forms_correction` ([L4141](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L4141)) and `fable_bound_vs_stable` ([L5107](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L5107)). `no_degree_zero_forms` ([L4305](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L4305)). | **`PASS`** as an upper bound for `m > 0`: Fable's value is valid and at most `m` times the stable expression, with equality exactly when `4 ∣ m`. **`QUALIFY`**: it is not sharp in any positive degree, and the unrestricted reading fails at `m = 0`, where `FormsLe 0 E0.A h` is false for every `h`. |
| **T2**, dyadic slope on `E₀` | `dyadic_iff` ([L2865](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2865)): `IsIntegralForm m E0.A (2^k · w^m) (padic 2) ↔ 5m ≤ 4k`. `dx_div_y_at_two` ([L2893](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2893)): `dx/y` fails the archive test at two and `2 · dx/y` passes. | **`PASS`** |
| **T3**, two-sided height | `two_sided` ([L3052](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3052)): `IsPointedCurve 1 E0.A`, `HeightLe 1 E0.A (-log 2)`, and `HeightLe 1 E0.A h → -(1/4) log(529/96) - (3/4) log 2 ≤ h`. `linear_height_upper` ([L2027](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2027)). `t3_forms` ([L5102](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L5102)). `disc_infimum_separation` ([L3058](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3058)). | **`PASS`** for all four Lean targets of T3. The kernel bracket is `[-0.946520, -0.693147]`. |
| **Frey arrow** | `statement_to_diagonal`; `WeierstrassModel.integral_model_radical` ([L3637](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3637)) and `discriminant_radical` ([L3656](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3656)); `FreyModel.gcd_dvd_4096` ([L3678](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3678)); `FreyModel.primitive_triple` ([L3718-L3772](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3718-L3772)). | **`PASS`** |
| **R6**, `rho` envelope | `rho_real_envelope` ([L2942](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2942)), `rho_tower` ([L2971](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2971)), `rho_integer_strict` ([L2992](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2992)), `rho_integer_attainment` ([L3006](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3006)), `rho_genus_one_nonattainment` ([L3039](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3039)). | **`PASS`** for `g ≥ 2`, `s ≥ 0` and real `e ≥ 1`. The minimum over integer `e` and the genus-one case behave as the module states, not as an unrestricted reading would suggest. |

**R5c and T2: `5m ≤ 4k` against `3m/4`.** [lean-direct] The archive predicate `FormsLe m A h` says that every admissible family of forms has sum at most `h`, so the admissible `h` form an upward-closed ray and the interesting number is its least element. Fable's proof bounds the dyadic valuation from below by `3m/4`, which gives a valid `h`. The kernel theorem `dyadic_iff` shows that the true threshold is `5m ≤ 4k`, that is `k ≥ ⌈5m/4⌉`. The fresh theorem `t2_three_quarters_fails` proves that `2^⌈3m/4⌉ · w^m` is not an integral form for any `m ≥ 1`; at `m = 4` the least admissible power is `5`, and both `3` and `4` fail (`t2_at_four`). Consequently the least `FormsLe` height is `-(m/2) log 𝒜 - ⌈5m/4⌉ log 2`, strictly below Fable's value in every positive degree (`r5c_fable_value_is_not_sharp`), and nothing below it is admissible (`r5c_nothing_below_exact`). The two readings do not conflict: Fable's theorem is a true upper bound, the sharpness reading is refuted, and Fable's own report already records both points. [Fable's note on the concurrent result](../wave-10/fable_meet_the_integers_core_definition.md#L213) · [Fable's verdict row](../wave-10/fable_meet_the_integers_core_definition.md#L282) [computed] For `m = 1, …, 12` the gap `⌈5m/4⌉ - ⌈3m/4⌉` is `1, 1, 1, 2, 3, 3, 3, 4, 5, 5, 5, 6`.

**T3: the bracket and the stable expression.** [lean-direct] [computed] The fresh theorem `t3_bracket` turns `two_sided` into a statement about the infimum: `-(1/4) log(529/96) - (3/4) log 2 ≤ sInf {h | HeightLe 1 E0.A h} ≤ -log 2`. The numbers below were computed to 50 digits.

| Quantity | Value |
|---|---:|
| Lower end, `-(1/4) log(529/96) - (3/4) log 2` | `-0.946520445518` |
| Upper end, `-log 2` | `-0.693147180560` |
| Width of the kernel bracket | `0.253373264958` |
| Linear-chart certificate requested in T3, `-(1/8) log(15/4) - (3/4) log 2` | `-0.685079865418` |
| `𝒜 = Γ(1/4)^4 / (8 √2 π)` | `4.861490513840` |
| Stable expression, `-(1/2) log 𝒜 - (3/4) log 2` | `-1.310532925912` |
| The same from `-(1/12) log((2π)^12 · Δ(i))`, with `Δ` evaluated from its product | `-1.310532925912` |
| Lower end minus stable expression | `0.364012480394` |
| Upper end minus stable expression | `0.617385745352` |
| Exact forms height in degree one, `-(1/2) log 𝒜 - 2 log 2` | `-2.176966901611` |

Three points fix the scope of the certification.

1. The upper end `-log 2` comes from an algebraic disc with `μ^4 = 2` at infinity ([L1968](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L1968)). It is stronger than the linear-chart value that T3 asked for, which the module derives from it by monotonicity. It is weaker than Fable's paper value `-0.738519`, which rests on a numerically certified disc with a floating-point tail bound and is not formalised. The certified bracket is therefore `[-0.946520, -0.693147]`, and Fable's narrower bracket remains `[derived]` and `[computed]`. The two are consistent. [Fable's bracket](../wave-10/fable_meet_the_integers_core_definition.md#L199-L203) A concurrent Wave 11 report states a still narrower paper bracket, `[-0.929913, -0.768210]`, from a ceiling `495` in place of `529` and a certified disc with `μ^4 = 6751/2500`. It lies inside the kernel bracket, is not part of Module #77 and was not audited here. [Concurrent report](fable_w11_core_hybrid_shtukas_and_t1.md#L3)
2. The kernel proves strict separation: the closed-form expression `-(1/2) log(Γ(1/4)^4 / (8 √2 π)) - (3/4) log 2` is strictly below the infimum (`disc_infimum_separation`). That this expression is the stable Faltings height of `E₀` is Fable's formula and is not a kernel theorem; there is no Faltings height in the module. This audit checked the identification independently: the closed form and the modular expression agree to 50 digits, and by hand both equal `-2 log Γ(1/4) + log 2 + (1/2) log π`.
3. With that identification, the certified statement is `0.364012 ≤ h_disc - h_Fal ≤ 0.617386` on `E₀`. Fable's `0.572014` for the upper end uses the unformalised disc.

**Frey arrow: `46 · e^(2B₁) · rad(abc)^3`.** [lean-direct] For coprime integers `a`, `b` with `ab(a+b) ≠ 0`, `FreyModel.primitive_triple` gives

```lean
max (max |(a : ℝ)| |(b : ℝ)|) |(a : ℝ) + (b : ℝ)| ≤
  46 * Real.exp (2 * (nestedBound 22 1 : ℝ)) *
    ((UniqueFactorizationMonoid.radical (a * b * (a + b)).natAbs : ℕ) : ℝ) ^ 3
```

from the single hypothesis `PointHeightDiagonal`. The fresh theorems `frey_from_statement` and `frey_from_statement'` derive the same bound from `SharpMordellConjecture.Statement` with zero extra hypotheses, once through the module's projection and once through the independent one. [derived] The constant was re-derived by hand. The diagonal clause at `g = s = 1` has slope `1 + 1/2`, which with R5a and R5b gives `3 log c₄ ≤ 18 log rad(Δ) + log gcd(c₄^3, Δ) + 12 B₁ + 3 log 529` (`discriminant_radical`). On the model `[0, b - a, 0, -ab, 0]` one has `c₄ = 16(a^2 + ab + b^2)`, `Δ = 16(ab(a+b))^2` and `gcd(c₄^3, Δ) ∣ 4096`. The product `ab(a+b)` is even, so `rad(Δ) = rad(ab(a+b))`, hence `a^2 + ab + b^2 ≤ 529 · e^(4B₁) · rad(ab(a+b))^6`. Since `a^2 + ab + b^2 ≥ (3/4) max(a^2, b^2, (a+b)^2)`, the chain yields the constant `(2/√3) · 23 = 26.558…`; the module's `46 = 2 · 23` is valid and not optimal. The arrow is a consequence of one archive file. It is not an implication between two archive files and adds no edge to the hypergraph.

**R6: the `rho` envelope.** [lean-direct] [derived] For `g ≥ 2` and `s ≥ 0`, `rho g s` is the least value of `(2g - 2)(1 - 1/e) + 3s/e^2` over real `e ≥ 1`. The minimiser is `e = 1` when `3s ≤ g - 1` and `e = 3s/(g - 1)` otherwise, which reproduces the archive's two branches; this was checked by hand and on a grid. The tower identity holds for `1 ≤ e` and `e(g - 1) ≤ 3s`. Over integer `e` the value is attained exactly when `3s ≤ g - 1` or `3s/(g - 1)` is a positive integer; at `g = 2`, `s = 1/2` the archive value is `4/3`, and the integer values `1.5`, `1.375`, `1.5`, … stay strictly above it. In genus one with `s > 0` the archive value `0` is an infimum that no finite `e` attains, so the hypothesis `g ≥ 2` is necessary.

## 9. The hypergraph: `32 → 31` generating SCCs

**Verdict: `CONFIRMED`.** The graph was recomputed with code written for this audit and compared with the recorded page. [Recorded `33 → 32`](../../wiki/pages/01-dependency-graph.md#L5-L13)

**Definition.** The vertices are the 41 archive files. A unary arrow `A → B` is a proof of `A.Statement → B.Statement`. A joint implication fires when both premises have been reached. Strongly connected components are computed from the unary arrows. A generating component is one that no unary arrow from another component reaches and no joint implication reaches.

**Edges.** [lean-direct] A kernel-level scan of all 79 pinned modules classified every stored theorem whose type mentions a whole-file constant `<Archive>.Statement`. Each run was bound to the pinned blob digest. Of `9,634` theorems, `155` mention such a constant. None proves an archive statement unconditionally and none proves an equivalence of two archive statements. Exactly `12` theorems are arrows whose every hypothesis is a whole-file statement, or a conjunction of such, and whose conclusion is a whole-file statement. They realise `10` distinct implications:

| Edge | Implication | Module |
|---|---|---|
| R1 | `AbcInequalityRelative → AbcInequalityFields` | `DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues`, `DirectArrow_AbcRel_Erdos_Faltings` |
| R2 | `EffectiveMordell → MordellPlaneCurves` | `DirectArrow_Mordell_Fueter` |
| R3 | `SzpiroConjectureSharp → SzpiroConjecture` | `DirectArrow_Szpiro_UnifMordell` |
| R4 | `EffectiveFaltingsCosets → EffectiveFaltings` | `DirectArrow_AbcRel_Erdos_Faltings` |
| R5 | `UniformMordellCountSharp → UniformMordellCount` | `DirectArrow_Szpiro_UnifMordell` |
| R6 | `ArtinHolomorphy → DedekindConjecture` | `DirectArrow_Artin_Dedekind` |
| R7 | `EffectiveSubspace → EffectiveRidout` | `DirectArrow_Subspace_Ridout_Complete` |
| E08-Joint | `BombieriLangHeights → BombieriLangConjecture → BombieriLangHypersurface` | `DirectArrow_BombieriLang_Hyperedge_Complete` |
| E09-Joint | `AbcInequalityFields → AbcInequalityRationals → SzpiroConjectureSharp` (curried and conjunction forms) | `DirectArrow_E09Joint_Complete` |
| **R10, new** | **`EffectiveSubspace → FueterPolyaExplicit`** | **Module #78** |

Six further theorems conclude an archive statement from hypotheses that are not all archive statements. They are conditional and add no edge: two core-to-statement lemmas in `DirectArrow_Fable_RemainingArchive`; the Skolem implication under domination hypotheses in Module #73; and three forms of R8 and R9 that carry an extra geometric hypothesis (`PlaneGenus`, curve encodings). The remaining `137` theorems have conclusions that are not whole-file statements. The scan is syntactic on kernel types. It covers literal arrows, which is what Gate-A accepts; it does not search for reformulated statements that are only definitionally equal to an archive statement.

R8 (`MordellPlaneCurves → EffectiveMordell`) and R9 (`UniformBombieriLang → UniformMordellCount`) are recorded on the page as derived arrows, not as kernel theorems. Module #75 reduces R8 to two geometric obligations and does not prove it. The scan finds no whole-file arrow in Modules #73–#77 or #79. So Modules #73–#79 add exactly one edge.

**Result.** [computed]

| Graph | Components | Edges between components | Distinct unary targets | Generators before joint implications | Generating components | Closure | Irredundant | Forced |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Recorded, before #78 (R1–R9, E08, E09) | `40` | `7` | `6` | `34` | **`32`** | `41/41` | `32/32` | `32/32` |
| Recorded, after #78 (adds R10) | `40` | `8` | `7` | `33` | **`31`** | `41/41` | `31/31` | `31/31` |
| Kernel-proved arrows only, before #78 | `41` | `7` | `7` | `34` | **`32`** | `41/41` | `32/32` | `32/32` |
| Kernel-proved arrows only, after #78 | `41` | `8` | `8` | `33` | **`31`** | `41/41` | `31/31` | `31/31` |

The only two-file component of the recorded graph is `EffectiveMordell ⇔ MordellPlaneCurves`. R10 removes the generator `FueterPolyaExplicit` and adds none. Its source `EffectiveSubspace` was already a generator and remains one; R10 creates no cycle. *Irredundant* means that deleting any one generator loses coverage. *Forced* means that no generating component is derivable from all the files outside it, so the generating set is the unique minimum and not merely a minimal one. The count does not depend on whether the derived arrows R8 and R9 are admitted: without them the pair splits, `EffectiveMordell` generates `MordellPlaneCurves`, and `UniformMordellCount` is still reached by R5.

The 31 generating components are: `AbcInequalityRationals`, `AbcInequalityRelative`, `ArtinHolomorphy`, `BogomolovMiyaokaYau`, `BombieriLangConjecture`, `BombieriLangHeights`, `ClassGroupsAndFields`, `EffectiveFaltingsCosets`, `EffectiveMordell ⇔ MordellPlaneCurves`, `EffectiveMordellSharp`, `EffectiveRoth`, `EffectiveShafarevich`, `EffectiveSubspace`, `ErdosSzemeredi`, `ExtendedRiemannHypothesis`, `FourTermEquation`, `FueterPolyaConjecture`, `HeightConjecture`, `LangSilvermanConjecture`, `PolynomialValues`, `SerreUniformityQuestion`, `ShafarevichVarieties`, `SharpMordellConjecture`, `SkolemPositivity`, `SkolemProblem`, `TorsionConjecture`, `UniformBombieriLang`, `UniformMordellCountSharp`, `VojtaConjecture`, `ZilberPinkConjecture`, `ZilberPinkHeights`.

The count is exact for the recorded edge set. It is an upper bound for the number of independent statements: any implication proved later can only lower it.

## 10. Observations and qualifications

None of these blocks certification.

1. **Scope of R5a and R5c (#77).** The supremum formula of R5a is certified on `E₀` only, and the original R5c is a true but non-sharp upper bound that fails at `m = 0`. Astra's report states both. See [section 8.3](#83-module-77).
2. **T3 upper end (#77).** The certified upper end is `-log 2`. Fable's `-0.738519` is not formalised. The identification of the stable expression with the Faltings height is by formula, checked numerically here, and is not a kernel theorem.
3. **Two `partial` companions (#77).** Compiler artefacts with no referrers; see [section 4](#4-independent-kernel-inspection).
4. **Module #79 is a reduction.** It does not change the component count.
5. **R8 and R9 are derived arrows.** The recorded graph admits them; the kernel-only graph gives the same counts.
6. **One weak negative control.** The nested-level control for #77 is rejected by a recursion-depth abort, not by a type mismatch.
7. **`HEAD` drift.** Eight concurrent commits landed during the audit. The audit is pinned and the candidates are unchanged.
8. **Out of scope: heartbeat ceilings in six older modules.** [computed] The corpus has `95` `maxHeartbeats` commands with values `350000`, `400000`, `800000`, `1000000`, `1200000`, `1600000`, `2000000` and `4000000`, and no `maxHeartbeats 0`. Six baseline modules exceed `1600000`: `DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues` (L46, `4000000`), `DirectArrow_AbcRel_Erdos_Faltings` (L8, `4000000`), `DirectArrow_Mordell_Fueter` (L6, `2000000`), `DirectArrow_SmoothPlane_AbcQ_Fueter9Tower` (L31, `4000000`), `DirectArrow_Subspace_PolyAbc` (L12, `4000000`) and `Wave14_Geom_Hyperbolicity_Formal` (L16, `2000000`). They were certified by earlier audits and are not candidates here. Modules #73–#79 all comply.
9. **Out of scope: warnings in older modules.** [computed] The corpus recompilation produced `202` warnings, all in 13 older modules (`72` in `DirectArrow_Subspace_PolyAbc`, `40` in `Wave14_Front1_Diophantine_Formal`, `28` in `Wave14_Geom_Hyperbolicity_Formal`, `22` in `Wave5_Front1_CubicPade_And_CoverSlope`, and smaller counts elsewhere). Modules #73–#79 have `0`.

## 11. Census of the 79-module corpus

[lean-direct] [computed] All 79 modules tracked under `attacks/lean_direct/` at the pin were recompiled, replayed and audited by this audit. Lines and digests come from the pinned blobs. Stored-declaration counts come from this audit's own runs, each bound to its blob by the recorded source digest.

| Corpus | Modules | Physical lines | Stored declarations | Path-sorted TSV SHA-256 |
|---|---:|---:|---:|---|
| Ledger v14, reproduced `70/70` rows | `70` | `62,186` | `9,265` | `2f758c68ecf371fa76344c5fb1e30c2fcaa1f441068a38b8b26d9589cd40ddcb` |
| + #71, equals Audit #21 | `71` | `62,533` | `9,307` | `452edd489ba55d2ad5d412beddb325827ee4ffc16d51090e82b9dce034717e89` |
| + #72, equals the Audit #22 baseline | `72` | `63,693` | `9,475` | `52242728900531f8c0e297dbea1827679552bcaf16c2a4d7a8cd8972dd2c53b1` |
| + #73 | `73` | `64,976` | `9,633` | `f365692c80312ddd84d9dbf262a895f429c35af0bac68c82a308fbf152452dc5` |
| + #74 | `74` | `66,032` | `9,777` | `24ab67ef2743cb02f84c8e9c9e9f39d7f5bd8a395c81ed1b863cf307939339ab` |
| + #75 | `75` | `67,148` | `9,872` | `8378aaedfc2baa80f59a6abbe184e476aadb09960d70a332c3ac6b798e706511` |
| + #76 | `76` | `69,977` | `10,275` | `bca48f7b2739e8e54a48338e6da8d66a54f7bff6d8a23ae3ced45e45748d72e6` |
| + #77 | `77` | `75,405` | `10,998` | `cd7dccd81f2a873aede93acb6513243f4f1f8d3cca190cbbd5ff6830919aad2c` |
| + #78 | `78` | `77,430` | `11,153` | `a19f73c174408404309d24b7964536e3032d28f070a562f7302940a0070fd1c9` |
| **+ #79, full corpus** | **`79`** | **`77,817`** | **`11,197`** | **`e0fa01b3e15f8a7617f855f3403d5912e1291e1355ef0d449c359b668aa8d50b`** |

The `72`-module row reproduces the Audit #22 baseline `63,693` lines and `9,475` stored declarations exactly, and the ledger file *gate-b-v14.tsv* *(private archive)* is reproduced row for row.

**Increment for this audit, Modules #77–#79:** `+3` modules, `+7,840` lines, `+922` stored declarations (`+822` theorems).

| Module | Lines | Bytes | Stored declarations | Theorems |
|---|---:|---:|---:|---:|
| #77 | `5,428` | `276,267` | `723` | `632` |
| #78 | `2,025` | `91,793` | `155` | `152` |
| #79 | `387` | `16,334` | `44` | `38` |

**Modules #73–#76, mechanical receipts only.** Their certification belongs to Audit #23, which ran concurrently. This audit compiled them for the census and makes no specification statement about them. All four have compile exit `0`, `0` errors, `0` warnings, replay exit `0`, audit exit `0` and tag `[lean-direct]`.

| Module | Source SHA-256 | Lines | Stored / theorems | Compile s | Replay s | Controls | `.olean` SHA-256 |
|---|---|---:|---:|---:|---:|---:|---|
| #73 `DirectArrow_W10_SkolemPositivity_SkolemProblem` | `67f341a48121f8362f2953c88c5b1c8cce589e7b3a294efdba167239bfcd0da2` | `1,283` | `158` / `153` | `8.215` | `6.232` | `2/2` | `92da59e9f2c6c970177bb391ba8f6c8ec1d0f49d7c10d13a98de9be6492414b4` |
| #74 `DirectArrow_W10_ClassGroups_PolynomialValues_Collapse` | `42610a9f2a642f597e79625ceb3fe03ce8858872dee52ac43104def006700b40` | `1,056` | `144` / `137` | `17.501` | `6.510` | `3/3` | `149b21cbdb4969d35d858472462b5e43041a038c3bfa3edcf1a72fd5660856e4` |
| #75 `DirectArrow_W11_R8_Unconditional_Complete` | `ea1a08f1dc944ee00f3dbc3055dead06f875bf2c05c85c15c0430b3f072900ea` | `1,116` | `95` / `88` | `12.286` | `6.456` | `2/2` | `24686b8799c8d3a7d8bfe0735f35cd1211e140baf0817e9d7735e10efbae818d` |
| #76 `Wave11_BMY_GlobalModel_277a_Complete` | `ff5a2c724e3bba4ae326456a6a6df297f3343da0dd152b1ec341e07672e0db28` | `2,829` | `403` / `310` | `77.751` | `8.629` | `1/1` | `e421454be125f6edcfcee7c63a22e4e216a5dfe25c436bc32d68cb7721d97818` |

Increment over the Audit #22 baseline, Modules #73–#79: `+7` modules, `+14,124` lines, `+1,722` stored declarations.

**Whole corpus.** `79/79` compile exit `0` with `0` errors; `79/79` replays exit `0`; `79/79` stored-declaration audits exit `0`; `196` positive `sorryAx` controls, all passed; `9,634` theorems among `11,197` stored declarations; `3,687,119` source bytes; tags `69` `[lean-direct]` and `10` `[lean-helper]`. Two modules import other tracked modules and were compiled against the objects of those dependencies from this audit's own runs.

## Appendix A. Path-sorted census TSV

The block below has 79 rows and no header. Each row is `path`, `physical lines`, `stored declarations`, `sha256`, separated by single tab characters and terminated by a line feed. The SHA-256 of these 79 lines, in this order, each terminated by one line feed, is `e0fa01b3e15f8a7617f855f3403d5912e1291e1355ef0d449c359b668aa8d50b`.

```text
attacks/lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean	1236	107	01701ad6f0bb61cdb85a47b19c1106c2a65907dd4b28ed71edfab73c0ac8a405
attacks/lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean	500	91	4cc26e8eb5c400ccc5c673ba556a8fc9df6bbd7d5931b1ddccf8b1c21ea682f6
attacks/lean_direct/DirectArrow_Artin_Dedekind.lean	1217	195	8458c1db2e72583ec53911354d90124f7e74eb9f9d99687ad0e95942605efa70
attacks/lean_direct/DirectArrow_BombieriLang_Hyperedge.lean	319	40	b2432366a56f4ae179b954e0415d1193d093b0d46a029cfa913949b19e449265
attacks/lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean	939	110	d11e52691a00199d1bcd5808dc31f4ce50ada1f8fcad0b728deab6ced9a95208
attacks/lean_direct/DirectArrow_BombieriLang_Hyperedge_v2.lean	855	104	b2021180ab638ff502c8c989e403ddbfa4607fb1b37ec537135eb1858dd436f8
attacks/lean_direct/DirectArrow_ConstantSpine_Vojta.lean	1423	200	cd25f8be312ad4420a7f2e17855a5b25f8acd303b8ce7ddcc18ff66f6e6df569
attacks/lean_direct/DirectArrow_Constants_Skolem_Roth.lean	454	51	e985a198ef2d92e757a19aa2a2e2a3f5a5f9c0bb1864622504a7b381a9898362
attacks/lean_direct/DirectArrow_E09Joint_Abc_To_SzpiroSharp.lean	477	56	7d14b921411d4dbb3e74c98a32f6fe464bd16cac036033fa05e00efcab0b10f0
attacks/lean_direct/DirectArrow_E09Joint_Complete.lean	1297	212	e127a3da74ddf3f796a0b86e76bbfa8bf88e5e9df5a4410a58ad31c770bfb2d1
attacks/lean_direct/DirectArrow_Fable_RemainingArchive.lean	1563	147	b3c12ee159b32f43cc987d9807e35d3cd8a8d4ceb6f0bea397854b744e3423e1
attacks/lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc.lean	126	10	9b771feb2dd8b334f8ef13238d376c001f66a56ff0596f8bd00691db9d1762b5
attacks/lean_direct/DirectArrow_MordellSharp_FixedSlopeAbc_Complete.lean	1130	106	6a4700ab781d26dcecf59bad9610ea91a6d9bdc8ec03443f9e670b47dbc16a75
attacks/lean_direct/DirectArrow_Mordell_Fueter.lean	310	47	5408c15fe07de6a2c99a131d28efe1a240c4526887ad9f1b59fa5967f330fa04
attacks/lean_direct/DirectArrow_RemainingArrows_Skolem_Torsion_Lang_Shaf_ES.lean	616	59	84335f7f914a3793545a3501b89c72ee1226e4497f308d6ee9a0016879485ffe
attacks/lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean	1010	91	4123dfef237da5a17615b6866f859e9c4c24d3f87600ec3c7672801fc5a1116c
attacks/lean_direct/DirectArrow_Subspace_PolyAbc.lean	773	84	9b2661d47e3d80e222c4b6e59bddf5a373feecbd7ed5a6645b8731a9f4b23124
attacks/lean_direct/DirectArrow_Subspace_Ridout.lean	189	13	d96b9a6ae4d6293d3abaa7460c9e7fceffb0d429ff4a7192e7d9349fa35321ad
attacks/lean_direct/DirectArrow_Subspace_Ridout_Complete.lean	2079	132	9d592e975b1bb7d991517f6478c973245663b27c1f5f24dbbdec161365dc8bbf
attacks/lean_direct/DirectArrow_Szpiro_UnifMordell.lean	283	70	f9e4e81c05f8e97f0d57b1baa60c4ea086e7194919bb6362321a7c3d33f71e51
attacks/lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean	516	76	f3829d0aed0fc554ebbf0b1c265a31ad93c1bd89cbfa6043e312401abfe20f71
attacks/lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean	1056	144	42610a9f2a642f597e79625ceb3fe03ce8858872dee52ac43104def006700b40
attacks/lean_direct/DirectArrow_W10_E09_BadPrime_LocalIndex_Partial.lean	1276	98	86e0761049125c8eac9d19f4a324d7a38ec9524cee3b9ee132934ad948571f5e
attacks/lean_direct/DirectArrow_W10_E09_OverField_Complete.lean	1635	263	aae29e6f5184fa170577482c0222f082cd64e5afcca7e9e16897941b27a59567
attacks/lean_direct/DirectArrow_W10_E09_OverRationals_Conj12_Complete.lean	2639	319	047ed7bcffe602b416ff1955e677a26a98b2fc086e6292ccae2b0355275197d7
attacks/lean_direct/DirectArrow_W10_E09_OverRationals_Partial.lean	1341	188	879930a818c98c3b3958942c306899ea3b9cddb0fda1ba69a88344c3e67f7b8a
attacks/lean_direct/DirectArrow_W10_SkolemPositivity_SkolemProblem.lean	1283	158	67f341a48121f8362f2953c88c5b1c8cce589e7b3a294efdba167239bfcd0da2
attacks/lean_direct/DirectArrow_W11_Dedekind_ERH_SplittingFields.lean	387	44	e3bca13e51405189a98e3c6bf849385b0c30ac1a0e932e9a504935af486f28d9
attacks/lean_direct/DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean	2025	155	ef17c856da1d1fe8fbf499bb4c32f1873aea2df85557fdd44ee5b6aaf2215b90
attacks/lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean	1116	95	ea1a08f1dc944ee00f3dbc3055dead06f875bf2c05c85c15c0430b3f072900ea
attacks/lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean	1626	197	6ce92e0fbea785d8aae075747236738d30bbe15ad4a1b754530619d319ed4e98
attacks/lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean	2240	387	31a0cc75331cb05ee8a9d2b529fd043acbb55cdeb4e58e65e0919a6b3f30535a
attacks/lean_direct/DirectArrow_W9_BogomolovMiyaokaYau_Audit.lean	1181	173	f5d8fc86553db04ef5b98990654b87e75bd7b55930e91e360df34f43ea1513e7
attacks/lean_direct/DirectArrow_W9_E09_OverField_AbcToSzpiroSharp.lean	452	158	68dad6bf454f0c54a5ea0ce206f876ab35764100b51ef8f099a9490aeb690858
attacks/lean_direct/DirectArrow_W9_E09_OverRationals_Bridge.lean	374	53	be13be5bdf985674e0d08cc99474ceef728271d1c5e130e9a09118628b72f829
attacks/lean_direct/DirectArrow_W9_UncondTate_And_RationalE09.lean	935	141	dc400f02c78b6c6cf35611a397a09cdb5be206512106e8d72e91e8d9ed3cbb6d
attacks/lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean	1067	94	d03047677b6689f63eb62d835055befea5677d019983382fdad1e982d5b5d465
attacks/lean_direct/Wave10_BMY_GlobalModel_And_CrossFileAudit.lean	1187	148	e89f02e20065a0b42a30bb8c8d61f497c26104c5f56cb6d4fe533f7fb374714e
attacks/lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean	1581	331	7fbd98b62148dfba6c2750877f81b219e4bc009f954faa88bac9ebde4b655eb1
attacks/lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean	5428	723	6df8f7e1466d3b122ac98e3caeabacf2ef3922604ba77fe539244f7ae8d62df7
attacks/lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean	347	42	ffb4366090ba0f1d56ae455bd649c73d456d301232d1900ffc809291ad444f2f
attacks/lean_direct/Wave10_Wall2_FermatSeptic_AllQuintics_And_SexticSymmetries.lean	1160	168	8b400b5a02eecc871c067022b78c260b5666832c2b10d531167305c88ade03ae
attacks/lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean	2829	403	ff5a2c724e3bba4ae326456a6a6df297f3343da0dd152b1ec341e07672e0db28
attacks/lean_direct/Wave14_A5_Bulk_And_Characters_Formal.lean	183	24	6266f9df7b68cf98b715010b97203dc1c59fb2261f65d71b02cb34fe94ca2d18
attacks/lean_direct/Wave14_Frey_Dyadic_OldNew_Formal.lean	168	26	ade954a8935e3a4d49c669b5799d24666f9816f4fdb774e77aa3bc2bb7beaecd
attacks/lean_direct/Wave14_Front1_Diophantine_Formal.lean	724	56	105d539e440b9b31a15d03816987146fdcf8b01358bc066a2fa52ebf7743c6f1
attacks/lean_direct/Wave14_Front2_Front3_Algebraic_Formal.lean	1031	111	6bb0b505af979fce9238d86b6fe47ebaeadb08763c78f4dfe964257f60303bb6
attacks/lean_direct/Wave14_Geom_Hyperbolicity_Formal.lean	950	121	a6eaf2c02c312ff4036aaf1e049746ea39c4f0c42a86ccc9bde346e2d8965618
attacks/lean_direct/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean	306	49	6637103aa7ef809ff096bd4238eb23dc2229d93c213fe42dba51c0edf0a6483a
attacks/lean_direct/Wave34_Verified_Obstructions.lean	463	51	89cb7acea97e36c24656f1fd7ad99bf86d635025c7cf7cc4699f9a8fd4d622cf
attacks/lean_direct/Wave4_Artin_Selberg_Converse_Formal.lean	559	137	f41a710474a045dd0881fbc3b8bd0b099bba54f0eb92f90706dee66fb5e916d9
attacks/lean_direct/Wave4_Frey_Companion_And_Separators_Formal.lean	678	78	255929f6e5b48850ce31f67716c868feda5f1e09cdaffa24a07b38fcd531f245
attacks/lean_direct/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean	1723	306	aa2a17ee72dfa169b1f3d6c18d08201266bb3c57c08635ef8e8c229ff6f5cc6e
attacks/lean_direct/Wave5_Front1_CubicPade_And_CoverSlope.lean	852	126	015c09e7b4d654482d5248180fcbc08273d456e9b436122fc19f70d774887e5c
attacks/lean_direct/Wave5_Front3_Artin_LogDeriv_And_Reciprocity.lean	462	150	d1e2681a52cb63855e34970f776560f03466a27cc1abcd8e20c10ce666870d2f
attacks/lean_direct/Wave5_Geom_K3ADE_R8R9_Brody.lean	748	150	62fb4fdaeea053e4c1fe0a64400a6ab970485b75f8bda2a4707b8d6584660e6e
attacks/lean_direct/Wave6_Cbrt2_EffectiveMeasure_UpTo1e120_Formal.lean	279	29	c918471492d710f9149dc9a3fd29eaf5a740087a447306451b019f6735a0b1a8
attacks/lean_direct/Wave6_FL25_GT39_CP064_Controls.lean	510	97	a97bff4837c646d03f480dd6abc96876fab0cd9804524c1c9b67320f7e7aa5a3
attacks/lean_direct/Wave6_FourTermOctic_And_RelativeDiscriminant.lean	685	141	beee5b40ab948a77606bb56bb5c1e6ca2323e1c35e0047086586b1552cec274b
attacks/lean_direct/Wave6_Geom_PlaneGenus_And_Rank19K3.lean	500	127	8ca397500c19f49564669d5e43200cb158db9209a1bf0b680de81bbf3f5b1577
attacks/lean_direct/Wave6_Kummer_Orbifold_And_E8_ZeroDist_Formal.lean	3672	713	03d303930f7ab4aac81aac1a93ee66c5f03f71e424ff6498be7abfec51f8ae69
attacks/lean_direct/Wave6_R9_AlgebraicCore_And_W5_Hardening.lean	1045	124	4aa466dd80324e1b4ee7c18725b4dabe8b7267cab873dace19a5aa5066c25ffb
attacks/lean_direct/Wave6_Reciprocity_A5Quintic_PlasticQ_Formal.lean	634	130	de817d566805e744bcbc1ca81aa867d346ea44147c03f1909bd9c1689cc12d0b
attacks/lean_direct/Wave6_Septic_ZilberPink_HeightDim1.lean	532	77	47d8258f694952d7fbf0173e12a036c3bbac5cc7646337947babeb2222c4d8e8
attacks/lean_direct/Wave6_Wall1_PlasticCardan_And_MultiPrimeJets.lean	424	106	daf42fe47e220aa674635b4bd9694b93d2d51558ac07f3e47502d406b4b92263
attacks/lean_direct/Wave6_Wall2_DyadicFreyTree_And_BrandtGluing.lean	871	174	abc9d5fe6dc331421c4a7e892755f1565da2d690a8fc9ec37a702ab6d2015127
attacks/lean_direct/Wave6_Wall3_A5_BrauerMass_And_RankinSelberg.lean	793	202	7d409f2dd3abd4fa95755acfdd8edb441388e09ad05c42a87a4dc88bd873110e
attacks/lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean	671	139	eeb17790a38e8c7614ec88f1fc9c502a6d12c9b07d33e58a2edb6d28d8ef1060
attacks/lean_direct/Wave7_MixedJacobi_ZP_And_SepticSextics.lean	798	117	5a421ee23fdfd23fc6d12b21b617937087f44bee99259359ea30cbc1d8f0655a
attacks/lean_direct/Wave7_Wall1_StarIneq_IsDisc_MovingQuad.lean	814	133	ae3d667f25377306fd8aa349480f7f8a9574cdbd6ced9b823802daeec119e7d3
attacks/lean_direct/Wave7_Wall3_11a1_Stepanov_And_TotRealA5.lean	700	90	be461d24bd0ff3f70771caba0d32f6065f0a56aae10fa4d023e6be4425c0ed2b
attacks/lean_direct/Wave7_Wall3_A5_5A5B_And_Landau_Formal.lean	391	119	4ec32f50af636310627f76ebde7056577af77d50a6922123676ed4b70275d3e7
attacks/lean_direct/Wave8_E09_WildAndTamagawa_Obstructions.lean	90	10	4927507a9e4a951a8fd6fcdcc8f3bc1dc975b55833807e6be0903b6daef8ea86
attacks/lean_direct/Wave8_FermatSeptic_NodalSextic_And_FourTermN7.lean	798	95	ebb38e371a919a25972a7e7f429c2528d2e7a5b7e10051a92938679dfa6a8e6b
attacks/lean_direct/Wave8_ReadingKPrime_TwistedLattice_And_InertCM.lean	450	77	fff15feafc80802bf83891ee0c53c0162c2e83281a5467ac52452b0b6db03e40
attacks/lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean	322	68	9418b9e459f909d691a1db7c6b14aa0bf78173f8abb3fe7e971fe99cb8dd1eef
attacks/lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean	1105	277	585441184509fdc7726c8e542c1c7f3851181aaae5b91b90a852e6d701583df5
attacks/lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean	700	84	788fab43e22e4cbf326468821db7b57fec0fb3de850e10274a89be0abcbd4e9e
attacks/lean_direct/Wave9_Wall2_FermatSeptic_NonplanarSextics_And_EllipticQuintics.lean	1709	200	37814f2729ff4151b584c1c0953a2d92460bd71eebbeca1c39fbfb55b6e94408
```
