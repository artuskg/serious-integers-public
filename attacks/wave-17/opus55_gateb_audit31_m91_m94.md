# Gate-B Lean 4.34.1 Audit #31 · Modules #91, #92, #93 and #94 pass · 94 of 94 pinned modules certified

**Auditor:** Opus 5.5 (max), an independent cross-family Gate-B Lean 4.34.1 and specification auditor. Astra (GPT family) wrote Modules #91–#94 and their consumer files. **Pin:** `7f5ff3cf0b8e8aed4f1418116b0a9c2639bf4206`. **Date:** 2026-12-11 to 2026-12-12 (Asia/Bangkok). **Scope:** the full Gate-B protocol on #91, #92, #93 and #94 and on their four author consumer files. Each theorem block is audited against the literal archive definitions, and every claim in the four author reports is checked against the stored signatures.

## Verdicts

| Item | Gate-B mechanical | Specification | Tag |
|---|---|---|---|
| #91 [Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean) | `PASS` | `PASS` for the one-cone presentations of four archive predicates, the single-unit-witness theorem on the top-form line, the wild-order theorems and the literal binding of the forms refutation. `QUALIFY` for three witnesses. `archive_endpoints` and `logarithmic_not_additive` use the trivial absolute value. The forms refutation is genus 0, and its `FormsLe` side holds vacuously at every real `h`. | `[lean-direct]` |
| #92 [Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean) | `PASS` | `PASS` for the seminorm and rank-one obstructions at every prime, $p=2$ included. `PASS` for `si10` as stated, with a `QUALIFY`: it is attainment at `Rat.AbsoluteValue.padic p` in the finite-place clause shape of `CanonicalLe` only. `QUALIFY` for `two_sided` and `all_nonzero_points`: both are stated with the native `DivisorHeightLe 1` on a module algebra, with $c_1=\tfrac14\log78339$ and $c_2=\log2$. The transport to `Pair.DiscLe`, `WeilOfDiscs` and `DiscsOfWeil` is open. | `[lean-direct]` |
| #93 [Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean) | `PASS` | `PASS` for these results:<br>- the universal $(\mathrm{III},6)$ threshold $7/8$;<br>- the literal `SzpiroConjecture` Tate, Ogg and conductor data;<br>- the two ring equivalences of the root-stack model;<br>- the SI-04(b) rejection of $8\omega_0^4$ on the base and on the quartic, and its acceptance after a finite good-reduction extension;<br>- the Buium median at every prime, $p=2$ included, with the literal `naturalRadical`.<br>`QUALIFY` for the conventions: the Laurent chart, ℕ scalars in `logTest`, a ring model rather than a stack, and Swan $=f-2$. | `[lean-direct]` |
| #94 [Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean) | `PASS` | `PASS` for these results:<br>- the exact quartic $7/8$, with $\pi^{12}=8$ failing and $\pi^{14}=8\pi^2$ passing in degree four;<br>- slope $0$ on every semistable Frey equation, at valuations of arbitrary rank;<br>- type II $E_*=7/8$ against the $5/6$ controls;<br>- the 2-isogeny $E_1\to E_2$ from $7/8$ to $5/4$.<br>`QUALIFY` for the surface block. $E_1\times E_1=5/4<7/4$ is the literal `InLogLattice` in degree one at every extending valuation subring, not `finLogNorm`. Degree $m$ uses the module predicate `tensorMember`, and the base field is fixed to $\mathbb Q_2$. The adjusted costs $3/8\ne1/4$ and $+1/24$ are $\mathbb Q$ arithmetic. | `[lean-direct]` |
| Author consumers [LaneA](../wave-16/Wave16_LaneA_Consumer.lean) · [M92](../wave-16/Wave16_M92_Consumer.lean) · [M93](../wave-16/Wave16_M93_Consumer.lean) · [M94](Wave17_M94_Consumer.lean) | `PASS` | Each compiles with 0 warnings and 0 errors and replays with `leanchecker -v`. | `[lean-direct]` |
| Corpus | not applicable | 94 of 94 pinned modules are certified through this audit, with the qualifications of the individual audits. | `[computed]` |

The brief's questions are answered as follows.

1. **Mechanical result.**
   - All four modules and all four author consumers compile with exit `0`, `0` warnings and `0` errors.
   - Every one replays with `leanchecker -v` at exit `0`.
   - The four modules contain `0` `sorryAx`, `0` custom axioms, `0` dependencies on an archive `.statement` placeholder, and `0` uses of `native_decide`, `Lean.ofReduceBool` or `Lean.trustCompiler`.
   - Every stored declaration and the transitive closure of each module use only `propext`, `Classical.choice` and `Quot.sound`. Three tools, a proof-term walker, `Lean.collectAxioms` and `#print axioms`, agree on all `1,698` stored declarations.

   | Module | Stored declarations | Theorem constants | Public theorems (source signatures) | Reachable constants |
   |---|---:|---:|---:|---:|
   | #91 | `150` | `127` | `36` (`34`) | `82,299` |
   | #92 | `269` | `224` | `35` (`31`) | `81,767` |
   | #93 | `498` | `415` | `109` (`101`) | `46,720` |
   | #94 | `781` | `683` | `167` (`135`) | `48,892` |

2. **#91.**
   - `regularOn_iff_unitWitness` writes every `RegularOn` form on a top-form line as one integral multiple of one unit logarithmic wedge, for every valuation subring. It needs characteristic zero and a transcendence basis.
   - `integral_iff`, `logarithmic_iff`, `divisorial_iff`, `regularOn_iff_sum_cone` and `smoothMultipliers_formIn` present `IsIntegralForm`, `IsLogarithmic`, `IsDivisorialForm`, `RegularOn` and `smoothMultipliers` through the one construction `dlogCone`.
   - The forms refutation uses the literal `SmoothCurve.Pair ℚ` `triplePair 1 9` with the literal `IsExpansion`, `regularOff`, `FormsLe` and `Pair.DiscLe`. Its curve has genus 0. `FormsLe` holds at every real `h` because every positive-degree pluriform there is `0`. `DiscLe h` holds exactly when $h\ge\log9$.
3. **#92.**
   - `no_seminorm` holds for every prime `p`. The consumer instantiates it at `p = 2`. No function on $\bigotimes^2\Omega$ of $\mathbb Q(s,t)$ that is $|\cdot|_p$-homogeneous and subadditive has the archive `IsLogarithmic` set as its unit ball.
   - The rank-one square $\theta\otimes\theta$ with $\theta=ds+s\,dt$ fails at every prime.
   - `si10` gives a section with a $p$-adic unit leading value for every coprime $a+b=c$ with $ac\ne0$, every prime and every degree.
   - On $y^2=x^3-2x$, every rational affine point satisfies $w(a)-\tfrac14\log78339\le h$ for every `DivisorHeightLe 1` bound `h`, and `DivisorHeightLe 1` holds at $w(a)+\log2$.
4. **#93.**
   - `universal_threshold` gives `IsIntegralForm` and `IsLogarithmic` of $2^k\omega^m$ exactly when $7m\le8k$, for every $m,k$. It covers every short model $y^2=x^3+Bx+C$ with $B\equiv3$ and $C\equiv0\bmod4$, over every field with an absolute-value-compatible map to $\mathbb Q_2$. `tate_stratum` extends this to every $\mathbb Z_2$-model of type III with $v(\Delta)=6$.
   - `invariantEquiv` and `gradedEquiv` identify $R=\mathbb Z_2[X][Y]/(Y^8-2X)$ with the coaction invariants and with the graded ring $\bigoplus_m 2^{\lceil7m/8\rceil}\mathbb Z_2$.
   - The quartic theorems reject $8\omega_0^4$. The bound $13/16$ quoted in the author report is internal to a proof. It is consistent with #94's exact $7/8$, since $3/4<13/16<7/8$.
   - `median_order` has no $p\ne2$ hypothesis, and a `#must_fail` control confirms this.
5. **#94.**
   - **Quartic.** `local_threshold` and `full_lattice` give the exact quartic $7/8$: $a\omega_0^m$ passes exactly when $|a|^8\le|2|^{7m}$. `fourth_cutoff` stores the degree-four cutoff: $\pi^{12}=8$ fails and $\pi^{14}=8\pi^2$ passes. The consumer adds that $\pi^{13}$ fails.
   - **Surface.** `exact`, `scalar_lattice` and `graded_tensor_lattice` give $I_m=2^{\lceil5m/4\rceil}\mathbb Z_2$ in every degree. `tensor_jump` gives $I_1^2=(16)\subsetneq(8)=I_2$, and `product_threshold` gives $5/4<7/4$.
   - **Frey.** `Frey.archive_threshold` gives slope $0$ on every semistable Frey equation $y^2+xy=x^3+a_2x^2+a_4x$ with integral $a_2,a_4$. It holds over every characteristic-zero field with a nonarchimedean $v$, $v(2)<1$, and at valuation subrings of any rank.
   - **Type II.** `TypeII.threshold` gives $7/8$ and `Control.threshold` gives $5/6$. `typeII_nonuniform` shows that the same literal `IsTateForm .typeII`, $v(\Delta)=6$ and conductor $6$ give opposite answers on $2^5\omega^6$.
   - **2-isogeny.** `pullback`, `invariant_differential`, `source_threshold` and `Target.threshold` give $E_1\to E_2$ from $7/8$ to $5/4$. `excesses` gives $3/8\ne1/4$.
6. **Author reports.**
   - The four reports have 119 line anchors. 117 resolve to stored declarations of the cited module. The other two point to #90's `triple_discLe_iff`, an input of #91, and to line 1291 of the #94 author consumer.
   - Every backticked theorem name in the #91 report is a stored public theorem.
   - The public-theorem counts reconcile exactly once instances, structure fields and generated lemmas are counted.
7. **Corpus.** The pin tracks 94 modules: 88 ledger rows that match their pinned blobs, #89 and #90 from Audit #30, and #91–#94 from this audit. They total `110,935` lines and `16,137` stored declarations. Forty-four `maxHeartbeats` commands in ten files exceed `1600000`; 36 of them are in #92–#94.

## 1. Scope, method and reuse

[computed] This audit produced every figure for #91–#94 from the pinned blobs. It used Lean `4.34.1` (`5045d0056413266e57c625dcd7c365b10e377c52`) and Mathlib `v4.34.1` (`d13f23b723b8a846827a245b89c10fc7d3f11612`). The `lean` binary has SHA-256 `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554` and `leanchecker` has `cfde41cb11dde58c84e9c60c551fd104bb2fc1104ad44dca932a923120272a35`, the same binaries as Audit #30. The audit has these layers:

- custody snapshots before the first Lean run, after the Lean runs, before writing, at each later HEAD and before publication;
- the mandated toolkit `verify-all` over #91–#94 and their six local helper modules;
- an independent rebuild of all 8 archive objects, the 10 local modules and the 8 consumer files from the TAR bytes and the pinned blobs;
- an independent proof-term walker over each module, checking 22 conditions;
- four auditor consumers that restate every load-bearing theorem at the auditor's own types;
- a SymPy cross-check of the numerical content;
- a source-hygiene scan of all 94 pinned modules;
- a reconciliation of the four author reports with the stored signatures;
- a Gate C reading against the pinned `STRENGTH_LEDGER.md`.

[computed] All Lean work ran in an auditor workspace outside the repository, on a `git archive` export of the pin. No Lean run wrote inside the repository, and no `.lake` directory of the repository was used. No other Lean lane was active. This audit reuses no earlier figure for #91–#94. It reuses two kinds of earlier result: the Gate-B ledger digests for the 88 modules certified before Audit #30, and Audit #30's certification of #89 and #90. The six helper modules were recompiled here.

## 2. Custody and repository state

[computed] Custody snapshots were taken at HEAD `7f5ff3c` before the first run, at HEAD `55b679a` after the Lean runs and before writing, and at HEAD `0d71842` while the report was checked and again just before it was copied into the repository. They agree on every item:

- the TAR *statements_only.tar* *(private archive)* (`346,624` B) has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`, with 41 regular members and one directory. It is untracked, so it is bound by this digest;
- all `41/41` archive files match the TAR, the working tree and the pinned blobs byte for byte, `314,896` B and `7,424` lines in total, with inventory digest `1ebeaff7def9bf84b9a34c2c96b91c24495a208fdb82042fd36c6a631174c336`;
- all 18 tracked inputs (8 targets, 4 author reports and 6 helpers) and all 4 tools equal their pinned blobs;
- `git status` on the tracked paths is empty.

| Item | File | Lines | Bytes | SHA-256 |
|---|---|---:|---:|---|
| #91 | [Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean) | 902 | 43,969 | `0c5579ac0c6a708df2a74db822306e4a480d13ec12f21455941df4739f2e2163` |
| #91 consumer | [Wave16_LaneA_Consumer.lean](../wave-16/Wave16_LaneA_Consumer.lean) | 144 | 7,197 | `afb740eef34f1f72622b026e3638554074aca8186695b51b9076955ecb039660` |
| #92 | [Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean) | 1,619 | 87,253 | `b797ea98199d7e2950c1e66a5c0c7d85599967bab9a902e46d74aa29280405dd` |
| #92 consumer | [Wave16_M92_Consumer.lean](../wave-16/Wave16_M92_Consumer.lean) | 234 | 12,047 | `ea90f68c6710210e63c626306a5912383664a5326e9289d00573872d54bdf4b2` |
| #93 | [Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean) | 3,594 | 186,287 | `ec0b358bef8a37319d2667070667af8cd14a4ebd893b8c32aa662bbb4091a7ee` |
| #93 consumer | [Wave16_M93_Consumer.lean](../wave-16/Wave16_M93_Consumer.lean) | 930 | 40,287 | `b9f6338315e66120d5ed58febb8c7d478fac29b67063f2f2f280b3a23b6218cd` |
| #94 | [Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean) | 5,150 | 300,700 | `071305c899493498e74b368fbad27d323ca623ffa679949d7a64bde5b4dd915c` |
| #94 consumer | [Wave17_M94_Consumer.lean](Wave17_M94_Consumer.lean) | 1,330 | 67,985 | `443bf1c25d924e02573a764065a962c9dc9b4a189759549bc161837afcd3e20c` |
| #91 report | [astra_w16_lane_a_dlog_cone_unification_lean.md](../wave-16/astra_w16_lane_a_dlog_cone_unification_lean.md) | 61 | 11,419 | `cc181dffb4f8493f88bea2df62c268fd06f28f9f4d5d290feafa1b12d5785203` |
| #92 report | [astra_w16_m92_seminorm_si10_elliptic_weil_lean.md](../wave-16/astra_w16_m92_seminorm_si10_elliptic_weil_lean.md) | 175 | 19,654 | `f623a8c586d2705be258d3093517dbadc7a1a603b02b351d070b63306081124d` |
| #93 report | [astra_w16_m93_universal78_rootstack_quartic_buium_lean.md](../wave-16/astra_w16_m93_universal78_rootstack_quartic_buium_lean.md) | 236 | 27,175 | `c515d69afe50627acaa0311e9dd9b1690730791dfb65bbffe6068b6e0813a9e8` |
| #94 report | [astra_w17_m94_quartic78_dim2_frey_typeii_lean.md](astra_w17_m94_quartic78_dim2_frey_typeii_lean.md) | 183 | 25,112 | `a89e24ef9d140572b5ac9a0fcbbdeab412c06a8ac73696592368525a089273b3` |
| toolkit | *lean_4341_toolkit.py* *(private archive)* | 943 | 44,486 | `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9` |
| validator | [validate_wiki.py](../../wiki/tools/validate_wiki.py) | 263 | 12,397 | `dd5e327602abb10b5c67e68b3df8e89d1903b6ffa05b11657c19efd80d42011c` |
| publisher | [submit_inbox.py](../../wiki/tools/submit_inbox.py) | 64 | 2,371 | `997703b9745d72b294dc735fb2d5b9e4c2cb107f8f59d2248c352ef27e763c8b` |

[computed] The six helper modules equal their pinned blobs:

| Helper | Lines | SHA-256 |
|---|---:|---|
| `Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent` | 1,581 | `7fbd98b62148dfba6c2750877f81b219e4bc009f954faa88bac9ebde4b655eb1` |
| `Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow` | 5,428 | `6df8f7e1466d3b122ac98e3caeabacf2ef3922604ba77fe539244f7ae8d62df7` |
| `Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc` | 597 | `cc734664a3c71cc9d023fadbc5eec3b528a1229358364d47a97690116175cc70` |
| `DirectArrow_W12_AllDiscToForms_RemainingPairs` | 5,202 | `e786ae4c8ab9f992e8e752672cf779994d7dc3912fe6109436d1df537352b9c1` |
| `DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional` | 3,172 | `dc7343c7107624576ee3c0f2e4d992fa6e808875ba377618fec0ad3dd798fcc0` |
| #90 `DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1` | 4,497 | `5d65d9e775e06e427dc51c8f6609190211e854d0d0603864851fce6b3ac01dc9` |

[read] **HEAD drift.** HEAD moved from `7f5ff3c` to `0d71842` during the audit. The nine intervening commits are `5ba5c3c`, `deacc36`, `188395c`, `a7dc7ce`, `7d4212c`, `55b679a`, `29a4dc8`, `66f2c1c` and `0d71842`. They add 26 files (`+11,091` lines): 8 check scripts, 8 Wave 17 reports, 1 Wave 12 file and 9 wiki inbox entries. They modify or delete none. None of them touches `attacks/lean_direct`, a target, an author report, a consumer, the archive, the TAR, the tools, `STRENGTH_LEDGER.md`, `wiki/ledger` or `wiki/pages`. No `.lean` file was added, so the tree still tracks 94 modules. `STRENGTH_LEDGER.md` (`8372b7a1576b517c37551d2f2f63213db348023d316ebf1f879ee668e6449b54`) and `gate-b-v16.tsv` (`674d72dd65e41e0729e8cbe874264f426d8a20811cee7afb31ab835a3940c457`) are unchanged between pin and HEAD.

## 3. Toolkit `verify-all`

[computed] The pinned toolkit ran `verify-all` on #91–#94 and their six local helpers in one invocation. That is compile, `leanchecker -v` replay and the stored-declaration axiom audit. It ran from 15:36:08Z to 16:14:07Z, took `2,279.158` s wall time and exited `0`, with `10/10` rows passing. Only the toolkit's generated heartbeat cap was changed, in memory, from `maxHeartbeats 0` to `1600000`. The template SHA-256 changed from `1de5019b960ac2e4410a22778d05ca1f01ca66d9203a34679e46c0c0a1f7621c` to `5721d9565b66cce17fa9d3b0a4e8749e28b8fbacb9c5580cc577228db26cfeee`. Every row has these properties:

- `0` warnings and `0` errors;
- replay exit `0`;
- no nonstandard axiom and no nonstandard declaration;
- no placeholder dependency and no failed control;
- `type_checks_ok`.

| Module | Compile s | Replay s | Audit s | Stored declarations / theorems | Positive controls | `.olean` SHA-256 |
|---|---:|---:|---:|---:|---:|---|
| #91 | 30.328 | 16.618 | 25.110 | 150 / 127 | 4/4 | `3bed0a5ee857c5bac08ebd2f20c0919f4921f1201cf64bf3eb3952d6549fc12a` |
| #92 | 82.323 | 21.771 | 21.126 | 269 / 224 | 4/4 | `5477261182d35f44fc2f0c794976958f9ee339964d9b2d8504b3f2fc84945936` |
| #93 | 225.243 | 45.116 | 18.412 | 498 / 415 | 6/6 | `86371d649ac6f62b9494cea4611e1a9819632bb1fce20998ecb78e8be0a158af` |
| #94 | 565.175 | 54.901 | 5.571 | 781 / 683 | 8/8 | `2ebfc052697971417e097610af95cca26b380e5d5ecbee19e299d63420a58c09` |
| `Wave10_..._FormsLe_And_SingleDifferent` | 54.141 | 15.999 | 23.959 | 331 / 292 | 2/2 | `e2527b7adf40c0705d96d4ff24e7700e68853747b8c7c15edd592e8158abf3f2` |
| `Wave10_..._TwoSidedHeight_And_FreyArrow` | 153.777 | 34.882 | 31.317 | 723 / 632 | 3/3 | `1f0e7b4173c75b0f62708db67e457d8bd72bd992c765c4c307bd3c0a17f0cd92` |
| `Wave11_..._Genus0Abc` | 27.439 | 23.112 | 36.829 | 63 / 61 | 3/3 | `d6687904194644b459209058a2a143bb1cfa91dd42601cee6a484feac266275e` |
| `..._AllDiscToForms_RemainingPairs` | 176.343 | 35.701 | 29.667 | 659 / 550 | 1/1 | `0226d360d38a6febb79ae5d2a227042c7fc5f6868e39d6f3da6f8ef69a1238ae` |
| `..._Pair3_DiscHeightAt_HeightWith_Unconditional` | 150.140 | 29.621 | 15.113 | 447 / 370 | 1/1 | `39a8ee18f5ef782be4fa8717dd57a29dad9e1e4e5dccb25deee6e4f002a59fe0` |
| #90 | 112.026 | 40.605 | 25.852 | 510 / 429 | 3/3 | `522248b4c4063c52a9db4b8f396dd2aba34d540a50e496153898b9f08a5d19f1` |

[computed] The four target `.olean` digests equal the digests recorded in the author reports. #90's equals the digest certified by Audit #30. The timings are indicative: the toolkit run overlapped with the auditor's own fresh rebuild, which ran in a separate build directory on the same machine.

## 4. Fresh rebuild from the TAR bytes

[computed] All eight archive objects were compiled from the TAR members. Each exited `0` with exactly one warning, the `sorry` of its own `statement` placeholder. Every `.olean` is byte-identical to the one the toolkit used:

| Archive file | Compile s | `.olean` SHA-256 |
|---|---:|---|
| `SharpMordellConjecture` | 26.207 | `bef694527e0183b9bd8b06af951e677da1bf7b3a138f593720c00ad1a0c111b8` |
| `SzpiroConjectureSharp` | 15.672 | `26321aca895bb99927bd975622d574109718f0702410cccd4192718f54383efd` |
| `LangSilvermanConjecture` | 22.026 | `0d8ab5bfb77c8481c6f473c4e27730669f9ba721a7f55b282719b6fa9fa95401` |
| `BombieriLangHeights` | 19.553 | `4c9ca16123cb907b67f0fd17e5afffc75226be051ba7c29ce1122240222951d0` |
| `SzpiroConjecture` | 18.158 | `d5e127c9aa63b066d2cb09224140de65595de46780756b1df8844833a525ecef` |
| `AbcInequalityRationals` | 16.193 | `d6125c756d093a6c503366be4f3a68024a94689b6e7ffab9159cced9a9dfd3db` |
| `BogomolovMiyaokaYau` | 21.017 | `fff087daa6603644c2ef05c9470a55a85fe5a4078ba362c78d7e7629f60c0541` |
| `HeightConjecture` | 26.432 | `30077cd15a35b767816f120ddce4c65da207134f3c2ad4f483222d3e347c514d` |

[lean-direct] The ten local modules were then rebuilt against these archive objects in dependency order. Each was replayed with `leanchecker -v`. All have compile and replay exit `0`, `0` warnings and `0` errors. Every `.olean` is byte-identical to the toolkit's. Compile and replay times in seconds:

- #91: `31.492` / `16.125`;
- #92: `86.288` / `21.275`;
- #93: `240.125` / `51.677`;
- #94: `345.910` / `56.044`;
- the helpers: `53.338` / `15.010`, `148.180` / `26.068`, `17.817` / `12.234`, `202.387` / `31.862`, `98.044` / `23.079` and, for #90, `114.621` / `37.980`.

[lean-direct] The four author consumers and the four auditor consumers were compiled against the fresh objects and replayed. Every compile log of the eight files is free of warnings and errors.

| Consumer | Kind | Lines | Source SHA-256 | Compile s / replay s | `.olean` SHA-256 |
|---|---|---:|---|---:|---|
| `Wave16_LaneA_Consumer` | author | 144 | `afb740eef34f1f72622b026e3638554074aca8186695b51b9076955ecb039660` | 17.665 / 16.382 | `cab6c203520ab21aac08528951d549b89352f7cc7128e5973e330d52a6edce61` |
| `Wave16_M92_Consumer` | author | 234 | `ea90f68c6710210e63c626306a5912383664a5326e9289d00573872d54bdf4b2` | 5.300 / 3.527 | `8b71ba338191b7962e974ba41649ca60201b681fd1b062bc13a733cf3ca53248` |
| `Wave16_M93_Consumer` | author | 930 | `b9f6338315e66120d5ed58febb8c7d478fac29b67063f2f2f280b3a23b6218cd` | 7.266 / 3.433 | `08cb9467339b51df52780436cc77a5798fd3fb6bf2dbdbabc396f7471362b1ca` |
| `Wave17_M94_Consumer` | author | 1,330 | `443bf1c25d924e02573a764065a962c9dc9b4a189759549bc161837afcd3e20c` | 15.541 / 3.663 | `46b32af67c1ae196290834bd0c3b7d0ceb7f043d022718bc936b4bc4ad6e5dec` |
| `GateB31FreshM91` | auditor | 606 | `b206b1de11679b30350462f69c6b9c692c75e2911f28c789fce2ec0252ef5957` | 11.099 / 3.742 | `0272dba654cc87ae8a00ad2088b37b505613c65eb2148e8b5b2673238f9a5888` |
| `GateB31FreshM92` | auditor | 622 | `ed339b9991eee9d6bcc0ba048b093ba279251692a612244681704427658f0a4f` | 14.357 / 3.855 | `60720dea9ec909283b4f18fa9d89f9787982c381500d6614b2c5b4b19afebd27` |
| `GateB31FreshM93` | auditor | 637 | `ac57dd260cd3a5c6aa5e5d0dec2050c40d2cde26f9e5e0b955fcf561b5cf1b86` | 19.145 / 3.747 | `31e1dd5f68e847f58704b1e36a100f8316f9de6386167ff8bcd74c9e47b64d32` |
| `GateB31FreshM94` | auditor | 739 | `8ae6f00307c80ba1f1a337285a83899d0637e00c79fa3be45a2edd64bd41406c` | 45.627 / 4.370 | `3194ac63bc6f2849e625e4c01f5150ec4152107eef77232a38e89b48b8a06e79` |

[read] The author consumers set these options:

- `maxHeartbeats` caps: `800000` for LaneA, `1800000` for M92, and `1800000` in 27 places for M93;
- `warningAsError true` in M92 and M93;
- `maxHeartbeats 2200000` and `backward.isDefEq.respectTransparency false` (consumer line 1039) in M94.

The M94 consumer ends with a `run_cmd`. It contains the only `sorryAx` token among the author consumers, as a positive control: it requires that each of the eight archive placeholders `*.statement` depends on `sorryAx`. It succeeded.

## 5. Independent kernel inspection

[lean-direct] An independent walker reads each compiled module from the toolkit objects with a `1600000` heartbeat cap. It follows the types, values, constructors, recursor rules and inductive back edges of every stored constant. Its closure is therefore a superset of the closures the authors computed. It checks 22 conditions, and all four modules pass `22/22`:

- the walker, `Lean.collectAxioms` and `#print axioms` agree with `0` mismatches on every stored declaration;
- the closure axioms are exactly `{propext, Classical.choice, Quot.sound}`;
- `sorryAx`, custom axioms, `opaque`, `extern`, `implemented_by` and archive placeholders are absent;
- no stored type mentions an archive `Statement`;
- no stored declaration is `unsafe`;
- each archive `statement` placeholder is a positive control: it contains `sorryAx` and lies outside the module closure.

| | #91 | #92 | #93 | #94 |
|---|---:|---:|---:|---:|
| Walker seconds | 55.613 | 53.341 | 66.256 | 24.504 |
| Stored declarations | 150 | 269 | 498 | 781 |
| Kinds | def 23, theorem 127 | def 45, theorem 224 | def 83, theorem 415 | def 92, theorem 683, inductive 2, constructor 2, recursor 2 |
| Public theorems / public defs | 36 / 16 | 35 / 31 | 109 / 70 | 167 / 70, plus 6 other public |
| Private theorems / private defs | 22 / 7 | 75 / 14 | 48 / 12 | 46 / 13 |
| Auxiliary | 69 | 114 | 259 | 479 |
| Axiom sets: three · two · one · none | 130 · 13 · 7 · 0 | 230 · 7 · 31 · 1 | 319 · 39 · 110 · 30 | 517 · 66 · 159 · 39 |
| Closure constants (author) | 82,299 (82,299) | 81,767 (81,767) | 46,720 (46,718) | 48,892 (48,892) |
| Positive controls | 4/4 | 4/4 | 6/6 | 8/8 |
| Arrow-scan comparisons, hits | 9,600, 0 | 17,216, 0 | 137,448, 0 | 574,816, 0 |
| Types mentioning archive constants | 34 | 35 | 48 | 68 |
| Walker receipt SHA-256 | `d14a5b5e96f9acc30341a90af1abb5a0a33e3aae0e26322697760966c17f494e` | `c8eae0dfdd133bf5d28dbde772f6e660d006117e8bcfef8f66efa1547c39f8f8` | `d32be714691280686b28dfe272408faf79ddc49e575d27f4fa167df89fb3ce47` | `cd168211977e591acc459e428b2774d25cc8f0f59798819753cad38465fb6b35` |

[lean-direct] The closure counts differ in one place only. For #93 the walker counts 46,720 constants and the author 46,718. The walker also follows constructors and recursor rules, so the difference is method, not content. The arrow scan compares every stored type with the whole-file archive types. It finds no stored arrow between archive statements in any module.

[lean-direct] Each module uses these archive constants (used of stored):

- #91: `SharpMordellConjecture` 49 of 330, `HeightConjecture` 17 of 158, `BombieriLangHeights` 17 of 144 and `AbcInequalityRationals` 0 of 10;
- #92: `SharpMordellConjecture` 34 of 330 and nothing else;
- #93: `SzpiroConjecture` 26 of 89, `SharpMordellConjecture` 6 of 330 (`IsIntegralForm`, `IsLogarithmic`, `power`) and `AbcInequalityRationals` 1 of 10 (`naturalRadical`);
- #94: `SzpiroConjectureSharp` 26 of 98, `SzpiroConjecture` 21 of 89, `LangSilvermanConjecture` 7 of 185 (`InLogLattice`), `SharpMordellConjecture` 6 of 330 and `BombieriLangHeights` 2 of 144 (`PluriForm`).

#94 reaches `SzpiroConjecture` only in proof values, through #93. None of its stored types mentions it.

[lean-direct] #93 and #94 each own eight compiler-generated equation theorems `KodairaSymbol.componentCount.eq_1` … `eq_8` in the archive namespace. They belong to `SzpiroConjecture` for #93 and to `SzpiroConjectureSharp` for #94. They are generated by unfolding the archive's `componentCount` and are allowed. #94's closure draws 169 constants from #93, 30 from `..._AllDiscToForms_RemainingPairs` and 5 from #90.

[lean-direct] #94 stores one non-`safe` declaration, `Wave17.M94.Order.tiesAux._unsafe_rec`. It is the compiler's `partial` twin of the structurally recursive `Order.tiesAux` ([L106-L108](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L106-L108)). No stored declaration refers to it and it is outside every theorem's closure. The hygiene token scan finds no `partial` or `unsafe` keyword in the source.

[computed] **Count reconciliation with the authors.** The walker's public-theorem count includes Prop-valued instances, Prop structure fields and generated lemmas. The author reports count source-level signatures. The two reconcile exactly:

- #91: $36=34+2$, the extra two being Prop-valued `IsScalarTower` instances;
- #92: $35=31+1+2+1$: the named Prop instance `pIdeal_prime`, two anonymous Prop instances and `Elliptic.value.congr_simp`;
- #93: $109=101+1+5+2$: one named and five anonymous Prop instances, and two `congr_simp` lemmas;
- #94: $167=135+1+4+21+2+4$:
  - one named and four anonymous Prop instances;
  - 21 Prop structure fields, 14 of `Surface.Square` and 7 of `Surface.CurveOrders`;
  - two `congr_simp` lemmas;
  - four generated lemmas: `Order.tiesAux.eq_def`, `Square.mk.inj`, `Square.mk.injEq` and `Square.mk.sizeOf_spec`.

The authors' counts of 34, 31, 101 and 135 public theorems agree. So do their stored-declaration and theorem totals: 150/127, 269/224, 498/415 and 781/683.

## 6. Source hygiene

[computed] The hygiene scan read all 94 pinned modules: `110,935` lines and `5,475,998` B. It found `0` occurrences of each of these tokens: `sorry`, `sorryAx`, `admit`, `axiom`, `unsafe`, `partial`, `implemented_by`, `extern`, `native_decide`, `ofReduceBool`, `opaque`, `skipKernelTC` and `csimp`. No file has a carriage return or lacks its final newline. #91 and #92 set `autoImplicit false`, `relaxedAutoImplicit false` and one `maxHeartbeats` cap at file level. #93 and #94 set `autoImplicit false` and a `maxHeartbeats` cap in each section.

[computed] **`maxHeartbeats` caps above the audit cap.** The corpus has 244 `maxHeartbeats` commands, and 44 of them in 10 files exceed `1600000`. These are the caps in the four targets:

| Module | `maxHeartbeats` caps | Above `1600000` |
|---|---|---:|
| #91 | `800000` ×1 | 0 |
| #92 | `1800000` ×1 | 1 |
| #93 | 1.1M ×2, 1.2M ×4, 1.25M ×3, 1.3M ×2, 1.4M ×6, 1.5M ×3, 1.6M ×2, 1.8M ×2, 1.9M ×1 | 3 |
| #94 | 0.8M ×2, 1.2M ×1, 1.4M ×3, 1.6M ×15, 1.8M ×17, 2.0M ×3, 2.2M ×1, 2.4M ×10, 3.0M ×1 | 32 |

The other 8 are in seven earlier modules, all of which match their ledger digests. The caps above `1600000` govern elaboration only. The kernel replay in `leanchecker` does not use them, and every replay passed.

[read] **Other options and surface.**
- #94 sets `backward.isDefEq.respectTransparency false` in one section, [L4125](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4125-L4125). The section runs from line 4123 to line 4275 and builds the concrete product field. Its five local instances ([L4211-L4215](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4211-L4215)) give `CharZero` to $L_1=\mathbb Q_2((X))$ and $L_2=L_1((X))$, and `Algebra`, `Module` and `SMul` over $\mathbb Q_2$ to $L_2$. The global instances `functionFieldAlgebra` and `functionFieldCharZero` ([L4250-L4251](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4250-L4251)) are `inferInstance` on the abbreviation `FunctionField` and are elaborated with these local instances in scope. #94 also has three other local instances, at lines 1941, 2050 and 4999.
- #94 has five `attribute [local simp]` lines for `Order.one`, `Order.mul`, `Order.neg` and `Order.pow`.
- #93 has one `local macro "alg_constants"` ([L2395-L2397](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L2395-L2397)), a `solve_by_elim` wrapper over algebraicity lemmas. It also has one global `NumberField Field₄` instance and five local instances.
- #92 has six local instances, two `attribute [local instance]` lines and one named global instance, `pIdeal_prime`.
- #91 has three local instances at [L400-L404](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L400-L404).

None of these changes an archive definition.

## 7. Fresh consumers

[lean-direct] Each auditor consumer imports only Mathlib, the archive files its module uses and the module itself. It checks these things:

- it restates each load-bearing theorem at the auditor's own types, a **gate**, with the strongest equality level the elaborator reaches;
- it compares the stored values of key definitions with the auditor's literal expectation;
- it proves consumer theorems from the stored results;
- it checks that no stored theorem proves an archive `Statement` or its negation;
- it runs negative controls with `#must_fail`, including self-tests;
- it checks ownership and unique basenames of the cited constants;
- it re-declares every public theorem from its stored type;
- it prints the axioms of every consumer theorem.

Every command reported `OK`.

| | #91 | #92 | #93 | #94 |
|---|---|---|---|---|
| Gates | 11: 3 identical, 5 up to binder names, 1 up to `let` kind, 2 reducible-defeq | 11: 5 identical, 5 up to binder names, 1 reducible-defeq | 15: 4 identical, 4 up to binder names, 1 up to `let` kind, 6 reducible-defeq | 22: 5 identical, 3 up to binder names, 4 up to `let` kind, 10 reducible-defeq |
| Literal values / `#defeq` | 3 / 0 | 2 / 0 | 9 / 2 | 5 / 2 |
| Consumer theorems | 2 | 5 | 3 | 4 and one `example` |
| `#no_stored_proof` (constants scanned) | 4 (150) | 4 (269) | 4 (498) | 6 (781) |
| `#must_fail` | 6 | 6 | 5 | 6 |
| Owner / basename checks | 19 / 3 | 13 / 3 | 11 / 3 | 12 / 4 |
| Public theorems re-declared | 36 | 35 | 109 | 167 |
| `#print axioms` lines | 13 | 16 | 18 | 26 |

[lean-direct] Every `#print axioms` line lists `[propext, Classical.choice, Quot.sound]`. The one exception is #94's `surface_orders`, which `decide` proves with no axioms. The `#no_stored_proof` targets are these:

- #91: `SharpMordellConjecture.Statement` and its negation, `HeightConjecture.Statement` and `BombieriLangHeights.Statement`;
- #92: `WeilOfDiscs`, `DiscsOfWeil`, and `SharpMordellConjecture.Statement` and its negation;
- #93: `AbcInequalityRationals.Statement` and its negation, `SzpiroConjecture.Statement` and `SharpMordellConjecture.Statement`;
- #94: `LangSilvermanConjecture.Statement` and `SzpiroConjectureSharp.Statement`, each with its negation, and `SharpMordellConjecture.Statement` and `BombieriLangHeights.Statement`.

[lean-direct] **Consumer theorems.**
- #91: `refutation_is_genus_zero_and_vacuous` proves four things about `(triplePair 1 9)`: its curve has genus `0`, `FormsLe` holds at every real `h` for every expansion, `DiscLe 0` fails and `DiscLe (log 9)` holds. `wild_values` gives $\lceil7m/8\rceil=1,4,7$ at $m=1,4,8$.
- #92:
  - `no_seminorm_two` and `theta_fails_two` instantiate the two obstructions at $p=2$.
  - `si10_canonical_shape` restates the SI-10 witness in the shape of the finite-place clause of `CanonicalLe`: a section `s` with leading value `a'`, `IsLogarithmic (s • power m (D t))` at $|\cdot|_p$, and $|a'|_p=1$.
  - `lower_log17` gives $w(a)<h+\log17$.
  - `sandwich` gives an attained `h` with $h-\log2\le w(a)\le h+\tfrac14\log78339$.
- #93: `buium_dyadic` is the median identity at $p=2$. `minus_x_threshold` puts $y^2=x^3-x$ in the stratum at $7/8$. `minus_x_degree_eight` shows that $2^6$ fails and $2^7$ passes in degree 8.
- #94: `quartic_cutoff_12_13_14` gives `¬I 12`, `¬L 12`, `¬I 13`, `¬L 13`, `I 14` and `L 14` for both archive predicates. `surface_strict_inclusion` gives $I_1^2\subsetneq I_2$, `surface_orders` gives $\lceil5m/4\rceil=2,3,4,5$, and `isogeny_excesses` gives $7/8-6/12\ne5/4-12/12$. The `example` instantiates `typeII_nonuniform` at the first control.

[lean-direct] **Negative controls.** Each control either asserts a wrong type for a stored theorem or states a false `example`. Each must fail, and does:
- #91: `wildOrder_le_iff` with `7 * m ≤ 7 * k`; `logarithmic_iff` with `v a < 1`; `wildOrder 8 = 8`; and $\neg$`IsLogarithmic` of $\omega_0^{\otimes2}$ at the trivial absolute value.
- #92: `two_sided` with $\log78338$; `numerical_constant` with `16 ^ 4`; `theta_square_fails 3` at the type of $p=2$; and $78339<16^4$.
- #93: `median_order` with an added hypothesis $p\ne2$; `relation` without the factor 2; and `graded_membership` with divisor $2^m$.
- #94: `strict_cost` with `= 5 / 4`; `order_le` with `7 * m ≤ 8 * k`; `excesses` with `3 / 8 = 1 / 4`; and `order 2 = 2`.

Each consumer also contains the self-tests `#must_fail example : False := _` and a doubled `#must_fail` around a true statement.

[read] **Iterations.** The auditor consumers needed iterations before the certified run. All changes were to the auditor's own text, never to a module:
- binder names were prefixed with `_` or made anonymous to silence unused-variable warnings;
- `noncomputable` was added to three `RingEquiv` examples in M93;
- one literal-value expectation in M94 was corrected. The stored `Surface.tensorMember` has no `[CharZero K]` binder, because Lean omits an unused section variable, and the first expectation had included it.

The certified run compiled all four with 0 warnings and 0 errors.

[computed] The informative round-trip scan pretty-prints each public theorem type, re-parses it and re-elaborates it outside the module's namespaces:

| | Identical | Up to binder names | Reducible-defeq | Default-defeq | Different | Unparsed | Unresolved | Not elaborated |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| #91 | 6 | 13 | 2 | 1 | 2 | 2 | 5 | 5 |
| #92 | 12 | 11 | 0 | 0 | 2 | 2 | 3 | 5 |
| #93 | 24 | 54 | 4 | 0 | 5 | 9 | 11 | 2 |
| #94 | 10 | 91 | 7 | 1 | 9 | 28 | 14 | 7 |

The scan is not a gate. The non-identical rows are printing artifacts: open namespaces, local notation, coercion arrows and elaboration order. Every load-bearing theorem is covered by a gate, and every public theorem is re-declared from its stored type.

## 8. Module #91 specification audit

[lean-direct] The archive predicates are read from the pinned TAR members:

- `IsIntegralForm` ([SharpMordellConjecture.lean L91-L93](../../statements_only/statements_only/SharpMordellConjecture.lean#L91-L93)) quantifies over every valuation subring of $F((X))$ that extends `v`. There it asks for one $u$ in the subfield generated by `A` with $\mathrm{val}(\eta)\le\mathrm{val}(u'/u)^m$.
- `IsLogarithmic` ([L413-L414](../../statements_only/statements_only/SharpMordellConjecture.lean#L413-L414)) asks, at every extending valuation subring `W`, for $\omega=c\cdot(u^{-1}du)^{\otimes m}$ with $c\in W$.
- `RegularOn`, `IsSmoothPlace` and `smoothMultipliers` are in [HeightConjecture.lean L153-L162](../../statements_only/statements_only/HeightConjecture.lean#L153-L162).

| Block | Stored statements | Verdict and exact scope |
|---|---|---|
| 91-A One cone for four predicates | [`dlogCone`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L25-L26), [`integral_iff`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L29-L34), [`logarithmic_iff`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L45-L49), [`divisorial_iff`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L68-L73) | **PASS.** Both sides use the literal archive predicates, with no added hypothesis: `MilnorWood.IsIntegralForm`, `SmoothCurve.IsLogarithmic` and [`IsDivisorialForm`](../../statements_only/statements_only/BombieriLangHeights.lean#L156). The first two are gated up to binder names, and `divisorial_iff` is re-declared from its stored type. A `#must_fail` control rejects a version of `logarithmic_iff` with a strict valuation condition. |
| 91-B A single unit witness on the top-form line | [`regularOn_iff_sum_cone`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L120-L122), [`topForm_finrank`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L222-L223), [`regularOn_iff_unitWitness`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L229-L232), [`smoothMultipliers_iff_sum_cone`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L246-L252), [`smoothMultipliers_formIn`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L311-L320) | **PASS.** The forms on the top-form line $\bigwedge^g\Omega_{K/L}$ that satisfy `Neron.RegularOn L O` are exactly $c\cdot d\log u_1\wedge\dots\wedge d\log u_g$ with $c\in O$ and $u_i\in O^\times$, for every valuation subring `O`. The hypotheses `[CharZero L]` and a transcendence basis `t` hold for every function field of characteristic 0. `smoothMultipliers_formIn` applies this to the literal `TopFormModel.formIn` after base change along an `IsCompositum` square. `regularOn_iff_unitWitness` and `topForm_finrank` are gated. |
| 91-C Wild order | [`wildOrder`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L499), [`wildOrder_le_iff`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L501), [`wild_strict_ideal_power`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L523-L525), [`local_integral_iff_wildOrder`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L532-L541), [`integral_requires_wildOrder`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L555-L563) | **PASS.** `wildOrder m` is $\lceil 7m/8\rceil$ (literal value checked), and `wildOrder m ≤ k ↔ 7m ≤ 8k`. $(\pi^{w(1)})^8\subsetneq(\pi^{w(8)})$ holds for every nonzero nonunit $\pi$ of a domain. The local equivalence assumes a valuation datum: $\pi$ has value $\delta^8$, and $\delta^7\vert\omega\vert$ bounds every log-derivative and is attained. This hypothesis is satisfiable: the module's own `GradedChart` realizes it in `archive_endpoints` (91-D). #93 proves the $(\mathrm{III},6)$ threshold by its own route and reuses `wildOrder`. |
| 91-D Witnesses | [`Plane.logarithmic_not_additive`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L371-L375), [`RationalLine.dtOverT_archive`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L479-L481), [`GradedChart.archive_endpoints`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L649-L652), [`InfinityChart.isPluriform_iff_zero`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L722-L723) | **PASS** for `dtOverT_archive`: $dt/t$ is `IsLogarithmic` at every `v`, but its degree-one exterior representative is not `RegularOn` at the valuation subring `atZero` of $\mathbb Q(t)$ at $t=0$. **PASS** for `isPluriform_iff_zero`. **QUALIFY** for `logarithmic_not_additive`, which is stated at `AbsoluteValue.trivial` only; #92's `scaled_fails` with $a=1$ gives the sum's failure at every prime. **QUALIFY** for `archive_endpoints`, which takes $A=\top$ in $\mathbb Q((X))$, the trivial absolute value and $\eta=(t^8)^k(t^{-8})^m$. There the exponents $1$ and $7$ come from the chart's normalization. |
| 91-E Forms refutation | [`MarkedLine.formsLe_expansion`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L870-L872), [`four_marked_line`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L880-L885), [`holomorphic_forms_do_not_imply_disc`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L890-L893) | **PASS** for literal binding. The pair is the literal `SmoothCurve.Pair ℚ` `triplePair 1 9`, with marks $0,1,9,\infty$, and the predicates are the literal `IsExpansion`, [`regularOff`](../../statements_only/statements_only/SharpMordellConjecture.lean#L126-L127), [`FormsLe`](../../statements_only/statements_only/SharpMordellConjecture.lean#L99-L105) and [`Pair.DiscLe`](../../statements_only/statements_only/SharpMordellConjecture.lean#L638-L642). `four_marked_line` and `holomorphic_forms_do_not_imply_disc` are gated identically. **QUALIFY** for scope. The curve has genus 0. `FormsLe` holds at every real `h`, negatives included, only because every positive-degree pluriform on `regularOff j` is `0` (`isPluriform_zero`). So the premise $(\eta_v)_0\ne0$ at an infinite place cannot be met. `DiscLe h ↔ log 9 ≤ h` comes from #90's `triple_discLe_iff`. The refutation is at $h=0$ and says nothing about positive genus. |

## 9. Module #92 specification audit

| Block | Stored statements | Verdict and exact scope |
|---|---|---|
| 92-A Homogeneous seminorm | [`gauss_base`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L76-L77), [`scaled_fails`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L87-L88), [`no_seminorm`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L94-L98), [`gauss_localization`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L198-L199) | **PASS.** The statements hold for every prime `p` with `[Fact p.Prime]` and have no $p\ne2$ hypothesis; the consumer instantiates `p = 2`. The Gauss valuation `gauss p` extends $\vert\cdot\vert_p$, and its valuation ring is the localization at $(p)$. $a\cdot(\omega_0^{\otimes2}+\omega_1^{\otimes2})$ fails the archive `IsLogarithmic` at $\vert\cdot\vert_p$ for every nonzero $a\in K$. Hence no `N` is $\vert\cdot\vert_p$-homogeneous over ℚ and subadditive with unit ball `IsLogarithmic`. Scope: $K=\mathrm{Frac}\,\mathbb Q[s,t]$ has transcendence degree 2 and is not the function field of a curve. The archive `IsLogarithmic` is generic in `K/k`, so the binding is literal. |
| 92-B Rank-one square | [`fieldD_constants`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L349), [`theta_square_ne`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L403), [`theta_square_fails`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L408-L409), [`determinant_scaled`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L453), [`theta_square_rank`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L457) | **PASS.** $\theta=ds+s\,dt$ is killed by $\partial_t-s\partial_s$, whose kernel is $\mathbb Q$. The square $\theta^{\otimes2}\ne0$ has Euler-matrix rank 1 and fails at every prime. The scaled sum has determinant $a^2$. |
| 92-C SI-10 witnesses | [`tensor_identity`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L516-L518), [`section_at_marks`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L537-L539), [`regularOff_eq`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L662), [`laurent_identity`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L681-L682), [`si10`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L702-L712) | **PASS** as stated. `si10` holds for coprime $a+b=c$ with $a,c\ne0$, every prime and every degree `m`. It chooses $(d,e)$ among $(c,0)$, $(a,0)$ and $(c,a)$, and proves these: <br>- the literal [`IsSection`](../../statements_only/statements_only/SharpMordellConjecture.lean#L433-L434) at the archive point `point ℚ 1 0`, the point at infinity of the marked line, with the marks `marks a c`;<br>- `IsLogarithmic` of $(d\log u)^{\otimes m}$ at $\vert\cdot\vert_p$;<br>- `IsIntegralForm` on the literal `regularOff j`, shown equal to the line ring;<br>- leading coefficient $(e-d)^m$ of order 0, with $\vert(e-d)^m\vert_p=1$ and the unit property in every extension.<br>**QUALIFY.** The absolute value is `Rat.AbsoluteValue.padic p`, not a `FinitePlace ℚ`; the two have the same integer ring. `IsLogarithmic` holds by attainment with $c=1$. `si10_canonical_shape` gives the finite-place clause shape of [`CanonicalLe`](../../statements_only/statements_only/SharpMordellConjecture.lean#L436-L441). The `IsParameter`, mass and finiteness clauses are not addressed, and no `CanonicalLe` instance is proved. |
| 92-D Elliptic divisor height on $y^2=x^3-2x$ | [`value`, `ideal`, `w`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L742-L744), [`quotient_degree`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L746-L747), [`numerical_constant`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L932), [`catalan_disc`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L1029-L1034), [`upper`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L1112-L1113), [`pole_elimination`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L1374-L1380), [`lower`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L1542-L1543), [`two_sided`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L1598-L1600), [`all_nonzero_points`](../lean_direct/Wave16_M92_SeminormObstruction_SI10Dlog_And_EllipticWeilDisc.lean#L1606-L1610) | **PASS** for the arithmetic. Every rational affine point and every nonzero point of the literal `WeierstrassCurve ℚ` $\langle0,0,0,-2,0\rangle$ satisfies the lower bound and the attained upper bound, with $c_1=\tfrac14\log78339$, $78339=\tfrac{26113}{96}\cdot2^5\cdot3^2<17^4$, and $c_2=\log2$. The predicate is the literal [`DivisorHeightLe`](../../statements_only/statements_only/SharpMordellConjecture.lean#L188-L193) at genus 1. **QUALIFY.** Three points limit the scope:<br>- The algebra is the module's Catalan-expansion algebra `Wave10Core.A`, with $I=\ker(\mathrm{ev}_{(a,b)})$.<br>- $w(a)=\tfrac14 h(a^2/2)$ is module-defined.<br>- `DivisorHeightLe g I (finrank ℚ F · h)` is the second clause of `Pair.DiscLe` at $F=\mathbb Q$. No genus-1 `SmoothCurve` or `Pair` is built, the first, polynomial, clause is not addressed, and `#no_stored_proof` confirms that neither `WeilOfDiscs` nor `DiscsOfWeil` is stored. |

## 10. Module #93 specification audit

[read] The Tate predicates are the literal `SzpiroConjecture` definitions, [`IsTateForm`, `IsModelOf`, `oggValues` and `conductorExponent`](../../statements_only/statements_only/SzpiroConjecture.lean#L135-L155). The conductor exponent is `sInf` of the Ogg values over all integral models.

| Block | Stored statements | Verdict and exact scope |
|---|---|---|
| 93-A Universal $(\mathrm{III},6)$ threshold | [`universal_threshold`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L3049-L3054), [`local_stratum`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L3087-L3091), [`benchmark_curves`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L3109), [`local_coefficient_lattice`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L3153-L3161), [`native_graded_ring`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L3219-L3226), [`short_normal_form`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L1188-L1191), [`tate_stratum`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L3233-L3239) | **PASS.** Both archive predicates are literal; [`logTest`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L1558-L1559) unfolds to `IsLogarithmic`. The theorem covers these cases:<br>- every field `F` with `j : F →+* ℚ₂` and $v=\Vert j(\cdot)\Vert$, so ℚ and $\mathbb Q_2$ are included;<br>- every $B,C\in F$ with $j(B)\equiv3$ and $j(C)\equiv0\bmod4$;<br>- every Laurent chart point with $y\ne0$ and $x'\ne0$, and all $m,k$.<br>`tate_stratum` covers every `WeierstrassCurve ℤ₂` with literal `IsTateForm .typeIII` and $v(\Delta)=6$, through a scale-one change. All $a\in\mathbb Z_2$, zero and units included, give the coefficient ideal $2^{\lceil7m/8\rceil}\mathbb Z_2$. **QUALIFY** for two conventions. The Laurent chart `chartX`/`chartY` uses `Native.ring x y` as the archive algebra. `logTest` takes ℕ scalars; $\mathbb Z_2$ scalars are covered by `local_coefficient_lattice`. |
| 93-B Tate, Ogg and conductor | [`tate_and_ogg`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L891-L894), [`conductor_five`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L1144-L1145), [`conductor_and_wild`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L1245-L1247) | **PASS.** On the whole stratum: `IsTateForm (translated B C) .typeIII`, $v(\Delta(\text{short }B\,C))=6$, $5\in$ `oggValues`, and `conductorExponent` $=5$ as an infimum over all models. Minimality uses the private [`orbit_values`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L1033-L1035): every model has $v(\Delta)=6+12k$. **QUALIFY** for `conductor_and_wild`: "wild part $=f-2$" is the module's convention. The archive has no Swan conductor. |
| 93-C Root-stack model of $R_{7/8}$ | [`graded_degree`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L35-L36), [`eighth_image_strict`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L44-L46), [`R`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L79), [`relation`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L85), [`invariants`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L150), [`invariantEquiv`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L225), [`no_frobenius_lift`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L252), [`bk_delta`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L271-L272), [`graded_membership`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L356-L357), [`gradedEquiv`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L381), [`no_two_derivation`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L387-L390) | **PASS** as algebra. $R=\mathbb Z_2[X][Y]/(Y^8-2X)$ with $A^8=2C_8$ is ring-isomorphic to the invariants of the coaction and to the graded ring $\{f:2^{\lceil7m/8\rceil}\mid f_m\}$. `native_graded_ring` identifies this graded ring with the archive tests on the stratum. $R$ has no Frobenius lift and no 2-derivation. The Breuil–Kisin $\delta$ of $X^8-2$ is $2X^8-3$. **QUALIFY.** The "root stack" is a ring model, built from `AdjoinRoot` and a coaction; no stack API is involved. |
| 93-D Quartic SI-04(b) | [`rational_rejection`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L663-L665), [`quartic_rejection_over`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L1848-L1854), [`quartic_rejection`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L1905-L1907), [`complete_quartic_rejection`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L1925-L1929), [`quartic_degrees`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L1981), [`good_reduction_accepts`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L3289-L3292), [`finite_good_control`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L3402-L3409) | **PASS.** $8\omega_0^4$ on $y^2=x^3-2x$ is rejected in three settings. Over ℚ at $\vert\cdot\vert_2$, `rational_rejection` rejects it for `IsIntegralForm`. Both archive predicates reject it over every characteristic-zero field with $T^4=2$, a nonarchimedean $v$ with $v(2)=1/2$, and value group generated by $v(T)$. They also reject it on the number field and on the degree-4 local field. The quartic has degree 4 over ℚ and over $\mathbb Q_2$. `finite_good_control` builds a number field `E` over the quartic field with a good model ($\Delta=1$) where both predicates accept $8\omega_0^4$. The figure $13/16$ in the author report is the proof-internal bound $w(Du/u)\le g^{13}$ with $w(2)=g^{16}$ ([L1895-L1902](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L1895-L1902)); no stored statement contains it. |
| 93-E Buium median | [`delta`, `W`, `ord`, `median`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L3453-L3460), [`odd_orders`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L3512-L3515), [`dyadic_values`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L3544-L3545), [`median_order`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L3553-L3555), [`archive_radical`](../lean_direct/Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian.lean#L3572-L3575) | **PASS.** $\mathrm{median}(\mathrm{ord}_p W_p(a,b),\mathrm{ord}_p W_p(a,c),\mathrm{ord}_p W_p(b,c))=\mathrm{ord}_p(abc)-1$ for every prime $p\mid abc$, $p=2$ included, and every coprime $a+b=c$. `odd_orders` gives all three orders individually for odd `p`. `dyadic_values` gives the three Wronskians at 2 in closed form. `archive_radical` expresses the literal [`naturalRadical`](../../statements_only/statements_only/AbcInequalityRationals.lean#L15) $\vert abc\vert$ as $\prod_{p\mid abc}p^{\mathrm{ord}_p(abc)-\mathrm{median}}$. Orders lie in $\mathbb N_\infty$, so an individual Wronskian may vanish with order $\top$; the median still gives the identity. |

## 11. Module #94 specification audit

[read] The Tate predicates of the `Models` block are the literal `SzpiroConjectureSharp` definitions ([L176-L196](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L176-L196)). They are textually identical to `SzpiroConjecture`'s but are distinct constants. `InLogLattice` is [LangSilvermanConjecture.lean L53-L58](../../statements_only/statements_only/LangSilvermanConjecture.lean#L53-L58) and `finLogNorm` is [L75-L84](../../statements_only/statements_only/LangSilvermanConjecture.lean#L75-L84). `PluriForm` is [BombieriLangHeights.lean L40](../../statements_only/statements_only/BombieriLangHeights.lean#L40).

| Block | Stored statements | Verdict and exact scope |
|---|---|---|
| 94-A Exact quartic $7/8$ | [`Quartic.local_threshold`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2145-L2150), [`Quartic.fourth_cutoff`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2157-L2164), [`Native.all_scalars`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L5061-L5068), [`Quartic.full_lattice`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L5105-L5110) | **PASS.** The setting is $E_0:y^2=x^3-2x$ over $\mathbb Q_2(\pi)$, $\pi^4=2$, at `localPlace`, which satisfies $\vert2\vert=1/2$. Both literal archive predicates accept $\pi^k\omega_0^m$ exactly when $7m\le2k$, so the slope is $7/8$ in units with $v(2)=1$. Every scalar `a` passes exactly when $\vert a\vert^8\le\vert2\vert^{7m}$, with zero, units and negative valuations included. `fourth_cutoff` gives $\pi^{12}=8$, $\pi^{14}=8\pi^2$, $8\omega_0^4$ rejected and $\pi^{14}\omega_0^4$ accepted. The consumer adds that $\pi^{13}$ fails. The value matches #93's rejection and lies above its internal $13/16$. |
| 94-B Type II and its controls | [`TypeII.threshold`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2241-L2246), [`Control.threshold`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4567-L4572), [`Models`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2581-L2584), [`star_tate`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2608-L2609), [`star_conductor`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2860), [`control_conductor`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2879-L2880), [`minimal_models`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2897-L2899), [`typeII_nonuniform`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4965-L4975), [`dyadic_scalar_lines`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L5127-L5134) | **PASS.** $E_*:y^2=x^3+2x+2$ (`star` = $\langle0,0,0,2,2\rangle$) has these literal data: `IsTateForm .typeII`, $\Delta=-2240$, $v(\Delta)=6$, $6\in$ `oggValues`, `conductorExponent` $=6$, and $v(\Delta)\ge6$ on every model. Both archive predicates accept $2^k\omega^m$ exactly when $7m\le8k$. The controls $(B,C)=(1,0)$ and $(-3,4)$ have $v(\Delta)=6$ and conductor $6$, and pass exactly when $5m\le6k$. `typeII_nonuniform` puts both sides into one statement: the same literal type, discriminant order and conductor, with $2^5\omega^6$ rejected on $E_*$ and accepted on the control. The control's type II symbol holds after the change of variables $\langle1,1,0,0\rangle$. `dyadic_scalar_lines` gives every scalar on $E_*$ and $E_2$. **QUALIFY** for `excesses` ([L2646-L2647](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2646-L2647)): $7/8-5/6=1/24$ is `norm_num` arithmetic, and the "adjusted cost" is a convention. |
| 94-C The 2-isogeny $E_1\to E_2$ | [`Xcoord`, `Ycoord`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2924-L2925), [`pullback`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2927-L2931), [`source_threshold`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2953-L2955), [`Target.threshold`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2181-L2186), [`target_tate`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2620-L2621), [`target_conductor`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2834), [`proper_image`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2981), [`degree_two`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L3002-L3005), [`pointMap_add`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4714-L4715), [`quotient_kernel`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4775-L4776), [`geometric_surjectivity`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4790), [`tateModule`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4893-L4894), [`oddTate_equivariant`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4927-L4930), [`invariant_differential`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4986-L4988), [`dyadic_tate`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L5003-L5007) | **PASS.** The map is $X=x-1/x$, $Y=y(1+1/x^2)$ from $E_1:y^2=x^3-x$ to $E_2:Y^2=X^3+4X$. It sends the curve and the derivation to the curve and derivation of $E_2$, and its pullback of $dX/(2Y)$ is $dx/(2y)$. On points it is additive, its kernel is $\{O,(0,0)\}$, and it is surjective over every algebraically closed field. Both archive predicates give $7/8$ on $E_1$ and $5/4$ on $E_2$. `target_tate` gives `IsTateForm .typeIStar 3` on a translated model, $\Delta=-4096$ and $v(\Delta)=12$, and the conductor is $5$. The function-field image is proper and of degree 2. For every odd $\ell$, [`oddTateEquiv`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4922) is the additive equivalence of `tateModule`s that the quotient map induces term by term. It exists for every $y^2=x^3+ax$ with $a\ne0$ over an algebraically closed field of characteristic 0. `oddTate_equivariant` shows that it commutes with every ring automorphism fixing $a$. Over `AlgebraicClosure ℚ_[2]`, `dyadic_tate` states that an equivalence commuting with every $\sigma\in\mathrm{Aut}(\overline{\mathbb Q}_2/\mathbb Q_2)$ exists. **QUALIFY.** `tateModule` is module-defined: an additive subgroup of sequences, without topology or $\mathbb Z_\ell$-structure, and $\ell$ is any odd natural number. [`oddTate_levels`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4935-L4937) stands in for continuity and $\mathbb Z_\ell$-linearity: at each level $i$, $e(p)_i=n\,e(q)_i$ iff $p_i=n\,q_i$. `dyadic_tate` is existential; the induced map is the one in `oddTate_equivariant`. $E_2$'s threshold is on its own chart. $E_1$'s type III data come from #93, under `SzpiroConjecture`. $E_2$'s data use `SzpiroConjectureSharp`. |
| 94-D Semistable Frey collapse | [`Frey.cover`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2306-L2309), [`Frey.divisor`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2370-L2377), [`Frey.scalar_iff`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2438-L2446), [`shortB`, `shortC`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2477-L2478), [`Frey.archive_threshold`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L2496-L2503) | **PASS.** The theorem holds over every field `F` of characteristic 0 with a nonarchimedean `v` and $v(2)<1$. For every integral $a_2,a_4$, every scalar $a\in F$ and every degree `m`, both literal archive predicates accept $a\,\omega^m$ exactly when $v(a)\le1$: the slope is 0. The chart is the short model $y^2=x^3+Bx+C$ with $s=(a_2+1/4)/3$, $B=a_4-3s^2$ and $C=2s^3-a_4s$. Its Frey coordinates $X=x-s$ and $Y=y-X/2$ satisfy $Y^2+XY=X^3+a_2X^2+a_4X$, so $x=X+s$ and $2y=2Y+X$, as the docstring says. The private lemma `transform` carries the derivation identities across, and $dX/(2Y+X)=dx/(2y)$ is the Frey curve's invariant differential. Completing the square again gives the same $B$ and $C$ (section 13). `IsIntegralForm` quantifies over all valuation subrings of $F((X))$ extending `v`, so valuations of arbitrary rank are included. No $\Delta\ne0$ hypothesis is needed. |
| 94-E Surface $E_1\times E_1$ | [`Surface.lattice_iff`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L3095-L3099), [`order`, `order_le`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L3123-L3124), [`tensor_jump`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L3126-L3129), [`strict_cost`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L3143), [`Square`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L3997-L4017), [`scalarTest`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4019-L4021), [`exact`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4031-L4032), [`square_exists`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4253), [`nativeScalar`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4369-L4372), [`product_threshold`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4374-L4376), [`tensorMember`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4403-L4404), [`graded_tensor_lattice`](../lean_direct/Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78.lean#L4437-L4439) | **PASS** for each statement as stated. `Square K` packages two points of $E_1$ in `K` with derivations $D_1$ and $D_2$. Each $D_i$ is the invariant derivation of its factor and kills the other factor's coordinates. The structure also records the transcendence of both abscissas, the geometric independence of $x_2$ over $\mathbb Q_2(x_1,y_1)$, and generation of `K`. So it is a presentation of $E_1\times E_1$. `square_exists` builds one on $\mathbb Q_2((X))((X))$, so `Square` is non-vacuous; `square` is `Classical.choice` of it, and `exact` holds for every `P`. The results are these:<br>- `lattice_iff`: the literal `InLogLattice O 1` of $a\cdot\omega_1\wedge\omega_2$ holds iff `a` is bounded by one wedge coefficient.<br>- `exact`: $\vert a\vert^4\le\vert2\vert^{5m}$.<br>- `order` $=\lceil5m/4\rceil$.<br>- `tensor_jump`: $(2^2)^2=(16)\subsetneq(8)=(2^{3})$.<br>- `strict_cost`: $5/4<7/8+7/8=7/4$.<br>**QUALIFY.** Degree one uses the literal `InLogLattice` at every valuation subring that extends $\vert\cdot\vert_2$, but not the inf/sup normalization of `finLogNorm`. Degree $m\ge2$ uses the module's `tensorMember` in the archive `PluriForm ℚ₂ K 2 m`. The base field is fixed to $\mathbb Q_2$. `strict_cost` is arithmetic. #94 does not formalize $E_1\times E_0=27/16$. |

## 12. Author reports against the stored signatures

[computed] Every `.lean#L` anchor in the four author reports was resolved to the declaration that begins at that line:

| Report | Anchors | Resolve to a stored declaration of the module | Other |
|---|---:|---:|---|
| [#91](../wave-16/astra_w16_lane_a_dlog_cone_unification_lean.md) | 16 | 15 | One anchor points into #90's `SharpMordellP1.triple_discLe_iff`, which #91 cites as an input. |
| [#92](../wave-16/astra_w16_m92_seminorm_si10_elliptic_weil_lean.md) | 26 | 26 | — |
| [#93](../wave-16/astra_w16_m93_universal78_rootstack_quartic_buium_lean.md) | 35 | 35 | — |
| [#94](astra_w17_m94_quartic78_dim2_frey_typeii_lean.md) | 42 | 41 | One anchor points to line 1291 of the #94 author consumer. |

[read] Every backticked theorem name in the #91 report resolves to a stored public theorem: 34 names, 0 private. In the other three reports every theorem is cited through anchors. Their backticked tokens that do not resolve are archive names, axiom names or build words. Read against the stored signatures, the claims match:

- The #92 report states the seminorm, rank-one, SI-10 and elliptic results at the scopes above. It states that `DivisorHeightLe` is the native predicate and that the `WeilOfDiscs` transport is not proved.
- The #93 report calls $13/16$ a lower bound in the original coordinates at one prolongation, and leaves open the exact quartic supremum and the least accepting extension ([report, item 1](../wave-16/astra_w16_m93_universal78_rootstack_quartic_buium_lean.md#L211)). #94 settles the first.
- The #94 report's table lists $7/8$ for $E_0$ over $\mathbb Q_2(\pi)$, $7/8$ against $5/6$ for type II, and $7/8\to5/4$ for the isogeny with adjusted costs $3/8$ and $1/4$ ([report table](astra_w17_m94_quartic78_dim2_frey_typeii_lean.md#L5-L9)). Its quartic paragraph gives $\pi^{12}$ and $\pi^{13}$ failing and $\pi^{14}=8\sqrt2$ passing ([L23](astra_w17_m94_quartic78_dim2_frey_typeii_lean.md#L23)). All of these match the stored theorems.

## 13. Computed cross-checks

[computed] A SymPy script, run offline, checked `24/24` items. Its receipt is `1c9fa110e3a0222cc00f0e41abe35d7245cc6ca056101f31135bae16344b085f`. The items:

- **Constants.** $\tfrac{26113}{96}\cdot2^5\cdot3^2=78339<17^4=83521$, and $c_1=\tfrac14\log78339=2.81720021057<\log17=2.83321334406$, $c_2=\log2=0.693147180560$.
- **Scaling.** $2/p\le1$ for every prime $p<200$, the scaling step of the seminorm obstruction.
- **Wild order.** The wild-order table and the values $1,4,7$; `graded_degree`; $8\cdot w(1)=8>7=w(8)$; and the Breuil–Kisin difference $4X^8-6$.
- **Quartic.** $\pi^{12}$ and $\pi^{13}$ fail and $\pi^{14}$ passes; $3/4<13/16<7/8$.
- **Surface.** $\lceil5m/4\rceil=\lfloor(5m+3)/4\rfloor$; `order_le`; $(16)\subsetneq(8)$; $5/4<7/4$.
- **Costs.** The excesses; $2^5\omega^6$ against $7/8$ and $5/6$.
- **Discriminants.** $E_*$: $-2240$, order 6; $E_1$: $64$, order 6; $E_2$: $-4096$, order 12; $(1,0)$: $-64$, order 6; $(-3,4)$: $-5184$, order 6. $E_1$ lies in the $(\mathrm{III},6)$ disc.
- **Ogg.** $5,6,5$ for $(\mathrm{III},6)$, $(\mathrm{II},6)$ and $(\mathrm I_3^*,12)$.
- **Isogeny.** The pullback residual is $0$.
- **Frey chart.** A separate SymPy check, not counted in the 24, confirms that $X=x-s$ and $Y=y-X/2$ turn $Y^2+XY-X^3-a_2X^2-a_4X$ into $y^2-x^3-Bx-C$ identically, and that $2Y+X=2y$. Its script is `918199f20cb2fcf6bbef61af9742a962908192e77bed471d750a36f6ba5f7080` and its log `6b1ed6628faa6e0c780f444e4aa44e5b468e1d20663cb33f921692aa1cfbdde9`.
- **Buium.** The median identity on 12,198 cases (coprime pairs with $|a|,|b|\le40$ and primes up to 13), with 0 counterexamples; the dyadic values for $|a|,|b|\le30$; the radical identity for $1\le a,b<60$.

## 14. Corpus: 94 of 94

[computed] The pin tracks 94 modules in `attacks/lean_direct`, with `110,935` lines. All 88 rows of *the Gate-B ledger v16* *(private archive)* match their pinned blobs: `94,636` lines and `13,846` stored declarations. Six pinned modules are not in the ledger: #89 and #90, certified by [Audit #30](../wave-15r/gateb_lean_audit_w15r_m89_m91_opus55.md), and #91–#94, certified here. #89's source blob (`191b6da74422f7bdddfc277c8b59e6c597effea418a3a2e78bd9edfbf4c41c3d`), #90's source blob and #90's object equal the digests in Audit #30's report. Through Audit #30 the 90 modules had `99,670` lines and `14,439` stored declarations. #91–#94 add `11,265` lines and `1,698` stored declarations, for `110,935` lines and `16,137` stored declarations in all. The walker found no stored arrow between archive statements, so no edge enters the 41-file graph and its generating components were not recomputed.

[computed] Three qualifications attach to the count:

1. Forty-four `maxHeartbeats` commands in ten files exceed `1600000`. 36 are in #92 (1), #93 (3) and #94 (32), and 8 are in seven earlier modules.
2. The specification qualifications of the individual audits stand, including those above.
3. This audit compiled #91–#94 and six helpers. It verified the other 84 modules through the ledger digests and Audit #30.

## 15. Gate C strength ledger

[read] The anchors are the six of the pinned [STRENGTH_LEDGER.md](../../STRENGTH_LEDGER.md#L14-L21), which is unchanged between pin and HEAD. "No arrow" means no implication to or from the anchor beyond trivial weakening. Under [operating rule 1](../../STRENGTH_LEDGER.md#L5-L8), these rows earn credit as unconditional sub-theorems, not as anchor reductions.

| Result (this audit) | Strength | ABC | AXD | ERH | ARTIN | DED | GEOM | Obligation |
|---|---|---|---|---|---|---|---|---|
| #94 exact quartic $7/8$ on $E_0/\mathbb Q_2(2^{1/4})$, every scalar and degree | Unconditional (`ZFC =>`), Lean-certified | no arrow | no arrow | no arrow | no arrow | no arrow | no arrow | `OBL-Z1-LATTICE`. The ledger records it as settled at `b187548`; it is now Gate-B certified. |
| #93 universal $(\mathrm{III},6)$ $7/8$, literal Tate/Ogg/conductor 5, graded ring $R_{7/8}$ | Unconditional (`ZFC =>`), Lean-certified | no arrow | no arrow | no arrow | no arrow | no arrow | no arrow | `OBL-Z1-LATTICE` |
| #94 semistable Frey slope 0 at all ranks | Unconditional (`ZFC =>`), Lean-certified | no arrow | No arrow. It certifies the premise $\alpha_2=0$ of the closed Rival 3′ ([ledger](../../STRENGTH_LEDGER.md#L50-L50)); $v_2(m_f)$ is untouched. | no arrow | no arrow | no arrow | no arrow | `OBL-Z1-LATTICE` |
| #94 type II $7/8$ against $5/6$; 2-isogeny $7/8\to5/4$, $3/8\ne1/4$ | Unconditional (`ZFC =>`); narrow-class impossibility for a cost read from (type, $v(\Delta)$, $f$) | No arrow; these curves are additive at 2, outside the semistable $16\mid abc$ class | no arrow | no arrow | no arrow | no arrow | no arrow | `OBL-Z1-LATTICE`; [register row](../../STRENGTH_LEDGER.md#L53-L53), whose third example $E_{1,3}\to E_{8,1}$ #94 does not formalize |
| #94 $E_1\times E_1$: $I_m=2^{\lceil5m/4\rceil}\mathbb Z_2$, $5/4<7/4$, strict at $m=2$ | Unconditional (`ZFC =>`); narrow-class refutation of factor additivity, base $\mathbb Q_2$ | no arrow | no arrow | no arrow | no arrow | no arrow | No arrow. It is a literal `InLogLattice` value in degree 1, not `finLogNorm`. | `OBL-GEOM`, `OBL-Z3-BRIDGE` (the $\dim2$ test); [register row](../../STRENGTH_LEDGER.md#L54-L54), whose $E_1\times E_0$ half #94 does not formalize |
| #92 no $p$-homogeneous seminorm; rank-one square fails, every $p$ | Narrow-class impossibility (`ZFC =>`) | no arrow | no arrow | no arrow | no arrow | no arrow | no arrow | `OBL-GEOM` |
| #92 SI-10 witnesses; elliptic `DivisorHeightLe 1` sandwich | Unconditional (`ZFC =>`) on native predicates | No arrow. `WeilOfDiscs` is not reached. | no arrow | no arrow | no arrow | no arrow | no arrow | `OBL-Z3-BRIDGE` |
| #91 one-cone presentations; unit-witness lemma | Unconditional (`ZFC =>`); interface identities | no arrow | no arrow | no arrow | no arrow | no arrow | No arrow. It is an interface identity for `RegularOn` and `smoothMultipliers`. | `OBL-GEOM` |
| #91 holomorphic `FormsLe` does not imply `DiscLe` | Narrow-class impossibility (genus 0) | no arrow | no arrow | no arrow | no arrow | no arrow | no arrow | `OBL-Z3-BRIDGE` |
| #93 Buium median and radical identity, all $p$ | Unconditional (`ZFC =>`); identity | No arrow. It is an identity for `naturalRadical`, not a bound. | no arrow | no arrow | no arrow | no arrow | no arrow | — |
| Uniform wild dyadic law; `finLogNorm` of $E_1\times E_1$; `WeilOfDiscs` on genus 1; global positivity | OPEN | ? | ? | ? | ? | ? | ? | — |

**Foundational Leverage.** The four modules make the dyadic local theory of Waves 16–17 kernel-checked at the archive predicates:

- the $(\mathrm{III},6)$ slope $7/8$ for every model;
- the exact quartic $7/8$;
- slope 0 for every semistable Frey equation at all valuation ranks;
- the type II and isogeny counterexamples to uniform readouts from type, discriminant and conductor;
- the strict sub-additivity $5/4<7/4$ on $E_1\times E_1$.

This removes the local uncertainty in `OBL-Z1-LATTICE` for these strata and Lean-certifies the formalized parts of register rows L50, L53 and L54 (List A, item 24). No anchor moves. Each still needs a global statement that no module proves. For the `ABC-QUAL-FREY` benchmark that statement is Sharp Mordell, which #90 shows implies all-$\varepsilon$ abc with a larger constant ([anchors](../../STRENGTH_LEDGER.md#L14-L21)).

## 16. List A: technical uncertainties, specification nuances and edge cases

1. **#91 trivial absolute value.** `logarithmic_not_additive` and `archive_endpoints` are stated at `AbsoluteValue.trivial`. The $p$-adic non-additivity comes from #92's `scaled_fails`.
2. **#91 synthetic chart.** `archive_endpoints` uses $A=\top$ in $\mathbb Q((X))$ with $\eta=(t^8)^k(t^{-8})^m$. Its exponents $1$ and $7$ come from the normalization, not from a curve.
3. **#91 genus-0 vacuity.** The forms refutation is on a genus-0 pair. `FormsLe` holds at every real `h`, negatives included, because positive-degree pluriforms vanish. It is not evidence about positive genus.
4. **#91 unit-witness hypotheses.** It assumes `[CharZero L]` and a transcendence basis. The sum-cone forms need neither.
5. **#92 field.** The seminorm and rank-one obstructions live on $\mathbb Q(s,t)$, of transcendence degree 2, not on a curve function field. The archive `IsLogarithmic` is generic, so the binding is literal.
6. **#92 place.** `si10` uses `Rat.AbsoluteValue.padic p`, not `FinitePlace ℚ`. The two have the same integer ring, but no stored lemma identifies them.
7. **#92 SI-10 scope.** Only the finite-place clause shape of `CanonicalLe` is reached, by attainment with $c=1$. The parameter, mass and finiteness clauses and a `CanonicalLe` instance are open.
8. **#92 native height.** `two_sided` uses `DivisorHeightLe 1` on the module algebra `Wave10Core.A` with $I=\ker\mathrm{ev}$, and $w=\tfrac14h(a^2/2)$ is module-defined. The transport to `Pair.DiscLe`, `WeilOfDiscs` and `DiscsOfWeil` is open, and the first clause of `Pair.DiscLe` is not addressed.
9. **#93 conventions.** `logTest` takes ℕ scalars; $\mathbb Z_2$ scalars come from `local_coefficient_lattice`. The chart is `chartX`/`chartY` with `Native.ring`. "Wild part $=f-2$" is a convention.
10. **#93 root stack.** It is a ring model (`AdjoinRoot`, coaction invariants, graded subring), not a stack API.
11. **#93 quartic bound.** $13/16$ is proof-internal and not stored. The stored statements are rejection and acceptance only; #94 supplies the exact value. Over ℚ, `rational_rejection` rejects $8\omega_0^4$ for `IsIntegralForm` only.
12. **#93 Buium orders.** Orders lie in $\mathbb N_\infty$. A single Wronskian may vanish with order $\top$, and the identity uses truncated subtraction and `toNat`.
13. **#94 surface normalization.** Degree 1 is the literal `InLogLattice` at each extending valuation subring, not `finLogNorm`, which needs a number-field base and takes an infimum over extensions and a supremum over $O$ with a bounded-denominator condition. Degree $m\ge2$ uses the module's `tensorMember` in the archive `PluriForm`. The base field is $\mathbb Q_2$. `square` is `Classical.choice`, but `exact` and `graded_tensor_lattice` hold for every `Square`.
14. **#94 product field.** The product field is built under `backward.isDefEq.respectTransparency false`. Local `CharZero` instances on $L_1$ and $L_2$ and local `Algebra`, `Module` and `SMul` instances over $\mathbb Q_2$ on $L_2=\mathbb Q_2((X))((X))$ stand behind the global instances `functionFieldAlgebra` and `functionFieldCharZero`. Kernel replay confirms the results. A downstream user who builds another $\mathbb Q_2$-algebra structure on the same type could meet an instance diamond.
15. **#94 adjusted costs.** `excesses` and `strict_cost` are $\mathbb Q$ arithmetic. $E_1$'s minimal $v(\Delta)=6$ is the private `orbit_values` of #93, publicly visible only through `conductor_five`.
16. **#94 two Szpiro copies.** $E_1$'s type III data use `SzpiroConjecture` (via #93), and $E_*$, $E_2$ and the controls use `SzpiroConjectureSharp`. The two `ConductorCount` blocks are textually identical but are distinct constants.
17. **#94 Tate module.** `tateModule` is module-defined, without topology or $\mathbb Z_\ell$-module structure, and $\ell$ ranges over odd naturals. `oddTate_levels` is the module's stand-in for continuity and $\mathbb Z_\ell$-linearity. `dyadic_tate` is existential; the induced equivalence and its equivariance are `oddTateEquiv` and `oddTate_equivariant`. $E_2$'s threshold is on its own chart; the isogeny relates the two charts through `pullback` and `invariant_differential`.
18. **#94 Frey generality.** The theorem needs `CharZero F`, nonarchimedean `v` and $v(2)<1$. It has no $\Delta\ne0$ hypothesis, so singular members are included. It concerns the archive's local predicates only and says nothing about $v_2(m_f)$.
19. **Heartbeats.** 36 `maxHeartbeats` caps in #92–#94 exceed the `1600000` audit cap, up to `3000000` in #94. They govern elaboration only.
20. **Compiler twin.** #94 stores `Order.tiesAux._unsafe_rec`, a compiler-generated `partial` twin. It has no referrers and is outside every closure.
21. **Count conventions.** Walker counts include Prop instances, Prop structure fields and generated lemmas: 36/35/109/167 against the authors' 34/31/101/135. The #93 closure differs by 2 because the walker also follows constructors and recursor rules (section 5).
22. **Basename collisions.** 4, 5, 7 and 40 stored names share a basename with an archive constant, for example `Isogeny.x` and `Surface.Square.rec`. The consumers pin every cited constant by owner, and no stored declaration lies in an archive namespace except the generated `componentCount.eq_n`.
23. **Author consumer controls.** The #94 author consumer's only `sorryAx` token is in a positive control on the archive placeholders. It also uses `respectTransparency false` and a `2200000` cap.
24. **Register coverage.** #94 formalizes the first two examples of [register row L53](../../STRENGTH_LEDGER.md#L53-L53) but not the 2-isogeny $E_{1,3}\to E_{8,1}$. It formalizes the $E_1\times E_1$ half of [register row L54](../../STRENGTH_LEDGER.md#L54-L54) but not $E_1\times E_0=27/16$.
25. **Generic statements.** Several #94 theorems are stated for whole families: `Native.threshold` and `all_scalars` hold over any field satisfying their hypotheses, `pointMap_add` and `quotient_kernel` hold for every $y^2=x^3+ax$ with $a\ne0$ over a characteristic-zero field, and `oddTate_equivariant` for the same curves over an algebraically closed one, at every ring automorphism fixing $a$. The named curves are their instances.

## 17. List B: high-impact load-bearing certified theorems

1. **B1 · #93 `universal_threshold` and `tate_stratum`.** Every $\mathbb Z_2$-model of type III with $v(\Delta)=6$ has archive slope exactly $7/8$. Both predicates accept $2^k\omega^m$ iff $7m\le8k$, over every field with a compatible map to $\mathbb Q_2$. The coefficient ideal is $2^{\lceil7m/8\rceil}\mathbb Z_2$, and the conductor is 5.
2. **B2 · #94 `Quartic.local_threshold`, `fourth_cutoff` and `full_lattice`.** The exact quartic $7/8$: $a\omega_0^m$ passes iff $|a|^8\le|2|^{7m}$. In degree four $\pi^{12}=8$ fails and $\pi^{14}=8\pi^2$ passes; the consumer adds that $\pi^{13}$ fails.
3. **B3 · #94 `Surface.exact`, `scalar_lattice`, `graded_tensor_lattice`, `tensor_jump` and `product_threshold`.** On $E_1\times E_1$ over $\mathbb Q_2$, $I_m=2^{\lceil5m/4\rceil}\mathbb Z_2$ and $5/4<7/4$, with $I_1^2=(16)\subsetneq(8)=I_2$.
4. **B4 · #94 `Frey.archive_threshold`.** Every semistable Frey equation with integral $a_2,a_4$ has slope 0 for both archive predicates, at every scalar and degree and at valuations of every rank.
5. **B5 · #94 `typeII_nonuniform`, `TypeII.threshold`, `Control.threshold`, `source_threshold`, `Target.threshold`, `invariant_differential` and `oddTate_equivariant`.** The same literal Tate type, discriminant order and conductor give $7/8$ and $5/6$. The 2-isogeny $E_1\to E_2$ preserves the invariant differential, induces Galois-equivariant equivalences of the odd Tate modules, and changes $7/8$ to $5/4$.
6. **B6 · #92 `two_sided` and `all_nonzero_points`.** For every rational point of $y^2=x^3-2x$: $w(a)-\tfrac14\log78339\le h$ for every native `DivisorHeightLe 1` bound `h`, and the bound $w(a)+\log2$ is attained.
7. **B7 · #92 `no_seminorm`, `theta_square_fails` and `si10`.** These hold at every prime, $p=2$ included: no homogeneous subadditive seminorm, a failing rank-one square, and SI-10 unit witnesses.
8. **B8 · #93 `median_order` and `archive_radical`.** The Buium median equals $\mathrm{ord}_p(abc)-1$ at every prime, and it reconstructs the literal `naturalRadical`.
9. **B9 · #91 `regularOn_iff_unitWitness`, the four cone presentations and `holomorphic_forms_do_not_imply_disc`.** One unit wedge suffices on the top-form line, and holomorphic `FormsLe` does not imply `DiscLe` in the native signatures.
10. **B10 · #93 `invariantEquiv`, `gradedEquiv`, `native_graded_ring` and the SI-04(b) pair `complete_quartic_rejection` / `finite_good_control`.** The graded ring of the stratum is a ring of invariants. $8\omega_0^4$ is rejected on the base and the quartic and accepted after a finite good-reduction extension.

## 18. Observations and proposed page updates

[read] **Observations.**
- **Consumer iterations.** The auditor consumers needed iterations, listed in section 7. None changed a module.
- **Unused section variables.** A stored definition can omit an unused section-variable instance, as `tensorMember` omits `[CharZero K]`. Literal-value expectations must follow the stored binder list.
- **Shared machine.** The toolkit run and the fresh rebuild overlapped on one machine, so wall times are indicative only. Byte-identical objects confirm determinism.
- **Heartbeat caps.** #94 has 32 caps above `1600000`. A future module could keep elaboration under the audit cap by splitting the heavy residue computations.
- **Post-pin work.** The nine post-pin commits add no Lean module. One of their Wave 17 reports, `astra_w17_complete_dyadic_p2_classification.md`, addresses the uniform dyadic question of the OPEN row. It is outside this audit and was not read.

[read] **Proposed page updates.** No finding contradicts a canonical page, but these statements are now superseded:
- the places that say #91–#93 await batched Gate B #31, or are author replays only;
  - `INDEX.md`, at its header, the local-unification row and the `08` row;
  - `01-executive-summary.md` and `01-overview.md`, which state 90/93;
  - `08-lean-inventory.md`, in its opening paragraph, the #91 rows and the Pass v19 register;
  - `09-open-problems-queue.md`, in its Wave 17 header, the external-audits row and the row "Tracked #91 awaits independent Gate B #31";
  - `10-verified-building-blocks.md`, at B356 and B374, which say "pending Gate-B #31", and at B320's #91 author-replay remark;
  - `11-spec-tests-and-proof-attacks.md`, in the section "Native Lean witnesses awaiting Audit 31";
  - `03-diophantine-engine.md` and `12-stage-b-plan-review.md`, at their #91 author-replay remarks.
- #94 is new since wiki v19. B362, B365, B367 and B370 can cite #94 as `[lean-direct]` within the scopes of section 11. B367's $E_1\times E_0$ value has no Lean counterpart.
- The census becomes 94/94 through Audit #31.

## 19. Receipts, timings, privacy and H1

[computed] The receipts are kept in the auditor workspace outside the repository:

| Receipt | SHA-256 |
|---|---|
| custody before the first run (pin) | `140acd39a6917eb3ee1afdd97b48862b8ea20de93e83460c46add84e24149eb2` |
| custody after the Lean runs (HEAD `55b679a`) | `2c667362fc7347138dc511da3a32c67e2193e4df19bb1ae4743089dd520a29e4` |
| custody before writing (HEAD `55b679a`) | `006ed0eaacce1802c96906c03a63d8f98af51e8dfea117d1f7db810b875febb3` |
| custody while checking the report (HEAD `0d71842`) | `55def0fe83d06f0435d3a7d61cf94e8a6e86af12748a37a507392e78de4964a0` |
| custody before publication (HEAD `0d71842`) | `d5db15c871c65a4385e5a1bb4097d3ba7490818fe089ed37265e382bfb544c91` |
| toolkit `verify-all` result / meta | `b223b7e5251d7774a2f89d6f6070305cc546cd139e4b5c7ce818721c3893f8f0` / `bc93172efcf0d6298426a011acde198454017dbf612e1e1ed164027964bc780e` |
| fresh-rebuild summary | `e4f3bbc498f512b834a372790ae5cd6af7ca8a9a6d11b696319a99146547dc6c` |
| consumer tally | `99d3e4974e626800a78425212f2e63c15ab4dbd45c48f09cf026a9e0506e6231` |
| hygiene | `7cdc7144bb5606c872100d1d1dc68fb345ce4992e164e07919819a0b0f24e82d` |
| ledger match | `e92f550da3fc4c8c13896917dbc70abb9965f2fe8984ead98789fee9e73ccece` |
| SymPy | `1c9fa110e3a0222cc00f0e41abe35d7245cc6ca056101f31135bae16344b085f` |
| toolchain | `df306c4fe21edbbbe941578e0aba8414e93b47572db49d487edc424d54a43a81` |
| ledger and wiki inputs | `52c5c3bf677878fa3e936e543c793a2d7db477030bbb80c67f30d9aec6c6c653` |
| author anchors #91 / #92 / #93 / #94 | `83d9629f924f5a3891fc5f940041bf3073d96cf3350ae330646a09a26c480d8d` / `56b2c5db79dffe0ff74295bd4927d653def323f9c53251d9991babc7635732c8` / `61f7347cfa9affb6c05c974c11aaeb15208d799ebaa4dbdf4d46289a170a950b` / `f329655309834db12d9640cf76a8803f762bd8a4d87ccce8bccf3e83a1e502c4` |

[computed] **Timings in seconds.** The two runs overlapped on one machine (section 3).

| Module | Toolkit compile / replay / audit | Fresh compile / replay | Walker | Auditor consumer compile / replay | Author consumer compile / replay |
|---|---:|---:|---:|---:|---:|
| #91 | 30.328 / 16.618 / 25.110 | 31.492 / 16.125 | 55.613 | 11.099 / 3.742 | 17.665 / 16.382 |
| #92 | 82.323 / 21.771 / 21.126 | 86.288 / 21.275 | 53.341 | 14.357 / 3.855 | 5.300 / 3.527 |
| #93 | 225.243 / 45.116 / 18.412 | 240.125 / 51.677 | 66.256 | 19.145 / 3.747 | 7.266 / 3.433 |
| #94 | 565.175 / 54.901 / 5.571 | 345.910 / 56.044 | 24.504 | 45.627 / 4.370 | 15.541 / 3.663 |

[read] **Repository writes.** This audit wrote only two untracked files in the repository: this report and one wiki inbox entry, published with `submit_inbox.py`. It made no commit or push, edited no tracked file and removed nothing.

[read] **Privacy.** This report contains no absolute path, host name, account name, e-mail address or session identifier. The mandated pattern scan finds 0 hits.

[read] **H1.** No H1 holdout curve was evaluated, compared, written or referenced by equation. While reading the Gate C format, the auditor's terminal displayed the H1 row of the ledger's section 4. Nothing from it was evaluated, compared or copied, and this report does not reproduce it. A scan with 14 patterns built at run time from the pinned H1 line reports counts only. It finds 0 hits in the eight targets, the four auditor consumers, the two SymPy scripts and this report. Its positive control finds 2 hits in the file that carries the H1 line. Every curve named in this report ($E_0$, $E_1$, $E_2$, $E_*$ and the controls $(1,0)$ and $(-3,4)$) is taken from the audited modules and their author reports.
