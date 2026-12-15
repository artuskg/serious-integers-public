# Wave 23 · Row 31 · Arithmetic charts and a computable last-exception test

**OBS-R31-CHARTS remains open.** The [assembly](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_Charts.lean#L19-L64) proves an equivalence to one bound over a decidable predicate. No unconditional inhabitant of `ArithmeticCharts` or of the [archive statement](../../statements_only/statements_only/SkolemPositivity.lean#L201-L213) was obtained. **Gate C delta 0/6 anchors, 0/41 kernel files, 0/41 paper files. Gate D delta 0/6 anchors, 0/41 files.**

## 1. LOAD-BEARING PROVED

All mathematical entries below are Lean proof terms. `exec: true` records the strict compilation, checker and replay. No inference relies on testing a finite prefix. Unqualified support names are in `Row31.Ladder`.

### Exact residual [equivalence | kernel_verified | universal]

```lean
def Row31.PersistentLast : Prop :=
  ∃ B : Row31.Datum → ℕ, Computable B ∧
    ∀ d, Row31.Ladder.live d = true →
      ∀ m, B d < m → Row31.Ladder.test d (B d,m) = false

Row31.arithmeticCharts_iff_persistent : Row31.ArithmeticCharts ↔ Row31.PersistentLast
Row31.arithmeticCharts_of_persistentLast : Row31.PersistentLast → Row31.ArithmeticCharts
Row31.fromPersistentLast : Row31.PersistentLast → SkolemPositivity.Statement
```

[`test_comp` and `test_iff`](../lean_direct/row31_charts/Test.lean#L85-L109) prove total computability and the following meaning for every datum `d` and naturals `k,m`. Write $D_m=\operatorname{dominantPart}(\beta,Q,m,m)$ and $s_k=1+1/(k+1)$. The answer is true iff some `Presented d β Q` has

$$D_m=0\quad\text{or}\quad\exists i\in\operatorname{subIndices}(\beta),\quad |D_m|\le(\|\beta_i\|s_k)^m.$$

The code uses the actual presentation guard, squared inequalities with denominators cleared, and the proved real quantifier elimination. Given a presentation with no subdominant row, this is exactly `value d m = 0`. Increasing `k` only shrinks the test. The same `B d` controls the relative gap and the last index.

* **Necessity.** [`necessary`](../lean_direct/row31_charts/Necessity.lean#L21) starts from arbitrary witnesses of the unchanged [v2 interface](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2648-L2679). Apply the frozen solver, extract the proper closed cut and correctness, and eliminate `Excess`. Start `walk_total` at the maximum of both seed integers. The final price dominates both, so any later positive test at that price would lie at or below the original $w^m$ and give a cleared hit. [`separation_iff`](../lean_direct/row31_charts/Bound.lean#L44-L61) explicitly enlarges the price to the preprocessing thresholds.
* **Sufficiency.** [`narrow_gap`](../lean_direct/row31_charts/Narrow.lean#L37) chooses the largest lower modulus times $s_k$ for $k\ge\text{scale}(d)$. With no lower row, [`restrict_gap`](../lean_direct/row31_charts/Integral.lean#L39) caps the gap at $1/2$ and uses integer values. [`bounded_cover`](../lean_direct/row31_charts/Sharp.lean#L39-L63) uses the **supplied** bound as a reserve. Visits then fall below the response price. A fixed page over $\operatorname{Spec}\mathbb Q$ proves the reverse implication using this bound. The proof for dormant inputs increases the bound by taking maxima with `scale` and `price`. Thus there is no stronger geometric premise hidden in this equivalence.

### Seed and persistent fibres [theorem | kernel_verified | universal]

[`seed_comp` and `seed_spec`](../lean_direct/row31_charts/Seed.lean#L92-L115) give `Computable seed` and `SeedSpec seed (fun n => live (readData n) = true) (fun n => Small (readData n))`. They include late zeros and equality at the threshold. The [gap search](../lean_direct/row31_charts/Gap.lean#L135-L164) bounds every coefficient by $T=\text{scale}(d)$ and every lower modulus times $s_T^2$ by the dominant modulus $\rho$. The seed uses $w=\rho/s_T$.

For a single chosen dominant reference, let $z_i=\beta_i/\beta_b$ on dominant rows and 1 elsewhere. Let $Z_x$ be the zero set of $\sum_{\rm dom}Q_i(x)v_i$ in the exact orbit closure. [`modulus`](../lean_direct/row31_charts/Modulus.lean#L112), [`late_visit`](../lean_direct/row31_charts/Fibre.lean#L91) and [the terminating search](../lean_direct/row31_charts/SearchCode.lean#L48-L86) implement the moving-fibre argument of [Coach section 1.11] at the seed gap(../coach_reviews/review_06_gpt_20261214.md#L317). Compactness separates points far from the fibre. After elimination, polynomial signs stabilize successively for large $x$, small $\delta$ and small $y$. A search certifies a positive integer $n$ and either persistent emptiness or persistent nonemptiness for real $x\ge n$. Every `Small` visit has some $v\in Z_m$ with $\|v-z^m\|_\infty^n<s_T^{-m}$. This is archimedean proximity. No finite-place assertion follows from it alone.

[`regularCut_comp` and `after_regular`](../lean_direct/row31_charts/Coefficients.lean#L76-L97) bound all real roots of **every** coefficient polynomial in every presentation. [`pair_test`](../lean_direct/row31_charts/Pair.lean#L67) uses power injectivity to exclude cancellation of two distinct dominant powers with equal nonzero polynomial values. When there are exactly two bases, both dominant and with identical polynomials, `pair_clear` proves the test false for every $k$ and $m\ge\text{regularCut}(d)$. The assembly permits the same preliminary cutoff in general.

### Requests, response and descent [theorem | kernel_verified | universal]

[`point_spec`](../lean_direct/row31_charts/Point.lean#L55-L80) realizes an actual degree-one problem on $\operatorname{Spec}\mathbb Q$ with the full patch and an empty divisor cut out by 1. `pointAsk_partrec` certifies the fixed finite request. [`projective_requests`](../lean_direct/row31_charts/Projective.lean#L75) handles a fixed smooth integral projective input with given nonempty patch, normal-crossings divisor, big line and exclusions, with a computable family of positive tolerances. `Solvers.coverage` supplies fixed encodings. No uniform choice algorithm for varying geometries is inferred.

[`respond_partrec` and `respond_total`](../lean_direct/row31_charts/Replies.lean#L53-L100) work for every computable budget, all node codes and **every** raw `Poly × ℤ`. At rank zero the list is empty. Otherwise the children carry the actual reply and index, and have rank one smaller. For prices $(k,b)$ the local cutoff is $(k+1)(b+|C|)+1$. No correctness or propriety oracle occurs in these programs. [`Atlas.charts`](../lean_direct/row31_charts/Tree.lean#L118-L141) proves the original `Charts` for any effective page family with the recursively defined hits. Incorrect allowed replies give `Excess` by [`correct_iff`](../lean_direct/row31_charts/Requests.lean#L85). Only correctness permits relying on validity of the descendants. `Atlas.initial` connects **these same hits** to the seed under `PricesVisits`. The separate unconditional `seed_spec` and `bounded_charts` use different hit predicates. In [the combined construction](../lean_direct/row31_charts/Tree.lean#L52-L74) a hit requires coverage for every allowed reply at or below the index, by a strict height margin or a child under correctness. The missing argument must show this for the actual visits.

### Contact and height [implication | kernel_verified | universal]

[`excess_iff`](../lean_direct/row31_charts/Payment.lean#L49) uses the unique lift outside the **full** exception. Put $R=h_{K+D}-\varepsilon h_A-\overline{\log\operatorname{disc}}(F)$. For an eligible degree-one field and a point off both the divisor and exception, `Excess` requires $\operatorname{count}+C<R$. [`margin_excess`](../lean_direct/row31_charts/Margins.lean#L29) gets this strictly from $\operatorname{count}+m/(k+1)\le R+b$ at the stated price. `margin_after` retains the earlier error terms under nonnegative weighting.

[`integral_hit`](../lean_direct/row31_charts/Reduction.lean#L25) transports a primitive homogeneous hit to arbitrary integral representatives. For a chosen defining equation, take $E=a p(u)\ne0$ integral, with coordinates and scaled coefficients integral away from the specified exclusions. Every hit divides $E$. [`count_homogeneous`](../lean_direct/row31_charts/Norm.lean#L68) uses coprimality of distinct prime ideals and the exact norm to bound the count by $\sum_v n_v\log |E|_v/[F:\mathbb Q]$ over the infinite places. [`count_radical`](../lean_direct/row31_charts/Contact.lean#L61) separately gives $\log\operatorname{rad}(N)$ if all hits divide a positive rational integer $N$.

[`homogeneous_margin`](../lean_direct/row31_charts/Comparison.lean#L29) combines this with $|E|_v\le A|D_m|$, $A>0$, on a `Small` visit. Let $D=[P.K:\mathbb Q]=[F:\mathbb Q]$. If the multiplicity-weighted log sum over the other infinite places plus $n_v(\log A+m\log\rho)$ is at most $D(R+b)+m/(2(T+2))$, then the margin holds with $k+1=2D(T+2)$. The proof uses $\log s_T\ge1/(T+2)$. Both the distinguished-place estimate and the remaining height budget are explicit hypotheses. Exact zeros require separate handling.

### Guardrail 2 [theorem | kernel_verified | class]

* [Excluded and small inputs](../lean_direct/row31_charts/Controls.lean#L22-L51) include empty order, length mismatch, zero constant, zero progression and residue exactly at the period. All five have empty seed and false test. For $u_n=n-PM$, $P=\operatorname{skolemPeriod}(2)$, [`Affine.endpoint`](../lean_direct/row31_charts/Affine.lean#L57) proves the empty seed has price at least $M$. Tests at $(M,m)=(0,0),(1,1),(1,0)$ give true, true, false.
* [A live seed](../lean_direct/row31_charts/Live.lean#L122) comes from $t_0=2,t_1=1,t_{n+2}=t_{n+1}-2t_n$. Its seed is nonempty, yet the test is false for all indices. `inhabited_root` exhibits a valid page hit at 1 below the local price. [`Moving.witness`](../lean_direct/row31_charts/Moving.lean#L88) uses $(n-PM)t_n$, now $P=\operatorname{skolemPeriod}(4)$. For **every** $M$ the datum is live, and for **every** $k$ its test is true exactly at $M$. Hence $M<\text{regularCut}(d)$.
* [`branch_control` and `alias_control`](../lean_direct/row31_charts/Controls.lean#L62-L80) exercise a transition from rank one to rank zero and then an empty list for arbitrary replies, including all aliased constant-one codes and every integer $C$. `point_count` gives zero for the empty divisor. These controls do not instantiate a positive-dimensional height comparison.

### Verification [theorem | kernel_verified | instance]

The designated AWS stage was `local-replay`. All 37 files (3,694 lines, including audit code) compiled with `lean -j2 -DautoImplicit=false -DwarningAsError=true`. Every `leanchecker -v` log names its module and has exit 0. Source, object and compile-log bytes were matched to successful attempts and the checker inputs to the final objects. The 56 phase support source/object pairs match the [prior inventory](astra63_w23_lean4341_row31_phasetests_discharge.md#source-object-and-checker-inventory--sha-256). The input baseline is `ae5901b194fd504dc47bad10609824e8b5783ab1`. Shared HEAD advanced during work. The archive, frozen imports, v2 adapter, phase assembly and phase support have no diff from that baseline. The archive member, working file and AWS source agree. No local Lean/Lake build, provisioning, cloud archive retrieval, commit or push. Bedrock spend $0.

[`Targets`](../lean_direct/row31_charts/Targets.lean) specifies independent comparison types. The [driver](../lean_direct/row31_charts/Audit.lean) uses private imports, `Kernel.isDefEq` on stored **whole** types, a deduplicated worklist with mutual inductives and an additional check of every edge. The ordered ten conjuncts matched. Reversing the first nine failed as expected. Seed, request, response, totality, chart, test, phase, solver and all three equivalence targets matched. Both conditional archive arrows matched the exact archive type with their stated premise. Both compared **false** to the bare archive, and the charts arrow compared **false** to bare `ArithmeticCharts`. Neither requested unconditional name exists.

| Checked dependency set | Declarations | Axioms | Custom / unsafe / partial / banned | Solver | Archive proof |
|---|---:|---:|---|---|---|
| `Row31.fromPersistentLast` | 146,908 | 3 | 0 / 0 / 0 / 0 | yes | no |
| All 612 local declarations from 36 modules and dependencies | 147,376 | 3 | 0 / 0 / 0 / 0 | yes | no |

The isolated run of `(← mkEmptyEnvironment).toKernelEnv.replay` on the full union exited 0. It checked that every declaration was present with its original type in the rebuilt environment. The driver itself is separate verification tooling and passed strict compilation and `leanchecker -v`. The only axioms were `[propext, Classical.choice, Quot.sound]`. The dependency set excludes `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler` and `SkolemPositivity.statement`. The driver read the type of the archive placeholder and checked that its proof was absent after replay.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**[implication | unchecked | universal]** A general construction still has to provide `B` for `PersistentLast`. Deciding each pair $(k,m)$ does not decide the universal tail. Equivalently, [`PersistentCover`](../lean_direct/row31_charts/Tree.lean#L154-L189) needs one effective family whose initial pages cover every remaining visit. The open geometric step is to realize suitable pages uniformly, achieve the outside-cut height comparison on nonzero values, and cover exact cancellations and exceptional points by lower ranks. The integer reserve in the point-page construction is justified only given the missing bound. No Gate C/D promotion or independent alignment review is claimed.

## 3. HUNCHES & UNEXPLORED BRIDGES

**[conjecture | unchecked | class]** For unequal moving coefficients, try the integral equation norm at one distinguished embedding, with a second page bounding the other-place contribution through `margin_after`. The saving in [`Saving`](../lean_direct/row31_charts/Saving.lean#L78) specifies how large an error can be tolerated. A choice of compactification and a computable treatment of the exceptional locus are missing.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**[counterexample | kernel_verified | class]** [`Moving.no_uniform`](../lean_direct/row31_charts/Moving.lean#L99) excludes a single common `k` even on live data. Take $M=k+1$ in the displayed order-four family. This concerns the Boolean bound before the optional coefficient cutoff. It leaves datum-dependent bounds open. The [P5 guards 004, 005, 007–012](astra63_w23_triage_p5.md#12--what-the-proposed-lemmas-establish) and [errata](../wave-20/ACTIVE_ERRATA.md#L400) remain in force. In particular no logarithmic full-orbit contact claim was used.

Earlier attempts are retained. The response proof timed out until the reply was kept as a pair. Two generated recursion companions failed the all-declarations check, so the recursions now use `Nat.rec`. One superseded tree process and one costly expansion of the order-four period were stopped. The latter proof now uses an abstract positive period. A preliminary replay overlapping a rebuild failed on the private Mathlib helper `Module.Projective.exists_dual_eq_one.match_1_1`. Its 5,441-declaration standalone closure passed. The overlap does not establish causation. The final run used a separate input copy in `attempts/final-dQPlyy` with unchanged pre/post checksums. The SHA-256 of `sealed.sha256` was `6e791dbd7251fd4ca4ea099c00436beff91e27eea71a6d8414748337a4bc3701`.

## 5. DO-NOT-REDO & KILL CRITERIA

Reject an empty seed that drops zeros above its price, a literal cut whitelist, a rank or termination guarantee conditional on reply correctness, a count that ignores primitive rescaling, or any loss of the discriminant or error height. The $z=(3+4i)/5,\ m=3^t$ obstruction concerns the full orbit. The uniform-in-data obstruction cannot be applied to a fixed datum. Preserve the distinction between the real fibre and sampled zeros. Stop a claimed closure if the whole type comparison is false, any proof edge is missing, or any archive proof is reachable.

### SHA-256 receipts and reproduction

Use the existing frozen Lean 4.34.1 environment, new code directory first in `LEAN_PATH`. Build the modules in the order below from the directory containing the assembly. For each path `p` without extension run `lean -j2 -DautoImplicit=false -DwarningAsError=true -o "$p.olean" "$p.lean"` and `leanchecker -v` on its dotted name. With inputs held fixed run `lean -j2 -DautoImplicit=false -DwarningAsError=true --run row31_charts/Audit.lean`. The designated worker retains the attempts and logs. The table gives full digests for every deliverable and object. The assembly compile log is `4f7e8f505d1df6f7dbc579025f3c68ced42e271910b507008e4f16877aa2721f`. All other final compile logs are empty (`e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`). Every successful exit file contains `0` and LF (`9a271f2a916b0b6ee6cecb2426f0b3206ef074578be55d9bc94f6f3fe3ab86aa`).

Lean `5045d0056413266e57c625dcd7c365b10e377c52`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, openai/math `0a7d702ba75db81ba09de7600adeefcd637588c1`. The trusted external import is `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`. The same frozen module supplies `Solvers.coverage`.

<details>
<summary>Input, source, object and checker hashes</summary>

| Input | SHA-256 |
|---|---|
| Lean / leanchecker | `e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550` / `ccef1bfe9bfeecea65137d94a69033c1a89f360711f50fa3178e7ba3e696fcbe` |
| Upstream pins / Lake manifest | `14aee6b5af9883dfefaba3c0f06bb56c69b1e8d26560e20c8a8ab4a0ea859254` / `b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168` |
| Frozen manifest / EffectiveVojta comparator | `723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92` / `f3c3a370e897939a1dae4b1e94a5bf1e8880697d7e157c881eea801aa4ced60e` |
| SolverTheorems source / object | `cabe0dec029782e45f1692036f313fb00fe6a5125a5968f0baf5385281a377b1` / `a868f9870193e8db194a9d2aa4c731cb146a71c5a741ca6d97f6e81fa0956771` |
| Statements-only tar | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| SkolemPositivity source / object | `f161819761171e2896a388ac30e9165dc46c8e72fcbc70c5ffc856c143c32fe7` / `abfe72ec910222bf4085822c570483832aa4548c0ac26ee7f494153fbb7324c1` |
| Row 31 v2 source / object | `f83b183c31012721f6856dead119ecdd62ed60f206a445d0e7bff3deeea3e8d5` / `a3a85546fef621d9f839de8e9d178eb3fff4f172a7983c3b2822c9a0ee38aecf` |
| PhaseTests source / object | `848930f24c4d06ad65978604cdfcaeb20f4adcd7faafa104f47c2b43cd32e2dd` / `578f468f26eb1ad7dd5ba02207467f8f82d9477c44212e6b82f553a11ee1df30` |
| Phase report / P5 triage | `87c7d78161908d9f2c52ee5be1a20e1bd81f558a5040725966618f6fe35a7b69` / `feec19f847d09118f86129879d649d220475e4e0e2e1770258eca5a982215179` |
| Coach 6 / errata L400 with LF | `81e6a4d1a3b172e472f78ae84ffdfd4dac7861fc5480e0c0a4415f9c2977577e` / `d5f3313e9af4ccf03ae872575d0911473baedefa08eab5819a63ff678c24d800` |
| Preflight helper / hygiene module | `5b4e82ddce5b378572f2ed3a437360931b17814924d816d6a8e8336ec75cad58` / `20bb38c628700596d8265d84ed99d6fd003b66cd123a7f57ce97b58959aa60a3` |
| Final inventory / replay log | `030595b84a0e9dff08e0e2cf88c169f55a9af02b70b4c924042e88b96af1998e` / `a66cb763e946922a7598756acd6eedb4557fdb15e54292715c0492bad4a4232b` |

| Module | Source | Object | Verbose checker log |
|---|---|---|---|
| [Requests](../lean_direct/row31_charts/Requests.lean) | `d1f892e9cf8adb805dd50271e5ef811f094c4fbc34f17906370b13d7f3b2bb76` | `ea176bb14e6f9ed8f8f6d48a6314726c4e67abc156209a60548dd54e0277fb80` | `fa8a3f3def9b7bc993df32efc6a3bd08b179c3bcbf488d0013c4f2b3bec0c7ec` |
| [Projective](../lean_direct/row31_charts/Projective.lean) | `02dcfd030c98f078e341eb5d5276314a25b6fe0a5a5c4b66806347b68ccfb069` | `eff81f0cdea806a0a72824f855407322284a86abd7919c5c844c9eb26ee8f55e` | `abcdbf7cfe6019a13514ab590891fef09cb65a0d217f72b8f88403ea90ef3b11` |
| [Contact](../lean_direct/row31_charts/Contact.lean) | `20a70f828775b95d88dedc1656b2e52baa3545e5fb76ad5122edd733b1106a37` | `207ce619dcc2055c12072968f0a9cf4bc0313fae65277e9a9368c3a72b03f05b` | `78fa01857d246c6aa657e69ac900492ef14d8d6e7f183da4e4607614ebb23c13` |
| [Point](../lean_direct/row31_charts/Point.lean) | `f362e08fb1ea35a4c300f0cae0973b89670205f1b73f48e6ae1be36465c1e322` | `5225bf01ecffdc86e5131cc987ab9f3edbdd666223e3d42fbffc9612d578033b` | `f0b97012ff1a18a061b030304ea052d0016c638eb7d23caf9d23d58af2e03336` |
| [Reduction](../lean_direct/row31_charts/Reduction.lean) | `b8a70ff5227411d525b9e92c25f47dcec0360ff378f8e3aabdac1f7737f9bc58` | `4b6be7916b5d2e4eecf509292271eeff709e42ada8c33da18dc13380890d506b` | `74548456e003e4475792cde43c2fe41c58a347528bf52a458245789e28804bba` |
| [Norm](../lean_direct/row31_charts/Norm.lean) | `9941f8ad3b39d93064e402f2cfd983c92370ee0684c4635755c5719dff53c045` | `01fe9581705514fdc7d41b336dd12c0f8202e3162c1730195050e335cf6204c5` | `8b99a7ae87f948b4f567fc71d667b171f2a1bd06ba99af4f09b199d1b045f228` |
| [Payment](../lean_direct/row31_charts/Payment.lean) | `0616b61e5c76eb27d0c890957bad8677db1fab7f169d588de39818c2c073db1c` | `5a3541748f7b47f2547a9230df6d6de6d83726f8bf2f970bebbfd28d3e6f0ba3` | `0af7efbb2ecd822c4fe82954d8fbbb40e26a0aac51f237dc274fffd245add37a` |
| [Margins](../lean_direct/row31_charts/Margins.lean) | `dd677ec341552dcb7649dbc9213237e99f1852f69cae13c668b68204019d03dd` | `90002f11162bc32ac55a7f9305577c5946fe33fd60c764f4c8630e7659d48746` | `bfab45d3c3c83e3eb1f5252682d7d69af0fb296cdaf1d6246ba52888c0c6188d` |
| [Search](../lean_direct/row31_charts/Search.lean) | `3d4d05c75b783e530331d1e7e22c1aafd82ff5a70c813c996dfefb154242c5a7` | `b2553f67feadf338540d0868dc67d86853bb3071049ecbd7856b89ce14d92434` | `8ffe33ac142e7fb5f8dd983fc642743bdd9b77f6a920b5bb6d130d55d7386da7` |
| [Separation](../lean_direct/row31_charts/Separation.lean) | `16510d17e408ea1a71c647530840cdbf507ec23582b6ce2292fe09622eee6fb4` | `6823e14d3ee9dda8af85e94f7f795021e03e76a2d92169780e34f4634df35dec` | `d1f765c3fbd36c05c26c24987e2e1b944ccf2a2083f917899532e5230919e8d4` |
| [Modulus](../lean_direct/row31_charts/Modulus.lean) | `192ba6ac5bbd161b09b17e92d8bc876b84b3419ecd02246141abef9cdfadf4fc` | `306cb75498e44e9a10ff7782e835d839a960dfbc6bdcb275b6b1147bffc3ee3f` | `c81c0cd0e613b2ab9296a2bef49b53793105e1f5823ce680bb6e9420e3e1b0c4` |
| [Gap](../lean_direct/row31_charts/Gap.lean) | `3f97240191fe0a4fda72593c6abfb10896764600d5b36951be308f35c4093e51` | `b1ab8198c591225b4f9eddb50a7afbd9670d10d43a22dd28bfadb6dd8192e505` | `f704374a503b0950a554c2a226a6c8ee518fe8abd27e3239f5e4b6e87871cd62` |
| [Fibre](../lean_direct/row31_charts/Fibre.lean) | `c7ad5088a2e0526004b1a6a8ed3004ef4f0c6c3567817d26a045f8050c3d411b` | `847cbfe890a15e1b651f43bafc84c8909b7ca5d5fa4a96abf89ceb47fe0882b0` | `313fd252d84aa3a2ca30b9e62b27eba552820683c85a3051bdfd9e46384cc4d2` |
| [Coordinates](../lean_direct/row31_charts/Coordinates.lean) | `c10651fb71e5302ec20748b27627a5047151945ecd6c1cfe3b54e1ae4f7174d3` | `6ece667bc763fc12fafd2c7c0ca65e19e0254f944d36d6175065445e993c7f44` | `a3c532eaee004611be670f6c3e19706aad906f9c1aaa226f4e78674173c10890` |
| [Reflection](../lean_direct/row31_charts/Reflection.lean) | `d403b7d6a5321be68a8e16309af820eeaba89b7089ff7c7c15589fd088e45430` | `d0231b6800f20880670160efab94e1113539c16a414920521c826745f08a3a6e` | `8f46f7d065e854a98c06f2720bf5e3d9cd489a0eaa2663a6bc8332443addf17e` |
| [Decision](../lean_direct/row31_charts/Decision.lean) | `8fa6f3aae7ed71a2a620623f49b4965a720e5e5d933d4430e060ebce91f8a1ec` | `cd69153f65292e9cdec172e0ad776ae1f5a80448b20893a82a838981ccdb5ad4` | `e662d58413bfd04630360b66ad58b396307e6a610db776d279e1d15ea715bc77` |
| [SearchCode](../lean_direct/row31_charts/SearchCode.lean) | `6f040c914fa538d6ef327f8031d1d7cc6d2c4cf8d96e147f6464a0ba3d5acf40` | `f24601908d05742a8e40c5b4e3992b38ed9777a19ec1725dfe29c1bd2b167919` | `5ef5ace98bea3cd041bd06478e8e548e98430e93da24304d0a020e2a5093cb98` |
| [Seed](../lean_direct/row31_charts/Seed.lean) | `5c9397a486b39adafa7d7af6f95728d4f39ae7131fd88ebc7a3b35b4e66d05bd` | `7ea2dced14c7678bffe10affa0805538424bcfe87d41de5e87234df49a728564` | `57325532cd3af5f1c9f8d2651ee9d24b528577f5dd0e27af466e71398a592615` |
| [Saving](../lean_direct/row31_charts/Saving.lean) | `37148a36368f3205d37187da6d3b556268f41794f260b9b549f1a7df159fef38` | `328969a89d476d9e88b480426a0ad81cec2808865adfc0f99e9ad15f60645b6d` | `6cafcb98c724843227f4e8b6b8e59dd8da0e0d8d73871d7c4e4118fe3c877664` |
| [Comparison](../lean_direct/row31_charts/Comparison.lean) | `867ebbd95d2256ce7bea403eb34a8cd872091d882b26968dfe79bfaa5754ad9a` | `3638f23611cd801b62b4958ff8a1d0fbeafdd4475b2a0e99125c2f2bf485f743` | `21a119ed3a991b411aceecdb9a1426793b6e2300ee7aca96b10ede016955869d` |
| [Replies](../lean_direct/row31_charts/Replies.lean) | `fbaf9d4f29dbdc442c0cc1960cc3eb78872c0a54355436209653a809c84d81c0` | `a9265f66f116fd7d343d4acf685e6b689ee8d453d84f261d731530beb66ed39b` | `eadd0db8c61c3922efc6d21c92d107977faf156c805c93adb326776510322ed4` |
| [Integral](../lean_direct/row31_charts/Integral.lean) | `23a5ae2a5fce6e7e4e3163c86a5df080221b17f9dd1a964679e2eacb17c0438d` | `d14c0cb43b1869024fe38e5d97e1bac81c40b7c9f92ad8df20cb9beb25c9de04` | `071865eadce314041167f7805a4b9296326b034fa4ff8c6b0e5de24664e16609` |
| [Narrow](../lean_direct/row31_charts/Narrow.lean) | `131a33f777410b2da6d854cfe45358ea237c19e813b79c840aee1b2d020d9ff0` | `50a3a39b3470d0b8edbd726c68fb511ea032fcd2445da45b755cc4e5a95b7eeb` | `386c4d2c403309baa3e32a52748e90968610a53f62000005685ff616f37cbcdf` |
| [Tree](../lean_direct/row31_charts/Tree.lean) | `787533f0da18bda5500ff46af70ab7f5a13cd8421e06a583eb661004552ac659` | `ce27d4587bf7d51099b0c7eb72d392aab42b78ff12ab43378165ccd76cfc8acb` | `ea16947413c0ec45f39755cc7b37c1ef28820fd5b328af875d6b31be9c620094` |
| [Necessity](../lean_direct/row31_charts/Necessity.lean) | `890b5c2e38d7b74ad4ef1312d47d8079bcbbd3a21b0f5fa085738127c913a550` | `8206cabf5ff8928c52b02faf5c019a23d08e8157f00beb7ed36b1fe857a06d45` | `0b2140640cefbda970a77332c2e0139bfdd3c1a77dce023e0c8f4c28bd042f61` |
| [Sharp](../lean_direct/row31_charts/Sharp.lean) | `5680ab2f4b3f5cd5b2f19a18a9bd9ebbbc4177b38bea7da2ddf607c4d01e910f` | `32cc0752958fa9ca7c3e51d56999062eb06a3ba0ecd224a9bcf525c7937d358a` | `0f9331f3140c77db218d1c9198857310e4a6396d5dbfe728e6cd000460c6c568` |
| [Test](../lean_direct/row31_charts/Test.lean) | `74a2cf4cf384bcab23b7a6cdad664092c5ac013e21db14c9bfd649100df25e93` | `7dcafd32c212725aad0c20842052e2738afe4c78edc3cf6c4dc5e52639da5071` | `885de39b2bfffb4226ccf6598e414e2c4a68a926c23ceb8c3433c2258a727bcd` |
| [Bound](../lean_direct/row31_charts/Bound.lean) | `3ef0dbd9ec7c76dcc609e8c8643b97c4d4245f1ae7396136cfa8d7b0165ec04e` | `832769d93149d8fa0d58a1799b2a801ba543b24db204c25af531295a48e932e5` | `0445e62af8563c10b8350204aa7806623e968c7ce67e53bb85135829cb111efc` |
| [Pair](../lean_direct/row31_charts/Pair.lean) | `23c83f4167660d32a57b0fea03fde2847bf01c582107a93412599fc85c7508f6` | `7817d0a9b5da9e4bade0822e8a06dcd48b4f0add61d72939b564120b7e1bf750` | `4dff970c259538340893c9db2d7fb9e7e6e30f1ecc7dfcf57bd4abeb00c5966b` |
| [Live](../lean_direct/row31_charts/Live.lean) | `c91cbb16c4c3ed897346ae3c12ef84c313a8f7c955d361fe78976585a9222597` | `b9f09e9b9224920f83e932889f8df802a12b5ecedca448c33ab99ca26de290ec` | `a89a356e5b3b8f20132e26b78deb5830bc588c32fb1287d33f1d2b6091239eb5` |
| [Affine](../lean_direct/row31_charts/Affine.lean) | `d24425bd4c567642376c78d30a67a80da443dab6a9e51dc4ea2de0f1aed7dff2` | `b10dcb18a302a801ff18c086c6d762daaac6f15b02fba87336c343c7687cce0e` | `6601e7438707f9e966d0b0a37180b0dbe2364a7d82ada56d816271ef7b9ee75e` |
| [Controls](../lean_direct/row31_charts/Controls.lean) | `fae74ab2c6fa3572ce6b529b593e970bbd806c790feb13834335d24edf864e37` | `8da9fb773dbf25d727138344dc24fe3732421ef6ec5bfe86621296723f1315ee` | `bb4416670382f0c7649d9d7f8d1c163b90ec13bf3040f84fed29d8127cbab134` |
| [Coefficients](../lean_direct/row31_charts/Coefficients.lean) | `8affe90829c4e7cb4e5c7f4de43db6781b719d72eeeda910e9118a28b943af4f` | `2e9143b661c88ec3cac5501cb5e12367d123fef887b07d3a7feb1a65192ea7ee` | `7a988f87b0ac8eff35668e3340ed0e3a4bbf16adfdbd01763ad558db13977f3d` |
| [Moving](../lean_direct/row31_charts/Moving.lean) | `db55d9f36b93677f2d1924baf2ef760ac34c3458ec5863c5753195901f496f3d` | `f6121565fac1cc07ce81dba521af40f4bdf1507e3fad73e5f647acf4dc7bace4` | `1595ccc29bbb49170dfc86926efae0bd34940ffe48d0c2498f7ba4a2413139d9` |
| [Assembly](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_Charts.lean) | `58daf9a1db05efcaa23806b995cc9c88bd62a569c8622fc4ce8347980d517ced` | `5c78dc7f144c85e2201671c73eaafe96336f273f00ab93a0496ffe4e56df227f` | `f0e225a8679699efcdb9777f2caf661651265a45dd4733784fb34aa54342d217` |
| [Targets](../lean_direct/row31_charts/Targets.lean) | `44086c868947b598d6dcfd18848a5fd56bbdcf3c265a7ce92974bfe67bd1ce3f` | `c849ade166ac186641c05164622440b8458b711b16da0e6d32785c25992ec7ab` | `663ae720cfa640f4a2cdde875cc023fc06612a4693ea02c20218615e341c0353` |
| [Audit](../lean_direct/row31_charts/Audit.lean) | `3e0e91d9073f461731f8cfc7724bcb19d565dc70abd8cff3385572349b642370` | `2a54e6f4600a278dcbc8ee31eacaecf1eb0dafc1744d5041776096c508fec5a1` | `302bbadc5358c300007106ae2337b9dc1825805d20d0c9b9c1055c5ee253555d` |

</details>

### Completion record v2

The self-digest is SHA-256 of the complete UTF-8 report with just the 64 hex digits of the report field replaced by ASCII zeros. The literal file digest is supplied separately.

```yaml
completion_record:
  proved: >-
    [equivalence | kernel_verified | universal] ArithmeticCharts iff one total computable datum bound clears the decidable test on all live inputs.
    [theorem | kernel_verified | universal] Computable seed with SeedSpec, exact fixed-page requests, total rank-decreasing response for every polynomial and integer, and integral contact and height comparisons.
    [theorem | kernel_verified | class] Equal-polynomial pairs without lower rows clear beyond a computable coefficient cutoff.
  open_assumptions: "Row31.PersistentLast. Neither a general algorithm for the bound nor a covering effective atlas has been supplied."
  hunches: "Use the distinguished-place norm saving with a second comparison to bound the other places."
  refuted: "A single constant bound even after the live filter. Moving.no_uniform uses a prescribed zero on an order-four recurrence."
  do_not_redo: "Reject full-orbit logarithmic contact, universal prices, skipped zeros, whitelists, correctness-dependent termination, or premise-erasing validation."
  gate_c_delta: "Gate C 0/6 anchors, 0/41 kernel files, 0/41 paper files. Gate D 0/6 anchors, 0/41 files."
  research_leverage: "MEDIUM — exact computable residual, effective real-fibre and coefficient cutoffs, and an explicit norm saving."
  audit_needed: "Independent review of the equivalence, normalizations and coverage boundary. Prior alignment applies to the baseline."
  next_attack: "Construct an effective nonzero visit page satisfying homogeneous_margin and a lower-rank route for exceptional and exact-zero visits."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_lean4341_row31_charts.md 061231c8ec71028e48080928ad17565d99272ec448fa2e8edafb8454042da399"
    assembly: "attacks/lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_Charts.lean 58daf9a1db05efcaa23806b995cc9c88bd62a569c8622fc4ce8347980d517ced"
    verifier: "attacks/lean_direct/row31_charts/Audit.lean 3e0e91d9073f461731f8cfc7724bcb19d565dc70abd8cff3385572349b642370"
    replay: "replay.log a66cb763e946922a7598756acd6eedb4557fdb15e54292715c0492bad4a4232b"
    inbox: "none"
```
