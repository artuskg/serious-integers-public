# Wave 20 · Symmetric q-stability and the next external math audits

**Decision · Take the certificate method. Keep the arithmetic hypotheses explicit. Gate C stays 0/6.** The useful step for Serious Integers (SI) is to search for a dual numerically, bound its cost on actual observational intervals and certify the sign on the *whole* remaining region. At 41959 this gives eight new rational tests. If the spin ten has central order five, its first noncentral height must exceed **0.331** under the specified observations. Two different tests force off-line quartets. The branch remains open without ERH. Separately, transfer test 3c gives $|L(1,\chi)|>1/(24\log f)$ and a zero-free disk of radius $1/(20\log f)$ about 1 for every nonreal character modulo $f$, including imprimitive ones. This paper proof awaits review. The result needs no product structure on the zeros.

Read the [ranked queue](external_math_drops_ingestion_queue.md) for dispatch and the [offline checker](../checks/astra63_w20_intake_google_sym_q_stability_check.py) for the exact rows. Below, the first five sections give the decisions and new argument. The three technical sections then give the half-order proof, the ninth-order proof and the six SI tests, each separating what was verified from what remains open.

| Question | Decision | Limit |
|---|---|---|
| What survives as mathematics? | A quantitative half-order deficit on every bounded balanced cube for correlation at most 1/4 in modulus. Exact moment pricing, Bernstein bounds and a tail proof carry over to other domains. | Sharp equality for all interior correlations is a source theorem. The new deficit has a smaller range. |
| What changes in SI? | A narrower 41959 region, one rigorous signed SC-04 window, a local zero-free disk and inverse-log bound for every nonreal character, a translated valuation criterion, a recurrence and a C1 matrix test. | Only the explicitly stated implications and finite checks. C1 still needs an arithmetic saving. |
| What can Gate B reuse? | Freeze specifications and gate code together. Prove the link from every finite predicate to its mathematical target, then account for every shard and theorem dependency. | No local Lean replay, no imported proof, no new Gate B result. A raw upstream checksum defect is reproducible. |
| What to dispatch next? | Audit 379.01 and 379.03 against the two-error step of 382 and the actual calls in 384. In parallel test the 003.01 strip and the Dedekind and abelian interfaces below. | Leave the twelve December endpoints with the existing auditors. No anchor promotion on source evidence. |

**Sources and custody.** [Google Research release tree](https://github.com/google-research/symmetric-q-stability-lean/tree/d891d0d792fccc54fb9d4cd7a61ac6756678141d) `d891d0d792fccc54fb9d4cd7a61ac6756678141d` (v1.0.0), [Javanmard, Mirrokni and Woodruff](https://arxiv.org/abs/2612.11578v1), and [OpenAI index](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/CONTENTS.md) `0a7d702ba75db81ba09de7600adeefcd637588c1`. SI launch revision `7efd5b857201920bea363b1d218e09be281ae8ed`. The archive SHA-256 is `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` (346,624 bytes). Comparing all 41 regular members in memory gives 314,896 source bytes, identical to the SI statement tree `8c3d5478ea29beb686fda26c93088e09b2f1e045`. No archive change. Six parallel Astra 6.3 max lanes examined the half-order core, YuQ9, transfer, OpenAI, Google and adjacent libraries. Research and verification ran on the designated AWS worker. The stock local preflight alone has the limited exception for its automatic historical link and digest checks.

**How to read the evidence.** The tags are logical type, verification status and scope. An independent source or arithmetic check covers the named object only. New paper proofs carry `unchecked` pending independent mathematical sign-off, even where the verifier certifies their finite inequalities. Only audited statements within their hypotheses are candidates for downstream premises. No `kernel_verified` claim is made here.

## LOAD-BEARING PROVED

### A narrower region for the spin ten at 41959

**PROVED-FULL implication with EXACT-COMPUTED edge certificates [implication | unchecked | class].** Let $G$ be a locally finite multiset in $|\Re z|\le1/2$, invariant under conjugation and negation, with nonnegative integer multiplicities. Write $z=s-1/2$, $x=|\Re z|$, $y=|\Im z|$. Require exactly five atoms at zero. For $0\le j\le38$ put
$$
 h_j(z)=\Re\left[\left(\frac{\sinh(z/4)}{z/4}\right)^8\cosh(jz/2)\right],\qquad
 K(z)=\Re\frac{3/2}{9/4-z^2}.
$$
Use the removable value at zero. Assume $\sum_G K<33$ and $\sum_G h_j\in[m_j-e_j,m_j+e_j]$ for the **first 39 balls of the first block** of [Round 11 GOALS](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py#L506-L546). These are the ten's splines, with no signed subtraction. The tail estimates below imply absolute convergence. The [input check](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L46-L76) binds both earlier checker digests and extracts the original constants by syntax. It does not re-evaluate the earlier prime sieves.

Then all the following hold.

1. Every noncentral atom has $y>.331$. Through $y=.345$ a noncentral atom must have $.25<x<.35$. No off-centre real pair occurs and no critical-line pair occurs through height $.35$.
2. There is a quartet with $x>.20,\ y<.54$, and a quartet with $x>.23,\ y<.60$. They may coincide. Neither conclusion assigns the quartet to the first height.
3. With the additional [Round 10 residual and exterior bounds](astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate.md#L169-L193), transfer test 1 below gives a quartet with $x>.11760,\ y<.52248$. **In this joint setting the first positive height lies in $(.331,.52248)$.**

**Proof.** For each of the [eight integer rows](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L889-L1017) divide by $10^{14}$ to obtain $(c_0,\ldots,c_{38},u)$ with $u>0$. For $D=\sum c_j h_j+uK$, the noncentral sum is strictly less than
$$
 B=\sum_j c_j(m_j-5)+\sum_j|c_j|e_j+u(33-10/3).
$$
Indeed $h_j(0)=1$ and $K(0)=2/3$. The table rounds $B$ **up** to millionths, including the negative caps. Conditions on $x$ always lie in $[0,.5]$. “Axes” below means the real segment and the critical segment through $.35$. Each price is a lower bound for one atom.

| Row | Cap | Region with a positive price | Further region with nonnegative price |
|---|---:|---|---|
| Q | 3.994270 | $D>1$ through $.318$ | $y\ge.318$ |
| P | 6.496763 | $D>5/4$ on axes, $D>1$ on $.31618\le y\le.492$ | $y\ge.492$ |
| E | 1.958037 | $D>1$ on axes | $x=0$ up to $.492$ and all $y\ge.492$ |
| A | 3.924207 | $D>1$ on $[0,.25]\times[.318,.345]$ | $y\ge.318$ |
| B | 3.940155 | $D>1$ on $[.25,.35]\times[.318,.331]$ | $y\ge.318$ |
| C | 3.279559 | $D>1$ on $[.35,.5]\times[.318,.345]$ | $y\ge.318$ |
| X1 | −0.019579 | no positive price needed | $y\ge.318$ outside $x>.20,\ y<.54$ |
| X2 | −0.080179 | no positive price needed | $y\ge.318$ outside $x>.23,\ y<.60$ |

A quartet costs more than four in the first region of Q, so none is there. Suppose a pair occurs on the stated axes. If a quartet has $y\le.492$, its height exceeds $.318$ by Q, so P charges the pair and quartet more than $2(5/4)+4=6.5$. All other atoms have nonnegative price by Q's localization and P's coverage. If no such quartet exists, E charges the pair more than two and every remaining atom nonnegatively. Both alternatives contradict the cap. The only orbits left at or below $.345$ are therefore quartets above $.318$. A, B and C exclude the closed rectangles shown, including shared edges. Finally a strictly negative sum for each X row forces an atom in its omitted region, necessarily a quartet. This argument uses **orbit sizes** and works for arbitrary movement and multiplicity of all other orbits. Fractional or signed atoms would invalidate the inference.

**Global sign certificate [theorem | independent_audit | finite_test].** The following details explain what the [integer evaluation](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L1021-L1180) proves and which analytic estimates connect it to the strip. The optimization that suggested the coefficients has no role in acceptance.

- **Tail.** Partial fractions give $K\ge1/(4+y^2)$ since $1\le3/2\pm\Re z\le2$. Set $L=\sum |c_j|((9/7)^j+1)/2$. The exponential series gives $e^{1/4}<9/7$, so $L\ge\sum|c_j|\cosh(j/4)$. Since $|\sinh(z/4)|\le\cosh(1/8)$ and $\cosh(1/8)^8<2$, the spline part costs at most $2L(4/y)^8$. The checker requires $2L(4/50)^8(4+50^2)<u$ for every row. Monotonicity gives strict positivity beyond 50.
- **Domains.** Each summand is harmonic on the whole strip. Check all four edges of the priced rectangles. For an outside strip use the horizontal lower edge, the vertical side up to 50, its reflection across $x=0$ and the tail. For an X row with cut $(l,b)$, the lower boundary in the positive quadrant runs from $(0,.318)$ to $(l,.318)$ to $(l,b)$ to $(.5,b)$. Reflect this boundary too. Applying the minimum principle on the resulting compact polygons avoids any assumption about the sign on an artificial internal seam.
- **Interpolation.** Divide every edge into panels of length at most $1/16$ with 17 equally spaced rational nodes. Each spline is the real part of an exponential average with exponent drawn from the sum of eight independent uniforms on $[-1/4,1/4]$ and an independent sign times $j/2$. Its absolute exponent is at most 21. The weighted 17th derivative bound is $2L\,21^{17}$ by the same real exponential moments. Each pole is at distance at least one, giving $17!$ for $K$. The degree-16 interpolation remainder is at most $2L(21/16)^{17}/17!+u/16^{17}$.
- **Node error.** Work at integer scale $S=10^{80}$. Evaluate $e^{\pm z/4}$ by a degree-144 Horner sum with $|z/4|\le13$. The truncation and complex flooring errors are at most $3^{13}13^{145}/145!$ and $2\cdot3^{13}/S$ respectively, each below $10^{-70}$. For nonzero sampled $z$ the checker demands $|z|\ge10^{-6}$. Thus $2(e^{z/4}-e^{-z/4})/z$ has error below $10^{-62}$. Its true successive powers through the eighth have modulus below 2 by the real exponential average, so three squarings cost a factor below $10^4$. The two step multipliers $e^{\pm z/2}$ have modulus below 2 including roundoff. True products through step 38 are below $2(9/7)^{38}<10^6$. Each multiplication has error at most twice the previous error plus $10^{-56}$. This leaves ample room for a $10^{-25}$ row error even after weighting by $L<200$. At zero use the exact spline value. The rational $K$ is floored directly. The interpolation amplification is at most $16^{16}2^{16}/16!$ by the product formula, costing less than $10^{-11}$ after scaling back. The checker requires that plus the interpolation remainder to be below the deducted $10^{-9}$.
- **Exact positivity.** For $t=V/(U+V)$ the $k$th Lagrange basis multiplied by $16!(U+V)^{16}$ is $(-1)^{16-k}\binom{16}k\prod_{j\ne k}((16-j)V-jU)$. Require positive homogeneous coefficients after subtracting the price and safety margin. Recursively split by the two substitutions $(2U+V,V)$ and $(U,U+2V)$, covering both halves of the nonnegative cone. The [sign routine](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L525-L541) accepted **51 edge tests, 6,518 panels, 6,584 leaves, 66 splits, maximum depth 3**. A polynomial positive at endpoints but negative at the midpoint is a rejection control.

This is the transfer of the YuQ9 residual-versus-price argument and the YuHalf interval discipline. Harmonicity replaces the cube geometry. Integer orbit sizes replace its discrete feasibility cuts. The quantitative cube theorem below has a separate proof and is unnecessary for this implication.

### Verification evidence and replay

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** The following checks were run on the pins above. The offline verifier returned exit 0 and **56/56 adversarial mutations rejected**. Mutation counts measure coverage of the indicated tests only. The separate manuscript replays are outside the Python verifier.

| Binding | Actual check | Scope and outcome |
|---|---|---|
| [SI and Google](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L46-L203) | Compare all archive members, rebuild tree identity, read Google HEAD and tree `9a0244603dfdb4b9e7d2bbb7e4c74664ab43b234`, recompute all 776 Git blobs including 516 visible Lean sources | Nine release locks, seven pre-header identities, three root package mirrors and both cross-check bundles accounted for. **14/14** custody and receipt controls rejected. |
| [OpenAI](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L205-L258) | Exact Git blobs and SHA-256 of both indexes, family keys and PDF paths, seven history sections, edition counts, toolchain and dependency manifest | 379 present family IDs, 748 current PDFs, 252 family notes, 211,642 Lean paths, 35 direct Git pins including 11 LANA. **3/3** index controls rejected. No paper verified by this count. |
| [Cube](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L1183-L1256) | All 1,130 balanced tables with values in $\{-1,0,1\}$ for $N=0,1,2,3$ | Check mass, symmetry, $T_{-1/2}^2=T_{1/4}$, Walsh multipliers, Parseval, $2\to4$ at $-1/2$, $F_9$ and half-order bounds at $1/4$. Exactly 12 signed coordinates. **4/4** controls rejected. |
| [YuQ9](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L260-L455) | Match 212 sources and 29 slab types. Recompute the indicated exterior claims with rationals | 20,880 Bernstein coefficients on 58 panels, 17 expectation tests, 202 entropy panels and eight terminal panels, among other tests below. **8/8** controls rejected. |
| [SI transfers](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L457-L886) | Recompute the four earlier dual restrictions, SC-04, character, sumset, recurrence and coset controls below | **10/10** controls rejected. The eight new rows add the global edge tests just proved. |
| [Interfaces](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L1258-L1278) | Test two-error norm bound at denominators 8 and 4, inertia and orientation modulo 15, central subtraction, positive Poisson weight, quartet price, arity and midpoint | **8/8** controls rejected. For $b=q=3$ the norm premise passes $E_{11}/8$ and fails $E_{11}/4$. At 5 get $1-X^2$ from inertia invariants, at 3 the marked quartic character distinguishes $-i$ from $+i$. These controls do not establish the respective general comparison or Euler product. |
| [Character and C1 extensions](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L1280-L1348) | Three homogeneous circle proofs with 87 leaves, order budgets, 29,511 ternary cyclic weights and two exact matrix controls | **6/6** controls rejected. These include both exceptions to the generic price test. |
| [Analytic constants](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L1350-L1374) | Nonreal characters, all moduli. Check conductor and gamma ranges, exact log bounds, strict disk and integrated comparison prices. | **3/3** controls rejected. The completed-function argument is a paper proof. |

**Reproduction.** From the SI root on the prepared worker run the command below, or use the identical checker in the worker checkpoint's `out/` directory. Python 3.11+, its standard library and Git suffice. All controls run by default. Inputs are read-only and there is no solver, network access or Lean invocation in the checker.

```bash
python3 -B attacks/checks/astra63_w20_intake_google_sym_q_stability_check.py --selftest
```

Use `--si` for the SI snapshot (statement directory and Round 10 and 11 checkers), `--archive` for the original tar, `--google` and `--openai` for the two pinned repositories and `--cover` for the [v1.0.0 compressed cover](https://github.com/google-research/symmetric-q-stability-lean/releases/download/v1.0.0/q9_cover.json.gz), 66,227,807 bytes, SHA-256 `c9e462800a0eb89f936870f44786158f4977f96767ec8fc15aa4d564281c2939`. Defaults point at the existing worker copies. Checkpoint paths here are relative to `w20_intake_google_symq_and_frontier_scout`. `analysis/run4.log` holds the final arithmetic transcript (SHA-256 `266a8af4c526616ebf4be08bf11127e47b8b99e4333d482cb15699d16a4a53e9`). The control names appear in the result object at `mutations`, `YuQ9.rejected_names` and `transfers.mutations_rejected`.

**Separate Python/Arb evidence [theorem | independent_audit | finite_test].** Executed upstream programs with python-flint 0.9.0 and three workers, including the stock source license headers. Let `G` denote the pinned Google repository and `D` the checkpoint root.

```bash
python3 -Bu "$G/crosscheck/qhalf/cert_yu_gm_arb.py" --workers 3
python3 -Bu "$G/crosscheck/q9_audit_bundle/certify_q9.py" "$D/replay/q9_cover.json.gz" \
  --reference --structure-only --workers 3 --out "$D/replay/q9_struct.json"
```

- **Half order.** The high-correlation $[.90,1]$ paper verifier passed its AST audit and Checks 0–4 in 576.53 seconds, including 718,372 Check 2 and 240,210 Check 4 boxes across 19 bands. `replay/qhalf.log` has SHA-256 `bfe4892f5ffc4c43da34ec38bbd640ab591ba1241e2be4bbfd9cac0be5c58a22`. These paper boxes and the generated Lean leaves are different counts.
- **Ninth order.** The pure Python reference run passed the exact 37-slab partition (263,006 splits, 256,160 leaves labelled certified, 20,618 excluded), metadata, cutoffs, two-dimensional global Hessian and summaries for 50 anchors, and the exterior verification in 688.79 seconds. `replay/q9_struct.json` has SHA-256 `32eccac7dd57867a0367e7bb54111d16f4115817520026a194767c50754f908c`. Structure-only mode does **not** re-prove the interiors of all labelled leaves or the four-dimensional anchor inequalities. The independent rational tests in this intake cover only the indicated subsets.

### What the gate evidence establishes

**Source and receipts [theorem | independent_audit | finite_test].** [LOCKS/SPEC_GATE_DIGESTS.tsv](https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/LOCKS/SPEC_GATE_DIGESTS.tsv) hashes to `fcb763ca3615de8fbe81dbebbc4f0542d7cccf7f058533debd2cda403744bfcc`. Each of the three libraries contributes Spec and SpecSanity. YuHalf and YuQ9 add Gate. YuQ9 adds the backbone driver. Seven entries match the campaign size and digest after removing the four-line release header in memory. `QStab/Spec.lean` and `YuQ9/GateCheckBackbone.lean` each declare one comment substitution. Only their release bytes are independently bound. The toolchain, package description and resolved manifest match their lock copies. Upstream pins Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The [verification guide](https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/HOW_TO_VERIFY.md#L3-L33) reports a separate large release with 656,221 Lean sources and a compositional proof. The supplied YuQ9 backbone handles eight outer slabs and derives 13 conclusions given 29 strict slab propositions. In 30 supplied logs the two expected scope lines per component match exactly, all 30 axiom cross-checks pass, and 39 axiom printouts have only `propext`, `Classical.choice` and `Quot.sound`. The 235,382,276 declaration count sums cones with repetition. All **29/29** qualified types are present and match the source binders, including their rational endpoints. The [review guide line 359](https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/REVIEW_GUIDE.md#L359) says 26. [The stock comparison](https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/BUILD/check_assembly.py#L245-L255) allows an absent archived type line. Our stricter check requires all 29 and rejects deletion.

**Specification to kernel [implication | unchecked | class].** `BUILD/verify_sources.py:4–26` distinguishes a full release manifest from an allowed subset, checks sizes, hashes, duplicates and extras. `HOW_TO_VERIFY.md:124–144` describes ordered compilation, two gate scopes and a separate elaborated-type comparison. `BUILD/check_gate_log.py:4–23` checks the run result when supplied, errors, summary lines, cross-checks and expected component records. `generators/README.md:3–27` separates search, certificate generation, manifests and assembly. The generators emit data and `decide +kernel` proofs (e.g. `generators/gen_poly3d_lean.py:2656,2789,2832`). The specific finite test still needs a soundness theorem, input binding, coverage and a theorem applying it. A fast mirror has to be proved equal to the checker it replaces. The gate inspects the resulting declaration dependencies, including recursor rules. It rejects `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`, native reduction constants, missing dependencies and extra axioms. It distinguishes library implementation attributes from prohibited project overrides. A lexical scan is supplementary. This intake checked the texts and logs, without rerunning the gate or compiling the full release. The authors report the single-term assembly unelaborated owing to the memory requirement above 220 GiB.

**Why two verifier results can agree without identical computations.** [Manuscript deviations](https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/MANUSCRIPT_DEVIATIONS.md#L23-L76) reports common partition data, only six sampled multiplier comparisons, and different leaf proofs. Standard leaves use integer Kronecker/Bernstein and SOS certificates in Lean. Small-$\beta$ leaves use Taylor panels. Interior anchors use 48-bit balls, with replacement two-point subsolutions on slabs 02, 32 and 33. A matching leaf count alone cannot justify the replacement. The invariant to audit is the exact proposition consumed at each interface.

**Gate B proposal for SI 4.34.1.** Keep the unchanged archive and its `Statement` definition as the target. Pin exact import and package versions, statement, independent sanity tests, soundness theorem, checker, shard drivers and expected endpoints in a single manifest with distinct raw and normalized identities. For the 41959 certificate, first port one Q edge including the removable origin. Prove the scale and true error bound, the homogeneous positivity implication, then partition coverage and the harmonic minimum argument. Separately justify the arithmetic observations and positivity of $G$. Reject a changed denominator, dropped shard, reversed inequality, changed variable or weakened hypothesis before accepting a result. Verify theorem and module dependency cones and compare the elaborated binder types in the actual SI environment. Do not use the archive placeholder theorem as a premise. Require the independent signatures, nonvacuity, alignment and circularity checks of `wiki/PROTOCOL.md:59–63`. The 4.33.1 receipts provide a design example only.

## CONDITIONAL / PARTIAL / NUMERIC

**41959 [implication | unchecked | instance].** The new inequalities concern the spin ten in the **absence** of a line-support hypothesis. [Round 11](astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit.md#L121-L164) supplies a first moving quartet close to $(.2659344914,.4228151918)$ with componentwise radius $.000431$. The whole first box survives the new bounds. The missing step is exclusion of every admissible integer complement or an additional arithmetic restriction on the moved atoms. Independently review both the observational enclosures and the analytic error proof before promoting this argument.

**Concurrent evidence.** In the Round 12 snapshot `astra63_w20_r12_online_artin_erh_and_green_tube.md` (sections 1.4 and 2.2) (SHA-256 `69e7e73e60a9cfde4c06acc4151ce5decae623c89a8d02e35e3c2a9bb30656db`), Dedekind ERH would already force $g=1$. Both retained line spectra at $g=1$ fit 152 measurements including height 13 and still have opposite central doublet behavior. These examples address a different question. Neither supplies a $g=5$ spectrum on the line. The ledger rows `astra_l2_r12`, `carbon_symq_oai` and `astra_oai_382_384` were checked against the concurrent snapshot. The initial review left twelve December manuscripts dependency-unaudited. The queue records the more recent conditional A.1 and Hodge comparisons and isolates the imported ordinary geometry. At the later ledger snapshot `c6cf5231b2762210382e428981903eb300b69214f2872ae4b3b4d632cca706f4`, `carbon_run12`, `opus55_c1_a4_r11_seat3` and `carbon_run13` record separate reviews of R11, C1, SC-04 and R12. The last keeps ERH explicit. Those reviews predate the eight new duals. The `astra_guo_no_siegel` entry distinguishes its audited negative-discriminant input from later extensions. Transfer test 3c independently derives a stronger local nonreal-character estimate from classical inputs.

**Scope of the scout [theorem | unchecked | finite_test].** The queue separates measurements of source coverage from the advertised claims and proposed transfers. It screens all 748 current OpenAI abstracts and the history, 283 public OpenAI repositories, 377 Google Research and 472 DeepMind repositories, 9,075 recent formal-paper manifests and 121 Anthropic repositories, plus the targeted public searches described there. It is a bounded survey. Reaching a paper in a bibliography, a Lean solution file or a package manifest says nothing by itself about the exact SI statement or its assumptions. The smallest promotion test for each candidate is in its queue row.

## HUNCHES & UNEXPLORED BRIDGES

- **[conjecture | unchecked | class]** Condition the next dual on a moving first quartet and charge all remaining integer orbits simultaneously against the linked ten, six and signed rows. The derivative in a translated Poisson parameter could constrain coherent movement. A test at one fixed fit gives no such restriction.
- **[conjecture | unchecked | class]** Try the exponent zero-count argument below on a finite signed family with a provable bound on sign changes after equal bases merge. In the arithmetic setting the missing data are ordered real bases and uniform tail control. Retain this only if the sign pattern is certified.
- **Priority for the next intake.** P0 pairs the OpenAI 379 geometric price and convex patch with the integral two-error guard, 003.01 with its precise Dirichlet range, Google G01–04 with the all-field pole and abelian local factors, and adjacent AD01–04 with the actual SI conventions. G05 tests quadratic class-group moments separately. P1 includes 107/130, prime-argument polynomial differences (182), class and height tools, Google zero weights, and Anthropic FLT and zeta23. AD04 is Anthropic-adjacent. Its Dirichlet scope is narrower than SI's all-field statement.

## FAILED / REFUTED / NEGATIVE REGISTER

**Raw bundle failure [counterexample | independent_audit | instance].** In an isolated copy with the real compressed cover, `sha256sum --check SHA256SUMS` exits 1, **62 pass and 22 fail** (21 Python files and `bnb_gmp.c`). The stock manifest SHA-256 is `0ca4b9c080fdb2d43cf1c9fdf7b236f724ef7fbc2c51981aca02804b3845f668`. For `audit_bnb_parity.py` it lists `f2367f67e7ea32fa74f0e4d3445546fec91bcde82e5f5a5bfa8060eb382f9e74`, while the pinned file hashes to `3670e86e426572bd7e7a2d153a3ebe5efceda56f8030f9666b5d12b9fd0b35e2`. This contradicts the [documented raw-check behavior](https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/crosscheck/README.md#L60-L65). The [Stage 1 check](https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/crosscheck/q9_audit_bundle/run_fast_adversarial_audit.py#L114-L128) would fail on that copy. The direct structure replay above is a separate invocation.

**Frozen source identity [theorem | independent_audit | finite_test].** The original manifest `SHA256SUMS.v1.0` hashes to `c0cd4cbfd4808cc601f33c6cbd073fa95acb0ff978f2d449b32331df4444f07f`. Comparing in memory after removing just the two license lines on those 22 files matches all **84/84** original entries, including the cover unchanged. The half-order source also matches its frozen hash under this operation. [The checker](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L135-L170) requires all pinned Git bytes, the full set of actual and listed mismatches under digest `76906679f89627ff47dffaa087f965c5f1c6f69c09fc06a3f78108929656d7b2`, and all frozen identities. It reports `stock_manifest_pass=false`. A different discrepancy fails verification. No upstream source was repaired. This refutes a packaging assertion only.

**Proposed errata row for the curator.** Tracked edits are excluded, so the row is supplied here and in the card. The preflight reminder is expected.

| Source Commit | Claim / Formula | Verdict | Verified Replacement / Required Guard | Audited In |
|---|---|---|---|---|
| `astra63_symq_manifest` | The repository q=9 manifest passes with the cover at `d891d0d7` | REFUTED, packaging only | 22 raw failures. All 84 frozen identities match after the documented header transformation. Require both checks separately. | Wave 20 Symmetric q-Stability intake, checker lines 135–170 |

**Mathematical guards.** `carbon_symq_oai` already records why the Boolean estimate does not directly apply to cyclic prime-power groups and why field-level tensor operations cannot supply a dyadic congruence. In particular a primitive projector $I-E_p$ has negative off-diagonal entries. The nonnegative product noise argument cannot be invoked on this basis. The SC-04 proper-power and C1 near-constant controls below also delimit the respective shortcuts. No new anchor-level refutation.

## DO-NOT-REDO & KILL CRITERIA

- If only the visible Lean tree or third-party logs are available, stop at source or receipt evidence. If any type, actual input hash, endpoint or axiom check fails, reject that composition. Preserve the raw mismatch when comparing the frozen bundle.
- If an arithmetic family lacks independent signs, require an explicit replacement for each norm and tensor step. If a dual prices only a fixed spectral fit or omits a tail or a symmetry orbit, discard the exclusion.
- If a proposed ERH bridge does not give an entire pole-cancelled function with its actual value at 1, reject it. If a comparison changes the label across embeddings, loses denominator cost or spends the two-error margin, stop at the ordinary field result.
- The next decisive SI test is a certified feasible cover for the moving first quartet and its **joint** remaining integer budget. The next external dispatch is batch A in the queue. No extra jobs have been launched.

## Half order on the cube — what transfers

All source paths in this section are relative to `browse/` at `d891d0d792fccc54fb9d4cd7a61ac6756678141d`. Let $X$ be uniform on $\{-1,1\}^N$, $T_\rho$ independently keep or flip each sign with probabilities $(1\pm\rho)/2$, $r=|\rho|$, and
$$
 D(t)=\sqrt{1+\sqrt{1-t^2}},\qquad \Delta_\rho(f)=\mathbb E D(T_\rho f)-D(r).
$$
For $|f|\le1$, $r\le1$ and $g=(1+f)/2$, the averaged term is $\mathbb E[\sqrt{T_\rho g}+\sqrt{1-T_\rho g}]$. Thus for binary Tsallis entropy $H_{1/2}(p)=2(\sqrt p+\sqrt{1-p}-1)$ the entropy gap is **twice** $\Delta$, relative to a signed coordinate when $N\ge1$. This convention takes no log. See `YuHalf/Spec.lean:57–98`, `YuHalf/SpecSanity.lean:24–48,100–153`.

### LOAD-BEARING PROVED

**A direct quantitative quarter theorem** `[theorem | unchecked | class]` **PROVED-FULL, paper derivation here.** For every finite $N\ge0$, every real $f$ with $\mathbb Ef=0$ and $|f|\le1$ pointwise, and $0\le r\le1/4$, put $b_i=\mathbb E[fX_i]$, $W=\sum_i b_i^2$. Then
$$
 \boxed{\Delta_\rho(f)\ge r^2(1-W)/200.}
 \qquad
 N\ge1\ \Longrightarrow\quad
 \Delta_\rho(f)\ge \frac{r^2}{1600}\min_{i,\epsilon=\pm1}\mathbb E|f-\epsilon X_i|.
$$
The quantitative bound is our extraction. It bypasses the small-noise certificate by keeping the sign of the cubic cross term. Source ingredients are the Walsh decomposition, fourth-moment contraction, parity and quadratic minorant in `QStab/Fourier/Basic.lean:245–321`, `QStab/Fourier/Hypercontractive.lean:42–80,197–239`, `QStab/Stage1/FourierFacts.lean:594–625,986–1002`, `QStab/Analysis/DFun.lean:309–314,391–395`.

*Proof.* Reflect $X$ to replace $\rho$ by $r$ and dispose of $r=0$ by balance. Products $X_S$ form an orthonormal basis by independence and counting, with $T_r X_S=r^{|S|}X_S$. Write $f=L+v$, $L=\sum b_i X_i$, $v=\sum_{k\ge2}f_k$ by degree, $\delta=1-W$. Both $\|v\|_2^2$ and $\|fL-1\|_2^2$ are at most $\delta$ by $|f|\le1$ and $\mathbb E fL=W$. Put $A=L^2-W$, $B=\mathbb E A^2$ and $M=P_3 L^3$ (degree-three part). With $e_j$ the elementary symmetric sums in $b_i^2$, direct expansion gives $B=4e_2$ and $\|M\|_2^2=36e_3\le3WB$. Orthogonality gives
$$
 B=\langle fL-1,A\rangle-\langle v,M\rangle,
 \qquad \sqrt B\le(1+\sqrt{3W})\sqrt\delta\le(11/4)\sqrt\delta.
$$
For $h=T_r v/r$, **only level three survives** in $\langle L^3,h\rangle=r^2\langle M,v\rangle\le r^2(\sqrt{\delta B}-B)$.

Two norm estimates suffice. First, $\|T_{1/\sqrt3}u\|_4\le\|u\|_2$ follows by induction on signs. Split $u=u_0+X_Nu_1$, apply noise on the other signs to obtain $a,b$, and average $(a+X_N b/\sqrt3)^4$ to get $a^4+2a^2b^2+b^4/9$. Cauchy–Schwarz and induction give the claim. Since $h=T_{1/\sqrt3}(\sum_{k\ge2}(\sqrt3 r)^kf_k/r)$ and $\sqrt3r\le1$, this gives $\|h\|_4\le3r\sqrt\delta$. Second, multiplication by $L$ sends level $k$ to $k\pm1$. For the raising part square $\sum_{i\in S}b_i\widehat f_k(S\setminus\{i\})$ on each $(k+1)$-set, apply Cauchy–Schwarz against the all-ones vector, then sum. The squared norm costs at most $(k+1)W\|f_k\|_2^2$. The lowering map is the adjoint of raising from $k-1$, so costs at most $kW\|f_k\|_2^2$. Triangle and Cauchy–Schwarz across levels give
$$
 \|Lh\|_2^2\le UWr^2\delta,\qquad U=\sum_{k\ge2}(2k+1)r^{2k-4}
 =\frac5{1-r^2}+\frac{2r^2}{(1-r^2)^2}\le\frac{1232}{225}<\frac{11}2.
$$
Expand the fourth moment, subtract at least $W^2$ since $\mathbb E(L+h)^2\ge W$, and bound $|\mathbb E Lh^3|\le\|Lh\|_2\|h\|_4^2$. Since $1-4r^2\ge0$, $\sqrt U\le12/5$ and $\sqrt{W\delta}\le1/2$,
$$
\begin{aligned}
 \operatorname{Var}((L+h)^2)
 &\le (1-4r^2)B+4r^2\sqrt{\delta B}+6UWr^2\delta+36\sqrt{UW}r^3\delta^{3/2}+81r^4\delta^2\\
 &\le \delta\left(121/16+(55/4)r^2+(216/5)r^3+81r^4\right)
 \le(12049/1280)\delta\le (19/2)\delta .
\end{aligned}
$$
For $u=T_rf$, $\mu=\mathbb E u^2\le r^2 W+r^4\delta\le1/16$. Write $\omega(t)=D(\sqrt t)$, $a=\sqrt{1-\mu}$, $b=\sqrt{1-t}$, $A_0=\sqrt{1+a}$, $B_0=\sqrt{1+b}$. For $0\le t\le1$, rationalizing twice gives the exact tangent error
$$
 \omega(\mu)+\omega'(\mu)(t-\mu)-\omega(t)
 =(t-\mu)^2\left(\frac1{2a(a+b)^2(A_0+B_0)}+\frac1{4a A_0(a+b)(A_0+B_0)^2}\right).
$$
The bracket is at most $1876953125/7142933952<27/100$ using $a\ge121/125$, $A_0\ge7/5$, $b\ge0$, $B_0\ge1$. Also $-\omega'\ge1/(4\sqrt2)$ up to $r^2$. Average at $t=u^2$ to get
$$
 \Delta_\rho(f)\ge \frac{r^2-\mu}{4\sqrt2}-\frac{27}{100}\operatorname{Var}(u^2)
 \ge r^2\delta\left(\frac{15/16}{566/100}-\frac{27}{100}\frac{19}{32}\right)
 =\frac{4821}{905600}r^2\delta.
$$
Keeping the polynomial variance bound gives coefficient at least $8983259/81504000>1/10$ for $r\le1/6$. Finally for $N\ge1$ put $a_*=\max_i|b_i|$. The displayed distance equals $1-a_*$. If $W<7/8$ it is at most $8\delta$. Otherwise $B=2(W^2-\sum b_i^4)\ge2W(W-a_*^2)$ gives $1-a_*\le1-a_*^2\le(1+121/(32W))\delta\le8\delta$. Thus $\Delta_\rho=0$ for $0<r\le1/4$ forces a signed coordinate, which indeed gives equality. For $N=0$ only $f=0$ is balanced and this gives a positive gap for $r>0$. $\square$

**Dimension-free reduction** `[implication | independent_audit | class]`. Three elementary steps isolate what a scalar certificate must supply.

* For $N\ge1$, the balanced cube slice in $[-1,1]^{2^N}$ is the convex hull of its balanced sign vectors. A lone fractional entry is impossible by parity. Move two fractional entries in opposite directions until one saturates at each endpoint, and recurse. Strict concavity of $D$ on $[-1,1]$ and injectivity of $T_\rho$ for $r>0$ make a nontrivial split strict. Hence a lower bound for balanced signs gives the same lower bound for bounded inputs, and for $r>0$ minimizers must be signs. This argument lifts the constant benchmark, without automatically lifting extra terms depending on $f$. See `QStab/Stage1/Hull.lean:66–76,164–181,218–248,282–303`, `QStab/Fourier/Basic.lean:361–376`.
* For a sign function and $0<r<1$, sort each coordinate pair by replacing its half-difference $D_i f$ by $|D_i f|$. The noised pair keeps the same center and increases the absolute displacement from $r|T_rD_i f|$ to $rT_r|D_i f|$. Concave costs decrease. Strict concavity makes equality require a common weak sign of $D_i f$ by strict kernel positivity. Sorting preserves earlier monotonicities by min/max, so on equality the whole sort is a single coordinate reflection mask. See `QStab/Stage1/Compression.lean:176–228,395–450,524–553,576–634`.
* For a monotone sign function of mean $m$ with at least four active coordinates, choose the smallest positive singleton coefficient $x$. Both sections have fewer active coordinates and means $m\pm x$. If $Z$ sums four active signs, $4x\le\mathbb E[fZ]\le tm+\mathbb E|Z-t|$ for all real $t$. At $t=0,\pm2,\pm4$ the absolute moments are $3/2,9/4,4$. Thus $0<x\le b(m)=\min(3/8,9/16-|m|/2,1-|m|)$. This uses exact four-sign frequencies, and the minimum is the best such shifted bound because the objective is piecewise linear. See `QStab/Stage2/Coordinate.lean:110–132,151–180,233–308`.

**Exact checks** `[theorem | independent_audit | finite_test]` **EXACT-COMPUTED.** Remote Python `-B`, integer ratios extracted from the pinned declarations below. For each old cell $[R_0,R_1]$ with linked noise interval $[d_0,d_1]$ we checked ordering, $0<\alpha<1$, $\Lambda,\mu>0$, $4d_0(1-d_0)\le(R_0^2-1)^2$, $(R_1^2-1)^2\le4d_1(1-d_1)$ and $q=1-\max(\alpha,1-\alpha)/\Lambda>0$, $q^2>((R_1^2-1)/(327/500))^2\mu/\Lambda$. For the high bands checked $1/2<\alpha<1$, $0<\mu<\Lambda$. Exact endpoint and adjacency checks passed for all 10 old cells, 98 continuation cells and 19 high bands. Deleting each interval in turn broke coverage in **127/127** controls. Enumerating bit masks and requiring each edge to be increasing retained 20 of 256 three-bit and 168 of 65,536 four-bit tables. All 168 satisfy $\sum_i b_i\le4b(m)$, with $\min_i b_i=b(m)>0$ on ten. **5/5** rational controls failed their intended sufficient tests, namely replacing the lower bound on $a$ by $969/1000$, the upper bounds on $U$ and the variance polynomial by $5.47$ and $9.4$, the rounded final coefficient by $1/180$, or the tail fraction below by $1/80$ in the weighted Cauchy–Schwarz test. These are arithmetic and coverage controls only. These extra lane checks are separate from the 56 controls. The high-band Arb replay is reported above. No Lean mutation was performed.

### CONDITIONAL / PARTIAL / NUMERIC

**What the source declares** `[theorem | unchecked | class]`. `YuHalf/Headline.lean:35–68` exports nine results against `YuHalf/Spec.lean:105–160`. For all $N\in\mathbb N$, real $f$ of mean zero, either Boolean ($\pm1$) or bounded ($[-1,1]$), $\Delta_\rho(f)\ge0$ for $r\le1$. For **$0<r<1$**, equality holds iff $f=\pm X_i$ for some coordinate. Four high-range statements specialize this to $9/10\le r\le1$ with equality classification only below 1. At $r=1$, equality for balanced bounded inputs is exactly Booleanity. At zero every balanced input attains equality. The definitions prove these endpoints directly by identity, reflection and averaging. For $N=0$ the only balanced input has gap $\sqrt2-D(r)$, and no balanced Boolean input exists. The full range has no quantitative distance bound in these headline types.

**Actual dependency path.** `YuHalf/Bridge/Endpoint.lean:29–64,94–135,150–226` identifies the two specifications, reflects negative correlations, handles $N=0$ separately, and splits at $9/10$. The lower branch uses `QStab.halfOrderOld_both` up to $R_{\rm old}=\sqrt{1-((11139/10000)^2-1)^2}>9/10$. `QStab/Stage2/Assembly.lean:33–58` takes the quarter theorem through $1/4$, continuation through $27/50$, then the induction valid from $13/25$ to $R_{\rm old}$. The induction supplies the upper endpoint for continuation. The $D(r)=109/100,108/100,1077/1000$ targets (last radius $\sqrt{974422714959}/10^6$) in `QStab/Spec.lean:90–165` are Prop definitions. The visible `QStab/Stage3/PairExpr.lean:8–25,52–100` parameterizes pair expressions. No Stage 3 radius theorem is needed for the bridge.

**How the source gets the lower branch** `[implication | unchecked | class]`. These are source proof paths. Acceptance of all scalar certificates is still external to this audit.

1. **Quarter, $0<r\le1/4$.** Compress, set $a=\max b_i$ for the monotone result, and distinguish $a=1$, $9/10<a<1$, $a\le9/10$. The first case identifies a coordinate. Near it, $W\le a^2+\sqrt{3(1-a)^3}$ gives $1-W\ge1.352(1-a)$. The source bounds $\operatorname{Var}((T_rf)^2)\le r^4(1-a)(4+18(1-a)+8r^2)\le(63/160)r^2(1-a)$. The tangent calculation above then yields coefficient $532617/4528000$ on $r^2(1-a)$ for the compressed input. See `QStab/Stage1/Assembly.lean:78–124`, `QStab/Stage1/NearDictator.lean:37–124`.

   The bulk uses $\phi=1-D/\sqrt2$ between $P=t^2/8+5t^4/128+21t^6/1024$ and $P+\tau_3t^6$ on $[-1,1]$, $\tau_3=1-1/\sqrt2-P(1)$ bounded above by substituting $7071067/10^7$ for $1/\sqrt2$. It factors out $r^2$ and bounds only adverse moment terms at $1/4$. For $k=2,3$ hypercontractivity gives $\|T_r h\|_{2k}\le(\sqrt{2k-1}\,r)^j\|h\|_2$ if degrees below $j$ vanish and $(2k-1)r^2\le1$. Parity improves the single-remainder term to order $r^3$ before multiplying by the linear factors. The two linear moment bounds are $3W^2-2a^4$ and $15W^3-30Wa^4+16a^6$. See `QStab/Analysis/DFun.lean:264–301`, `QStab/Fourier/Hypercontractive.lean:42–108,197–297`, `QStab/Stage1/FourierFacts.lean:819–834,986–1002,1045–1052,1105–1112`.

   Clip $(a,W)$ further by $a^2\le W\le1-a+a^2$ and $(1435/10000)W(W-a^2)\le1-W$. For $0< W$ and $\beta=a^2/W\le1/3$, a degree-ten Hermite majorant of $|z|$ with squared contacts at $3/4,2,3$ in $|z|$ bounds $\sqrt W$ by a cubic $K_\beta(t)/4042912500$ at $t=\sum b_i^4/W^2\in[0,\beta]$. The exact polynomial and residual $G_{\rm bulk}$ are in `QStab/Basic/Defs.lean:105–167`. The bound is $\Delta\ge\sqrt2\,r^2G_{\rm bulk}$. A rational bisection tree closes leaves by emptiness, positive lower bound, or cubic exclusion using 64 Bernstein subdivisions and an explicitly checked integer threshold. See `QStab/Stage1/LowInfluence.lean:39–75`, `QStab/Stage1/Bulk.lean:58–85,173–188`, `QStab/Cert/BulkCheck.lean:200–235`, `QStab/Cert/BulkData.lean:55–56`, `QStab/Cert/BulkCert.lean:453–460,559–565,604–615`.

2. **Old induction, $13/25\le r\le R_{\rm old}$.** The ten cells cover the auxiliary $R=D(r)$ range with breakpoints $(11139,11270,11550,12000,12600,13050,13330,13500,13560,13610,13635)/10^4$. Put $d=(1-r)/2$, $p=(1+T_r f)/2$, $h=2\sqrt{p(1-p)}$, $\ell=327/500$, $\lambda(h)=\ell-6h/25+113h^2/1000$. Split the symmetric cost into
$$
 G(p)=(D(2p-1)-1)\left(1+\frac{2p-1}{1+h\lambda(h)}\right),
 \quad G(p)+G(1-p)=2(D(2p-1)-1).
$$
   For monotone Boolean $f$ of **arbitrary mean** $m$, prove $\mathbb E G(p)/(R-1)\ge B(m)=(1-m^2)\widehat P(m)$, strictly outside constants and dictators. Each cell supplies its own degree-12 $\widehat P$, constant term one, remaining coefficients scaled by $10^{-9}$. Apply also to $-f(-X)$ and add at balance. See `QStab/Stage2/Defs.lean:36–58,94–251`, `QStab/Stage2/Induction.lean:516–528`, `QStab/Stage2/Theorem91.lean:41–48,160–199,224–232`.

   For the ordered noised section probabilities $p_0<p_1$ (strict by activity, monotonicity and positive noise weights), let $z=p_1-p_0$, $G_j=G(p_j)$, $P=\alpha G_1+(1-\alpha)G_0$, $J=[G(p_0+dz)+G(p_1-dz)-G_0-G_1]/2$, $w=z-(G_1-G_0)/(2\ell)$. The local certificate requires $J>0$ and $J(P+\Lambda J)>4d(1-d)\mu w^2$. Cauchy–Schwarz on the averages and the positive quadratic root give the normalized parent strictly above
$$
 \mathcal R_x(y,t)=\frac{y+t}2+
 \frac{\sqrt{Q^2+4\Lambda\mu(R+1)^2v^2}-Q}{2\Lambda},
 \quad Q=\alpha y+(1-\alpha)t,\quad v=x-(R-1)(y-t)/(2\ell),
$$
   where $y,t$ are the $+$ and $-$ child averages divided by $R-1$. The factor $(R+1)^2$ comes from $4d(1-d)=(R^2-1)^2$. The root monotonicity check in Bucket 1 permits substituting $B(m\pm x)$. To prove $B(m)\le\mathcal R_x(B(m+x),B(m-x))$, form the polynomial quotients $C=(B_+-B_-)/(2x)$ and $A=(2B-B_+-B_-)/(2x^2)$ extended to $x=0$. Check
$$
 A[B+(2\alpha-1)x C+(\Lambda-1)x^2A]\le\mu[(1+R)-(R^2-1)C/\ell]^2.
$$
   The bracket on the right is concave in $R^2$ and positive by endpoint sign tests. This removes one variable. Five trapezoids cover both signs of $m$ for Bernstein checks, while divided differences and square-root charts remove vanishing factors in the pair test. Two charts use $[0,1]\times[0,13/16]$ and the crossing chart uses $[0,19/32]^2$, each crossed with its $d$ interval. Seven representative truth sets suffice for strict base checks after reduction to three signs. See `QStab/Stage2/Conditions.lean:191–245,259–316,339–343,497–506,595–604`, `QStab/Stage2/Induction.lean:42–50,116–127,235–252,333–359,459–465`, `QStab/Stage2/PairReduction.lean:68–88,477–491,584–590,677–686`, `QStab/Cert/ClosureCells.lean:208–232`, `QStab/Cert/Pair/Assembly.lean:22–28,101–122`, `QStab/Cert/Base.lean:36–45`.

3. **Backward continuation, $1/4\le r\le27/50$.** Here $\varphi=-D'$ differs from the bulk $\phi$. Put $u=T_rf$, $F(x)=\int_0^x\sqrt{\varphi'(t)}\,dt$, $g=F(u)$, $M=F(r)^2$, $K=r\varphi(r)$, $\mathcal E=\sum_i\mathbb E[D_i u\,D_i(\varphi\circ u)]$. The Walsh number operator gives $r\Delta'=K-\mathcal E$. A negative value below the known nonnegative upper endpoint forces a zero with $\mathcal E\le K$. The proof needs rigidity **at that crossing**, without global monotonicity of $\Delta$. See `QStab/Stage2/Cont/Flow.lean:34–55,105–117,147–157,211–221`, `QStab/Stage2/Cont/Theorem.lean:64–90`.

   With $p_*=K'/M'-1$, $\Phi=K-M$, $H=\operatorname{Var}g-W_1(g)$ and $l=\max_i\widehat g_i^2$, the edge tangent $v+\max(0,\Phi+p_*(v-M))$ at $v=(D_i g)^2$ lower-bounds the edge energy. Summation gives $\operatorname{Var}g+H+\max(0,\Phi+p_*(l-M))\le K$. The crossing conditions force tail mass $\Pr(|u|\ge23/25)\le3/250$. The split Cauchy–Schwarz bound with $\beta=2/5$ charges weights $1+\beta=7/5$ on the body and $(1+1/\beta)(3/250)=21/500$ on the tail. Equivalently for the mean estimate, the mean reciprocal is at most $347/350$. Put $V=\mathbb E(g^2-M)^2$. The scalar tests give $|\mathbb Eg|\le(11/25)\sqrt V$ and $\operatorname{Var}g-M\ge V/5$, strict unless $|u|=r$ everywhere. With $q=M-\Phi>0$, $a=2\sqrt3+(22/25)\sqrt{5\Phi/q}$, $C=(a+\sqrt{a^2+4})/2$, the absorption test is $t_1+t_2=5p_*/[(1+p_*)q]+p_*C^2/(1-p_*)<2$. In the strict case the spread $2(W_1(g)^2-\sum\widehat g_i^4)$ and that test imply
$$
 p_*(W_1(g)-l)\le(1+p_*)V/5+(1-p_*)H,
$$
   contradicting the tangent bound. Otherwise Parseval forces only level one and Booleanity forces a coordinate. See `QStab/Stage2/Cont/Defs.lean:44–129,134–190,301–352`, `QStab/Stage2/Cont/Edge.lean:370–378,404–433`, `QStab/Stage2/Cont/Calculus.lean:213–224`, `QStab/Stage2/Cont/Central.lean:91–95,139–162,194–224,269–274,300–306,522–528,671–686`, `QStab/Stage2/Cont/Cube.lean:335–363`.

   The proof trades the singular endpoint for $s=((1-x)/2)^{1/4}$ and a regular integral. Midpoint and trapezoid bounds on **increments** at mesh $1/4096$ with scale $2^{64}$ feed a depth-24 checker. The 98 intervals use $1/4+29j/25600$, stepping $j$ by $1,2,4$ up to $10,116,256$. Curvature near contact, signed bounds away from contact and separate tails replace direct subtraction at a double zero. See `QStab/Stage2/Cont/Scalar.lean:579–585`, `QStab/Stage2/Cont/CertDefs.lean:30–89`, `QStab/Stage2/Cont/Cert/Iv.lean:35–39,311–358`, `QStab/Stage2/Cont/Cert/Checker.lean:349–382`, `QStab/Stage2/Cont/Cert/Assembly.lean:51–78`.

**How the high branch closes** `[implication | unchecked | class]`. For $9/10\le r<1$, $0<d=(1-r)/2\le1/20$. Here the split, normalization and strictness mechanism all change.

1. **Retain two channels.** Set $b(p)=2(\sqrt p+\sqrt{1-p}-1)$, $s=b(d)$, $(L,U,V)=(672,-174,197)/1000$, $G(p)=b(p)[1+(2p-1)/(1+b(p)(L+Ub(p)+Vb(p)^2))]$. With $p=(1+T_rf)/2$, $y=\mathbb E G(p)/s$ and $z=\mathbb E G(1-p)/s$, the exact identity is
$$
 \Delta_\rho(f)=\frac{s}{2}\left(\frac{y+z}{2}-1\right)
 =\frac{s}{2}(\sqrt{yz}-1)+\frac{s}{4}(\sqrt y-\sqrt z)^2 .
$$
   The second expression exposes separate geometric-mean and imbalance contributions. The invariant is $\sqrt{yz}\ge S(c)$ for **all monotone sign inputs**, $c=(1+\mathbb Ef)/2$. Duality $f^*(X)=-f(-X)$ swaps $y,z$ and preserves active count, so only $0<c\le1/2$ needs induction. Balance gives $S(1/2)=1$. Source equality implies a constant or dictator before imposing balance, then the reflection and hull arguments recover all signed coordinates. See `YuHalf/Kernel/Defs.lean:33–35,62–75,180–194`, `YuHalf/Duality/CSReduction.lean:40–48,81–109,131–167`, `YuHalf/Induction/Main.lean:79–137,159–209`.

2. **Check 0 and Check 2, pointwise inequality.** The 19 bands have $10^5d$ endpoints $0,1,5,15,30,60,120,220,350,500,900,1400,2000,2600,3200,3700,4200,4600,4850,5000$. The exact $(\alpha,\mu,\Lambda)$ triples are in `YuHalf/Cert/KernelEval.lean:58–78`, from $(.808,.8061,.815)$ to $(.68,.9722,.985)$. Use the old induction’s $J,P$ definitions with the **new** $G$, and $w=(p_1-p_0)-(G_1-G_0)/(4L)$. For every $0\le p_0\le p_1\le1$ the target is $J\ge0$, $J(P+\Lambda J)\ge\mu s^2w^2$. Equality on the diagonal is allowed. The shift $p-G(p)/(4L)$ is increasing. To avoid cancellation, use $G(t^2)=4Lt^2-t^3\psi(t)$, $G(1-t^2)=t\widetilde G(t)$ for $0\le t\le3/4$, and extract $2d(1-d)(p_1-p_0)^2$ exactly from the square-root second difference. The normalized ratios $4d(1-d)/s^2$ and $d/s^2$ extend to $1,1/4$ at zero. See `YuHalf/Kernel/Defs.lean:77–134,321–327,659–667`, `YuHalf/Kernel/Check0.lean:229–239,388–396,454–467,655–662,912–943`, `YuHalf/Check2/Regions123.lean:30–37`.

   The ordered split in `YuHalf/Check2/Theorem51.lean:381–417` first handles $p_1\le1/256$, then $p_0\ge63/64$ by a polar chart. For $p_1\ge255/256$, use the mixed corner if $p_0\le1/2$ or the upper strip otherwise. The mixed corner uses centered derivatives in $(\sqrt{p_0},\sqrt{1-p_1},d)$ for $d_{\rm lo}\ge1/200$, and quadratic bounds in square roots for smaller bands, split at $1-p_1=1024d$. The remainder uses five diagonal strips in midpoint and gap with fourth derivatives, and off-diagonal boxes with direct or centered estimates. See `YuHalf/Cert/Check2Eval.lean:119–137,219–235,304–321,358–371,397–412,446–475,520–562,619–652`.

3. **Two supporting lines.** Put $t\in[0,1)$, $u=\sqrt{1-t^2}$,
$$
 c_0=u\sqrt{\mu/\Lambda},\quad
 c_1=\tfrac12-\frac{\alpha(1-t)}{2\Lambda}-\frac{s c_0}{4L},\quad
 c_2=\tfrac12-\frac{(1-\alpha)(1-t)}{2\Lambda}+\frac{s c_0}{4L}.
$$
   The pointwise inequality is a norm bound $P+2\Lambda J\ge\|(P,2s\sqrt{\mu\Lambda}w)\|_2$. Test against $(t,u)$ and average to obtain $y\ge c_1 y_+ + c_2 y_-+c_0 x$, where $x=\mathbb E(p_1-p_0)$ is the singleton coefficient. Test the dual independently at $t_2$ so the child roles swap. When both lines have nonnegative coefficients, Cauchy–Schwarz gives
$$
 \sqrt{yz}\ge \sqrt{c_{11}c_{22}}S(c+x/2)+\sqrt{c_{21}c_{12}}S(c-x/2)+\sqrt{c_{01}c_{02}}x,
 \qquad c_{ij}=c_i(t_j,s).
$$
   The same witnesses must work at both $s$ endpoints. Since $c_1$ decreases and $c_2$ increases in $s$, test positivity at the adverse endpoints. Geometric means of nonnegative affine pairs are concave, so the minimum of the endpoint lower bounds suffices for the entire band. See `YuHalf/Profile/Check1.lean:32–45`, `YuHalf/Duality/CSReduction.lean:175–195,203–251,253–263,400–435,500–562`. This separates selection of the two supporting directions from certification of the whole box.

4. **Check 1 and Check 4, strict closure.** The symmetric $C^{1,1}$ profile uses $Y(c)=\exp(-v^2)$ with $\int_0^v \exp(-t^2)\,dt=\sqrt\pi(1-2c)/2$, $Y'=2\sqrt\pi v$. Put $a_1=1/256$, $a_2=1/4$, $w_i=Y_i-a_iY'_i$, $\gamma=w_2/(w_2-w_1)$, $k=Y'_2+\gamma(Y'_1-Y'_2)$. On the left half use $kc$, then $kc-\gamma[Y_1+Y'_1(c-a_1)-Y(c)]$, then $Y(c)$, switching at $a_1,a_2$. Match value and derivative and reflect. Away from knots, $-S''S/8\le\pi\gamma/4$.

   For $c\le1/512$ both children are linear, so midpoint loss vanishes. Otherwise for $0<x\le S(c)/500$ the loss is at most $K_{\rm eff}x^2/S(c)$, with the checker testing $K_{\rm sup}<.79186$ and $K_{\rm eff}=K_{\rm sup}/(1-k/1000)\le.79715422$. For both cases use the same direction twice. Its certified gain over the midpoint is at least $\sqrt{\mu/\Lambda}\,xu-(1+\kappa)S(c)u^2/(4\Lambda)$. Optimize at $u=2\sqrt{\Lambda\mu}\,x/[(1+\kappa)S(c)]$, capped at $1/200$ on the linear segment. The band test requires $\mu/(1+\kappa)>K_{\rm eff}$. See `YuHalf/Profile/IsoProfile.lean:41–56,90–94,159–163,213–248,482–497,679–724`, `YuHalf/Profile/Check1.lean:157–159,403–419,689–694,774–829,832–866`, `YuHalf/Cert/Check1Eval.lean:43–91`.

   The compact remainder $1/512\le c\le1/2$, $S(c)/500\le x\le b(2c-1)$ uses 11 strips under the successive lines $2c,c+1/16,3/8$. Map $x$ affinely from a strip-wide lower bound to the cap by $\theta\in[0,1]$. A leaf stores two dyadic $u_j$ with denominator $2^{32}$. Concavity in $\theta$ and $s$ leaves four endpoint combinations, then a quadratic Taylor lower bound handles the $c$ interval, including a possible interior vertex and knot crossings. See `YuHalf/Cert/Check4Eval.lean:26–81,114–164,197–242`, `YuHalf/Duality/Check4Helpers.lean:379–390,650–661,1126–1137,1437–1448,1617–1634`, `YuHalf/Duality/Check4.lean:88–125,129–145,220–234`. Strictness at this step needs only weak child bounds.

5. **Check 3, base.** Reduce inactive coordinates by projection and pad to three bits. The source checks two constants, three coordinates and 15 strict cases across 64 $d$ intervals. Hamming-distance counts factor out $d$ before evaluating the ratio to $s$. The target margin $2221670/10^8$ concerns $\sqrt{yz}-S(c)$ for those 15 masks only. The additional four-bit tally is distinct from the general four-coordinate lemma actually invoked by `Induction/Main`. See `YuHalf/Cert/Check3Eval.lean:87–159,169–203`, `YuHalf/Induction/Check3.lean:105–134,768–818,872–885`, `YuHalf/Induction/Main.lean:87–98`.

**Certificate and trust boundary.** The older pair checker uses balls at scale $2^{64}$ with offset $2^{128}$ and derivative enclosures. YuHalf uses scale $2^{96}$, offset $2^{192}$, charges saturating subtraction to the radius and checks Newton estimates by residual or bracketing. Invalid balls carry no information. Jets enclose derivatives divided by factorials. The Gaussian profile has 2,745 Taylor cells and separate inverse-error-function bracketing. Fast evaluation has an explicit equality bridge. See `QStab/Cert/Pair/Ball.lean:13–30`, `QStab/Cert/Pair/LeafSound.lean:222–232,365–375`, `YuHalf/Cert/Ball96.lean:11–20,37–50`, `YuHalf/Cert/Ball96Sound.lean:45,1208–1213`, `YuHalf/Cert/JetSound.lean:32–37,188–197`, `YuHalf/Cert/ProfileEval.lean:202–231`, `YuHalf/Cert/YTable.lean:8–13`, `YuHalf/Profile/YTableSound.lean:357–363,442–465,994–1000`, `YuHalf/Cert/Check4Fast.lean:1245–1255`.

`YuHalf/Cert/CertContracts.lean:13–30` reports 423,275 Check 2 leaves in 299 shards and 122,306 Check 4 leaves in 153 shards. `YuHalf/Cert/Check2All.lean:5–24,31–40` and `YuHalf/Cert/Check4All.lean:5–24,31–40` import generated band modules. `browse/README.md:3–8,40–45` lists 534 omitted YuHalf data files. The source for `YuHalf/Gate.lean:66–79,114–129,180–191,235–297,428–441` follows types, values and recursor rules, allows only `propext`, `Quot.sound`, `Classical.choice` as axioms, rejects native dependencies, missing constants and unsafe or externally implemented project declarations, and treats ordinary partial/opaque findings as warnings. `YuHalf/GateCheck.lean:27–61` requests the nine headline cones, project modules in the import closure, axiom cross-check and prints. **Promotion requires** the missing data, exact full build inputs, and successful replay of the relevant proofs and trust checks on that binding. Gate source and comments are evidence of design. No kernel-verification result is asserted here.

### HUNCHES & UNEXPLORED BRIDGES

None. The signed cubic cross term above has a proof. Its arithmetic analogue would require a concrete orthogonal grading, multiplication rule and norm bounds.

### FAILED / REFUTED / NEGATIVE REGISTER

No new SI refutation. Source guards `[counterexample | independent_audit | instance]` follow by direct substitution. The constant $1$ drops balance and has gap $1-D(r)<0$ for $r<1$. At $r=9/10$, $(10/9)X_1$ drops boundedness and gives the same failure. Two-bit parity gives $D(r^2)-D(r)$, positive inside and zero at both ends. The old polynomial cannot be folded to a half interval by evenness, since $\widehat P_0(1)-\widehat P_0(-1)=1236553378/10^9$. See `YuHalf/SpecSanity.lean:278–295,321–348,442–454` and `QStab/Cert/Closure.lean:132–136`.

### DO-NOT-REDO & KILL CRITERIA

* If an application lacks sign independence or an exact replacement for the level products, stop before importing the four-coordinate cap or signed cubic estimate.
* If either dual line has a negative weight, or different witnesses are used at opposite endpoints without a uniform argument, stop the endpoint reduction. If $d=0$, use the separate endpoint theorem.
* If a proposed transfer uses only equality classification, stop before claiming quantitative closeness. The explicit distance bound above covers $r\le1/4$. No unbounded family of arithmetic objects has been identified with these cube hypotheses. Gate C remains **0/6**.

## YuQ9 — how an arbitrary cube dimension becomes a finite inequality certificate

All Lean paths here are relative to `browse/YuQ9/` at `d891d0d792fccc54fb9d4cd7a61ac6756678141d`. The suffix `.lean` is retained for direct lookup. Markdown paths are relative to that repository's root. The most portable idea is to **spend strictness only once**. A nonnegative majorization residual on a continuous region suffices if its expected cost, including every approximation error, is strictly below the target. The source makes those two proofs separate obligations.

### LOAD-BEARING PROVED

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** The independent `check_yuq9(repo)` routine matches all 212 visible YuQ9 files to the pinned Git blobs (9,026,155 bytes, 145,593 newline characters). All 29 middle-slab declaration headers match the corresponding rational intervals in `GateCheckBackbone.lean:35–64` in order and join exactly from $2/5$ to $389/500$. There are 528 distinct column-start `import YuQ9.…` module references without a matching visible YuQ9 file by direct path conversion. This is a lexical count, with no attempt to resolve imports through Lean.

**EXACT-COMPUTED [implication | independent_audit | class].** The following finite certificates were independently recomputed with integers and rational bounds. Their consequences assume the analytic reductions below. Each polynomial or interval test applies to its entire stated domain.

* Claim 1 passes the ten low-$\beta$ tests, the separate $29/32$ low-$\beta$ test and both high-$\beta$ endpoint tests. For cap $w$ and coefficient limit $b$, set $D=b^2/w<1$. The first tests bound $[1+((1-D)^{-1/2}/2-1/8)D]^2\,2/\pi<w$ using $\pi>3.14$ and a square-root upper enclosure rounded up at $10^{-12}$. Claim 2's **final combination** at $3/20$ is at most $54703679498162531937/1601536000000000000<34.158<36$ using the source's six caps and rational upper roots $(4/3,8/5,9/5)$. The 64+10 regional derivations of those caps were inspected in source only.
* Claim 3 covers all 16 near-dictator boxes and the terminal box. The checker reconstructs the polynomial from $F_9$, bypassing the source's monomial table. On each of 58 dyadic panels it multiplies by the tensor Bernstein transforms of degrees $(7,4,8)$, checking **20,880 nonnegative coefficients** and all 17 separate scalar expectation signs. The polynomial tested is $8000(\text{majorant}-H_9)/s$ in $(s,((p-q)/s)^2,r)$ as defined under Claim 3. The dyadic splits act on $s$. On $[a/d,b/d]$ the entry from power $m$ to coefficient $i$, scaled by $n!d^n$, is $\sum_{j\le\min(i,m)}\binom mj a^{m-j}(b-a)^j\binom ij n!d^{n-m}/\binom nj$. This follows by substituting the affine parameter and expressing each power $t^j$ in degree $n$ Bernstein form. Positivity extends over the box by the nonnegative partition of unity. For $e\ge0$ the checker upper-bounds $32^{-e}$ by the reciprocal of the degree-29 exponential partial sum at $5eL$, where $L$ is a rational lower bound for $\log2$.
* Claim 5b passes **all ten** entropy intervals, 202 Taylor panels, the ten tiny-end bounds and eight terminal body panels. The minimum certified lower bound for the ten normalized margins exceeds $1.152435$. On a correlation interval $[l,h]$, evaluate the pointwise upper bound at $l$, then the three terms of the margin $c_2(1+r-29r^2/32)+c_3 H(r)/(1-r)-(\nu+255-F_9(r))/(1-r)$ at $h,l,h$ respectively. The first term decreases here. Concavity of $H$ and convexity of $F_9$ give the required monotonicity of the secant slopes to 1, with $\nu\ge0$. For $1\le x\le2$, write $z=(x-1)/(x+1)$ and sum $2\sum_{j=0}^{17}z^{2j+1}/(2j+1)$, adding at most $2z^{37}/(37(1-z^2))$ for the tail. Reciprocal and power-of-two reduction cover positive arguments. The terminal scalar margin follows already from $\log20000>9$ and $20000^{-347/6250}<2/3$, since $347/6250>1/20$ and $(3/2)^{20}<20000$.
* **Eight of eight in-memory mutations rejected.** Removing a slab failed binder matching, lowering the last $w$ cap to $3/5$ failed the cap test, changing $K_4$ to 7 failed the coarse total test, deleting the first near-dictator box failed coverage, changing its integer $c_0$ to $-10^6$ failed positivity and changing it to zero failed the expectation sign. Substituting zero and $10^7$ for the first entropy cap numerator failed respectively the Taylor upper bound and the normalized margin. These outcomes measure this rational checker only.

**PROVED-FULL [implication | independent_audit | class].** One reusable inference has a short standalone proof. For any probability law and integrable real rows $H_i,R_j$ with $\mathbb EH_i=h_i$, $\mathbb ER_j\le b_j$, take finite real $u_i$ and nonnegative $\lambda_j$. If $J\le\sum_i u_iH_i+\sum_j\lambda_j R_j+\delta$ pointwise and $\mathbb E\delta\le D$, then $\mathbb EJ\le u\cdot h+\lambda\cdot b+D$ by integration. For a parameter in a closed interval, let this last cost minus target be bounded above by $p_0(t)+\sum_m p_m(t)\mu_m(t)$ with $L_m\le\mu_m(t)\le U_m$. In a common Bernstein degree, it suffices at each index $i$ to have
$$
 b_{0i}+\sum_m\max(b_{mi}L_m,b_{mi}U_m)<0 .
$$
Indeed each coefficient expression with the *actual* moments is bounded by the displayed quantity, and the Bernstein weights sum to one. No independence of the moments or polynomial dependence of $\mu_m$ is required. This proves the implication for any number of rows, with no sample-size or ambient-dimension factor. Compare `Base97/BernsteinUr.lean:352–399,887–904` and `Cert/Base97Eval.lean:478–532`. The cost is loss of joint feasibility information when separate moment intervals replace the feasible set.

### CONDITIONAL / PARTIAL / NUMERIC

**[theorem | unchecked | universal] Source declarations and release evidence.** The statements and proof interfaces below were read in the pinned source. “Unchecked” here records the absence of an independent Lean build in this intake. The release reports a compositional verification. Replaying it would require the generated modules, locked toolchain, source and gate checks and matching of the compiled components. The rational subset above supplies no such kernel replay. Individual techniques below are **[implication | unchecked | class]** as source-derived reductions unless explicitly audited above.

#### Exact target, strictness and the exponent reduction

For every $N\ge0$, $x\in\{-1,1\}^N$ uniform, $\mathbb Ef=0$, $|f|\le1$, $|\rho|\le1$, put $r=|\rho|$ and take the product kernel with agree/flip weights $(1\pm\rho)/2$. Write $S_q(t)=((1+t)/2)^q+((1-t)/2)^q$, $H(t)=h_2((1+t)/2)$ with natural logs and $0\log0=0$, and $F_9(t)=256S_9(t)-1=36t^2+126t^4+84t^6+9t^8$. The bounded targets are
$$
 \mathbb EH(T_\rho f)\ge H(r),\quad
 \mathbb ES_q(T_\rho f)-S_q(r)
 \begin{cases}\ge0&1/2\le q\le1,\\ \le0&1\le q\le9.\end{cases}
$$
For $0<r<1$, equality in the entropy inequality or any displayed power inequality with $q\ne1$ is equivalent to $f=\pm x_i$. At $q=1$, $S_1$ is constant. The 13 propositions separately record the $[1,2]$ lift, the polynomial at nine and Boolean subranges. At $N=0$ balance forces zero. At $\rho=0$ every balanced input gives equality, and at $r=1$ the $F_9$ boundary equality is elementary for Boolean inputs. Boundary classifications at nine are outside the headline equality binders. See `Spec.lean:63–106,112–198,213–227`, `HeadlineH0.lean:44–97`, `Headline.lean:43–79`, `REVIEW_GUIDE.md:219–230`.

1. **Exponent as the variable.** For a balanced Boolean non-dictator and $0<r<1$, set $D(q)=\mathbb ES_q(T_rf)-S_q(r)$. All bases are strictly positive. Combining equal bases and deleting zero coefficients gives a sorted real exponential sum with at most two negative positions and hence at most four sign changes. To bound real zeros with multiplicity, take the midpoint $b$ between adjacent exponents at a sign change and differentiate $e^{-bq}D(q)$. Coefficients acquire factors $\lambda-b$ and one sign change disappears. Rolle with multiplicities costs at most one zero. See `Reduction/Descartes.lean:50–75,517–640,790–816`.
2. If $\max|T_rf|\le r$, monotonicity in $|t|$ and strict second-moment loss suffice. Otherwise the two extreme coefficients are positive. $D(0)=D(1)=0$, $D(1/2)>0$ by YuHalf and $D(2)<0$ by Parseval and $W_1<1$. Positivity far left and at $1/2$ forces at least two zeros counting multiplicity before $1/2$, including zero. There is one at 1 and one beyond 2. This exhausts the four, forcing $D'(1)=H(r)-\mathbb EH(T_rf)<0$ and the desired signs through 2. If $D(9)<0$, the last zero lies beyond 9. A weak endpoint has its own implication. The entropy input to Claim 5b is thus independent of the proof at nine. See `Bridge/Defs.lean:194–235,269,304,430,496`, `Reduction/Descartes.lean:735–789,1170–1250,1382–1429`, `HeadlineH0.lean:5–9,44–52`.
3. **Domain reductions.** Reflection handles negative correlation. For $N>0$, a non-Boolean balanced point has at least two fractional coordinates. Splitting them while preserving the sum gives a convex decomposition with fewer fractional coordinates. Strict convexity or concavity survives a nontrivial split for $\rho\ne0$ by injectivity of noise. Boolean coordinate compression increases the $F_9$ objective weakly, and interior equality implies a reflection mask, preserving signed dictatorship. Thus one strict inequality on balanced monotone Boolean non-dictators suffices for H1 and H2. See `Bridge/Defs.lean:144–163`, `Reduction/SortHull.lean:89–121,169–230,296–321,354–400,425–458`. The source uses only the equality-to-reflection direction and the specific endpoints $1/2,2,9$.

#### Exterior — where strictness comes from

Choose a largest first-level coefficient $\beta=\widehat g(i_0)$, $w=W_1(g)=\sum_i\widehat g(i)^2$, $v=w-\beta^2$. Monotonicity gives nonnegative first coefficients. The residual domain is exactly
$$
 D=[3/20,15/16]\times[0,15/16]\times[0,29/32],\qquad 2/5\le\beta^2+v\le29/32.
$$
The logical dispatch is in `Exterior/Assembly.lean:42–120` and `Exterior/Uncond.lean:28–57`. The latter discharges the three finite Fourier inputs to the exterior result, retaining the interior proposition.

**Claim 1, far from dictators.** Disagreement with $\sigma x_i$ is $(1-\sigma\widehat g(i))/2$. Distance at least $1/32$ to every signed dictator gives $\beta\le15/16$. Splitting the optimizing coordinate gives $g=c+x_{i_0}d$, $c^2+d=1$, $d\in\{0,1\}$. Its residual linear part $Y$ satisfies $\mathbb E cY=\mathbb EY^2=v$, so $v\le1-\beta$ and Hölder with $\mathbb EY^4\le3v^2$ gives $v\le\sqrt{3(1-\beta)^3}$. On $[1/2,15/16]$ check the convex cap $\beta^2+\sqrt{3(1-\beta)^3}$ at the ends. On $[0,1/2]$ apply the Stein bound below to normalized first-level coefficients, using $\sqrt w\le\mathbb E|\sum_i\widehat g(i)x_i/\sqrt w|$ when $w>0$. At $\beta\le k/20$, $k=1,\ldots,10$, the respective strict upper bounds for $200w$ are $129,131,133,136,139,143,148,154,161,170$. The common weak cap $29/32$ suffices. See `Exterior/Claim1.lean:41–56,111–156,285,335,457–490`, `Exterior/Claim1Eval.lean:22–64` and `Exterior/BaseBridge.lean:38–53`.

**Claim 2, $0<r\le3/20$.** Write $T_rg=rL+R$ with $L$ the full linear projection, $R=T_r(g-L)$, $e=1-w>0$ and $D_2=r^2-\mathbb E(T_rg)^2\ge r^2(1-r^2)e$. For $m=4,6,8$, the inputs are
$$
 \mathbb EL^m-1\le K_me,\quad
 |\mathbb E L^{m-1}R|\le M_m r^3e,\quad
 \|R\|_m\le(m-1)r^2\sqrt e .
$$
Odd testing skips degree two. Separating the largest coordinate and using orthogonality removes the spurious square-root loss at $e\downarrow0$. Near $\beta=1$ substitute $v=t(1-\beta)$ and cancel $1-\beta$ algebraically before the $8\times8$ interval check. Below $1/2$ use the ten caps. With $K=(6,37,205)$, $M=(8,51,430)$, $A_m=((m-1)!!)^{1/m}$, Hölder and the binomial expansion give $\mathbb E(T_rg)^m-r^m\le c_m(r)D_2$ where
$$
 c_m=\frac{K_mr^{m-2}+mM_mr^m+\sum_{j=2}^m\binom mj A_m^{m-j}(m-1)^j r^{m+j-2}}{1-r^2}.
$$
All terms increase with $r$, so $126c_4+84c_6+9c_8<36$ at $3/20$ is enough. The release uses this weaker threshold in place of the paper's $25.089932$. See `Exterior/Claim2.lean:197,329,373,589–610,794–821`, `Exterior/Claim2Eval.lean:28–34,55–59,141–159,229–289` and `MANUSCRIPT_DEVIATIONS.md:74–77`.

**Claim 3, distance $0<\delta=(1-\widehat g(i_0))/2\le1/32$.** Two disjoint fiber-error indicators have equal mean $\delta$. Their noisy values $p,q$ satisfy $s=p+q\le1$,
$\mathbb Es=2\delta$, $\mathbb E(p^k+q^k)\le2\delta^{k/(1+(k-1)r^2)}$ for $k=2,4$ and $\mathbb E(p-q)^2\le2r^2\delta$. The exact gap is the mean of
$$
 H_9=\tfrac12\sum_{\pm}F_9(r(1-s)\pm(p-q))-F_9(r).
$$
Majorize this by $c_0s+c_1(p^2+q^2)+c_3(p^4+q^4)+c_6(p-q)^2+c_R(1-r)s$, dividing the stored integers by 1000. Handle $s=0$ exactly, cancel $s$ elsewhere, use $((p-q)/s)^2\in[0,1]$ and test Bernstein coefficients on the resulting box. Each of 16 intervals in $[3/20,15/16]$ has $c_R=0$. At the right endpoint $R_*$ the upper bound divided by $2\delta$ is
$$
 c_0+c_1\,32^{-(1-R_*^2)/(1+R_*^2)}
 +c_3\,32^{-3(1-R_*^2)/(1+3R_*^2)}+c_6 R_*^2<0.
$$
On $[15/16,1)$ take $(-450,450,0,0,1152)$ and use $1-32^{-x}\ge16x(1-32^{-1/16})$ for $0\le x=1-r\le1/16$. Thus the margin retains a factor $\delta(1-r)$. The assembly may route the equality $\delta=1/32$ through the far branch. See `Exterior/Claim3.lean:185–195,269–285,437–485,647,709–746`, `Exterior/Claim3HC.lean:829`, `Exterior/Claim3Sound.lean:31–33,478–515`, `Exterior/Claim3Eval.lean:292–305,399–417,423–491`.

**Claim 4, $w\le2/5$.** For $u=|T_rg|$, $r\le R\le1$, use $\mathbb Eu^2\le(2R^2+3R^4)/5$ and $\mathbb E(u^2-R^2u)\le2r^2(1-r)/5$, maximizing the cubic also at $2/3$ if inside the interval. Fourth and sixth moment bounds are $(6R^2/5+27R^4/5)^2$ and $(2R^2+15R^4)^3$ with guards $3R^2\le1$ and $5R^2\le1$ respectively. Add half-hinges $\frac12((1+u)/2-\tau)_+$ for $\tau\ge1/2$. Split at every active knot $2\tau-1$, clear denominators, certify the degree-eight pointwise residual, and compare the weighted expected cost with $F_9$ at the left endpoint. See `Exterior/Claim4Scalar.lean:341,398–456,516,596,925,1381–1392` and `Exterior/Claim4ScalarEval.lean:152–175,197–253`.

* $[3/20,1/4]$ uses ten scalar intervals. $[1/4,21/50]$ uses a three-dimensional cover with $\beta\le13/20$, $v\le2/5$, both interior weight flags off, and explicit $w>2/5$ exclusions. Its 34 Fourier cuts use $S_4(c)\ge0$ and $W_1(d)\le\beta(1-\beta)$, including $(7/5)W_1(d)-2S_4(c)\le1729/5120$ on the relevant box. See `Exterior/Claim4Mid.lean:64–100` and `Exterior/MidFourier.lean:11–16,29–103`.
* $[21/50,17/25]$ uses 64 Lorenz intervals with 15 SOS anchors, $[17/25,99/100]$ another 45 pure intervals. The source reports 119 scalar intervals versus 62 in the manuscript, replacing the latter's 21 elliptic anchors here. Middle cover counts are 193 certified plus 64 excluded (`MANUSCRIPT_DEVIATIONS.md:32–35,78–87`).

**Claims 5a and 5b, high correlation.** On $[15/16,99/100]$ away from dictators, route $w\le2/5$ back to Claim 4 and certify the rest with three grids, both interior weight flags on, no Lorenz rows and no $w>2/5$ rejection. The reported 1,717 leaves comprise 1,451 certified, 230 ordinary exclusions and 36 Fourier exclusions in 14 boxes, with 45 cuts. `exclAnyOK` accepts the disjunction of valid ordinary exclusions, so acceptance alone does not authenticate a generator's reason label. See `Exterior/Claim5a.lean:42–72,145–188`, `Exterior/HighRhoFourierCut.lean:497`, `Exterior/HighRhoFourierExcl.lean:48`, `Cert/Base97Eval.lean:567–570`, `Cert/Base97Sound.lean:533` and `MANUSCRIPT_DEVIATIONS.md:88–93`.

On $[99/100,1)$ balance, Boolean values and $w\le29/32$ suffice. For nonnegative $c_2,c_3$, majorize on $0\le u\le1$
$$
 \Phi(u)=c_2(1-u)(1+u-r^2)+c_3 H(u)-(255-F_9(u))\le\nu .
$$
Parseval gives $\mathbb E(1-u)(1+u-r^2)\ge(1-r)(1+r-wr^2)$ for $u=|T_rg|$. The H0 entropy lower bound supplies the other term. Require
$$
 c_2(1+r-29r^2/32)+\frac{c_3 H(r)-\nu-255+F_9(r)}{1-r}>0.
$$
Ten intervals through $9999/10000$ use midpoint Taylor bounds on $[0,1-10^{-8}]$ with curvature cap $\max(0,F_9''(b)-2c_2-c_3/(1-a^2))$ on $[a,b]$ and a separate tiny-end entropy bound. Beyond that, let $\epsilon=1-r$, $c_2=780$, $c_3=650/\log(2/\epsilon)$ and $\nu=c_3\exp(-2(85761/250)/c_3)$. Split at $u=99/100$, optimizing the logarithmic tail to pay $\nu$. The final sufficient scalar margin is $780(35/32)+325-650\cdot20000^{-347/6250}/(2\log20000)-1152>0$. The moving coefficient offsets the endpoint entropy singularity. See `Exterior/Claim5b.lean:49–58,509,584–598,637–724,745–801,871,991–1031` and `Exterior/Claim5bEval.lean:71–120,138–209`.

#### Interior — what information survives projection

**Dimension and loss.** Deleting one optimizing coordinate leaves a law on $N-1$ signs (equivalently keep a dummy coordinate). Set $c=(g_++g_-)/2$, $d=(g_+-g_-)/2$, $a=T_rc$, $b=T_rd$, $A_j=\widehat c(j)$, $Y=\sum A_jx_j$. Then $c\in\{-1,0,1\}$, $d=1-c^2$, $\mathbb Ec=0$, $\mathbb Ed=\beta$, $|A_j|\le\beta$, $|a|+b\le1$, $b\ge0$. The objective becomes exactly $\mathbb EJ_r(a,b)$, $J_s(a,b)=\frac12[F_9(a+sb)+F_9(a-sb)]$. For $0\le r\le r_0$, $J_r\le J_{r_0}$ term by term in the even expansion. Separately, for $0<r_0\le1$ the semigroup on the remaining signs gives Jensen for a convex potential with the distinguished coefficient frozen at $r_0$. These are different reductions. In the ordinary dual check the random $a,b$ still use the actual $r$. See `Base97/Equalities.lean:1071–1125,1205–1238,1282–1299,1596–1653`, `Base97/BernsteinUr.lean:55–99`.

There is no factor growing with $N$ in the inequality. The outer search uses $(r,\beta,v)$, the inner positivity check uses $(a,b,y)$ and three discrete states $(c,d)=(-1,0),(0,1),(1,0)$. The involution $(c,a,Y)\mapsto(-c,-a,-Y)$ permits $y\ge0$ after checking reflection symmetry of **every** auxiliary cut. Replacing realizable tuples by the whole triangle $|a|+b\le1,\ b\ge0$ times the half-line is a relaxation. It loses joint restrictions. There is no finite bound for $|Y|$ uniform in dimension inferred merely from $v$, so the infinite tail is a real proof obligation. See `Cert/Base97Sound.lean:554–564,615–632,840–871`.

**What Base97 retains.** The five equality rows have integrands
$$
 1,\quad b-d,\quad cY-Y^2,\quad aY-rY^2,\quad
 ((a-r^3c)Y^3-r(1-r^2)Y^4)/3,
$$
and means $1,0,0,0,0$. The fifth follows by adjointness and extracting degree three. With $s_j=\sum_i A_i^{2j}$, $Z_k=\sum_i A_i^kx_i$, the exact moments are $\mathbb EY^4=3v^2-2s_2$, $\mathbb EY^6=15v^3-30vs_2+16s_3$. Orthogonal corrections use
$$
 P_2=Y^2-v,\quad P_3=Y^3-3vY+2Z_3,\quad
 P_5=Y^5-10vY^3+20Y^2Z_3+(15v^2-30s_2)Y-20vZ_3+24Z_5 .
$$
They are the respective pure degree projections. See `Base97/Equalities.lean:167–190,635–647,949–1008,1349–1399,1508–1575`.

| Slots | Information and reason for keeping it |
|---|---|
| 0–10 | Bounds on $\beta,v$, $\beta+v\le1$, permitted $w$ bounds. Use $\mathbb E[(b-r^2d)Y^2]=(1-r^2)\beta v$ to express the four McCormick corner inequalities on $\beta v$ linearly. |
| 11–16 | Six spectral rows, including $\mathbb Ea^2\le r^2(1-r^2)v+r^4(1-\beta)$ and $\mathbb E(b^2-rdb)\le(1-r)\beta^2$. Upper linearize $\beta^2$ by the secant $(B_l+B_h)\beta-B_lB_h$. |
| 17–25, 54–57 | Upper Gaussian even moments through degree 12, lower tangents and coefficient caps. For $k\ge2$, $\mathbb EY^{2k}\ge(2k-1)!!(v^k-\binom{k}{2}B_h^2v^{k-1})$ by retaining distinct-index pairs. At $k=3$ the exact sixth moment allows loss coefficient 2. |
| 26–37, 50–53, 58–66 | Couple $d$ to $P_2$ at $z=1/2,1,2,-1$, couple $c$ to $P_3$ at $1/8,1/4,1/2,1$, and jointly perturb $c-Y$ by $z_3P_3+z_5P_5$ on $\{1/8,1/4,1/2\}\times\{-1/32,-1/16,-1/8\}$. Orthogonality gives weights $r^5(1-r),r^7(1-r^3)$ on the quadratic corrections. Regressions of $(a-r^5c)Y^5$ and $(b-r^4d)Y^4$ keep midpoint terms and explicitly bound the $Z_3$ and off-midpoint errors. |
| 40–49, 99–114 | Let $u_\pm=(1-b\pm a)/2$, $v_\pm=(1+b\pm a)/2$. Forward powers $2,3,4,6,8$ on $u_\pm,b$, reverse square roots on $u_\pm,b,1-b,v_\pm$, forward powers $2,3,4,6$ on $1-b,v_\pm$, and $3,4,6,8$ on full Boolean indicator channels. |
| 76–96 | Three $w^{3/2}$ bounds at seven tangencies $s=5/8,7/10,3/4,4/5,17/20,9/10,19/20$, using $w^{3/2}\ge(3s/2)w-s^3/2$. |
| 98, 115–132 | Dedicated Fourier inputs, described below. |

The active base and HC set has $86+16=102$ slots. Slots 38,39,67–75,97 are disabled, 98 belongs to the Fourier path. Row 5 requires the upper $w$ flag, rows 6 and 76–96 the lower flag. Lean's 14,15,16 correspond to the paper's 15,16,14. See `Base97/CoreRows.lean:147–204,309–443,462–536,619–631,772–844,929–971,1016–1157,1219–1264`, `Base97/Rows.lean:33,78,103,142,185,224,263`, `HC/Forward.lean:681`, `Cert/Base97EvalRows.lean:87–96,300–317,487–549` and `MANUSCRIPT_DEVIATIONS.md:97–98`.

**Freezing the dual.** Each box takes $r_0=r_h$, signs unrestricted on equality coefficients, nonnegative inequality multipliers. Compute the cost of using the anchored integrands at the true law, retaining the polynomial dependence on $r$ before enclosing it. For example the expectation of the anchored row $h_3=aY-r_0Y^2$ is $(r-r_0)v$. Use 12 moments
$$
 1,\beta,v,\mathbb E b^2,\mathbb E db,\mathbb E ca,\mathbb EY^4,\mathbb EY^6,
 \mathbb EdY^2,\mathbb EdY^4,\mathbb EcY^5,\mathbb EcY^3 .
$$
Examples are $B_l^2\le\mathbb Eb^2\le B_h^2+r_h^2 B_h(1-B_h)$, $|\mathbb EcY^5|\le\sqrt{45V_h^5}$ and $|\mathbb E(cY^3-Y^4)|\le\sqrt{6\max(0,1-B_l-V_l)V_h^3}$. The 11 degree-ten Bernstein slots each test strict negativity after maximizing each moment contribution over its interval. The constant moment is absorbed in the free term. `evalDualExpectGapSimple` also offers a coarser uniform price versus $F_9(r_l)$. See `Base97/BernsteinUr.lean:423–484,530–551,887–904`, `Base97/Rows.lean:641–673`, `Cert/Base97Eval.lean:200–215,444–532,554–566`, `Cert/Base97Sound.lean:331,489`.

#### Analytic inequalities that tighten the relaxation

**Stein, Peano and Fejér.** Write $a_0=\sqrt{2/\pi}<\kappa=399/500$, $h(x)=\int_0^\infty t^3 e^{-xt-t^2/2}dt$. For $\sum u_i^2=1$, $|u_i|\le\delta<1$, $\delta>0$, and $0\le I\le3/4$ bounded by $\mathbb Eh(|\sum_{j\ne i}u_jx_j+z|)$ for every $u_i\ne0$, $|z|\le|u_i|$, the source obtains
$$
 \mathbb E|\textstyle\sum u_ix_i|\le a_0[1+((2\sqrt{1-\delta^2})^{-1}-I/3)\delta^2].
$$
The Stein equation for $|x|-a_0$, coordinate flips, a Peano remainder and a nonnegative Fejér kernel controlling the kink isolate the sign-definite remainder. $I=0$ already improves the paper's first correction by a factor of two. $I=3/8$ gives the structural cap. Bootstrap with $\bar\delta\ge\delta$, $\bar\delta<1$, $C_0\ge(1-\bar\delta^2)^{-1/2}$, $M=\min(1,\kappa[1+(C_0/2-1/8)\bar\delta^2])$. Take the maximum of $3/8$ and the five lower bounds $a-bM+c(1-\bar\delta^2)-3d$ from quartics $a-bx+cx^2-dx^4$, capped at $3/4$. On $w\ge w_{\min}>B_h^2$ this yields $w^{3/2}\le\kappa w+\kappa(C_0/2-I/3)\beta^2$ with $\bar\delta^2=B_h^2/w_{\min}$. Direct exclusion can also use $\sqrt w\le\kappa(1+\beta^2/\sqrt{w(w-\beta^2)})$ for $w>\beta^2$. See `Base97/Stein.lean:148,219,271–279,429,658,708,1055–1093,1116,1162–1179,1341,1379,1426,1474` and `Cert/Base97EvalRows.lean:158–222`.

The auxiliary polynomial uses the odd degree-181 truncation for the kernel integrated on $[0,5]$, a common integer denominator $\operatorname{lcm}(1,\dots,366)\,181!\,2^{181}$ and 182 termwise lower-rounded coefficients scaled by $10^{12}$ after $x=8u$. Check the value at $u=1/8$, and Bernstein differences against each quartic on the four intervals cut by $1/8,1/4,1/2$. Beyond 8, $c\le128d$ and nonpositivity at 8 suffice by differentiation. The paper uses degree 61. See `Base97/SteinCert.lean:13–21,41–75,133–150,179–211` and `Base97/SteinCertSound.lean:32–56,280,593,867,899,1007,1084`.

**Hypercontractivity.** For $h\ge0$, $r\ge0$, one-bit power inequalities and tensorization give $\mathbb E(T_rh)^q\le(\mathbb Eh^p)^{q/p}$ if $1<p\le q$, $r^2\le(p-1)/(q-1)$, reversed if $0<q\le p<1$, $r^2\le(1-p)/(1-q)$. For indicators of mass $\mu$ and $r\le r_0\le1$, this gives the upper cost $\mu^{k/(1+(k-1)r_0^2)}$ for $k\ge2$ and lower cost $\mu^{1/(2-r_0^2)}$ for the square root. Secants majorize the forward power and the negative reverse power. For signed inputs with zero Fourier levels below $d$ and $7r^2\le1$, $\mathbb E(T_r h)^8\le(7r^2)^{4d}(\mathbb Eh^2)^4$. See `HC/Forward.lean:157–225,752–788,1343,1477,1729,1821–1881`, `HC/Reverse.lean:131,220,241,279` and the separate indicator argument `Exterior/Claim3HC.lean:93,251,484,675,829`.


**Tail rows.** Write $\phi,\Phi$ for the standard normal density and distribution. The central transform is $\mathbb E\cos(tY)=\prod_j\cos(tA_j)$. Integrating at $t=\sqrt{2g}\,Z$ against a standard normal gives $\mathbb E e^{-gY^2}$. For $\gamma>0$ the error function uses $(2/\pi)\int_0^\infty\sin(tY)e^{-t^2/(4\gamma^2)}dt/t$. A separate one-coordinate replacement of signs by Gaussians for cubic positive parts yields, for $t\ge0$, $V\ge v$, $V>0$, $z=t/\sqrt V$,
$$
 \mathbb E(|Y|-t)_+^3\le2 V^{3/2}[(z^2+2)\phi(z)-z(z^2+3)\Phi(-z)].
$$
The cost is zero when $V=0$. Such a row controls an unbounded variable using one knot, without uniform bounds on its support. See `Tails/Gaussian.lean:501,548,585,955` and `Tails/EP3.lean:245,533,569,612,656`.

* For the parts of $c$ even and odd under total sign flip, $c_{\rm ev}^2+|c_{\rm odd}|\le1$ gives $\mathbb Ec_{\rm ev}^2|Y|\le\mathbb E|Y|-v$. For $B>0$ bounding all $|A_j|$ and $\sigma>0$, the nonconstant even weight is at most
$$
 W_{\rm ev}\le\min\{1-\beta-v,\ (\mathbb E|Y|-v)/(2\sigma)+\sigma/\sqrt{\sigma^2+v}+2\Phi(-\pi\sigma/(2B))\}.
$$
If $\mathbb E|Y|\le\alpha\sqrt v$, maximize $\alpha\sqrt v-v$ by clipping $\alpha^2/4$ to the interval. This gives three stronger spectral rows, including $\mathbb E a^2\le R^6(1-\beta)+(R^2-R^6)v+(R^4-R^6)W_{\rm ev}$ with $R=r_0$. See `Tails/Weven.lean:48,155,177,362,482,585,649,712` and `Cert/Base97EvalTails.lean:149–203`.
* For $g>0$, $0\le V_l\le v\le V_h$, $|A_j|\le\alpha$, $\alpha>0$, the upper bound for $\mathbb E e^{-gY^2}$ is $(1+2gV_l)^{-1/2}+\operatorname{erfc}(\pi/(4\alpha\sqrt g))$. The lower bound is
$$
 (1+2gV_h)^{-1/2}
 -\frac{3c_0\alpha^2(2g)^2v_*}{(1+2gv_*)^{5/2}}
 -2\operatorname{erfc}(u_0/(2\alpha\sqrt g)),
$$
where $u_0=5/4$, $c_0=(-\log\cos u_0-u_0^2/2)/u_0^4$, $v_*=\operatorname{clip}(1/(3g),V_l,V_h)$. At $\alpha=0$ the value is 1. See `Tails/LowBeta.lean:50,92,297,310,341`.
* For $\beta_0>0$ match $\gamma^2=\beta_0^2r^2/(1+2\beta_0^2(1-r^2)v)$ by $\beta_*=(\gamma_{\min}^2\gamma_{\max}^2)^{1/4}$ over the box. For $0<r_l\le r\le r_h<1$ the absolute mean of $a\operatorname{erf}(\beta_0Y)-c\operatorname{erf}(\beta_*Y)$ costs $\sqrt{1-B_l}$ times a shift, a panel sum on $[0,\Omega]$ and $8\beta_0^2 e^{-\Omega^2/(4\beta_0^2)}/(\pi\Omega^2)$. The shift is at most $\log(\gamma_{\max}^2/\gamma_{\min}^2)/(2\pi)$, optionally improved by $\|\sin(tY)\|_2\le1/\sqrt2$ through $\pi/(4\alpha)$. For $\Omega=u_1/\alpha>0$ the uniform remainder tests require $u_1^2<3$, $(1-r^2)u_1^2<2$ and $(1+10r^2+5r^4)u_1^2\le30(1+3r^2)$, plus outward bounds on the fourth and sixth order terms. At $\alpha=0$ both error functions vanish. See `Tails/LowBeta.lean:646,754`, `Tails/LowBetaErf.lean:37–49` and `Cert/Base97EvalTails.lean:252–286,312–376`.

#### Fourier cuts — recovering information lost in the section law

`FourierSection` needs more than the abstract moment law. With $D_j=\widehat d(j)$ it requires $|D_j|\le A_j\le\beta$ from monotonicity of both fibers. Put $X=\sum D_j^2$, $\Delta=2\sum A_jD_j$, $S_4=\sum A_j^4$. For $F_\pm=c\pm d$ the linear weights are $v+X\pm\Delta$. The odd balanced lift $x_0 F_\pm(x_0z)$ adds one bit and $\beta^2$ to each weight. Hence $|\Delta|\le\min(2\sqrt{vX},1-\beta^2-v-X)$ and $X\le\min(\beta(1-\beta),1-\beta^2-v)$. The two lifted fourth sums add to $2\beta^4+2S_4+12\sum A_j^2D_j^2+2\sum D_j^4$. The pairing cancels the odd cross terms. See `Fourier/BodyAux.lean:548–620,815–826,861–877,991` and `Exterior/ExactW1dHelper.lean:25–105`.

1. **Smoothed Khintchine bound.** For $|h|\le1$, $\mathbb Eh\sum a_jx_j=w=\sum a_j^2>0$, $|a_j|/\sqrt w\le\delta$, $s>0$, set $I(T,\eta)=(2/\pi)\int_T^\infty e^{-\eta t^2/2}dt/t^2$. Then
$$
 w^{5/2}-[a_0\sqrt{1+s^2}+2I(\pi/(2\delta),1+s^2)]w^2\le M\sum a_j^4.
$$
Here $M$ dominates $(I_{\rm body}+I_{\cos})/u^4$ on $0<u\le\delta$. For $|x|<\pi/2$ use $\log\cos x\le-x^2/2-x^4/12$ and $1-e^{x^2/2}\cos x\le x^4e^{3x^2/10}/12$. Beyond $\pi/(2u)$ the tail integrates $u^2|\cos(ut)|^{1/u^2}$ with weight $(2/\pi)e^{-s^2t^2/2}/t^2$. The monotonicity cutoff is $s\pi/\sqrt{1+s^2}$. The evaluator uses complementary error functions, asymptotic bounds and separate lobe enclosures. See `Fourier/Khintchine.lean:41–65,246,524,581,796,938`, `Fourier/GaussianAux.lean:1116`, `Fourier/BodyAux.lean:274,470,486` and `Cert/FourierEvalCore.lean:183–240,296–473`.
2. **Exceptional coordinates.** Charge $\sum(|a_j|-B_h)_+^2$ or remove the largest $m$ terms, proving that normalized squared mass at least $w_{\rm sm}>0$ remains. The cosine bound loses $w_{\rm sm}^{-3/2}$. Paired tangents for $x^{5/2}-Cx^2$ require $2C\le(15/4)\sqrt{x_{\min}}$. Unequal endpoint weights need a penalty for $\Delta$. Writing $d_w=\beta^2+v-B_l^2-V_l$ gives $mX-2S_4+(m+1)d_w=m(X+d_w)-2S_4+d_w$. The evaluator may optimize a linear expression over five vertices and pay positive parts of residual slopes times subcell widths. See `Fourier/Engines.lean:140,531,855,1079,1103,1141,1225–1288`.
3. **Integrality at frequency $2\pi$.** Since $c$ is integer-valued, $\cos(2\pi Y)=\cos(2\pi(Y-c))$, so the characteristic product is at least $P=1-2\pi^2(1-B_l-V_l)$. If $B_h<3/4$ and $P>0$, the number $k$ of $A_j>1/4$ is even. If $k>0$ then $k/16<V_h$. Exclude $k=0$ if $e^{-2\pi^2V_l}<P$. With $U$ the large-coordinate squared mass, compare $P$ with $(-\cos(2\pi\sqrt{U/k}))^k e^{-2\pi^2(V_l-U)_+}$. Split at $k/4$ and $V_l$, checking monotone ends and panel bounds in between. A lower bound for $U$ forces $S_4\ge U^2/k$, to compare with $B_h^2V_h$. See `Fourier/Cos2Pi.lean:59–70,122,262,433,483,529,571–588,611,667,691`.
4. **Hinge averaging and fourth-moment duality.** For ternary $c$, average $cw\le m|c|+(|w|-m)_+$ over $m\in[l,h]$, $0\le l<h$. The Fourier kernel gains a sinc factor, so its absolute value is at most $2/((h-l)t^3)$ for $t>0$. Invert the resulting bound for $S_4/v^2$, excluding a box if this exceeds $\delta^2$ for $\delta\ge\min(B_h,1-B_l)/\sqrt{V_l}$, $V_l>0$. See `Fourier/NewCAux.lean:33–64,812,1275,1375`.

   A second version uses two shifted Gaussian-smoothed hinges. For either fiber of positive linear weight $v_\pm=v+X\pm\Delta$, its minority indicator has mean $(1-\beta)/2$ and correlation $\sqrt{v_\pm}/2$ with the appropriately signed normalized linear form. Multiplying the hinge bound by two and using symmetry gives $\sqrt{v_\pm}\le(1-\beta)\mu+\mathbb E\Phi_{\rm 2pt}$. For normalized coefficients $u_j$, set $S=\sum u_j^4$. A panel inequality $\log|\cos(\sqrt w\,t)|/w\le H+\lambda w$ for $0<w\le\delta^2$ gives a product bound $\min(1,e^{H+\lambda S})$ by summing with weights $u_j^2$. Bound each lobe by convex supporting lines. The total error has the form
$$
 M_{\rm body}S+I_{\rm exp,tot}+\sum_j c_j\min(1,e^{H_j+\lambda_j S}).
$$
Nonnegative slopes and weights give monotone exclusion. For inversion, replace terms saturated at $S_0$ by constants and the others by uncapped exponentials. This convex majorant permits a secant through $S_1>S_0$ with positive slope. Require $S_1=S_{\rm cap}$ or a post-check that the line there already dominates the maximum left side. The source also needs $t_{\max}\ge\pi/(2\delta)$. See `Fourier/S4Lagrange.lean:117–136,190,314–373,515,848–885,1282–1354,1430,1549,1668`.

**Return to rows.** At $R=r_0$, slots 98, 115 and 116 give respectively
$$
 \mathbb Eb^2\le(1-R^4)\beta^2+R^4\beta+(R^2-R^4)X,\quad
 \mathbb E(b^2-R^2db)\le(1-R^2)\beta^2+R^2(1-R)X,\quad
 \mathbb Edb\le(1-R^2)\beta^2+R^2\beta+(R-R^2)X .
$$
Slot 117 converts a lower bound on $2S_4$ through $\mathbb EY^4=3v^2-2S_4$. Slots 118–132 use the three spectral inequalities with joint prices for $mX-2S_4$ at $m=2/5,4/5,7/5,11/5,7/2$. The joint bound can be sharper than combining separate extrema. See `Fourier/Khintchine.lean:1158–1181,1212,1253,1275–1305,1348,1392`, `Cert/FourierEval.lean:961–976,1146–1167,1229–1253,1300–1377` and `Cert/FourierSound.lean:77–124`.

#### Lorenz bounds — four scalar variables replace every cube dimension

A map $\Psi:[0,1]^2\to[0,1]$ vanishes on either zero edge and is the identity in the free variable on either unit edge. Require, whenever all corners are in the square,
$$
 \sum_{\epsilon,\zeta=\pm1}\frac{1+r\epsilon\zeta}{4}
       \Psi(a+\epsilon h,b+\zeta k)\ge\Psi(a,b).
$$
Tensorization gives $\Psi(\mathbb EA,\mathbb EB)\le\mathbb E[A\,T_rB]$ for $[0,1]$-valued inputs. For $0\le r'\le r\le1$, take the indicator of the positive set in the hinge and use the semigroup. Then
$$
 \mathbb E(T_{r'}h-\tau)_+\le
 \sup_{0\le\alpha\le1}\{(1-\tau)\alpha-\Psi(1-\mathbb Eh,\alpha)\}.
$$
This prices the $b,1-b,u,v$ channels. For the full $f$ channel, retain one distinguished step and two free masses. The objective separates into two branches $((1-\tau)/2)\alpha-w_a\Psi((1+\beta)/2,\alpha)-w_b\Psi((1-\beta)/2,\alpha)$ with weights $(1\pm r)/4$ in opposite orders. The scalar solver uses supporting planes, convex combinations checked at rectangle corners, and intersections of tangents including kink cases. See `Ell/Defs.lean:46,76,473,542–565`, `Ell/Tensor.lean:112,176,264,322–391,463,561`, `Interior/SlabSoundCore.lean:40–58` and `Ell/LorenzSolver.lean:285,305,430–469,528,595–634,689`.

**Two separate analytic obligations.** In standard normal quantiles $x,y$ set
$$
 \rho(x,y)=r_{\ell0}+(r_{\ell1}-r_{\ell0})
 \exp(d-\sqrt{a_u(x+y)^2+a_v(x-y)^2+d^2}).
$$
Let $F$ be the lower Gaussian orthant at correlation $-\rho(x,y)$, and $\Lambda_{-\gamma}$ its fixed-correlation analogue. Use
$\Psi=\max(c_\ell F+(1-c_\ell)(a+b-1)_+-\epsilon,\Lambda_{-\gamma})$.
The latter branch satisfies the four-corner test for $0<r<1$, $\sin(\pi r/2)\le\gamma<1$ by two-dimensional Ornstein–Uhlenbeck interpolation. For $a\le\epsilon/c_\ell$ the mixed branch minus $\epsilon$ is nonpositive. Inside the square the normalized Hessian tests $A,B,C>0$, $AB>r^2C^2$ reduce by symmetry to $x\le y,\ x+y\le0$ with an analytic tail beyond $R_0=12$. See `Ell/Defs.lean:687–704`, `Ell/HessianCalc.lean:174–202`, `Ell/Hessian.lean:546–576,923,1014`, `Ell/Borell2D.lean:157,472,654,720`, `Ell/EllHessSound.lean:758` and the example `Ell/EllR0637HessSpec.lean:11–28`.

Finite increments still require a four-variable proof. The 48-bit interval checker brackets quantiles and inverse sines, integrates the Plackett formula by three-node Gauss–Legendre panels, and uses the fixed Gaussian branch, quadratic cone estimates by Cauchy–Schwarz, Cholesky-based Taylor bounds, affine derivative bounds or Lipschitz estimates on separate cells. See `Ell/EllTwoPtFastEval.lean:97–120,1375–1398`, `Ell/EllTwoPtFastGL3.lean:798,1274`, `Ell/EllTwoPtFastRules.lean:1164–1231,2065–2140`, `Ell/EllTwoPtFastSound.lean:167,503,1520,2398,2978` and `Ell/EllTwoPtSound.lean:2076`.

**Anchor substitution and repair.** The release reports all 50 global Hessian certificates, but the four-variable bundle uses only 1–48. Slabs 03–11 take the right-endpoint ladder, 12–30 the midpoint and ladder pair, and 31 uses `r0778`. Slab 02 uses the separate `r0400` bound, 32 uses `r0789`, `r0795`, `r0797` and `r0800`, and 33 uses `r0820`. These six of 15 certified rungs use the maximum of the Fréchet floor and two SOS atoms of degree eight in $(\sqrt a,\sqrt b)$ or ten in $(a,b)$. For the former, reduction by $w^2=d^2-2sw$ on each side leaves four components $1,w_u,w_v,w_uw_v$. A Gram certificate can split into $CC^\top$ plus a diagonally dominant remainder. Piecewise one-dimensional Bernstein certificates bound all five channel prices. Where a new bound exceeds the old allowance, preserve the dual coefficients, substitute the new cost and rerun the strict gap check. Reported affected shards are 19/118, 32/32 and 33/36 respectively. See `Ell/PolySOSEval.lean:389–399,858`, `Ell/SqrtIdealSOSEval.lean:47–64,748`, `Ell/PolySOS.lean:4260`, `Ell/SqrtIdealSOS.lean:4113`, `Ell/SOSChannelSound.lean:168,345`, `Interior/LorenzAdapterSound.lean:102,435,502`, `MANUSCRIPT_DEVIATIONS.md:23–31,40–73` and `SOURCE_COMMENT_NOTES.md:62–77`.

#### From optimizing a dual to checking a proof

1. **Bind the pointwise claim to its cost.** Rebuild each of the three state polynomials from the actual equality, inequality and cut records. Check admissibility, signs and references, all nonconstant coefficients, and every hinge, positive-part cubic and radical. For upper bounds $\Delta_-,\Delta_0,\Delta_+$ on the constant excess of the tested polynomial over the intended residual, set $d_C=\max(0,\Delta_-,\Delta_+)$, $d_D=\Delta_0-d_C$. The price is $d_C+\max(d_DB_l,d_DB_h)$ since the zero state has mass $\beta$. This avoids paying the worst state on the entire law. See `Cert/LeafPolyBridgeEval.lean:1080–1218,1238–1266` and `Cert/LeafPolyBridge.lean:1907–1938,2042–2098,2141,2308`.
2. **Lower the residual on each compact cell.** Its polynomial part is $F(a,b)+aA(y)+bB(y)+C(y)$ with degrees at most $8,5,4,12$ respectively. Split the triangle by affine lines with edge witnesses, and split $y\in[0,K]$. Minorize positive-part hinges and cubic terms by a factor in $[0,1]$ times the raw affine form or raw cube. For a negative radical use $-\sqrt R\ge-(R+s^2)/(2s)$, $s>0$, with $R+s^2\ge0$ checked at the vertices for the extension through negative arguments. Bound coefficient changes by absolute sums weighted by the panel radius or upper endpoint as appropriate. Round homogeneous barycentric coefficients down. For signed powers on $[-1,1]$ charge odd-power rounding errors to the constant. See `Cert/Poly3DDefs.lean:11–24,89–114,142–245`, `Cert/Poly3DKernel.lean:69–89,435–535,554–568,854,909–944` and `Cert/Poly3DSound.lean:44,122,330,461`.
3. **Check all coefficients with large integers.** Pack $9\times9$ homogeneous triangle slots in radix $2^B$ (default $B=160$) for each of 13 slices in the third variable. Either check Bernstein positivity directly, or subtract five SOS blocks weighted by $1,1-s^2,uv,vw,wu$ for normalized interval variable $s$ and barycentric $u,v,w$, then check the Bernstein remainder. The explicit no-carry test is $2\cdot924(\mathrm{majP}_{\rm scaled}+\mathrm{majSOS})<2^B$ before masking the top bits. The general mixed-radix routine has separate bounds $2(\mathrm{majP}+\mathrm{majQ})<2^B$ for equality and $4\,\mathrm{maj}<2^B$ for signs. Factored squares or $LDL^\top$ yield exact polynomial identities. See `Cert/Poly3DKernel.lean:787–837`, `Cert/Poly3DKronSound.lean:859`, `Cert/KronSOS.lean:78,103,213,265–310,845–899`, `Cert/KronSOSPolySound.lean:1398,1459` and `Cert/KronSOSSound.lean:2101,2156`.
4. **Close the half-line.** Use the exact state polynomial at $K$ and fold in only cubic knots at or below $K$. Dropping later positive parts is safe. In powers of $y-K$, coefficients of orders $1,\dots,12$ are affine in $(a,b)$. Check $C_j-A_j,C_j+A_j,C_j+B_j\ge0$ at the three vertices. The compact certificate already handles order zero. See `Cert/Poly3DKernel.lean:987–1017,1036–1076` and `Cert/Poly3DSound.lean:1035,1207`.
5. **Low-$\beta$ leaves.** Replace the smooth terms on each panel by midpoint Taylor polynomials of orders 5 and 9. Bound absolute coefficient discrepancies times half-width powers and pay derivative remainders at orders 6 and 10. Beyond $K$ add exponential and complementary-error-function tails. The 96-bit fixed-point envelopes propagate a validity flag, use Machin's formula and inverse hyperbolic tangent series, and check function-specific range guards. See `Interior/SmoothBridgeEval.lean:392–484,505`, `Interior/SmoothBridgeTaylor.lean:157,737,1245`, `Interior/SmoothBridgeFastEval.lean:486–509`, `Interior/SmoothBridgeSound.lean:1319,1504`, `../YuHalf/Cert/Ball96.lean:6–20` and `Cert/Ball96Ext.lean:370–423,434–510,538–626,663–717`.
6. **Coverage and hypothesis discharge.** Check endpoints, consume exactly one tree per root cell, check each split within the parent including both closed children, and discharge every leaf or prove it infeasible. The reported 37-slab cover has $13{,}772+263{,}006=276{,}778$ leaves counted by roots plus binary splits. These comprise 230,443 standard, 25,717 low-$\beta$ and 20,618 excluded. The manuscript comparison of dual coefficients sampled six leaves from slab 05. Neither that sample nor matching cover counts verify every coefficient. See `Cert/Part3DEval.lean:236–249,324–347`, `Cert/Part3D.lean:473,650,707,740`, `Interior/SlabSoundCore.lean:29,158,195`, `Interior/DischargeFourier.lean:42–66`, `Interior/Assembly.lean:90–109,121–189`, `Interior/Slab03Uncond.lean:31–34` and `MANUSCRIPT_DEVIATIONS.md:23–31,40–52`.

**Trust and promotion boundary.** `Gate.lean:66–79,125–129,180–190,207–306,428–444` walks the theorem dependency graph, including types, values, constructors and recursor rules. It allows `propext`, `Classical.choice` and `Quot.sound`, treats native evaluation and project unsafe, external and implementation overrides as errors, flags partial definitions and opaque constants as warnings, and cross-checks that its axiom set contains `collectAxioms`. The release reports that the single-term `Headline`, `AssemblyUncond` and `GateCheckFull` modules were uncompiled because of the greater-than-220-GiB footprint. Its reported evidence is compositional, the backbone with eight outer slabs plus 29 matching middle propositions, with pilot modules outside the closure. See `GateCheckBackbone.lean:35–118` and `SOURCE_COMMENT_NOTES.md:31–60,154–157`. For an individual source implication, promotion requires checking that declaration with its dependency closure and all instantiated hypotheses. For the 13 conclusions, additionally replay the component gates and compiled-statement match. The finite checks above verify only the named facets.

### HUNCHES & UNEXPLORED BRIDGES

None. The expectation and Bernstein implication above is portable as proved. No arithmetic realization of the cube hypotheses is claimed.

### FAILED / REFUTED / NEGATIVE REGISTER

None material for Serious Integers. Source qualifications and the release's stated limitations above delimit the evidence. Gate C remains **0/6**.

### DO-NOT-REDO & KILL CRITERIA

* If the candidate law lacks a proven spectral, integrality or monotonicity premise, drop exactly the rows using that premise. Reprice the remaining dual.
* If the compact region omits a tail, require a proved tail price or a separate sign argument before accepting any strict margin.
* If a changed anchor, outward rounding or truncation consumes the margin, reject that certificate. A failure of the sufficient coefficient test leaves the target inequality open.
* If the proof requires equality cases, isolate them before requesting uniform strictness. In particular, the interior proof at nine does not extend strictness to $r=0,1$.
* If only the source snapshot or textual statement matches are available, keep the result at source-audit scope. Reuse the exact finite checks above for the pinned inputs.

## Transfer tests on six SI targets

### LOAD-BEARING PROVED

**Method and scope.** At Google `d891d0d792fccc54fb9d4cd7a61ac6756678141d`, paths below starting with `Y/` mean `browse/YuQ9/`. The cube hypothesis in `Y/Spec.lean:63–92,162–171` requires a balanced bounded real function and a product noise kernel. Even the convex lift at `Y/Reduction/SortHull.lean:199–204` needs the Boolean bound first. The useful transfer is the proof pattern. Bind a checker's input to the actual objective, prove a lower approximation, cover a compact set, and pay for the tail separately (`Y/Cert/Poly3DKernel.lean:1072–1085`, `Poly3DSound.lean:1205–1230`, `LeafPolyBridge.lean:1924–1934`). The three leaf checks alone still need valid Fourier and Lorenz inputs. The Python mirror at `generators/gen_poly3d_lean.py:1006–1093` and the manuscript cross-check at `crosscheck/q9_audit_bundle/exact_q9.py:1695` are separate from kernel acceptance. `MANUSCRIPT_DEVIATIONS.md:40–48,66–76` specifically reports different certificates and replacement bounds. Below are paper proofs and fresh exact Python checks. New results await independent review. Gate C stays 0/6.

**1. A compulsory quartet at 41959** [implication | unchecked | instance] **PROVED-FULL + EXACT-COMPUTED.** Write $z=s-1/2$, $x=|\Re z|$, $y=|\Im z|$. Under the Round 10 strip, reflection, integer multiplicity, outside signs and residual budgets at $g=5$, **every noncentral height exceeds .16306 and some single quartet satisfies $x>.11760$, $.31618<y<.52248$**. At most one simple on-line pair can occur through .31618. This intermediate step uses the four inherited rows alone and sharpens the .16, .316 and .524 tests and puts the horizontal and vertical bounds on the same orbit. Inputs are `attacks/wave-20/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate.md:169–193` and the corresponding `attacks/checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py:729–955`. The checker embeds all four integer rows, scaled by $10^{-14}$. Round 10's Euler computations and outer edges are inherited hypotheses here.

* For rows 0 and 1 the old point values $D_j(.16i)$ are below .8237641 and 10.620. On the imaginary segment through .16306 they exceed .8211651 and 10.553. Replacing the old removed-pair floor $D_j(.16i)-.0001$ gives remaining caps .999998 and −.3482. The old real-axis bounds also suffice. After such a pair, row 0 leaves no further orbit through .45 since each would cost more than 1. Row 1 then has a negative budget on a nonnegative region.
* Row 2 exceeds .24975 throughout $y\le.31618$. Four noncentral atoms cost more than .999. Row 3 is positive on $x=0$ through .524 and nonnegative beyond .524. In the remaining rectangle it exceeds −.02225 wherever $x\le.11760$ **or** $y\ge.52248$, and is positive in the latter band for $x\ge.28$. If the claimed quartet were absent, every negative atom would have $x\le.28$, $y\le.524$. There row 2 exceeds $1/8$. Its nonnegativity elsewhere and cap .999 allow at most one negative quartet. Its row 3 cost exceeds $4(-.02225)=-.089$, contradicting the strict total upper bound −.089.
* **Certificate.** Each spline is the real part of an exponential average with exponent parameter the sum of eight independent uniforms on $[-1/4,1/4]$ and an independent sign times $j/2$. Its absolute parameter is at most 21. Since $21|z|\le16$ and $\sum|c_j|<20$, the degree-80 Taylor remainder costs at most $20\cdot3^{16}16^{81}/81!<10^{-13}$. Expand $(2/z)^8(e^{z/4}-e^{-z/4})^8\cosh(jz/2)$ at the removable origin. Deduct the error and multiply by $|9/4-z^2|^2>0$. Along an edge homogenize in two nonnegative barycentric variables and accept all-positive coefficients, bisecting when necessary. Harmonicity transfers the edge inequalities to each rectangle. [Checker lines 517–621](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L517-L621) verified 25 segment or point tests in 36 leaves, 11 splits, depth 6.

**2. SC-04 signed window** [theorem | unchecked | finite_test] **EXACT-COMPUTED.** For the quintic in `history/external-mining-20261212/solved-conjectures/check/window.py:72–94` with the exact normalization of `window.md:7–23`, $T=1$, $N_T=2$,
$$2.481471506846973<V_1<2.481471506846976.$$
Of 147 prime powers in $[28,806]$, 111 contribute, including 17 proper powers. The monic quintic has no factor of degree 1 or 2 mod 2 and polynomial discriminant $41959^2$. All these primes avoid the discriminant. Thus $b(p^k)/\log p=\deg\gcd_{\mathbf F_p[X]}(f,X^{p^k}-X)-1$. Sum the **signed** integrals per mode before taking moduli. [Checker lines 623–771](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L623-L771) use the atanh series after binary reduction, Machin's formula, integer square roots and the affine-times-exponential antiderivative at both tents' breakpoints. With $B=10^{22}$, log and π errors are below $2/B$, the degree-80 complex exponential error including rounding below $3/B$ for argument modulus at most 7. The tent and phase cost at most $8/B$ and $4/B$. Each term has at most 16 endpoint evaluations with multiplier at most 6 before division by 2, weight below 28 and weight error below $40/B$. Hence $10^4/B$ per term per mode suffices. The five-mode error including norm flooring is $7.350005\cdot10^{-16}$. This certifies one previously illustrative value.

**3. Finite-character positivity** [theorem | unchecked | class] **PROVED-FULL.** For any Dirichlet character of order $m\ge3$ modulo $f$, put $M=\log f+3/2$. Then
$$ |L(1,\chi)|>\frac{1}{6M^{\min(m-1,5)}}. $$
This improves the elementary exponent 7 in `attacks/coach_reviews/review_03_gpt_20261212.md:160–165` to 3 for quartic characters. For every nonprincipal power modulo the same $f$ and real $s\ge1$, the first period and partial summation give $|L(s)|\le M$, $|L'(s)|\le (\log f)^2+(\log f)/2<M^2$. Indeed a partial period has sum of modulus at most $f/2$ by taking its complement, and $\log t/t^s$ decreases past $f\ge5$.

For $m\ge6$, use the square $|1+2z+2z^2+z^3|^2=10+16\Re z+8\Re z^2+2\Re z^3$ on the circle. Summing Euler logarithms at $1+\delta$ gives $\zeta^{10}|L_\chi|^{16}|L_{\chi^2}|^8|L_{\chi^3}|^2\ge1$. At excluded primes only the positive zeta term remains. Using $\zeta(1+\delta)\le(1+\delta)/\delta$ and $\delta=M^{-7}/4$ gives the lower bound $M^{-5}[(4+M^{-7})^{-5/8}-1/4]$ at 1. For $3\le m\le5$, use $\sum_{j=0}^{m-1}z^j\ge0$ on the $m$th roots. Thus $\zeta|L_\chi|^2 M^{m-3}\ge1$. Taking $\delta=M^{-(m+1)}/4$ gives $M^{1-m}[(4+M^{-(m+1)})^{-1/2}-1/4]$. Both brackets exceed $1/6$ already for $M\ge2$ ([Checker lines 773–786](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L773-L786)). No novelty or optimality claim beyond this comparison.

**3a. Sharp exponent for one class of squares [theorem | unchecked | class] PROVED-FULL.** The exponent $\min(m-1,5)$ above is optimal **for this specific pricing rule with squares of nonnegative cyclic weights**. The restriction matters. The next paragraph improves it outside that class. No optimality among analytic estimates for $L(1,\chi)$ is suggested.

Here is the rule. For $z^m=1$ use a nonnegative polynomial $P(z)=\sum_{j\ge0}a_j\Re z^j$ with $a_j\ge0$. Write $W=\sum a_j$, $A=\sum_{m\mid j}a_j$, $B=\sum_{j\equiv\pm1\bmod m}a_j$, $C=W-A-B$. Assume $B>A$. At unramified Euler powers apply $P\ge0$, aggregating **all** principal and conjugate terms. At excluded primes retain the positive zeta term. Price all other $L$ factors at $M$ and the derivative at $M^2$. This gives
$$
 1\le\zeta(1+\delta)^A|L(1+\delta,\chi)|^B M^C,\qquad
 |L(1,\chi)|\ge(\delta/(1+\delta))^{A/B}M^{-C/B}-\delta M^2 .
$$
Balancing gives the exponent $p=(2A+C)/(B-A)=W/(B-A)-1$. Indeed for $\delta$ of order $M^{-d}$ the first term has exponent $(Ad+C)/B$ and the loss has exponent $d-2$. The loss can be absorbed at the same order or smaller only for $d\ge p+2$. Even without a power ansatz, a positive difference forces $\delta^{1-A/B}<M^{-2-C/B}$.

For a square $|\sum b_jz^j|^2$ with nonnegative amplitudes, collect them modulo $m$ in $b=(b_0,\ldots,b_{m-1})$. Then $W=(\sum b_i)^2$ and
$$ B-A=Q_m(b)=2\sum_i b_i b_{i+1}-\sum_i b_i^2\le W/\min(m,6) $$
with cyclic indices. For $3\le m\le6$ the constant mode has eigenvalue 1 and the others $2\cos(2\pi k/m)-1\le0$, proving the bound. For $m\ge7$ choose any five consecutive positive entries and perturb along $(1,1,0,-1,-1)$ supported there. This direction has sum and quadratic value zero. Thus $Q_m$ is affine along the allowed interval. One endpoint preserves or increases it while shrinking the support. Iterate until every positive run has length at most four. For one run of mass $s$, pad by zeros and subtract $s(1,2,2,1)/6$. The linear term vanishes because the path matrix sends $(1,2,2,1)$ to the all-ones vector. The remaining quadratic form on $(r,t,u,-r-t-u)$ is
$$ -2\big((r+u)^2+(t+u/2)^2+3u^2/4\big)\le0.$$
Thus each run contributes at most $s^2/6$, and the sum of squared masses is at most $W$. Constant vectors attain the small-order bound. Four consecutive weights $(1,2,2,1)$ attain the other. The bound adds for any nonnegative combination of these squares. This explains the exponent barrier for this particular method.

**3b. A uniform improvement outside that class [theorem | unchecked | class] PROVED-FULL + EXACT-COMPUTED.** For **every** order $m\ge7$ the preceding elementary argument can instead give
$$
 \boxed{\displaystyle |L(1,\chi)|>\frac{1}{6(\log f+3/2)^{49/10}}.}
$$
Take the following vectors of coefficients $a_j$, starting at $j=0$. Omitted trailing coefficients are zero. The extra term in the last column is used only to certify positivity, and vanishes on the required roots of unity.

| Order | Coefficients | Auxiliary term |
|---|---|---|
| $m\ge7$ except 10 and 13 | $(262658,432186,230288,64114,0,0,6634,3529,0,0,333,0,0,169,92)$ | 0 |
| 10 | $(2766,4472,2236,528)$ | $100W(1-\Re z^{10})$ |
| 13 | $(277360,446952,222145,53553)$ | $100W(1-\Re z^{13})$ |

For each augmented row of degree $n$, set $z=(\sqrt U+i\sqrt V)^2/(U+V)$ with $U,V\ge0$ and $U+V>0$. This covers the upper semicircle and conjugation supplies the rest. Multiply by $(U+V)^n$. The contribution from $\Re z^j$ is
$$ (U+V)^{n-j}\sum_{i=0}^j(-1)^i\binom{2j}{2i}U^{j-i}V^i .$$
The [integer checker](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L1280-L1348) certifies positive homogeneous coefficients after subdivision with respectively **9, 29, 49 leaves**, to depths 5, 12, 15. It then drops the auxiliary term and computes the residue sums on the original, nonnegative vectors. For orders 7 through 16 one has $8A\le5B$ and $59(B-A)>10W$. For every larger order only indices 0 and 1 contribute to $A,B$, exactly as for 16. The generic row *alone* would fail the budget at 10 and 13. No approximation to a root of unity enters acceptance.

Set $p=49/10$, $\delta=M^{-p-2}/4$. The displayed pricing inequality and $2A+C<p(B-A)$ give a lower bound of
$$ M^{-p}\big[(4+M^{-p-2})^{-A/B}-1/4\big] > M^{-p}/6,$$
since $(4+1/64)^{-5}>(5/12)^8$. This is a transfer of the source's separation between nonnegativity and **strict cost**, applied here directly to arithmetic characters. Discrete optimization suggested the rows. The certificate covers the full circle where stated.

**Controls [theorem | independent_audit | finite_test].** The checker enumerates all 29,511 ternary weight vectors in $\{0,1,2\}^m$ for $3\le m\le9$ and checks the equality vectors. Six additional controls reject three lowered polynomial constants, both incorrect generic order budgets, and extension of the square bound to arbitrary signed amplitudes. For the last, $(1,2,2,1,0,-1,0)$ has $6Q_7=30>25=W$. This is a condition on the pricing lemma. The underlying character remains nonprincipal throughout.

**3c. A larger zero-free disk and an inverse-log bound, including imprimitive characters [theorem | unchecked | class] PROVED-FULL on paper.** Write $\ell=\log f$. For **every nonreal Dirichlet character modulo $f$**, with the usual Euler factors at primes dividing $f$ omitted, one has
$$
 L(s,\chi)\ne0\quad (|s-1|\le1/(20\ell)),\qquad
 \boxed{|L(1,\chi)|>1/(24\ell).}
$$
This argument uses classical completed Dirichlet functions. It is independent of the quadratic minor, ERH and the new conjectural literature. The concurrent Wave 20 Guo audit (`astra63_w20_guo_3b65a17_no_siegel_zero_hostile_audit.md`, §1.10, lines 195–223, snapshot SHA-256 `374ac6c87475458d26b18cb32a32bab1875717a2ebe4b916dc7e04f49333e421`) records 48 and 392 for primitive nonreal characters. The refinements here are the cost of missing primes with its correct sign, the four-term square, an integrated comparison for the entire disk, and the numerator $\zeta(2b)$ in the Euler lower bound. The elementary calculation above remains useful when completed-function inputs are unavailable. No priority claim is made.

**Logarithmic derivatives.** For a nonprincipal character $\psi$ modulo $f$ let $\psi_*$ be primitive of conductor $q\mid f$, parity $a$. For $1<t\le9/8$ write
$$
 P_\psi(t)=\sum_{\rho}\Re\frac1{t-\rho}
  =\tfrac12\log q+\gamma_{\mathbb R}(t+a)+\Re L'/L(t,\psi_*),
 \qquad
 \gamma_{\mathbb R}(x)=\tfrac12(\psi_0(x/2)-\log\pi).
$$
Here $\rho$ runs over the zeros of the completed primitive function with multiplicity and $\psi_0$ is the digamma function. This is the classical order-one Hadamard product for $q^{s/2}\pi^{-(s+a)/2}\Gamma((s+a)/2)L(s,\psi_*)$. In the real part the constant disappears by reflection in $1/2$ of both the zero set and the modulus on the real axis, after removing any central factor. The sum of real parts converges absolutely by the order-one zero count and bounded real parts. Every term is nonnegative. Monotonicity of $\psi_0$ and its values at $1/2,3/4,3/2$ give $-2<\gamma_{\mathbb R}(t+a)<0$ and $\gamma_{\mathbb R}(t)<-1$ (use $\psi_0(3/4)=-\gamma+\pi/2-3\log2$). Thus the corresponding formula for $s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)$ gives $-\zeta'/\zeta(t)\le1/(t-1)$.

At an omitted prime $p\mid f$, $p\nmid q$, the addition to $\Re L'/L(t,\psi_*)$ is $\log p\cdot\Re(z/(p^t-z))$ with $z=\psi_*(p)$. Monotonicity in $\Re z$ gives bounds $-\log p/(p^t+1)$ and $\log p/(p^t-1)$. The sum of the $\log p$ over these primes is at most $\log(f/q)$. In particular
$$
 \Re L'/L(t,\psi)\ge P_\psi(t)-\tfrac12\ell.
$$
For nonreal $\chi$ the primitive conductor is at least 5. In the other direction
$$
 \Re L'/L(t,\chi)\le P_\chi(t)+2-\tfrac12\log q+\log(f/q)< P_\chi(t)+\ell
$$
because $\log5>8/5$. The extra Euler factors have zeros only on $\Re s=0$.

**Strict budget at one point.** For order three take $1+2\Re z$ on the cube roots. For higher orders take $|1+2z+2z^2+z^3|^2$. With the $(A,B,C,W)$ convention in 3a, these give $A/B\le5/8$ and $(W-A)/(2B)\le13/16$. On differentiating the Euler series the coefficient inequality applies at every prime power with its nonnegative logarithmic weight. Thus $B\Re L'/L(t,\chi)\le-A\zeta'/\zeta(t)+C\ell/2$. Consequently
$$
 P_\chi(1+u)\le \frac5{8u}+\frac{13}{16}\ell.
$$
Set $u=1/(5\ell)$, $R=1/(20\ell)$, $b=1+u\le9/8$. Then $(u+R)P_\chi(b)\le63/64$. A zero at distance $d=|1-\rho|\le R$ has $w=1-\Re\rho\in[0,R]$ and contributes at least $1/(u+R)$ by $(u+w)(u+R)-(u^2+2uw+d^2)\ge(u-R)(R-w)$. This excludes the closed disk.

**Integrated cost.** For any remaining zero let $H=u(2w+u)/d^2$. Its integrated contribution from 1 to $b$, divided by $u$ times its value at $b$, is
$$
 \frac{\tfrac12\log(1+H)}{u(w+u)/(d^2+2wu+u^2)}
 =\frac{2w+u}{2(w+u)}\,(1+1/H)\log(1+H).
$$
For fixed $d$, both factors increase in $w$ since $H>\log(1+H)$. At $w=d$ the ratio is $(1+d/u)\log(1+u/d)$. This decreases in $d$ by the same scalar inequality. Thus the ratio is at most $(1+R/u)\log(1+u/R)$. Sum by nonnegativity and restore the removed Euler factors and gamma term to get
$$
 \log\frac{|L(b,\chi)|}{|L(1,\chi)|}
 \le (u+R)P_\chi(b)\log5+u\ell
 \le \frac{63}{64}\log5+\frac15<\log6.
$$
Finally $|L(b,\chi)|\ge\prod_p(1+p^{-b})^{-1}=\zeta(2b)/\zeta(b)$. Since $2b\le9/4$, retaining 1 and 2 and integrating from 3 gives $\zeta(2b)>1+5/24+1/5>45/32$ by $2^{1/4}<6/5$ and $3^{1/4}<4/3$. Also $\zeta(b)\le1+5\ell<(45/8)\ell$. Division by six proves the claimed bound. This is local near 1. It neither gives the all-height strip of 003.01 nor controls a signed virtual divisor.

**Checks [theorem | independent_audit | finite_test].** The [rational tests](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L1350-L1374) bound $\log5$ between $8/5$ and $161/100$ and give $\log6>179/100$. They check the exponent ratios, the $63/64$ margin and the final constant. Three controls reject radius $1/(18\ell)$ for this fixed price, removing the integrated comparison factor, and dropping $\zeta(2b)$ while retaining the same numerical conclusion. The Hadamard and gamma inputs and the paper derivation require independent review.

**4. Erdős–Szemerédi** [theorem | unchecked | class] **PROVED-FULL.** Both clauses in `statements_only/statements_only/ErdosSzemeredi.lean:43–61` hold with their given constants if $A$ has distinct finite valuations at a single nonarchimedean place, with $B,C$ otherwise unrestricted subject to the original hypotheses. On $S=B\cup(A+B)$ draw all $|A||B|$ edges $b\to b+a$. At the level $v(a)$ they cross from one child to another in the tree of residue balls (parent relation $v(x-y)\ge v(a)$, child relation strict). Charge the endpoint in a smaller child, breaking ties arbitrarily. It is in a child of at most half its parent's size. Each vertex pays at most twice per such level since there is one eligible $a$. Thus
$$ |A||B|\le 2|S|\log_2 |S|\le4|A+B|\log_2(2N^2). $$
For $t=\log_2 N\ge16(n+1)^2$ from the tower, $N^{1/(n+1)}\ge2^{4\sqrt t}\ge t^2>4(1+2t)$. This gives the strict additive alternative. Distinct $h$-subsets have distinct sums by the unique least valuation after cancellation. For $a=|A|\ge h$, $\binom ah\ge(a/h)^h$ suffices for ManyTerms, and for $a<h$ a single repeated sum suffices. In both cases the given tower constant is at least $h^h$, as is immediate from its first exponent. [Checker lines 808–834](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L808-L834) test all 16,065 nonempty pairs from the first six powers of two and $\{0,\ldots,7\}$.

**4a. Repeated valuations and a translated center [implication | unchecked | class] PROVED-FULL.** The proof actually permits many repetitions. Fix any center $c$ in the field and one nonarchimedean place. Let $R$ count the distinct finite values of $v(a-c)$ for $a\in A$, and put $a_0=|A|$. The following sufficient conditions preserve the original constants.

- For ThreeSets it suffices that $R\ge a_0N^{-1/(2(n+1))}$. Choose one representative per finite level and subtract $c$. The resulting set has $R$ elements and its sum with $B$ translates into $A+B$. The edge bound thus gives $R|B|\le4|A+B|\log_2(2N^2)$. Here $N^{1/(2(n+1))}\ge2^{2\sqrt t}\ge t^2>4(1+2t)$ for $t\ge16(n+1)^2$, proving the strict alternative.
- For ManyTerms at the specified $h,n$ it suffices that $R\ge a_0^{1-1/(h(n+1))}$. The $h$-sums of the representatives translate by $hc$ into the full sumset. Their number is at least $(R/h)^h$, using one repeated sum if $R<h$. The original constant absorbs $h^h$.

For $A=\{1,\ldots,a_0\}\subset\mathbb Q$, $a_0\ge2$, every rational center and prime $p$ give $R\le\lfloor\log_p(a_0-1)\rfloor+2$. Indeed negative center valuation makes all levels equal. Otherwise levels are nonnegative and at most one point can lie at a level above that logarithm by taking differences. This explains why the sufficient test still leaves dense intervals to another argument.

**5. SkolemPositivity** [theorem | unchecked | instance] **PROVED-FULL.** Let $A_n=4\Re(3+4i)^n-5^n$, $u_n=A_n^2-48$. The characteristic roots are $1,25,15\pm20i,-7\pm24i$. Expanding the square gives constant 9 on $25^n$ and real-part coefficients −8 and 8 on the two conjugate pairs. The five dominant roots remain distinct under any positive stride since $(3+4i)/5$ has nonintegral rational trace $6/5$ and cannot be a root of unity. Thus on every residue progression the dominant part is the square, including for the archive period (uniqueness by independence of distinct exponential polynomials). For $n\ge1$ the Gaussian power is $3+4i\pmod5$ by idempotence, so $A_n\equiv7\pmod{20}$ and $u_n\ge1$. Yet $u_0=-39$. The six coefficients in ascending shift order are $(-9765625,10406250,-671375,31980,-1271,42)$ with initial list $(-39,1,2761,351601,7469241,16589281)$. Thus $H=16589281$ works in `IsRecurrence`, the constant coefficient is nonzero and each class has dominant degree zero. The sign threshold $m\ge1$ works for this input and all its period classes. This tests the distinction between the two decisions at `SkolemPositivity.lean:125–153`. [Checker lines 836–855](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L836-L855) also check the recurrence on 128 terms. The congruence controls the zero-margin phase where a strict continuous minimum is unavailable.

**6. C1 cosets** [implication | unchecked | class] **PROVED-FULL.** Let $Y_{\chi j}$ be the normalized polar sums approximating 1 to $\epsilon$ on $k$ good twists of one coset at all chosen shifts (`review_03_gpt_20261212.md:44–50,613,628`). For $\sum a_j=1$, $L=\sum |a_j|$, $\epsilon L<1$, the reverse triangle inequality gives
$$ k(1-\epsilon L)^2\le\sum_{\chi\text{ in coset}}\left|\sum_j a_jY_{\chi j}\right|^2 . $$
Other rows can be extended arbitrarily. On the 11 odd characters mod 23 with $Y_{\chi j}=\chi(2^j)$, $0\le j<11$, uniform weights give right side exactly 1 by orthogonality. On the formal near-pole samples $(1-10^{-10})^j$ the same filter allows all 11 rows for $\epsilon=10^{-9}$ ([Checker lines 789–805](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L789-L805)). Both are finite controls. Neither sample family measures actual residues.

**6a. A computable matrix criterion for the C1 count [implication | unchecked | class] PROVED-FULL.** Write $J$ for the number of shifts and $C=Y^*Y$ for the actual coset Gram matrix. For each $t>0$ set $s_t=\mathbf1^*(C+tI)^{-1}\mathbf1$. With $a=(C+tI)^{-1}\mathbf1/s_t$ one has $\sum a_j=1$ and
$$ \|Ya\|_2^2+t\|a\|_2^2=1/s_t,\qquad L\le\sqrt{J/(ts_t)}. $$
Consequently if $\sqrt{s_t}>\epsilon\sqrt{J/t}$, then
$$ k\le(\sqrt{s_t}-\epsilon\sqrt{J/t})^{-2}. $$
For $\epsilon>0$, a single lower bound $s_{K\epsilon^2J}>4/K$ would rule out $k\ge K$ for any $K>0$. This gives a concrete arithmetic objective, with the loss from coefficient size included. No estimate of that resolvent for the genuine polar sums is assumed. For the order-11 orthogonality test at $t=1$, $C=11I$ gives $s_1=11/12$, hence at most one exact row. For eleven identical near-constant rows $v$, the rank-one inverse gives $s_1=11-11(\sum v_j)^2/(1+11\sum v_j^2)\in(9/100,1/11)$ and the bound permits all eleven. Both values are checked at [lines 1340–1347](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L1340-L1347).

### CONDITIONAL / PARTIAL / NUMERIC

The new quartet region still contains Round 11's moving first quartet (`attacks/wave-20/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit.md:119–131,154–164`). To exclude $g=5$, bound every admissible integral complement. Height 13 separates only the recorded boxes. C1 needs a power saving for the **actual** filtered second moment uniformly over the relevant cosets, with $\epsilon L$ bounded away from 1. SC-04 needs arbitrarily late full-band estimates (`history/external-mining-20261212/five-bin/claims/cinna.md:48–57,145–150`). The translated sumset proof still needs a different argument for sets with too few levels at every center and place. The recurrence example gives no uniform decision or computable threshold over the archive input family. The character bound alone gives no polarized orbit estimate. The power 4.9 concerns the elementary bound for orders at least seven. No improvement over the full analytic literature is asserted.

### HUNCHES & UNEXPLORED BRIDGES

[conjecture | unchecked | instance] Condition the next simultaneous harmonic dual on one quartet in the new region. Price the remaining integer orbits against all rows together. The gain would have to survive movement of that quartet and the tail.

### FAILED / REFUTED / NEGATIVE REGISTER

No new general refutation. [Checker lines 858–886](../checks/astra63_w20_intake_google_sym_q_stability_check.py#L858-L886) rejected **10/10** controls. The four tightened trial edges (.16307, .31619, .11761, .52247) fail the corresponding fixed margins. This concerns these certificates only. Dropping proper powers changes $V_1$ to $2.63023115402830\ldots$. Lowering the square's constant by one fails at −1. A first difference loses normalization. Repeated valuation labels $1,3,5,7$ collide in pair sums. The positive tail misses the negative prefix, and changing 48 to 50 makes $u_1<0$.

### DO-NOT-REDO & KILL CRITERIA

If a new harmonic row rejects only a frozen fit, keep it as a diagnostic. If a shift filter spends its approximation margin, discard the count. If a Fourier estimate omits the growing band or takes moduli before summation, it cannot certify SC-04.

**Gate B, Lean 4.34.1.** Freeze the rational edge predicate, exact source-row mapping, strict endpoints, support and tail hypotheses. Prove checker soundness and coverage separately, then assemble the applications in Lean as in `Y/Interior/SlabSoundCore.lean:29–37,194–200`. A missing receipt is allowed by Google's `BUILD/check_assembly.py:245–255`. Require explicit per-shard type coverage if using split runs. Apply SI's own `wiki/PROTOCOL.md:59–63` with unchanged archive imports and exact `Statement`, no placeholder theorem use, both satisfier and dropped-hypothesis witnesses for fresh predicates, independent Gate A signatures and separate Gate B axiom, vacuity, alignment and circularity checks. A verified edge helper would still leave the arithmetic premises and bridge to the actual divisor. No Lean run or Gate B pass is claimed here.

The body SHA-256 below covers all UTF-8 bytes before the opening YAML fence, including the preceding blank line. Other digests cover complete files. The preflight records all full-file digests.

```yaml
completion_record:
  proved: "[implication | unchecked | class] For every integral symmetric strip divisor with central order five, the 39 specified spline bounds and Poisson sum below 33, every noncentral height exceeds .331. Quartets are forced in both X regions. All nonreal characters modulo f have |L(1)| > 1/(24 log f) and a zero-free closed disk of radius 1/(20 log f) about 1. [theorem | independent_audit | finite_test] Eight duals, 6,584 leaves, nine locks, 29 receipt types, 56/56 controls rejected."
  open_assumptions: "Prior arithmetic observations are inputs. The moving first quartet survives. No all-leaf, four-dimensional anchor or Lean replay. No C1 arithmetic saving or arbitrarily late SC-04 sequence."
  hunches: "Price the coupled integer complement of a moving quartet. Test exponent sign changes only with proved ordering and tails."
  refuted: "At d891d0d7 the stock q=9 repository checksum manifest fails on 22 files with the cover. The original frozen 84 identities survive the documented normalization. Curator row proposed only."
  do_not_redo: "Reject frozen-fit exclusions, omitted tails, signed-mass shortcuts, unmatched shard types and unsupported transfers from product noise to cyclic groups."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM — smaller feasible region, quantitative cube result, nonreal character estimates and a packaging qualification."
  audit_needed: "Review the analytic error and orbit proof, observational inputs, quarter deficit, character and valuation proofs and the SI specification bridges independently."
  next_attack: "Certify a joint bound on the remaining integer orbits throughout each allowed first-quartet cell."
  deliverables_sha256:
    report_body: "attacks/wave-20/astra63_w20_intake_google_sym_q_stability_and_frontier_drops.md b4849e4f7031d271bd99d37af87c209b7f36d7bed717ea40bb3be11caa12daf7"
    verifier: "attacks/checks/astra63_w20_intake_google_sym_q_stability_check.py 12457b2adab8c869fe6aaac20d01f981d535a7bf9b6384e93d489fb6c72b1833"
    queue: "attacks/wave-20/external_math_drops_ingestion_queue.md deabcbc1169b028df9f946e654597fde078edaff8c8850c0e13605f5cc215e5f"
```
