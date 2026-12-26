# Serious Integers

**Can one theory of the integers explain all [41 number-theory statements](statements_only/statements_only/) in Levent Alpöge’s Lean archive?** The question is open. We work backwards from the precise bounds, looking for arguments that carry from one problem to another.

[Explore an open question](QUESTIONS.md) · [Verify a result](VERIFY.md) · [Try a prompt in a fresh chat](METHODS.md#try-it-in-a-fresh-chat) · [Start with Lean 4](LEAN.md)

A reference, a missing hypothesis or a counterexample can change the argument. [Comment on an issue](https://github.com/artuskg/serious-integers-public/issues) or [share a finding](CONTRIBUTING.md). No fork required.

[Results ledger](RESULTS.md) · [Reproduce examples](REPRODUCE.md) · [Paper bounds and open steps](#paper-bounds-and-open-steps) · [Claim index](CLAIMS.md) · [Machine index (`llms.txt`)](llms.txt)

## What counts as a solution?

<!-- BEGIN:GENERATED_STATUS -->
[Status by statement](STATUS.md) tracks these totals. Gate C allows only accepted Tier-1 Lean 4.34.1 imports. Gate D allows no external imports.

| Evidence | Canonical anchors | Whole files |
| --- | --- | --- |
| **Gate C · kernel** | **1/6** (ERH) | **2/41** (Row 20, Row 27) |
| **Gate C · inclusive paper** | **1/6** | **3/41** (Row 20, Row 27 kernel-compiled; Row 31 paper-qualified under Tier-1 with open arithmetic, Lean and import obligations) |
| **Gate D** | **0/6** | **0/41** |

**39/41** files still lack whole-file kernel proofs. **38/41** are outside the paper tally. `CONDITIONAL-PREPRINT` deductions (Row 22, Row 23) earn **0** closure credit.
<!-- END:GENERATED_STATUS -->

**Row 20 · [ExtendedRiemannHypothesis.lean](statements_only/statements_only/ExtendedRiemannHypothesis.lean).** [`direct_erh`](attacks/wave-20/FIVE_BIN_FRONTIER.md?plain=1#L631-L643) proves the exact statement for regularized Dedekind zeta functions using Tier-1 zero location, continuation, boundary nonvanishing and nonzero residue. A proof without these imports remains open.

[How we work](METHODS.md) distinguishes Lean checks, computations and paper arguments. Family counts describe internal AI review, including the originating family.

## Results you can check

### Why does the four-term equation skip eight?

The [four-term bound](statements_only/statements_only/FourTermEquation.lean#L22-L28) starts at seven and excludes eight. Here is a way to see why. For $\lambda^4=2$, take

$$
x_0^2+x_2^2=-\lambda x_1x_3,\qquad x_1^2+x_3^2=-\lambda x_0x_2.
$$

These quadrics cut out a smooth genus-one curve on $x_0^8+x_2^8=x_1^8+x_3^8$. Multiples of an explicit point of infinite order give unbounded projective height over **one fixed number field**, even after excluding every pairwise cancellation. This disproves the extension to eight. The stated range remains open.

After a coordinate change over an algebraic closure, this is one of the 384 exceptional octics in [Sutherland’s `LowGenusFermatCurves` listing](notes/why-eight.md#where-this-curve-fits-in-the-classification). At every prime above 2, $e=v(2)=4v(\lambda)$. The separate `OcticEqualSums` statement requires some $e=1$, so there is no contradiction.

[Follow the proof](notes/why-eight.md) or [check the identities and doubling calculation](REPRODUCE.md). You can also verify the [1,029 integral nonplanar sextics on the Fermat septic](REPRODUCE.md#the-fermat-septic) and the [conditional Lean deduction of sharp Szpiro from two abc hypotheses](REPRODUCE.md#two-abc-hypotheses-imply-sharp-szpiro).

### Crossed wires · Rate one without finite attainment

Take $n\ge1$ copies of the cluster tensor, $N=2^n$. Four Laurent-polynomial maps on the original sites must produce [one unassisted crossed block](attacks/wave-24/repro/wires/rate.md) of positive dimensions $A,B,A,B$. After summing, the negative powers vanish and the constant term pairs opposite sites.

[Lean 4.34.1 verifies](attacks/wave-24/repro/wires/RateJets.lean#L778-L787) the following rate over every characteristic-zero field $K$, including $\mathbb Q$. The [three-family paper proof](attacks/wave-20/ACTIVE_ERRATA.md?plain=1#L959) covers number fields.

$$
R_K=\sup_{(n,A,B)\,\text{realizable}}\frac{\log_2(AB)}{2n}=1.
$$

[The construction](attacks/wave-24/repro/wires/RateJets.lean#L711-L712) realizes $A=B=2^m$ at $n=m+k$ when $m<2^k$. Taking $m=k^2$ for $k\ge5$ gives scores $k/(k+1)$ tending to one.

On paper, Theorem 1.16 gives $A+B\le N+1$, hence [Corollary 1.17(i)](attacks/wave-24/repro/wires/rate.md#every-finite-score-is-strictly-smaller) gives $AB\le N(N+2)/4<N^2$. **Every finite score is below one.** The finite optimum is open. Is the maximum product $\Theta(N^2)$? Must it be $o(N^2)$?

[Finite certificates](attacks/wave-24/repro/wires/finite.md) check interpolation determinants for $159\times32$ at eight copies and $271\times64$ at nine. The rational blocks use a separate paper argument. This problem lies outside the 41 files.

### Row 09 · Ten clauses reduce to one field count

[Lean 4.34.1 proves](attacks/wave-24/repro/fields/Row09MasterReduction.lean#L803-L826) `ClassGroupsAndFields.Statement ↔ SquarefreeHigh`. The [combined check](attacks/wave-24/repro/fields/findings.md) covered 292 declarations with zero disallowed axioms.

**`SquarefreeHigh` remains open.** For integers $d\ge3$, $g\ge0$ and positive squarefree $m$, count degree-$d$ subfields of a fixed algebraic closure of $\mathbb Q$ whose discriminant primes divide $m$. Prove finiteness and a bound of $C(d,g)m^{1/(g+1)}$ with the [exact five-exponential constant](statements_only/statements_only/ClassGroupsAndFields.lean#L129-L138).

For $d\le2$, [four unconditional bounds](attacks/wave-24/repro/fields/Row09MasterReduction.lean#L655-L706) cover ramification support, discriminant multiplicity, nearly linear counting and Malle’s upper bound. At $d=3$, [`Unconditional44C`](attacks/wave-24/repro/fields/Unconditional44C.lean) proves the last two.

Lean transfers general support bounds to [Malle’s bound](attacks/wave-24/repro/fields/SupportToMalle.lean#L95-L103) and, by [Kummer theory](attacks/wave-24/repro/fields/R09CGT.lean#L528-L539), to $\ell$-torsion for $\ell>0$ with constant $C((d+1)\ell,g)$. Low-degree support alone does not suffice.

## Reproduce the checks

From the repository root, use Python 3.10 or later with assertions enabled. The [reproduction bundle](attacks/wave-24/repro/README.md) includes the [Lean replay driver](attacks/wave-24/repro/replay.py), the [determinant verifier](attacks/wave-24/repro/wires/check_minors.py) and [cubic 2-torsion checks with two negative controls](attacks/wave-24/repro/cubic_two/environment.txt).

```sh
cd attacks/wave-24/repro
python3 -IBS replay.py --dry-run
python3 -IBS wires/check_minors.py | diff -u wires/check_minors.expected.txt -
python3 -B cubic_two/check.py
python3 -B cubic_two/check_edges.py
```

The dry run checks inventory without running Lean. The determinant comparison should print nothing. Both cubic checks should exit zero. They test arithmetic and boundary cases only. [Replay `wires` and `fields`](attacks/wave-24/repro/README.md#kernel-replay-instructions) with pinned Mathlib in separate fresh build directories.
The packaged driver awaits its first independent end-to-end kernel run. Rows 27 and 31 are **source only** here because external interfaces are missing. [Paper proofs and exact checks](attacks/wave-24/PROOFS.md) have separate scopes.

## Paper bounds and open steps

Some links below lead to review summaries. Only the stated parts can be checked from the accompanying files.

### Ordinary 2-torsion in cubic fields

For every cubic field $F$ of absolute discriminant $D$, [Theorem 1](attacks/wave-24/repro/cubic_two/manuscript.md?plain=1#L1-L7) bounds the number of classes killed by two in the ordinary ideal class group of its maximal order, including the identity.

$$
|\mathrm{Cl}(\mathcal O_F)[2]|\le 2^{2^{700000}}D^{137/500},\qquad 137/500=0.274.
$$

The proof uses a local root label to recover the first binary digits of an integral coordinate. Paying for a few more digits forces separation on an elliptic curve and improves the final count. [Three-family paper review](attacks/wave-24/repro/cubic_two/verification.md) found no gap in the theorem. Formal verification and human peer review remain open.

The [comparison](attacks/wave-24/repro/cubic_two/manuscript.md?plain=1#L279-L298) with $0.278433742656\ldots+\varepsilon$ is qualified. A separate check confirmed the formulas in [arXiv v1](https://arxiv.org/abs/1701.02458v1). The journal PDF returned HTTP 403 and remains unchecked. The astronomically large constant gives no effective crossover. We make no priority claim.

### Class groups and the quarter-power barrier

Let $D$ be the absolute field discriminant and $h_3$ the size of the 3-torsion in the ordinary class group of the maximal order. [Chan–Koymans, Theorem 1.1 and §4](https://arxiv.org/html/2505.00611v1) give the quadratic exponent $\kappa+\varepsilon$ with $\kappa\approx0.3193075884$.
Our [two-family paper review](attacks/wave-20/ACTIVE_ERRATA.md?plain=1#L933-L934) records $h_3\le C D^{0.31930758839}$ with $C=2^{2^{74}}$ in degree two and $2^{2^{75}}$ in degree three. We claim neither priority nor a Lean proof here.

Allow ramification at a set $S$ of $s$ finite primes and at infinity. For $d\ge1$, a [paper bound](attacks/wave-20/ACTIVE_ERRATA.md?plain=1#L986-L987) counts at most $d\,2^{(d-1)s}$ embedded degree-$d$ fields **with nilpotent normal closure**.

Let $N_3(S)$ count all supported embedded cubics and $R$ be the maximum ordinary 3-rank of a supported quadratic field (zero if none). The [paper comparison](attacks/wave-20/ACTIVE_ERRATA.md?plain=1#L989-L990) gives $\tfrac32(3^R-1)\le N_3(S)$.
Taking $S$ to be the primes dividing $D$, the $g=3$ cubic support bound would force $h_3\ll D^{1/4}$ for quadratics. The transfer from $0.31930758839$ reaches only $g\le2$.

### What remains for Rows 27 and 31

The [ledger](STRENGTH_LEDGER.md) records conditional paper deductions for all three polynomial-value clauses and all ten recurrence clauses under Vojta hypotheses.

<details>
<summary>Row 27 · Polynomial values, fixed curves and the double cusp</summary>

**Row 27 · [PolynomialValues.lean](statements_only/statements_only/PolynomialValues.lean).** [`R27.lean`](attacks/wave-24/repro/values/R27.lean#L868-L903) separates the pencil and cover obligations. [`Split55.lean`](attacks/wave-24/repro/values/Split55.lean#L1290-L1296) discharges `ResolvePlane` for fixed curves. The kernel-checked implication still assumes `TVSpec` (truncated Vojta), `Geometry` and `RemainingCounts`.

For the double cusp $(x^2-y^3)^2+y$ on $\mathbb Z^2$, [`R27Cusp56.lean`](attacks/wave-24/repro/values/R27Cusp56.lean#L629-L646) bounds **distinct values** of magnitude at most $N$ by $20\cdot2^{56}N^{7/8}$ for $N\ge8^{64}$.

[`R27Cover56.lean`](attacks/wave-24/repro/values/R27Cover56.lean#L283-L298) repairs the cut under `SurfaceInput` and fixed-curve resolution. The surface with big log canonical bundle, integral reduction, normalized heights and general counts remain open. Both [later modules](attacks/wave-24/repro/values/findings.md) have separate kernel replays with qualified specification review. [Three further replays](attacks/wave-20/ACTIVE_ERRATA.md?plain=1#L1085-L1087) cover a conditional height comparison, a norm-form sieve and a count-or-width alternative. The model construction and general counting argument remain open. [External theorem admission](attacks/wave-20/ACTIVE_ERRATA.md?plain=1#L1070) is pending.

</details>

<details>
<summary>Row 31 · Recurrences and the missing uniform cutoff</summary>

**Row 31 · [SkolemPositivity.lean](statements_only/statements_only/SkolemPositivity.lean).** Lean discharges the [phase tests](attacks/wave-24/repro/skolem/Persistence.lean#L10484-L10485). A direct alternative to the open `ArithmeticCharts` requires [one total computable cutoff](attacks/wave-24/repro/skolem/Persistence.lean#L12555-L12557) $B$ making the test false at $(B(d),m)$ for every live input $d$ and every $m>B(d)$.

[`R31Effective.lean`](attacks/wave-24/repro/skolem/R31Effective.lean#L354-L365) describes conditional descent. [`R31Expand56.lean`](attacks/wave-24/repro/skolem/R31Expand56.lean) treats initial lists and transitions for prepared replies. [Independent kernel and specification checks](attacks/wave-24/repro/skolem/findings.md) are pending for this work.

[Paper review](attacks/wave-20/ACTIVE_ERRATA.md?plain=1#L1042-L1044) supports Goal B for a fixed four-line family under positive solver and encoding assumptions. For Goal A, under its solver and input bounds, only the geometry and height/contact estimates for descent with the projective projection retained passed review.

The Gate C approach still needs an admitted effective Vojta solver and one recursive procedure to realize every reachable request (`Problem.Encoded`), handle every proper cut and positive intercept, and prove hit coverage and strict descent for every child.

</details>

### Entropy, twists and the cost of exceptional sets

**Row 19 · Sum-product.** On injective affine $r$-bit cubes avoiding zero, [rare large-prime valuation tails](attacks/wave-24/affine_cube_tails.txt) carry more than $(3/5-3/(8192m))r$ bits for $m=n+1$, $n\ge0$. The [conditional row entropy estimate](attacks/wave-24/affine_cube_entropy.txt) requires fixed coordinate assignments and last supports of size at most six. Both paper results use the linked number-field and tower size hypotheses. General sum-product remains open.

<details>
<summary>49-U · Five blocks and the limits of posterior scoring</summary>

**[49-U · Five-block ceiling](attacks/wave-20/ACTIVE_ERRATA.md?plain=1#L1027-L1028).** Start with five disjoint fair blocks of $2^{2000}$ bits, an empty prefix and one clean total. In the unsigned uniform product frame, any score valid for every first-word posterior has mean at most $0.927243442h$ at $j=2$, $w=0.1385420$, where $h$ is the probability all five counts are central. Uniform retuning costs $>0.335584029$ for every integer $Q\ge2$.

[Directed intervals](attacks/wave-20/ACTIVE_ERRATA.md?plain=1#L993) verified 86/86 reported digits. [Two families](attacks/wave-20/ACTIVE_ERRATA.md?plain=1#L1068) checked the combined numerical claim. The obstruction does not cover signed frames, leakage or unrestricted decoding.

</details>

<details>
<summary>Cubic twists · A uniform expectation bound</summary>

**[Cubic twists · T-I](attacks/wave-20/ACTIVE_ERRATA.md?plain=1#L940-L944).** For fixed $c_0>0$ and integers $X\to\infty$, put $L=\log X$. Choose $M\ge c_0X/L$ distinct pairs $(p,w)$ with $X\le p<2X$ prime and $w$ a primitive cube root modulo $p$. Fix two ternary labels per pair before drawing $\lfloor L/(3\log3)\rfloor$ distinct primes $1\bmod9$ uniformly in order from $[L^2,2L^2]$.

The [excess collision bound](attacks/wave-20/FIVE_BIN_FRONTIER_FULL.md?plain=1#L4130-L4138) is uniform, $0\le\mathbb E(J_9-J_0)\le\varepsilon_{c_0}(X)M^2$, with ineffective $\varepsilon_{c_0}(X)\to0$. Two-family paper review covers T-I only in this deduction. E940–944 leave T-II–T-IV qualified pending balance, simultaneous selection and split-prime window estimates.

</details>

<details>
<summary>From heights to cubic fields · Why the constant matters</summary>

**[From heights to cubic fields · E966](attacks/wave-20/ACTIVE_ERRATA.md?plain=1#L966-L967).** Either specified degree-one Vojta inequality, effective or truncated, gives $N_3(S)=O(m^{1/4})$ on paper for $m=\prod_{p\in S}p$. The implied constant is uncontrolled.

[Enlarging a proper exceptional set](attacks/wave-20/ACTIVE_ERRATA.md?plain=1#L1016-L1017) can preserve the hypotheses. This padding obstructs monotone extraction of the required constant from arbitrary witnesses. The target `P*` for the occupied bins, $9e_4+\tfrac32\,3^{81}\le T_5(2^{16819})$, remains `NOT_ESTABLISHED`. Neither refutation nor independence follows.

</details>

## Find the evidence

[Status by statement](STATUS.md) · [Numbered results](RESULTS.md) · [Reproduce examples](REPRODUCE.md) · [Claim index](CLAIMS.md) · [Original statements](statements_only/statements_only/) · [Research index](wiki/INDEX.md) · [Detailed evidence](STRENGTH_LEDGER.md) · [Corrections](attacks/wave-20/ACTIVE_ERRATA.md) · [License](LICENSE) · [`llms.txt`](llms.txt)
