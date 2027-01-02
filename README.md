# Serious Integers

**Forty-one theorems of number theory, stated in Lean with every constant written out. What do they share, and what do their proofs cost?**

On 7 December 2026 Levent Alpöge announced [41 statements](statements_only/statements_only/) as Lean files: abc over $\mathbb Q$ and over number fields, Vojta, Szpiro, effective Mordell and Faltings, Bombieri–Lang, Shafarevich, Bogomolov–Miyaoka–Yau, Skolem, class groups, the extended Riemann hypothesis, Artin holomorphy and Zilber–Pink. Lean proofs of all 41 were released five days later. A [readable edition](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/d4095ece07abc1a29b3b774a14932f72dc158b13) and a [shorter rewriting](https://github.com/lsernau/abc-lean) are public. Those proofs are not ours, and nothing here takes credit for them.

This repository is a separate project with its own question. **Is there one theory of the integers behind all 41?** That question is open. We work backwards from the exact statements, looking for arguments that carry from one problem to the next. Since the proofs appeared we also measure their central mechanism: what it costs, where it stops, and how many of the 41 it explains.

So far: ceilings that show where that mechanism stops, a map of how the 41 depend on a handful of inputs, Lean proofs of one equivalence and, from external theorems, of two whole statements, and sharp results with checks you can run yourself. All of it sits on a [public ledger](STRENGTH_LEDGER.md) that also records what failed.

The mathematics here was written with AI models. Every result says how it was checked: by the Lean 4.34.1 kernel, by an exact computation, or on paper with review by independent models. **We claim no human peer review for any result here.** Checking one is the most useful thing a visitor can do.

[Contributions](#contributions) · [Verify a result](VERIFY.md) · [Explore an open question](QUESTIONS.md) · [Reproduce the checks](#reproduce-the-checks) · [Where to explore](#where-to-explore)

A reference, a missing hypothesis or a counterexample can change the argument. [Comment on an issue](https://github.com/artuskg/serious-integers-public/issues) or [share a finding](CONTRIBUTING.md). No fork required.

## At a glance

- **[A ceiling on the carry mechanism.](#the-carry-ceiling-at-one-prime)** The published abc proof draws its strength from a ratio $D/j$ in a Witt-vector construction of depth $m$. Lowering the tower in its constant along that route needs the ratio to grow like a power of $m$. For a structured class of polynomials it obeys $D/j\le\frac{15(p-1)}{p+15}+\frac{58}{3}\lfloor\log_2 m\rfloor$. Paper, with Lean 4.34.1 on fixed interfaces.
- **[A wall at two.](#number-fields-and-the-wall-at-two)** For abc uniformly over all number fields, two-centre schemes cannot bring the coefficient of the discriminant below 2. Paper.
- **[Twenty-eight of forty-one.](#twenty-eight-statements-from-four-inputs)** On paper, 28 of the statements follow whole from four named inputs, and 24 from three of them. A forecast of the architecture, and no count of proofs.
- **[Ten clauses, one count.](#row-09-ten-clauses-reduce-to-one-field-count)** Lean proves the statement on class groups and fields equivalent to one open bound on number fields.
- **[Why eight is excluded.](#why-does-the-four-term-equation-skip-eight)** An explicit curve with a point of infinite order on $x_0^8+x_2^8=x_1^8+x_3^8$, over one fixed number field. Proof with exact checks.
- **[Rate one, never attained.](#crossed-wires-rate-one-without-finite-attainment)** $R_K=1$ in Lean over every field of characteristic zero, while $AB\le N(N+2)/4<N^2$ at every finite size on paper.
- **[Cubic 2-torsion.](#ordinary-2-torsion-in-cubic-fields)** $\lvert\mathrm{Cl}(\mathcal O_F)[2]\rvert\le 2^{2^{700000}}D^{137/500}$ for every cubic field. Paper.

## How to read the evidence

- **Lean.** The Lean 4.34.1 kernel checked the theorem named. Read its type: an implication leaves its premises to be established, and we say which external theorems a proof uses.
- **Computation.** An exact calculation, with the script to rerun it.
- **Paper.** A written proof that two or three independent AI model families checked, the originating one included. Models can share a mistake.

None of these labels means human peer review. [How we work](METHODS.md) says what to check in each case, and the [status page](STATUS.md) counts every claim by how it was checked, the ones we refuted ourselves included. We number the statements as Rows 01 to 41, in the alphabetical order of [their files](statements_only/statements_only/).

## How far the mechanism goes

The published proofs pay for their generality with enormous constants. This section asks how much of that price the method itself forces.

### The carry ceiling at one prime

The [rational abc statement](statements_only/statements_only/AbcInequalityRationals.lean#L17-L40) says that for every $n\ge0$ and all coprime positive integers with $a+b=c$,

$$
c\le 2^{2^{2^{12n+90}}}\,\mathrm{rad}(abc)^{1+1/(n+1)}.
$$

The constant is a tower of height three. Is the tower forced? Nobody knows that for all proofs. We can say what the published mechanism allows.

That proof builds an auxiliary polynomial in the coordinates of Witt vectors at one prime $p$, to a depth $m$. Two integers control it, a degree $D$ and a margin $j$, with $M=D+j$. A lower tower along this route needs the ratio $D/j$ to grow like a power of $m$. The published construction takes $m=2^\ell$, $D=512(\ell+3)$ and $M-D=2900$, a ratio of order $\log m$. Our ceiling says that the logarithm is all there is, for the following class.

**Statement.** Let $m,D\ge1$ and $0\le j<D$ be integers, $M=D+j$, and $p\ge\max(7,m)$ a prime. Let $P$ be a nonzero polynomial over an algebraic closure of $\mathbb F_p$ in the Witt slots $0,\dots,m$, slot $i$ having weight $p^i$, of total weight at most $p^mM$. For independent generic $U$ and $w$, suppose that $u_0^{p^m(D-\min(kD,kM))}P([c]+_WU^kw)$ is Laurent regular for $c=0,1$ and $k=\pm1,\pm2,+5$. Then $j>0$ and

$$
\frac Dj\le\frac{15(p-1)}{p+15}+\frac{58}{3}\lfloor\log_2 m\rfloor.
$$

The first term is below 15, so a ratio $D/j\ge t+2$ forces $m>2^{(3(t+2)-45)/58}$: a depth exponential in $t$. The ledger records this consequence for $5\le r<p$, $t\ge0$ and $j/D+96/r\le1/(t+2)$.

**How it was checked.** The proof is on paper, confirmed on this class by a second model family. In Lean 4.34.1, two standalone developments verify the ceiling on fixed interfaces. One of them starts from a certificate interface, `Raw.Start`, and not from the polynomial $P$. A third development carries the step from the regularity tests to that interface. It is accepted with one qualification: it inherits six `implemented_by` overrides from Lean’s own `Init` library and adds none across 10,818 new declarations. The Lean text does not construct the Witt input, treats one slack term as external, and contains neither a transfer to the published theorem nor a uniform choice of the prime. These three belong to the twelve standalone Lean 4.34.1 developments that the [ledger](STRENGTH_LEDGER.md#01-live-post-reset-scorecard-ungameable-5-column-board) records as certified.

**What it leaves open.** The ceiling ends a search. It is no impossibility theorem: the full bridge to the published proof and an unrestricted statement about lowering the tower are open.

### The harmonic ceiling

For the family that the published Lean text itself defines, `IsAuxiliary`, a paper proof gives for every nonzero member under the clearance conditions

$$
D\le\Bigl(\frac Tb+B\,H_{m-1}\Bigr)\,j,
$$

where $H_{m-1}$ is the harmonic number and $T$, $b$, $B$ come from those conditions (this $B$ is not the coefficient $B$ of the next section). So the best ratio $\rho(m)$ at depth $m$ satisfies $\rho(m)\le C\log(m+2)$, for $p\ge m$ and $3\le r<p$ in the ledger’s notation. Isolated primes $p<m$ are open, and the sharp constant is not determined. This result is on paper only, confirmed by a second model family.

### Number fields and the wall at two

Over number fields there are two coefficients to pay. For $x\ne0,1$ in a number field $F$ of degree $d$, write $h(x)$ for the absolute logarithmic height, $R(x)$ for the [logarithmic radical](statements_only/statements_only/AbcInequalityFields.lean#L17-L21) of $x$ and $1-x$, and $\delta_F=\log\lvert\mathrm{disc}(F)\rvert/d$. A *uniform pair* $(A,B)$ is an inequality

$$
h(x)\le A\,R(x)+B\,\delta_F+C\,(1+\log d)^E
$$

that holds for every number field and every $x$, with $C$ and $E$ independent of the field. The published proofs give two such pairs with $\varepsilon=1/(n+1)$: $(1+\varepsilon, 2^{18n+40})$ with $E=2^{6n+31}$, and $(2+\varepsilon, 2+\varepsilon)$ with $E=2^{22}$. Every point of the segment between them follows. The diagonal pair $(1+\varepsilon,1+\varepsilon)$ is known at fixed degree only.

We have four results on paper, each confirmed by a second model family and none in Lean.

- **The frontier is one number.** A uniform pair $(A,B)$ gives $(B',B')$ for every $B'>B$. With the published pairs, the frontier $A\mapsto\inf B$ is therefore a single number $B^\star\in[1,2]$ for all $A>B^\star$.
- **A wall at two.** Two-centre schemes, in the sense defined in the proof, have $B\ge2$ at every depth, and the bound is sharp. The ledger records “$B^\star=2$ is the wall of interpolant proofs” for one named class: arguments that apply a product formula to a function on the jet space of $x$, or of a point above $x$ on a cover, at primes $p\to\infty$, and charge tame ramification at generic points. It is no statement about all proofs.
- **What a step costs.** The threshold $\theta$ of the tangent over $F$ has the floor $\theta\ge3B/2$, and a certified interpolation step of depth $m$ costs $2m\cdot\delta$ or $(m+\tfrac12)\cdot\delta$, according to the form of the certificate.
- **One explicit point below the segment.** Two published theorems imply the pair $(60/31, 5760)$ with $E=2^{22}$. Its Lean statement is not accepted yet.

We found no uniform pair with $B<2$, no countermodel, and no floor above one. $B^\star$ may lie anywhere in $[1,2]$.

**Where to read these.** The [ledger](STRENGTH_LEDGER.md#01-live-post-reset-scorecard-ungameable-5-column-board) states each ceiling with its scope and its open ends. The written proofs and the Lean sources behind this section are not in the repository yet. Today you can read these statements here, and you cannot yet replay them.

## How the 41 statements hang together

### Twenty-eight statements from four inputs

The published proofs return again and again to one mechanism: polynomials that must vanish on Witt vectors at a single prime, chosen uniformly. We traced what each of the 41 statements takes from it.

On paper, 28 of the 41 follow whole, with their printed constants, from four inputs. Three are estimates taken from the published development: an integer vanishing estimate at one uniformly selected prime (U), an earlier threshold estimate in its derivation (V), and the vanishing estimate over fields (C). The fourth, (F+), is a sharper abc inequality over number fields. It is a hypothesis and no theorem. Without (F+) the count is 24.

This is a forecast of how the statements depend on each other. It is no count of proved statements, and it moves none of the totals [below](#where-our-own-proofs-stand). A second model family confirmed the implications. A third read them and refuted nothing, with these qualifications: the computations on the declaration graph were not reproduced, the passage between the two Lean projects was not type-checked, U and V are assumed and not re-proved, and the consistency of the inputs with each other is not established. The record is in the [ledger](STRENGTH_LEDGER.md#01-live-post-reset-scorecard-ungameable-5-column-board). As with the ceilings, the supporting reports are not in the repository yet.

### Row 09: ten clauses reduce to one field count

[Lean 4.34.1 proves](attacks/wave-24/repro/fields/Row09MasterReduction.lean#L803-L826) `ClassGroupsAndFields.Statement ↔ SquarefreeHigh`. The [combined check](attacks/wave-24/repro/fields/findings.md) covered 292 declarations with zero disallowed axioms.

**`SquarefreeHigh` remains open.** For integers $d\ge3$, $g\ge0$ and positive squarefree $m$, count degree-$d$ subfields of a fixed algebraic closure of $\mathbb Q$ whose discriminant primes divide $m$. Prove finiteness and a bound of $C(d,g)m^{1/(g+1)}$ with the [exact five-exponential constant](statements_only/statements_only/ClassGroupsAndFields.lean#L129-L138).

For $d\le2$, [four unconditional bounds](attacks/wave-24/repro/fields/Row09MasterReduction.lean#L655-L706) cover ramification support, discriminant multiplicity, nearly linear counting and Malle’s upper bound. At $d=3$, [`Unconditional44C`](attacks/wave-24/repro/fields/Unconditional44C.lean) proves the last two.

Lean transfers general support bounds to [Malle’s bound](attacks/wave-24/repro/fields/SupportToMalle.lean#L95-L103) and, by [Kummer theory](attacks/wave-24/repro/fields/R09CGT.lean#L528-L539), to $\ell$-torsion for $\ell>0$ with constant $C((d+1)\ell,g)$. Low-degree support alone does not suffice.

### Rows 20, 27 and 31 in Lean

Two whole statements are proved in Lean from accepted external theorems. The [proof record](STRENGTH_LEDGER.md#11-whole-file-proof-receipts) lists the replays and their axioms.

**Row 20 · [ExtendedRiemannHypothesis.lean](statements_only/statements_only/ExtendedRiemannHypothesis.lean).** `direct_erh` proves the exact statement for regularized Dedekind zeta functions using external zero location, continuation, boundary nonvanishing and nonzero residue.

**Row 27 · [PolynomialValues.lean](statements_only/statements_only/PolynomialValues.lean).** [`viaHeight82` and `viaFibre82`](attacks/wave-24/repro/values/gatec82/R27GateC82Bind.lean#L13-L17) prove the unmodified statement from one external theorem, the truncated height inequality `OAI.NumberTheory.Vojta.truncated_height_inequality`. The replay covered 1,451 modules. Separately, and with no hypothesis, Lean bounds the double cusp $(x^2-y^3)^2+y$ on $\mathbb Z^2$: it takes at most $20\cdot2^{56}N^{7/8}$ [distinct values](attacks/wave-24/repro/values/R27Cusp56.lean#L629-L646) of magnitude at most $N$, for $N\ge8^{64}$. The [specification review](attacks/wave-24/repro/values/findings.md) of that file is qualified. All Row 27 files are source only in this repository, because the external interfaces are not bundled.

A proof of either row without these imports remains open.

**Row 31 · [SkolemPositivity.lean](statements_only/statements_only/SkolemPositivity.lean).** Lean discharges the [phase tests](attacks/wave-24/repro/skolem/Persistence.lean#L10484-L10485). The second input, `ArithmeticCharts`, is open. A direct alternative requires [one total computable cutoff](attacks/wave-24/repro/skolem/Persistence.lean#L12555-L12557) $B$ making the test false at $(B(d),m)$ for every live input $d$ and every $m>B(d)$. On paper, with three-family review, all ten clauses follow from an effective Vojta hypothesis.

Lean also derives the sharp Szpiro statement [from two abc statements](REPRODUCE.md#two-abc-hypotheses-imply-sharp-szpiro). Both premises stay visible in its type.

## Sharp results you can check

These stand on their own. Each links the file that carries it, and most come with a check to run.

### Why does the four-term equation skip eight?

The [four-term bound](statements_only/statements_only/FourTermEquation.lean#L22-L28) starts at seven and excludes eight. Here is a way to see why. For $\lambda^4=2$, take

$$
x_0^2+x_2^2=-\lambda x_1x_3,\qquad x_1^2+x_3^2=-\lambda x_0x_2.
$$

These quadrics cut out a smooth genus-one curve on $x_0^8+x_2^8=x_1^8+x_3^8$. Multiples of an explicit point of infinite order give unbounded projective height over **one fixed number field**, even after excluding every pairwise cancellation. This disproves the extension to eight. The stated range remains open.

After a coordinate change over an algebraic closure, this is one of the 384 exceptional octics in [Sutherland’s `LowGenusFermatCurves` listing](notes/why-eight.md#where-this-curve-fits-in-the-classification). At every prime above 2, $e=v(2)=4v(\lambda)$. The separate `OcticEqualSums` statement requires some $e=1$, so there is no contradiction.

[Follow the proof](notes/why-eight.md) or [check the identities and doubling calculation](REPRODUCE.md#why-eight). We make no priority claim.

### Crossed wires: rate one without finite attainment

Take $n\ge1$ copies of the cluster tensor, $N=2^n$. Four Laurent-polynomial maps on the original sites must produce [one unassisted crossed block](attacks/wave-24/repro/wires/rate.md) of positive dimensions $A,B,A,B$. After summing, the negative powers vanish and the constant term pairs opposite sites.

[Lean 4.34.1 verifies](attacks/wave-24/repro/wires/RateJets.lean#L778-L787) the following rate over every characteristic-zero field $K$, including $\mathbb Q$. The [three-family paper proof](attacks/wave-20/ACTIVE_ERRATA.md?plain=1#L959) covers number fields.

$$
R_K=\sup_{(n,A,B)\,\text{realizable}}\frac{\log_2(AB)}{2n}=1.
$$

[The construction](attacks/wave-24/repro/wires/RateJets.lean#L711-L712) realizes $A=B=2^m$ at $n=m+k$ when $m<2^k$. Taking $m=k^2$ for $k\ge5$ gives scores $k/(k+1)$ tending to one.

On paper, Theorem 1.16 gives $A+B\le N+1$, hence [Corollary 1.17(i)](attacks/wave-24/repro/wires/rate.md#every-finite-score-is-strictly-smaller) gives $AB\le N(N+2)/4<N^2$. **Every finite score is below one.** The finite optimum is open. Is the maximum product $\Theta(N^2)$? Must it be $o(N^2)$?

[Finite certificates](attacks/wave-24/repro/wires/finite.md) check interpolation determinants for $159\times32$ at eight copies and $271\times64$ at nine. The rational blocks use a separate paper argument. This problem lies outside the 41 statements.

### Ordinary 2-torsion in cubic fields

For every cubic field $F$ of absolute discriminant $D$, [Theorem 1](attacks/wave-24/repro/cubic_two/manuscript.md?plain=1#L1-L7) bounds the number of classes killed by two in the ordinary ideal class group of its maximal order, including the identity.

$$
\lvert\mathrm{Cl}(\mathcal O_F)[2]\rvert\le 2^{2^{700000}}D^{137/500},\qquad 137/500=0.274.
$$

The proof uses a local root label to recover the first binary digits of an integral coordinate. Paying for a few more digits forces separation on an elliptic curve and improves the final count. [Three-family paper review](attacks/wave-24/repro/cubic_two/verification.md) found no gap in the theorem. Formal verification and human peer review remain open.

The [comparison](attacks/wave-24/repro/cubic_two/manuscript.md?plain=1#L279-L298) with $0.278433742656\ldots+\varepsilon$ is qualified. A separate check confirmed the formulas in [arXiv v1](https://arxiv.org/abs/1701.02458v1). The journal PDF returned HTTP 403 and remains unchecked. The astronomically large constant gives no effective crossover. We make no priority claim.

### Class groups and the quarter-power barrier

Let $D$ be the absolute field discriminant and $h_3$ the size of the 3-torsion in the ordinary class group of the maximal order. [Chan–Koymans, Theorem 1.1 and §4](https://arxiv.org/html/2505.00611v1) give the quadratic exponent $\kappa+\varepsilon$ with $\kappa\approx0.3193075884$.
Our [two-family paper review](attacks/wave-20/ACTIVE_ERRATA.md?plain=1#L933-L934) records $h_3\le C D^{0.31930758839}$ with $C=2^{2^{74}}$ in degree two and $2^{2^{75}}$ in degree three. We claim neither priority nor a Lean proof here.

Allow ramification at a set $S$ of $s$ finite primes and at infinity. For $d\ge1$, a [paper bound](attacks/wave-20/ACTIVE_ERRATA.md?plain=1#L986-L987) counts at most $d\cdot2^{(d-1)s}$ embedded degree-$d$ fields **with nilpotent normal closure**.

Let $N_3(S)$ count all supported embedded cubics and $R$ be the maximum ordinary 3-rank of a supported quadratic field (zero if none). The [paper comparison](attacks/wave-20/ACTIVE_ERRATA.md?plain=1#L989-L990) gives $\tfrac32(3^R-1)\le N_3(S)$.
Taking $S$ to be the primes dividing $D$, the $g=3$ cubic support bound would force $h_3\ll D^{1/4}$ for quadratics. The transfer from $0.31930758839$ reaches only $g\le2$.

### The Fermat septic

On $x_0^7+x_1^7+x_2^7+x_3^7=0$ over an algebraic closure of $\mathbb Q$, a computer-assisted classification finds **1,029 integral nonplanar curves of degree six**. All are smooth of genus four. [Run the seven stages](REPRODUCE.md#the-fermat-septic). A second computation there shows that the plane and quadric relations among the surface’s 147 lines have index $7^4$ in the full lattice of relations over the integers.

## Contributions

These notes describe constructions, estimates and counterexamples from two research programmes. Goal A asks what additional mathematics can be proved in the settings of the source papers. Goal B asks how to turn an input used by one proof into the precise witness required by another. The linked notes give full arguments or point to checked formal proofs.

Each note states its hypotheses. References to Lean 4.34.1 identify the statement, proof and scope of a recorded replay. A check of one lemma does not certify the rest of the article. The collection claims no independent solution of any of the 41 starting problems.

Full annotated index: [CONTRIBUTIONS.md](CONTRIBUTIONS.md) · LaTeX source: [CONTRIBUTIONS.tex](CONTRIBUTIONS.tex).

- **Goal A · Constructions and bounds — Tensor prices and compression (5):** [Cyclic deformation on the plane](notes/goal-a/cyclic-deformation.tex) · [The two-letter square](notes/goal-a/two-letter-grid.tex) · [Crossed wires at four fixed sites](notes/goal-a/crossed-wires.tex) · [Gram matrices and oblique grids](notes/goal-a/gram-compression.tex) · [Charged swaps and chord menus](notes/goal-a/swap-and-chords.tex)
- **Goal A · Constructions and bounds — Flags and group actions (2):** [One countable table of flags](notes/goal-a/countable-table.tex) · [Reconstruction of finite solvable actions](notes/goal-a/solvable-actions.tex)
- **Goal A · Constructions and bounds — Field discriminants (5):** [Three disks and critical fields](notes/goal-a/three-disks.tex) · [Short intervals of coefficients](notes/goal-a/coefficient-intervals.tex) · [Simultaneous proximity](notes/goal-a/cluster-proximity.tex) · [Ramified primes in coefficient boxes](notes/goal-a/ramified-primes.tex) · [Horizontal Wronskians](notes/goal-a/horizontal-rank.tex)
- **Goal A · Constructions and bounds — Five sections (4):** [Residues and successive minors](notes/goal-a/residue-minors.tex) · [Terminal edges](notes/goal-a/terminal-edges.tex) · [Multiplicative relations](notes/goal-a/five-section-relations.tex) · [Four active columns](notes/goal-a/four-active-columns.tex)
- **Goal A · Constructions and bounds — Witt polynomials and arithmetic height (11):** [Iterated translations](notes/goal-a/witt-iterates.tex) · [Moving lifts](notes/goal-a/moving-lifts.tex) · [Additive pencils and shifts](notes/goal-a/additive-pencils.tex) · [Repeated signed cuts](notes/goal-a/signed-cuts.tex) · [Signed profiles](notes/goal-a/signed-profiles.tex) · [The binary carry](notes/goal-a/binary-carry.tex) · [Interpolation on a carry curve](notes/goal-a/carry-curve.tex) · [Lifting digit records](notes/goal-a/carry-lifts.tex) · [Three directions and digit codes](notes/goal-a/digit-budgets.tex) · [A trinomial family](notes/goal-a/trinomial-family.tex) · [Taylor kernels and rational interpolation](notes/goal-a/taylor-boxes.tex)
- **Goal B · Transfers between proofs — Lean constructions (5):** [Crossing and signed dyadic cycles](notes/goal-b/crossing-and-cycles.tex) · [Rational flats and grids](notes/goal-b/flats-and-grids.tex) · [Marked packets](notes/goal-b/marked-packets.tex) · [The calendar sign](notes/goal-b/calendar-sign.tex) · [Exceptional bases](notes/goal-b/exceptional-bases.tex)
- **Goal B · Transfers between proofs — Arithmetic and analytic transfers (8):** [Prime-power grids](notes/goal-b/prime-power-grid.tex) · [Escape from trace lists](notes/goal-b/trace-escape.tex) · [Finite index of the centre](notes/goal-b/finite-centre.tex) · [Changing depth](notes/goal-b/depth-transfer.tex) · [Finite tests](notes/goal-b/finite-tests.tex) · [Transport along group actions](notes/goal-b/action-transport.tex) · [Residue sections](notes/goal-b/residue-sections.tex) · [Two arithmetic translations](notes/goal-b/arithmetic-transfers.tex)
- **Goal B · Transfers between proofs — Finite models and comparison tests (3):** [The closing corner](notes/goal-b/closing-corner.tex) · [Cycle covers on powers of curves](notes/goal-b/cycle-covers.tex) · [Swap rank](notes/goal-b/swap-rank.tex)

## Where our own proofs stand

The table counts our own proofs of whole statements and nothing else. A statement counts only when the proof covers all of it, with the original hypotheses, constants and quantifiers. **Gate C** admits accepted external Lean 4.34.1 theorems as inputs. **Gate D** admits none. The published proofs of the 41 are left out on purpose: reproducing a published proof earns nothing in this count. The anchors are [six benchmark problems](STRENGTH_LEDGER.md#1-six-canonical-anchors) around which the statements cluster.

<!-- BEGIN:GENERATED_STATUS -->
[Status by statement](STATUS.md) tracks these totals. Gate C allows only accepted Tier-1 Lean 4.34.1 imports. Gate D allows no external imports.

| Evidence | Canonical anchors | Whole files |
| --- | --- | --- |
| **Gate C · kernel** | **1/6** (ERH) | **2/41** (Row 20, Row 27) |
| **Gate C · inclusive paper** | **1/6** | **3/41** (Row 20, Row 27 kernel-compiled; Row 31 paper-qualified under Tier-1 with open arithmetic, Lean and import obligations) |
| **Gate D** | **0/6** | **0/41** |

**39/41** files still lack whole-file kernel proofs. **38/41** are outside the paper tally. `CONDITIONAL-PREPRINT` deductions (Row 22, Row 23) earn **0** closure credit.
<!-- END:GENERATED_STATUS -->

Read plainly: two of the 41 statements are proved in Lean here, both from external theorems, and none without them. The ceilings and the map of 28 statements above move none of these totals. They are theorems about proofs, and no proofs of the statements.

**What is open.**

- One theory behind all 41 statements. Our founding question has no answer yet.
- An unrestricted answer to whether the tower in the abc constant can be lowered.
- The frontier constant $B^\star\in[1,2]$ of abc over all number fields.
- `SquarefreeHigh`, the field count to which Row 09 reduces.
- Rows 20 and 27 without external imports, and `ArithmeticCharts` in Row 31.
- The finite optimum for crossed wires.
- Human peer review, for every result on this page.

## Reproduce the checks

[Three worked examples](REPRODUCE.md) cover the doubling calculation behind the counterexample at eight, the 1,029 sextics and the Lean deduction of sharp Szpiro. For the Lean files, start with the [replay guide](LEAN.md).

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

## Where to explore

- **Start with one proof.** [Why the four-term bound skips eight](notes/why-eight.md) is complete and short. [Reproduce three results](REPRODUCE.md) takes it to the command line.
- **Contributions.** [Annotated index of 43 LaTeX notes](CONTRIBUTIONS.md) ([LaTeX source](CONTRIBUTIONS.tex)) across Goal A and Goal B
- **Weekly Conceptual Briefs.** [What did we learn about integers and primes? (2 Jan 2027)](notes/briefs/2027-01-02-what-did-we-learn.md)
- **The statements.** [All 41 Lean files](statements_only/statements_only/), unchanged.
- **Where things stand.** [Status by statement](STATUS.md) · [Evidence ledger](STRENGTH_LEDGER.md) · [Claim index](CLAIMS.md) · [Numbered results](RESULTS.md), where no entry has a permanent number yet · [Corrections](attacks/wave-20/ACTIVE_ERRATA.md) · [Timestamps of the public commits](timestamps/README.md)
- **Check something.** [Verification requests](VERIFY.md) · [Lean replay guide](LEAN.md) · [Reproduction bundle](attacks/wave-24/repro/)
- **Cross-library Lean 4.34.1 bridges.** [Four Lean 4.34.1 bridges (31 Dec 2026)](bridges/2026-12-31-four-lean-bridges/README.md) (`constantterm/gln`, `alpoge-anon-claude`, `openai/math`)
- **Crossing to characteristic-zero grid bounds.** [Two Lean 4.34.1 bridges (1 Jan 2027)](bridges/2027-01-01-gln-crossing-to-char0-grid-bounds/README.md) (`constantterm/gln` planar crossing to `openai/math` rational modular flats and characteristic-zero fixed-cut and grid circuit bounds)
- **Seven additional cross-library Lean 4.34.1 bridges.** [Seven Lean 4.34.1 bridges (2 Jan 2027)](bridges/2027-01-02-seven-lean-bridges/README.md) (`constantterm/gln`, `alpoge-anon-claude`, `openai/math`, including the 387/389 flat-roots equivalence and proved every-field core)
- **Standalone cleanroom Lean 4.34.1 cores.** [Nine cleanroom Lean 4.34.1 cores (2 Jan 2027)](lean-cores/2027-01-02-nine-cleanroom-cores/README.md) (zero external upstream imports; completes 22/22 owned kernel-checked declarations)
- **Try something new.** [Open questions](QUESTIONS.md) · [Research index](wiki/INDEX.md), which includes earlier attempts
- **How we work.** [Methods](METHODS.md) · [Contributing](CONTRIBUTING.md)
- **Reuse.** [`llms.txt`](llms.txt) for machine readers · [License](LICENSE)
