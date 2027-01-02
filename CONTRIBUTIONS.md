# Contributions

**Serious Integers · 1 January 2027**

These notes describe constructions, estimates and counterexamples from two research programmes. Goal A asks what additional mathematics can be proved in the settings of the source papers. Goal B asks how to turn an input used by one proof into the precise witness required by another. The linked notes give full arguments or point to checked formal proofs.

Each note states its hypotheses. References to Lean 4.34.1 identify the statement, proof and scope of a recorded replay. A check of one lemma does not certify the rest of the article. The collection claims no independent solution of any of the 41 starting problems.

## Goal A · Constructions and bounds

### Tensor prices and compression

- [Cyclic deformation on the plane](notes/goal-a/cyclic-deformation.tex) gives the tensor of total degree $m-1$ on a nonempty finite planar set $S$ the price $w(S)\ln m$ for every $m\ge1$ and every compatible complex or rational price. Here $w$ is the hull semiperimeter. One change of basis joins all slices at once, and the argument descends to rational prices.
- [The two-letter square](notes/goal-a/two-letter-grid.tex) gives log price $2\sqrt{2}$ in bits when the diagonal pair has a nonintegral coefficient and the opposite sides have coefficient one. At positive integers it bounds the possible loss. Equality there remains open.
- [Crossed wires at four fixed sites](notes/goal-a/crossed-wires.tex) realizes two wires of size $2^m$ in $m+k>0$ copies for $m<2^k$ in characteristic zero. The Lean result gives supremum one. Moving rational fibres give separate rectangular examples on paper.
- [Gram matrices and oblique grids](notes/goal-a/gram-compression.tex) control an improvement of one pair through singular limits. Pairing the two ends of a grid line avoids a loss from the least eigenvalue.
- [Charged swaps and chord menus](notes/goal-a/swap-and-chords.tex) give a positive lower bound for the normalized rank of a swap error. For sign placements of the $N$-cube on a line, a budget of $n2^{N-1}B N^{1/4}$ requires at least $\tfrac12\exp(\sqrt N/(6B^2))$ alternatives to match $n$ wires per antipodal pair.

Yilin Liu's [Lemma 3.1, equation (4)](https://hexagonmath.org/pdf/2611.00994v2) gives the binary joining argument. Justin Bronder's [Theorem 2.3](https://hexagonmath.org/pdf/2612.03652v1) treats all sizes on three sites of positive width under simultaneous adelic comparison and a Gaussian subgroup cut formula. The first note gives a characteristic-zero construction for the given compatible price without that residue comparison. The equilateral single-excitation value is a known consequence.

### Flags and group actions

- [One countable table of flags](notes/goal-a/countable-table.tex) works before the choice of index and positive scale sequence under the GLN arithmetic and flag laws. The spectral and depth caps must both diverge, but may do so arbitrarily slowly. For $0\le b_n=o(n)$ the height is at most $s e^{-b_n}$. With renormalization one may prescribe removal of uniformly $o(x_n/\log x_n)$ construction primes in the specified windows before choosing the table. All test primes remain.
- [Reconstruction of finite solvable actions](notes/goal-a/solvable-actions.tex) finds the least degree of a nonisomorphic pair agreeing up to simultaneous relabelling on every $k$-tuple. For $k\ge1$ the threshold is $2\prod_{i=1}^k(1+2^i)$. Replace 2 inside the product by 3 if some subgroup minimal with unequal marks has no elementary abelian quotient of order $2^{k+1}$. At $k=2$ the thresholds are 30 and 80.

### Field discriminants

- [Three disks and critical fields](notes/goal-a/three-disks.tex) combine an archimedean energy estimate with a triangular integral lattice at finite primes. Only the energy lemma carries a Lean check.
- [Short intervals of coefficients](notes/goal-a/coefficient-intervals.tex) give coefficient $3/2$ for specified families under explicit number-field $abc$ inputs. The proof compares derivative resultants and charges simple contacts at possibly singular fibres to the different.
- [Simultaneous proximity](notes/goal-a/cluster-proximity.tex) averages over conjugate targets even when their fields intersect. The application to balanced families uses the stated Witt approximation results.
- [Ramified primes in coefficient boxes](notes/goal-a/ramified-primes.tex) give a density estimate for a local witness that detects field ramification for primitive irreducible polynomials.
- [Horizontal Wronskians](notes/goal-a/horizontal-rank.tex) eliminate moving top coefficients under a strict subspace condition in large characteristic. The note also treats tame substitutions in arbitrary depth.

These families do not give a uniform field-discriminant coefficient below two.

### Five sections

- [Residues and successive minors](notes/goal-a/residue-minors.tex) use first coefficients and Frobenius ranks to test split disks. The Lean lemma concerns expansion data. Passage from a curve to those data is a separate step.
- [Terminal edges](notes/goal-a/terminal-edges.tex) exclude a mixed twelve-mark family in degree 60. In a second family each terminal edge at 5 has length at most $1/4$ under the equality hypothesis.
- [Multiplicative relations](notes/goal-a/five-section-relations.tex) exclude two-against-two relations and three-against-two relations with a largest absolute coefficient on the triple at equality in characteristic zero. A separate inequality combines four determinant bounds.
- [Four active columns](notes/goal-a/four-active-columns.tex) force a degree pattern and prevent all five order columns from being coplanar under the stated hypotheses. For a specified six-point array of degree 24, no placement permits a linear relation with all five coefficients nonzero in characteristic zero or characteristic greater than 24.

These results leave the general strictness question for five sections unresolved.

### Witt polynomials and arithmetic height

- [Iterated translations](notes/goal-a/witt-iterates.tex) reduce a low-cost derivative problem to a finite recursion. At depth five only the first residual system needs testing.
- [Moving lifts](notes/goal-a/moving-lifts.tex) use pencils to exclude entire lines of lifts at 11, 13 and 19. For primes $p\ge19$ a determinant bounds the weight deficit for five bases.
- [Additive pencils and shifts](notes/goal-a/additive-pencils.tex) relate leading-coefficient divisibility, a change of carry coordinates and independence of a simplex of shifts.
- [Repeated signed cuts](notes/goal-a/signed-cuts.tex) give a sharp uniform lower bound for the fraction of level-weighted mass retained in one test on a finite-dimensional translation-invariant space. The factors multiply over successive tests.
- [Signed profiles](notes/goal-a/signed-profiles.tex) bound a ratio of degree to excess logarithmically in depth with ten tests, even for an admissible prime below the depth. Nine valuations exhibit failure of a specified no-pole condition.
- [The binary carry](notes/goal-a/binary-carry.tex) recovers directions missed by odd reciprocal powers. A separate triangularity calculation tracks leading pivots in the principal-unit quotient.
- [Interpolation on a carry curve](notes/goal-a/carry-curve.tex) realizes two-digit jets on one Artin–Schreier curve for odd primes at fixed second shift index and gives a sharp weighted-degree bound for the full set.
- [Lifting digit records](notes/goal-a/carry-lifts.tex) separates a degree-eleven test at 7 from its failure at primes at least 11. The exclusion concerns a specific class of witnesses.
- [Three directions and digit codes](notes/goal-a/digit-budgets.tex) bound achievable orders and the cost of retaining several codes on disjoint rows.
- [A trinomial family](notes/goal-a/trinomial-family.tex) keeps every finite order fixed while controlling all relations within a degree and height budget. The last transverse direction remains conditional.
- [Taylor kernels and rational interpolation](notes/goal-a/taylor-boxes.tex) couple integer boxes to independent jet-preserving steps. A second construction matches rational constants at either of two centres with at most 65,551 variables in the stated range.

These estimates concern the specified auxiliary constructions. They give no reduction in the height of the exponential tower in the rational $abc$ bound.

## Goal B · Transfers between proofs

Here GLN denotes the [Gaussian model development](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) and ALP the Lean proofs of Levent Alpöge and an anonymous collaborator, with assistance from Anthropic software, in the readable edition by Andrew V. Sutherland, revision `d4095ece`. The notes distinguish the [OpenAI sources used for the bridges](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15) from the [later comparison revision](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185).

### Lean constructions

- [Crossing and signed dyadic cycles](notes/goal-b/crossing-and-cycles.tex) convert witnesses between the GLN near-span and ALP project 12. At the prescribed precision and multiplier, $J$ tables cost at most $16J$ thin squares. In reverse, with $u=2^{\eta n}$ controlling thinness and dictionary size, $H$ digits cost at most $36Hu^7$ tables with explicit error. Two related routes start from OpenAI's modular flat on the Euclidean plane over rational scalars.
- [Rational flats and grids](notes/goal-b/flats-and-grids.tex) give a second proof of the all-dimensional flat implication without dimension induction, adapting substantial parts of OpenAI's proof. Descent of polynomial equations lets rational flats supply characteristic-zero grid bounds.
- [Marked packets](notes/goal-b/marked-packets.tex) turn GLN covers into the inputs to two ALP project 14 deductions using induced Artin products, local corrections and holomorphic gluing. The application uses GLN's rational zeta result.
- [The calendar sign](notes/goal-b/calendar-sign.tex) supplies the positivity condition for the ALP explicit formula from OpenAI's calendar inequality. The application keeps seven hypotheses, including a zero-free continuation condition for every number field.
- [Exceptional bases](notes/goal-b/exceptional-bases.tex) transfer GLN jet elimination to OpenAI's estimate. For a nonzero length-$s$ Witt polynomial of weighted degree at most $A\theta$, at most $(sA+2)^{s+1}$ first coordinates admit order at least $\theta$ when $p>(sA+2)^s$ and $A,\theta$ are positive integers. The separate downstream check assumes OpenAI's original bound.

The [four crossing proofs](https://github.com/artuskg/serious-integers-public/tree/5c1c3d48a56331732443b0eb27ca0538336f3c77/bridges/2026-12-31-four-lean-bridges) and [two flat and grid proofs](https://github.com/artuskg/serious-integers-public/tree/fef4630d21cc931a119cb8f9d49a4cd195914934/bridges/2027-01-01-gln-crossing-to-char0-grid-bounds) have separate replay records. There is no joint replay.

### Arithmetic and analytic transfers

- [Prime-power grids](notes/goal-b/prime-power-grid.tex) obtain a uniform signed rectangle estimate from completed finite-group data with critical-line zeros. One bin then suffices at maximal mass.
- [Escape from trace lists](notes/goal-b/trace-escape.tex) uses a translated orbit and a prime-window estimate to force a positive weight of Frobenius traces outside short lists for infinite image under the stated hypotheses.
- [Finite index of the centre](notes/goal-b/finite-centre.tex) characterizes when an existing universal solution in the GLN flag model has a scale-independent replacement. The note treats rational reconstruction and the extra hypotheses for the height exponent.
- [Changing depth](notes/goal-b/depth-transfer.tex) recovers one common point with a change of exponent. On free actions each trial point can vary with the prime power but must also pass the same fixed prime test. A separate construction uses a polynomial range of primes.
- [Finite tests](notes/goal-b/finite-tests.tex) reduce the fibre condition to a free action and signed blocks. Dilation gives a rational test at one scale.
- [Transport along group actions](notes/goal-b/action-transport.tex) links the solvable reconstruction threshold to both fibre estimates. Locally equivalent products of fields show the limit of global relabelling. A separate trace argument transports seven flag conditions.
- [Residue sections](notes/goal-b/residue-sections.tex) count sections by applying Adams operations before taking inertia invariants. Ordinary tensor-power Euler polynomials can agree when the section counts are four and zero.
- [Two arithmetic translations](notes/goal-b/arithmetic-transfers.tex) put ALP results into OpenAI's conventions for maximizing triples and for Artin functions with finitely many Euler factors omitted.

### Finite models and comparison tests

- [The closing corner](notes/goal-b/closing-corner.tex) gives the exact box value $b(a-m)$ for $m,b\ge0$ and $a\ge m+b$ on GLN smooth curves. Two area models test which assumptions are needed.
- [Cycle covers on powers of curves](notes/goal-b/cycle-covers.tex) give the Euler characteristic of divisors made of fibres and diagonals. A triangle distinguishes the formula from a determinant for genus greater than one.
- [Swap rank](notes/goal-b/swap-rank.tex) proves the sharp rank bound $\binom{m}{2}$ over every field, including characteristic two, after one crossed product is subtracted from the identity. The note separates the Lean result from the general integral expansion.

### What was already known

[Washburn, p. 6](https://doi.org/10.67347/pith.preprint.2026.000119) reports a Lean equivalence and exchanges in both directions between OpenAI's transcendence obstruction and the ALP dyadic bound. [chrisjlui27](https://github.com/chrisjlui27/absolute-shtuka-extract/blob/657bcf1d387aab9580670f062e50d97b347afd7f/existence-equivalence/ExistenceEquivalence.lean) proves the dyadic, non-tree and flat conditions equivalent for two threshold classes. [Eto](https://hexagonmath.org/pdf/2612.04265v4) compares the arithmetic preorders. [Baiying Liu](https://hexagonmath.org/pdf/2612.13317v1) gives finite placement and grid comparisons under a strict quartet assumption, and [Liu’s Artin analysis](https://hexagonmath.org/pdf/2612.02665v2) uses a common phase. The precise witness transformations and retained hypotheses are the subject of these notes.

[OpenAI's grid results](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/379.md) and [Anthropic's separation theorem](https://hexagonmath.org/pdf/2611.00954v1) already give or announce broader conclusions. We claim neither a first equivalence nor a new separation.
