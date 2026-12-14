# Progress validation and focused attacks on the common integer theory

Snapshot audited: 13 December 2026, 10:53:58 ICT, revision 570b3e1cbc03c5ec64b7b668ba3af55c96e4e85a.

**Decision.** The supplied progress update is substantially accurate as a description of the recorded snapshot. Its strongest conclusion is the identification of specific missing arithmetic estimates. The three walls remain open. This audit contributes narrower, calculable tests for them and does not promote any archive closure.

**Verification boundary.** The repository sources, theorem signatures and recorded replay outputs were read. Lean and Lake were not available in this environment, so no fresh kernel replay is claimed. The new mathematical reports contain paper proofs and explicitly scoped Python controls. No immutable archive statement or trusted import is changed.

## 1. LOAD-BEARING PROVED

### 1.1 Validated baseline

[read | source_audit | snapshot] The commit listing at the audited head contains exactly 92 commits with committer timestamps at or after 12 December 2026, 17:28 UTC (13 December, 00:28 ICT). The immediately preceding commit is 3c236acab87465e09d2b8bf2b29ef987d5c6ddf4, at 17:24:32 UTC.

| Measure | Audited recorded state | Meaning |
|---|---|---|
| Canonical imported anchors | 1/6 kernel-compiled | ERH, Row 20 |
| Whole archive statements | 1/41 kernel-compiled | ERH only |
| Whole archive paper closures | 3/41 | ERH, SkolemPositivity, PolynomialValues |
| Strict independent closure | 0/6 anchors; 0/41 files | Gate D |
| Curation pass v25 | 85/85 tracked contributions | The interval ending at 7b75f51, integrated at 09:36:03 ICT |
| Arrivals after that curation pin | Five mathematical inbox entries at the audited head | These were not covered by the 85/85 count |

The original pre-release label “Gate C” meant strict closure; the current ledger calls that measure Gate D. The imported closure comparison is useful only with this change in definition made explicit.

Sources: [strength ledger](../../STRENGTH_LEDGER.md), [v25 curation](../../wiki/pages/09-changelog.md#pass-v25--13-december-2026), and [Row 31/27 replay report](../wave-20/astra63_w20_lean4341_kernel_compile_row31_row27.md).

The replay report records 163 Row 31 and 134 Row 27 adapter declarations. Both full-type comparisons are false; stripping two proof arguments leaves the intended archive conclusion. The signatures directly confirm the remaining obligations:

| Target | Actual remaining input | Smallest useful next deliverable |
|---|---|---|
| Row 31 | EVTailPort: a correct partial-recursive Vojta solver implies a computable strict relative tail estimate | Explicit encoding, proper exceptional-locus descent, a computable last-exception bound, and termination |
| Row 31 | BoundedPhases | A total algebraic classifier for the tame phase branches, with stable cutoffs and cofinal-negative certificates |
| Row 27 | TVOne implies OutsideCount | The geometric specialization and uniform distinct-level estimate outside the small witness box |
| Row 27 | TVOne implies SectionDescent | A polynomial section on one progression for the remaining high-degree, globally unbounded-below sector-bijection case |

These are mathematical interfaces, not missing syntax. The two Row 27 arguments are implications from TVOne, not bare hypotheses already supplied by its imported theorem.

### 1.2 A precise assembly reduction for Row 31

[implication | paper_proof | class] The following isolates the formal assembly work from the unresolved effective arithmetic. It makes explicit an argument already present in the [positivity paper audit, S3](../wave-20/astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md); it is not a new closure.

Suppose:

1. For each pair \((k,H)\), a finite list of all integer recurrence data and residue classes is computable with a computable stopping bound, and a canonical algebraic class form is computable.
2. The sign of its dominant part \(D(m)\) is decidable at every natural \(m\).
3. A total classifier returns one of: a natural \(B\) with \(D(m)\ge0\) for all \(m\ge B\); a certificate that \(D(m)<0\) cofinally; or a certificate that the class lies outside the tame promise.
4. Every tame class receives one of the first two answers.

Then BoundedPhases follows. For any computable starting cutoff \(F(k,H)\), enumerate the finite data box. It contains at most \((2H+1)^{2k}\) coefficient/initial tuples and finitely many residues for each tuple. Take
\[
L(k,H)=\max\bigl(F(k,H),\text{all returned stable cutoffs}\bigr).
\]
For every cofinal-negative class, search sequentially from this same \(L\) until a strict negative dominant value appears. Each search terminates. Let \(U\) be the maximum of \(L\) and all found indices. Every operation is total and effective, so \(L,U\) are computable functions of \((k,H)\). Their defining inequalities give the two alternatives of BoundedPhases. Uniqueness of class forms transfers the result from the canonical form to every admissible presentation. At order zero, the recurrence is identically zero and the nonempty-form premise is impossible; use \(L=U=F\).

This does not infer a computable bound from a bare existence theorem. The total classifier and its certificates are the essential input. It also explains why a numerical tower bound is unnecessary for this Row 31 obligation: the archive asks for computability, whereas Row 32 imposes additional printed budgets.

### 1.3 New mathematical work accompanying this audit

The complete proofs and controls are in three focused reports:

* [Wall 1: product transport and the connected conic](progress_validation_wall1.md).
* [Wall 2: pole measurement and local Euler scope](progress_validation_wall2.md).
* [Wall 3: reduction depth and quaternionic orbit indices](progress_validation_wall3.md).

Their deductions are credited only in their stated domains. They provide tests and reductions for open interfaces; no asserted universal positivity, small-normal or reduction-mass theorem is supplied.

**Wall 1.** For \(D\ge2\), \(m\ge1\), full monomial cube translation by one in every coordinate has coefficient norm \(C=2^{m(D-1)}\), and
\[
\operatorname{Var}(\bar U)\log_2 C=(D+1)/12.
\]
If assembly pays \(k\ge C\), concentration at standard deviation \(1/(n+1)\) misses the literal ABC cutoff for every \(n\ge20\). On the connected conic \(z=(a^2,ab,b(a+b))\), with positive coprime \(a,b\), a homogeneous relation \(P(z)=0\) of degree \(d\) outside \((XZ-XY-Y^2)\) gives the constructive bound \(\max(a,b)\le2^d\|P\|_1\). This is a precise surviving target for arithmetic extraction.

**Wall 2.** For a completed meromorphic function with the conjugate-reflection functional equation,
\[
\frac1\pi\int W(t)
\left[-\Re\frac{\Lambda'}{\Lambda}(\tfrac12+\epsilon+it)\right]_+dt
\longrightarrow\sum_\gamma(-\operatorname{ord}_{1/2+i\gamma}\Lambda)_+W(\gamma).
\]
The compact nonnegative weight, completion and reflection hypotheses are essential. Under the explicit character prime-sum bound, \(\epsilon=1/k\) and prime cutoff \(k^{5k}\) give a finite local rational sum with uniform absolute error \(O(k^{-2}\log^2k)\). The estimate forcing this pole mass below one remains open.

**Wall 3.** At good unramified primes \(p\ge5\) with split quaternionic action, the image of the endomorphism orbit modulo \(p^k\) satisfies
\[
D_k=D_1p^{2\sum_{i=1}^{s}(k-a_i)_+},\qquad s\in\{1,2\},\quad a_i\ge1.
\]
Thus \(\sum_{k\ge1}D_k^{-1/2}\) lies between
\((a_1+1/(p^2-1))/\sqrt{D_1}\) and
\((a_1+1/(p-1))/\sqrt{D_1}\). The latter is exact at residue degree one. This calculates the local depth contribution and leaves its global supply as a separate question.

The three Python controls were executed successfully: Wall 1 has 71,013 exact finite checks and seven rejected scoped mutations; Wall 2 has 83 exact controls and 15 numerical calibrations; Wall 3 has 233 exact predicates, 25 enumerated image models and five rejected mutations. These counts are diagnostic evidence, not substitutes for the proofs or for a Lean replay.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.1 Corrections to the supplied interpretation

**ABC.** The four-logarithm obstruction is an obstruction to the specified parameter system. It does not prove a universal impossibility theorem for every construction called “one-point Witt transport.” The multi-copy variance formula is correct, but variance alone controls neither simultaneous arithmetic transport nor the exact top argument of the archive tower. Improving the tower height to three with a quadratic top argument still does not prove the printed \(T_3(12n+90)\) bound.

**Row 18.** Keep the archive entrance-height hypothesis. The literal statement has a lower height cutoff. A low-height counterexample to an unrestricted assertion does not refute that archive statement. Conversely, moving the cutoff while retaining the normal bound does not establish the printed version.

**Artin and Dedekind.** The two-shift detector is a valid analytic reduction under the stated location and prime-sum hypotheses. Its difficult arithmetic estimate remains unproved. Local Euler polynomiality is equivalent to cyclic restriction positivity at unramified primes. Ramified factors require inertia information. The resulting local obstruction does not prove that additive twists or automorphy are the only possible global approach.

**Quaternionic Lang–Silverman.** The ramified estimate is restricted to a geometrically simple, principally polarized discriminant-six quaternionic surface, with the specified action and height normalization, a nontrivial point-field extension, and
\[
\frac{G}{r-1}-\log 2\ge\eta H,\qquad
r=[k(Q):k]>1,\quad0<\eta\le1.
\]
The numerical implication
\[
2^{-42}\eta^4H\ge
H\left(\frac{\eta}{2[k(Q):\mathbb Q]}\right)^{43}
\]
is elementary, since \(\eta\le1\) and the field degree is at least one. In fact, the premise \(r>1\) gives \([k(Q):\mathbb Q]\ge2\), and the same displayed lower bound already implies exponent 21 in place of 43. This numerical strengthening does not establish the preceding determinant and metric comparison. The global integral theta-evaluation comparison remains an explicitly identified verification gate in this audit. Ground-field points do not satisfy the nontrivial-extension premise.

**CM scope.** The current internal reports go beyond the older “single-seat” description: the all-CM paper argument and its exceptional analytic input have subsequent internal audits. Its domain is abelian varieties all of whose geometric simple factors are CM. This still leaves the universal non-CM statement open and does not change the whole-file kernel count. See the Wall 3 report for the exact source chain and residual verification boundary.

**Curation.** “85/85 incorporated” describes one pinned batch, not every result present at the later head. The supplied update already recognized later arrivals; retain that qualification.

### 2.2 Concrete next attacks

| Priority | Required mathematical output | Acceptance test | Stop condition |
|---|---|---|---|
| 1: Wall 1 | A transport construction with its actual rank, coefficient norms, denominator loss, and dependence on the same marked inputs | Substitute the complete cost into the literal tower budget; on the connected conic, produce an equation outside its defining ideal with a usable coefficient budget | A variance estimate without transport cost, or a quadratic top argument where the archive allows a linear one |
| 2: Wall 2 | An arithmetic estimate for the negative part of the completed logarithmic derivative, or for the original two-shift correlation | Pole exclusion by a bound strictly below one unit of pole mass on each unit window | Assuming Artin holomorphy, negative-order exclusion, or the desired estimate under a renamed hypothesis |
| 3: Wall 3 | Upper bounds for first reduction orbit indices and lower bounds for initial kernel depths that force enough determinant mass at arbitrary points | A ground-field point is included, and the integral metric comparison is verified | Treating congruence depths as independent mass or obtaining only a ramified subclass |
| Parallel consolidation | Close BoundedPhases and then the genuine EVTailPort interface; retain Row 27 geometry as a separate proof task | Closed original theorem type, no added proof arguments, and a later fresh Lean replay | Counting helper declarations or successful conditional assembly as a whole-file closure |

The ordering emphasizes rapid falsification and exact budgets. It is not a claim that one wall is mathematically easier than the others. A small external wildcard remains justified when a candidate supplies a named missing interface; broad intake without such a connection adds little to this frontier.

## 3. HUNCHES & UNEXPLORED BRIDGES

[hypothesis | unchecked | cross-pillar] Integral evaluation maps with marked arithmetic data remain a plausible organizing object. To qualify as a common theory, such an object must be defined independently of the 41 desired conclusions and supply an actual theorem coupling:

1. The height and coefficient cost of simultaneous transport.
2. The sign of global analytic divisor multiplicities.
3. The depth-weighted reduction lengths of arithmetic orbits.

The present reports calculate different aspects of these interfaces. They do not yet construct maps proving that success on one forces success on either other one. Putting three conjectural inequalities into one definition would not create a unifying theorem.

A useful foundational target is a single functorial evaluation construction with a proved global comparison whose distinct specializations give the three required bounds at their literal constants. The first check should be whether it survives the connected-conic example, the cyclic-positive virtual packets, and a ground-field quaternionic point simultaneously.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

1. **Variance alone implies the printed ABC budget:** false for the full monomial product model under the explicitly stated assembly-cost hypothesis. The Wall 1 report gives the exact variance–translation tradeoff and integer threshold.
2. **The literal Row 18 conclusion has no entrance cutoff:** contradicted by its unmodified source signature. Preserve the cutoff in every counterexample test.
3. **A short nonzero dual vector makes a lattice minimum zero:** false. It supplies an upper bound for a positive minimum; a separate quantitative comparison is required.
4. **Cyclic positivity alone gives polynomial Euler factors at every prime:** false without an inertia condition. The Wall 2 report gives an explicit \(S_3\) ramified counterexample. The specific packets genuine on all proper subgroups retain their separate stronger justification.
5. **A successful ramified-point bound resolves arbitrary-point non-CM heights:** not established; the stated premise excludes the ground-field case.
6. **The new tests themselves close an anchor:** false. They are paper reductions with arithmetic hypotheses still open.

These scoped corrections are logged in [active errata](../wave-20/ACTIVE_ERRATA.md). Existing source reports remain available as historical records.

## 5. DO-NOT-REDO & KILL CRITERIA

* Do not rerun scalar parameter optimization inside the unchanged four-log system.
* Do not approve product dispersion without measuring simultaneous transport and the exact archive top argument.
* Do not count a polynomial relation lying in the already-known conic ideal as progress toward a small normal.
* Do not use local cyclic restrictions as a substitute for a global signed estimate.
* Do not treat a nontrivial point-field different as available for a ground-field point.
* Do not promote a theorem type still carrying the four named adapter obligations.
* If a proposed common object obtains its force only by assuming the desired specializations, stop the foundational claim at a conjectural packaging.

**EE Feedback.** Current reports and active errata were available through an immutable repository snapshot; they supplied the relevant formulas and killed earlier shortcuts. The local EE index and complete Lean dependency tree were unavailable, so targeted source reads replaced indexed retrieval and no fresh formal replay is claimed.

~~~yaml
completion_record:
  proved: "Validated snapshot counters and exact remaining theorem arguments; proved finite-box assembly for BoundedPhases under an explicit total classifier; accompanying reports give scoped transport, analytic and local-depth results."
  open_assumptions: "Simultaneous arithmetic transport at the printed budget, a genuine signed correlation inequality, global integral theta comparison and sufficient arbitrary-point reduction mass; all four Row 31/27 adapter obligations remain."
  hunches: "One independently defined integral evaluation construction may unify height cost, analytic sign and depth-weighted arithmetic lengths; no coupling theorem is supplied."
  refuted: "Variance-only archive-budget promotion, omission of Row 18 entrance height, zero dual minimum from a short nonzero vector, and unqualified all-prime cyclic Euler equivalence."
  do_not_redo: "Retain exact archive budgets and the scoped kill criteria in section 5."
  gate_c_delta: "0/6; baseline remains 1/6 imported anchors, 1/41 kernel-compiled files, 3/41 paper closures; Gate D remains 0/6 and 0/41."
  research_leverage: "MEDIUM — Replaces broad promising-mechanism claims with explicit costs, simpler signed measurement, and finite local-depth targets."
  audit_needed: "Independent cross-family review of the new mathematical reports; later Lean replay for any proposed formal promotion."
  next_attack: "Price simultaneous product transport against T_3(12n+90) and test an equation outside the connected conic ideal."
  deliverables_sha256:
    report: "Digest emitted by the repository preflight."
    verifier: "Three accompanying Python control scripts; scope and digests emitted separately."
    inbox: "The curation entry links the reports and records no closure promotion."
~~~
