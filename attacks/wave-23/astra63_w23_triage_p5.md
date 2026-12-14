# W23-P5 · Row 31 · No P0-KILL for PhaseTests or ArithmeticCharts

**Keep the phase sprint running. Guard the contact argument.** Counting the phase zero divisor on every orbit point fails, already at residue zero for every fixed positive period. The failure extends to the small-value test if the cutoff, exceptional primes and logarithmic constants must work uniformly across data. A construction choosing them from the input survives this test. Neither the returned argument nor the stronger test below disproves a chart estimate on its own fixed `hit` set. The precise surviving hypotheses are in §§1.4–1.5 and 4.

**No Row 31 closure.** On frozen Lean 4.34.1 only Seed and Cut compile unchanged. Phase can be repaired without changing any theorem statement. The proposed audit client fails to compile and its traversal budget cannot cover the real solver. The ten-conjunct theorem still needs `ArithmeticCharts` and `PhaseTests`. The current [phase assembly](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests.lean) replaces the latter by three obligations. None of the four submitted files discharges one.

| Accounting | Existing | W23-P5 delta |
|---|---|---|
| Gate C kernel | 1/6 anchors, 1/41 files | 0/6, 0/41 |
| Gate C inclusive paper | 3/41 files including Row 31 | 0/41 |
| Gate D unconditional | 0/6 anchors, 0/41 files | 0/6, 0/41 |

Web 6 Pro and Astra count as **one lineage**. The response's `independent_audit` labels supply no separate lineage here. Paper work remains `unchecked` pending an independent reader. Kernel tags refer only to the exact declarations replayed. Any Gate C promotion still needs a distinct-family Lean specification and quantifier check. No Tier 2 credit, no Bedrock use.

### Inputs and custody

The prompt name in the brief ended in `kernel_unlocker.md`. The single digest match ends in `kernel_closure.md`. The two copies of the response agree. The ZIP has seven byte-identical loose payloads plus a README and manifest. CRC and the eight internal hashes passed. No input was edited. The review started at `7cf3c1a5` and incorporated revision `5066bb4f` of the [new sprint report](astra63_w23_lean4341_row31_phasetests.md) by its content hash. The [ledger](../../STRENGTH_LEDGER.md) and [live qualifications](../wave-20/ACTIVE_ERRATA.md) for W22B-P5, Coach #6 and the phase sprint govern scope.

| Input | SHA-256 |
|---|---|
| Prompt | `d2fbbcab1b6f901df2191141e366ffdbf34ba0498b571a3398c0e1150abc0af3` |
| Response | `93671c60304bb6079b5cc7297612e4fd7c3acd4aea5b999acfe48a6b0bf8ee33` |
| `Row31_Partial_Additions.zip`, 20,726 bytes | `5d7539c368ea6e386fff8b550303cb16ce24b0e7bcd24655e1fb491874df4369` |
| `Row31PhaseAdditions.lean` | `c705320c3c06ed20dd2c8efc1918aeca3c542f38a1b9126f9c4cc8f73f891711` |
| `Row31SeedAdditions.lean` | `cd6879374e9ebd8a584410b71c8a02acc9ed7a2b68f355a97d38dfcd58d9e86c` |
| `Row31CutAdditions.lean` | `ef3519b75ac5a4d0dbe60259b592673cdccfc8e9336990d9bcd3e3b1467248fd` |
| `Row31ClosureAudit.lean` | `98c4be5fc83457aba106d11b0691e4df0cc51e6e5d12ff73ada9986f1163d9c1` |
| `row31_contact_obstruction.md` | `5fe51afc7f811c2c530d337ef3e1740ff3d57dded3e580f54260f70448563b23` |
| `row31_contact_counterexample.py` | `26d7d8fa38b5d60a881129eaa752be5268e722ef6680512b143a66244c7a180f` |
| `row31_exact_checks.json` | `8475fc3722a92a8bd6c922a5f0e258d3ae76bbefb7f31f7bf483bd148c928304` |
| Original tar | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| [Archive source](../../statements_only/statements_only/SkolemPositivity.lean) | `f161819761171e2896a388ac30e9165dc46c8e72fcbc70c5ffc856c143c32fe7` |
| [v2 adapter](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean) | `f83b183c31012721f6856dead119ecdd62ed60f206a445d0e7bff3deeea3e8d5` |
| [Phase assembly](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests.lean) | `68d01f6eb90fda3be94315d1f3dfa99f5c48676cc0d7cf9538713cb1bbf6f24e` |
| [Sprint receipt](astra63_w23_lean4341_row31_phasetests.md) | `fca8a6447a7165861254c9242b09642fe69387592d1709e42afbdf42a60bfd7d` |

Prompt Lean block 1, tar member and working archive are byte-identical. Block 2 is the *comparator interface* *(pinned Tier-1 external import)*, SHA-256 `f3c3a370e897939a1dae4b1e94a5bf1e8880697d7e157c881eea801aa4ced60e`. It supplied no implementation. Block 3 equals the real adapter with only comment lines 49, 235, 314, 1079 and 1325 omitted. I used the intact adapter. Prompt blocks 4 and 6 are `Candidate.lean` (`c004836b9a8e765bbd12d3fe891d92d7a9d0dd71cfb46e6e5d830b7a10eeee4f`) and `Cuts.lean` (`d8e0d80f2b954bff953ca9fc65ab62b89b2170f765fdf4e53458e7896a67bee7`). Block 5 matches the sprint guard (`e168b2c01801ab1533cbe0cbf387f3d391eb83e772c713de0e7b4164cc2432c7`).

## 1. LOAD-BEARING PROVED

### 1.1 · Kernel boundary · 001 [implication | kernel_verified | universal] · exec: true

All Lean and arithmetic runs used a fresh private stage on the existing AWS worker. The Lean executable, Mathlib inputs, package objects, upstream build, archive object, checks and logs were isolated. The toolchain was Lean **4.34.1** at `5045d0056413266e57c625dcd7c365b10e377c52`. The Mathlib pin was `d13f23b723b8a846827a245b89c10fc7d3f11612`. I compared the source inventory, package revisions and solver source to the [prior receipts](../wave-21/astra63_w21_lean4341_close_row31_row27.md). The build used `[trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct]`. No local build, other sprint objects, newer oleans, cloud restore or instance changes.

| Build input | SHA-256 |
|---|---|
| Lean binary | `e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550` |
| `leanchecker` | `ccef1bfe9bfeecea65137d94a69033c1a89f360711f50fa3178e7ba3e696fcbe` |
| Source bundle | `d9248e9e86fb6a7e7ab34b9ab793a547463eaf3035e05c05c7c69dcedeefdaf1` |
| Verified 10,492-source inventory | `4245274f1529bc80219a5dcbfb18257993bd6eb2870cf13f60271de5c6b2ba9f` |
| Solver source | `cabe0dec029782e45f1692036f313fb00fe6a5125a5968f0baf5385281a377b1` |
| Archive object | `abfe72ec910222bf4085822c570483832aa4548c0ac26ee7f494153fbb7324c1` |
| Solver object | `a868f9870193e8db194a9d2aa4c731cb146a71c5a741ca6d97f6e81fa0956771` |
| Adapter object | `a3a85546fef621d9f839de8e9d178eb3fff4f172a7983c3b2822c9a0ee38aecf` |
| Candidate object | `9a564cfeaf02dd60a61bddd7aebdf5db56436f05c9c44127851e9187784c0ebe` |
| Cuts object | `4ebbbbc4496bb9e235d9aedf16e6da2996d4c8bcd611a7501f5a4bbf2b3867b8` |
| Rebuilt sprint assembly object | `f3244fbe4a02a76e6aa2c6b78a939691df08d9b318fb807be60e5624baa85228` |

The first dependency scan missed `import all`. I corrected the graph, continued from recorded successful objects and checked the complete 1,328-module solver closure. The archive alone emits its expected line 213 `sorry` warning. Its theorem serves only as a negative control and a source of the target type. No proof credit attaches to that declaration.

**Originals, exactly as received.** I ran `lean -j1 -o` from the frozen path and `leanchecker -v` on each successful module. The replay column reports a second check, rebuilding the full reachable proof graph in an empty kernel. Counts include generated declarations and auxiliary proofs. They measure coverage only.

| Submitted module | Compile | leanchecker | Fresh logical roots | Dependency closure | Axioms |
|---|---|---|---|---|---|
| Row31PhaseAdditions | Fail, ten error sites | No object | — | — | Error recovery uses `sorryAx`. Excluded |
| Row31SeedAdditions | Pass, two style warnings | Pass | 36/36, 31 theorem entries | 16,052 | Allowed only |
| Row31CutAdditions | Pass | Pass | 12/12, 10 theorem entries | 74,289 | Allowed only |
| Row31ClosureAudit | Fail, line 124 | No object | — | — | No certificate |

**Separate review copies and controls.** These results leave the original pass count at two. Both repaired copies compiled with `-DautoImplicit=false -DwarningAsError=true`.

| Review module | leanchecker | Empty-kernel replay | Dependency closure | Scope |
|---|---|---|---|---|
| Row31PhaseAdditionsFix | Pass | 29/29 | 59,756 | All theorem entries. Only this version receives credit in 002–003 |
| Row31ClosureAuditOptions | Pass | 19/19 | 9,930 | Zero theorems. Two generated partial recursion implementations excluded from the 21 entries |
| ContactGuard | Pass | 8/8 | 14,239 | Unit-circle witness and finite window |
| ForcedGuard | Pass | 1/1 | 14,376 | Lower bound forced by a tail |

Every successful graph above had zero flagged dependencies. No graph in the two tables uses the solver or the archive proof. The additional conditional base check covers the genuine solver via the transitive closure of `w22bConditionalComposition`, `fromTrusted`, `CheckP5.actualCut` and `CheckP5.mustAnswer`. Its closure has 144,214 entries, all three allowed axioms, zero violations and no archive proof. All four roots passed replay into an empty kernel using the unchanged `AuditV5.lean` (SHA-256 `df9c32b69f97255518636d747bbceed4e78a0b1a15ee74f83e50f2cab11f5ff2`). The replay log SHA-256 is `c72dd610d6d6ba6bb60d4d2af71920467c2927f69dd8e100a3f43ceaf2cd3bc5`. The unrelated private Mathlib Chevalley lemma ending in `.statement` is the only suffix match. These dependency counts overlap.

**Axioms.** In addition to transitive checking, I ran `#print axioms` on the named results, three solved clauses, solver, composition, phase assembly and audit entry point. Of 67 positive checks, 60 returned exactly `[propext, Classical.choice, Quot.sound]`, four returned only `propext`, three used none. Both review inequalities separately returned the permitted triple. There were zero occurrences of `sorryAx` or custom axioms in any accepted graph. The negative control `SkolemPositivity.statement` itself returned the permitted triple plus `sorryAx`. Compiling an import, or the metaprogram that checks other proofs, establishes no theorem about the target.

**Failures and minimal edits.**

* Phase lines 42, 48, 69, 78 need the function argument of `Finset.le_sup`. Lines 243, 244, 246 and 261 use the wrong side for addition in this version. At 246 the factor also needs the type annotation `0 ≤ 2*E`. Lines 288 and 292 need the iff lemmas `mul_le_mul_iff_right₀` and `mul_lt_mul_iff_right₀` for cancellation. The inline patch changes only proof terms. Lean's recovery output on the failed source, including `sorryAx` in downstream #prints, earns no credit.
* Seed lines 37 and 50 trigger `unnecessarySimpa` and `unnecessarySeqFocus`. Its original receipt is for ordinary compilation. Cut imported the prompt's actual `Cuts` built over `Candidate`. Neither used a substitute interface.
* ClosureAudit calls the unavailable `Lean.Options.setNat` twice. Replacing just these two calls by `set` gets the separate client through compilation. It correctly rejected `#row31_closure_audit Row31.fromTrusted Row31.fromTrusted Row31.fromTrusted` at the first complete-type comparison. There is no successful invocation on closed proofs. Section 4 gives an independent budget obstruction.

**Complete kernel type comparisons.** I obtained the type of the lower-case archive theorem from the unchanged module. Both that type and upper-case `Statement` are definitionally equal to the literal right-associated ten predicates, in order. Reversing the first nine gave false. The same exact environment accepted the sprint assembly rebuilt here. The full-type column always precedes any binder removal.

| Declaration or check | Full type tested against | Kernel result | Diagnostic conclusion only |
|---|---|---|---|
| `Solvers.solve_correct` | `Row31.EVSpec` | true | — |
| `classFormExists`, `classFormCount`, `simpleList` | Respective literal clauses 1, 2, 8 | true each | — |
| `fromTrusted`, `w22bConditionalComposition` | Archive type | false each | true after 2 premises |
| Same two | `ArithmeticCharts → PhaseTests → Statement` | true each | — |
| Same two | `ArithmeticCharts → Statement` | false each | — |
| `phaseTests_of_QE` | `PhaseTests` | false | true after 3 premises |
| `fromChartsAndQE` | Archive type, then `ArithmeticCharts → Statement` | false for both | Archive after 4 premises |

I also reconstructed both sprint signatures with `KernelSpec`, `Reflection` and `Computable₂ Phase.Encode.run` in that order, adding `ArithmeticCharts` first for the archive implication. Both complete comparisons returned true. A further kernel comparison against each of those three individual phase obligations found zero matches among 35 Seed, 12 Cut, 27 repaired Phase and 15 repaired client entries with no universe parameters. The existing [sprint receipt](astra63_w23_lean4341_row31_phasetests.md) agrees. The output SHA-256 for this additional pass is `2b8cfe3487c4f7d2311f43c2e7e938ca7f79a59bcdab36bafa8399a07cc2da6d`.

The named proofs `Row31.phaseTests_proved`, `Row31.arithmeticCharts_proved` and `Row31.fromChartsOnly` are **absent**. No equality result exists for an absent proof. To test equivalents under different names, I scanned every stored declaration with no universe parameters in the four importable review targets, the phase assembly, Scope, Enumerate, Cuts, Candidate and v2. Zero complete types matched the archive, `ArithmeticCharts`, `PhaseTests` or the one-premise `fromChartsOnly` type. This is a finite statement about those declarations. No impossibility of constructing such a proof follows.

**SHA-256 receipts.** Dashes mean that compilation produced no usable object.

| Module | Object | Compile output | Empty-kernel output |
|---|---|---|---|
| Phase | — | `be210dde456a178fd7e6ab0602734faf860038b47628401d9f75ee9dff36b32b` | — |
| Seed | `97ca6e5d384ec41e0584af5a9623730d8a7587a6924342ca6c40282a196943af` | `2bd527cf43a0bc5f60f3df533ea3e3f6398040b5f805514162244331cd261e73` | `c594d663cd069e253dbe74da9cf6682540ad6625cb5bae4596d653c9d4efb4d8` |
| Cut | `5525422dfa300975cfdff876a31f3506fda20e021ef8e004f42084bc822f71b9` | `15711d4886722b3c98a197b12ad64b23f5369366fd33b76a18df0de373ff1329` | `69d1ee3406c2bb3fd09c6fae7d4fbf9b859c249329f867c5d50ac2c6336ae4d6` |
| Audit | — | `26b6915bc8805ab15063eff6539ecbc512e428630ca60f3898a71c636d39ce80` | — |

| Review binding | SHA-256 |
|---|---|
| Phase repair, source | `6cfb81c4cc6c830f58c8b4755d1528ab7c38f90e471e6000abef65cf1039d842` |
| Phase repair, object | `59c5ed73e5b95a11127a20e3dd1f79a70f9df695793f28ba6a9593de342e7c3d` |
| Audit API repair, source | `ca5546b529413d42f3b7e76844bfff84c99603d5b92dd93a938933401175711e` |
| Audit API repair, object | `d60259118aee23afd85f73b000d0ff98b90ae83994f959dcd9d6759272f9cfec` |
| `#print axioms` with three signature checks and negative control | `9dae65a152f80bfa2fd77c19049f6eeeec0739b05ea9b7f2cc114c39e388753c` |
| Literal and reversed controls | `bbd0bbc8a10e649351d09a9cbd74e9193e07c068fe6e4b692316dbea9c31de64` |
| Kernel target comparison log | `a13e77b982378290ccc2bb163a730d94becdc9c3411c925e1984c4882c9bbe3e` |
| Gap and forced-gap replay logs respectively | `202496cd45b0659da7f3af381ec53afb1d52a995ab598cfc9fa5bb1d732c1ab4`, `9b3316a3d54d45d2e45c54a50b6eebc766f30fef5aaf0c1ae7607112a7c367d2` |

### 1.2 · What the proposed lemmas establish

**002 [implication | kernel_verified | universal] · exec: true.** For every `Presented d β Q`, the recurrence equation and `value_dataOf` give `IsClassForm (value d) 1 0 β Q`. The same construction on a second witness puts both in `unique_form` with identical sequence and indices, even if the hidden recurrence data were given differently. Its bijection matches both the bases and the polynomials. The two modulus suprema compare in opposite directions using this bijection and its inverse. Filtering by the resulting equal modulus carries the dominant sets across. Taking the degree supremum, slot count and both finite sums then preserves `dominantDegree`, `dominantCount`, `dominantPart` at **each independent real x and natural m**, and `dominantLead`. This transports `FixedTop`, stability, oscillation, the same oriented circle, criticality and tameness. For the following paper example the nonempty guard is essential. On `(([1,0],[2,0]),1)` the even order-two period samples only zero. There is no nonempty presentation to export. These lemmas overlap the sprint's `same_form` and `part_eq`. They do not encode a sample.

**003 [equivalence | kernel_verified | universal] · exec: true.** For real $v,B,E$, the minimum of $v(1-c)-Bs+E$ on $c^2+s^2=1$ is $v+E-\sqrt{v^2+B^2}$. Cauchy–Schwarz is attained at the normalized pair $(v,B)$ when nonzero, and the zero pair gives a constant. Nonnegativity is equivalent to $v+E\ge0$ and $B^2\le E^2+2Ev$. The sign guard before squaring is necessary, as $(v,B,E)=(0,0,-1)$ shows. At $(0,1,1)$ the minimum is zero and the weaker sufficient quadratic test fails. With `CircleFormula`, $A>0$, $E\ge0$ and $v=AN+C$ satisfying the sharp pair, both inequalities persist for $x\ge N$. Multiplying by $\rho^m\ge0$ works for every $m$, with no irrationality or sign restriction on $B$. This can satisfy the uniform false arm of `PhaseTests`. It does not change the literal quadratic disjunct or give a necessity claim on a nondense phase orbit.

For positive scale $S$, replace $(x,m)$ by $(Px+r,Pm+r)$ in the same formula. The new parameters are $S(PA,B,Ar+C,E)$ and $(P\xi,\tau-r\xi)$. Therefore the inclusive threshold on the original $B$ is $7PA$. With $A=1$ the cases $7P-1,7P,7P+1$ separate the strict and inclusive sides. The archive critical expression has **plus** imaginary coefficient, so it uses $-B$ in this orientation, as in v2 `critical_not_tame`. For the order-six stress family $S=5^r$ gives $E=-5^r<0$ even at $r=P-1$. At $m=0$ the index is $r$. When $A=1,E=0$ and $P>1$, using an unscaled threshold of 7 would misclassify $B=7$. Scalar boundary comparisons do not establish the full class or diagonal cofinal returns. The latter require the one-sided argument of `circle_negative`.

**004 [equivalence | kernel_verified | class] · exec: true.** Put $P=\operatorname{skolemPeriod}(2)=64!$, $M\in\mathbb N$, $u_n=n-PM$. The ascending coefficients $[-1,2]$ and initials $[-PM,1-PM]$ have height bounded by $PM+2$ and polynomial $(X-1)^2$. At residue zero the single base is 1 with nonzero polynomial $PX-PM$. Its modulus is 1 and its tail is empty, so `Gap` holds at $w=1/2$ for all natural $(C,T)$. For this witness local empty coverage is equivalent to $M\le C$. If $M>C$, the value at $m=M$ is zero. If $m>C\ge M$, the absolute dominant value is $P(m-M)\ge1>2^{-m}$. This includes $C=M=0$. For **any** gap in a full `SeedSpec`, empty seed implies every exact dominant zero is at or below $C$, since $w>0$. It gives no converse for general small nonzero values.

**005 [implication | kernel_verified | universal] · exec: true.** Let $h_z$ have two empty monomials with single coefficient pairs $(1,1),(z,0)$ for $z\in\mathbb Z$. The lists distinguish $z$ even though `Coeff.eval` uses total division and the second term is zero in every field. At any arity the empty products are one. A monomial containing index $n$ at arity $n$ evaluates to zero, including $n=0$. See the *decoder* *(pinned Tier-1 external import)* and `Patch.outside` at line 622. Equal `Poly.val` at this patch and primitive element gives equal outside opens and equal exceptions. For value one, the open is precisely $p.U$. Its complement is closed and proper because the fixed realization has a single nonempty patch. Thus for **every** valid node, every positive integer reply constant, and every $z$, `Charts` forces a terminating response with strictly smaller rank for every child, including incorrect replies. Equality of the response lists is not required. A zero polynomial instead has universal exception and triggers no such requirement. This gives neither a canonicalizer nor a handler.

### 1.3 · Arithmetic replay · 006 [theorem | unchecked | finite_test] · exec: true

I ran `python3 -IB row31_contact_counterexample.py` with assertions enabled and compared stdout byte for byte to the supplied JSON. It matched. Some JSON labels are literal strings. In particular the program does not itself compute the normalized count, derive the infinite-order proof, or factor the support of every displayed index.

The independent `Control.py` below uses two second-order integer recurrences and modular powers. It gives $q_0=11,q_1=-109,q_2=108971$, each prime in absolute value. The products of distinct prime divisors of $|b_3|,|b_6|,|b_9|$ are $11,22,1199$. After excluding places over 2 and 5 the resulting counts are $\log11,\log11,\log1199$. At $P=1,m=3$, $1-z^3=(242-44i)/125$ has valuation one at inert 11, contributing $\log121/2$. Here $u_3=484>5^3$, so **no** $w<5$ gives that small-value witness. The separate $u_6=7744<(9/2)^6$ does pass with $11\nmid6$. Neither raw example uses the archive period. At $m=1$ and $P=1$ no nonexcluded contact remains. At zero the point is on the divisor and is outside the test.

For the distinct order-six stress sequence, convolution of $(X-5)^2(X^2-6X+25)^2$ gives the specified ascending recurrence $[-15625,13750,-5775,1460,-231,22]$, initials $[-1,-3,39,601,3983,13685]$ and height 15625. The finite verifier checks just those data for that sequence. It does not execute a full order-six classifier.

### 1.4 · Direct contact on the entire orbit · 007 [counterexample | unchecked | class] · exec: false

**PROVED-FULL on paper, pending cross-family audit.** For $K=\mathbb Q(i)$ put $\pi=2+i$ and $z=\pi/\bar\pi=(3+4i)/5$. Fix **any** positive integer $P$ and **any** finite excluded place set $S$ over $s$ rational primes. Write $N_S(m)$ for homogeneous truncated contact of $[z^{Pm}:1]$ with $X-Y=0$ using these exclusions. For every integer $t\ge s$,
\[
  N_S(3^t)\ \ge\ \frac{(t-s)(t-s+1)}2\log 3.
\]

Here is the audit of the quantifiers and normalization.

1. Write $\pi^n=a_n+ib_n$. Then $b_0=0,b_1=1,b_{n+2}=4b_{n+1}-5b_n$. Thus $b_n\equiv4^{n-1}\pmod5$ for $n\ge1$, and $a_n^2+b_n^2=5^n$ implies coprimality. Reduction of $\pi^n=\bar\pi^n$ modulo $(2+i)$ would give $0=4^n$ in $\mathbb F_5$. Hence $z$ has infinite order. In particular each positive index is off the divisor and the contact support is finite, as needed for `finsum`.
2. Set $n=3^j$ and $q_j=3a_n^2-b_n^2$. Cubing gives $b_{3n}=b_n q_j$. Modulo 4, $\pi^2\equiv3$, so for odd $n$ we have $a_n\equiv2\pmod4$ and $b_n$ odd. Consequently $q_j\equiv3\pmod8$, excluding $0,\pm1$. Frobenius modulo 3 gives $b_n\equiv(-1)^j$, hence $q_j\equiv-1\pmod3$. Modulo 5 the norm gives $q_j\equiv b_n^2\ne0$. A common prime of $q_j,b_n$ would be different from 3 and divide $a_n$ as well. Since $b_{3^t}=\prod_{j<t}q_j$, the $q_j$ are pairwise coprime.
3. Pick any positive prime $p_j\mid q_j$. These primes are distinct and avoid $2,3,5$. At **each** place above $p_j$, divide $q_j=\pi^{2n}+\pi^n\bar\pi^n+\bar\pi^{2n}$ by the unit $\bar\pi^{2n}$. The residue of $z^n$ satisfies $U^2+U+1=0$ and is not one. Thus $z$ has exact order $3^{j+1}$ there. It divides $p_j-1$ in the split case and $p_j+1$ in the inert case, where Frobenius acts by inversion. The quotient is even, so $p_j\ge2\cdot3^{j+1}-1$. In fact all $p_j>9$ since $p_0=11$.
4. If $3^t\mid m$, every $j<t$ gives contact since the order divides $Pm$, **without any restriction on the prime factors of** $P$. At these places both coordinates and the equation are primitive with scale one. This is exactly the *homogeneous hit test and count* *(pinned Tier-1 external import)* with the identity field map and absolute degree two. Each unramified rational prime contributes $\sum_{w\mid p_j} f_w\log p_j/2=\log p_j$ when its group is intact. Discarding a whole split group if even one of its places is excluded loses at most $s$ groups. The retained $j+1$ sum to at least $1+\cdots+(t-s)$. This proves the bound, also for positive multiples of $3^t$. At $t=s$ it only asserts nonnegativity. Since $\log(3^t)=t\log 3$, the quadratic lower bound defeats every eventual $A\log m+B$ bound on the full orbit.

The ascending recurrence $[125,-55,11]$, initials $[0,4,64]$, has roots $5,\pi^2,\bar\pi^2$ and
\[
 u_n=2\cdot5^n-\pi^{2n}-\bar\pi^{2n}=4b_n^2.
\]
At residue zero use $P=\operatorname{skolemPeriod}(3)$ for the archive. The three powers remain distinct. The normalized dominant form is $2-v-v^{-1}=-(v-1)^2/v$, $v=z^{Pm}$. The square has the same truncated support. Adding the toric boundary via $XY(X-Y)$ retains every constructed contact and makes the log-canonical degree on the line one. On the product with $x=m$, the vertical boundaries contribute no cancellation at these primes when $m=3^t$. In Segre coordinates $x_{\rm den}(v_{\rm num}-v_{\rm den})$ retains the same hits. This is an argument about the stated homogeneous presentation. It does not construct a Lean `Solvers.Problem`, `Realization` or `Excess` witness.

### 1.5 · How far the obstruction extends to small values

**008 [theorem | kernel_verified | universal] · exec: true.** The review additions `ContactGuard.lean` and `ForcedGuard.lean` below are independent of the submission. For every unit complex $Z$, some integer $1\le h\le9$ has $|1-Z^h|^2\le8/9$. Put the first ten powers into nine squares of side $2/3$ and subtract the two indices in one square. Thus for any positive integer $L$ and $\rho>0$ a **single** $w=\rho(1-1/(90L))$ works for every $1\le N\le L$ at some $m=Nh$. Bernoulli gives $(w/\rho)^m\ge9/10>8/9$. Use $Z=z^P$ as the base of the window lemma. At $N=3^t$ **all** the selected $p_j$ still miss $m$, since $h\le9$. The gap may depend on $L$. Conversely, on this very same three-root example the valid choice $w=1/2$ excludes every $m\ge1$, since $4b_{Pm}^2\ge4$. Thus the unguarded orbit bound cannot be read as a counterexample for a fixed chosen scale.

**009 [counterexample | unchecked | class] · exec: false for the recurrence and contact argument.** Even allowing the seed to choose its gap does not yield a bound with data-independent parameters. The following stronger stress test uses the archive period and a nonempty tail. The analytic inequality in it is separately kernel-checked in `W23Contact.forced`.

Fix any $P>0$ (in particular $P=\operatorname{skolemPeriod}(4)$), finite $S$, natural $C\ge1$, proposed cutoff $M$ and real $A,B$. Take $t\ge s$ with $N=3^t>\max(C,M)$ so large that the lower bound in §1.4 exceeds $|A|\log(9N)+B$. Choose an integer $R=5c\ge90PN$ with $c\equiv1\pmod{\prod_{j<t}p_j}$, possible in an unbounded arithmetic progression. Each selected prime then sees $R\equiv5$ and $R-1\equiv4$. Consider
\[
 u_n=2R^n-(c(3+4i))^n-(c(3-4i))^n+(R-1)^n.
\]
This is an integer recurrence with monic polynomial $(X-R)(X^2-6cX+25c^2)(X-(R-1))$ and nonzero constant term. Use the negatives of its four lower coefficients, the first four values, and the maximum of their absolute values as height. At residue zero the four powered bases are distinct by the modulus gap and nontorsion. Their constant coefficients are $2,-1,-1,1$. The tail has mass one. Thus there are admissible gap pairs with this $C$. Choose $T$ so that $(R-1)^P(1+1/(T+1))<R^P$ and use the left side as $w$. **Every** admissible $T,w$ satisfies $w\ge(R-1)^P$ by `Gap`.

Apply the nine-square argument to $z^{PN}$. For some $1\le h\le9$, $m=Nh$ gives
\[
 \frac{|D(m,m)|}{R^{Pm}}=|1-z^{Pm}|^2\le8/9
 < 9/10 \le 1-Pm/R \le (1-1/R)^{Pm}.
\]
Consequently $m>C$ and $|D(m,m)|< w^m$ for **all** those gaps. The same $m$ gives $N_S(m)>A\log m+B$ and the selected primes miss $m,c,R,R-1$. The inequality concerns the dominant part alone. The added tail controls the admissible scales.

The datum changes with $t$. The order is **first** $P,S,C,M,A,B$, **then** a datum and one $m$, **then** every admissible gap. It gives no infinite violating sequence for a single fixed datum with its own chosen gap, cutoff and excluded places. Nor does `SeedSpec` force any particular chart or divisor. Its quantifier is $\forall$ presented witness $\exists w$ followed by coverage, and a node's `hit` need not equal either a numerical visit or a finite-place `Contact.hit`. This distinction is decisive.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.1 · Program obligations · 010 [implication | unchecked | universal] · exec: false

The response correctly denies closure. The current sprint narrows the missing work beyond that response. In [v2 lines 2238–2251](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2238), **one** computable $b$ on arbitrary data must satisfy the existential true branch and the universal false branch. Empty data cannot justify true. The same applies to the all-zero sequence `(([1],[0]),0)` and mismatched lists. For the former, the empty sum is a class form, so uniqueness precludes positive length. For the latter, `dataOf` forces equal lengths. The response supplies no proof terms for those guard tests. The sprint has [separate executable examples](../lean_direct/row31_phasetests/Tests.lean#L54). The first false option requires both the degree/count exclusion and the absence of stability and oscillation. The second ranges over independent $x\ge b_2$ and **all** natural $m$. The last requires a circle with $A>0,E\ge0$. It allows either $v=A b_2+C\ge0$ and $B^2\le2Ev$, or the separate irrational, count-six, strict $0<B<7A$ alternative with $E=0$. The critical true option needs $A>0,B\ge0$, irrationality and $E<0$ or $E=0,7A\le B$. The support lemmas do not synthesize this $b$ or certify its code.

| Current target | What would discharge it | P5 contribution |
|---|---|---|
| [`Hermite.Sym.KernelSpec`](../lean_direct/row31_phasetests/Recover.lean#L15) | Prove squarefree reduction and signature evaluation on symbolic fractions, with correct continuations | None of the circle inequalities relates list division to real polynomial division |
| [`Phase.Encode.Reflection`](../lean_direct/row31_phasetests/Compile.lean#L156) | Show guarded truth of each sentence exactly matches its query. [`PatternSpec`](../lean_direct/row31_phasetests/Scope.lean#L121) suffices | Transport is useful once witnesses have been decoded. Slot encoding, Horner, masks and quantifier shifts still need proofs |
| `Computable₂ Phase.Encode.run` | Encode the actual evaluator and justify simulation of its continuation branches, for example by an explicit finite instruction stack | No evaluator computability proof |
| [`ArithmeticCharts`](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2661) | One computable seed and partial recursive question and response with `SeedSpec` and `Charts` | The zero and alias examples constrain any proposed implementation |

**Next kernel action.** Prove a division lemma for [`Sym.divAux` and `divide`](../lean_direct/row31_phasetests/Symbolic.lean#L179). Interpret each fraction as numerator divided by denominator at the environment and maintain nonzero denominators. The existing [`read`](../lean_direct/row31_phasetests/Polys.lean#L16) reads only numerators and is sufficient for `Plain` inputs. It would read the constant $1/2$ as 1 after a general normalization. For a nonempty divisor list with evaluated leading coefficient one and no padded leading slot, prove $p=qQ+r$ under fraction evaluation and $r=0$ or $\deg r<\deg q$, preserving denominator validity. Induct on the fuel with dividend length bounded by fuel. One step cancels the leading slot even if it is zero, and `take` drops exactly that slot. Check $p=X^2+0X^3$ divided by $q=X+1/2$, giving $Q=X-1/2$ and $r=1/4$. Include constant divisor and short dividend cases. This addresses an actual premise of `KernelSpec`. It leaves the Euclidean recursion, pivot congruence and the two other phase premises open.

### 2.2 · Why the active routes survive [implication | unchecked | class] · exec: false

I found no counterexample to `PREMISE-5` (bounded relations), `PREMISE-6` (phase decision using those relations), or `PREMISE-7` (the further moving-fibre reduction). The response still relies on 5 and 6 for its paper phase route and on 5, 6 and 7 for the geometric reduction. None of these labels serves as an axiom in the replayed proofs.

* [Coach #6 §§1.3–1.4](../coach_reviews/review_06_gpt_20261214.md#L60) use bounded exact multiplicative relations, orbit closure and Hermite sign queries. They never infer a prime-support statement for $1-v$. Torsion must be kept, as for $i$ with kernel $4\mathbb Z$. A continuous zero does not imply a sampled zero. The cost of an actual contact plays no part in these phase decisions.
* [Coach #6 §1.11](../coach_reviews/review_06_gpt_20261214.md#L317) gives, for a specified algebraic gap, an effective cutoff and exponentially close **archimedean** approach to a moving zero fibre on small values. It does not identify those visits with finite-place contacts. On the affine family the zero fibre ceases after $M$, precisely allowing the increased cutoff. For the three-root example the fibre persists while the $1/2$ gap has no positive-index visit. In §1.5 the threshold may vary with the datum and gap.
* [W22B-P5 R9](../wave-22/astra63_w22b_triage_p5.md) remains an implication. If every new rational prime divides $m\ge1$, the degree-weighted cost is at most $\log\operatorname{rad}(m)\le\log m$, apart from separately priced fixed places. At $m=1$ the new term is zero. The older $r>0$ warning for factors $Pm+r-1$ remains. The new failure occurs even with $r=0$. The current proof rules out inferring that support from unit coordinates alone. The grouped sum under its premise survives.
* For [`SeedSpec`](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2526), validity covers every returned seed node, even on invalid data. Coverage starts at $C<m$ and includes equality with $w^m$. For [`Charts`](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2648) the same request and realization, including field, patch, both heights, degree one, contact and positive tolerance, must serve **all** proper closed replies and positive constants. The program sees only the node and the code pair. Correctness can guard child validity. It cannot guard termination or rank drop. At $m\ge t.1$ the parent hit requires a child hit or strict `Excess`, including the discriminant term and all lifts. The `actualCut` equivalence permits reasoning under correctness for this coverage step. It gives no executable correctness test. This leaves A1 open beyond the numerical gap and the necessary zero test. For example, at $\rho=3,\rho'=2,w=5/2$, the gap comparison $2(1+1/(T+1))\le5/2$ holds at $T=3$ and fails at $T=2$. A2–A3 need a realized request, exact contacts, treatment of omitted patches, both tolerance budgets and exceptional descendants. A4–A5 need an actual program for arbitrary admissible replies with the coverage proof above. The adapter already supplies the subsequent conditional descent.

## 3. HUNCHES & UNEXPLORED BRIDGES

**011 [conjecture | unchecked | class] · exec: false.** Count only a suitable boundary while transferring proximity to the moving zero fibre through a separate height inequality, or prove the cost on the selected chart hits. The first construction to test is one persistent moving-circle fibre with its exact compactification, multiplicities, omitted patches, both tolerance budgets, contact code and a response on every admissible cut. A boundary-only count loses the zero-divisor contribution unless the height comparison recovers it. No such comparison is proved here.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

| Failed assertion | Witness | Exact surviving scope |
|---|---|---|
| Fixed $P,S$, all orbit points have direct contact at most $A\log m+B$ eventually | §1.4, $m=3^t$, with a quadratic lower bound in $t$ | A different divisor, or cost proved only on specified visits |
| Fixed cutoff and exclusions give such a bound across order-four inputs by choosing a better admissible gap | §1.5, nonempty tail and the same violating index for every admissible gap | Data-dependent cutoffs, exclusions or cost constants, and other geometric presentations |
| Empty tail plus numerical `Gap` permits empty list at zero cutoff | §1.2, $M=1,C=0,m=1$ | Empty coverage on this form holds for $C\ge M$ at $w=1/2$ |
| A finite literal whitelist may diverge elsewhere at a valid node | §1.2, choose an unrecognized $h_z$ and reply constant 1 | Semantic normalization or a proved fallback is possible |
| A conditional type closes the archive | Full type comparison in §1.1 | Conditional reduction only |

**012 [counterexample | unchecked | instance] · exec: true.** The four-million-step audit is insufficient even after repairing its API. Every pop consumes fuel, including duplicates. An unseen name enqueues **every occurrence** in the type, proof or value, plus the constructor and recursor references listed by the client. Completing a root therefore requires one plus the sum of these list lengths over its distinct reachable names. This is independent of the order of traversal. The inline `FuelLimit.lean` memoizes expression sizes while preserving multiplicities and uses a separate worklist of unique outgoing edges to reach actual dependencies. On just 5,769 reachable declarations of the mandatory `solve_correct`, that subtotal including the initial pop was **4,056,766**. One plus the number of distinct outgoing edges per declaration summed over this prefix was 67,808. The largest single entry, `AlgebraicGeometry.PresheafedSpace.stalkMap.comp`, contributed 1,920,707 occurrences. The output SHA-256 is `df59f5b1e44941e8301fea753181bccda0a3909996d642f46c91f8ddc2fc5305`.

This is a lower bound on a successful traversal. The original command failed during elaboration. No timeout or acceptance of a bad proof is claimed. A replacement should deduplicate edges before queueing, retain rejection on incomplete traversal, check all trust dependencies and independently replay the actual roots. The separate kernel replay took that responsibility for this review.

**Disposition for the coordinator.** Scope the erratum to the shortcuts above. The earlier multi-family status of the paper routes is unchanged. Register and errata edits are outside this untracked handback. A different family should check the prime-group normalization, the cutoff and gap order in §§1.4–1.5, and the complete Lean types including any repaired versions. A revised source starts its own review history.

## 5. DO-NOT-REDO & KILL CRITERIA

* If a chart charges $1-v$ on the whole orbit at logarithmic cost, reject that estimate with §1.4. If it restricts to hits, first prove membership at the claimed index, with its actual datum, gap and cutoff.
* If constants are claimed uniform across data even after choosing the gap, use the order-four family. If they depend on the input, keep the dependence explicit.
* If an empty list skips a dominant zero strictly after its cutoff, reject the seed. Equality at the cutoff is allowed.
* If a handler can diverge on a constant-one alias, depends on runtime correctness, fails strict child rank drop, or omits $m=t.1$, reject it.
* If a phase compiler needs strict positivity everywhere, test the zero minimum at $(0,1,1)$. If it sends $B=7A$ to the strict small-circle case, reject it.
* If a proof needs binder removal, reaches the archive proof, uses any extra axiom, or fails replay, award no whole-file credit. An unavailable proof has no successful type comparison.

### Reproducibility appendix

The following are **review** sources, independent of the unchanged submission. Source digests include one final LF. Each name in the opening comment is relative to the isolated stage. Only the supporting inequalities are Lean theorems about the new obstruction. The arithmetic and dependency drivers are executable checks. Rebuild the upstream modules in import order, including `import all`, with `lean -j1 -DautoImplicit=false -o`. Place fresh outputs and only the pinned dependencies on `LEAN_PATH`. Compile the archive separately. Compile the intact adapter, Candidate, Cuts and each submitted file, and use `leanchecker -v <module>` on successful objects. Run the driver with `lean -j1 --run DirectReplay.lean fresh <module>` for each module or `spec` with the actual assembly, Cuts, Candidate, adapter and successful modules as arguments. The fresh mode checks every reachable dependency of the selected logical roots via stored constants, rejects extra axioms, checks the archive exclusion and demands the roots in the rebuilt kernel. The separate `#print axioms` checks use Lean's collector.

#### Finite arithmetic cross-check

<!-- source Control.py adfede7c6313810b63046e56fea4d85679c902d30b4d984351b90efca8e1cf0b -->
```python
from math import gcd, prod
from fractions import Fraction as F

def linear(a, b, x, y, n):
    for _ in range(n):
        x, y = y, a*y - b*x
    return x

def imag(n):
    return linear(4, 5, 0, 1, n)

def value(n):
    return 2*(5**n - linear(6, 25, 1, 3, n))

def power(n, p):
    a, b = 1, 0
    for _ in range(n):
        a, b = (3*a - 4*b) % p, (4*a + 3*b) % p
    return a == pow(5,n,p) and b == 0

def primes(n):
    n = abs(n)
    assert n != 0
    d = 2
    while d*d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 1
    if n != 1:
        yield n

groups = []
for j in range(3):
    N = 3**j
    v, r = divmod(imag(3*N),imag(N))
    assert not r and gcd(30*imag(N),v) == 1
    ps = list(primes(v))
    print(j, v, ps)
    for p in ps:
        assert not power(N,p) and power(3*N,p)
        assert (p - (1 if p%4 == 1 else -1)) % (6*N) == 0
        if p%4 == 1:
            assert len([u for u in range(p) if (u*u+1)%p == 0]) == 2
    groups.append(min(ps))
assert len(set(groups)) == 3
assert [prod(primes(imag(n))) for n in (3,6,9)] == [11,2*11,1199]
assert imag(1) == 1 and imag(0) == 0
assert value(3) > 5**3 and value(6) < F(9,2)**6 < 5**6
for P in [1,2,5,6]:
    L = 27
    w = 5**P * (1-F(1,90*L))
    out = []
    for t in range(4):
        N = 3**t
        h = next(h for h in range(1,10) if 9*value(P*N*h) <= 8*5**(P*N*h))
        m = N*h
        b = imag(P*m)
        assert 1 <= h <= 9 and value(P*m) == 4*b*b > F(1,2)**m
        assert value(P*m) <= w**m
        assert all(b%p == 0 and m%p for p in groups[:t])
        out.append(m)
    print('period',P,'indices',out)
```

#### Gap witnesses

Both additional modules passed the compiler, verbose checker and empty-environment replay with zero flags. The closures of 14,239 and 14,376 declarations overlap. Neither used the solver or archive proof. The object hashes are `4e2e393b15b001232eeb91061cd503113fda0dacbf878bf75c88b42df9990c69` and `230818f204c063965b7b6842a0b05a9652fa4acf971136ff387531fbd20ada34`, respectively.

<!-- source extra/v1/ContactGuard.lean 04425c6233ab18a1e0c6c7e70ba038c2bd5f4fa226600daf54f929f7df4ce4b5 -->
```lean
import Mathlib

set_option autoImplicit false
namespace W23Contact
noncomputable section
open scoped Classical

def bin (x : ℝ) : Fin 3 :=
  if x < -1/3 then 0 else if x < 1/3 then 1 else 2

lemma same {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h : bin x = bin y) : (x-y)*(x-y) ≤ 4/9 := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  have hd : -2/3 ≤ x-y ∧ x-y ≤ 2/3 := by
    unfold bin at h
    split_ifs at h <;> first | contradiction | constructor <;> linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hd.1) (sub_nonneg.mpr hd.2)]

lemma near (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ 9 ∧ ‖1-z^h‖^2 ≤ 8/9 := by
  let f : Fin 10 → Fin 3 × Fin 3 := fun i =>
    (bin (z^(i : ℕ)).re, bin (z^(i : ℕ)).im)
  obtain ⟨i,j,hd,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨i,j,hij,he⟩ : ∃ i j : Fin 10, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne hd with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  have h1 (n : ℕ) : ‖z^n‖ = 1 := by rw [norm_pow,hz,one_pow]
  have hr := same ((Complex.abs_re_le_norm (z^i.val)).trans_eq (h1 _))
    ((Complex.abs_re_le_norm (z^j.val)).trans_eq (h1 _)) (congrArg Prod.fst he)
  have hi := same ((Complex.abs_im_le_norm (z^i.val)).trans_eq (h1 _))
    ((Complex.abs_im_le_norm (z^j.val)).trans_eq (h1 _)) (congrArg Prod.snd he)
  refine ⟨j.val-i.val, by omega, by omega, ?_⟩
  have e : z^i.val * (1-z^(j.val-i.val)) = z^i.val-z^j.val := by
    rw [mul_sub,mul_one,← pow_add,Nat.add_sub_of_le hij.le]
  rw [← one_mul ‖1-z^(j.val-i.val)‖,← h1 i.val,← norm_mul,e,
    Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  linarith

theorem finite_window (z : ℂ) (hz : ‖z‖ = 1) (ρ : ℝ) (hr : 0 < ρ)
    (L : ℕ) (hl : 0 < L) :
    ∃ w : ℝ, 0 < w ∧ w < ρ ∧ ∀ N : ℕ, 0 < N → N ≤ L →
      ∃ h : ℕ, 1 ≤ h ∧ h ≤ 9 ∧
        |ρ^(N*h) * ‖1-z^(N*h)‖^2| ≤ w^(N*h) := by
  have hL : (1:ℝ) ≤ L := by exact_mod_cast hl
  let δ := (1:ℝ) / (90 * L)
  have hp : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1/90 := by
    unfold δ
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨ρ*(1 + -δ), mul_pos hr (by linarith),
    (mul_lt_of_lt_one_right hr (by linarith)), ?_⟩
  intro N _ hn
  obtain ⟨h,ha,hb,hc⟩ := near (z^N) (by rw [norm_pow,hz,one_pow])
  rw [← pow_mul] at hc
  refine ⟨h,ha,hb,?_⟩
  have hm : (↑(N*h) : ℝ) ≤ 9 * L := by
    exact_mod_cast (Nat.mul_le_mul hn hb).trans_eq (Nat.mul_comm L 9)
  have he : (↑(N*h) : ℝ) * δ ≤ 1/10 := by
    unfold δ
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hg := one_add_mul_le_pow (show -2 ≤ -δ by linarith) (N*h)
  rw [abs_of_nonneg (by positivity),mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

end
end W23Contact

#print axioms W23Contact.finite_window
```

<!-- source extra/v1/ForcedGuard.lean b01a7ab0b4fe6f8491fa816d048a2bfb422a2d152629d318ac220eaa13cd45a7 -->
```lean
import ContactGuard
set_option autoImplicit false
namespace W23Contact

theorem forced (z : ℂ) (hz : ‖z‖ = 1) (P N : ℕ) (hp : 0 < P)
    (hn : 0 < N) (R : ℝ) (hr : 90 * (P : ℝ) * N ≤ R) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ 9 ∧ ∀ w : ℝ, (R-1)^P ≤ w →
      |(R^P)^(N*h) * ‖1-z^(P*(N*h))‖^2| < w^(N*h) := by
  obtain ⟨h,ha,hb,hc⟩ := near ((z^P)^N) (by simp [norm_pow,hz])
  rw [← pow_mul,← pow_mul] at hc
  refine ⟨h,ha,hb,?_⟩
  intro w hw
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp' : (1:ℝ) ≤ P := by exact_mod_cast hp
  have hr' : 1 < R := by nlinarith
  have hu : 1/R ≤ (1:ℝ) := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have he : (↑(P*(N*h)) : ℝ) * (1/R) ≤ 1/10 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith)).mpr
    have h' : (↑(P*(N*h)) : ℝ) ≤ ↑(P*(N*9) : ℕ) := by
      exact_mod_cast Nat.mul_le_mul_left P (Nat.mul_le_mul_left N hb)
    push_cast at *
    linarith
  have hg := one_add_mul_le_pow (show -2 ≤ -(1/R) by linarith) (P*(N*h))
  have ep : R-1 = R * (1 + -(1/R)) := by field_simp; ring
  have rp : 0 < R := by linarith
  apply lt_of_lt_of_le _ (pow_le_pow_left₀ (pow_nonneg (by linarith) P) hw (N*h))
  rw [abs_of_nonneg (by positivity), ← pow_mul, ← pow_mul, ep, mul_pow]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  linarith
end W23Contact
#print axioms W23Contact.forced
```

#### Audit budget diagnostic

<!-- source FuelLimit.lean e22b9924d9002da41c4c7f8180bd7d741e04ffe83e1dc179bc021becac89dded -->
```lean
import Lean
open Lean
abbrev Memo := Std.HashMap Expr Nat

partial def occ (e : Expr) : StateM Memo Nat := do
  if let some k := (← get)[e]? then return k
  let k ← match e with
    | .const .. => pure 1
    | .app f a | .lam _ f a _ | .forallE _ f a _ => do return (← occ f) + (← occ a)
    | .letE _ t v b _ => do return (← occ t) + (← occ v) + (← occ b)
    | .mdata _ e => occ e
    | .proj _ _ e => do return 1 + (← occ e)
    | _ => pure 0
  modify fun m => m.insert e k
  return k

def occurrences (e : Expr) : Nat := (occ e).run' {}
def count (c : ConstantInfo) : Nat := occurrences c.type + match c with
  | .defnInfo v => occurrences v.value
  | .thmInfo v => occurrences v.value
  | .opaqueInfo v => occurrences v.value
  | .inductInfo v => v.all.length + v.ctors.length
  | .ctorInfo _ => 1
  | .recInfo v => v.all.length + (v.rules.map fun (r : RecursorRule) => occurrences r.rhs).sum
  | _ => 0

def unique (c : ConstantInfo) : NameSet :=
  c.type.getUsedConstantsAsSet ++ match c with
    | .defnInfo v => v.value.getUsedConstantsAsSet
    | .thmInfo v => v.value.getUsedConstantsAsSet
    | .opaqueInfo v => v.value.getUsedConstantsAsSet
    | .inductInfo v => .ofList (v.all ++ v.ctors)
    | .ctorInfo v => .ofList [v.induct]
    | .recInfo v => v.rules.foldl (fun a (r : RecursorRule) => a ++ r.rhs.getUsedConstantsAsSet) (.ofList v.all)
    | _ => {}

def main (args : List String) : IO Unit := do
  let [m,n] := args | throw <| IO.userError "module root"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := m.toName}] {} 0 (loadExts := false) (level := .private)
  let mut todo := [n.toName]
  let mut seen : Std.HashSet Name := {}
  let mut fuel := 1
  let mut edge := 1
  let mut largest := (Name.anonymous,0)
  while !todo.isEmpty && fuel <= 4000000 do
    let v := todo.head!
    todo := todo.tail!
    if seen.contains v then continue
    seen := seen.insert v
    let some c := env.toKernelEnv.find? v | throw <| IO.userError s!"missing {v}"
    let cost := count c
    if cost > largest.2 then largest := (v,cost)
    fuel := fuel + cost
    for a in unique c do
      edge := edge + 1
      if !seen.contains a then todo := a :: todo
  IO.println s!"root {n} prefix {seen.size} minPops {fuel} prefixUniqueEdgesPlusOne {edge} largest {largest}"
```

#### Independent type and kernel drivers

<!-- source Literal.lean 8835a2afc1f3625dde1510ecbfecfdb703cc92cd9998048a95578dad922e281b -->
```lean
import Lean
open Lean

def main (args : List String) : IO Unit := do
  let [m] := args | throw <| IO.userError "module"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := m.toName}] {} 0 (loadExts := false) (level := .private)
  let some fn := env.toKernelEnv.find? `SkolemPositivity.statement | throw <| IO.userError "target absent"
  let names := ["ClassFormExists","ClassFormCount","SignThresholdEffective","PositivityStableOrOscillating",
    "PositivityTame","PositivitySimpleDominant","PositivityOrderFive","simpleListDominant","positivitySimple"]
  let atom := fun x => mkConst ("SkolemPositivity.Arithmetic.Roth.Positivity." ++ x).toName
  let expected := names.foldr (fun a r => mkApp2 (mkConst `And) (atom a) r) (atom "ultimatePositivitySimple")
  for (n,e) in [("target",fn.type),("Statement",mkConst `SkolemPositivity.Statement)] do
    match Kernel.isDefEq env {} e expected with
    | .ok true => IO.println s!"defeq {n} literal ten true"
    | _ => throw <| IO.userError "wrong type"
  let wrong := names.reverse.foldr (fun a r => mkApp2 (mkConst `And) (atom a) r) (atom "ultimatePositivitySimple")
  match Kernel.isDefEq env {} fn.type wrong with
  | .ok false => IO.println s!"defeq target reversed first nine false"
  | _ => throw <| IO.userError "expected false"
```

<!-- source DirectReplay.lean cb11f0afe0ff26c24af6d00a2009d02b26e9d00fa3ad51ef40243dfdce3460d0 -->
```lean
import Lean
import Lean.Replay
open Lean

def must (env : Environment) (n : Name) : IO ConstantInfo := do
  let some ci := env.toKernelEnv.find? n | throw <| IO.userError s!"absent {n}"
  return ci

def same (env : Environment) (a b : Expr) : IO Bool := do
  match Kernel.isDefEq env {} a b with
  | .ok r => return r
  | .error _ => throw <| IO.userError s!"kernel comparison error {a} vs {b}"

def compareClosed (env : Environment) (n target : Name) (e : Expr) : IO Unit := do
  let a ← must env n
  IO.println s!"defeq {n} {target} {← same env a.type e}"
  let mut body := a.type
  let mut k := 0
  while body.isForall do
    body := body.bindingBody!
    k := k+1
  if k > 0 && !body.hasLooseBVars then
    IO.println s!"conclusion {n} after {k} {target} {← same env body e}"

def compareSpecs (env : Environment) (ms : List String) : IO Unit := do
  let tp := (← must env `SkolemPositivity.statement).type
  let one := mkForall `charts .default (mkConst `Row31.ArithmeticCharts) tp
  let two := mkForall `charts .default (mkConst `Row31.ArithmeticCharts)
    (mkForall `tests .default (mkConst `Row31.PhaseTests) tp)
  let targets := [(`SkolemPositivity.statement,tp),(`Row31.ArithmeticCharts,mkConst `Row31.ArithmeticCharts),
    (`Row31.PhaseTests,mkConst `Row31.PhaseTests),(`expectedFromChartsOnly,one)]
  IO.println s!"archive type = Statement {← same env tp (mkConst `SkolemPositivity.Statement)}"
  for n in [`Row31.phaseTests_proved,`Row31.arithmeticCharts_proved,`Row31.fromChartsOnly] do
    IO.println s!"present {n} {(env.toKernelEnv.find? n).isSome}"
  for n in [`Row31.fromTrusted,`Row31.w22bConditionalComposition] do
    compareClosed env n `SkolemPositivity.statement tp
    IO.println s!"defeq {n} expectedFromChartsOnly {← same env (← must env n).type one}"
    IO.println s!"defeq {n} charts_tests_archive {← same env (← must env n).type two}"
  compareClosed env `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct `Row31.EVSpec (mkConst `Row31.EVSpec)
  if (env.toKernelEnv.find? `Row31.fromChartsAndQE).isSome then
    compareClosed env `Row31.fromChartsAndQE `SkolemPositivity.statement tp
    compareClosed env `Row31.phaseTests_of_QE `Row31.PhaseTests (mkConst `Row31.PhaseTests)
    IO.println s!"defeq Row31.fromChartsAndQE expectedFromChartsOnly {← same env (← must env `Row31.fromChartsAndQE).type one}"
  for m in ms do
    let some idx := env.header.moduleNames.idxOf? m.toName | throw <| IO.userError m
    let md := env.header.moduleData[idx]!
    let mut matchesFound := 0
    for ci in md.constants do
      if ci.levelParams.isEmpty then
        for (n,t) in targets do
          if ← same env ci.type t then
            IO.println s!"MATCH {ci.name} {n}"
            matchesFound := matchesFound+1
    IO.println s!"module {m} complete type matches {matchesFound}"

def main (args : List String) : IO Unit := do
  let mode :: ms := args | throw <| IO.userError "mode and modules"
  initSearchPath (← findSysroot)
  let imports := ms.toArray.map fun m => ({module := m.toName} : Import)
  let env ← importModules imports {} 0 (loadExts := false) (level := .private)
  IO.println s!"Lean {Lean.versionString} imports {env.header.moduleNames.size}"
  unless Lean.versionString == "4.34.1" do throw <| IO.userError "wrong version"
  if mode == "spec" then
    compareSpecs env ms
    return
  let mut roots : List Name := []
  for m in ms do
    let some idx := env.header.moduleNames.idxOf? m.toName | throw <| IO.userError m
    let md := env.header.moduleData[idx]!
    let mut accepted := 0
    let mut proofs := 0
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"NONLOGICAL {ci.name} unsafe {ci.isUnsafe} partial {ci.isPartial}"
      else
        if ci matches .thmInfo _ then proofs := proofs+1
        roots := ci.name :: roots
        accepted := accepted+1
    IO.println s!"module {m} total {md.constants.size} logical {accepted} theorem {proofs}"
  unless !roots.isEmpty do throw <| IO.userError "empty"
  let mut todo := roots
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut violations := 0
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let ci ← must env n
    seen := seen.insert n ci
    if let .axiomInfo _ := ci then
      IO.println s!"axiom {n}"
      unless [`propext,`Classical.choice,`Quot.sound].contains n do violations := violations + 1
    if ci.isUnsafe || ci.isPartial || [`SkolemPositivity.statement,`sorryAx,`Lean.ofReduceBool,`Lean.trustCompiler,`Lean.ofReduceNat].contains n then
      IO.println s!"FLAG {n} unsafe={ci.isUnsafe} partial={ci.isPartial}"
      violations := violations + 1
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then todo := dep :: todo
    if let .inductInfo ind := ci then todo := ind.all ++ todo
  IO.println s!"closure {seen.size} flagged {violations}"
  IO.println s!"archiveProof {seen.contains `SkolemPositivity.statement} solver {seen.contains `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct}"
  (← IO.getStdout).flush
  if violations != 0 then throw <| IO.userError "review required"
  let rebuilt ← (← mkEmptyEnvironment).toKernelEnv.replay seen
  for n in roots do
    unless (rebuilt.find? n).isSome do throw <| IO.userError s!"not replayed {n}"
  IO.println s!"fresh kernel replay passed {roots.length} logical roots"
```

#### Separate Phase repair and phase-premise checks

<!-- source Repair.py 86a7f73110e9796a3d2a976e5faebcf03c894110d1e9132bbf01d9a7ad522770 -->
```python
from pathlib import Path as P
lines=P('Row31PhaseAdditions.lean').read_text().splitlines(True)
for i,f in [(42,'fun j => ‖γ j‖₊'),(48,'fun i => ‖β i‖₊'),
            (69,'fun j => (R j).natDegree'),(78,'fun i => (Q i).natDegree')]:
    lines[i-1]=lines[i-1].replace('Finset.le_sup ',f'Finset.le_sup (f := {f}) ')
for i in [243,244,261]:
    lines[i-1]=lines[i-1].replace('add_le_add_right','add_le_add_left')
lines[245]=lines[245].replace('add_le_add_left','add_le_add_right').replace('(by positivity)','(show 0 ≤ 2*E by positivity)')
lines[287]=lines[287].replace('mul_le_mul_left','mul_le_mul_iff_right₀')
lines[291]=lines[291].replace('mul_lt_mul_left','mul_lt_mul_iff_right₀')
P('Row31PhaseAdditionsFix.lean').write_text(''.join(lines))
```

<!-- source Premises2.lean 9599bc6d0b097afae5cd5f97f390748140afe71ca030017c9da59ff3f9436a2a -->
```lean
import DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests
import Row31SeedAdditions
import Row31CutAdditions
import Row31PhaseAdditionsFix
import Row31ClosureAuditOptions

open Lean
set_option synthInstance.maxSize 1000
set_option maxHeartbeats 3000000

def RunTarget : Prop := Computable₂ Row31.Phase.Encode.run

run_meta do
  let env ← getEnv
  let eq := fun (a b : Expr) => match Kernel.isDefEq env {} a b with
    | .ok r => some r
    | .error _ => none
  let tp := (← getConstInfo `SkolemPositivity.statement).type
  let ks := mkConst `Row31.Hermite.Sym.KernelSpec
  let rf := mkConst `Row31.Phase.Encode.Reflection
  let cp := mkConst `RunTarget
  let ar := fun a b => mkForall .anonymous .default a b
  let qe := fun q => ar ks (ar rf (ar cp q))
  for (n,t) in [(`Row31.phaseTests_of_QE,qe (mkConst `Row31.PhaseTests)),
      (`Row31.fromChartsAndQE,ar (mkConst `Row31.ArithmeticCharts) (qe tp)),
      (`Row31.classFormExists,mkConst `SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists),
      (`Row31.classFormCount,mkConst `SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount),
      (`Row31.simpleList,mkConst `SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant)] do
    unless eq (← getConstInfo n).type t == some true do throwError "mismatch {n}"
    logInfo m!"full signature true {n}"
  for m in [`Row31SeedAdditions,`Row31CutAdditions,`Row31PhaseAdditionsFix,`Row31ClosureAuditOptions] do
    let some idx := env.header.moduleNames.idxOf? m | throwError "missing module {m}"
    let mut count : Nat := 0
    for ci in env.header.moduleData[idx]!.constants do
      if !ci.levelParams.isEmpty then continue
      count := count + 1
      for t in [ks,rf,cp] do
        unless eq ci.type t == some false do throwError "check {ci.name} against {t}"
    logInfo m!"{m} examined {count}, phase premise matches 0"
```

### Claim cards

These are proposed rows for the coordinator. All proof references use this report. The working-tree marker and null spans leave the Git pin to the eventual landing. No ledger entries were changed in this review.

```claim-json
{"id":"CLM-W23-P5-001","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"W23 P5 · Conditional endpoint","three_axis":"[implication | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"Unmodified v2, genuine solver, ArithmeticCharts and PhaseTests.","statement_tex":"The conditional composition has both binders in that order and its conclusion agrees with the archive. Its full type differs from the target and the one-binder target.","open_gap_tex":"Both programs still require closed proofs.","constants_exact":[],"scope_counterexample":"The archive proof is unreachable. A permuted literal target fails.","next_target":"Supply closed inhabitants and compare complete types.","requires":["CLM-W22B-P5-001","OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct"],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P5-002","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"W23 P5 · Transfer of presentation semantics (repaired copy)","three_axis":"[implication | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"Only in the separately repaired Phase module. Two nonempty presentations of the same datum.","statement_tex":"An exact matching permutation preserves dominant degree, count, part for independent real x and natural m, lead, fixed top, stability, oscillation, circle, criticality and tameness.","open_gap_tex":"No implementation of a certified sample encoder.","constants_exact":[],"scope_counterexample":"An identically zero progression has no nonempty witness.","next_target":"Use in the per-pattern proof only after decoding the slots.","requires":["CLM-W22B-P5-004"],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P5-003","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"W23 P5 · Closed circle inequality (repaired copy)","three_axis":"[equivalence | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"Only in the separately repaired Phase module. Real v,B,E. For the uniform consequence use CircleFormula, positive A, nonnegative E and v=AN+C.","statement_tex":"Nonnegativity of v(1-c)-Bs+E on the full unit circle iff v+E>=0 and B^2<=E^2+2Ev. At the cutoff this suffices at all independent x>=N and m.","open_gap_tex":"General phase tester absent.","constants_exact":[],"scope_counterexample":"The sharp test includes (0,1,1). Squaring alone would accept (0,0,-1).","next_target":"Preserve equality and the signed orientation under rescaling.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P5-004","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"W23 P5 · Exact empty-list endpoint","three_axis":"[equivalence | kernel_verified | class]","status":"verified_kernel","exec":true,"hypotheses_tex":"P=skolemPeriod(2), u_n=n-PM at residue zero, gap 1/2.","statement_tex":"Gap holds for every natural C,T and local empty coverage iff M<=C. In any full SeedSpec empty coverage bounds every exact zero at or below C.","open_gap_tex":"No converse for arbitrary small nonzero terms.","constants_exact":[],"scope_counterexample":"M=C=0 is allowed while M=1,C=0 fails.","next_target":"Use to test cutoffs before asking for an EV chart.","requires":[],"kills":[{"target":"Empty tail implies empty seed at zero cutoff","instance":"M=1 at m=1","keeps":"Gap and a genuine presentation","drops":"Coverage of the dominant zero"}],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P5-005","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"W23 P5 · Aliased constant-one cuts","three_axis":"[implication | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"Any Charts witness, any valid node and positive integer C.","statement_tex":"All distinct raw cuts with empty monomials and coefficient pairs (1,1) and (z,0) for integer z require a terminating response with strictly lower ranks.","open_gap_tex":"No response program constructed.","constants_exact":[],"scope_counterexample":"An out-of-arity variable instead kills its monomial.","next_target":"Check normalization and total descent before assuming correctness.","requires":["CLM-W22B-P5-008"],"kills":[{"target":"Diverge off a finite whitelist","instance":"Choose an unlisted z and C=1","keeps":"A proper closed cut from the same realization","drops":"Literal recognition"}],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P5-006","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"W23 P5 · Exact arithmetic controls","three_axis":"[theorem | unchecked | finite_test]","status":"qualified","exec":true,"hypotheses_tex":"Gaussian integer arithmetic, raw periods and the specified order-six coefficients.","statement_tex":"The submitted JSON replays exactly. Independent recurrences and modular checks give tripling factors 11,-109,108971 and u_6=7744 for the three-root example.","open_gap_tex":"Finite calculations only.","constants_exact":[],"scope_counterexample":"P=1,m=3 has contact but fails the small-value test. P=1,m=6 passes with w=9/2.","next_target":"Check the order argument separately from the numerical examples.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P5-007","rev":1,"rows":[31],"bin":4,"wall":"W1","title":"W23 P5 · Direct counted zero divisor","three_axis":"[counterexample | unchecked | class]","status":"refuted","exec":false,"hypotheses_tex":"K=Q(i), z=(3+4i)/5, arbitrary fixed integer P>0, finite S over s rational primes, homogeneous v=1.","statement_tex":"Every t>=s gives N_S(3^t)>=(t-s)(t-s+1)log(3)/2. The same lower bound holds on positive multiples of 3^t.","open_gap_tex":"No refutation restricted to a fixed chosen hit set.","constants_exact":[],"scope_counterexample":"A whole unramified group weighs log p, including inert 11.","next_target":"Check the actual counted divisor and hit set.","requires":[],"kills":[{"target":"Eventual logarithmic cost on every orbit point","instance":"m=3^t","keeps":"All fixed periods and finite exclusions","drops":"Uniform support over primes of the index"}],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P5-008","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"W23 P5 · Finite-window small-value witnesses","three_axis":"[theorem | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"Unit complex z and positive scale rho. In the forced case positive P,N and R>=90PN.","statement_tex":"For each positive L one w in (0,rho) gives a hit at Nh with 1<=h<=9 for every 1<=N<=L. In the forced case one h gives strict smallness for every w>=(R-1)^P at base z^P and scale R^P.","open_gap_tex":"These analytic inequalities contain no arithmetic contact model.","constants_exact":[],"scope_counterexample":"The common gap may depend on L. The same h works for all forced gaps at fixed P,N,R.","next_target":"Apply only with the corresponding rate and quantifier order.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P5-009","rev":1,"rows":[31],"bin":4,"wall":"W1","title":"W23 P5 · Guarded uniform-in-data obstruction","three_axis":"[counterexample | unchecked | class]","status":"refuted","exec":false,"hypotheses_tex":"Fix P>0, finite S, C>=1 and real logarithmic constants plus any cutoff before choosing the datum. The archive instance uses P=skolemPeriod(4).","statement_tex":"An order-four integer recurrence with a nonempty tail admits a common later index exceeding the proposed direct-contact bound while satisfying the small-value inequality for every admissible gap at C.","open_gap_tex":"Does not constrain a data-dependent cutoff, exceptional set or different model.","constants_exact":[],"scope_counterexample":"The recurrence scale R grows with the horizon.","next_target":"Test costs with their declared dependencies.","requires":["CLM-W23-P5-007","CLM-W23-P5-008"],"kills":[{"target":"Guarded logarithmic bound uniform over data","instance":"R=5c>=90P*3^t, m=h*3^t, 1<=h<=9","keeps":"Small values for every allowed gap and a genuine order-four input","drops":"Fixed datum as t grows"}],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P5-010","rev":1,"rows":[31],"bin":2,"wall":"W1","title":"W23 P5 · Unfilled program specifications","three_axis":"[implication | unchecked | universal]","status":"conditional_sketch","exec":false,"hypotheses_tex":"Current phase assembly and v2 chart interface.","statement_tex":"Closing the assembly requires KernelSpec, Reflection and computability of Encode.run, plus ArithmeticCharts.","open_gap_tex":"No closed phase or chart program in the return.","constants_exact":[],"scope_counterexample":"Semantic transport does not evaluate encoded formulas.","next_target":"Prove fraction-aware monic division with valid denominators.","requires":["CLM-W23-R31-LEAN-004","CLM-COACH06-003","CLM-COACH06-004","CLM-COACH06-011"],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P5-011","rev":1,"rows":[31],"bin":3,"wall":"W1","title":"W23 P5 · Boundary contact with separate proximity","three_axis":"[conjecture | unchecked | class]","status":"hunch","exec":false,"hypotheses_tex":"A persistent moving zero fibre and a candidate geometric model.","statement_tex":"A boundary-only count might be compatible with a separate height comparison, or direct cost might admit a proof on a restricted hit set.","open_gap_tex":"Missing comparison, contact presentation, tolerance accounting and total cut response.","constants_exact":[],"scope_counterexample":"Truncating the square alone does not help.","next_target":"Exhibit one actual request and handler on the moving circle.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P5-012","rev":1,"rows":[31],"bin":4,"wall":"W1","title":"W23 P5 · Finite audit budget","three_axis":"[counterexample | unchecked | instance]","status":"refuted","exec":true,"hypotheses_tex":"Original list traversal on the mandatory solver in the private environment.","statement_tex":"The transitive reference list consumes more than 4000000 agenda pops before a complete traversal could finish.","open_gap_tex":"The submitted client gives no end-to-end acceptance certificate.","constants_exact":[],"scope_counterexample":"Even previously visited names consume fuel. Exhaustion rejects the candidate.","next_target":"Use a worklist of distinct dependencies and fresh kernel replay.","requires":[],"kills":[{"target":"Sufficient four-million budget for the actual solver","instance":"The frozen solve_correct dependency graph","keeps":"Full proofs and a mandatory root","drops":"Counting just distinct names"}],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

### EE Feedback

The query surfaced W22B-P5's conditional bridge and Coach #6's exact relation and moving-fibre results, separating the phase and contact questions immediately.
The pack flagged drift and omitted the fresh phase assembly. Reading the live errata and assembly supplied the three current premises.

### Completion record v2

For the internal report digest replace only the report hash in this record by 64 ASCII zeros and hash the complete UTF-8 file including final LF. The handback gives the literal file SHA-256.

```yaml
completion_record:
  proved: >-
    [implication | kernel_verified | universal] The existing composition needs ArithmeticCharts and PhaseTests.
    [equivalence | kernel_verified | class] In the affine family, local empty coverage with gap 1/2 holds iff M <= C. Every constant-one alias forces a response at a valid chart node. Seed and Cut replay unchanged. The circle results replay in a separate repaired Phase copy only.
    [theorem | kernel_verified | universal] For unit z, positive P,N and R at least 90PN, some 1 <= h <= 9 gives a strict small-value inequality for every w at least (R-1)^P.
    [counterexample | unchecked | class] For every fixed P>0 and finite exclusion set, homogeneous phase-zero contact grows at least quadratically in t at 3^t. The number-field argument is on paper.
  open_assumptions: >-
    [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct].
    KernelSpec, Reflection and Computable₂ Encode.run are open in the phase assembly. The seed, requests, geometric estimates and total response on admissible cuts remain open in ArithmeticCharts.
  hunches: "Count a suitable boundary and recover the moving-zero proximity separately, or bound the cost only on actual chart hits."
  refuted: >-
    Direct logarithmic contact on every orbit point, its guarded form uniform across the order-four family with preset parameters, zero cutoff from empty tail alone, finite whitelist with divergence, and sufficiency of the submitted audit budget.
    No refutation of the two programs or Coach 6 sections 1.3, 1.4 and 1.11.
  do_not_redo: "Reject any use of a peeled type for closure, any unsupported direct contact estimate, a seed skipping a later zero, and any response requiring correctness to halt or to drop rank."
  gate_c_delta: "0/6 kernel anchors, 0/41 kernel files, 0/41 inclusive paper files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "MEDIUM — distinguishes a witnessed obstruction from an admissible datum-dependent route and tests the actual Lean interface."
  audit_needed: "One distinct family to audit the number-field interpretation, gap quantifiers and new Lean type alignment. No promotion on the strength of this lineage alone."
  next_attack: "Prove monic symbolic division for interpreted fractions with nonzero denominators and strict remainder degree, including padded leading zeros."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_triage_p5.md 6456edac91568385313b3ee3c05f207a163f23f0bc3786b18f8ad5d42fa1e0f2"
    verifier: "inline DirectReplay.lean cb11f0afe0ff26c24af6d00a2009d02b26e9d00fa3ad51ef40243dfdce3460d0"
    inbox: "Row31_Partial_Additions.zip 5d7539c368ea6e386fff8b550303cb16ce24b0e7bcd24655e1fb491874df4369"
```
