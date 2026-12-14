# Wave 22B P5 · Row 31 Skolem positivity

**SURVIVES-FOR-CROSS-FAMILY-AUDIT** The block-return bound, relation search using all relevant places and order-six family at the actual period survive under their stated hypotheses. The two universal program proofs remain open. The submission itself acknowledges this at lines 3 and 602–607. Its last theorem takes exactly the two hypotheses of the existing adapter. A separate verification in this review establishes a computable test for existence of a nonempty presentation. It does not classify phases.

**Gate C delta 0/6 anchors and 0/41 files. Gate D delta 0/6 anchors and 0/41 files.** The baseline in `STATUS.md` and `STRENGTH_LEDGER.md` remains Gate C kernel 1/6 and 1/41, Gate C paper 3/41 including Row 31, Gate D 0/6 and 0/41. No new whole-file paper credit. No Bedrock use.

**Scope.** Web 6 Pro and Astra count as one lineage. Paper results have `exec: false` and remain `unchecked` for independent use. Kernel tags apply only to the types replayed. `exec: true` marks the kernel and finite evidence. Claim numbers below abbreviate `CLM-W22B-P5-NNN`. Response line numbers count from 1.

### Input custody

The supplied prompt basename differed on disk. The unique matching digest identifies the input. All 41 Lean members agree with the original tar and the prompt snapshot `d08d79d9`. Prompt blocks 1 and 2 match the target and comparator byte for byte. Block 3 differs from the v2 adapter only by omission of the provenance comment at line 1079. Reviewed against the working tree at `fc32f04d`, the live errata at lines 98, 139, 196, 199 and 221 and the existing `CLM-W1-004`, `CLM-W1-006` and `CLM-B4-012`.

| Read-only input | SHA-256 |
|---|---|
| Wave 22B P5 prompt, 198,868 bytes | `a0fbf71a0538bc4c59a92d3da025fdc633987f1f7dce0c4fdc9268e2679c0de7` |
| Wave 22B P5 response, 43,594 bytes | `6a49168d90a061e9ea7a974e15eeda6318f11f39794d721e2512f1c27453a36b` |
| Original tar | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| [SkolemPositivity.lean](../../statements_only/statements_only/SkolemPositivity.lean) | `f161819761171e2896a388ac30e9165dc46c8e72fcbc70c5ffc856c143c32fe7` |
| [v2 adapter](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean) | `f83b183c31012721f6856dead119ecdd62ed60f206a445d0e7bff3deeea3e8d5` |
| *Frozen manifest* *(pinned Tier-1 external import)* | `723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92` |
| *EffectiveVojta interface* *(pinned Tier-1 external import)* | `f3c3a370e897939a1dae4b1e94a5bf1e8880697d7e157c881eea801aa4ced60e` |

The 105 frozen payloads match the manifest. Its documentation entry pins the 4,592-byte README at `6ab5447`. The checkout has the documented 5,094-byte revision. The comparator's proof placeholders were excluded. The actual solver is [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct].

## 1. LOAD-BEARING PROVED

### 001 · Kernel boundary [implication | kernel_verified | universal] · exec: true

A fresh AWS directory used only Lean **4.34.1**, commit `5045d0056413266e57c625dcd7c365b10e377c52`, and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The pre-existing shared worker had no usable pinned Mathlib or solver object. The first native cache-tool build lacked C headers, so the same pinned cache client ran through `lake env lean --run Cache/Main.lean get`. The eight package revisions and dependency source bytes agreed with the prior source inventory. No local build, archive restore or comparator theorem stub. The exact original statement was compiled separately, yielding the expected line 213 warning. The unmodified v2 adapter was compiled with warnings as errors.

| Binding from the [prior verified reduction](../wave-21/astra63_w21_lean4341_close_row31_row27.md) | SHA-256 |
|---|---|
| Lean executable | `e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550` |
| Dependency source bundle | `d9248e9e86fb6a7e7ab34b9ab793a547463eaf3035e05c05c7c69dcedeefdaf1` |
| Checked source inventory | `4245274f1529bc80219a5dcbfb18257993bd6eb2870cf13f60271de5c6b2ba9f` |
| SolverTheorems.lean | `cabe0dec029782e45f1692036f313fb00fe6a5125a5968f0baf5385281a377b1` |
| AuditV5.lean | `df9c32b69f97255518636d747bbceed4e78a0b1a15ee74f83e50f2cab11f5ff2` |

Rebuild the actual solver's transitive source graph at `0a7d702ba75db81ba09de7600adeefcd637588c1` in import order with `lean -j1 -DautoImplicit=false -o` per module. Only the fresh modules, pinned Mathlib dependencies and toolchain belong on the search path. The two short Lean fences at response lines 510 and 523 are a literal polynomial and a context-dependent expression. The complete unit is lines 679–750 (2,083 bytes including final LF, `e68d2640eb3ec4b7bdccc0ac43d2fcc148cb232f421e9b6e168a3863ad198614`). Prefix only the adapter import and one blank line to obtain `Candidate.lean` (`c004836b9a8e765bbd12d3fe891d92d7a9d0dd71cfb46e6e5d830b7a10eeee4f`).

The complete submitted unit compiled **without changes to the block**, exit 0 with empty diagnostics. `leanchecker -v Candidate` and both kernel replays exited 0. The full type is **not definitionally equal** to the archive theorem's type. The two binders are $({\tt charts}:\mathrm{ArithmeticCharts})$ and $({\tt tests}:\mathrm{PhaseTests})$, in that order. The proof is exactly `fromTrusted charts tests`. The adapter object reproduces its previous digest `a3a85546fef621d9f839de8e9d178eb3fff4f172a7983c3b2822c9a0ee38aecf`. The directly rebuilt solver object `a868f9870193e8db194a9d2aa4c731cb146a71c5a741ca6d97f6e81fa0956771` differs from the earlier Lake build. The source matches the pin. The fresh dependency replay below is the evidence for this build.

Selected literal output from `#print axioms`, `#check` and the driver, with the placeholder printed solely as a negative control.

```text
'SkolemPositivity.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Row31.w22bOneCut' does not depend on any axioms
'Row31.w22bChartRank' does not depend on any axioms
'Row31.w22bChartRank_handoff' depends on axioms: [propext, Quot.sound]
'Row31.w22bChartRank_dim_drop' depends on axioms: [propext, Quot.sound]
'Row31.w22bCorrect_iff_not_excess_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.w22bCover_or_excess_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.w22bConditionalComposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.fromTrusted' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
Row31.w22bConditionalComposition (charts : Row31.ArithmeticCharts) (tests : Row31.PhaseTests) :
  SkolemPositivity.Statement
target kernel replay passed Candidate 9
module=Candidate imports=12596 mode=fresh
defeq Row31.w22bConditionalComposition SkolemPositivity.statement false
conclusion Row31.w22bConditionalComposition after 2 hypotheses SkolemPositivity.statement true
axiom propext
axiom Quot.sound
axiom Classical.choice
suffix _private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement
closure 144213 flagged 0
reachable OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct true archiveProof false
fresh kernel replay passed
```

The driver also logged the previously documented private Mathlib Chevalley lemma with a `.statement` suffix. It did not reach the archive proof. The reported closure is the union for the five candidate theorem roots. The two definitions were queried separately. The block has no new axiom, `sorry`, native decision or hidden program constructor. R6 leaves a lift premise. The constant-one definition alone carries no proof of its semantics.

**Reviewer additions, separately compiled.** `Guard.lean` imports the exact v2 adapter. `Cuts.lean` imports the exact candidate. Both passed `leanchecker -v`. All nine proof declarations in the two embedded reviewer modules print exactly `[propext, Classical.choice, Quot.sound]`. The preliminary guard test used only the form and recurrence dependencies. The recorded result uses the **complete** adapter. For the extra fresh replay, import both modules together and take `CheckP5.presented_computable` first and all other reviewer lemmas as additional roots, with `Row31.unique_form` as the expected dependency. Its closure contains 79,688 declarations, zero flags and no archive proof. The fresh kernel replay passed, exit 0. `presented_computable` fails the whole archive type comparison with zero arguments stripped. These additions check R3, R5 and the actual-cut instance of R6. They are absent from the submission.

```text
CheckP5.guard_iff (d : Row31.Datum) : CheckP5.guard d ↔ ∃ s β Q, Row31.Presented d β Q
CheckP5.presented_computable : ComputablePred fun d => ∃ s β Q, Row31.Presented d β Q
closure 79688 flagged 0
reachable Row31.unique_form true archiveProof false
fresh kernel replay passed
```

| Receipt | SHA-256 |
|---|---|
| Candidate.olean | `9a564cfeaf02dd60a61bddd7aebdf5db56436f05c9c44127851e9187784c0ebe` |
| Print transcript including predicates | `bb35093e00cbafd1f97e22c5785cbecdd1768059ca7bd346c96c443d3fdee621` |
| Module replay on AWS | `3c19a253e360b97f413fb4c33068407ebe9d3f2490028e2153523760fed7bce8` |
| Fresh replay | `b133a668b89e3d17c9ade735da97a6bc74c90c13641b2ef33b181501ec2438f1` |
| Reviewer guard source | `e168b2c01801ab1533cbe0cbf387f3d391eb83e772c713de0e7b4164cc2432c7` |
| Reviewer cut source | `d8e0d80f2b954bff953ca9fc65ab62b89b2170f765fdf4e53458e7896a67bee7` |
| Reviewer axiom and type transcript | `774c36e2b5d59d8c3f49a871fc17cae9929dd4e38f241dcdc2144144c3e8fdc9` |
| Reviewer fresh replay | `307182a7a08984caa58d3729563a015ee36055b88ff59dfed138228717ab6add` |

For reproduction, use `lean -j4 -o Candidate.olean Candidate.lean` then `leanchecker -v Candidate`. Import `Candidate` to print the listed declarations. The two driver calls use `lean --run AuditV5.lean Candidate MODE ROOTS SkolemPositivity.statement OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, with `MODE` equal to `recheck` and `fresh`. `ROOTS` is the comma-separated list of five submitted theorems, composition first. The driver uses `Kernel.isDefEq` on the full type before stripping binders, follows stored dependencies independently of the axiom printer and replays declarations over prior imports and over an empty kernel. Merely seeing `Statement` after introducing arguments earns no whole-file credit.


### 002 · R1, lines 9–137 · PROVED-FULL [implication | unchecked | class]

For $z\in\mathbb T^s$, $L=\{a\in\mathbb Z^s:z^a=1\}$, $H_L=\{w\in\mathbb T^s:w^a=1\ \forall a\in L\}$ and rational $0<\delta<2$, the stated bound works for **every** $M\ge0$ and $w\in H_L$. Take $T=1$ for $s=0$ using the vacuous coordinatewise condition in place of a maximum over no coordinates. For $s>0$, choose $N\ge1$ with $(2N+1)^s(1-\delta^2/4)^N<1/2$. The limiting successive ratio is below one. On the unit circle $|1+t|^{2N}=t^{-N}(1+t)^{2N}$. Dividing by the central binomial and multiplying over coordinates gives coefficients $c_a=\prod_j\binom{2N}{N+a_j}/\binom{2N}N\ge0$ on the finite box, zero elsewhere, with $c_0=1$. Central maximality bounds each factor by $2N+1$. One coordinate at distance at least $\delta$ from 1 gives the extra decay factor since $|1+t|^2=4-|1-t|^2$.

Set $C_N=\sum_{a\notin L}c_a/d_a$ with $0<d_a\le|1-z^a|$ and $T=\lfloor4C_N\rfloor+1$. For $t=z^{M+n}w^{-1}$, the relation modes contribute at least one. Every other mode retains a unit scalar $(z^a)^M w^{-a}$ and its geometric average costs at most $2/(Td_a)$. The real average exceeds $1/2$, even for $C_N=0$. Hence some **$0\le n<T$** has $|z_j^{M+n}-w_j|<\delta$ in every coordinate. Equality at the distance boundary counts as a miss. Omitting the final $+1$ can even give $T=0$ for $z=1$. For $z=-1$ the two valid centres recur, whereas $i$ is unreachable for $\delta=1$.

Orbit containment and closedness give the reverse inclusion. For a basis vector $b$, impose $w^b=1$ in real and imaginary parts, using conjugates for negative exponents, together with the unit circle equations. These are finitely many integer polynomial equations. Continuity for **each fixed real $x$** transfers weak nonnegativity to the full closure and strict negativity gives arbitrarily late visits to an open neighbourhood. An inclusive zero on the torus need not be attained, e.g. $1+\Re w$ for nontorsion $z$ and $w=-1$. Exact equality and rational positive lower bounds suffice for the finite search. It needs neither a computable centre nor a full basis. The argument gives no shrinking-target rate at a prescribed index and no real quantifier elimination algorithm.

### 003 · R2, lines 139–266 · PROVED-FULL [implication | unchecked | class]

Take nonzero elements $z_i$ of one degree-$d$ number field and a **finite** set $S$ containing all their fractional ideal supports. Use every embedding and the rows $-v_{\mathfrak p}\log N\mathfrak p$ for $\mathfrak p\in S$. In a log box of radius $B$, $D=\prod_{p\text{ below }S}p^{\lceil B/\log2\rceil}$ clears every denominator, also at ramified primes since $v_{\mathfrak p}(p)\ge1$. For each group element $y$ in the box, $Dy$ is integral and every conjugate has modulus at most $De^B$. The degree is at most $d$ and the coefficients are bounded by $2^d(De^B)^d$. Finiteness proves discreteness, and applying it to powers gives torsion exactly on the kernel **in this group**. Complex embeddings may repeat a row without affecting rank.

If the real rank is $r$, a bounded multiple of an $r$-box has only $O(N^r)$ group points at scale $N$, by uniform separation of differences. Thus $(N+1)^t$ combinations of $t$ rationally independent columns force $t\le r$, and a nonzero $r$-minor gives the reverse inequality. Counting possible monic polynomials for powers of a root of unity gives $M=\sum_{j=1}^d j(2^{d+1}+1)^j$ and $J=M!$ annihilates all torsion. Fairly interleave testing $(z^e)^J=1$ and refining **all** minors of every size, retaining independent relations and the largest certified nonzero size. One successful minor need not be maximal. A zero minor must never block refinement. Equality of the two retained ranks' sum with $s$ certifies both ranks. The empty minor contributes 1 at rank zero. The empty tuple returns the empty lattice.

At equality the rational span is the kernel **on rational vectors**, whose real span is the real nullspace. Saturate in $\mathbb Z^s$ to get the torsion relations. With saturated basis $b_j$, Euclidean division including negative coordinates expresses the remaining kernel as the span of $Je_j$ and those residues in $[0,J)^k$ with $\prod_j(z^{b_j})^{a_j}=1$, mapped back by the basis. This finite calculation can be huge. In $\mathbb Q(i)$, $\lambda=(3+4i)/5=(2+i)/(2-i)$ has valuation pair $(1,-1)$. For $(\lambda,\lambda,i)$ the saturation is $a+b=0$ and the exact lattice adds $4\mid c$. Here $M=171$, and reduction modulo 4 suffices for that character. The closure is $(u,u,v)$ with $|u|=1,v^4=1$. N1–N2 below test both missing ingredients.

### 004 · R3, lines 268–321 · LEAN-CERTIFIED reviewer test [equivalence | kernel_verified | universal]

Write $d=((a,w),r)$, $k=|a|$, $P=((2\cdot k!)^{k!+1})!$. In the adapter `dataOf` fixes both lists and $r$, and `value d j` reads $u(Pj+r)$. The criterion is exactly
\[
 0<k\ \land\ |w|=k\ \land\ \operatorname{headD}(a,0)\ne0\
 \land\ r<P\ \land\ \exists j<k,\ \mathrm{value}(d,j)\ne0.
\]
For $k>0$ the constant coefficient of $X^k-\sum_i a_iX^i$ is $-a_0$. Equal lengths and this guard give an admissible recurrence with finite height. Form existence and any nonzero sampled value force $s>0$. Conversely `presented_pos` gives $k>0$. The paper's first dependence over $\mathbb Q$ is sound, including $v=0$. The independent Lean check uses Cayley–Hamilton on shift to the power $P$ on the $k$-dimensional solution space. Reduce its $m$th power modulo its monic characteristic polynomial and evaluate at $r$. The first $k$ zeros force all zeros. Uniqueness against the empty form contradicts `0 < s`. Two witnesses for the same datum give the same progression by `value_dataOf`, so uniqueness transfers to arbitrary complex presentations.

The reviewer code below proves `PrimrecPred guard` and `ComputablePred` for the actual existential. It uses bounded search over the first $k$ values and integer operations. This proves decidability on the prescribed encoding without extracting algebraic roots. For $k=0$, the archive characteristic polynomial is 1 and `IsRecList [] []` can hold. The zero progression still fails `Presented`. The order-two example $a=[1,0],w=[2,0]$ has period $64!$ and alternates $2,0$. All odd residues are excluded although the full sequence is nonzero. A first nonzero value may occur at $k-1$, e.g. $a=[1,1],w=[0,1],r=0$ gives $u_P>0$ after $u_0=0$. The endpoint $r=P$ is excluded.

For $P(1)=24$, $[2],[1]$ at zero gives positive $(2^{24})^m$. For $[-1],[1]$ parity fixes the constant sign. Positive classes have `FixedTop`, no negative lead and no irrational positive-slope circle identity for a constant normalized expression. Negative constants cannot pass any false alternative by N3. Thus the three nonzero cases above force false, false and true respectively for the doubling, even and odd classes. Zero data $[2],[0]$, empty data, mismatched lengths, missing head and the zero residues above all force false because true requires a presentation. Their cutoff is unconstrained.

### 005 · R4, lines 323–483 · PROVED-FULL [implication | unchecked | class]

At order six $P=(1440^{721})!$. Put $R=P^2+1,\ a=1-P^2,\ z=a+2Pi$. Then $|z|^2=R^2$ and $z\equiv R\equiv1\bmod P$ in $\mathbb Z[i]$. Thus
\[
 u_n=\frac nP(R^n-\Re z^n)-B\Im z^n+ER^n,\qquad
 B\in\mathbb N,\quad E\in\mathbb Z
\]
is integral. The trace $-2+4/(P^2+1)$ is rational nonintegral, so $z/R=e^{2\pi i\theta}$ has infinite order. The three distinct roots have nonzero linear coefficients, and each shift-minus-root squared kills its own term. Negating the six low coefficients of $(X-R)^2(X^2-2aX+R^2)^2$ in ascending order gives exactly (R4.2), with head $-R^6$. The maximum of 1 and the absolute coefficients and initials is admissible. One recovers $E=u_0$ and $B=(2P+ER-u_1)/(2P)$ since $R-a=2P^2$. Reject nonintegral or negative $B$, wrong list lengths, any coefficient or initial mismatch and $r\ne0$ **for this family recognizer**.

At $r=0$, bases $R^P,z^P,\bar z^P$ stay distinct. The respective polynomials are $X+E,-X/2+iB/2,-X/2-iB/2$. The conjugate pair contributes $-x\cos t-B\sin t$, since $\Re(iw)=-\Im w$. Thus $(A,B,C,E,\xi,\tau)=(1,B,0,E,P\theta,0)$, with degree one, count six, positive fixed top and nonnegative lead. A second presentation agrees up to simultaneous permutation by `unique_form`. The modulus, degree, count and both sums therefore agree, so each false proof transfers to **every** presentation. The normalization by $1/P$ occurs before restriction. The family realizes the actual archive period, with no numerical expansion of $P$.

| Case | Allowed return | Reason |
|---|---|---|
| $E<0$ or $E=0,\ B\ge7$ | $(\mathrm{true},0)$ | Irrational phase and permitted negative circle |
| $E=B=0$ | $(\mathrm{false},0)$ | Weak quadratic test at equality |
| $E=0,\ 0<B<7$ | $(\mathrm{false},0)$ | Strict critical alternative at count six |
| $E>0$ | $(\mathrm{false},\lceil B^2/(2E)\rceil)$ | $N\ge0,\ B^2\le2EN$ |

For rigidity, keep **both** positive slopes, both unit shifts and the nontorsion first frequency. Subtract $x=0$ from $x=1$. The nonzero coefficient of $\lambda^m$ is $-A\nu/2$ for the shifted phase $\nu\lambda^m$. Vandermonde independence of the distinct frequencies after merging forces the second pair to match up to conjugation. The constant fixes $A$, the first harmonic fixes $\nu$, and at $x=0$ the harmonic $( -C+iB )\nu/2$ and mean $C+E$ fix $C,E$ and the corresponding sign of $B$. Conjugation flips $B$. This argument permits **any** competing phase, including torsion before comparison. It applies also to the archive's `IsCriticalClass` by reversing the sign on its imaginary coefficient.

Thus $B=0,6$ at $E=0$ force false in every full tester. At $B=7$ the nonresidual false alternative is disabled. For fixed real $x$, $x(1-\cos t)-7\sin t<0$ for sufficiently small positive $t$ by division by $t$ and passage to the limit. Such returns exclude uniform stability. Rigidity excludes both remaining false clauses since $E=0,\ B'^2=49$. Equality forces true. For $B=6$ the same small-angle test rules out uniform stability. Rigidity rules out the weak quadratic arm. The false label certifies an excluded critical case, with no assertion of ultimate positivity.

For $v=Ax+C$, the minimum is $v+E-\sqrt{v^2+B^2}$ by the circle support function. Nonnegativity is equivalent to $v+E\ge0$ and $B^2\le2Ev+E^2$. Lean's sufficient branch uses $v\ge0,E\ge0,B^2\le2Ev$. At equality with $E>0$ rationalization leaves $E^2/(v+E+\sqrt{v^2+2Ev})>0$. At $B=2,E=1$, $N=2$ gives $3-2\sqrt2>0$ and $N=1$ gives $2-\sqrt5<0$. Density at that fixed $x=1$ rules out the smaller uniform cutoff. No uniqueness of all returned cutoffs is claimed.

### 006 · AI6, lines 485–501 · PROVED-FULL [implication | unchecked | class]

The AI6 sequence uses the unscaled coefficient $n$. Only the characteristic polynomial is specialized at $(R,a)=(5,3)$. The ascending list is $[-15625,13750,-5775,1460,-231,22]$, initials $[-1,-3,39,601,3983,13685]$, $H=15625$. The trace $6/5$ excludes torsion. For **every** $0\le r<P$, let $z=3+4i$, $z/5=e^{2\pi i\theta}$. At bases $5^P,z^P,\bar z^P$ take $Q_0=5^r(PX+r-1)$, $Q_+=-z^r(PX+r)/2$ and its conjugate. Therefore
\[
 D(x,m)=(5^P)^m5^r\big[(Px+r)(1-\cos(2\pi(Pm+r)\theta))-1\big].
\]
This preserves the independent $x$ and specializes to $u_{Pm+r}$ only on the diagonal. The tuple is **$5^r(P,0,r,-1)$**, $\xi=P\theta,\ \tau=-r\theta$. The term at $m=0$ uses index $r$. Even $r=P-1$ has $E<0$. At each fixed $x$ phases near zero defeat uniform stability. The degree/count pair disables the first false alternative, and rigidity preserves $E<0$, excluding every false circle and the archive critical form. Hence these tame classes force true. Cofinal diagonal negativity uses the adapter's one-sided returns $t>0,\ mt\le13$ or `circle_negative`. Density alone on independent variables does not prove that diagonal claim.

More generally, for the original orientation $n\theta-\tau_0$, the change of variables gives
\[
 (A,B,C,E)=5^r(PA_0,B_0,A_0r+C_0,E_0),\qquad
 \xi=P\theta,\quad \tau=\tau_0-r\theta.
\]
With $E_0=0$, **$B_0\ge7PA_0$** is the inclusive boundary. For $A_0=1$, $7P-1$ lies below, $7P$ on and $7P+1$ above it. The unscaled value 7 fails the true circle test in this normalization. This differs from the deliberately divided family in 005.

### 007–009 · R5–R7, lines 503–596

**007 · R5 [implication | kernel_verified | universal].** Decode `[([], [(1, 1)])]`. The empty index product is 1, and the folded coefficient is $1/1+\alpha\cdot0=1$ at every arity. Ring evaluation sends 1 to 1. The unit open is all of $X$, so `outside` is $p.U$ and the exception is its **full complement**. The singleton patch and `P.nonempty` give a point in $p.U$. The complement is proper closed. Thus `Charts` forces termination and unconditional strict rank drop at every valid node for this cut and **every positive integer** $C$, even if the proposed inequality is false. A zero polynomial gives $Z=X$ and $C=0$ is unrequired. Merely defining `w22bOneCut` proves no termination theorem.

**008 · R6 [equivalence | kernel_verified | class].** For $P.b=1$ and unique eligible lifts, `Correct Z C ↔ ¬ Excess P Z C`. From correctness take the unique lift to contradict a strict excess. Conversely a failure of the weak inequality for an eligible $(x,F)$ is strict in the reverse direction. Uniqueness transfers that strict inequality to **all** lifts and $[F:K]\le1$ supplies the exact field guard. For an actual realized cut, $x$ outside $Z$ is in $p.U$. The field spectrum has one point. Factor through the open and use the inverse restricted isomorphism. The pullback square gives uniqueness. No effectivity of these geometric choices is needed for this implication. Thus, for an already returned $t$, proving coverage under correctness suffices by classical cases. Rank decrease and existence of $t$ remain unconditional. A missing lift makes the universal inequality in `Excess` vacuous for an eligible witness, whereas multiple lifts satisfying the weak bound could invalidate the abstract converse without uniqueness. The latter is excluded over the designated patch.

For the identity on $\operatorname{Spec}\mathbb Q$, take zero boundary, the whole affine point, trivial line bundles generated by 1, $b=\epsilon=C=1$. Dimension zero makes the trivial bundle big with section dimension one. The empty product gives the unit ideal. Use $\alpha=0$, no patch variables, constant-one height representatives, one projective coordinate and homogeneous equation 1 for empty contact. Primitive scaling of 1 precludes contact. The discriminant log and heights vanish and the lift is unique. This is a paper witness for the local logic. It supplies no uniform `Request` constructor. The same trivial geometry with $C=-1$ lies outside `Charts` and witnesses strict excess.

**009 · R7 [theorem | kernel_verified | universal].** For natural $d,s$, $3d+1<3d+2$. If $d'<d,s'\le2$ then $3d'+s'\le3d-1<3d+s$. This covers $(1,0)\to(0,2)$ with drop exactly 1. At $s'=3$ the bound can tie. A first reply may be stored in the next node, with correctness in its validity predicate. No evidence establishes that all actual exceptional children have smaller original component dimension. A same-dimension return from stage 0 to 2 increases rank.

### 010 · Exact finite controls [theorem | unchecked | finite_test] · exec: true

The inline Python below ran on the worker with Python 3.12.3, SymPy 1.14.0, `-Bu`, assertions enabled, exit 0. Exact fractions use $d_a=\max(|1-\Re z^a|,|\Im z^a|)$ for nonrelations, which is positive and at most the modulus. At $\delta=3/2$ the $(N,T)$ pairs for the empty tuple, $1$, $-1$ and $(\lambda,\lambda,i)$ were $(0,1),(4,1),(4,4),(13,1498)$. Here $N=0$ labels the empty case only. The torsion box tests exponents $[-5,5]^3$ using the known fourth-root character. The full $171!$ residue cube was neither needed nor enumerated. The polynomial identity holds formally in $R,a$, and the integral-family tests keep $P$ symbolic. Small strides 7 and 8 test signs and edge indices only. They do not replace the factorial-period proof.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 011 · Exact distance to the target [implication | unchecked | universal]

The literal `SkolemPositivity.Statement` conjoins `ClassFormExists`, `ClassFormCount`, `SignThresholdEffective`, `PositivityStableOrOscillating`, `PositivityTame`, `PositivitySimpleDominant`, `PositivityOrderFive`, `simpleListDominant`, `positivitySimple` and `ultimatePositivitySimple` in that order. The archive theorem at line 213 is a placeholder. The existing adapter already proves clauses 1, 2 and 8 directly. The seven others are assembled conditionally. It needs the strict product on every nonempty form beyond one `Computable₂` threshold uniform in $(k,H)$. The dichotomy requires an actual negative **in the closed interval** and unbounded later negatives in its negative branch. Total Boolean decisions use all indices. Ultimate decisions use `Filter.atTop`. The order-five pair needs both functions at once. Nothing in the submission supplies new witnesses for these whole clauses.

**Program 1 · `PhaseTests`, adapter 2238–2251.** One total `b : (List ℤ × List ℤ) × ℕ → Bool × ℕ` with `Computable b`. A true bit requires **one** `Presented` form satisfying at least one of three tests. It lacks a positive real top coefficient on a dominant base equal to the positive modulus (`¬ FixedTop`), its leading sum is strictly negative at some natural index, or it has a circle with $A>0,B\ge0,\xi$ irrational and either $E<0$ or $E=0,\ 7A\le B$. A false bit must cover **every** `Presented` form with one of the following.

* The degree/count pair differs from $(1,6)$, **and** the form is neither stable nor oscillating.
* For all real $x\ge b_2$ and all natural $m$, $D(x,m)\ge0$.
* A circle has $A>0,E\ge0$ and either $v=Ab_2+C\ge0,\ B^2\le2Ev$, or $E=0,\ 0<B<7A$, irrational $\xi$ and count six. The quadratic arm does not require irrationality or a chosen sign of $B$.

`Presented` (1465–1468) adds `0 < s` to form existence with recurrence, residue and `dataOf`. Negative tests use `CircleFormula` (1595–1598) with **minus** sine, whereas the archive critical definition takes a signed **plus** imaginary term with $0<|B|<7A$. Substitution of $-B$ matches it. The existing `bounded_of_tests` first aggregates stable and sign bounds, then searches for negatives from that common lower endpoint. The total guard in 004 can now separate invalid and zero inputs. Still missing are an encoded reduced algebraic form agreeing with every witness after merging, a certified complete relation program, orbit and algebraic sign decision proofs including a real uniform threshold with an integer bound, and oriented residual extraction. A code for arbitrary real arguments is unnecessary. The factorial splitting degree bound alone does not account for extra phase normalizations.

**Program 2 · `ArithmeticCharts`, adapter 2477–2481, 2526–2532 and 2578–2665.** The existential needs `seed, valid, rank, hit, ask, respond` with `Computable seed`, `Partrec ask`, `Partrec₂ respond`, `SeedSpec` and `Charts`. The predicates `valid` and `hit` and the natural-valued rank have no computability requirement. Every seed node must be valid even for bad data. Each nonempty presentation requires some $w$ with `Gap` and coverage when **$C<m$** and **$|D(m,m)|\le w^m$**, where $(C,T)$ is the seed's first pair. For every valid node a terminating question must realize the primitive field code, one patch, both heights, contact, degree one and rational tolerance. The same realization serves all proper closed exceptions and all positive integer constants. A response sees only $(n,(h,C'))$. It must terminate and strictly drop every child's rank even for an incorrect reply. Correctness may guard validity. For every $m\ge t.1$ with parent hit, require child hit or the full strict `Excess`. R6 reduces this last proof to coverage assuming correctness. It gives no response algorithm.

**Computability boundary.** In pinned Mathlib `Computability/Partrec.lean` 231–248, `Partrec` requires natural partial recursiveness after decoding, binding and encoding. `Computable` coerces a total function to that partial setting. Both binary versions use the product input. `Decidable p` carries a proof of $p$ or its negation. `ComputablePred` additionally requires a computable Boolean indicator (`Computability/RE.lean` 129–151). `Classical.choice` in logical proofs is allowed. Choosing one witness for every datum supplies no recursive graph, no proof of termination of search, and no code for `respond`. `find_negative` and `tail_of_descent` use partial recursiveness and totality. The submission invokes classical cases only in proofs. It introduces no runtime test of solver correctness.

### 012 · R8, lines 609–637 [implication | unchecked | class]

Given a certified nonempty algebraic reduced form, $\rho>0$, subdominant maximum $\rho'<\rho$ (empty maximum 0) and effective comparisons, choose $C$ at least the sum of `coeffMass` over **all** subdominant coefficients, $w=(\rho+\rho')/2$ and $T+1\ge2\rho'/(\rho-\rho')$. Then $\rho'\operatorname{sep}(T)=\rho'+\rho'/(T+1)\le w$, which proves exactly the numerical `Gap`. With $\rho=3,\rho'=2$ equality occurs at $T=3$, while $T=2$ fails. Empty tail permits $C=T=0,w=\rho/2$. Even then `SeedSpec` requires coverage of small or zero **dominant** values. A certified normal form and initial covering nodes are the missing next test.

### 013 · R9 and geometry, lines 638–672 [implication | unchecked | class]

In the actual counting field $F$ of degree $d$ over $\mathbb Q$, a place is charged at most once. If every nonfixed hit lies over $p\mid m$, $m\ge1$, its group over $p$ costs at most $(\log p)\sum f_{\mathfrak p}/d\le\log p$ since $\sum e_{\mathfrak p}f_{\mathfrak p}=d$. Summing gives $\log\operatorname{rad}(m)\le\log m$, plus an explicit normalized sum for retained fixed places. At $m=1$ the new cost vanishes. Both primes over 5 in $\mathbb Q(i)$ cost $\log5$ even at $m=25$. A hit above 3 at $m=1$ would defeat the bound without the support premise. In the actual degree-one problem $[F:K]\le1$ forces relative degree one, with normalization still absolute. Price $m=0$ before torus division.

The nonzero monomial is a unit on the torus. A power $G^e$ costs $e\log|G|$ off its zero set. The curve $(X-1)^2+Y=0$ is smooth at $(1,0)$ but tangent to $Y=0$ with multiplicity two. Fan subdivision alone does not fix that contact. For $X=1$ in the two-torus the stabilizer is $1\times\mathbb G_m$ and the image of the locus in the quotient is a point. None of these examples constructs the height and contact codes, proves the support hypothesis, budgets both tolerances with multiplicities or computes proper descendants in every original component, including support, non-isomorphism and omitted patch loci. The smallest geometry test is an actual realized question and a total handler for **all** admissible cuts on that question. Solving just a known solver output leaves the universal quantifier open.

## 3. HUNCHES & UNEXPLORED BRIDGES

None. The proof obligations above are concrete. No heuristic is used for promotion.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**014 · N1–N4, lines 780–832 [counterexample | unchecked | instance] · exec: false.** The following narrow shortcuts fail. Neither existential is refuted.

* N1. The two complex logs of $(3+4i)/5$ both vanish in $\mathbb Q(i)$, while its opposite finite valuations show infinite order. Archimedean rank alone can stall the complementary search.
* N2. For $-1$, saturation gives $\mathbb Z$ but exact relations give $2\mathbb Z$. Using the former discards the orbit point $-1$.
* N3. With $d=(([1],[-1]),0)$ the sequence is $-1$. Degree zero, negative lead and failure of uniform nonnegativity exclude the first two false options. A positive-slope circle constant in $x$ would have cosine 1 and sine 0 for every $m$, forcing $E=-1$. The family extension by false fails on a valid nonmember.
* N4. Dimension is unchanged at the first-to-second height call. It cannot be the strict rank for that handoff.

**015 · Scope corrections [counterexample | unchecked | instance] · exec: false.** The line 842 rejection of *any* algebraic work on a mismatched pair is too strong. A terminating computation may, for example, square a rational number before returning false there. It meets both clauses at that datum. R3 forces the bit, without prescribing evaluation order. Lines 420–440 need the contextual positive original slope. If read without it, $A=B=C=E=0$ with nontorsion frequency and $A'=1,\mu=\nu'=1,B'=C'=E'=0$ both give zero. This excluded example has no bearing on the actual positive-slope family. In R2 do not confuse a rational span with a real vector space, or stop refining after the first successful minor. B1 correctly identifies the difference between paper computability and a Lean witness.

## 5. DO-NOT-REDO & KILL CRITERIA

* **A.** If a zero or invalid datum receives true, reject the tester. If $(\lambda,\lambda,i)$ yields only the saturated relation lattice, require the finite character kernel.
* **B.** If the divided family at $E=0$ misses false, false, true for $B=0,6,7$, misses the weak quadratic equality, or any AI6 residue is false, reject the branch proof. Check $Pm+r$ and the negative shift first.
* **C.** If contact support outside the fixed set is unproved, keep R9 conditional. If a factor multiplicity, boundary component or singular-face resolution is lost, reopen the geometry.
* **D.** If a valid node cannot answer constant one at $C=1$, or drop depends on correctness, reject the policy. If a stage-0 node re-enters stage 2 at equal dimension, discard this rank.
* **E.** If a hypothesis survives full-type comparison, the archive placeholder is reachable, an unapproved theorem enters or a nonstandard axiom appears, award zero whole-file credit.

**Blind review priorities.** Give Carbon the exact R1/R2 hypotheses, R4 formulas and R6/R9 domains without verdicts. Ask for attacks on resonant averaging and strictness, rank certification with torsion, competing circle representations at both boundaries, and the passage from eligible lifts to coverage under arbitrary cuts. Give Opus 5.5 the literal target and adapter signatures, the candidate and the two separate reviewer modules. Prioritize the $0<s$ guard, all-real $x$ versus diagonal $m$, the existential/universal bit asymmetry, and `C<m` versus `t.1≤m`. Independently check the two surviving binders and that no `Decidable` or type-only comparison receives `Computable` or kernel closure credit.

**Next discriminating test.** On a concrete number-field encoding, exhibit the `Partrec` search and prove totality by independent relation count plus nonzero-minor size $=s$. Verify it returns $\langle(1,-1,0),(0,0,4)\rangle$ for the mixed tuple. This tests the common algebraic dependency. The chart descent is independently open.

### Replay sources

The following files are embedded to keep the review self-contained. Each source starts immediately below its opening fence.

<details>
<summary>Candidate.lean · submitted block with adapter import</summary>

```lean
import DirectArrow_Tier1_SkolemPositivity_Row31_v2

namespace Row31

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance]
  OAI.NumberTheory.Vojta.FieldOfDefinition.num

def w22bOneCut : Poly := [([], [(1, 1)])]

def w22bChartRank (d s : ℕ) : ℕ := 3 * d + s

lemma w22bChartRank_handoff (d : ℕ) :
    w22bChartRank d 1 < w22bChartRank d 2 := by
  unfold w22bChartRank
  omega

lemma w22bChartRank_dim_drop {d d' s s' : ℕ}
    (hd : d' < d) (hs' : s' ≤ 2) :
    w22bChartRank d' s' < w22bChartRank d s := by
  unfold w22bChartRank
  omega

theorem w22bCorrect_iff_not_excess_of_unique
    {P : Solvers.Problem} {Z : Set P.X} {C : ℤ}
    (hb : P.b = 1)
    (hlift : ∀ x : AlgPt P.π, supp x.val ∉ Z →
      supp x.val ∉ P.D.support →
      ∃! y : P.Y.pt (AlgebraicClosure P.K),
        y.hom ≫ P.f = x.val) :
    P.Correct Z C ↔ ¬ Excess P Z C := by
  classical
  constructor
  · exact no_excess
  · intro hn x hx hd F hF
    obtain ⟨y0, hy0, huniq⟩ := hlift x hx hd
    refine ⟨⟨y0, hy0, huniq⟩, ?_⟩
    intro y hy
    by_contra! hbad
    apply hn
    refine ⟨x, hx, hd, F, ?_, ?_⟩
    · simpa only [hb] using hF
    intro y' hy'
    have heq : y' = y :=
      (huniq y' hy').trans (huniq y hy).symm
    simpa only [heq] using hbad

theorem w22bCover_or_excess_of_unique
    {P : Solvers.Problem} {Z : Set P.X} {C : ℤ} {R : Prop}
    (hb : P.b = 1)
    (hlift : ∀ x : AlgPt P.π, supp x.val ∉ Z →
      supp x.val ∉ P.D.support →
      ∃! y : P.Y.pt (AlgebraicClosure P.K),
        y.hom ≫ P.f = x.val)
    (hcover : P.Correct Z C → R) :
    R ∨ Excess P Z C := by
  classical
  by_cases hc : P.Correct Z C
  · exact Or.inl (hcover hc)
  · apply Or.inr
    by_contra he
    exact hc
      ((w22bCorrect_iff_not_excess_of_unique hb hlift).mpr he)

theorem w22bConditionalComposition
    (charts : ArithmeticCharts)
    (tests : PhaseTests) :
    SkolemPositivity.Statement := by
  exact fromTrusted charts tests

end Row31
```

</details>

<details>
<summary>Guard.lean · reviewer verification of R3</summary>

```lean
import DirectArrow_Tier1_SkolemPositivity_Row31_v2

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace CheckP5
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Module Row31 Row31List

def guard (d : Datum) : Prop :=
  0 < d.1.1.length ∧ d.1.2.length = d.1.1.length ∧ d.1.1.headD 0 ≠ 0 ∧
  d.2 < skolemPeriod d.1.1.length ∧ ∃ j < d.1.1.length, value d j ≠ 0

theorem guard_prim : PrimrecPred guard := by
  have hk : Primrec (fun d : Datum => d.1.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)
  have hv : Primrec (fun p : ℕ × Datum => value p.2 p.1) :=
    listRecurrence_primrec.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp
        (skolemPeriod_primrec.comp (hk.comp Primrec.snd)) Primrec.fst)
        (Primrec.snd.comp Primrec.snd))
  have hn : PrimrecRel (fun j d => value d j ≠ 0) :=
    PrimrecPred.not (Primrec.eq.comp hv (Primrec.const 0))
  have hh : Primrec (fun d : Datum => d.1.1.headD 0) :=
    ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.const 0)).of_eq fun _ => List.headD_eq_getD.symm
  exact (Primrec.nat_lt.comp (Primrec.const 0) hk).and
    ((Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)) hk).and
    ((PrimrecPred.not (Primrec.eq.comp hh (Primrec.const 0))).and
    ((Primrec.nat_lt.comp Primrec.snd (skolemPeriod_primrec.comp hk)).and
    (hn.exists_mem_list.comp (Primrec.list_range.comp hk) Primrec.id |>.of_eq
      fun _ => by simp only [List.mem_range, id_eq]))))

lemma head_iff {k : ℕ} (a : Fin k → ℤ) (hk : 0 < k) :
    (recurrenceCharPoly a).coeff 0 ≠ 0 ↔ (List.ofFn a).headD 0 ≠ 0 := by
  cases k with
  | zero => omega
  | succ k =>
    simp [recurrenceCharPoly, coeff_zero_eq_eval_zero, eval_finsetSum,
      Fin.sum_univ_succ, List.ofFn_succ]

lemma zeros {k : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsLinearRecurrence a u) (hk : 0 < k) (P r : ℕ)
    (hz : ∀ i < k, u (P*i+r) = 0) (m : ℕ) : u (P*m+r) = 0 := by
  let E := recC a
  let _ : FiniteDimensional ℂ E.solSpace := Module.Finite.of_basis E.basis
  let T := step E ^ P
  have hd : T.charpoly.natDegree = k := by
    rw [LinearMap.charpoly_natDegree, E.toInit.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    rfl
  have hn : T.charpoly ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hd
    omega
  have sol : E.IsSolution (fun n => (u n : ℂ)) := by
    intro n
    change (u (n+k) : ℂ) = ∑ i : Fin k, (a i : ℂ) * (u (n+i) : ℂ)
    rw [hu n, Int.cast_sum]
    simp
  let v : E.solSpace := ⟨fun n => (u n : ℂ), sol⟩
  have he (i : ℕ) : ((T ^ i) v).val r = (u (P*i+r) : ℂ) := by
    unfold T
    rw [← pow_mul, step_pow, Nat.add_comm]
  have hq := (natDegree_modByMonic_lt (X ^ m) T.charpoly_monic hn).trans_eq hd
  suffices h : (u (P*m+r) : ℂ) = 0 by exact_mod_cast h
  rw [← he, T.pow_eq_aeval_mod_charpoly, aeval_eq_sum_range' hq]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [he, hz i (Finset.mem_range.mp hi), Int.cast_zero, smul_zero]

theorem guard_iff (d : Datum) :
    guard d ↔ ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Presented d β Q := by
  constructor
  · rcases d with ⟨⟨a,w⟩,r⟩
    rintro ⟨hk,hw,ha,hr,j,hj,hj'⟩
    change w.length = a.length at hw
    have hrL : IsRecList a w :=
      ⟨hw, (head_iff a.get hk).mpr (by rw [List.ofFn_get]; exact ha)⟩
    obtain ⟨hgt,_,_,hrec,_⟩ := listFactsW10
    have hu := hrec a w hrL
    have hd : ((a,w),r) = dataOf a.get (listRecurrence a w) r := by
      unfold dataOf
      rw [List.ofFn_get]
      congr 2
      apply List.ext_getElem
      · simp [hw]
      · intro i h hi
        rw [List.getElem_ofFn, listRecurrence_initial _ _ i h, List.getD_eq_getElem _ _ h]
    obtain ⟨s,β,Q,hf⟩ := classFormExists _ _ _ _ hu r hr
    refine ⟨s,β,Q,_,_,_,_,_,hu,hr,hd,hf,?_⟩
    by_contra! hs
    have e := hf.2.2.2 j
    have hs0 := Nat.eq_zero_of_le_zero hs
    subst s
    simp [expPolySum] at e
    exact hj' e
  · rintro ⟨s,β,Q,h⟩
    have hk := presented_pos h
    obtain ⟨k,H,a,u,r,hu,hr,rfl,hf,hs⟩ := h
    simp only [guard, dataOf, List.length_ofFn] at hk ⊢
    refine ⟨hk,True.intro,(head_iff a hk).mp hu.2.1,hr,?_⟩
    by_contra! h0
    have hz (j : ℕ) (hj : j < k) : u (skolemPeriod k * j + r) = 0 := by
      rw [← value_dataOf hu.1]
      exact h0 j hj
    have hem : IsClassForm u (skolemPeriod k) r (Fin.elim0 : Fin 0 → ℂ)
        (Fin.elim0 : Fin 0 → ℂ[X]) := by
      refine ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
      intro m
      simp [expPolySum, zeros hu.1 hk _ _ hz m]
    obtain ⟨e,_⟩ := unique_form hf hem
    exact Fin.elim0 (e ⟨0,hs⟩)

theorem presented_computable :
    ComputablePred (fun d => ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Presented d β Q) :=
  guard_prim.computablePred.of_eq guard_iff
end CheckP5
end
#print axioms CheckP5.presented_computable
```

</details>

<details>
<summary>Cuts.lean · reviewer tests for R5 and R6</summary>

```lean
import Candidate

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace CheckP5
open AlgebraicGeometry CategoryTheory
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

lemma liftHom {X Y : Scheme.{0}} {f : Y ⟶ X} {U : X.Opens}
    (hf : IsIso (f ∣_ U)) {L : Type} [Field L] (x : Spec (.of L) ⟶ X)
    (hx : x (IsLocalRing.closedPoint L) ∈ U) :
    ∃! y : Spec (.of L) ⟶ Y, y ≫ f = x := by
  have hx' : Set.range x ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨z,rfl⟩
    have hz : z = IsLocalRing.closedPoint L := Subsingleton.elim _ _
    rw [hz]
    exact hx
  let g := IsOpenImmersion.lift U.ι x hx'
  have hg : g ≫ U.ι = x := IsOpenImmersion.lift_fac _ _ _
  refine ⟨g ≫ inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι, ?_, ?_⟩
  · dsimp only
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, hg]
  · intro y hy
    obtain ⟨u,hu,he⟩ := (isPullback_morphismRestrict f U).exists_lift g y (hg.trans hy.symm)
    rw [← he, ← hu, Category.assoc, IsIso.hom_inv_id_assoc]

open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta Row31

theorem actualCut {q : Request} {P : Solvers.Problem} {α : P.K} {p : Patch P.π}
    (hr : Realization q P α p) (h : Poly) (C : ℤ) :
    P.Correct (P.exception α p h) C ↔ ¬ Excess P (P.exception α p h) C := by
  apply w22bCorrect_iff_not_excess_of_unique hr.2.1
  intro x hx _
  have mem : supp x.val ∈ p.outside α h := not_not.mp hx
  have hi := P.iso_over p (by simp [hr.1])
  obtain ⟨y,hy,hu⟩ := liftHom hi (L := AlgebraicClosure P.K) x.val mem.1
  exact ⟨⟨y⟩,hy,fun z hz => Scheme.pt.ext (hu z.hom hz)⟩

lemma oneOutside {P : Solvers.Problem} (α : P.K) (p : Patch P.π) :
    p.outside α w22bOneCut = p.U := by
  have he : w22bOneCut.val α p.n = 1 := by
    simp [w22bOneCut, Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly, Coeff.eval]
  have ho : P.X.unitOpen 1 = ⊤ := by
    ext x
    simp [Scheme.unitOpen]
  rw [Patch.outside, he, map_one, ho, inf_top_eq]

theorem mustAnswer {valid : ℕ → Prop} {rank : ℕ → ℕ} {hit : ℕ → ℕ → Prop}
    {ask : ℕ →. Request} {respond : Response}
    (hc : Charts valid rank hit ask respond) (n : ℕ) (hn : valid n) (C : ℤ) (hp : 0 < C) :
    ∃ t ∈ respond n (w22bOneCut,C), ∀ j ∈ t.2, rank j < rank n := by
  obtain ⟨q,_,P,α,p,hr,hd⟩ := hc n hn
  obtain ⟨p',hm,x,hx⟩ := P.nonempty
  rw [hr.1, List.mem_singleton] at hm
  subst p'
  have hz : P.exception α p w22bOneCut = (p.U : Set P.X)ᶜ := by
    rw [Solvers.Problem.exception, oneOutside (P := P)]
  have hne : (p.U : Set P.X)ᶜ ≠ Set.univ := by
    intro he
    exact (show x ∈ (p.U : Set P.X)ᶜ from he.symm ▸ Set.mem_univ x) hx
  obtain ⟨t,ht,drop,_⟩ := hd w22bOneCut C hp (hz.symm ▸ p.U.isOpen.isClosed_compl)
    (hz.symm ▸ hne)
  exact ⟨t,ht,drop⟩
end CheckP5
#print axioms CheckP5.actualCut
#print axioms CheckP5.mustAnswer
```

</details>

<details>
<summary>Exact.py · reviewer arithmetic controls</summary>

```python
from fractions import Fraction as Q
from math import comb, factorial
from itertools import product
from sympy import symbols, Poly, expand, I

def mul(z,w):
    a,b = z
    c,d = w
    return a*c-b*d, a*d+b*c

def power(z,k):
    if k < 0:
        a,b = z
        assert a*a+b*b == 1
        return power((a,-b),-k)
    w = (1,0)
    while k:
        if k%2:
            w = mul(w,z)
        z,k = mul(z,z),k//2
    return w

def bound(z,delta):
    s = len(z)
    if not s:
        return 0,1
    n = 1
    while (2*n+1)**s * (1-delta**2/4)**n >= Q(1,2):
        n += 1
    rng = range(-n,n+1)
    c = {a:Q(comb(2*n,n+a),comb(2*n,n)) for a in rng}
    powers = [{a:power(u,a) for a in rng} for u in z]
    cost,rel = Q(0),Q(0)
    for e in product(rng,repeat=s):
        w,b = (1,0),Q(1)
        for p,a in zip(powers,e):
            w,b = mul(w,p[a]),b*c[a]
        d = max(abs(1-w[0]),abs(w[1]))
        if not d:
            rel += b
        else:
            cost += b/d
    T = int(4*cost)+1
    assert rel >= 1 and rel-2*cost/T > Q(1,2)
    return n,T

u = (Q(3,5),Q(4,5))
ii = (0,1)
for z in [(),((1,0),),((-1,0),),(u,u,ii)]:
    print("R1",bound(z,Q(3,2)))
m = sum(j*(2**3+1)**j for j in range(1,3))
assert m == 171 and factorial(m)%4 == 0
for a,b,c in product(range(-5,6),repeat=3):
    w = mul(mul(power(u,a),power(u,b)),power(ii,c))
    assert (w==(1,0)) == (a+b==0 and c%4==0)
    assert (power(w,4)==(1,0)) == (a+b==0)
print("R2",m)

def coeff(R,a):
    return [-R**6,2*R**5+4*a*R**4,-(4*a*a*R**2+8*a*R**3+3*R**4),
            8*a*R**2+8*a*a*R+4*R**3,-(4*a*a+8*a*R+3*R**2),4*a+2*R]

X,R,a,P,A,B,C,E,r,x = symbols("X R a P A B C E r x",real=True)
poly = Poly((X-R)**2*(X**2-2*a*X+R**2)**2,X)
assert all(expand(poly.nth(j)+v)==0 for j,v in enumerate(coeff(R,a)))
assert expand(A*(P*x+r)+C - (P*A*x+(A*r+C)))==0
R,a = 1+P**2,1-P**2
assert expand(a*a+4*P*P-R*R)==0
def val(n):
    z = expand((a+2*P*I)**n)
    return expand(n*(R**n-z.as_real_imag()[0])/P - B*z.as_real_imag()[1]+E*R**n)
v = [val(n) for n in range(13)]
assert all(Poly(t,P,B,E,domain="ZZ") is not None for t in v)
assert v[0]==E and expand(v[1]-(2*P+E*R-2*P*B))==0
for n in range(7):
    assert expand(v[n+6]-sum(c*v[n+i] for i,c in enumerate(coeff(R,a))))==0
for B0 in [0,6,7,8]:
    for E0 in [-1,0,1,2]:
        if E0>0:
            N = (B0**2+2*E0-1)//(2*E0)
            assert 2*E0*(N-1)<B0**2<=2*E0*N
assert 3**2>2**2+2**2 and 2**2<1**2+2**2
assert (2*factorial(1))**(factorial(1)+1)==4 and factorial(4)==24
assert (2*factorial(2))**(factorial(2)+1)==64 and factorial(64)%2==0
assert (2*factorial(6))**(factorial(6)+1)==1440**721
def extend(c,t,n):
    w=t[:]
    for _ in range(n-len(t)):
        w.append(sum(a*b for a,b in zip(c,w[-len(c):])))
    return w
assert extend([1,0],[2,0],10)==[2,0]*5
assert extend([-1],[1],50)[24:26]==[1,-1]
assert extend([2],[1],25)[24]==2**24
assert extend([2],[0],25)==[0]*25
assert extend([1],[-1],25)==[-1]*25
w=[n*(5**n-power((3,4),n)[0])-5**n for n in range(32)]
assert w==extend(coeff(5,3),w[:6],len(w))
print("AI6",coeff(5,3),w[:8],max(map(abs,coeff(5,3)+w[:6])))
for p in (7,8):
    for rr in (0,1,p-1):
        for j in (0,1,2,3):
            n=p*j+rr
            t=power(u,n)
            assert t==mul(power(power(u,p),j),power(u,rr))
            assert w[n]==(5**p)**j*5**rr*((p*j+rr)*(1-t[0])-1)
            for b in (7*p-1,7*p,7*p+1):
                assert w[n]+5**n-b*power((3,4),n)[1]==(
                    (5**p)**j*5**rr*((p*j+rr)*(1-t[0])-b*t[1]))
print("residue controls OK")
```

</details>

### Machine-readable claims

```claim-json
{"id":"CLM-W22B-P5-001","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"Wave 22B P5 · Conditional composition","three_axis":"[implication | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"ArithmeticCharts and PhaseTests plus the frozen EV theorem.","statement_tex":"The type is ArithmeticCharts → PhaseTests → SkolemPositivity.Statement. Full archive type comparison fails and the conclusion agrees after two parameters.","open_gap_tex":"Both closed arguments absent.","constants_exact":[],"scope_counterexample":"The archive proof is unreachable.","next_target":"Independently check the two binder domains.","requires":["CLM-W1-004","OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct"],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22B-P5-002","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"Wave 22B P5 · R1 block return","three_axis":"[implication | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Unit phases with exact finite product tests and certified positive rational nonrelation distances. Rational $0<\\delta<2$.","statement_tex":"For each centre in the exact relation torus and every $M\\ge0$ some $0\\le n<T$ has coordinate distances below $\\delta$, where $T=\\lfloor4C_N\\rfloor+1$.","open_gap_tex":"No global phase classifier follows.","constants_exact":[],"scope_counterexample":"For $z=-1$ the centre $i$ is excluded.","next_target":"Check resonant mass and strict distance.","requires":[],"kills":[],"aliases":[["lattice","H_L"]],"proof_path":"attacks/wave-22/astra63_w22b_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22B-P5-003","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"Wave 22B P5 · R2 rank stop and finite kernel","three_axis":"[implication | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Nonzero elements of one presented number field, all embeddings and finite support, exact arithmetic, shrinking intervals and integer reduction.","statement_tex":"Independent torsion relations and certified minor ranks eventually sum to $s$. Saturation then the finite character kernel gives all exact relations.","open_gap_tex":"No Partrec implementation.","constants_exact":[],"scope_counterexample":"Repeated phases with a fourth root require an index-four correction.","next_target":"Prove encoded totality on a mixed tuple.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22B-P5-004","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"Wave 22B P5 · R3 nonempty presentation guard","three_axis":"[equivalence | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"Any literal datum $d=((a,w),r)$ with $k=|a|$.","statement_tex":"Existence of Presented is equivalent to positive order, equal lengths, nonzero coefficient head, valid residue and a nonzero progression term before $k$. The existential has ComputablePred.","open_gap_tex":"No algebraic form is returned.","constants_exact":[],"scope_counterexample":"Odd residues of the two-cycle are empty.","next_target":"Bind the guard to a computed reduced form.","requires":["CLM-W1-004"],"kills":[],"aliases":[["predicate","Row31.Presented"]],"proof_path":"attacks/wave-22/astra63_w22b_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22B-P5-005","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"Wave 22B P5 · R4 divided integral family","three_axis":"[implication | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Order six, $P=\\mathrm{skolemPeriod}(6)$, $R=1+P^2$, $z=1-P^2+2Pi$, natural $B$, integral $E$, residue zero.","statement_tex":"The divided family has $A=1,C=0$ on its progression. At $E=0$ the forced bits at $B=0,6,7$ are false, false, true. For positive $E$ use the ceiling of $B^2/(2E)$.","open_gap_tex":"Class restriction only.","constants_exact":[],"scope_counterexample":"Rigidity assumes the positive original slope.","next_target":"Check all competing circle formulas.","requires":["CLM-W1-004","CLM-W1-006"],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22B-P5-006","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"Wave 22B P5 · AI6 residue normalization","three_axis":"[implication | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"AI6 with $0\\le r<P$ and $3+4i=5e^{2\\pi i\\theta}$.","statement_tex":"Every tester must give true. The tuple is $5^r(P,0,r,-1)$ and $\\tau=-r\\theta$. Generally at zero offset $E_0=0$ the boundary is $B_0\\ge7PA_0$.","open_gap_tex":"No general decision algorithm.","constants_exact":[],"scope_counterexample":"The coefficient $P$ multiplies the slope only in the unscaled input family.","next_target":"Check both ends of the residue window.","requires":["CLM-W1-006"],"kills":[],"aliases":[["example","AI6"]],"proof_path":"attacks/wave-22/astra63_w22b_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22B-P5-007","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"Wave 22B P5 · R5 compulsory response","three_axis":"[implication | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"Charts, a valid node, and integer $C>0$.","statement_tex":"The constant-one polynomial with $C$ forces a response with strictly lower child ranks.","open_gap_tex":"No response algorithm.","constants_exact":[],"scope_counterexample":"The zero cut has full exceptional set.","next_target":"Test termination independent of correctness.","requires":["CLM-W1-004"],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22B-P5-008","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"Wave 22B P5 · R6 arbitrary realized cut","three_axis":"[equivalence | kernel_verified | class]","status":"verified_kernel","exec":true,"hypotheses_tex":"One realization, arbitrary polynomial and integer constant, literal exception.","statement_tex":"Correctness is equivalent to absence of Excess. Correctness-conditional child coverage implies the literal coverage disjunction.","open_gap_tex":"Response existence and rank remain separate.","constants_exact":[],"scope_counterexample":"The patch complement gives the uniqueness domain.","next_target":"Check the exact lift and field bound.","requires":["CLM-W1-004"],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22B-P5-009","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"Wave 22B P5 · R7 staged descent","three_axis":"[theorem | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"Natural dimensions and stages, handoff from 2 to 1 or dimension drop to stage at most 2.","statement_tex":"The rank $3d+s$ drops strictly.","open_gap_tex":"Actual descent of exceptional children missing.","constants_exact":[],"scope_counterexample":"A dimension drop of one with child stage three can tie.","next_target":"Prove dimension drop for complete exceptional inverse images.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22B-P5-010","rev":1,"rows":[31],"bin":1,"wall":"W1","title":"Wave 22B P5 · Exact replay","three_axis":"[theorem | unchecked | finite_test]","status":"qualified","exec":true,"hypotheses_tex":"Inline exact Python with rational radius $3/2$ and the listed examples.","statement_tex":"The mixed tuple returns $N=13,T=1498$ and AI6 gives $u_7=-66351$. The recurrence coefficients match polynomial expansion.","open_gap_tex":"Finite checks only.","constants_exact":[],"scope_counterexample":"Small strides are controls only.","next_target":"Review the universal proofs separately.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22B-P5-011","rev":1,"rows":[31],"bin":2,"wall":"W1","title":"Wave 22B P5 · Unfilled programs","three_axis":"[implication | unchecked | universal]","status":"conditional_sketch","exec":false,"hypotheses_tex":"Proposed arithmetic and geometric algorithms.","statement_tex":"To instantiate the adapter requires a total computable phase tester and seed plus partial recursive question and response programs with the full specifications.","open_gap_tex":"Both implementations and correctness proofs remain absent.","constants_exact":[],"scope_counterexample":"Finite representability gives no program.","next_target":"Prove the relation computation first.","requires":["CLM-W1-004"],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22B-P5-012","rev":1,"rows":[31],"bin":2,"wall":"W1","title":"Wave 22B P5 · R8 numerical separation","three_axis":"[implication | unchecked | class]","status":"conditional_sketch","exec":false,"hypotheses_tex":"Certified nonempty reduced algebraic form with subdominant maximum $r<\\rho$, using zero for an empty tail.","statement_tex":"At $w=(r+\\rho)/2$, mass bound $C$ and $T+1\\ge2r/(\\rho-r)$ imply Gap.","open_gap_tex":"Certified form and initial coverage needed.","constants_exact":[],"scope_counterexample":"Even zero tail needs coverage of small dominant terms.","next_target":"Prove the seed specification.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22B-P5-013","rev":1,"rows":[31],"bin":2,"wall":"W1","title":"Wave 22B P5 · R9 support price","three_axis":"[implication | unchecked | class]","status":"conditional_sketch","exec":false,"hypotheses_tex":"All new truncated hits above primes dividing $m\\ge1$.","statement_tex":"Their absolute normalized sum is at most $\\log\\operatorname{rad}(m)\\le\\log m$.","open_gap_tex":"Support on actual contact codes unproved.","constants_exact":[],"scope_counterexample":"Fixed places must be priced separately.","next_target":"Construct a contact presentation with its support proof.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22B-P5-014","rev":1,"rows":[31],"bin":4,"wall":"W1","title":"Wave 22B P5 · N1 through N4","three_axis":"[counterexample | unchecked | instance]","status":"refuted","exec":false,"hypotheses_tex":"Test the four restricted shortcuts separately.","statement_tex":"Archimedean logs miss valuations, saturation loses torsion, false defaults fail and dimension alone can tie.","open_gap_tex":"No refutation of either target.","constants_exact":[],"scope_counterexample":"The witnesses concern distinct shortcuts.","next_target":"Use full support, character kernel, valid-input tests and stages.","requires":[],"kills":[{"target":"Archimedean rank only","instance":"(3+4i)/5","keeps":"All infinite places","drops":"Finite support"},{"target":"Saturation as exact relations","instance":"-1","keeps":"Torsion relation","drops":"Parity"},{"target":"Global false extension","instance":"([1],[-1],0)","keeps":"Valid datum","drops":"Negative constant"},{"target":"Dimension-only handoff","instance":"Equal dimension","keeps":"Two calls","drops":"Strict drop"}],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W22B-P5-015","rev":1,"rows":[31],"bin":4,"wall":"W1","title":"Wave 22B P5 · Overbroad test readings","three_axis":"[counterexample | unchecked | instance]","status":"refuted","exec":false,"hypotheses_tex":"Consider the proposed rejection on malformed inputs or omit positivity of the first slope.","statement_tex":"A terminating rational operation before false is permitted on mismatched data. Zero slope allows a constant-zero identity with another positive slope and trivial second phase.","open_gap_tex":"No counterexample with both positive slopes.","constants_exact":[],"scope_counterexample":"Retain the contextual guard.","next_target":"Reject wrong outcomes or divergence.","requires":[],"kills":[{"target":"Mandatory short circuit","instance":"Mismatched lengths","keeps":"False result and totality","drops":"Prescribed order of evaluation"},{"target":"Rigidity without positive first slope","instance":"Zero expression","keeps":"Nontorsion first phase","drops":"Nonzero first harmonic"}],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p5.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

### Completion record v2

The report digest in this record uses exactly 64 zeros in its own digest field, UTF-8 with final LF. The literal digest accompanies handback. Inline source digests include the final LF and exclude fences.

```yaml
completion_record:
  proved: >-
    [implication | kernel_verified | universal] ArithmeticCharts and PhaseTests imply the ten conjuncts.
    [equivalence | kernel_verified | universal] For all data, guard is equivalent to existence of Presented, with a computable indicator.
    [equivalence | kernel_verified | class] Correctness on a realized cut is equivalent to absence of Excess.
    [implication | kernel_verified | universal] Every valid node must answer the constant-one cut with strictly lower child ranks for every positive constant.
    [implication | unchecked | class] R1 and R2 give uniform block returns and the exact relation kernel under the specified effective primitives. R4 gives a restricted classifier.
  open_assumptions: >-
    [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct].
    No global PhaseTests or ArithmeticCharts term, no verified algebraic normal form, relation or decision program, no uniform geometric question and response implementation.
    Single lineage for all paper additions.
  hunches: "none"
  refuted: >-
    Archimedean-only rank, saturation as exact relations, false outside the special family, dimension-only handoff and the overbroad evaluation-order and zero-slope readings.
    Neither program proposition is refuted.
  do_not_redo: >-
    If any AI6 residue is false or a zero residue true, reject. If constant one has no response or unconditional descent fails, reject.
    If any outer proof argument survives, retain zero closure credit.
  gate_c_delta: "0/6 anchors, 0/41 files in the kernel. No new paper closure."
  gate_d_delta: "0/6 anchors, 0/41 files."
  research_leverage: "MEDIUM — a verified finite guard and sharper tests for the two remaining programs."
  audit_needed: "Blind Carbon on R1, R2, R4 and R6 geometry and contact scope. Opus 5.5 on literal types, guard and program quantifiers."
  next_attack: "Prove totality of the encoded complementary-rank search and its finite torsion kernel on a presented field."
  deliverables_sha256:
    report: "attacks/wave-22/astra63_w22b_triage_p5.md 41fef2db12c004f22bf0ece46e1c8e79809c79c3c461278985da6a7ec41766c4"
    verifier: "inline Exact.py a2c615fd44cf52195e4bfa4b0aa53421dfee054254c97fda97b4e4e152875ed6"
    inbox: "none"
```

**EE Feedback** · The query surfaced the conditional v2 adapter and the AI6 leading-sign failure, which identified the two binders and the phase regression immediately.
The fallback flagged weak recall and ranked unrelated wall updates. Direct links to the `Presented`, `PhaseTests` and `Charts` definition spans would help.
