# Wave 20 Track 1, seat 3/3 (Dreaming Fable v2): what the ATG existence engine keeps, what it leaves out, a circuit law for Row 18, and three smallest tests

**Seat.** Fable, no Lean build. Primary texts read from the staged December builds of `atg_main.tex`, `adc_main.tex`, `abc_main.tex`, `vojta_main.tex`, `erh_main.tex` (digests in Section 9). All five are Tier-2 manuscripts: they earn no Gate C credit, and every sentence below of the form "the text states" is a reading, not an endorsement.

**State.** HEAD at start `7b75f51`; the tree moved several times during the seat (Section 9). Gate C stays at `1/6` kernel-compiled (Row 20) and `3/41` paper-closed (Rows 20, 27, 31). Gate D stays at `0/6` and `0/41`. This report adds `0` to both. No tracked file was edited, nothing was committed or pushed.

**Independence.** My findings F1 to F9 were frozen in scratch at `2026-12-13T03:19:19Z` (digest in Section 9) before I opened the two sibling reports of this track. Everything they anticipate is credited where it is used.

## 0. Verdict

1. **What Sections 9 and 15 of `atg_main.tex` are.** They are the two ends of one proof by contradiction that a functional exists: if the next spectral flat were missing, every tensor computation could be compressed (Section 9), a program that reads its own text could apply the compression to itself (Section 15), and the identity on $E$ rails would cost less than the two-error rank bound allows. Compactness then glues the functionals. The output is an existence statement with values known only on diagonal tensors. Neither section contains Witt jets; those live in `abc_main.tex` and `vojta_main.tex` (Section 1.1).
2. **In arithmetic terms** the flat theorem plays the part of a zero estimate, the adelic comparison A.1 plays the part of a slope inequality for objects that have no determinant, the Witt jets of the applications play the part of the derivation $d/dt$, and the simulation primes manufacture the list of violations that a single counterexample does not provide (Section 3.1). This is why one engine serves abc, Vojta and ERH. For Schanuel and Zilber-Pink I have only comparator file names and make no claim.
3. **What the engine does not carry** is three data, one per wall: a **scale** (the modulus at the printed size), an **orientation** (the side from which a critical point is approached, equivalently an honest module), and a **marking** (a canonical representative in an orbit). I correct my own frozen view here: small normals are not what is lost. They come from the canonical filtration, and the descent from effective truncated Vojta already yields them at a computable entrance height (wiki blocks B06 and B603); the wall of Row 18 is the entrance threshold at the printed size (Sections 3.2 and 4).
4. **Row 18 on circuit frames is an effective theorem on sums of units.** For the forms $X_1,\dots,X_r,X_1+\dots+X_r$ over $\mathbb Q$ the minimum of the printed left side over all frames is $\Pi_{T'}(x)/(M(x)H(x)^r)$, and Row 18 is equivalent to a statement $U_r$ in which the hypothesis is the inequality of Evertse's theorem on sums of $S$-units and the threshold is linear in $\sum_{p\in T}\log p$ (Lemma L1, Section 1.2).
5. **No circuit frame is free of abc, in any rank.** On binomial points Row 18 at parameter $n=0$ forces $c^{r-1}\le r\,(e\,\mathrm{rad}(abc)\prod_{p<r,\,p\nmid abc}p)^{B_r}$ (Lemma L2, Section 1.3). Rank two is wiki block B46/B97, rank three was found first by Astra's seat 2 with a different point; ranks four and above and the general lower bound for normals are new here.
6. **Rows 02 and 18 ask for the same missing exponential.** In $\log_2\log_2\log_2$ of the abc multiplier, Row 02 sits at $12n+90$, the abc content of Row 18 at about $514$ (rank two) and $567$ (rank three), and the Tier-1 comparator at $3\cdot2^{6400050}$ or more. Row 02 at $n\le35$ implies the rank-two inequality and at $n\le39$ the rank-three one; the comparator implies neither (Proposition J, Section 1.4).
7. **The circuit law is not a theorem about global fields.** Over $\mathbb F_p(t)$ the Frobenius family $(t^{p^k},1)$ refutes it. Over $\mathbb Z$ the corresponding points differ from a Frobenius orbit by a carry, and the carry is what the Witt jets of the abc manuscript measure (Lemma L4, Section 1.5).
8. **Signs.** For $\mathbb Q$-independent ordinates the value distribution of an explicit-formula sum does not change when a multiplicity changes sign, so no statistic of sizes can separate a zero from a pole (Lemma S). A radial limit can, and because orders are integers a bound with a factor of two to spare is enough (Lemma O, Section 1.6).
9. **Three smallest theorems** (Section 6): W1, the four-term unit equation with a height bound linear in the radical, off planes of height at most $1024$; W2, no pole of $\zeta_{K_5}/\zeta$ at a simple zero of $\zeta$ for a totally real $A_5$ quintic field, in the oriented form of Lemma O; W3, a height gap at the orbit minimum for rational points on simple fibres of the compact family $X^6$.
10. **Verifier.** Standard library, 3,909 checks, 26 planted mutations, none surviving (Section 1.8).

## 1. LOAD-BEARING PROVED

Everything in this section is a paper argument of mine or a reading of a source, tagged `unchecked` until a second reader has gone through it. The finite parts are replayed by the verifier (Section 1.8). Line numbers of the five manuscripts refer to the staged builds whose digests are in Section 9.

### 1.1 What Sections 9 and 15 of `atg_main.tex` prove `[theorem | unchecked | instance]`

This is a source reading. The object of Part III of the text (Sections 9 to 15, lines 2528 to 5559) is one statement, Theorem `modular:thm:flat`: a modular spectral $k$-flat exists for every $k$. The proof is an induction on $k$.

- **Base** (lines 2531 to 2532): the modular spectral line, which is matrix rank with two errors (the robust cut-rank theorem, line 457: if $Y=Z+G+E$ with $Z\in2^{-b}\mathbb Z$, $G\in2^q\mathbb Z$ and $E$ small, then the rank of $Z$ is at least a fixed proportion of the rank of $Y$; the proof compares a minor that is divisible at $2$ with its size at infinity).
- **Section 9** (lines 2528 to 2865). Assume a $k$-flat exists and no $(k+1)$-flat does. Then there is "a uniform obstruction to realizing the corner distances of a Euclidean $(k+1)$-cube" (lines 2534 to 2536). From it the text derives the acceleration theorem (lines 2675 to 2704): for the tensor $R$ of $T$ independent copies of any elementary factor there is a dyadic sum of programs $\widehat R$ on the same pins with $R-\widehat R=C+G+L$ on $E$ rails, where $C$ has value at most $(2-d_*)E$ at every $k$-flat functional, $G$ has entries in $2^{1000E}\mathbb Z$ and $\|L\|_\infty\le2^{-1000E}$; each term of $\widehat R$ is the output of one fixed trivalent program of size at most $e\,h^{\epsilon}$. The text adds: "The description bound in the second assertion is essential."
- **Sections 10 to 14** turn a computation into something that can be checked locally: computation traces become word records, memory access is verified by tagged permutation gates and sorting networks, and deterministic checks ensure that each accepted input has exactly one extension, so that a signed sum over accepting paths is preserved. This is the quasi-linear tableau that the brief calls Cook-Levin.
- **Section 15** (lines 5102 to 5559). A controller is given "its own padded $h^2$-bit program as a read-only" input; "the idea is self-application, as in Kleene's recursion theorem" (lines 5483 to 5487). This yields the exact identity $Z(u)=I+F(u)$ (line 5513). Applying the acceleration theorem to the controller gives $I-C\in2^{20E}\mathbb Z+[-2^{-18E},2^{-18E}]$ entrywise with $\mathcal P_k(C)\le2E-d_*E/2$ (lines 5516 to 5532), against the coordinate barrier (lines 2500 to 2513): a dyadic tensor that agrees with $E$ wires between opposite coordinate terminals up to multiples of $2^{4E}$ and errors $2^{-4E}$ has $\mathcal P_k\ge2E-O_k(1+\log_2(1+B/E))$. Hence a $(k+1)$-flat exists.
- **After the induction** (line 5545): "Compactness gives a system on the whole plane."

Three features of this proof matter below. (a) It is a proof by contradiction followed by a compactness argument; no functional is constructed, and the only values the text knows are those on diagonal tensors, $H(D_I(d))=\Delta(I)\log d$. (b) The single quantitative input is the two-error rank bound, which is the product formula for a minor at the places $2$ and $\infty$. (c) `atg_main.tex` contains no occurrence of "Witt" or "jet". The Witt jets belong to the applications: `abc_main.tex` lines 469 to 476 view each integer coordinate modulo $p^s$ as a Witt vector over $\mathbb F_p$, add a formal increment by Witt addition and truncate by weight. Astra's seat 2 states the same absence (its Section 1.1); I had frozen it independently as F1.

What the applications say about their own limits, in their words:

| Text, line | Sentence | Datum that is not delivered |
|---|---|---|
| `vojta_main.tex` 190 to 191 | "A single violation at an arbitrarily large height is consistent with the bound on the length of such a list." | scale |
| `vojta_main.tex` 287 | "We give no bound for the running time." | scale |
| `abc_main.tex` 143 to 144 | "The count alone cannot rule out a triple in an arbitrarily distant interval." | scale |
| `erh_main.tex` 121 to 122 | "Our argument does not exclude poles on the critical line." | orientation |
| `abc_main.tex` 3807 to 3808 | "Thus the rate of convergence can depend on the degree of this field without changing the thresholds" | uniformity in the field |

The abc manuscript does obtain an explicit threshold (`abc_main.tex` 128 to 137, a six-fold tower), by a separate numerical argument on the three-marked line in which congruence approximations at many primes "take the place of the other triples in the comparison" (lines 149 to 154). So the scale is not absent everywhere; it is paid for by the simulation layer, and Section 1.4 measures the price.

### 1.2 Lemma L1: the printed left side on a circuit frame `[theorem | unchecked | universal]`

Notation for Sections 1.2 to 1.5. Fix $r\ge2$ and the $r+1$ linear forms $L_i=X_i$ ($1\le i\le r$), $L_{r+1}=X_1+\dots+X_r$ over $\mathbb Q$, the circuit frame of rank $r$ (for $r=3$ this is the connected test $X,Y,Z,X+Y+Z$ of the ledger). All coefficients are $0$ or $1$, so `listHeight L = 0`. For $x\in\mathbb Q^r\setminus\{0\}$ let $\hat x$ be the primitive integer vector proportional to $x$, $v_i=L_i(\hat x)$ the $r+1$ values, $H=\max_{i\le r}\lvert v_i\rvert$ and $M=\max_{i\le r+1}\lvert v_i\rvert$, so that $H\le M\le rH$ and `affineHeight x` $=\log H$. For a finite set $T$ of primes and $x$ with all values nonzero, let $\Pi_{T'}(x)$ be the largest divisor of $\prod_{i\le r+1}\lvert v_i\rvert$ that is prime to every $p\in T$. Write $B_{r,n}$ for `singleBound r (r+1) 1 n`, that is
$$B_{r,n}=2^{(32(r+1))^{3r+70}\cdot2^{7}(n+1)^{6}(\lfloor\log_2(2n+2)\rfloor+1)^{7}},\qquad B_{r,0}=2^{(32(r+1))^{3r+70}\cdot2^{14}},\qquad B_{3,0}=2^{2^{567}}.$$

**Lemma L1.** In `EffectiveSubspace.lean` (lines 33 to 68) take $K=\mathbb Q$ and the circuit frame of rank $r$.

1. Any $r$ of the $r+1$ forms are linearly independent, so a frame at a place is the omission of one form.
2. If all $r+1$ values of $x$ are nonzero, then the minimum of `leftHandSide L T fI fF x` over all frames is
$$\frac{\Pi_{T'}(x)}{M(x)\,H(x)^{r}},$$
attained by omitting, at each place, a form whose value is largest at that place.
3. For such $x$ the hypothesis `hle` holds for some choice of frames if and only if $\Pi_{T'}(x)^{\,n+1}\,H(x)\le M(x)^{\,n+1}$, that is $\Pi_{T'}\le M\,H^{-1/(n+1)}$.
4. If some value vanishes, the conclusion of Row 18 holds with a normal of height $0$.

*Proof.* The left side and the height are unchanged when $x$ is multiplied by a nonzero rational number: every factor of the left side is a ratio at one place, and the height is invariant by the product formula. So let $x=\hat x$. At a prime $p\in T$ we have $\lVert x\rVert_p=1$, every $\lvert v_i\rvert_p\le1$, and some coordinate is a $p$-unit. Omitting a form whose value is a $p$-unit gives the local factor $\prod_{i\le r+1}\lvert v_i\rvert_p$, and no omission gives less. At infinity $\lVert x\rVert_\infty=H$ and the least local factor is $\prod_i\lvert v_i\rvert/(M H^{r})$. The choices at different places are independent and all factors are positive, so the minimum is the product of the local minima, $\prod_i\lvert v_i\rvert\cdot\prod_{p\in T}\lvert\prod_iv_i\rvert_p/(MH^r)=\Pi_{T'}/(MH^r)$. Item 3 is item 2 inserted in `hle`, which for $K=\mathbb Q$ reads: left side $\le H^{-(r+1/(n+1))}$. For item 4, if $v_i=0$ the coefficient vector of $L_i$ is a normal with entries $0$ and $1$. $\square$

**Corollary (the statement $U_r$).** Row 18, restricted to $K=\mathbb Q$ and the circuit frame of rank $r$, is equivalent to the following statement $U_r$. For every finite set $T$ of primes, every $n\ge0$ and every primitive $x\in\mathbb Z^r$ with all $r+1$ values nonzero: if
$$\Pi_{T'}(x)\le M(x)\,H(x)^{-1/(n+1)}\qquad\text{and}\qquad\log H(x)>B_{r,n}\Big(1+\sum_{p\in T}\log p\Big),$$
then $y\cdot x=0$ for some nonzero $y\in\mathbb Z^r$ with $\log\lVert y\rVert_\infty\le4^r(r+1)^2$.

The equivalence is exact, because Row 18 quantifies over all frames and the hypothesis for the minimising frame is the weakest. Since $M\le rH$, the first hypothesis says that the part of the product of all $r+1$ terms of the relation $v_1+\dots+v_r=v_{r+1}$ lying outside $T$ is at most $r\,H^{1-\epsilon}$ with $\epsilon=1/(n+1)$. Up to the factor $r$ this is the hypothesis of Evertse's theorem on sums of $S$-units (quoted from memory, Section 2.5), whose conclusion is finiteness outside vanishing subsums. So on circuit frames Row 18 is an **effective** form of that theorem with two specific features: the height threshold is linear in $\sum_{p\in T}\log p$, and the exceptional set consists of hyperplanes of height at most $4^r(r+1)^2$.

Prior work on record: the case in which all values are $T$-units, in ranks two and three, is the computation of Astra's Lane 4 Round 5 (`attacks/wave-20/astra63_w20_lane4_r5_hostile_audit_w20_big8.md`, lines 276 to 280), which obtains the left side $1/(\mathcal H_{\rm all}\mathcal H_x^{r})$. Lemma L1 adds the general term $\Pi_{T'}$, all ranks, the exact equivalence, and the identification of the shape.

### 1.3 Lemma L2: every circuit frame contains a radical inequality `[implication | unchecked | universal]`

**Lemma L2.** Let $m\ge1$, $r=m+1$, let $a,b$ be coprime positive integers, $c=a+b$, and
$$x_k=\binom mk a^kb^{m-k}\quad(0\le k\le m),\qquad T=\{p:\ p\mid abc\}\cup\{p:\ p\le m\}.$$

1. The point $x$ is primitive, its coordinates add up to $c^m$, all $r+1$ values are $T$-units, $M=c^m$, and `hle` holds at $n=0$.
2. Every nonzero $y\in\mathbb Z^{r}$ with $y\cdot x=0$ satisfies $\max_k\lvert y_k\rvert\binom mk\ge\max(a,b)$.
3. Consequently Row 18 at $(r,R,n,K)=(m+1,m+2,0,\mathbb Q)$ implies, whenever $\max(a,b)>\binom m{\lfloor m/2\rfloor}e^{4^r(r+1)^2}$,
$$c^{m}\le(m+1)\Big(e\cdot\mathrm{rad}(abc)\cdot\prod_{p\le m,\ p\nmid abc}p\Big)^{B_{r,0}}.$$

*Proof.* (1) $x_0=b^m$ and $x_m=a^m$ are coprime, the sum is the binomial theorem, a prime dividing $x_k$ divides $ab\binom mk$, and the primes of $\binom mk$ are at most $m$. All values are positive and $c^m$ is the largest. By Lemma L1 the minimum of the left side is $1/(c^mH^r)\le H^{-(r+1)}$. (2) The form $F(X,Y)=\sum_ky_k\binom mkX^kY^{m-k}$ is nonzero, has integer coefficients and vanishes at $(a,b)$. So $bX-aY$ divides it over $\mathbb Q$, and since $bX-aY$ is primitive, Gauss's lemma gives $F=(bX-aY)\,G$ with $G=\sum_{j=0}^{m-1}g_jX^jY^{m-1-j}\in\mathbb Z[X,Y]$ nonzero. The coefficient of $X^kY^{m-k}$ in $F$ is $b\,g_{k-1}-a\,g_k$. If $j$ is the largest index with $g_j\ne0$ then $y_{j+1}\binom m{j+1}=b\,g_j$, and if $i$ is the smallest then $y_i\binom mi=-a\,g_i$. (3) A normal of height at most $4^r(r+1)^2$ would give $\max(a,b)\le\binom m{\lfloor m/2\rfloor}\lVert y\rVert_\infty$, which the guard excludes. By $U_r$ the second hypothesis must fail, so $\log H\le B_{r,0}(1+\sum_{p\in T}\log p)$, and $c^m\le(m+1)H$. $\square$

The bound in item 2 is attained: for $(a,b)=(4,1)$ and $m=2$ the point is $(1,8,16)$ and $y=(0,2,-1)$ gives $\max_k\lvert y_k\rvert\binom2k=4$.

**Reading by rank.**

- $m=1$: the statement is wiki block B46/B97 (`wiki/pages/10-verified-building-blocks.md`, lines 336 and 631 to 633; kernel-proved there in the form $\log b\le\max\{144,S_0(1+\log\mathrm{rad}(abc))\}$ with $S_0=B_{2,0}=2^{96^{76}\cdot2^{14}}$).
- $m=2$: $abc$ is even, so the extra product is empty, and the guard is absorbed because $4e^{1024}<e^{B/2}$. For **all** coprime positive $a,b$,
$$a+b\le\sqrt3\,\big(e\,\mathrm{rad}(ab(a+b))\big)^{B/2},\qquad B=B_{3,0}=2^{2^{567}}.$$
Astra's seat 2 proved the same consequence first, with the point $(a^2,ab,b(a+b))$ and constant $2$ in place of $\sqrt3$ (its Section 1.3), and my frozen F4 had a third point, $((a+b)^3,-a^3,-b^3)$, with exponent $B/3$. An earlier variant with the radical of $ab(a+b+ab)$ is in `attacks/wave-21/astra63_w21_step1_flagships_d01_d12_hostile_triage.md`, line 375. I claim no priority for rank three.
- $m\ge3$: new here, as is item 2 in general. The points lie on the rational normal curve of degree $m$ with binomial weights, which is why no fixed hyperplane contains them while a fixed set of quadrics does. Astra's remark that a small nonlinear relation cannot replace the linear one therefore holds in every rank from three on.
- A concrete face: with $(a,b)=(2^k,1)$ and $m=2$, Row 18 implies $\log\mathrm{rad}(2^k+1)\ge(2k\log2-\log3)/B-1-\log2$, a lower bound for the radical of $2^k+1$ that is linear in $k$.

**What this settles.** The strategy premise that the first nonsplit circuit might be approached without abc is false in every rank: a proof of Row 18 on any circuit frame proves a polynomial abc inequality. The split-frame test $x=(a,b,ab)$ of the frontier file and of my Cycle 2 report (its Section 1.1) is the case in which a coloop is added to the rank-two circuit.

### 1.4 Proposition J: Rows 02 and 18 ask for the same missing exponential `[implication | unchecked | universal]`

Write an abc bound as $c\le K\cdot\mathrm{rad}(abc)^{E}$ and measure the multiplier by $\ell_3(K)=\log_2\log_2\log_2K$.

| Statement | Multiplier $K$ | Exponent $E$ | $\ell_3(K)$ |
|---|---|---|---|
| Row 02 at $n$ (`AbcInequalityRationals.lean`, line 40) | `tower 3 (12n+90)` | $1+\frac1{n+1}$ | $12n+90$ |
| Row 18, rank two (B97) | about $e^{S_0}$, $S_0=2^{96^{76}\cdot2^{14}}$ | $S_0$ | between $514$ and $515$ |
| Row 18, rank three (Lemma L2) | $\sqrt3\,e^{B/2}$, $B=2^{2^{567}}$ | $B/2$ | just below $567$ |
| Tier-1 comparator `EffectiveABC.explicit_abc_bound` | `cutoff δ` $=3^{2^{D^3}}$, $D=2^{w^{50}}$, $w=2^{\lceil64000/\eta\rceil}$, $\eta=\frac{\delta}{1+2\delta}<\frac12$ | $1+\delta$ | at least $3\cdot2^{6400050}$ |

**Proposition J.**

1. Row 02 at any single $n\le39$ implies the rank-three inequality of Lemma L2, and at any single $n\le35$ it implies the rank-two inequality of B97.
2. For every $\delta>0$ the two comparator statements `log_radical_bound` and `explicit_abc_bound` say nothing about coprime triples with $\ln c<$ `heightThreshold η`, and `heightThreshold η` $\ge2^{2^{3\cdot2^{6400050}}}$ for every admissible $\eta$. So every coprime triple in the window
$$\tfrac12\ln3+\tfrac B2\big(1+\ln\mathrm{rad}(abc)\big)<\ln c<2^{2^{3\cdot2^{6400050}}}$$
is excluded by Row 18 in rank three, and already by Row 02, and is not excluded by the comparator. The window is nonempty for every radical below a tower of height four.

*Proof.* (1) $\log_2$ of `tower 3 (12n+90)` is $2^{2^{12n+90}}$, and $\log_2(\sqrt3e^{B/2})>B/2=2^{2^{567}-1}$, so the multiplier of Row 02 is the smaller one as soon as $2^{12n+90}\le2^{567}-1$, that is $n\le39$; the exponent $1+\frac1{n+1}\le2$ is below $B/2$. For rank two, $\ln c\le2^{2^{12n+90}}\ln2+2\ln\mathrm{rad}\le S_0(1+\ln\mathrm{rad})$ as soon as $2^{12n+90}\le96^{76}\cdot2^{14}$, that is $n\le35$. (2) The first comparator statement has the hypothesis `heightThreshold η ≤ log c`. The second reads $c\le3^{\texttt{heightThreshold}}\,\mathrm{rad}^{1+\delta}$ and holds trivially when $\ln c<$ `heightThreshold`. Since $\eta<\frac12$ the Witt length is at least $2^{128001}$, the digit count at least $2^{2^{6400050}}$, and the height threshold at least $2^{2^{3\cdot2^{6400050}}}$. $\square$

**Meaning.** In the comparator the three nested exponentials are visible as three definitions (`wittLength`, `digitCount`, `heightThreshold`, lines 22 to 28 of `trusted_imports/openai_math_0a7d702b/ComparatorChallenges/EffectiveABC.lean`): the number of Witt slots is exponential in $1/\eta$, the number of digits is exponential in a power of the number of slots, and the height is exponential in a power of the number of digits. Row 02 and Row 18 each leave room for two. So the two rows ask for the same thing, the removal of one layer, and the abc content of Row 18 is weaker than Row 02 and stronger than the comparator. Astra's seat 2 shows from the inside that optimising the parameters of the retained scalar exclusion cannot remove the layer (its Section 1.2 and its negative register). Proposition J is the outside view. The gap between the comparator and Row 02 is already on record (`attacks/wave-20/ACTIVE_ERRATA.md`, line 158, item (v): the comparator yields a tower of height four and decides no individual Row 02 triple). What Proposition J adds is the position of Row 18: its abc content sits inside that gap, and Row 02 implies it. I found no earlier statement of these two facts in the wave reports or the wiki (search terms in Section 9).

### 1.5 Lemmas L3 and L4: the normals are needed, and the law is not a law of global fields

**Lemma L3 (diagonal family)** `[theorem | unchecked | class]`. For $x=(2^k,-2^k,3^j)$ and $T=\{2,3\}$ all four values of the rank-three circuit frame are $T$-units, $M=H$, the minimum of the left side is $H^{-4}$, so `hle` holds at $n=0$, and the second hypothesis holds as soon as $\max(k\log2,\,j\log3)>B(1+\log6)$. The radical is fixed and the height is unbounded, so the conclusion cannot be a height bound; the normal $(1,1,0)$ is needed. The seven degenerate planes of this frame (the three planes $X_i+X_j=0$ and the four planes on which one of the four values vanishes) are listed in Carbon's seat 1 report; I add only that the family lies above every threshold with a fixed set $T$.

**Lemma L4 (Frobenius families and carries)** `[counterexample | unchecked | universal]`.

1. Let $p$ be a prime and $k\ge1$. In $\mathbb F_p[t]$ one has $(t+1)^{p^k}=t^{p^k}+1$. So the point $(t^{p^k},1)$ of the rank-two circuit frame over $\mathbb F_p(t)$ has all three values supported on the places $t$, $t+1$ and $\infty$; its height is $p^k$; every normal is proportional to $(1,-t^{p^k})$ and has height $p^k$. The transcription of $U_2$ to $\mathbb F_p(t)$ therefore fails for every multiplier: the radical has degree $2$, the height is unbounded, and no normal of bounded height exists.
2. Over $\mathbb Z$ the corresponding points are $(a^p,b^p)$, and their third value differs from $(a+b)^p$ by $p\,C_p(a,b)$, where the carry $C_p(a,b)=((a+b)^p-a^p-b^p)/p$ is a positive integer for positive $a,b$: $C_2=ab$, $C_3=ab(a+b)$, $C_5=ab(a+b)(a^2+ab+b^2)$, $C_7=ab(a+b)(a^2+ab+b^2)^2$.
3. On the rank-three circuit frame the carry point $(a^p,b^p,p\,C_p(a,b))$, with $a,b$ coprime and $T$ the set of primes of $p\,ab(a+b)$, is a $T$-unit point for $p=2$ and $p=3$ (for $p=2$ it is the binomial point of Lemma L2). For $p=5$ its part outside $T$ is exactly $a^2+ab+b^2$; `hle` fails at $n=0$ as soon as $\max(a,b)\ge6$ and holds at $n=1$.

*Proof.* (1) Frobenius is additive in characteristic $p$; a normal $(y_1,y_2)$ satisfies $y_1t^{p^k}+y_2=0$. (2) Binomial theorem and the two classical factorisations. (3) For $p=5$: $a^2+ab+b^2$ is congruent to $b^2$ modulo $a$, to $a^2$ modulo $b$ and modulo $a+b$, and has no zero modulo $5$ because $-3$ is not a square modulo $5$; so it is prime to $5ab(a+b)$. With $c=a+b$, $M=c^5$ and $c^5/32\le H<c^5$, so $\Pi_{T'}H\ge(a^2+ab+b^2)c^5/32>M$ when $a^2+ab+b^2>32$, and $\Pi_{T'}^2H<c^4\cdot c^5\le M^2$. $\square$

**Reading.** Over $\mathbb F_p(t)$ the Frobenius orbit of one solution of a unit equation stays inside the unit equation, and the law fails. Over $\mathbb Z$ the orbit leaves the unit equation, and what it leaves by is a carry. The Witt jets of the abc manuscript are expansions in exactly these increments (`abc_main.tex`, lines 469 to 476; "First we remove the carries from Witt addition", lines 2062 to 2063). So a proof of any circuit law has to use an input that is false over $\mathbb F_p(t)$, and in the manuscripts that input is the Witt layer, not the comparison theorem: the matrix case of A.1 is a power mean combined with the product formula and holds verbatim over $\mathbb F_q[t]$ (`attacks/wave-20/ACTIVE_ERRATA.md`, line 158, item (i)).

### 1.6 Lemmas S and O: what sees a sign and what does not

**Lemma S (value distributions do not see the sign of a multiplicity)** `[theorem | unchecked | universal]`. Let $\gamma_1,\dots,\gamma_J$ be real numbers that are linearly independent over $\mathbb Q$, let $c_j\in\mathbb C$, $n\in\mathbb Z^J$, and
$$F_n(u)=\sum_{j=1}^Jn_j\cdot2\,\Re\big(c_je^{i\gamma_ju}\big).$$
For every choice of signs $\epsilon\in\{\pm1\}^J$ the functions $F_n$ and $F_{\epsilon n}$ have the same limiting distribution as $u$ is drawn uniformly from $[0,U]$ and $U\to\infty$. In particular all moments, the essential supremum and the essential infimum agree. If a constant term (ordinate $0$) is added, its sign changes the mean. The independence hypothesis cannot be dropped: for the two ordinates $\gamma,2\gamma$ and $c_j=1$ the third moment is $6n_1^2n_2$.

*Proof.* By Kronecker and Weyl the vector $(\gamma_ju)_j$ is equidistributed modulo $2\pi$, so the limiting distribution is that of $\sum_jn_j2\Re(c_je^{i\theta_j})$ with independent uniform phases, and replacing $n_j$ by $-n_j$ is the translation $\theta_j\mapsto\theta_j+\pi$, which preserves the measure. For the last claim, the mean of $\cos^2\theta\cos2\theta$ is $\frac14$. $\square$

Scope. The lemma is about one function, or about several functions whose multiplicities at an ordinate are all flipped together. It does not say that every functional of sizes is insensitive: Astra's two-shift Euler mass (its Section 1.4) detects poles, because it uses the side on which the half-plane of convergence lies. My frozen F6 was worded too broadly, and Section 4 records this.

**Lemma O (oriented and quantised criterion)** `[equivalence | unchecked | class]`. Let $F/K$ be a finite extension of number fields, $\rho\ne1$ a zero of $\zeta_K$ of order $m\ge1$, and $Q=\zeta_F/\zeta_K$. Then
$$\lim_{b\to0^+}\ b\cdot\Re\Big(-\frac{Q'}{Q}(\rho+b)\Big)=-\operatorname{ord}_\rho Q\ \in\ \{m,\ m-1,\ m-2,\ \dots\},$$
and $Q$ is holomorphic at $\rho$ if and only if this limit is at most $0$. For a simple zero ($m=1$) the only bad value is $1$, so holomorphy at $\rho$ is equivalent to the limit being at most $\frac12$, and also to $\zeta_F(\rho)=0$. If moreover all zeros of $\zeta_F$ and $\zeta_K$ in the critical strip lie on the line (the trusted Row 20 import), then for $\rho=\frac12+i\gamma$ the criterion reads
$$\lim_{b\to0^+}\ b\sum_{n\ge1}\frac{\Lambda_F(n)-\Lambda_K(n)}{n^{1/2+b}}\cos(\gamma\log n)\ \le\ \tfrac12,$$
where $\Lambda_F(n)$ is the sum of the von Mangoldt function of $F$ over ideals of norm $n$, and the series converges for $b>0$.

*Proof.* $\zeta_F$ is holomorphic at $\rho$, so $k=\operatorname{ord}_\rho Q\ge-m$, and $Q'/Q=k/(s-\rho)+g(s)$ with $g$ holomorphic near $\rho$; hence $b\,(Q'/Q)(\rho+b)\to k$. Under the hypothesis on the zeros the partial sums of $\Lambda_F(n)-\Lambda_K(n)$ are $O(x^{1/2}\log^2x)$ (the main terms cancel; the constant depends on the fields), so the Dirichlet series converges in $\Re s>\frac12$ and represents $-Q'/Q$ there. $\square$

**The two lemmas together.** A zero and a pole of the same function at the same ordinate produce prime sums of the same size and, by Lemma S, of the same value distribution. They differ in the phase of one Fourier-Bohr coefficient, equivalently in the sign of a radial limit, and by integrality the sign has to be known only up to a factor of two. In the case of Lemma O with $m=1$: the quotient has a pole at $\rho$ exactly when the weighted prime sum of $F$ does not resonate at $\gamma$ at all, although the prime sum of $K$ diverges like $-1/b$. For $K=\mathbb Q$ and a quintic field $F=K_5$ the weight of an unramified prime $p$ is the number of roots of the quintic modulo $p$.

### 1.7 Controls re-derived `[theorem | unchecked | finite_test]`

- **$A_5$.** From the 59 subgroups and their linear characters the verifier recomputes 17 distinct monomial characters. Every permutation character contains $\chi_3$ and $\chi_{3'}$ equally often, so $\theta=\chi_3-\chi_{3'}$ is orthogonal to all Dedekind data of intermediate fields, while some monomial characters separate the two. In the box $[-4,4]^5$ the signed order vectors that are nonnegative on every monomial character have least total order $3$, attained only by $(1,1,1,-1,0)$ in degree order $(1,3,3',4,5)$; with $n_1=0$ the least total order is $4$, attained only by $(0,\pm1,\mp1,1,0)$. This agrees with wiki blocks B122 (lines 825 to 827) and B83 (lines 555 to 559) and is not new.
- **Scale.** Matrix rank is multiplicative under Kronecker products, tensor rank is not: the product of the three rank-two tensors $\langle2,1,1\rangle$, $\langle1,2,1\rangle$, $\langle1,1,2\rangle$ is $\langle2,2,2\rangle$, of rank at most $7<8$ (Strassen). A multiplicative functional on tensors is therefore an asymptotic object, and this is where the finite-level price leaves the comparison.
- **Function fields.** $(t+1)^3-t^3-3t(t+1)-1=0$ has largest degree $3$ and radical $t(t+1)$, which is equality in the four-term bound $\max\deg\le3(\deg\mathrm{rad}-1)$ (Section 2.2).
- **Soft maximum.** $\lambda\log(e^{u/\lambda}+e^{w/\lambda})-\frac{u+w}2-\lambda\log2=\lambda\log\cosh\frac{u-w}{2\lambda}$ (used in Section 3.5).
- **Orbit witness.** In the quaternion algebra with $i^2=-1$, $j^2=3$, $k=ij$, let $\mu=3i+j$ (so $\mu^2=-6$) and $x^\dagger=\mu^{-1}\bar x\mu$. The lattice $\mathbb Z+\mathbb Zi+\mathbb Zj+\mathbb Z\frac{1+i+j+k}2$ is an order of reduced discriminant $6$, stable under $\dagger$. The unit $u=2+j$ has $u^\dagger=2+3i+2j$ and $uu^\dagger=10+6i+6j-3k$, of reduced norm $1$ and reduced trace $20$. So for a point $P$ whose height form sits at the centre of the Klein disc of wiki block B666 (line 3332), $\hat h((2\pm j)P)=10\,\hat h(P)$, while the regulator of $\mathcal O P$ does not change. Along $u^kP$ the heights are $10,145,2026,28225,\dots$, and among the 368 units in the box examined only $\pm1$ fix the centre. This is an instance of B666 ($R/h^4=36/\cosh^4d$ with $\cosh d=10$), not a new result.

### 1.8 EXACT-COMPUTED `[theorem | unchecked | finite_test]`

Verifier `attacks/checks/fable52_bedrock_w20_dream_v2_atg_core_check.py`, standard library only, deterministic, about one second, exit code $0$. A mutation counts as killed only if the mutated claim fails on at least one sample on which the true claim passes.

| Section | Content | Checks | Mutations killed / planted |
|---|---|---:|---:|
| A | Literal `leftHandSide` for $K=\mathbb Q$ against Lemma L1 on 420 random points in ranks 2 to 5; `hle` equivalence for $n=0,1,3$; one brute force over all 64 frame triples | 1685 | 4/4 |
| B | Lemma L2 on 70 binomial points in ranks 2 to 6; 102 small normals; `singleBound` exponents | 430 | 4/4 |
| C | Lemma L3 on 10 diagonal points | 42 | 1/1 |
| D | Lemma S: moments 1 to 6 under all sign patterns; dependent ordinates | 34 | 2/2 |
| E | $A_5$: classes, character table, subgroups, monomial cone, first signed patterns | 1048 | 3/3 |
| F | Kronecker ranks; Strassen's seven products | 45 | 1/1 |
| G | Four-term identity and its integer family | 15 | 1/1 |
| H | Census of Section 2.1 | 2 | 0/0 |
| I | Soft-maximum identity and its two limits | 17 | 1/1 |
| J | Proposition J: exact exponent comparisons | 19 | 3/3 |
| K | Lemma L4: additive Frobenius for $p=2,3,5$; carries on 40 coprime pairs | 379 | 3/3 |
| L | Orbit witness: quaternion order, involution, the unit $2+j$, 368 units | 193 | 3/3 |
| Total | | 3909 | 26/26 |

Limits. The finite checks support the algebra of Lemmas L1 to L4 on samples; the proofs are the paper arguments above. No check touches an analytic statement about zeros, the comparison theorem, or any manuscript proof.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.1 A census of the four-term equation in $\{2,3\}$-units `[theorem | unchecked | finite_test]`

NUMERIC, inside a box. Among integers of the form $\pm2^i3^j$ of absolute value at most $10^9$, the equation $x_1+x_2+x_3+x_4=0$ has exactly 62 primitive solutions without vanishing subsum, up to permutation and a common sign. The largest height is $729$, at $1+216+512=729$, that is $1+6^3+8^3=9^3$; its quality $\log729/\log6$ is $3.68$. Scratch reruns with the box $10^{12}$ and an independent triple-loop enumeration in the box $3000$ gave the same count and the same maximum. This is evidence about one set $T$, not a proof of completeness. The extremal solution is the member $t=8$ of the family of Section 2.2, where $t$ and $t+1$ are both $\{2,3\}$-units. Promotion gate: an explicit height bound for the four-term equation in $\{2,3\}$-units (available in principle by linear forms in logarithms, from memory), which would reduce completeness to a finite search.

### 2.2 The function-field calibration of the four-term law `[theorem | unchecked | class]`

PARTIAL: the general bound is quoted from memory, the equality case and the integer family are computed. Over a rational function field of characteristic zero, a relation $u_1+\dots+u_N=0$ without vanishing proper subsum among $S$-units satisfies $\max\deg u_i\le\frac{(N-1)(N-2)}2(\#S-2)$ (Brownawell and Masser, from memory). For $N=4$ the constant is $3$, and
$$(t+1)^3-t^3-3t(t+1)-1=0$$
is an equality case: $S=\{0,-1,\infty\}$, largest degree $3$. The normals of height zero there are the vanishing subsums, that is the relations with constant coefficients. Specialising $t=2^k$ gives integer points $((t+1)^3,-t^3,-3t(t+1))$ of the rank-three circuit frame with fourth value $1$. They are $T$-unit points for $T$ the primes of $6t(t+1)$, they satisfy `hle` at $n=0$, and for $t>3e^{1024}$ they lie on no plane of height at most $1024$ (a nonzero normal $y$ gives a nonzero polynomial $y_1(t+1)^3-y_2t^3-3y_3t(t+1)$ whose integer roots are bounded by $3\lVert y\rVert_\infty$). Their height is at least $3\log(t+1)/\log(6(t+1))$ times the logarithm of their radical, which is $2.96$ at $k=200$ and tends to $3$. So a multiplier below $3$ is impossible in any four-term law that excludes only planes, which matches the exponent $2N-5$ of Browkin and Brzezinski (from memory). The printed $B_{3,0}=2^{2^{567}}$ is far above $3$; the point of the calibration is the shape, not the size. Promotion gate: a source check of the function-field bound for four terms.

### 2.3 The prime-sum form of Lemma O `[equivalence | unchecked | class]`

CONDITIONAL on the Row 20 import, which is what makes the Dirichlet series converge to the right of the critical line. The first display of Lemma O is unconditional. Neither form is a step towards Gate C; they restate the target. Promotion gate: a second reading of the convergence claim in the proof of Lemma O.

### 2.4 Heights on a compact family `[implication | unchecked | class]`

CONDITIONAL, SKETCH. For an abelian scheme $\pi:A\to C$ over a smooth projective curve, with a symmetric theta divisor $\Theta$ that is even and a section $\sigma$ not contained in $\Theta$,
$$\hat h_\Theta(\sigma)=\sigma\cdot\Theta-\tfrac12\deg\lambda,$$
where $\lambda$ is the determinant of the Hodge bundle. Sketch: $\pi_*\mathcal O(\Theta)=\mathcal O_C$, so the rigidified bundle has $\pi_*=e^*\mathcal O(\Theta)^{-1}$, and the key formula of Moret-Bailly (from memory) gives $\deg e^*\mathcal O(\Theta)=\frac12\deg\lambda$, the degree of the zero divisor of the theta-null. My first version of this line had the opposite sign (Section 4). The arithmetic version, with archimedean terms, is Section 2.2 of my first dream report (`attacks/wave-20/fable52_bedrock_w20_dream_seat_41file_breakthroughs.md`, lines 149 to 159); it is not new here and its additive constant is still unverified. The identity needs an abelian scheme, that is good reduction at every point of the base, possibly after a finite base change; a nonconstant family of elliptic curves always has singular fibres, so no elliptic example can test it. Promotion gate: a source check of the key formula and of the normalisation of the canonical height on an abelian scheme.

### 2.5 Statements quoted from memory `[theorem | unchecked | class]`

None of the following was checked against a source in this seat; each is used only as orientation. Evertse's theorem on sums of $S$-units (finiteness under a product inequality with exponent $1-\epsilon$, outside vanishing subsums) and the finiteness theorem of van der Poorten and Schlickewei; Brownawell and Masser on vanishing sums in function fields; Browkin and Brzezinski on the exponent $2N-5$; Vojta's more general abc conjecture (exponent $1+\epsilon$ outside a proper closed subset); effective solution of the four-term unit equation for at most three places (Vojta's thesis, extended by Levin); Stark and Foote and Wales on holomorphy of Artin $L$-functions where the zeta function of the Galois closure has a zero of order at most two; modularity of odd icosahedral representations and the functorial lifts that give all characters of $A_5$ in the odd case; Buium's uniform bounds for unramified torsion by $p$-jets; Strassen's duality for the asymptotic spectrum; Silverman's lower bound for elliptic curves with integral $j$-invariant, David's lower bound under a condition on the period matrix, and the lower bound of Hindry and Silverman under a bound for the Szpiro ratio. Promotion gate: a source check of each item before it is used as a premise.

## 3. HUNCHES & UNEXPLORED BRIDGES

Nothing in this section is proved. Every item says what would refute it.

### 3.1 A dictionary for Sections 9 and 15 `[conjecture | unchecked | class]`

| Notion in the manuscripts | Reading in arithmetic geometry | Where |
|---|---|---|
| spectral point: a restriction-monotone homomorphism from the semiring of tensors to $\mathbb R_{\ge0}$ | a place of the semiring; the comparison lemma ($X\preceq_{\rm M}Y$ if and only if every modular spectral point says so) is a Positivstellensatz | `atg_main.tex` Section 3 and line 1057 |
| modular preorder: $X^{n}=P_n+G_n+L_n$ with $P_n$ a restriction of at most $2^{\epsilon n}$ copies of $Y^n$, $G_n\in2^{cn}\mathbb Z$, $\lvert L_n\rvert\le2^{-cn}$ | approximation in an adelic neighbourhood at the places $2$ and $\infty$, after passing to large powers | line 938 |
| two-error rank bound | the product formula for one minor, that is the slope inequality for a determinant line | line 457 |
| spectral $k$-flat with its Euclidean geometry | a $k$-parameter family of places on which values are support functions; an apartment | lines 699 to 819 |
| flat theorem | a zero estimate: enough independent places exist to separate the identity from every compression | Theorem `modular:thm:flat` |
| acceleration theorem and controller | a hierarchy argument: a missing flat would compress everything, the compressor included | Sections 9 and 15 |
| trace verification | the tableau that makes "is the output of a program" a local condition | Sections 10 to 14 |
| comparison A.1 | a slope inequality $\sum_vn_v(\mathbb E\,P_v(T)-H(T))\ge0$ for objects that have no determinant | `adc_main.tex`, line 386 |
| menu inequality | a height inequality with a free choice at every place, the quantifier structure of `fI` and `fF` in Row 18 | `abc_main.tex`, line 3661 |
| Witt jets | the substitute for $d/dt$: expansions in increments modulo $p^s$, with carries (Lemma L4) | `abc_main.tex`, lines 469 to 476 |
| simulation primes | congruence approximations that stand in for a list of violations at separated heights | `vojta_main.tex`, lines 593 to 617 |

The left column is the source, the middle column is my reading.

**Why one engine serves abc, Vojta and ERH.** In each of the three a violation is a saving against the product formula by a fixed proportion, realised on matrices with the minimum taken place by place. A.1 forbids such a saving for tensors, the menu inequality permits the choice at each place, the Witt jets tie the alternatives together at one prime, and the simulation supplies the instances that a single violation lacks (`abc_main.tex`, Theorem "Finite obstruction", line 769, has the list of separated heights as a hypothesis). In the ERH text the saving is a set of intervals on "which the sum of $(\log p)/p$ exceeds $\log q$" (`erh_main.tex`, line 322), and the multiplicity comes from Frobenius at an auxiliary prime. The conclusion is always a one-sided inequality between sizes that holds from some height on. Statements of this kind are closed under the three operations of Section 3.2, and that is why the engine reaches them and stops where the walls of the archive begin. I read no manuscript on Schanuel or Zilber-Pink and make no claim about them.

Test. The dictionary is refuted if some step of Part III uses a property of the functional other than monotonicity, multiplicativity, the sum rule, the normalisation on diagonals and stability under the two-error preorder. I read Sections 9 and 15 and the statements of Sections 10 to 14, not every proof.

### 3.2 Candidate C1: three data that the diagonal argument never holds `[conjecture | unchecked | universal]`

**Definition.** Call a statement about integral objects *spectral* if it is preserved by three operations.

- (S) *Scale.* Raising its threshold. The modular preorder is defined through large powers and allows $2^{\epsilon n}$ copies, so nothing at a finite level is recorded.
- (O) *Orientation.* Replacing a multiplicity vector $n$ by $\epsilon n$ at ordinates that are independent over $\mathbb Q$ (Lemma S). A semiring has no differences, and a monotone functional compares sizes; "this virtual object is effective" cannot be expressed.
- (M) *Marking.* Replacing an object by an isomorphic one, in particular moving a point by a unit of its endomorphism order, or replacing a set of objects with equal invariants by one of them. The functionals are class functions.

**Principle C1.** (a) Whatever the manuscripts derive from the comparison alone is spectral. The proof forces this: the functional exists by contradiction and compactness, and is known only on diagonals. (b) Each wall of the archive fails to be spectral in one way: Rows 02 and 18 print a threshold, Rows 04 and 10 assert a sign, and Row 25 on $X^6$ asks for a bound at one representative of an infinite orbit. (c) So each wall needs one datum that is not of comparison type, a **scale**, an **orientation** or a **marking**, and no refinement of the comparison produces it.

In the language of the brief: the conclusions of the engine are invariant under raising thresholds, under the sign group at independent ordinates, and under unit groups, and each wall statement breaks one of these invariances. The diagonal argument does not destroy a symmetry that an earlier step had. It never holds the three data, because its output is a point of an asymptotic spectrum.

**What is known about each datum.**

- *Scale.* It is priced, not absent. The abc text reaches an explicit threshold through a separate simulation, and the comparator shows three nested exponentials; the rows ask for one fewer (Proposition J). On circuit frames the wanted threshold is linear in the price $\sum_{p\in T}\log p$ (Lemma L1).
- *Orientation.* Invisible to value distributions (Lemma S); one radial limit with a factor of two to spare suffices (Lemma O). The first pattern that needs it is $(1,1,1,-1,0)$ (B122).
- *Marking.* On $X^6$ the datum is the point of the Klein disc that B666 attaches to $P$, and the reduction to the orbit minimum is done there: $9m^4\le R\le36m^4$. So on $X^6$ the marking is already paid for. What remains is the comparison of $m(P)$ with the height of the fibre, a scale statement in the direction of the base; Carbon's seat 1 notes that the regime in which $m(P)$ is small against the height of the fibre lies outside the fixed-spread regime of H.1 (I did not check its line reference). I therefore do not claim that the three data are independent on Row 25. For Rows 09 and 19 I have no lemma; I file them under marking only because they count objects with equal invariants.

**Stress test of the two earlier formulations.**

- *Carbon's law* (`attacks/coach_reviews/review_04_carbon_20261213.md`, lines 38 to 39) says that closure occurs if and only if a multiplicative or Hodge-bilinear positivity functional separates the primitive cone from its dual null-cone. Against Lemma S: at independent ordinates every functional of the size of an explicit-formula sum, multiplicative or not, takes the same value on $n$ and on $\epsilon n$; what sees a sign is a phase reference. Carbon's own Theorem 2B agrees, since Euler multiplicativity removes $\theta$ and passes other signed patterns. Against Lemma L4: an inequality valid over every global field cannot imply the circuit law, which fails over $\mathbb F_p(t)$. Against Proposition J: a slope inequality is homogeneous and cannot see a missing exponential. Verdict: the law survives as a correct list of the dual witnesses, and fails as a criterion.
- *My Cycle 2 sentence* (a signed integral object is effective at the printed price, uniformly in rank; `attacks/wave-20/fable52_bedrock_w20_4h_cycle2_reassessment_and_ee_metareview.md`, line 29) bundles the three data. Uniformity in rank is not where Row 18 is stuck: the printed normal is uniform and available (B06, B603). The sentence does not name the marking. C1 replaces it.

**Lethal tests.**

- (S) A derivation that uses the two comparator statements only as they stand and bounds a triple inside the window of Proposition J. The proposition shows that the two statements are silent there. A route through another Tier-1 statement that reaches the level of Row 02 without a new finite-level input refutes (a).
- (O) The witness $\theta=\chi_3-\chi_{3'}$. A criterion for Rows 04 and 10 that is a statistic of sizes gives the same verdict on $\theta$ and on $-\theta$ at independent ordinates. A proof of holomorphy for the pattern $(1,1,1,-1,0)$ that uses no radial or phase reference refutes (b).
- (M) The witness $2\pm j$. Any formula that expresses a unit-invariant quantity (the regulator, the height of the fibre) through $\hat h(P)$ at one point fails on the pair $P$, $(2+j)P$ at the centre, where the height changes by the factor $10$ and the invariants do not (Section 1.7). One such formula on record, $R=36h(P)^4$, was refuted by the same phenomenon (row `a4u1-QM` of `attacks/wave-20/astra63_w20_common_theory_of_integers_unification.md`, line 825). C1 is refuted on this wall if a uniform bound for $m(P)$ comes out of H.1 inside its fixed-spread regime.

### 3.3 Candidate C2: the circuit functional and an arithmetic Brownawell-Masser law `[conjecture | unchecked | universal]`

**Object.** For a primitive point $x$ of the circuit frame of rank $r$ with nonzero values and a finite set $T$ of primes put
$$\delta_{T,n}(x)=(n+1)\log\Pi_{T'}(x)+\log H(x)-(n+1)\log M(x),\qquad\kappa_T(x)=\frac{\log H(x)}{1+\sum_{p\in T}\log p}.$$
By Lemma L1 the hypothesis `hle` is $\delta_{T,n}(x)\le0$, and Row 18 on circuit frames says that $\delta_{T,n}(x)\le0$ and $\kappa_T(x)>B_{r,n}$ force a normal of height at most $4^r(r+1)^2$. Both quantities are defined without reference to the archive.

**Law (P-C2).** For $T$-unit points without vanishing subsum, $\kappa_T(x)\le C(r)$ with $C(r)$ depending on $r$ only. This is the polynomial form of the conjecture of Browkin and Brzezinski (from memory). For $r=3$ necessarily $C(3)\ge3$ (Section 2.2). Over function fields of characteristic zero the corresponding statement is a theorem with constant $3$ for four terms, and the exceptional relations have constant coefficients.

**Bridge, expected and not written out.** Row 18 for all frames in ranks up to $r$ should imply P-C2 with an explicit $C(r)$, by the classical induction that derives the unit-equation theorem from the subspace theorem: a unit point on a small plane that is not a subsum plane is a point of a frame of rank $r-1$ with $r+1$ forms of bounded height. A vanishing subsum makes the reduced frame degenerate, and then `hle` fails; for $(2^k,-2^k,3^j)$ the reduced left side is exactly $H^{-2}$. I checked this on the diagonal family only.

**Lethal tests.**

- *Constant fields.* Over $\mathbb F_p(t)$ the law is false (Lemma L4). A proof that works over every global field is wrong, and a correct proof must break on $(t^{p^k},1)$.
- *Integers.* One $T$-unit point without vanishing subsum and with $\kappa_T(x)>B_{r,0}$ refutes P-C2 at the printed size; if it lies on no plane of height at most $4^r(r+1)^2$ it refutes Row 18. In the census of Section 2.1 the largest value of $\kappa_T$ is $\log729/(1+\log6)=2.36$.
- *The split witness $x=(a,b,ab)$ with $a,b$ coprime.* For $T$ the primes of $ab$ one has $\Pi_{T'}=a+b+ab=M$, the left side is exactly $H^{-3}$, `hle` fails for every $n$, and Row 18 is silent. When $T$ also contains the primes of $a+b+ab$ the point is a unit point without vanishing subsum, and the law predicts $\log(ab)\le C(3)\,(1+\log\mathrm{rad}(ab(a+b+ab)))$. A proposed proof of a circuit statement has to reproduce both computations.

### 3.4 One Frobenius, three jobs `[conjecture | unchecked | class]`

An earlier deliberation of mine records that in the solved world of function fields several engines act on one object (`attacks/wave-20/fable_w20_strategic_deliberation.md`, line 150), and asks for the representation ring in place of the semiring of tensor powers (line 214). The present reading sharpens it to one operator.

| Job of Frobenius or of $d/dt$ over $\mathbb F_q(t)$ | Consequence there | Wall over $\mathbb Z$ | Substitute in the manuscripts | Still missing |
|---|---|---|---|---|
| additive, with the constants as kernel | Wronskians; exceptional relations have constant coefficients; thresholds linear in the number of places | scale (Rows 02, 18) | Witt jets and simulation primes | the threshold at the printed size |
| acts on cohomology | $L$-functions are characteristic polynomials, so orders are nonnegative | orientation (Rows 04, 10) | a Stepanov-type count with Frobenius at an auxiliary prime ("Over $\mathbb Z$ these two uses of Frobenius involve different primes", `erh_main.tex`, line 431) | an honest module; the text states that poles are not excluded |
| varies in moduli (Kodaira-Spencer) | the height of a section is an intersection number against the degree of the Hodge bundle (Section 2.4) | marking and base scale (Row 25) | H.1 in its fixed-spread regime | a bound linear in the height of the fibre |

Over $\mathbb Z$ the operator $\delta_p(x)=(x-x^p)/p$ satisfies $\delta_p(x+y)=\delta_p(x)+\delta_p(y)-C_p(x,y)$, so the carry of Lemma L4 is exactly its defect of additivity (classical; Buium, from memory). There is no field of constants, and the normals of Row 18 take the place that constant coefficients have over function fields. Expected consequence: an arithmetic Wronskian argument for $U_r$ cannot be linear algebra over a kernel; it has to be an estimate for carries that is uniform in $p$. Earlier comparisons of Frobenius-lift structures are in the wiki (`wiki/pages/10-verified-building-blocks.md`, line 1402).

Test. If the comparison A.1 alone, without the Witt layer, proved any case of $U_2$, the proof would transfer to $\mathbb F_q[t]$, where the statement is false. So the hunch that characteristic zero enters the manuscripts only through the Witt layer can be checked against their proofs line by line. I did this only for the passages cited in Section 1.

### 3.5 A thermal family of heights, kept as a toy `[conjecture | unchecked | class]`

For $x\in K^\times$ and $\lambda>0$ put $h_\lambda(x)=\sum_vn_v\,\lambda\log\cosh\frac{\log\lvert x\rvert_v}{2\lambda}$. By the soft-maximum identity of Section 1.7 this is the defect of the direct-sum rule on the diagonal matrix with entries $a,b$, $x=a/b$. As $\lambda\to0$ it tends to the Weil height $\frac12\sum_vn_v\lvert\log\lvert x\rvert_v\rvert$; as $\lambda\to\infty$ it is $\frac1{8\lambda}\sum_vn_v\log^2\lvert x\rvert_v$, a positive definite quadratic form on $T$-units. The family exists over every global field, so it carries nothing special to $\mathbb Z$ (Section 4, item 10). I keep it for one reason: at the quadratic end "small normal" and "short vector" are the same notion.

### 3.6 Tower height as the number of simulation layers `[conjecture | unchecked | class]`

The comparator defines `wittLength`, `digitCount`, `heightThreshold` and `cutoff`, each an exponential of a power of the one before. Reading, unverified: slots for the jets, digits for the congruence approximations that imitate the other triples, and the height of the triple. If this is right, the rows ask for a proof with one layer fewer, and the layer to remove is the digit layer, which exists only because a single violation has to imitate a list. Test: the list version of the argument (`abc_main.tex`, line 769, where separated heights are a hypothesis) should need no digit layer; its constants can be read off and compared with the level of Row 02. I did not do this. Limit already on record: Astra's seat 2 shows that optimising the parameters of the retained exclusion cannot remove a layer.

### 3.7 The common theory, as far as this seat can state it `[conjecture | unchecked | universal]`

The 41 statements ask for an exact arithmetic of sizes on $\mathrm{Spec}\,\mathbb Z$: a finite-level comparison at linear price, signed orders, and reduced representatives. The manuscripts supply its dual, an asymptotic spectrum. Function fields supply the exact theory through one additive Frobenius. Over $\mathbb Z$ the obstruction to exactness is the carry, and the three theorems of Section 6 are the least instances in which exactness is used, one for each datum. This is a programme, not a theorem, and each lethal test above refutes a part of it.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**My own claims that did not survive the seat.**

1. `[counterexample | unchecked | class]` *"Small normals are what the diagonal argument destroys"* (my frozen F2 and F3, and the wording of the first mission question). Wrong as a diagnosis. Normals of the printed size come from the canonical filtration (B06) and from the descent under effective truncated Vojta (B603). What Row 18 lacks is the entrance threshold at the printed size. Carbon's seat 1 locates a growth of the normal inside the one-point congruence simulation of the Vojta text; I did not check its two line references, and in any case that is a property of one route, not of the row.
2. *F4 and the rank-three case of Lemma L2 are not first.* Astra's seat 2 has the same consequence with another point (its Section 1.3). My point $((a+b)^3,-a^3,-b^3)$ gives the exponent $B/3$ with the radical of $3ab(a+b)$ and a guard; no priority is claimed.
3. *Sign error.* My first version of the identity in Section 2.4 had $\deg e^*\mathcal O(\Theta)=-\frac12\deg\lambda$. The correct sign is positive; a torsion section meets the theta divisor $\frac12\deg\lambda$ times.
4. `[counterexample | unchecked | class]` *A Mason inequality through Fermat quotients.* With $\delta_p(x)=(x-x^p)/p$ the analogue of the Wronskian is $a\,\delta_p(b)-b\,\delta_p(a)=ab(a^{p-1}-b^{p-1})/p$. It is divisible by $ab(a+b)$ for odd $p$ prime to $ab(a+b)$, as wanted, but its size is about $\max(a,b)^{p+1}/p$ where the function-field Wronskian saves a degree. The resulting inequality is trivial for every $p$.
5. *F6 was worded too broadly.* Not every functional of sizes is insensitive to signs; Astra's two-shift Euler mass is not. Lemma S is stated with its scope.
6. *"The modulus is lost"* (F2). Too strong: the abc text has an explicit threshold. What is missing is the modulus at the printed size (Proposition J).
7. *The first signed pattern for $A_5$.* I expected $(0,1,-1,1,0)$ at total order four (F9). The first is $(1,1,1,-1,0)$ at total order three, as B122 already states.
8. *W1 is not a new target.* It is a hunch of my Cycle 2 report (line 334 there). New here are its identification with the unit case of Row 18 in rank three, the lower bound $3$ for its multiplier and the census.
9. *The gap between the comparator and Row 02* was on record (`attacks/wave-20/ACTIVE_ERRATA.md`, line 158, item (v)). Proposition J adds the position of Row 18.
10. *Flags raised by the two archaeology audits of my early reasoning* (`attacks/wave-20/ACTIVE_ERRATA.md`, lines 177 and 178). They found (a) a restriction of $\chi_{3'}$ to the cyclic group of order five written with degree two, and an argument built on it; (b) a conflation of split and nonsplit frames at $x=(a,b,ab)$; (c) a claim about the cold and hot limits of the matrix comparison that cannot separate $\mathbb Z$ from $\mathbb F_q[t]$. I accept all three. None enters this report: Section E of the verifier is a brute-force computation, Lemma L1 is exact, and the thermal family of Section 3.5 is stated to exist over every global field.

**Claims of others that this report qualifies or refutes.**

11. `[counterexample | unchecked | universal]` *"The first nonsplit circuit can be approached without abc"* (the premise behind item (a) of `attacks/wave-20/FIVE_BIN_FRONTIER.md`, line 63, which my Cycle 2 report left open for nonsplit circuits). Refuted in every rank by Lemma L2: a proof of Row 18 on any circuit frame proves a polynomial abc inequality.
12. *"Nonsplit $X,Y,Z,X+Y+Z$ gives a left side above $H^{-3}$ (no abc barrier)"* (`attacks/wave-20/carbon_w20_ultraa_hindsight_archaeology_persistent_dreamers.md`, line 25). True for the point $(a,b,ab)$ with $T$ the primes of $ab$, where by Lemma L1 the minimum is exactly $H^{-3}$ and `hle` fails for every $n$. False as a statement about the frame: with the primes of $a+b+ab$ added to $T$ the same point has left side at most $H^{-4}$, and binomial points carry an abc inequality with the original radical.
13. `[counterexample | unchecked | universal]` *"The circuit law is a statement about global fields."* False over $\mathbb F_p(t)$ (Lemma L4).
14. *Value-distribution routes to Rows 04 and 10.* Closed at independent ordinates by Lemma S. This is a negative result about a class of methods, not about the rows.

No landed theorem, wiki block or Lean statement is refuted by this report.

## 5. DO-NOT-REDO & KILL CRITERIA

**Do not redo.**

- Do not look for a circuit frame of Row 18 without abc content. There is none (Lemma L2).
- Do not optimise the comparator's parameters to reach the level of Row 02 or of Row 18. The two statements are silent for $\ln c$ below $2^{2^{3\cdot2^{6400050}}}$ (Proposition J; Astra's seat 2 for the inside view).
- Do not re-derive the monomial cone of $A_5$ or the regulator comparison on $X^6$. B122 and B666 stand, and the verifier replays the first and one instance of the second.
- Do not test sign criteria on moments, suprema or counts of explicit-formula sums at independent ordinates (Lemma S).
- Do not use the thermal family of Section 3.5 as evidence about $\mathbb Z$.
- Do not quote the results in Section 2.5 as checked. They are recollections.

**Kill criteria for future proposals.**

- *Row 18 on a circuit frame.* Reject a proof that does not break on the Frobenius family $(t^{p^k},1)$ over $\mathbb F_p(t)$, or that does not yield the inequality of Lemma L2 on binomial points, or that does not produce the normal $(1,1,0)$ on $(2^k,-2^k,3^j)$.
- *Rows 04 and 10.* Reject an argument that gives the same verdict on $(1,1,1,-1,0)$ and $(1,1,1,1,0)$, or on $\theta$ and $-\theta$. Ask where its phase reference is.
- *Row 25 on $X^6$.* Reject a formula that expresses a unit-invariant quantity through $\hat h(P)$ at one point; test it on $P$ and $(2+j)P$ at the centre. Reject a proof whose lower bound comes from places of multiplicative reduction: the fibres have none (Section 6.3).
- *Common-theory proposals.* Ask which of the three data of Section 3.2 the proposal supplies and by which input that is false over $\mathbb F_p(t)$.

**Kill criteria for this report.**

- Lemma L1 dies if one frame choice on one point gives a smaller left side than the closed form. The verifier compares all choices on 420 points and found none.
- Lemma L2 dies if a binomial point with $\max(a,b)$ above the guard has a normal of height at most $4^r(r+1)^2$.
- Proposition J dies if `tower 3 (12n+90)` or `singleBound` are read wrongly; the reading is in Section 1.2 and the exponents are recomputed in Section J of the verifier.
- Lemma S dies on a single sign pattern with a different moment at independent ordinates. It does not cover dependent ordinates, and zeros of $L$-functions are not known to be independent.
- Lemma O is elementary. Its use dies if it is taken for progress on the rows: it restates the target.
- C1 dies by any of the three lethal tests of Section 3.2, and C2 by those of Section 3.3.

## 6. The three smallest standalone theorems `[conjecture | unchecked | universal]`

One per wall. Each is a statement, not a method. Each is implied by the archive row named with it, and none is proved here.

### 6.1 W1, heights: the four-term unit theorem with a threshold linear in the radical

**Statement.** There are absolute constants $C$ and $N$ with the following property. Let $T$ be a finite set of primes and $x_1,x_2,x_3,x_4$ nonzero integers, all of whose prime factors lie in $T$, with $\gcd(x_1,x_2,x_3)=1$ and $x_1+x_2+x_3=x_4$. If
$$\log\max(\lvert x_1\rvert,\lvert x_2\rvert,\lvert x_3\rvert)>C\,\Big(1+\sum_{p\in T}\log p\Big),$$
then $y_1x_1+y_2x_2+y_3x_3=0$ for some nonzero $y\in\mathbb Z^3$ with $\max_i\lvert y_i\rvert\le N$.

- *Source row.* Row 18 at $(r,R,n,K)=(3,4,0,\mathbb Q)$ gives it with $C=2^{2^{567}}$ and $N=e^{1024}$, because unit points satisfy `hle` (Lemma L1).
- *Why it is the smallest.* Rank two has no normals and its content is block B97. Rank three is the first rank in which the threshold and the normal both act, and it is the connected test of the ledger.
- *What it contains.* The inequality $a+b\le\sqrt3\,(e\,\mathrm{rad}(ab(a+b)))^{C/2}$ for coprime $a,b$ with $\max(a,b)>2N$ (Lemma L2). And, together with linear forms in logarithms for three-term equations with coefficients up to $N$, an effective solution of the four-term unit equation for every $T$: a point on a small plane satisfies a three-term equation with bounded coefficients. From memory that problem is open as soon as $T$ has three primes.
- *Calibration.* $C\ge3$ is necessary (Section 2.2). For $T=\{2,3\}$ the largest height in the census is $729$ (Section 2.1).
- *First open case, as far as I know.* An explicit height bound for the solutions without vanishing subsum when $T=\{2,3,5\}$, with any constants.
- *Lethal test.* The statement is false over $\mathbb F_p(t)$ (Lemma L4), so a proof must use characteristic zero. One unit point above the threshold on no plane with $\max\lvert y_i\rvert\le N$ refutes it, and refutes Row 18 for the printed constants.
- *Sibling in the archive.* Row 21 bounds four-term equations in $N$-th powers off lines, with a bound of the same shape.

### 6.2 W2, signs: simple zeros of $\zeta$ in a totally real $A_5$ quintic field

**Statement.** Let $K_5$ be a totally real quintic field whose Galois closure has group $A_5$. Then every simple zero of $\zeta$ is a zero of $\zeta_{K_5}$.

- *Equivalent forms.* $\zeta_{K_5}/\zeta=L(s,\chi_4)$ has no pole at a simple zero of $\zeta$. By Lemma O this is $\lim_{b\to0^+}b\,\Re\big(-\frac{L'}{L}(\rho+b,\chi_4)\big)\le\frac12$ at each simple zero $\rho$ of $\zeta$. Under the Row 20 import it is a bound for a prime sum in which an unramified prime $p$ has weight $(r_p-1)\log p$, where $r_p$ is the number of roots of the quintic modulo $p$.
- *Source rows.* Rows 04 and 10: it is the Dedekind statement for $K_5/\mathbb Q$ at simple zeros.
- *Why it is the smallest.* Five is the least degree in which the divisibility of $\zeta_K$ by $\zeta$ is open; below it the Galois closure is solvable (from memory: Uchida, van der Waall). For $A_5$ quintic fields that are not totally real every character of the closure is automorphic (from memory). The violating pattern $(1,1,1,-1,0)$ has the least total order, three, in the monomial cone (B122); inside the box of Section 1.7 no pattern of total order at most two carries a pole. The statement concerns one pole of one function at one point.
- *Companion W2′.* Exclude the pattern $(0,1,-1,1,0)$. Here no Dedekind zeta function of an intermediate field sees the pole (Section 1.7), so W2′ needs a second phase reference and W2 does not.
- *Lethal test.* The witness $\theta$ and Lemma S: a method that gives the same verdict on $(1,1,1,-1,0)$ and $(1,1,1,1,0)$ proves nothing. A totally real $A_5$ quintic field with a simple zero of $\zeta$ at which $\zeta_{K_5}$ does not vanish refutes W2 and Row 10.

### 6.3 W3, uniformity: a height gap at the orbit minimum on $X^6$

**Statement.** For every $d\ge1$ there is $c(d)>0$ with the following property. Let $F$ be a number field of degree at most $d$ and $A$ a geometrically simple abelian surface over $F$ with an action, defined over $F$, of the maximal order $\mathcal O$ of the quaternion algebra of discriminant $6$, and with the principal polarisation of B666. Then for every nontorsion $P\in A(F)$,
$$m(P)=\min_{u\in\mathcal O^\times}\hat h(uP)\ \ge\ c(d)\,\max\big(1,h_{\rm Fal}(A)\big).$$

- *Source row.* Row 25. In the archive's normalisation this is the clause isolated in `attacks/wave-20/FIVE_BIN_FRONTIER.md`, line 66.
- *Why it is the smallest.* (1) By B666 the regulator clause and the single-point clause are one statement, $9m^4\le R\le36m^4$, so one number has to be bounded. (2) The base is compact, so the fibres have no place of multiplicative reduction, and the local terms that carry the known proofs for elliptic curves (from memory: Hindry and Silverman) vanish identically; whatever proves W3 is a mechanism that the cuspidal families do not test. (3) The function-field form is explicit: for nontorsion sections of a nonconstant family, $\sigma\cdot\Theta\ge(\frac12+c)\deg\lambda$ (Section 2.4). (4) It complements the ramified gap of Astra's seat 2 (its Section 1.5) and has the same target as the degeneration clause of Carbon's CT-1.
- *Known, from memory and unchecked.* Silverman for elliptic curves with integral $j$-invariant; David under a bound on the period matrix. Neither covers this family as far as I know.
- *Lethal test.* The witness $2\pm j$ (Section 1.7) for any formula through $\hat h(P)$ at one point. A sequence of fibres of unbounded height carrying nontorsion points of bounded orbit minimum, over fields of bounded degree, refutes W3 and Row 25.

### 6.4 Relation to the other two seats

Carbon's seat 1 names three bridge lemmas (CT-1 to CT-3) and Astra's seat 2 three tests (its Section 3.2). Those are methods; W1 to W3 are targets, and they are compatible with both lists. W1 is the unit case of the connected test that all three seats use. W2 is the Dedekind face of the pattern that Carbon's Theorem 2B and Astra's two-shift mass address. W3 is the unramified complement of Astra's Section 1.5.

## 7. Answers to the mission questions

| Question | Answer in one sentence | Proved here | Lethal test | Section |
|---|---|---|---|---|
| What are Sections 9 and 15? | The two ends of an existence proof by contradiction and compactness for spectral flats; no Witt jets occur there. | source reading | a step that uses more than the five properties of the functional | 1.1, 3.1 |
| Why does one engine serve several conjectures? | Each is a one-sided asymptotic inequality between sizes, and a violation is a saving against the product formula. | none (reading) | the same | 3.1 |
| What is lost for small normals and the towers of Rows 18 and 02? | Not the normals; the scale, that is the threshold at the printed size, one exponential below the comparator. | Lemmas L1, L2, L4; Proposition J | Frobenius family; binomial points | 1.2 to 1.5 |
| What is lost for signed orders on the critical line? | The orientation: sizes at independent ordinates do not see a sign, a radial limit does. | Lemmas S, O | $\theta$ | 1.6 |
| What is lost for uniform heights and counting? | The marking, which B666 pays on $X^6$; the rest is a scale statement in the base. No lemma here for Rows 09 and 19. | orbit witness (replay of B666) | $2\pm j$ | 1.7, 3.2 |
| New objects or principles | C1, three data (scale, orientation, marking); C2, the circuit functional and its law. | as above | Sections 3.2 and 3.3 | 3.2, 3.3 |
| Three smallest theorems | W1, W2, W3. | none | Section 6 | 6 |

## 8. Proposed errata row (not applied)

I did not edit `attacks/wave-20/ACTIVE_ERRATA.md`. Proposed text:

> Dream v2, seat 3/3. On circuit frames $X_1,\dots,X_r,\sum X_i$ over $\mathbb Q$ the least left side of Row 18 is $\Pi_{T'}/(MH^r)$, and the row is an effective theorem on sums of $T$-units with a threshold linear in $\sum_T\log p$ (L1). Every circuit frame contains a polynomial abc inequality through binomial points (L2), so no nonsplit circuit avoids abc; the remark "(no abc barrier)" at line 25 of Carbon's archaeology report holds for one point and one $T$ only. In $\log_2\log_2\log_2$ of the abc multiplier Row 02 sits at $12n+90$, Row 18 at 514 to 567, the comparator at $3\cdot2^{6400050}$ or more (J). The circuit law fails over $\mathbb F_p(t)$ on $(t^{p^k},1)$ (L4). Value distributions do not see the sign of a multiplicity at independent ordinates (S). Gate C and Gate D unchanged.

## 9. Provenance and disclosures

**Primary texts** (staged builds outside the repository, read-only):

| File | Lines | SHA-256 |
|---|---:|---|
| `atg_main.tex` | 7129 | `e2535996d9b9d318fd527f56fff8e0480a20027220c37a196bc02f98a44dee23` |
| `adc_main.tex` | 16844 | `d64a5cd89ef50873c2619a3e85d5bc05fe3cc1f5b1ad7ab1a95e39b751949f9c` |
| `abc_main.tex` | 8156 | `107a60261f60a2e39ff4b4d6e007b571ad4a49a0401e7a17bc237d619539a4a7` |
| `vojta_main.tex` | 11823 | `b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a` |
| `erh_main.tex` | 9427 | `7231eac3da04b6f8792231b635667fc9b011441e90845778a89990e4068f2916` |

The five digests agree with those in Astra's seat 2 report.

- **Read.** `atg_main.tex`: the introduction, Sections 2 to 5, 9, 15 and 16 with the proofs of the statements quoted; in Sections 10 to 14 the statements only. `adc_main.tex`: the introduction, the statement and outline of A.1, the statement of H.1. `abc_main.tex`: lines 128 to 673, Section 2 up to the finite obstruction theorem, lines 2062 to 2063, lines 3605 to 3808. `erh_main.tex`: lines 104 to 487 and 2167 to 2458. `vojta_main.tex`: lines 185 to 738. Everything else in the five texts is unread, and I read no manuscript on Schanuel or Zilber-Pink.
- **Archive and comparator** (read-only): `EffectiveSubspace.lean`, `AbcInequalityRationals.lean`, `FourTermEquation.lean`, `FueterPolyaExplicit.lean`; `trusted_imports/openai_math_0a7d702b/ComparatorChallenges/EffectiveABC.lean`, lines 8 to 100.
- **Independence.** Findings F1 to F9 were frozen in scratch at `2026-12-13T03:19:19Z`; the SHA-256 of the freeze file is `334d83cfd216462f2a19dc816a5c588e976f00e89bbdfbefd15ceaeb0a840b84`. Opened only after the freeze: Astra's seat 2 report (Sections 1.1 to 1.3, 1.7, 1.8, 2.2, 2.3, 3.1, 3.2, 4, 5), Carbon's seat 1 report (headings, Sections 0.2 and 3.1 to 3.3 in excerpts), Coach review 4 (lines 14 to 44), my first dream report (lines 138 to 160 and 230 to 304), my Cycle 2 report (lines 1 to 12 and 296 to 345), errata lines 158 and 173 to 178, Astra's Lane 4 Round 5 (lines 274 to 282), the ledger (lines 61 and 136), the frontier file (lines 63 to 66 and 107 to 109), and the wiki blocks B06, B46, B83, B97, B122, B344, B603 and B666.
- **Novelty searches** over `attacks` and `wiki/pages`, repeated before the digest was taken: Evertse; 567; B46 together with tower, comparator and cutoff; orbit minimum and $36m^4$; Levin, "Vojta's thesis", "at most three places"; Browkin, Brownawell; asymptotic spectrum, semiring; carry together with Frobenius or Witt; "abc barrier"; nonsplit. What they found is credited in Sections 1.2 to 1.4, 1.7, 3.2, 3.4 and 4.
- **Retrieval.** One query at the start, the one the brief names (`research_context.py` with `--max-tokens 6000 --speed instant`), at `02:36:54Z`; 10.2 s. It returned Section 0 only: eight errata rows, an "INDEX STALE" banner, seven degraded flags and no store items.
- **Guarded reading.** Repository text was read through a line filter that withholds lines matching the standing list of protected words. Errata line 178 was shown under a narrower guard after I had counted which listed word matched. Nothing in this report, the verifier or the card concerns the protected test data, and my guard script reports zero matches on all three files.
- **A listing slip.** One directory listing of `attacks/wave-21` displayed the names of the two directories that this seat must not open, and one line of Astra's report shown by my reader contains a link into one of them. Nothing inside either directory was opened, listed or searched.
- **Commands.** The verifier; scratch scripts outside the repository, which stay there; read-only `git log` and `git status`; the landing pre-flight. No Lean build. No tracked file was modified, nothing was deleted, nothing was committed or pushed.
- **Repository state.** HEAD was `7b75f51` at the start. Commits that landed during the seat include `f58f23a` (Carbon's seat 1), `dba291a` (Astra's seat 2), `3b3afe4` and `570b3e1` (the two archaeology audits). HEAD at the final sweep: `6e71b67`.
- **Time.** `2026-12-13T02:36Z` to `2026-12-13T04:42Z`.
- **Seal.** The `report` digest below is the SHA-256 of this file with that one slot set to 64 zeros. The `inbox` digest is the plain SHA-256 of the entry.

### EE Feedback

- **Helped:** Section 0 of the pack carried the live errata rows, among them line 158 on the comparator gap and on the matrix case of A.1, which Sections 1.4 and 1.5 use.
- **Missing or noisy:** no store items at all, an "INDEX STALE" banner and seven degraded flags; 10.2 s at `--speed instant`; none of the eight rows concerned Sections 9 or 15 of the ATG text.

```yaml
completion_record:
  proved: "[theorem | unchecked | universal] L1: on the circuit frame X_1..X_r, X_1+..+X_r over Q the least printed left side of Row 18 is Pi_T'(x)/(M H^r), and Row 18 there is equivalent to an effective statement U_r on sums of T-units with threshold linear in the sum of log p over T. [implication | unchecked | universal] L2: on binomial points Row 18 in rank m+1 at n=0 forces c^m <= (m+1)(e rad(abc) prod_{p<=m, p not dividing abc} p)^B, and every integer normal has max |y_k| binom(m,k) >= max(a,b); ranks four and above are new, rank two is B46/B97, rank three was first in Astra seat 2. [implication | unchecked | universal] J: Row 02 at n<=39 implies the rank-three inequality and at n<=35 the rank-two one; the two comparator statements are silent below a height of at least 2^(2^(3*2^6400050)). [counterexample | unchecked | universal] L4: the circuit law fails over F_p(t) on (t^(p^k),1); over Z the defect is the carry C_p. [theorem | unchecked | universal] S: for Q-independent ordinates the value distribution of an explicit-formula sum is unchanged by sign flips of multiplicities. [equivalence | unchecked | class] O: holomorphy of zeta_F/zeta_K at a simple zero is a radial limit at most 1/2. Source reading of atg Sections 9 and 15. Verifier 3909 checks, 26 mutations, 0 surviving."
  open_assumptions: "All paper arguments are unchecked by a second reader. Literature statements in Section 2.5 are recollections. The prime-sum form of Lemma O uses the Row 20 import. Sections 10 to 14 of the ATG text were read in statements only. The identity of Section 2.4 is a sketch."
  hunches: "C1: the engine's conclusions are invariant under raising thresholds, sign flips at independent ordinates and unit groups, and each wall needs one datum of non-comparison type (scale, orientation, marking). C2: circuit functional and an arithmetic Brownawell-Masser law with constant at least 3 for four terms. One Frobenius, three jobs; the carry as the obstruction to exactness. Tower height as the number of simulation layers. Three smallest theorems W1 (four-term unit theorem linear in the radical), W2 (simple zeros of zeta in totally real A5 quintic fields), W3 (height gap at the orbit minimum on X^6)."
  refuted: "The premise that a nonsplit circuit frame of Row 18 can be approached without abc (false in every rank by L2). The circuit law as a statement about all global fields (false over F_p(t)). Own frozen claims withdrawn: small normals as the lost datum, F6 in its broad wording, the first signed A5 pattern at order four."
  do_not_redo: "Do not look for an abc-free circuit frame. Do not optimise comparator parameters towards Row 02 or Row 18. Do not test sign criteria on value distributions at independent ordinates. Do not re-derive B122 or B666. Do not use the thermal height family as evidence about Z."
  gate_c_delta: "0/6 and 0/41 from this seat. Gate C stays at 1/6 kernel-compiled (Row 20) and 3/41 paper-closed (Rows 20, 27, 31). Gate D stays at 0/6 and 0/41."
  research_leverage: "MEDIUM — Row 18 on circuit frames is identified as an effective unit-equation theorem with abc content in every rank, and its level is placed between Row 02 and the comparator; one class of sign methods is closed; three small targets are named. No row moves."
  audit_needed: "Second-family check of Lemmas L1 and L2 (one page), of Proposition J against the Lean definitions of tower and singleBound, and of Lemma S. Source check of the statements quoted from memory in Sections 2.5 and 6."
  next_attack: "Write out the descent from Row 18 on all frames to the unit-equation law P-C2; read off the constants of the list version of the abc obstruction (abc_main.tex line 769) against the level of Row 02; test the oriented criterion of Lemma O numerically on a totally real A5 quintic field."
  deliverables_sha256:
    report: "attacks/wave-20/fable52_bedrock_w20_dream_v2_atg_core_and_common_theory.md d151773ad7c6f6511319a1db6b9275dbdf385bd652d4827dc6b7ad458b002fbc"
    verifier: "attacks/checks/fable52_bedrock_w20_dream_v2_atg_core_check.py f9c67859409cbdf0cafe8c6e1f789f9b336a84daaa560cd9fdfeee06388cd551"
    inbox: "wiki/inbox/20261213-100000_fable52-bedrock-w20_dream-v2-atg-common-theory_d2f8.md 7500057d3f176b40cf57eb71039ecdaecd6f23f0461243197ad7542d066e3d3c"
```
