# W23-P4 · Row 19 · Hostile first pass and independent AWS replay

**SURVIVES-FOR-CROSS-FAMILY-AUDIT, with a counterexample to the unrestricted reading of (39).** The submitted progression theorem P, its cover and descent, and the reciprocal trimming construction survive. No submitted proof of either unrestricted clause. A reviewer extension below gives a direct energy and trimming theorem for sets of bounded additive rank with arbitrary coefficient heights, on **either** side of the product. It rescues (39) at the tower for structured block starts. Arbitrary starts at the tower remain open.

**Credit.** Web 6 Pro and Astra are one Astra lineage. All cards have `status: unchecked` and `verified_families: ["Astra"]`. This is a paper review, with no kernel execution, downstream certification or Bedrock use. Gate C delta **0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files**. Gate D delta **0/6 anchors, 0/41 files**. Totals stay C 1/6, 1/41 kernel, 3/41 inclusive and D 0/6, 0/41. No preprint credit.

**Custody.** Snapshot `7cf3c1a576d2769f0f95c086d6fcaefab13f5b48`. The requested prompt basename ending in `sum_product.md` is absent. The ledger's P4 file `w23_p04_row19_product_fibers.md` matches the supplied SHA-256 `cc758891c7dcbf294793584b7375f0daef49218dedc11172e0b94067e1b5559f`. The 30,477-byte response matches `179fd9a06af6f7af2793f13c072875c80eae27596e6eeefe20fa3a93363bcc97`. P4 line numbers below count lines of this response from 1. The entire [Lean source](../../statements_only/statements_only/ErdosSzemeredi.lean) occurs verbatim in the prompt and matches the original tar member, SHA-256 `2d5088decf56c641885be63a178bd882cf7690d654696a39921437ce50d12384`.

**Exact target.** Lean 17–21 use images of all ordered `Fin H` tuples, hence repetitions are allowed and outputs count once. Write $S_H=|HA|$ and $P_H=|A^{(H)}|$. Lines 29–31 give $T_0(v)=v$, $T_{j+1}(v)=2^{T_j(v)}$. Lines 43–46,52 quantify over naturals $d,n,N$, a number field of degree $\le d$, nonempty finite $A,B,C$ of sizes $a,b,c\le N$, $0\notin A,C$ (zero allowed in $B$). Put $t=n+1$, $v=10^9t^2+d$, $N\ge T_9(v)$, $X=N^{1/t}$. Either $|A+B|>ab/X$ or $|AC|>ac/X$, both **strict**, even when $N$ exceeds every input size. Lines 48–50,54 allow any nonempty $A$, including zero, $H\ge2$, no $N$ cutoff, and require
\[
 a^{H-1/t}\le T_9(10^9H^4t^2+d+1)\max(S_H,P_H).
\]
Lines 60–63 are the conjunction and a terminal `sorry`. All size inequalities below use ordinary real casts and $w=\log_2N,\ y=\log_2w$ when defined.

**Prior scope.** Checked [live errata](../wave-20/ACTIVE_ERRATA.md#L360) lines 360, 382, 386, the calibration atlas and [ledger](../../STRENGTH_LEDGER.md#L112). The two source files below match their pinned Git blobs.

- [Coach 06](../coach_reviews/review_06_gpt_20261214.md#L17), `db8fcbbf`, §§1.1–1.2, 1.12–1.13, already proves the product-centred marking bound, compatible $S$-unit range and one-coset descent, adaptive fractional cover and simultaneous outside-ideal norm range. The four supplied premises correspond to those sections. The prompt itself includes the trimmed modification and the large shifted interval control. P4's conditional wording respects its prompt.
- [W22-P6](../wave-22/astra63_w22_triage_p6.md#L15), `2499fe88`, R6a/e already treats geometric cosets and independently valued multiplicative boxes under sum failure. Lines 162–175,290–295 give the half-degree implication, the signed control and the mixed raw-energy obstruction. [W22B-P1](../wave-22/astra63_w22b_triage_p1.md#L119) and Coach 06 line 56 already give the descent. `CLM-O-007` is a cube of **products** of progression primes. P's restriction is instead on the **additive indices** of one input. No external priority claim.
- The new content against these controls is P's collision forcing, its arbitrary-$C$ consequence and R's actual tail estimate. T is exact bookkeeping. The decoder C, the descent D, and the N4 witness earn no novelty credit. The energy transfer, specialization, and the grid counterexample are review additions. The dense separation in §4 identifies why the earlier sufficient hypotheses do not already give R.

## 1. LOAD-BEARING PROVED

PROVED-FULL here means a complete paper argument at the stated scope, pending a distinct lineage. All proofs below have `exec: false` except the expressly finite replay. Numbers are suffixes of `CLM-W23-P4-`. No hunch is used in a proof.

### 001 · P, P4 lines 7–215 · [theorem | unchecked | class]

In any characteristic-zero field let $A=\beta(\alpha+I)$ with $0\ne\beta$, $\varnothing\ne I\subseteq[1,L]\cap\mathbb Z$, $L\le N$, $0\notin A$. Let $0<c=|C|\le N$, $0\notin C$. For integral $t\ge1,\ h=2t,\ y\ge100h^4$ (exactly $N\ge T_2(1600t^4)$), every ordered $h$-fold product fibre has size $U\le N^{37/100}$. Consequently
\[
 |A^{(h)}|\ge a^hN^{-37/100},\qquad
 |AC|\ge a c^{1-1/h}N^{-37/(100h)}
 \ge acN^{-137/(200t)}>ac/X.
\]

Drop the common scale. If all collisions are permutations, $U\le h!$ and $\log_2(h!)\le 2h^2\le w/8$. Otherwise a nonpermutation equality gives a nonzero difference $f(T)$ of two products of $h$ factors $T+i$. Unique factorization by the roots distinguishes the multisets. The leading terms cancel, and $f(\alpha)=0$ excludes constant nonzero $f$ in characteristic zero. Its degree is in $[1,h-1]$ and coefficient magnitudes are at most $B_0=2(L+1)^h$ by evaluation of each positive-coefficient product at 1.

For the primitive minimal polynomial $g$ with leading coefficient $b_0>0$ and degree $e$, $g\mid f$ over $\mathbb Z$. Indeed a least denominator of $f/g$ divisible by a prime would, on reduction modulo that prime, force every cleared quotient coefficient divisible by it since $g$ is primitive. Thus $b_0\le B_0$, $e<h$, and every conjugate of $\alpha$ has modulus $\le1+B_0$ by leading-term domination in $f$. Put $\eta=b_0\alpha$. The conjugates of $\eta+b_0i$ have moduli at most $2B_0^2\le N^{6h}$, using $L+1\le 2N$, $4h+3\le6h$. Work only in $\mathbb Q(\alpha)$ even if the ambient field is larger.

The norm polynomial $p(T)=(-1)^e b_0^{e-1}g(-T)$ has degree $e$ and nonzero integral values on $I$. For a fixed scaled output $x$ its absolute norm $D_x=\prod_{j=1}^h |p(i_j)|$ is representation-independent and at most $N^{6h^2e}\le N^{6h^3}$. Every candidate index solves $p(i)=\pm d'$ for some $d'\mid D_x$, so $U_x\le(2e\tau(D_x))^h$. Both the conjugate and tuple factors are necessary.

More generally $D\le N^b$, $1+b\le w$ imply
\[
 \log_2\tau(D)\le2y\sqrt w+2bw/y. \tag{A}
\]
At most $\sqrt w$ primes $\le\sqrt w$ contribute at most $\log_2(1+bw)\le2y$ each. Above that split the total exponent is at most $2bw/y$, and $j+1\le2^j$. For $b=6h^3$ the three costs $h\log_2(2h),2hy\sqrt w,12h^4w/y$ are bounded by $w/8,w/8,3w/25$, respectively. Here $2^{y/2}\ge16y^2$ at 32 and thereafter by increasing logarithmic ratio. This proves $37/100$.

For completeness, minimize $\rho=|AD|/|D|$ over nonempty $D\subseteq C$. At a translate $Ds_j$ let $D_j$ index the new points. In $ADs_j$ all of $A(D\setminus D_j)s_j$ is old, leaving at most $\rho |D_j|$ new points by minimality, also for empty complement. Sum to obtain $|ADS|\le\rho|DS|$, iterate with product sets, then fix an element of $D$ to get $|A^{(h)}|\le (|AC|/c)^h c$. This proves P including strictness. It never bounds $C$'s height or uses $B$.

**Controls.** At $\alpha=1/2$, scaled $3\cdot15=5\cdot9$. For $4\alpha^2+13\alpha+11=0$, $\eta=4\alpha$ gives $(\eta+4)^3=(\eta+8)^2(\eta+12)$, extendible by any common fourth factor. Its norm polynomial is $16T^2-52T+44$, testing the nonmonic factor. In contrast a transcendental shift admits only permutations. Zero would give $D_x=0$ and destroys the divisor argument. The $N=2$ control in §4 excludes an unconditional small-size extrapolation.

### 002 · P′ and D-P, P4 lines 217–245,336–344 · [theorem | unchecked | class]

At the literal cutoff $y\ge T_7(v)\ge2^v\ge100v^4\ge100(4t)^4$ since $v\ge64,4t$ and $2^v/v^4$ increases there. Thus P applies at $2t$ without raising the printed hypothesis. If $A$ is covered by $1\le J\le\sqrt X$ such progressions (independent scales and shifts, index lengths $\le N$), a largest intersection has $a_0\ge a/J$, and $|AC|>a_0c/\sqrt X\ge ac/X$. Overlap is harmless. Equality at $J=\sqrt X$ retains strictness. A singleton with a degenerate step can be presented with a nonzero step.

Full affine progressions satisfy both literal conclusions. For ManyTerms delete zero, writing $m$ for the original size and $a$ for the remaining size. When $a\ge2$, $m\le a+1\le a^H$, so the surviving indices have length $\le a^H$. In the large branch of 003 apply P at $q$ to this first input and its $\ell$-fold products. That alone contradicts the small product ratio. When $a\le1$, $m\le2$ and the printed constant absorbs $2^H$. This also works for sparse inputs whenever the surviving index length is at most $a^H$. A sparse subset of an arbitrarily long progression has no automatic such bound.

### 003 · D, P4 lines 247–334 · [equivalence | unchecked | universal]

`Statement` is equivalent to `ThreeSets`. Projection gives one direction. For the other set $q=H(H-1)t$, $Z=10^9H^4t^2+d$ and first suppose $A$ avoids zero. Take $N=a^H$, $D=\max(S_H,P_H)$. If $N<T_9(10^9q^2+d)$ then $a^{H-1/t}\le N<T_9(Z)D$. Otherwise, if $D<a^{H-1/t}$, both chains from $S_1=P_1=a$ have an adjacent ratio strictly below $R=aN^{-1/q}$ since $R^{H-1}=a^{H-1-1/t}$. The indices $k,\ell\in[1,H-1]$ can differ. Apply ThreeSets at $n'=q-1$ to $(A,kA,A^{(\ell)})$. All sizes are $\le a^H$, the last input avoids zero, and $kA$ may contain zero. Splitting tuples gives the required next sets. Both strict alternatives fail, a contradiction.

For general size $m$ the all-zero singleton has both output sizes one. Otherwise $m\le2a$ for the nonzero part and both of its output sets embed in the original ones. Each positive tower height at $Z+1$ at least doubles its value at $Z$, so $T_8(Z+1)-T_8(Z)\ge T_8(Z)\ge H$. This pays $2^H$ by exactly the printed $+1$ inside $T_9$. At $H=2,n=0$ one translate already gives the inequality with constant one. For $\{0,1\}$ the two output sizes are $H+1,2$. Replacing the product input by a set containing zero would invalidate the invocation. No converse from ManyTerms alone is asserted.

### 004 · T, P4 lines 346–369 · [equivalence | unchecked | universal]

For a partition of $C$ into leaves $D$, prescribed weights $1/\kappa$ with integer $\kappa\ge1$, and independent retained sets $A_z$, write $r_D(x)=\#\{z\in D:x/z\in A\}$. Minimum deleted pairs equal $\mathcal T_\kappa=\sum_{D,x}(r_D(x)-\kappa)_+$. Each pair belongs to one cell and precisely $\min(r_D(x),\kappa)$ can be kept there. Reserve $(a_0,z)$ for fixed $a_0\in A$ to keep every $A_z$ nonempty, since $a_0\ne0$ gives distinct reserved outputs. Hence the weighted budget is exactly $\mathcal T_\kappa\le ac/8$. The weight target adds $\kappa\le3X/(4P_*)$. Refining leaves only decreases the tail. At $\kappa\ge\max r_D$ deletion is zero. Independent deletions matter, as §4 shows.

### 005 · R, P4 lines 371–456 · [theorem | unchecked | class]

Take $A=B=\alpha+[1,m]$, $0\notin A$, $C=A^{-1}$. The sum has size $2m-1$, $C/C=A/A$, and $r(1)=m$ in one leaf. For $\alpha\notin\mathbb Q$, equal ratios give $\alpha(i+\ell-k-j)+i\ell-kj=0$. Both coefficients vanish, so only the diagonal repeats. The product size is $m(m-1)+1$, tail $(m-\kappa)_+$. For rational $\alpha$, differences of representations of a reduced signed ratio $u/v$ ($v>0$) are integer multiples of $(u,v)$. At height $s=\max(|u|,v)$ there are $\le4s$ ratios, each with load $\le1+\lfloor(m-1)/s\rfloor$. Thus for $\kappa\ge2$
\[
 \mathcal T_\kappa\le4\sum_{s\ge1}((m-1)-(\kappa-1)s)_+\le 2(m-1)^2/(\kappa-1)
\]
by integration of a decreasing triangle. For 17 the tail is strictly below $m^2/8$ in both cases. For 5 the retained count exceeds $m^2/2$ and $|AC|>m^2/10$, also immediate in the irrational case. The endpoint $m=1$ works.

For $m=N,\ t\ge2,\ N\ge4$, $2N-1\le N^2/X$. For the weight target use the **printed cutoff**, $h=2t$ and the costs in 006 with $s=1$. Since $w\ge22h^{16h}$, $M\le w^2$, $8h^2\le w$, $P_*\le w^7$, and $\log_2(68P_*/3)<5+7y<w/t$, the mass $N/17$ suffices even in a single leaf. One may use the trivial absolute value or refine. Section 4 gives a dense family escaping the earlier untrimmed hypotheses.

### 006 · C, P4 lines 490–545 · [implication | unchecked | class]

Under sum failure use $h=2t,\ Q=64h,\ K=2h^{16h},\ M=1+\lceil10K\ln N\rceil,\ P_*=(8sh^2M^3)^s$, $s\ge1,\ N>(16s)^{2h}$. Each internal node chooses a multiplicative absolute value from preceding multiplier bins $\lfloor\log_Q |z|\rfloor$ only. Depth is at most $s$. Weights $w_z\ge0$ have positive total $W_0$. If deleted weight $\sum_z w_z|A\setminus A_z|\le aW_0/8$ and retained weight per leaf/output is at most one, then $|AC|>3aW_0/(4P_*)$. Equality in $W_0\ge4cP_*/(3X)$ suffices.

Here is the dependency check. P4 invokes PREMISE-1's **internal** assertions, not just its final inequality. Coach §1.1 supplies them. The additive version of 001's minimization gives $|hA|\le b(a/X)^h\le a^h/N$. At a place count distinct $AC$ in balls centred at $yz$ of radii $|z|Q^{j-2}, |z|Q^{j+2}$, with masses $I,O$. Mark when $I/O\le1-1/K$, expensive when $\le2/K$. The four-step log telescope costs $\le8\ln N$. Enlarging at the output alone to $Q^{l-2},Q^{l+3}$ costs $\le10\ln N$ and contains every shifted mark $l=j+\lfloor\log_Q|z|\rfloor$. Both lists have length $\le M$.

For fixed ordered multipliers and sum, bound tuples with internally disjoint mark lists. At sup diameter in $(Q^{j-1},Q^j]$ each tuple has an opponent farther than $Q^{j-1}/2$ by the endpoints. Equal sums force two coordinate distances above $Q^{j-1}/(2h)$. With the same multiplier in each compared coordinate the inner balls are disjoint and contained in the opposite outer balls. An unmarked endpoint forces the other inner mass below $O/K$ and its outer mass above $(1-1/K)O$, hence an expensive opposite mark. Each coordinate needs a mark, so each tuple has exactly one at $j$, expensive, on different coordinates. Partition by that coordinate. Within a part the diameter falls to at most $Q^{j-1}/2$. The branching is $\le h$ and the depth is $\le8h\ln N/\ln(K/2)$ even through unary steps. This gives at most $\sqrt N$ tuples.

Sample $z$ with law $w_z/W_0$ and $y$ uniformly on the **original** $A$. Conditioning on a positive-mass prefix preserves independence. At that node call a scale popular at probability $\ge1/(8sh^2M)$. If avoidance has probability $u\ge1/(8s)$, two independent avoiders intersect with probability at most $1/h^2$ by fixing the first list. A union bound gives disjointness probability $>u^h/2$ before conditioning on avoidance. Conditioning instead on the ordered multipliers bounds it by $|hA|\sqrt N/a^h\le N^{-1/2}$. Thus $u<2^{1/h}N^{-1/(2h)}<1/(8s)$. Average by depth, then subtract deletions, leaving strictly more than $3aW_0/4$. Per output and surviving prefix at most $8sh^2M^2$ popular marks times $M$ enlarged marks give possible next bins. Leaf capacity proves the implication. The proof never conditions uniform $y$ on retention. Existence is a separate obligation.

### 007 · B, P4 lines 458–488 · [implication | unchecked | universal]

Lexicographically order the rational span of $A\cup B$ in a basis. The chain along one row then one column gives $|A+B|\ge a+b-1$. For $X>1$ sum failure implies $a,b>X$ (singleton sides fail) and $(a-X)(b-X)\ge X(X-1)$. Thus $n=0$ gives the sum alternative. At $a=b=3,\ X=9/5$ intervals meet the algebraic boundary exactly, as a real-parameter check only.

Write $d_C(x)=\#\{(y,z,z')\in(A\setminus\{x\})\times C^2:xz=yz'\}$. If at least $a/2$ inputs have $d_C(x)\le cX/4$, their set $G$ has energy $\le |G|c(1+X/4)$. Cauchy gives $|AC|\ge ac/(2+X/2)>ac/X$ for $X>4$. At 4 the last numerical comparison is equality. Disjoint nonidentity ratio sets give degrees zero, whereas N4 forbids the cutoff-free converse.

### 008 · Reviewer addition · Product multiplicity controls mixed energy [theorem | unchecked | universal]

For finite nonempty $A,C$ in any abelian group write $E(A,C)=\sum_x r(x)^2$ for the energy of $AC$. If the largest ordered $p$-fold product fibre of $A$ is $U_p$, $p\ge1$, then
\[
 E(A,C)\le ac(cU_p)^{1/p}. \tag{B}
\]
Indeed the matrix $G_{z,z'}=\#\{(u,v)\in A^2:uz=vz'\}$ on $C$ is the Gram matrix of the indicators of $Az$. An entry of $G^p$ counts paths with endpoints fixed in $C$. The $p$ left labels have $a^p$ choices. Multiplying the equations fixes the product of the right labels, giving $\le U_p$ choices. Each label sequence and starting point force all intermediate states. Hence every row sum of $G^p$ is $\le ca^p U_p$. Its largest eigenvalue is at most this maximum by the largest coordinate of an eigenvector. Since $G$ is positive semidefinite, apply this to $\mathbf1^T G\mathbf1$ to get (B). This uses actual outputs, including the diagonal. A singleton $C$ and singleton $A$ give equality.

If $A$ is covered by $J$ pieces with the same bound $U_p$, partition by first membership. Pointwise Cauchy on the $J$ representation functions gives $E(A,C)/(ac)\le J(cU_p)^{1/p}$. Either input may play this role, since energy is symmetric. In a group of order $a$, $A=C$ the whole group gives $U_p=a^{p-1}$ and equality, so suppressing the multiplicity cost fails.

At the printed cutoff let either input have the cover in 002. Taking $p=4t$ gives the **untrimmed** estimate
\[
 E/(ac)\le X^{337/400}\quad(1/2+137/400=337/400).
\]
This strengthens the conclusion of P′. It also gives W22-P6's half-degree test since $\sum_{x\in A}d_C(x)=E-ac<acX/8$. For the one-leaf criterion, $4\kappa(r-\kappa)_+\le r^2$ gives $\mathcal T_\kappa\le E/(4\kappa)$, so $\kappa=\lceil 2X^{337/400}\rceil$ works. Indeed $4w^7<X^{1/8}<X^{63/400}$ and $8<X^{63/400}$ follow from $8+7y<w/(8t)$ by the same $16py\le\sqrt w$ estimate. Thus $4P_*\kappa<3X$ at depth one. This does not contradict the mixed example T5, where the above input condition is unavailable.

### 009 · Reviewer addition · Specializing bounded integer linear forms [theorem | unchecked | class]

Here is an escape from the multivariate obstruction N2. It needs neither a bound on the original heights nor a claim of finite norm fibres.

Let $N\ge2$, $p\ge2$, $r\ge1$ be integers. Suppose a set $U$ of at most $N$ distinct nonzero elements of a characteristic-zero field has presentations
\[
 u=L_u(\theta)=\sum_{j=1}^r m_{uj}\theta_j,\qquad m_{uj}\in\mathbb Z,\quad |m_{uj}|\le N .
\]
Choose one presentation per element. Set
\[
 B_0=16(p+r+1)^2,\qquad B_{i+1}=B_i^{10},\quad P=B_r,\qquad K_0=(10P^{r+2})^{r+2}.
\]
There is an injection of $U$ into nonzero algebraic integers of one field of degree $\le K_0$, all conjugate moduli $\le N^{K_0}$, preserving **every equality of ordered $p$-fold products in the forward direction**. New collisions cause no problem. We need no global field embedding or preservation of the mixed set $C$.

**Elimination.** Impose each true equality as a polynomial equation between products of linear forms, and the nonvanishing of all forms and pairwise differences. There are $\le N^{2p}+N^2+N$ conditions, with total degrees $\le B_0$ and coefficient $\ell^1$ norms $\le N^{B_0}$ by the bound $2(rN)^p$ on product differences. Work over an algebraic closure, starting from the given solution.

At any stage suppose the number of polynomials and each coefficient norm are $\le N^B$, degrees $\le B$, $B=B_i$. Project off the last variable $T$, keeping the zero or nonzero status of **every coefficient in $T$** at the given base point as a polynomial condition on the remaining variables. If all equations specialize to zero polynomials, each inequation still avoids identically zero. At any base satisfying these statuses one of the integers $1,\ldots,1+BN^B$ works.

Otherwise take an equation nonzero as a polynomial in $T$, truncate its vanishing high coefficients, call it $f$ of degree $l$ with $1\le l\le B$ and leading coefficient $a\ne0$. In the basis $1,T,\ldots,T^{l-1}$ modulo $f$, form columns
\[
     T^j R(T)^l\bmod f,\qquad 0\le j<l
\]
for **every** equation and inequation polynomial $R$. Clear all columns by the same $a^{B^2+B}$. Preserve the zero or nonzero status of every square minor. Any subset of the original polynomials therefore has the same column rank after specialization. Its column span is the ideal generated by those powers in the quotient algebra. For a root of $f$ of multiplicity $m\le l$, reduction modulo $(T-\rho)^m$ makes each $R^l$ zero if $R(\rho)=0$ and a unit otherwise. The coprime primary factors give a direct product by polynomial division and Bézout. Thus $l$ minus that rank counts roots satisfying the subset as equations, **with their full multiplicities in $f$**. By inclusion-exclusion over the forbidden zeros of the inequations, the number satisfying all conditions, counted with those multiplicities, stays positive. No assumption that the different forbidden sets are disjoint is permissible. No enumeration of their subsets is needed in the projected constraints.

For the size check start with degree in $T$ below $B^2+B$. Each reduction multiplies through by $a$ and replaces $aT^l$ by the negative lower terms. One can reduce all high monomials in parallel, leaving low monomials multiplied by $a$ and padding to $B^2+B$ rounds. Each round adds at most $B$ to base degree and a factor $N^B$ to coefficient norm by the triangle inequality. Thus cleared entries have degree $\le4B^3$ and norm $\le N^{4B^3}$. Minors have degree $\le4B^4$, norm $\le B!N^{4B^4}$. Their count is at most $(B+1)2^B(BN^B)^B$, besides $(B+1)N^B$ coefficient tests. These meet the next bounds $B^{10}$ for degree and $N^{B^{10}}$ for norms and count. Project $r$ times. In zero variables the preserved statuses are true constants.

**Lifting and denominators.** Lift in reverse. At most $r$ extensions of degree at most $P$ give degree at most $P^r$. Start with common positive integer denominator $b=1$ and exponent $S=1$. Maintain $b$ and the conjugate moduli of the integral scaled coordinates $b\theta'_i$ bounded by $N^S$. An integer lift costs at most $1+PN^P$. Otherwise multiply the specialized equation by $b^P$. Its coefficients are algebraic integers of house (maximum conjugate modulus) $\le N^{P(1+S)}\le N^{2PS}$. For leading coefficient $a'\ne0$ and lift $\xi$, $a'\xi$ is integral by the scaled monic equation. Each conjugate has modulus $\le2N^{2PS}$ by the ordinary root bound multiplied by the leading modulus.

Put $L=|\operatorname{Nm}(a')|$ in the current base field. Both $L$ and $L/a'$ are integral, the latter a signed product of the other conjugates, and their houses are bounded by $N^{2PS P^r}$ and $N^{2PS(P^r-1)}$. Thus $b'=bL$ works on old and new coordinates with $S'=(10P^{r+2})S$, including the integer-lift case. At the end the common scaling and the extra factor $rN$ in the linear forms are covered by $N^{K_0}$. Distinctness and nonzero values were preserved, and the final common factor multiplies every product by the same $p$th power.

**Guard.** For $f=(T-1)^2(T-2)$ with both 1 and 2 forbidden, using unpowered columns would leave a spurious count $3-1-1=1$. The powered columns give $3-2-1=0$. Forbidding only 1 leaves 2. This checks both the repeated-root and simultaneous-avoidance steps.

### 010 · Reviewer addition · Divisors and embedding bins after specialization [theorem | unchecked | class]

Under 009 suppose $y\ge100K_0^6$. Every original ordered $p$-fold fibre has size $\le N^{1/4}$. It suffices to bound a model fibre by injectivity and forward preservation. Write $e\le K_0$ for the new field degree and $x$ for an attained product of integral model elements. Then $D=|\operatorname{Nm}(x)|$ is an integer in $[1,N^{p e K_0}]\subseteq[1,N^{K_0^3}]$. For any factor $z$, $(z)$ divides $(x)$ which divides $(D)$ by the characteristic polynomial of $x$.

**Ideal count, with justification.** In the ring $\mathcal O$ of integers there are at most $\tau(D)^e$ integral ideal divisors of $(D)$. Here are the required facts. An integral rational basis (clear denominators in any basis) and its trace dual sandwich $\mathcal O$ between full lattices, since traces of integral products are integers and the trace pairing is nondegenerate (pair a nonzero element with its inverse). Thus $\mathcal O$ is free of rank $e$ over $\mathbb Z$. Nonzero ideals have finite index since they contain a nonzero rational integer by a norm. Nonzero prime ideals are maximal. For such a prime $\mathfrak p$, choose $0\ne a\in\mathfrak p$. A product of maximal ideals lies inside $(a)$ by the annihilators of successive simple factors of the finite module $\mathcal O/(a)$. Choose one of minimal length. A factor is $\mathfrak p$ by primality, and the remaining product contains some $b\notin(a)$. Hence $\mathfrak p^{-1}=\{u:u\mathfrak p\subseteq\mathcal O\}$ contains $b/a\notin\mathcal O$. For any nonzero ideal $I\subseteq\mathfrak p$, $I\mathfrak p^{-1}$ is integral and strictly larger than $I$, since otherwise multiplication by $b/a$ preserves a full lattice and makes $b/a$ integral. Taking $I=\mathfrak p$ gives the inverse identity by maximality. Repeated enlargement now factors every nonzero proper ideal, and primality and cancellation give uniqueness.

For a rational prime $q$, the chain from $(q)$ to $\mathcal O$ removing one prime factor at a time has at most $e$ strict steps by dimension over $\mathbb F_q$ modulo $(q)$. A prime occurring $j$ times there contributes $1+jv_q(D)\le(1+v_q(D))^j$ choices. Multiplying proves the count.

Every conjugate modulus of $z$ lies in $[N^{-(e-1)K_0},N^{K_0}]$ by its nonzero integral norm. There are at most $(2+eK_0w)^e$ joint dyadic bins. With a fixed ideal and bin, division by one representative gives a unit with all conjugates bounded by 2. Minimal polynomials of degree at most $e$ have coefficient magnitudes at most $4^e$ by elementary symmetric functions, hence at most $e^2(1+2\cdot4^e)^e$ such units. This recovers a finite count without assuming norm alone separates multivariate values.

Raise the product of these three bounds to $p$. By (A) the binary log of the fibre is at most
\[
 2K_0^2y\sqrt w+2K_0^5w/y+2K_0^2y+6K_0^3
 \le w/8+w/50+w/16<w/4 .
\]
Indeed $1+K_0^3\le w$, $2+eK_0w\le w^2$, $16K_0^2 y\le16y^2\le\sqrt w$, and $2K_0^2y+6K_0^3\le8y^3\le w/16$. No unit rank or original discriminant enters.

### 011 · Reviewer addition · Priced additive rank and the surviving part of (39) [theorem | unchecked | class]

For ThreeSets take $p=4t$. If **either** $A$ or $C$ has the presentations of 009 with $r\le T_4(v)$, then
\[
 E(A,C)\le acX^{5/16},\qquad |AC|\ge acX^{-5/16}>ac/X,\qquad
 \mathcal T_{\lceil\sqrt X\rceil}\le ac/(4X^{3/16})\le ac/8. \tag{C}
\]
No sum hypothesis is used. This is a bounded integer-coordinate condition, not merely a bound on dimension over $\mathbb Q$. To price it set $R=\max(r,v)$. Then $B_0\le R^3$, $\log_2 P\le 3\cdot10^R\log_2 R$ and
\[
 \log_2 K_0\le(R+2)(4+3(R+2)10^R\log_2 R)\le2^{5R}.
\]
For $R\ge10^9$, the polynomial factor after extracting $10^R$ is $\le2^R$ (already at 64 and increasing in relative slack). Hence $\log_2(100K_0^6)\le2^{6R}$ and $100K_0^6\le T_2(6R)\le T_3(R)\le T_7(v)\le y$. Equations 008–010 give $E/(ac)\le(N^{1+1/4})^{1/(4t)}$. Cauchy and $4\kappa(r-\kappa)_+\le r^2$ prove (C). The depth-one weight test follows from $4w^7\lceil\sqrt X\rceil<3X$ as in 008. The half-degree implication also applies. For ManyTerms use 003 with $v_q=10^9q^2+d$, $N=a^H$ on the nonzero part of size $a\ge2$. Presentations of that part with coefficients bounded by $a^H$ and $r\le T_4(v_q)$ suffice, with the same small branch and zero allowance.

**Application to P4 lines 585–637.** Let integer $t\ge2$, positive even $m$, $N=m^t,\ X=m,\ L=2m,\ J=m^{t-1}/2$. Take $A$ the union of $J$ blocks $M_j+[1,L]$ with positive integer starts separated successively by more than $N+L$, $B=[1,N]$, $C=A^{-1}$. Then $a=b=c=N$ and $|A+B|=J(N+L-1)\le N^2/m$ since $L-1\le N$. This is actual sum failure. At the tower (C) proves the proposed (39) if the starts have presentations on $\le T_4(v)-1$ common generators with integer coefficients of modulus at most $N$. Adjoin 1 for the offsets. The number of blocks is unrestricted within the stated family.

For example $M_j=jD$, $1\le j\le J$, $D>N L+L+N$, gives rank two even at arbitrary heights. No cover in 002 is possible for large $m$. A progression meeting a block twice has step of modulus at most $L-1$, so it cannot meet two blocks within $N$ indices. Otherwise it contributes at most $J$ points. Thus at least $\min(J,L)>\sqrt m$ pieces are necessary. This shows why the rank extension matters even allowing different covers.

Conversely take $M_j=D^{3^j}$ for $D>2(N+L)$ and fixed $t,d$. The $J$ first entries have $2^J$ distinct subset sums by superincreasing size. Presentations as in 009 give at most $(2N^2+1)^r$ subset sums. For sufficiently large even $m$ this excludes all $r\le T_4(v)$. This is a guard on the hypothesis, with no inference of product failure.

### 012 · AWS replay, P4 lines 547–581 and 712–754 · [theorem | unchecked | finite_test]

**EXACT-COMPUTED · exec: true** for the finite observations only. Python 3.12.3, `python3 -Bu` with assertions, in a fresh working directory. The two inspected response Python blocks joined with one LF as `quoted.py` (SHA-256 `52320d50f318a620bcc1bb220f4647d3e8765ce99d30e8f78615f97cce567535`) reproduced both printed outputs. Independent code below uses signed gcd keys in place of fractions for F, and unordered positive divisor pairs with sign multiplicities for N4. Signed parameters are instances, including equivalent presentations. No random or floating-point decisions.

- For $2\le m\le25,-20\le p_0\le20,1\le q_0\le8$, omit any zero among $p_0+q_0 i,\ 1\le i\le m$. The printed 6,851 admissible triples agree. Maximum observed $(\kappa-1)\mathcal T_\kappa/(2(m-1)^2)$ over $\kappa=2,5,17$ was $20/81$, attained at $(10,-11,2,5)$ with tail 10. This is evidence on the stated grid only.
- At $N=512$, sum and product sizes are 1,024 and 35,336, and degrees range from 1,532 to 13,696. For positive $x$, each $j>0$ gives two choices of sign of $z$ and each signed product has twice the unsigned multiplicity, explaining the independent formula.
- The nonmonic quadratic branch gives 120 outputs and maximum ordered load 24 at arity four. Seven odd factors from 3 through 15 give 182 outputs and maximum 48. The large-shift control has 210 and 24. The script checks (B) on opposite signed supports, the exact minimization over retained masks on the three-power support, and both tuple recursions with zero. These are small controls, not executions at formal tower sizes.
- The initial arithmetic, quadratic and dyadic start scan (`blocks.py`) did not settle (39). Aligning the **first element**, rather than the start, on a two-prime grid (`grid.py`) exposed the failures in 013. The replay below recomputes these with fractions. In separate exact diagnostics (`projection.py`, SHA-256 `7e47d25971589cb29aa36933a42a298edee1d0bbfc4a96149746d09f6d0d6a97`), rational column reduction on split repeated-root examples gave the unpowered/powered counts $1,0$ of 009. For starts $jD$ at $(m,t)=(8,3)$ both $D=529$ and $D=2^{120}$ gave 241,917 ratios and energy 623,840. These extra diagnostics bear no proof weight.

The following complete `audit.py` block including its final LF has SHA-256 `ae56eb8743af92705af2a44824001a1b7eac04b70e8c3fb213c9765aceaf2627`. Its stdout `audit.log` has SHA-256 `e8f89737032256e5e65744a36b8bac65a054718ec5658268163b750fe0941bc3`.

```python
from collections import Counter
from itertools import combinations, product
from math import gcd, isqrt, prod
from fractions import Fraction as F
def ratio(x,y):
    g=gcd(x,y)*(1 if y>0 else -1)
    return x//g,y//g
def tails(r,k):
    return sum(max(0,n-k) for n in r.values())
def ratios(A):
    return Counter(ratio(x,y) for x in A for y in A)
total=0
worst=(F(0),)
for m,p,q in product(range(2,26),range(-20,21),range(1,9)):
    A=[p+q*i for i in range(1,m+1)]
    if 0 in A: continue
    total+=1
    r=ratios(A)
    assert all(v<=1+(m-1)//max(abs(u),b) for (u,b),v in r.items())
    for k in (2,5,17):
        T=tails(r,k)
        assert (k-1)*T<=2*(m-1)**2
        worst=max(worst,(F((k-1)*T,2*(m-1)**2),m,p,q,k,T))
    assert 10*len(r)>m*m and 8*tails(r,17)<m*m
print("signed shifts",total,worst)
M=256
mult=[0]*(M*M+1)
for i in range(1,M+1):
    for j in range(i,M+1):
        mult[i*j]+=1+(i!=j)
deg=[2*sum(2*mult[i*j]-1 for j in range(1,M+1)) for i in range(1,M+1)]
print("N4",len({i+j for i in range(-M,M+1) if i for j in range(1,513)}),
      2*sum(v>0 for v in mult),min(deg),max(deg))
for m,t,R,S in [(2,2,1,1),(2,6,4,4),(2,7,8,4),(2,8,8,8),(4,5,16,8)]:
    N=m**t; L=2*m; D=N+L+1; k=1+isqrt(m-1)
    U=sorted(D*2**i*3**j for i in range(R) for j in range(S))
    assert R*S==N//L and all(v-u>N+L for u,v in zip(U,U[1:]))
    A=[u+j for u in U for j in range(L)]
    sums=len({x+y for x in A for y in range(1,N+1)})
    assert sums==R*S*(N+L-1)<=N*N//m
    r=Counter(F(x,y) for x in A for y in A)
    if m==2:
        assert tails(r,k)>=(R*S)**2-2*(2*R-1)*(2*S-1)+3*((R-1)*(S-1))**2
    print("grid",m,t,N,sums,len(r),tails(r,k),N*N//8)
def subsets(V):
    for i in range(1,len(V)+1): yield from combinations(V,i)
def fibres(A,h):
    return Counter(prod(row) for row in product(A,repeat=h))
def energy(A,C):
    return sum(n*n for n in Counter(x*z for x in A for z in C).values())
for A in subsets((-4,-2,-1,1,2,4)):
    for h in (2,3,4):
        U=max(fibres(A,h).values())
        for C in subsets((-3,-2,-1,1,2,3)):
            E=energy(A,C)
            assert E**h<=(len(A)*len(C))**h*U*len(C)
            assert len(fibres(A,h))*len(C)**(h-1)<=len({x*z for x in A for z in C})**h
    for H in (2,3,4):
        U=(0,)+A
        for op in (sum,prod):
            S={op(v) for v in product(U,repeat=H)}
            assert S=={op([x,op(v)]) for x in U for v in product(U,repeat=H-1)}
            assert {op(v) for v in product(A,repeat=H)}<=S
for A in subsets((1,2,4)):
    for C in subsets((1,2,4)):
        for labels in product((0,1),repeat=len(C)):
            pairs=[(j,x) for j in range(len(C)) for x in A]
            def counts(V): return Counter((labels[j],x*C[j]) for j,x in V)
            for k in (1,2):
                best=max(len(V) for V in subsets(pairs) if len({j for j,x in V})==len(C)
                         and max(counts(V).values())<=k)
                assert best+tails(counts(pairs),k)==len(pairs)
def quadr(row):
    a,b=1,0
    for i in row: a,b=4*i*a-44*b,a+(4*i-13)*b
    return a,b
def norm(a,b): return a*a-13*a*b+44*b*b
for h in (3,4,6):
    r=Counter()
    for V in product(range(1,7),repeat=h):
        z=quadr(V); r[z]+=1
        assert norm(*z)==prod(16*i*i-52*i+44 for i in V)>0
    assert quadr((1,1,1))==quadr((2,2,3))
    print("quadratic",h,len(r),max(r.values()))
assert 3*15==5*9 and 3**3<32
for A in [range(3,16,2),[2**80+i for i in range(1,8)]]:
    r=fibres(A,4)
    print("rational",len(r),max(r.values()))
for t in [1,2,3,7,64]:
    h=4*t; y=100*h**4
    assert (16*h*y).bit_length()<=y//2 and (22*h**(16*h)).bit_length()<=y
    assert (128*t*(5+7*y)).bit_length()<=y and 100*12*h**4<=12*y
for N in range(16,41,2):
    A=list(range(1,N//2+1))+list(range(2*N+2,2*N+2+N//2))
    assert len({x+b for x in A for b in range(1,N+1)})==3*N-2
    assert N//2-N//8>(N//2+1)//2 and 3*N-2<isqrt(N**3)
r=ratios(range(101,109))
print("common trim guard",len(r),tails(r,1))
print("done")
```

## 2. CONDITIONAL / PARTIAL / NUMERIC

**Open universal implication (P4 (37)).** For arbitrary inputs at the printed tower with $|A+B|\le ab/X$, produce a multiplier-only decision tree and retained pairs satisfying 006 with $W_0\ge4cP_*/(3X)$, or give a different proof of strict growth. The decoder proves only what follows **if** the certificate exists. The minimum missing estimate for the uniform version is $\sum_{D,x}(r_D(x)-\kappa)_+\le ac/8$ at some affordable depth with $1\le\kappa\le3X/(4P_*)$. A feasible one-leaf dual charging $1/|A'|$ per output only upper-bounds the mass by $|A'C|/|A'|$ and cannot supply the desired lower bound.

**Scope of the extension.** For 011 no theorem extracts bounded-coordinate presentations from arbitrary sum failure. Even the separated blocks need not have such presentations. Neither 013 nor small-$N$ controls decide (39) at the printed tower. The finite checks in 012 do not certify the projection estimates, the tower or the universal statement. The immediate promotion gate for the new paper arguments is a blind second-lineage proof audit, especially simultaneous avoidance and the exponent budget in 009–011.

## 3. HUNCHES & UNEXPLORED BRIDGES

**P4 (39), restricted to large sizes · [conjecture | unchecked | class] · exec: false.** For arbitrary starts as in 011 with $N=m^t\ge T_9(10^9t^2+d)$, is the single-leaf tail at $\lceil\sqrt m\rceil$ at most $N^2/8$? The exact grid obstruction below uses small $m$. A stronger sufficient intermediate goal is mixed energy $\le N^2\lceil\sqrt m\rceil/2$ by 008. This need not be necessary. A possible test is to separate block pairs supporting many coincident ratios from pairs with only formal coincidences. When the starts satisfy no nonzero quadratic-or-lower integer relation of coefficient size $\le4(L+1)^2$, cross-multiplication forces polynomial identity and hence only diagonal repetitions, by distinct monic linear factors. The unresolved case is many local relations with no cheap common presentation. P4's multivariate height idea is thereby paid for only in the bounded-coordinate regime.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

### 013 · Reviewer counterexample to all-size (39) · [counterexample | unchecked | class]

**PROVED-FULL · exec: false.** P4 lines 613–635 pose a conjecture. Under the explicit family conditions at lines 589–606 alone it is false. If the opening tower convention is inherited, the following is an excluded control only.

Take $m=2,\ t=7,\ N=128,\ L=4,\ J=32,\ \kappa=2$. For any integer $D\ge133$, put
\[
 U=\{D2^i3^j:0\le i<8,\ 0\le j<4\},\quad
 M_u=u-1,\quad A=U+\{0,1,2,3\},\quad B=[1,128],\quad C=A^{-1}.
\]
Sorted gaps are at least $D>N+L$. The sum size is $32\cdot131=4192<8192=ab/X$. The $32^2$ ordered centre pairs have at most $15\cdot7$ ratios, by exponent differences. Their excess over capacity two is at least $1024-210=814$.

Let $u,v$ range independently over the $7\cdot3$ centres with $i<7,j<3$. For each offset pair $(a,b)\in\{(1,0),(0,1),(1,1)\}$ take the three ordered pairs
\[
                 (k u+k a,\; k v+k b),\qquad k=1,2,3 .
\]
All are in $A^2$ since $2u,3u,2v,3v\in U$. Each triple gives one common ratio. These triples are disjoint as sets of ordered pairs and avoid the centre pairs. Unique block membership recovers the offsets, their maximum recovers $k$, and division recovers $u,v$. Excess is superadditive on merging loads, so no distinctness of the different triples' ratios is required. Consequently
\[
 \mathcal T_2\ge814+3\cdot21^2=2137>2048=N^2/8.
\]
The exact AWS total at $D=133$ is 2362, product size 11195. The product alternative itself holds. With $m=2$ the $4\times4$ grid at $t=6,D=69$ gives 510 versus budget 512, and the $8\times8$ grid at $t=8,D=261$ gives 11318 versus 8192. With $m=4,t=5,D=1033$ the $16\times8$ grid gives 148142 versus 131072. These controls use (38) exactly. They establish neither an $m\to\infty$ counterfamily nor a violation above the tower. Changing $\kappa$, refining leaves or allowing nonuniform weights remains available.

### 014 · Reviewer separation from earlier ranges and common deletion · [counterexample | unchecked | class]

Take $F=\mathbb Q,d=1,t\ge2$ at the cutoff and R with $m=N$, $\alpha=(N!)^N$. Write $a_i=\alpha+i=i(\alpha/i+1)$. Every prime $\le N$ divides $\alpha/i$, so each factor $\alpha/i+1>1$ has a prime $p_i>N$ dividing no other $a_j$ (subtract). These private valuations are the coordinate vectors, giving independence. All ratios are compatible. This escapes the one-prime $S$-unit condition. In any rescaling of $A$ to $S$-integers the scaling factor has nonnegative outside orders because consecutive entries have gcd one. Choose an entry coprime to the possible single prime in $S$. Its outside norm after rescaling is at least $\alpha+1$, still so after multiplying by any rescaled $S$-integral member of $C$. This exceeds the §1.13 log budget after taking logs, since $\log\alpha\ge N\lfloor N/2\rfloor\log(N/2)$. The valuation vectors of $C$ are negatives of coordinate vectors. A geometric coset meets at most two, and a translated multiplicative box containing all needs at least $N-1$ generators by affine dimension. This defeats the R6a density and cover prices and R6e's $8P_*\le X$.

At **every** allowed depth, output 1 uses every multiplier. At a finite place at most one entry has order $>w$, since two such entries differ by less than $N$. Thus there are at most $w+3$ bins. The real place has at most two since the magnitude ratio is below 2. These bounds cover arbitrary absolute values on $\mathbb Q$. Indeed if all positive integers have modulus at most 1, the binomial expansion of powers gives the ultrametric inequality by taking roots, and Bézout allows at most one prime below 1. Otherwise expanding $b^k$ in base $a\ge2$ gives $|b|\le\max(1,|a|)^{\log_a b}$ after taking $k$th roots, for every integer $b\ge2$. Swapping the bases gives the same ordinary power on all integers with exponent at most 1 by the triangle inequality. The same bin counts hold on reciprocals.

Hence every adaptive untrimmed cover has $W_0\le(w+3)^s<P_*<4cP_*/(3X)$. In §1.1 full compatibility makes $R_C$ the number of occupied joint bins, with the same failure. This is a dense obstruction to **untrimmed** capacity. In contrast, $\alpha>N^2$ forces equality of both integer coefficients in the affine ratio identity of 005, so only 1 repeats. The single-leaf $\kappa=1$ optimum is $N-1\le N^2/8$, and even this stronger weight target works. A common retained $A'$ with capacity one could keep only one entry because of output 1. At $N=8,\alpha=100$ the counts are 57 ratios, seven deleted pairs versus budget eight, and at least 56 common-deletion pairs. This refutes interchanging the two trimming conventions.

### 015 · N1, P4 lines 641–674 · [counterexample | unchecked | class]

For even $N\ge16$, $t\ge2$, let $L=N/2$, $A=[1,L]\cup(M+[1,L])$ for integer $M>2N$, $B=[1,N]$, $C=A^{-1}$. The two disjoint sum intervals have total size $3N-2<N^{2-1/t}$. After deleting at most $N/8$ inputs each block retains more than $\lceil L/2\rceil$ points, hence consecutive entries. A containing progression would have step $\delta=1/r$ with nonzero integral $r$, so index diameter $\le N$ implies physical diameter $\le N$. The cross-block distance is at least $M+1-L>N$. At $N=16,M=33$ the sum has size 46 and each block retains at least six entries. This persists above the tower. The two-piece cover still works there.

### 016 · N2, P4 lines 676–692 · [counterexample | unchecked | class]

For $k\ge0$, $(3+2\sqrt2)^k=x_k+y_k\sqrt2$ gives distinct integral pairs of norm one, starting with $(1,0),(3,2),(17,12)$. There cannot be a uniform bound solely by degree and norm on such fibres. This does not contradict the univariate root count in 001 or the finite priced house and bin count in 010.

### 017 · N3, P4 lines 694–708 · [counterexample | unchecked | instance]

Over $\mathbb Q$ with $d=1,\ N=2,\ t=3$, take $A=B=C=\{1,2\}$. Both cardinalities are 3 and $27<32$ gives $3<4/2^{1/3}$. This refutes deleting the size condition, without showing the tower is optimal. At $N=1$ both singleton outputs already meet their thresholds with equality and miss strictness.

### 018 · N4, P4 lines 710–754 · [counterexample | unchecked | finite_test]

**EXACT-COMPUTED · exec: true** for the product count in 012. With $A=C=\{\pm1,\ldots,\pm256\}$, $B=[1,512]$, $t=3$, $N=512$, the sum size 1024 is below 32768 and the product size 35336 above it. For any $x$, $y=-x,z'=-z$ supplies 512 triples. For $z\ne\pm x$, $(y,z')=(z,x),(-z,-x)$ give 1020 further distinct triples. Thus all degrees exceed $cX/4=1024$. This reproduces `CLM-W22-P6-018` and only defeats cutoff-free necessity.

## 5. DO-NOT-REDO & KILL CRITERIA

- **A.** If a proof ends at the decoder, require actual weighted pair loss and capacity per leaf/output. If it insists on untrimmed weights or silently substitutes common deletion, use 014.
- **B.** If a covering argument forces one progression after common deletion, use 015. If it simply counts the displayed blocks, check alternative covers as in 011.
- **C.** If specialization preserves just one allowed root at a time, or counts unpowered column defects as simultaneous avoidance, use 009's repeated-root test. If norm alone prices all candidates, use 016.
- **D.** If (39) is claimed for every size, apply 013. If it is claimed only at the printed tower, require a large-size proof or a counterexample satisfying that cutoff. Do not discard nonuniform weights.
- **E.** If equality is lost in a strict alternative, if zero is passed to the product input, or if the tower parameter changes without proof, withhold whole-file credit. Keep 017–018 below the cutoff.

**Blind-audit priority.** First independently attack 009–011, especially the inequations, denominator growth, ideal chain and $T_4$ rank price, with the short path bound 008. Second, reconstruct P's $6h^2e$ and $37/100$ costs and check 013's disjoint triples and 014's all-depth separation. Then check R, the descent and the $1/8$ decoder. One distinct lineage is needed. Keep any replacement at one lineage pending its own review. No global kill or gate claim. The coordinator should carry the scoped 013–018 findings into the errata row at landing. Tracked ledgers were outside this review's write scope.

**EE Feedback** · The live pack found Coach 06's compatible units, W22-P6's signed degree witness and the earlier descent immediately.
The adaptive-tree card was absent from the top established hits and the errata excerpts were truncated. Fetch the tied Row 19 cards together.

### Claim cards for coordinator pinning

Every raw card uses the requested first-pass `status` and `verified_families`. `tools/claims.py` treats `unchecked` as its middle axis and uses a separate closed set of register dispositions. For native validation use `status = register_status` on a copy of each card, retaining the unchanged `three_axis` and `audit_families`. A `refuted` register disposition identifies the failed target in `kills`, never an independent audit of its witness. No card is ingested. The report is untracked, so there is no source commit or immutable Git span yet. `source_lines` points into this report, and `proof_span` remains null.

```claim-json
{"id":"CLM-W23-P4-001","rev":1,"rows":[19],"bin":1,"wall":"O","title":"P · Height forced by an actual product collision","three_axis":"[theorem | unchecked | class]","status":"unchecked","verified_families":["Astra"],"register_status":"qualified","exec":false,"hypotheses_tex":"Characteristic zero, $t\\ge1,\\ h=2t,\\ N\\ge T_2(1600t^4)$, $A=\\beta(\\alpha+I)$ with $\\beta\\ne0,\\ \\varnothing\\ne I\\subseteq[1,L]\\cap\\mathbb Z,\\ L\\le N$, $0\\notin A,C$, $a=|A|,\\ 1\\le c=|C|\\le N$.","statement_tex":"Every ordered $h$-fold product has load at most $N^{37/100}$. Thus $|A^{(h)}|\\ge a^hN^{-37/100}$ and $|AC|\\ge ac^{1-1/h}N^{-37/(100h)}\\ge acN^{-137/(200t)}>acN^{-1/t}$.","open_gap_tex":"Arbitrary additive index span remains outside P.","constants_exact":["1600t^4","37/100","137/(200t)"],"scope_counterexample":"The nonmonic root of $4T^2+13T+11$ tests the signed norm factor. Zero kills the divisor count.","next_target":"Audit the integer leading coefficient, conjugate exponent and prime split.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[25,48],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P4-002","rev":1,"rows":[19],"bin":1,"wall":"O","title":"P prime and D-P · Cover and full progression descent","three_axis":"[theorem | unchecked | class]","status":"unchecked","verified_families":["Astra"],"register_status":"qualified","exec":false,"hypotheses_tex":"Row 19 ThreeSets hypotheses, $t=n+1,\\ X=N^{1/t}$, $A$ covered by $J\\le\\sqrt X$ affine progressions of integer lengths at most $N$. For ManyTerms take a nonempty full affine progression, $H\\ge2$.","statement_tex":"$|AC|>ac/X$. For full progressions including zero in the many-term clause the printed multiplier $T_9(10^9H^4t^2+d+1)$ suffices.","open_gap_tex":"No universal extraction of the given cover.","constants_exact":["10^9H^4t^2+d+1"],"scope_counterexample":"Equality at the cover budget is allowed. Sparse subsets need their own index-length check.","next_target":"Check the internal double tower at doubled parameter and the surviving length.","requires":["CLM-W23-P4-001","CLM-W23-P4-003"],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[50,54],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P4-003","rev":1,"rows":[19],"bin":1,"wall":"O","title":"D · Exact descent to the conjunction","three_axis":"[equivalence | unchecked | universal]","status":"unchecked","verified_families":["Astra"],"register_status":"qualified","exec":false,"hypotheses_tex":"Literal Row 19 with unrestricted number fields of degree $\\le d$, $H\\ge2$, $t=n+1$ and nonempty input of size $m$.","statement_tex":"Statement is equivalent to ThreeSets. Applying the latter at $q-1,\\ q=H(H-1)t$ gives $m^{H-1/t}\\le T_9(10^9H^4t^2+d+1)\\max(S_H,P_H)$ including zero.","open_gap_tex":"ThreeSets is not established universally.","constants_exact":["H(H-1)t","10^9H^4t^2+d+1"],"scope_counterexample":"The adjacent ratios may occur at different indices. The all-zero singleton is separate.","next_target":"Keep the exact overhead when testing new first-input classes.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[56,60],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P4-004","rev":1,"rows":[19],"bin":1,"wall":"O","title":"T · Exact cost of pair deletion","three_axis":"[equivalence | unchecked | universal]","status":"unchecked","verified_families":["Astra"],"register_status":"qualified","exec":false,"hypotheses_tex":"Nonempty finite $A,C$ in the multiplicative group of a field, leaves partitioning $C$, integer $\\kappa\\ge1$, $w_z=1/\\kappa$, separate nonempty retained sets $A_z$.","statement_tex":"For $r_D(x)=|\\{z\\in D:x/z\\in A\\}|$ minimum deleted pairs equal $\\mathcal T_\\kappa=\\sum_{D,x}(r_D(x)-\\kappa)_+$. The weighted loss condition is equivalent to $\\mathcal T_\\kappa\\le ac/8$.","open_gap_tex":"Affordable uniform capacity still requires a bound on the tail.","constants_exact":["ac/8"],"scope_counterexample":"Reserve one common nonzero first coordinate. A common retained set is a different problem.","next_target":"Find a tail estimate on actual outputs with the leaf cost included.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[62,64],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P4-005","rev":1,"rows":[19],"bin":1,"wall":"O","title":"R · Reciprocal affine progressions","three_axis":"[theorem | unchecked | class]","status":"unchecked","verified_families":["Astra"],"register_status":"qualified","exec":false,"hypotheses_tex":"Characteristic zero, $A=B=\\alpha+[1,m]$, $0\\notin A$, $C=A^{-1}$, one leaf.","statement_tex":"The load of 1 is $m$, yet $\\mathcal T_{17}<m^2/8$ and $|AC|>m^2/10$. The mass $m/17$ suffices at $m=N$ above the printed cutoff with depth one.","open_gap_tex":"Several unconstrained block starts are not covered.","constants_exact":["17","m^2/8","m^2/10"],"scope_counterexample":"Signed ratios require both signs. The irrational shift has only diagonal repetitions.","next_target":"Audit the signed shell count and the triangular area.","requires":["CLM-W23-P4-004"],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[66,74],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P4-006","rev":1,"rows":[19],"bin":1,"wall":"O","title":"C · Trimmed product decoder","three_axis":"[implication | unchecked | class]","status":"unchecked","verified_families":["Astra"],"register_status":"qualified","exec":false,"hypotheses_tex":"Row 19 sum failure, depth $s\\ge1$ with multiplier-prefix choices only, $h=2t,\\ N>(16s)^{2h},\\ K=2h^{16h},\\ M=1+\\lceil10K\\ln N\\rceil,\\ P_*=(8sh^2M^3)^s$. Nonnegative weights of mass $W_0>0$, weighted deletion at most $aW_0/8$, retained leaf/output load at most one.","statement_tex":"$|AC|>3aW_0/(4P_*)$, so $W_0\\ge4cP_*/(3X)$ suffices even at equality.","open_gap_tex":"Existence in general remains a premise.","constants_exact":["16s","8sh^2M^3","4cP_*"],"scope_counterexample":"Sampling after retention need not preserve independent uniform first inputs.","next_target":"Prove a weighted tail estimate before using the decoder.","requires":["CLM-COACH06-001"],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[76,84],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P4-007","rev":1,"rows":[19],"bin":1,"wall":"O","title":"B · Strict endpoints and degree test","three_axis":"[implication | unchecked | universal]","status":"unchecked","verified_families":["Astra"],"register_status":"qualified","exec":false,"hypotheses_tex":"Finite nonempty $A,B,C$ in characteristic zero, $0\\notin A,C,\\ X>1$. Let $d_C(x)$ count ordered collisions $xz=yz'$ with $y\\ne x$ and $z,z'\\in C$.","statement_tex":"Sum failure implies $a,b>X$ and $(a-X)(b-X)\\ge X(X-1)$. If $X>4$ and at least half of $A$ has $d_C(x)\\le cX/4$, then $|AC|\\ge ac/(2+X/2)>ac/X$.","open_gap_tex":"The converse without the tower is false.","constants_exact":["X(X-1)","2+X/2"],"scope_counterexample":"At four the numerical comparison is equality. At $n=0$ the sum always wins above the cutoff.","next_target":"Separate degree sufficiency from existence.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[86,90],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P4-008","rev":1,"rows":[19],"bin":1,"wall":"O","title":"Review · From ordered product multiplicity to mixed energy","three_axis":"[theorem | unchecked | universal]","status":"unchecked","verified_families":["Astra"],"register_status":"qualified","exec":false,"hypotheses_tex":"Nonempty finite subsets $A,C$ of an abelian group, integer $p\\ge1$ and maximum ordered $p$-fold product multiplicity $U_p$ of $A$.","statement_tex":"$E(A,C)\\le ac(cU_p)^{1/p}$. A cover of $A$ by $J$ pieces with this same multiplicity bound costs a factor $J$. Interchanging sides is allowed. For the P prime cover on either side, $E/(ac)\\le X^{337/400}$ at the printed cutoff.","open_gap_tex":"No uniform estimate for arbitrary sets without multiplicity control.","constants_exact":["337/400"],"scope_counterexample":"Whole finite groups attain equality with a large multiplicity loss.","next_target":"Check the Gram path endpoints and the cover cost.","requires":["CLM-W23-P4-001"],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[92,106],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P4-009","rev":1,"rows":[19],"bin":1,"wall":"O","title":"Review · Bounded specialization preserving all product equalities","three_axis":"[theorem | unchecked | class]","status":"unchecked","verified_families":["Astra"],"register_status":"qualified","exec":false,"hypotheses_tex":"At most $N$ distinct nonzero values in characteristic zero on $r\\ge1$ common generators, $u=\\sum_{j=1}^r m_{uj}\\theta_j$ with $|m_{uj}|\\le N$. Integers $N,p\\ge2$, $B_0=16(p+r+1)^2,\\ B_{i+1}=B_i^{10},\\ P=B_r,\\ K_0=(10P^{r+2})^{r+2}$.","statement_tex":"There is an injection into nonzero algebraic integers in one field of degree $\\le K_0$ and house per value $\\le N^{K_0}$ preserving every ordered $p$-fold product equality forward.","open_gap_tex":"Unbounded coordinate complexity has no such price here.","constants_exact":["16(p+r+1)^2","10P^{r+2}"],"scope_counterexample":"The double root at 1 and simple root at 2 with both forbidden defeat unpowered dimension counts.","next_target":"Blindly rederive the minor and common-denominator bounds.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[108,138],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P4-010","rev":1,"rows":[19],"bin":1,"wall":"O","title":"Review · Model divisors with dyadic unit separation","three_axis":"[theorem | unchecked | class]","status":"unchecked","verified_families":["Astra"],"register_status":"qualified","exec":false,"hypotheses_tex":"Presentations and constants of 009, $y=\\log_2\\log_2N\\ge100K_0^6$.","statement_tex":"The largest original ordered $p$-fold product multiplicity is $\\le N^{1/4}$. For a model output of absolute norm $D$ in degree $e$, at most $\\tau(D)^e$ ideals can occur.","open_gap_tex":"The rank budget is still required.","constants_exact":["100K_0^6","1/4"],"scope_counterexample":"Pell units defeat a pure norm-fibre count. The model also bounds conjugate moduli.","next_target":"Audit the ideal chain, unit quotient and binary logarithmic cost.","requires":["CLM-W23-P4-009"],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[140,155],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P4-011","rev":1,"rows":[19],"bin":1,"wall":"O","title":"Review · Bounded additive coordinates at the printed tower","three_axis":"[theorem | unchecked | class]","status":"unchecked","verified_families":["Astra"],"register_status":"qualified","exec":false,"hypotheses_tex":"Row 19 ThreeSets inputs, $t=n+1,\\ v=10^9t^2+d,\\ X=N^{1/t}$. Either $A$ or $C$ consists of integer linear combinations of $r\\le T_4(v)$ common elements with coefficients bounded in modulus by $N$.","statement_tex":"$E\\le acX^{5/16}$, $|AC|\\ge acX^{-5/16}>ac/X$ and $\\mathcal T_{\\lceil\\sqrt X\\rceil}\\le ac/(4X^{3/16})\\le ac/8$. This proves (39) at the tower for starts with one fewer generator. The same product bound at the descent parameters suffices for ManyTerms when the nonzero part has the corresponding presentation.","open_gap_tex":"Arbitrary block starts and arbitrary sum failure are open.","constants_exact":["T_4(v)","5/16","3/16"],"scope_counterexample":"Starts $jD$ require just two generators with the offsets. Superincreasing starts can exceed the rank budget.","next_target":"Test the tower calculation and extension to many local presentations.","requires":["CLM-W23-P4-003","CLM-W23-P4-004","CLM-W23-P4-008","CLM-W23-P4-009","CLM-W23-P4-010"],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[157,174],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P4-012","rev":1,"rows":[19],"bin":1,"wall":"O","title":"AWS · Exact reciprocal and signed controls","three_axis":"[theorem | unchecked | finite_test]","status":"unchecked","verified_families":["Astra"],"register_status":"qualified","exec":true,"hypotheses_tex":"For $2\\le m\\le25,-20\\le p_0\\le20,1\\le q_0\\le8$ exclude zeros from the progressions by omitting the entire affected instance. Test $\\kappa=2,5,17$. Use the grids in 013 and the signed instance in 018.","statement_tex":"The rational tail bound and $10|AC|>m^2$ hold on the given grid. At $m=2,t=7,D=133$ the two-prime grid has 11195 ratios and excess 2362. The signed instance has 35336 products.","open_gap_tex":"Finite computations cannot decide tower-scale universality.","constants_exact":["11195","2362","35336"],"scope_counterexample":"The adjacent smaller exponent grid gives 510 against budget 512.","next_target":"Reproduce from the embedded independent integer and fraction code.","requires":[],"kills":[],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[176,287],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P4-013","rev":1,"rows":[19],"bin":4,"wall":"O","title":"Review · Small multiblock obstruction to (39)","three_axis":"[counterexample | unchecked | class]","status":"unchecked","verified_families":["Astra"],"register_status":"refuted","exec":false,"hypotheses_tex":"$m=2,t=7,N=128,D\\ge133$ integral, $U=\\{D2^i3^j:0\\le i<8,\\ 0\\le j<4\\}$, $A=U+[0,3],B=[1,N],C=A^{-1}$.","statement_tex":"$|A+B|=4192$ and the one-leaf excess at $\\kappa=2$ is $\\ge2137>2048=N^2/8$.","open_gap_tex":"Printed-tower and growing-block-length formulations remain open.","constants_exact":["4192","2137","2048"],"scope_counterexample":"The first entries of the blocks lie on the grid. The starts are one less.","next_target":"Seek an obstruction with growing length or prove a tower-scale tail.","requires":[],"kills":[{"target":"Equation (39) at every size under (38) alone","instance":"The eight by four grid at block length four","keeps":"Separated positive starts, balance, actual sum failure, reciprocal multipliers","drops":"The tower and any large-block-length assumption"}],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[301,320],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P4-014","rev":1,"rows":[19],"bin":4,"wall":"O","title":"Review · Dense failure of untrimmed and common-set requirements","three_axis":"[counterexample | unchecked | class]","status":"unchecked","verified_families":["Astra"],"register_status":"refuted","exec":false,"hypotheses_tex":"$F=\\mathbb Q,d=1,t\\ge2$ at the tower, $A=B=(N!)^N+[1,N]$, $C=A^{-1}$, $w=\\log_2N$.","statement_tex":"Every untrimmed multiplier tree of depth $s\\ge1$ has $W_0\\le(w+3)^s<4cP_*/(3X)$. Yet independent pair deletion at capacity one costs exactly $N-1\\le N^2/8$, versus $N(N-1)$ for common deletion.","open_gap_tex":"This does not disprove trimmed existence.","constants_exact":["(w+3)^s","N(N-1)"],"scope_counterexample":"The product 1 is represented by every multiplier. Private primes exclude the small-support hypotheses.","next_target":"Check all absolute values and the cost of independent reservations.","requires":["CLM-W23-P4-004","CLM-W23-P4-005"],"kills":[{"target":"Mandatory untrimmed cover even on dense reciprocal intervals","instance":"The factorial shift at full cutoff","keeps":"Sum failure, all ratios compatible and one affine piece","drops":"Permission to discard a small mass of individual pairs"}],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[322,328],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P4-015","rev":1,"rows":[19],"bin":4,"wall":"O","title":"N1 · No single short progression after common trimming","three_axis":"[counterexample | unchecked | class]","status":"unchecked","verified_families":["Astra"],"register_status":"refuted","exec":false,"hypotheses_tex":"Even $N\\ge16$, $t\\ge2$, $L=N/2$, integer $M>2N$, $A=[1,L]\\cup(M+[1,L])$, $B=[1,N],C=A^{-1}$.","statement_tex":"$|A+B|=3N-2<N^{2-1/t}$. Deleting $\\le N/8$ entries cannot put the rest in a single progression of index diameter $\\le N$.","open_gap_tex":"Two pieces are enough here.","constants_exact":["3N-2","N/8"],"scope_counterexample":"At 16 at least six entries per block remain.","next_target":"Allow multiple pieces and price their union.","requires":[],"kills":[{"target":"Forced single progression core","instance":"Two distant equal intervals","keeps":"Sum failure even beyond the cutoff and common deletion up to one eighth","drops":"Several independent progression pieces"}],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[330,332],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P4-016","rev":1,"rows":[19],"bin":4,"wall":"O","title":"N2 · Norm-only multivariate count fails","three_axis":"[counterexample | unchecked | class]","status":"unchecked","verified_families":["Astra"],"register_status":"refuted","exec":false,"hypotheses_tex":"$k\\ge0$, $x_k+y_k\\sqrt2=(3+2\\sqrt2)^k$.","statement_tex":"These are infinitely many distinct integral pairs with $x_k^2-2y_k^2=1$.","open_gap_tex":"This permits finite bounds with additional house control.","constants_exact":["2y_k^2=1"],"scope_counterexample":"The univariate root bound remains valid.","next_target":"Retain unit separation and a priced height bound.","requires":[],"kills":[{"target":"Uniform finite multivariate norm fibres","instance":"Pell powers","keeps":"Integral coordinates, degree two and one fixed norm","drops":"A bounded house or embedding bins"}],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[334,336],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P4-017","rev":1,"rows":[19],"bin":4,"wall":"O","title":"N3 · Cutoff-free disjunction fails","three_axis":"[counterexample | unchecked | instance]","status":"unchecked","verified_families":["Astra"],"register_status":"refuted","exec":false,"hypotheses_tex":"$F=\\mathbb Q,\\ N=2,\\ t=3,\\ A=B=C=\\{1,2\\}$.","statement_tex":"$|A+B|=|AC|=3<4/2^{1/3}$.","open_gap_tex":"No lower bound on the necessary tower height follows.","constants_exact":["4/2^{1/3}"],"scope_counterexample":"At one even singleton equality misses both strict alternatives.","next_target":"Retain a quantitative size condition.","requires":[],"kills":[{"target":"ThreeSets with no size cutoff","instance":"Two-element interval","keeps":"Characteristic zero, size caps and nonzero inputs","drops":"The printed tower"}],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[338,340],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-P4-018","rev":1,"rows":[19],"bin":4,"wall":"O","title":"N4 · Half-degree necessity without cutoff fails","three_axis":"[counterexample | unchecked | finite_test]","status":"unchecked","verified_families":["Astra"],"register_status":"refuted","exec":true,"hypotheses_tex":"$t=3,\\ N=512,\\ A=C=\\{\\pm1,\\ldots,\\pm256\\},\\ B=[1,512]$.","statement_tex":"$|A+B|=1024<32768<35336=|AC|$, while $\\min d_C=1532>1024=cX/4$.","open_gap_tex":"This leaves the thresholded degree assertion open.","constants_exact":["35336","1532"],"scope_counterexample":"The product grows strictly even though no degree qualifies.","next_target":"Keep the degree implication one-way.","requires":["CLM-W23-P4-012"],"kills":[{"target":"Cutoff-free necessity of the half-degree condition","instance":"Signed interval at 512","keeps":"Sum failure, X above four and strict product growth","drops":"The tower cutoff"}],"aliases":[],"proof_path":"attacks/wave-23/astra63_w23_triage_p4.md","source_lines":[342,344],"proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```

```yaml
completion_record:
  proved: "[theorem | unchecked | class] P gives strict product growth for affine subsets of index length at most N against any nonzero C at its double tower. At the printed tower in Row 19, either product input with integer coefficients at most N in absolute value on at most T_4(10^9 t^2+d) generators gives E <= ac X^(5/16) and a sufficient one-leaf tail. [equivalence | unchecked | universal] ThreeSets implies the exact ManyTerms clause and is equivalent to Statement."
  open_assumptions: "For unrestricted inputs under sum failure obtain sufficiently large retained weight at the priced depth or another proof of strict product growth. No whole-file or kernel verification."
  hunches: "The one-leaf square-root tail for arbitrary separated block starts above the tower remains open beyond bounded coordinate presentations."
  refuted: "Equation (39) under (38) alone at m=2 and t=7. Untrimmed and common-deletion requirements even on a dense reciprocal family. N1 single core, N2 norm-only fibres, N3 cutoff removal and N4 cutoff-free degree necessity."
  do_not_redo: "If a uniform statement extends to every size, test the shifted two-prime grid. If common trimming or raw capacity is demanded, test the dense factorial shift. Keep joint forbidden-root tests and unit bins."
  gate_c_delta: "0/6 kernel anchors, 0/41 kernel files, 0/41 inclusive paper files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "HIGH — the bounded-coordinate extension controls energy and supplies trimming on either side of the product, beyond the single-progression cover."
  audit_needed: "Blind distinct lineage on 008 through 011, P constants, the 013 scope and the 014 separation. No inherited family credit."
  next_attack: "At the printed cutoff, bound the contribution of coincident ratios across blocks that have many local quadratic relations but no cheap joint integer presentation."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_triage_p4.md — final whole-file digest supplied separately in the handback to avoid self-reference"
    verifier: "Embedded audit.py including final LF ae56eb8743af92705af2a44824001a1b7eac04b70e8c3fb213c9765aceaf2627"
    inbox: "P4 response 179fd9a06af6f7af2793f13c072875c80eae27596e6eeefe20fa3a93363bcc97"
```
