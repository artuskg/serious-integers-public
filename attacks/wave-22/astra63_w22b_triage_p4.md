# Wave 22B P4 · Row 18, many places

**SURVIVES-FOR-CROSS-FAMILY-AUDIT.** The flag theorem survives over every number field. Its original inclusive boundary is sound. A further strict local estimate below includes equality even at the improved threshold. The submission does not settle the remaining large-deficit case or Row 02.

**Reviewer results.** For the entire fixed-prime family $x=(2^a,-3^b)$, $T=\{2,3\}$, weak entry forces $h<2^{4096}(n+1)^8$. This gives a subexponential loss bound and excludes strict entry even with moving index. In contrast, at the same three places in rank five both entries can hold with $\Delta>h-\log8$ and a height-zero normal. Moving the two primes in rank two defeats uniform subexponential loss if strict entry is dropped. These distinctions matter for the next attack.

**Gate C delta 0/6 anchors, 0/41 files. Gate D delta 0/6 anchors, 0/41 files.** No new paper closure, kernel receipt or trusted import. [Ledger](../../STRENGTH_LEDGER.md) baseline Gate C kernel 1/6 and 1/41, Gate C paper 1/6 and 3/41, Gate D 0/6 and 0/41. No Lean build or Bedrock use.

**Evidence policy.** Web 6 Pro and Astra count as **one lineage**. All new paper arguments, including reviewer additions, are `unchecked` for independent reliance and `exec: false`. The finite replay alone is `exec: true`. Numbers abbreviate `CLM-W22B-P4-NNN`. The response made no execution claim. §§1–5 distinguish complete implications from their open premises.

| Read-only source | Bytes | SHA-256 |
|---|---:|---|
| Wave 22B P4 prompt | 25,739 | `aa039df79c9b27f4b091b1aa252068c0fd755e0ef75053d13874db7db6da5523` |
| Wave 22B P4 response, 85m 5s | 39,366 | `0fe4e41e13d51100bd6dabc4d515e8f429bf866c0336158b65ba5687473bb41f` |
| [EffectiveSubspace.lean](../../statements_only/statements_only/EffectiveSubspace.lean) | 2,929 | `6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7` |
| [AbcInequalityRationals.lean](../../statements_only/statements_only/AbcInequalityRationals.lean) | 926 | `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` |

The prompt basename on disk omitted one underscore. The digest resolves it uniquely. Both Lean blocks match the archive members, the prompt snapshot `d08d79d9` and the review snapshot `0792d503` byte for byte. Original tar digest `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. No placeholder theorem is an input.

**Prior scope.** The [active errata](../wave-20/ACTIVE_ERRATA.md#L354) confirm [R5a, R5b and R5c](astra63_w22_triage_p4_p5.md#L148) at two families. Count places, with complex weight two in the products only. Preserve labelled singleton cuts even for identical bases. R5a handles at most two places, R5c rules out constant loss at three, R5b retains the abc hypotheses. See also errata lines 102, 111, 179, 265, 362 and 374 for the cutoff gap, projection failures, small-height guard, conic and [Repair 4](../wave-21/fable52_w21_foundational_epoch5_r1.md#L26). The all-rank computable threshold of `CLM-W1-001` does not establish the printed bound. During review the live register at `576429e2` marked the composite `CLM-W21-E5R1-002` refuted as written for a separate matrix sign. [Line 374](../wave-20/ACTIVE_ERRATA.md#L374) retains the prose repairs. The box result below is independently recomputed and does not rely on that card.

## 1. LOAD-BEARING PROVED

PROVED-FULL for the stated classes or implications only. All proof dependencies needed below are explicit. Response line references start at 1.

### 001 · F1, lines 1–216 [theorem | unchecked | class]

**Literal target.** Take any naturals $r,R,n$, $r\ge2$, any number field $K$ of degree $d$, the global labelled list $L$, finite set $T$, selectors and nonzero $x$ of lines 61–68. Each selected frame at infinity and on $T$ is independent, so $R\ge r$. Selectors elsewhere have no constraint. Put $N=n+1$, $S=\infty\cup T$, $a_v=1$ except $a_v=2$ at complex places, and $|z|_v=(Nv)^{-\operatorname{ord}_v z}$ at finite places. Then
\[
 h=h(x)=d^{-1}\sum_v a_v\log\|x\|_v,\quad H_0=\max_j h(1,L_j),\quad
 E_r=[16(r+R+1)]^{3r+70}(d+1)^7 N^6
 (\lfloor\log_2((d+1)N)\rfloor+1)^7,\quad S_r=2^{E_r}.
\]
The norms are sup norms. Equality passes the product and normal tests. Equality in the height test fails the hypothesis, so its exact complement is a non-strict upper bound. The archive's `relativeLogHeight` is a product, `affineHeight` on $x,y$ is projective and only forms adjoin 1. The last argument of `singleBound` is $n$. With $\Sigma=\sum_{v\in T}\log Nv$, the entries and conclusion are
\[
 \mathrm{LHS}\le e^{-(r+1/N)dh},\qquad
 h>S_r(1+H_0+\log|\mathrm{disc}\,K|+\Sigma),\qquad
 0\ne y\in K^r,\ yx=0,\ h(y)\le 4^r(r+1)^2(1+H_0).
\]
Never take a log of a zero evaluation. It immediately gives the selected nonzero row with $h(y)\le H_0$. Otherwise sort every frame by increasing $t_{vi}=|L_{vi}x|_v/\|x\|_v$. Write $F_{vi}$ for its first $i$ rows' span and $g_{vi}=\log(t_{v,i+1}/t_{vi})$. Define
\[
 \Delta=\min_{y\ne0}\sum_{v\in S,i<r} a_v g_{vi}(i-r{\bf1}_{y\in F_{vi}}),\quad
 B_f=r\log((r-1)!)+(r-1)^2H_0,\quad
 J_f=B_f+\log(r\,r!)+RH_0+\binom Rr(\log(r!)+rH_0),\quad J=J_f+(r-1)\log r .
\]

**Finding.** Under weak entry alone, $\Delta<dh/N-rdJ_f$ implies a normal with $h(y)\le B_f$. In particular $\Delta\le dh/N-rdJ$ suffices. Both the mechanism and the proposed slack were in the prompt. The submission verifies them.

* Choose a minimizing incidence pattern among the finitely many realized over $K$. Intersect the proper prefixes containing its line. An $i$-prefix is cut out by wedging with its $i$ independent rows. Each coordinate equation has coefficients equal up to signs to $i$-minors. At infinity use $i!$ times the product of maxima with 1 adjoined, at finite places use that product alone. Since $\sum_{v\mid\infty}a_v=d$, each equation has adjoined height at most $\log((r-1)!)+(r-1)H_0$. The intersection is nonzero. Complete independent equations to rank $r-1$ with coordinate equations, including the empty-pattern case. Signed cofactors give $y\ne0$ with $h(y)\le h(1,y)\le B_f\le r(r-1)^2(1+H_0)$ below the printed cap. Extra incidences can only lower the score, so $y$ still minimizes.
* Suppose $z=yx\ne0$. For the ordered matrix $A_v$, let $i_v$ be the first containing prefix. Put $p_v=\max(1,\|y\|_v)$ and $q_{jv}=\max(1,\|L_j\|_v)$. The row replacement determinants in Cramer's rule vanish for indices above $i_v$. Thus
\[
  |z|_v/\|x\|_v\le (r\,r!)^{[v\mid\infty]}p_v
  \prod_{j\in A_v}q_{jv}\ |\det A_v|_v^{-1}t_{v,i_v}.
\]
  Outside $S$ the bound is $p_v$. The $q$ cost summed over all used places is at most $dRH_0$ by nonnegativity and no duplicate within a frame. For each unordered labelled basis $A$, its inverse determinant cost on the places using it is at most $\sum_v a_v\log^+|\det A|_v^{-1}=d h(1,\det A)\le d(\log(r!)+rH_0)$ by the scalar product formula. Orders change only a sign. This handles scaled duplicates across frames, arbitrary denominators and nonprincipal ideals without clearing or descending.
* The product formula for $z$ gives $\mathcal R(y)=dh+\sum_{v\in S}a_v\log t_{v,i_v}\ge-dJ_f$. The local sum telescopes to $r\log t_{v,i_v}-\sum_i\log t_{vi}$. Zero gaps remove all tie dependence. Hence
\[
 -\log\mathrm{LHS}-rdh=\Delta-r\mathcal R(y),\qquad
 \text{weak entry}\ \Longrightarrow\ \Delta\ge dh/N+r\mathcal R(y)\ge dh/N-rdJ_f.
\]
  The original boundary has slack $rd(r-1)\log r$. This proof uses the residual for the constructed short representative. An arbitrary minimizing line need not carry its height bound.

### 002 · Reviewer endpoint improvement [theorem | unchecked | class]

**Equality at $J_f$ also suffices.** The response conservatively leaves it out (lines 170–171). In the infinite local estimate, $i_v<r$ already saves a summand. For $r\ge3$ each replacement determinant has bound $r^{r/2}$ times the same product by the Euclidean row norm bound. This is strictly below $r!$ since $\prod_{j=1}^r j(r+1-j)>r^r$. For $r=2$, equality in the factor 4 would require both $|\det(y,a)|=2p_v q_{av}$ and $|\det(y,b)|=2p_v q_{bv}$ for rows $a,b$. All relevant coordinates must saturate their maxima and the two products in each determinant must be opposite. Hence $a_1/a_2=b_1/b_2=-y_1/y_2$, impossible for a frame, including over $\mathbb C$. At least one infinite place exists, so $\mathcal R(y)>-dJ_f$ whenever $yx\ne0$. This proves the closed test
\[
 \boxed{\Delta\le dh/N-rdJ_f\ \Longrightarrow\ \exists y\text{ as in 001 under weak entry}.}
\]
No uniform positive extra margin is inferred from pointwise strictness.

**Boundary and exclusion.** Use $X,Y,Z,W=X+Y+Z$ at $x=(1,-1,H)$ with $H$ supported on $T$, infinity frame $X,Y,Z$, finite frames $X,Z,W$. For $H>1$, the positive second gaps sum to $2h$, the planes intersect in $X+Y$, $\Delta=-2h$, $\mathrm{LHS}=H^{-4}$. With $N=1,T=\{2,3\}$, $H=6^8=e^J$ or $H=2^8 3^6=e^{J_f}$ realizes equality in the corresponding diagnostic and weak entry. Strict entry fails. With $T=\{2\}$ and $H=2^{3S_3}$ the submitted point satisfies both entries because $3\log2>1+\log2$. Dropping $T$ leaves even the minimum at $H^{-2}$. Dropping weak entry is fatal already with $X,Y$, $x=(1,H)$, $T=\varnothing$, $\Delta=-h$, $\mathrm{LHS}=H^{-1}$, and $h$ arbitrarily large above both the cutoff and 144.

### 003 · Flags at three or more places [theorem | unchecked | class]

If a basis simultaneously splits the flags, summing its line indicators at each prefix gives $i$, hence $\Delta\le0$. We have $J\le4r^3R^r(1+H_0)$ by $\log(r!)\le r^2$ and $\binom Rr\le R^r$. Also $E_r>\log_2(4Nr^4R^r)$ since the latter is at most $2+N+4r+rR$. Thus strict entry implies $h>NrJ$ even discarding nonnegative discriminant and prime costs. This recovers the common-basis slice. R5a's smaller bound and labelled-circuit proof remain valid independently.

**Reviewer test beyond a common basis.** Use the preceding rank-three point, add $X-Z$ to the list, take $T=\{2,3\}$, $H=2^m$, $m=8S_3$ with $R=5$. Retain the frames at infinity and 2. At 3 use $X-Z,Y,X$. Since $m$ is a power of two at least 8, $2^m-1$ has order exactly one at 3 by reduction modulo 9. The extra first-line gap is $\log3$. Its line lies in neither of the two earlier planes, which therefore cannot both be coordinate planes of a basis containing that line. The old intersection has score $-2h+\log3$ and any other line has score at least $h-2\log3$. So $\Delta=-2h+\log3$, $\mathrm{LHS}=1/(3H^4)$, $8\log2>1+\log6$, and $X+Y$ works at cap 1024. For any larger finite $T$ add $X,Y,Z$ at the other primes and increase $m$ through powers of two to cover $\Sigma$. These additional frames have zero gaps. Section 4 gives a contrasting example outside 002.

### 004 · R1, lines 220–275 [equivalence | unchecked | class]

In rank two over any $K$ the normal line is generated by $(-x_2,x_1)$, of height exactly $h(x)$ by the product formula. At strict entry $h$ exceeds the cap $144(1+H_0)$, so a literal rank-two proof must exclude simultaneous entry.

For rational $X,Y,X+Y$, choose primitive integers $U,V$ with $UV(U+V)\ne0$, $H=\max(|U|,|V|)$. The sorted absolute values $A\le B\le C$ satisfy $C=A+B$ and are pairwise coprime for either sign. Write $P=(ABC)_{\rm out}$ with all outside multiplicities, $Z_T=Z/Z_{\rm out}$. At infinity take the two smallest, giving $AB/H^2$. At each finite prime at most one evaluation has positive order, giving the minimum finite product $P/(ABC)$. Thus
\[
 H^2\mathrm{LHS}_{\min}=P/C,\qquad
 \text{weak for some frames}\iff P^NH\le C^N .
\]
For minimizing pairs the exponentiated aggregated first-line weights are $B/A_{\rm out},B_T,C_T$ including ones for zero gaps. Their product is $B^2C/P$. If $M$ is the largest and $\ell=-\log(H^2\mathrm{LHS}_{\min})$, then $\Delta=\ell+2\log(B/M)$, so $\ell\le\Delta+\log4$ since $M\le C\le2B$. Equality occurs at $(1,1),T=\{2\}$ with $\ell=-\Delta=\log2$. The zero-sum case is handled before taking logs.

### 005 · R2, lines 279–347 [theorem | unchecked | class]

Take primitive integral binary rows modulo sign, primitive $x$, and arbitrary selected independent pairs with nonzero evaluations. Define $B_\infty$ as the larger infinity evaluation in absolute value, $m_p$ the smaller order in the pair, $D_T=\prod p^{m_p}$, $W_\lambda$ the product of all $t_2/t_1$ with first direction $\lambda$, and $M=\max W_\lambda$. Count equal directions together. The local product is the larger normalized value squared divided by the gap ratio. Hence
\[
 e^\Delta=\prod W_\lambda/M^2,\qquad
 \ell=-\log(H^2\mathrm{LHS})=\Delta+2\log(D_TM/B_\infty).
\]
Adjugation and primitivity show that the common divisor of the two evaluations divides their determinant. Thus $D_T$ divides the lcm $\Lambda$ of used finite absolute determinants (empty lcm 1). A finite contribution to a direction divides the corresponding absolute evaluation. The possible infinity factor is $B_\infty/|L_\lambda x|$. Therefore $M\le\max_j|L_jx|\le C_LB_\infty$, where for infinity rows $a,b$,
\[
 C_L=\max_j (|\det(L_j,b)|+|\det(a,L_j)|)/|\det(a,b)|.
\]
Cramer's rule proves the second inequality, giving $\ell\le\Delta+2\log(\Lambda C_L)$. For $(2,3)$ and finite pairs $(X,X+2Y)$ at 2, $(Y,3X+Y)$ at 3, $D_T=6$. Ignoring common orders changes the identity. This controls the correction, leaving $\Delta$ itself free.

### 006 · Reviewer determinant bound for close powers [theorem | unchecked | class]

Let $P,Q\ge2$ be coprime integers, $a,b\ge1$, $A=P^a$, $B=Q^b$, $H=\max(A,B)$, $h=\log H$, $D=|A-B|$, $W=\log(PQ)$. In this subsection $P$ denotes a base and $a,b$ are integers. For **every** integer $N\ge1$,
\[
 \boxed{\ h\ge\max(2^{4096}N^8,W^{32})\quad\Longrightarrow\quad D/H>e^{-h/N}.\ }
\]
This is a separate elementary interpolation proof. It uses no unproved abc input. It supplies a height-dependent estimate on a family left as a negative control in the submission.

**Reduction.** Assume $D/H\le e^{-h/N}$. Then $\delta=a\log P-b\log Q$ has $|\delta|\le2e^{-h/N}$ by $-\log(1-t)\le2t$ for $0\le t\le1/2$. Set
\[
 K=\lfloor h^{1/2}\rfloor,\quad L=128,\quad M=LK,\quad R=\lceil 2^{65}\sqrt K\rceil .
\]
Here $K,R$ are auxiliary integers. We have $K\ge\sqrt h/2$, $R\le2^{66}h^{1/4}\le h^{9/32}$, $W\le h^{1/32}$ and $h/N\ge h^{7/8}$. For $g=\gcd(a,b)$, if $\max(a,b)/g\le R$, the unequal integers $P^{a/g},Q^{b/g}$ give
\[
 D/H\ge 1-\min(P^{a/g},Q^{b/g})/\max(P^{a/g},Q^{b/g})\ge e^{-RW}>e^{-h/N}.
\]
Otherwise all $t=bi+aj$ for $0\le i,j\le R$ are distinct, since a collision requires a nonzero multiple of $(a/g,-b/g)$.

**Integer rank.** Put $u=P^iQ^j$. The matrix with columns indexed by grid points and rows $t^ku^l$, $0\le k<K,\ 0\le l<L$, has rank $M$. Indeed, a nonzero polynomial relation $F(t,u)=\sum_l f_l(t)u^l$ would vanish on the grid. At each step divide out the lowest power of $u$ so $f_0\ne0$. If a higher term remains, replace $F$ by
\[
 [ f_0(t) F(t+b,Pu)- f_0(t+b)F(t,u)]/u .
\]
It still vanishes on the grid shortened by one in the $i$ direction. It is nonzero because the top coefficient for every previously nonzero $l>0$ has leading multiplier $P^l-1$ times the two leading coefficients. Its $u$-degree drops by at least one and the bound for coefficient degrees in $t$ doubles. After at most 127 eliminations a nonzero univariate polynomial of degree $<2^{127}K$ would vanish at at least $(R-126)(R+1)>2^{127}K$ distinct arguments. This proves rank without assuming the desired separation.

**Analytic upper bound.** Choose any nonsingular $M$-column minor. Put $T_0=(a+b)R\le4hR<h^2$ and $s=t/T_0$. Normalizing the rows to $s^ku^l$ leaves an absolute determinant at least $T_0^{-M(K-1)/2}>h^{-MK}$ by integrality. But
\[
 \log u=RW s+(i-j)\delta/(a+b).
\]
Both $l\log u$ and $lRW s$ belong to $[0,\lambda]$, $\lambda=128RW\le128h^{5/16}\le K/8$. Replace each row by $s^k$ times the Taylor polynomial of $e^{lRW s}$ through degree $32K-1$. The resulting rows lie in a space of dimension at most $33K<M/2$. Uniformly on these columns the absolute entry error is at most
\[
 256 R e^{\lambda-h/N}+e^\lambda(e\lambda/(32K))^{32K}<h^{-5K}.
\]
For details, the first term uses the mean value theorem, the second Taylor's remainder and $m!\ge(m/e)^m$ by integrating $\log$. Now $256R<h$, $\log h\le h^{1/8}$, $h/N\ge h^{7/8}\ge16K\log h$, and $e\lambda/(32K)\le24h^{-3/16}\le h^{-1/6}$. The two terms are bounded by $h^{-6K}$ and $h^{-(16/3-1/8)K}$ respectively, whose sum is strictly below $h^{-5K}$ in the stated range. Taylor entries are at most $e^\lambda\le h^K$.

Expand multilinearly by rows. Every nonzero term needs at least $M/2$ errors. The absolute determinant is at most
\[
 2^M M!\,(h^K)^{M/2}(h^{-5K})^{M/2}\le h^{M-2KM}<h^{-MK},
\]
using $2M<h$. This contradicts the integer lower bound. The argument controls all exponents at once. The small-grid tests below only probe its rank and constants.

### 007 · Reviewer Row 18 consequence [implication | unchecked | class]

For $K=\mathbb Q,r=2,R=3,L=(X,Y,X+Y),x=(P^a,-Q^b)$ as in 006, let $D_T^{\rm in}=D/D_{\rm out}$. By 004, for **any** allowed frames,
\[
 \mathrm{weak}\ \Longrightarrow\ D/H\le D_T^{\rm in} e^{-h/N}.
\]
If no prime in $T$ divides $D$ and $h\ge W^{32}$, weak forces $h<2^{4096}N^8$. More generally $\log D_T^{\rm in}\le h/(2N)$ gives the same conclusion with $2N$ in place of $N$. This handles any number of primes supported on the bases, and prices extra primes explicitly. For $P=2,Q=3$, $T=\{2,3\}$, $W<2$ and $S_2>2^{4096}(2N)^8$ since
\[
 \log_2 S_2=96^{76}2^7 N^6(\lfloor\log_2N\rfloor+2)^7>4096+8\log_2(2N).
\]
Thus no positive exponents meet both entries, even for moving $N$. More quantitatively, taking $N=\lfloor h^{1/8}/2^{512}\rfloor$ when positive gives
\[
 -\log(H^2\mathrm{LHS}_{\min})=\log(H/D)<2^{513}h^{7/8}
\]
on R5c, with the smaller heights covered by $\log(H/D)\le h$. This is compatible with unbounded loss. The claim does not extend to arbitrary moving bases without the guard on $W$, or to large additional prime powers of $D$.

### 008 · G1, conic geometry and lattice, lines 351–383 [theorem | unchecked | class]

Revert to $A,B>0$ coprime, $C=A+B$, $x=(A^2,AB,BC)$, $H=\max(A^2,BC)$, and $X,Y,Z,X+Y+Z$. The sum evaluates to $C^2$. For an integral normal, reduction modulo $B$ forces the first component to be $Bu$, and modulo $A$ forces the last to be $Av$. Substitution gives $(Bu,-Au-Cv,Av)$. If both parameters are nonzero the outer coordinates suffice, otherwise use the middle one as well. Minimum primitive sup norm is exactly $\max(A,B)$, attained by $(B,-A,0)$. Since $H\le2\max(A,B)^2$, every rational normal has height at least $(h-\log2)/2$, above **1024** at strict entry. The cap is logarithmic.

Write $\beta=\log(C^2/H)$. For $t=A/C$, $H/C^2=\max(t^2,1-t)$ has minimum $(3-\sqrt5)/2$ at the irrational positive crossing. Hence $0<\beta<\beta_*=\log((3+\sqrt5)/2)$. Reduced rational approximants give the sharp supremum. $A=B=1$ gives $\log2$.

### 009 · C1, lines 387–509 [implication | unchecked | class]

Use subscript 0 for the outside part, $P=A_0B_0C_0$, $Q_T=A_0C_0(P/\mathrm{rad}\,P)^2$, $\delta=\log Q_T$, $E=\log(A_0^3 B_0^2 C_0^3)$ and $R_T=\sum_{p\in T,p\mid ABC}\log p$. This $\delta$ is separate from the flag deficit. All triples are independent. Omit a largest evaluation at each place. The point is primitive, the largest finite absolute value is 1 and the infinity maximum of the four is $C^2$. Thus
\[
 \mathrm{LHS}_{\min}=e^E/(C^2H^3),\quad E\le2\log C-h/N\ \text{for weak entry},\quad
 \log\mathrm{rad}(ABC)=R_T+(E-\delta)/2 .
\]
Only assume the single open Row 02 instance $\mathscr A_m$ at $1/(m+1)$ with $K_m=2^{Z_m}$, $Z_m=2^{2^{12m+90}}$, $k_m=(\log2)Z_m$. Substituting in $(m+1)\log C\le(m+1)k_m+(m+2)\log\mathrm{rad}(ABC)$ gives
\[
 (m-N+2)h+(m+2)N\delta\le N(2(m+1)k_m+2(m+2)R_T+\beta).
\]
With $A_m^*=2(m+1)k_m+\beta_*>2(m+2)$ and $S=S_3$, the bracket is strictly below $A_m^*(1+\Sigma)$. Strict entry forces
\[
 \delta/h<t_m=\frac1{m+2}-\frac1N+\frac{A_m^*}{(m+2)S}.
\]
Equality on the excluded side suffices. If the coefficient on $h$ after the defect payment is at least one, then $h<2N(m+1)Z_m(1+\Sigma)$ since $\log2<7/10$ and $\beta_*<2$. Absorption follows from $2^{12m+90}+\lceil\log_2(2N(m+1))\rceil\le E_3$. With $E=0$ the direct index-zero inequality gives $h\le2\log C\le2k_0+4\Sigma$.

The test has two sides at $N=45$. For $(1,5,6),T=\{2,5\}$, $(H,Q_T,e^E)=(30,3,27)$ and weak first holds at $N=12$. This is on the excluded side at $m=43$. For $(1,6,7),T=\{3,7\}$ the values are $(42,1,4)$ and weak first holds at 2. Both miss strict entry and have short normals. For $(1,4,5),T=\{5\}$ the exact first index is $N=7$, since $20\cdot16^6>25^6$ and $20\cdot16^7<25^7$. The previous R5b report's $N=8$ is a passing value. The present prompt uses the correct first value.

### 010 · V1, lines 513–619 [theorem | unchecked | class]

Put $J_N=\lfloor\log_2 N\rfloor+2$, $e=E_3=2^{560}N^6J_N^7$, $b(N)=\mathrm{bitlength}(N^2-1)$ with $b(1)=0$. Let $M$ be the largest $0\le m\le n$ with $2^{12m+90}+2+b(N)\le e$. Index zero always works. Original admissibility gives $S\ge4N^2Z_m>NA_m^*$. For $M<n$ the coefficient-one complement is exactly $Q_T^{(M+2)N}<H^{N-M-1}$ by strict decrease of $(N-m-1)/((m+2)N)$. Each $t_m$ is smaller than that older threshold, and
\[
 t_m-t_{m+1}>\frac{1/(m+2)-A_{m+1}^*/S}{m+3}>0
\]
for consecutive admissible indices since $m+2\le N$. Thus using only $\mathscr A_M$ gives the strongest of these exclusions. At $N=45,M=43$ it leaves $\delta/h<(88 k_{43}+\beta_*)/(45S)$, including zero.

**Integer checks.** At $n=43$, $e>2^{611}>2^{606}+13$. At $n=44$, $e<2^{617}<2^{618}$. The ratio of successive $e$ is at most $2^6(3/2)^7=2187/2<2^{12}$, so the leading comparison propagates and the earlier additive cost is at most 13. Sharpening the additive term does not absorb $k_{44}$. At $N=71,72$, compare $2^{581}N^6$ with $2^{618}+15$, using $71^6=128100283921<2^{37}<139314069504=72^6$. At $250,251$, compare $2^{560}N^6 9^7$ with $2^{630}+18$. Here $250^6 9^7=2^6(5^9 3^7)^2$ and $50\cdot2^{64}/51<(5^9 3^7)^2=18245578765869140625<2^{64}$ while $(251/250)^6>51/50$. A positive difference before either additive term is a multiple of at least $2^{560}$. Since $b$ increments by at most two and $e$ grows by more, the first passing $N$ are 72 and 251. Taking $\log_2(e-2-b)$ shows
$M=\frac12\log_2 N+\frac7{12}\log_2\log_2 N+O(1)$ as $N\to\infty$.

### 011 · T1, lines 622–655 [implication | unchecked | universal]

Assume only Row 18 over $\mathbb Q$ at $(r,R,n)=(2,3,0)$ with $X,Y,X+Y$ and arbitrary allowed $T$ and frames. For all positive coprime $a+b=c$ take $H=\max(a,b)$ and $T=\mathrm{supp}(abc)$. Then 004 gives $1/(cH^2)\le H^{-3}$. Every normal has height $\log H$. With $H_0=0$, discriminant 1 and $S_0=2^{2^{14}96^{76}}>144$, strict entry would be impossible. Therefore
\[
 c\le 2 e^{S_0}\mathrm{rad}(abc)^{S_0}.
\]
The radical exponent exceeds every requested Row 02 exponent. No printed index follows by constant absorption.

### 012 · T2, lines 658–737 [implication | unchecked | class]

Use 004 with $D=P/\mathrm{rad}\,P$, $\beta_2=\log(C/H)\in[0,\log2]$. Weak entry implies $\log P\le(1-1/N)h+\beta_2$. Apply only $\mathscr A_m$ to the sorted positive triple using $\log\mathrm{rad}(ABC)=R_T+\log P-\log D$. Collecting terms yields
\[
 (m-N+2)h+(m+2)N\log D\le N((m+1)k_m+(m+2)R_T+\beta_2).
\]
Strict entry forces $\log D/h<1/(m+2)-1/N+((m+1)k_m+\log2)/((m+2)S_2)$. A sufficient exclusion uses $D^{(m+2)N}\ge H^{N-m-1}$ and $2^{12m+90}+\lceil\log_2(N(m+1))\rceil\le E_2$, because $(m+1)k_m+\log2<(m+1)Z_m$ and $m+2\le(m+1)Z_m$.

At $m=n$ the defect condition is automatic. $E_2=2^{387}3^{76}N^6J_N^7$. At $n=39$, $3^{19}>2^{30}$ and $40^6 7^7>2^{51}$ give $E_2>2^{558}$ with excess divisible by $2^{405}$. At $40$, $3^{19}<2^{31}$, $41^6<2^{36}$, $7^7<2^{21}$ give $E_2<2^{568}<2^{570}$. The preceding ratio argument and additive bound 11 for $N\le40$ give the exact comparator interval $0\le n\le39$. For $(1,8),T=\{3\}$, $P=8,D=4,\mathrm{LHS}_{\min}=1/72$, $2^{54}>3^{34}$ but $2^{57}<3^{36}$, so first weak entry is $N=18$. Then $4^{36}\ge8^{17}$ works with $m=0$. Strict entry fails.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 013 · Integer complement, lines 739–763 [conjecture | unchecked | class]

**S18 and S02, lines 1012–1043 [conjecture | unchecked | universal] · OPEN.** No proof of the literal assertions for all inputs. F1 leaves $\Delta>dh/N-rdJ_f$ after the reviewer improvement. The equality $\Delta-r\mathcal R(y)=-\log\mathrm{LHS}-rdh$ alone gives zero saving. No general control of simultaneous evaluations has been shown. The coefficient-one comparator failures are failures of that comparison. They do not preclude another argument. Every $\mathscr A_m$ in 009, 010 and 012 and the restricted Row 18 premise in 011 remain open.

**Small unresolved test.** $Q_T=1$ iff $A_0=C_0=1$ and $B_0$ is squarefree, directly from its positive integral factors. At $N=45$ retain positive coprime $A+B=C$, $T\supseteq\mathrm{supp}(AC)$ and this squarefreeness. Decide
\[
 B_0^{90} H\le C^{90}\quad\Longrightarrow\quad
 \log H\le S_3(1+\Sigma),\qquad S_3=\mathrm{singleBound}(3,4,1,44).
\]
The premise is exactly weak entry for minimizing frames. A failure with genuine prime support would exclude every allowed normal by 008 and refute Row 18. Proving it would cover only this slice. Neither $\mathscr A_{43}$ in the stated substitution nor 006 controls the general integer complement.

### 014 · Remote adversarial evidence [theorem | unchecked | finite_test] · exec: true

The clean runs used a fresh AWS staging directory, Python 3.12.3 with `-B` and PARI/GP 2.15.4 with `-q -f`. Full sources and outputs are below. No local mathematical run. All code uses integers, rational arithmetic or exact ideal operations. The finite tests support only their listed domains. Heights bigger than any feasible integer expansion use bounds on exponents and the paper inequalities. No check count establishes a theorem.

* **Box.** All $1\le a\le160,1\le b\le101$ were enumerated. The checks use $D^N\le H^{N-1}$ and $(e^\Delta)^{2N}\le H$. The latter is the **older half-height criterion**, distinct from F1 and from strict entry. Counts for $n=1,2,5$ are $0,0,7$. The seven pairs are listed in the transcript. Every point has the primitive normal $(3^b,2^a)$, with $\log H\le\max(160\log2,101\log3)<110.96<144$. None satisfies strict entry, since $S_2\ge2^{96^{76}}$. Log bounds sum the positive atanh series through $u^{89}/89$, $u=(t-1)/(t+1)$, with omitted tail at most $2u^{91}/(91(1-u^2))$ including the outer factor 2. This verifies [Repair 4](../wave-21/fable52_w21_foundational_epoch5_r1.md#L26).
* **Cap crossings.** For $x=(1,2^a)$ and $T=\mathrm{supp}(2^a(2^a+1))$ the last permitted $a$ is 207, the first forbidden is 208. For the conic $(1,2^a,1+2^a)$ with that $T$, the corresponding values are 1477 and 1478. Both families meet weak entry even at $N=1$, via 004 or $E=0$. None of these four points meets strict entry. These separate the normal test from the height test. At $T=\{2\}$ in the rank-three example of 002, $m=2S_3$ misses strict entry whereas $3S_3$ passes, with equality in weak entry throughout.
* **Flags and lattice.** Enumerating independent systems from positive-gap wedge equations and coordinate cuts suffices by 001. The script tests objective minima, actual $yx$, Cramer factors and telescoping. It includes overlapping labels, ties, disjoint rational denominators and extra places. For the prompt's disjoint frames the ordered determinants are $1/30,-2/70$, $H_0=\log10$, and at $(5,-3,2^m)$ the product is $1/(2H^4)$ for large $m$, with normal $(3,5,0)$. At $m=8S_3$ for $R=6$, $8\log2>1+\log20$ gives strict entry. The outside test gives $1/79860$. The conic search checks the first two coordinates in $[-\max(A,B),\max(A,B)]$ and solves for the third, covering every potentially shorter vector. Four-form products enumerate every omitted index.
* **Nonprincipal denominator.** In $K=\mathbb Q(\sqrt{-5})$, $w=\sqrt{-5}$, $u=(1+w)/2$ has denominator $\mathfrak p=(2,1+w)$, $\mathfrak p^2=(2)$. No integer norm $a^2+5b^2$ equals 2. The discriminant is $-20$. Take $x=(1,u)$ and $L=(X,Y,X+uY,uX)$. At the complex place, at $\mathfrak p$, at both primes over 3 and at the prime over 5 use respectively pairs $(1,3),(4,2),(1,2),(1,2),(3,1)$. Squared complex magnitudes and finite norms give $e^{2h}=e^{2H_0}=3$, weights $(5/4,3,5)$, $e^\Delta=3/4$ and $\mathrm{LHS}=1/27$. Indeed $1+u^2=w/2$ and the infinity, 2, combined 3 and 5 factors are $5/9,1,1/3,1/5$. Omitting multiplicity two changes the first factor. Weak is equality at $N=1$, strict fails, $(-u,1)$ works.
* **Replay corrections.** A first reviewer assertion required $X-D$ in one enumerated cofactor set for 019. It annihilates the point, but coordinate cuts in that set return $D-E$ instead. Both are checked in the corrected source. A trial expectation $N=1$ for the $2^{37}$ separation witness was wrong. The exact first value is 2 by $27H>C^2$ and $27^2H<C^4$. A first GP trial used the reserved imaginary unit as an identifier and emitted errors. Only the diagnostic-free corrected transcript counts. These were test harness issues. No submitted assertion was withdrawn.

## 3. HUNCHES & UNEXPLORED BRIDGES

None. The open inequality in 013 is a concrete obligation. The interpolation proof uses an actual two-base relation and supplies no bound for general independent prefix configurations.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

### 015 · N1, lines 775–818 [counterexample | unchecked | class]

For $L=(X,Y,X+Y,X+2Y)$, $x=(1,2)$, select pairs $(1,2),(2,1),(3,2),(4,2)$ at infinity, 2, 3, 5. Evaluations are $1,2,3,5$. Each pair minimizes, with determinant of absolute value 1. Weights $(2,2,3,5)$ give $\mathrm{LHS}=1/60$, $\ell=\log15$, $\Delta=\log(12/5)$, so $\ell-\Delta=\log(25/4)>\log4$. Weak holds at all indices, strict fails and $(2,-1)$ works. The unchanged correction fails.

For $q=2p$ with odd prime $p$, use $(q-1,q)$ and the indicated partners at the support of $q(2q-1)(3q-1)$. The four values are pairwise coprime by subtraction and $q-1$ odd. Here $D_T=1$, $M=3q-1$, $B_\infty=q$, $C_L=3$, so the correction tends to $\log9$ from below. This is sharp for the stated frames. $\Sigma\ge\log q$ excludes strict entry.

### 016 · N2, lines 822–881 [theorem | unchecked | class]

On R5c put $H=\max(2^a,3^b)$, $L=\min(2^a,3^b)$, $D=H-L$. Since $(D,6)=1$, 004 gives
\[
 \ell=\log(H/D),\qquad
 e^\Delta=\begin{cases}D/H&D\ge L,\\ L^2/(DH)&D<L.\end{cases}
\]
Thus $(32,-27)$ gives $729/160$ and $(256,-243)$ gives $59049/3328$ for $e^\Delta$. Both fail weak entry at $N=1$ and miss strict entry. At $(2,-3)$ weak entry is equality for $N=1$.

For $j\ge3$ pick $b\ge j^2$ and $1/(2j)<b\log3-a\log2<1/j$ by irrational rotation. Pigeonholing multiples of $\log3/\log2$ modulo one gives a nonzero step arbitrarily close to 0 in either orientation. Consecutive multiples through one turn form a net, translated to start in any tail. For the resulting difference $s$, $s/2<1-e^{-s}<s$, so $\log j<\ell<\log(4j)<j$, $h>j^2$ and $\Delta=\ell+2\log(1-e^{-\ell})\to\infty$. Loss is unbounded yet $o(h)$. Fixed $N$ eventually has strict entry, no permitted normal and failed weak entry. Any $N$ passing weak satisfies $N\ge h/\ell>h/j$, hence $N^2>h$, incompatible with $S_2>N^2$. The candidate proves this on the chosen sequence. Claims 006–007 cover the full R5c family.

### 017 · N3, lines 885–951 [counterexample | unchecked | class]

For $n\ge44$ the diagonal comparison gives $S\le Z_n/2<k_n$. Take formal positive reals $C=e^{2S}$, $q=C^{-1/N}<1/4$, $B=qC$, $A=(1-q)C$. Then $H=A^2>BC$, $\beta=-2\log(1-q)<2/3$, $h=4S-\beta>S(1+\log6)$. Put $\Sigma=R_T=\log6,E=2\log B,\delta=0$. The aggregate weak margin is $2\log C-h/N-E=\beta/N>0$. For every $m\le N-2$, $(m+2)(1-1/N)/(m+1)\ge1$. For every $m\ge N-1$ the deficit before adding the support term is $2S(m-N+2)/(N(m+1))\le2S/N<k_n\le k_m$. Thus **all** scalar index bounds $\log C\le k_m+(m+2)(\log6+\log B)/(m+1)$ hold simultaneously. This refutes scalar closure using only these relations. It drops integrality, coprimality and genuine radical and support realization. There is no radical of a real input here.

### 018 · N4 and N5, lines 955–997 [counterexample | unchecked | instance]

* At $(1,8),T=\varnothing$, $H^2\mathrm{LHS}_{\min}=72/9=8$. Replacing 72 by its radical 6 gives a spurious pass at $N=6$ since $512\le729$. Retain multiplicities.
* For a $k$-space $U$ the proposed $\Delta_U$ divides the weighted sum of $ki-r\dim(U\cap F_{vi})$ by $k$. At $U=K^r$ it is zero. The first point in 016 has positive $\Delta$, so no global line achieves this average. Repeated copies of $x$ have determinant zero. These failures concern an inference about flags. Neither tests a strict high point without a normal.

### 019 · Reviewer simultaneous large deficit [counterexample | unchecked | class]

Even with fixed $T=\{2,3\}$ and **both** entrances, a normal need not come from a small deficit. Work over $\mathbb Q$ in coordinates $X,Y,Z,D,E$ with $r=5,R=8,H_0=0$. Take $H=3^b$, $A$ the largest power of 2 below $H$, $x=(1,A,H,1,1)$, $h=\log H$, $a=\log A$, $\eta=\log(1+A/H)$. Select the following independent frames from their eight distinct rows.

| Place | Sorted frame | Positive gaps |
|---|---|---|
| Infinity | $X,D,Z,Z+E-X,Z+Y$ | $g_2=h,\ g_4=\eta$ |
| 2 | $Y,Y+E-X,X,Z,D$ | $g_2=a$ |
| 3 | $Z,Z+D-E,X,Y,D$ | $g_2=h$ |

Each frame recovers the five coordinate rows by subtraction. The second prefixes are $\langle X,D\rangle$, $\langle Y,E-X\rangle$, $\langle Z,D-E\rangle$. They meet pairwise only at zero. No line earns more than $h$ total second-prefix weight. The fourth prefix at infinity contains the first and third of these planes, so its maximal benefit is attained together with that $h$. Consequently
\[
 \Delta=2(2h+a)-5h-\eta=\log\frac{A^2}{H+A}
 =-\log(H^5\mathrm{LHS}),\qquad h-\log8<\Delta<h .
\]
Indeed the three products are $(1+A/H)H^{-2},A^{-2},H^{-2}$. Choose $N=2$, $b=2S_5$. Then $h>S_5(1+\log6)$ and $\Delta>h/2$, so weak entry passes outside even the improved slice. At $N=1$ weak fails. Both $D-E$ and $X-D$ have height zero, while the minimizing line $X$ does not annihilate. Add any finite number of other primes with the unit frame $X,D,Y,Z,Z+E-X$ and increase $b$ to meet strict entry. Thus neither small $\Delta$ nor subexponential loss follows from the two entries alone. This example retains the allowed-normal escape.

### 020 · Reviewer moving-prime obstruction [counterexample | unchecked | class]

At exactly three places **without strict entry**, even excluding all permitted normals does not give a uniform $o(h)$ loss over moving $T$. For large even $X=2m$, $\binom{2m}m\ge 2^{2m}/(2m+1)$, and each prime contributes at most $X$ because each prime-power term of its factorial valuation difference is 0 or 1. Thus $X^{\pi(X)}\ge2^X/(X+1)$. Discarding primes below $\sqrt X$ still leaves at least a positive constant times $X/\log X$ primes. Two of them, $p<q$, have $q-p=O(\log X)$ by averaging gaps. Put $x=(p,-q)$, $T=\{p,q\}$. Then $D=q-p<p$, $h=\log q$, $\Sigma\ge h$, and
\[
 \ell=\log(q/D)=h-O(\log h),\quad
 \Delta=\ell+2\log(p/q)=h-O(\log h).
\]
Weak holds eventually at $N=2$, normal height $h>144$, strict fails. For any fixed larger place count pad by primes with selected $X,Y$ unit pairs, retaining the same product. This does not address a uniform saving when the support cost is small compared to height.

## 5. DO-NOT-REDO & KILL CRITERIA

| Challenge | Gap and cheapest falsifier | If the test fails, change of verdict |
|---|---|---|
| A · Norms | Test the two boundary heights in 002, complex multiplicity and denominator in 014. | If a local factor or sign fails, withdraw that bound and retain only the thresholds supported by the remaining slack. |
| B · Large deficit | Test 016, 019 and 020 separately. | If a bound forgets the permitted-normal exception, fixed support or strict entry, restrict it accordingly. If it only rewrites the weak inequality, assign zero saving. |
| C · Conic | Apply the proposed exclusion to genuine $Q_T=1$ in 013 and to the relaxed data in 017. | If no arithmetic realization enters, reject scalar-only closure. If repeated factors disappear, replay 018. |
| D · Extension | Test the determinant grid for colliding $bi+aj$, rank loss, omitted $D$ primes and large bases. | If any guard is dropped, restore it or supply a new estimate. No passage to an extension or descent is used here. |
| E · Full target | Check both entrances, discriminant, all normals and exact tower indices. | If an input or open antecedent survives, keep the result at class or implication scope. |

**Blind Carbon priorities.** First independently derive the shifted polynomial elimination and determinant error exponents in 006–007, including the gcd branch and outside prime factors. Next attack F1's complex equality case and cofactor incidences, then reconstruct 019 directly from the eight rows. Finally check R2 with common prime factors, the integer switches in C1/V1/T2 and exactly what arithmetic N3 discards. The submission and reviewer improvements should receive separate verdicts.

**Coordinator errata proposal.** Wave 22B P4, one lineage. Preserve the flag slice and its improved endpoint separately. Exclude constant loss on fixed R5c, uniform subexponential loss with moving primes absent strict entry, necessity of small deficit under both entries, unchanged four-line correction, outside radical substitution, dimension averaging and scalar-only closure. The determinant bound and guards await independent audit. Neither archive assertion is refuted. No live register or errata edits.

### Reproducible AWS evidence for 014

Save each fence under the displayed portable filename with a final LF. Keep `Flags2.py` beside `Endpoint.py` for its definition import. Run the Python files with `python3 -B` and the GP file with `gp -q -f`. Require the exact outputs and no diagnostics, including on GP success exit. The grid script checks small matrices by rational elimination and integer boundary inequalities at the stated scales. It does not construct the astronomical determinant. The tests use different calculations for the local product, line incidence and lattice minimum. The paper derivations decide all unbounded claims.

#### Rank.py

Source `a92273a6458c892446a0a700c38c866f43346d767e0626a0d1a02c73aa05ac0c` · output `91120d2b975bb7bafdff3a7b66349a7e1df86c890e021ae707f4ecbb35d292ad`.

```python
from fractions import Fraction as F
from itertools import product, combinations
from math import prod, gcd, lcm, comb, factorial
from collections import defaultdict

def logbounds(t, k=45):
    u = F(t-1,t+1)
    lo = 2*sum(u**j/j for j in range(1,2*k,2))
    return lo, lo+2*u**(2*k+1)/((2*k+1)*(1-u*u))

l2,u2 = logbounds(2)
l3,u3 = logbounds(3)
assert max(160*u2,101*u3)<F(11096,100)<144
for cap in (144,1024):
    a = cap//u2
    assert a*u2<cap<(a+1)*l2
    print("last binary exponent within cap",cap,a)

def val(n,p):
    assert n and p>=2
    i = 0
    while n%p==0:
        i += 1
        n //= p
    return i

def norm(a,p):
    if not p or not a:
        return abs(a)
    return F(p)**(val(a.denominator,p)-val(a.numerator,p))

def out(n,T):
    n = abs(n)
    assert n
    for p in T:
        n //= p**val(n,p)
    return n

def supp(n):
    s = []
    p = 2
    while p*p<=n:
        if n%p==0:
            s.append(p)
            n //= p**val(n,p)
        p += 1
    if n>1:
        s.append(n)
    return s

def binary(x,L,frames):
    u,v = x
    H = max(abs(u),abs(v))
    assert gcd(u,v)==1 and -v*u+u*v==0
    vals = [a*u+b*v for a,b in L]
    w = defaultdict(lambda:F(1))
    lhs,D,lam = F(1),1,1
    for p,pair in frames.items():
        z = [norm(t,p) for t in vals]
        i,j = sorted(pair if pair else sorted(range(len(L)),key=z.__getitem__)[:2],
                     key=z.__getitem__)
        det = lambda a,b: abs(L[a][0]*L[b][1]-L[a][1]*L[b][0])
        assert z[i] and det(i,j) and gcd(*L[i])==1
        lhs *= F(z[i]*z[j],max(norm(u,p),norm(v,p))**2)
        w[max(L[i],tuple(-t for t in L[i]))] *= F(z[j],z[i])
        if p:
            D *= p**min(val(vals[i],p),val(vals[j],p))
            lam = lcm(lam,det(i,j))
        else:
            B = z[j]
            C = max(F(det(k,j)+det(i,k),det(i,j)) for k in range(len(L)))
    M = max(w.values())
    delta = prod(w.values())/M**2
    loss = 1/(H*H*lhs)
    assert lam%D==0 and M<=max(map(abs,vals))<=C*B
    assert loss==delta*F(D*M,B)**2<=delta*(lam*C)**2
    return lhs,delta,loss,D

X,Y,S,Z = (1,0),(0,1),(1,1),(1,2)
def three(u,v,T):
    H = max(abs(u),abs(v))
    A,B,C = sorted(map(abs,(u,v,u+v)))
    assert A+B==C and gcd(A*B,C)==gcd(A,B)==1
    lhs,d,e,D = binary((u,v),[X,Y,S],dict.fromkeys((0,*T)))
    P = out(A*B*C,T)
    M = max(F(B,out(A,T)),B//out(B,T),C//out(C,T))
    assert D==1 and lhs==F(P,H**2*C) and d==e*F(B,M)**2 and e<=4*d
    for N in (1,2,6):
        assert ((lhs*H**2)**N*H<=1)==(P**N*H<=C**N)
    return d,e

for u,v in product(range(-9,10),repeat=2):
    if u*v*(u+v) and gcd(u,v)==1:
        for T in [(),(2,),(2,3),(2,3,5,7)]:
            three(u,v,T)
        if u+2*v:
            L = [X,Y,S,Z,(-1,0),(3,1)]
            if 3*u+v:
                for pair in [(0,3),(3,4),(1,5),(2,5)]:
                    binary((u,v),L,{0:(1,4),2:pair,3:(1,5),5:(2,3),7:(4,2)})
assert three(1,1,[2])==(F(1,2),2)
assert three(1,8,[])[1]==F(1,8) and 512<=729
assert three(1,8,[3])[1]==F(9,8) and 2**54>3**34 and 2**57<3**36
assert 4**36>=8**17 and binary((2,3),[X,Y,Z,(3,1)],{0:(0,1),2:(0,2),3:(1,3)})[3]==6
L = [X,Y,S,Z]
assert binary((1,2),L,{0:(0,1),2:(1,0),3:(2,1),5:(3,1)})==(F(1,60),F(12,5),15,1)
for p in [3,5,7,101,997]:
    q = 2*p
    f = {0:(0,1)}
    for i,z in enumerate([q,2*q-1,3*q-1],1):
        for t in supp(z):
            assert t not in f and (q-1)%t
            f[t] = (i,int(i!=1))
    lhs,d,e,D = binary((q-1,q),L,f)
    assert D==1 and e/d==F(3*q-1,q)**2<9
print("binary signed, multiple, four-line, determinant checks passed")
hits = {n:[] for n in [1,2,5]}
for a,b in product(range(1,161),range(1,102)):
    u,v = 2**a,3**b
    H,J,D = max(u,v),min(u,v),abs(u-v)
    d,e = three(u,-v,[2,3])
    assert e==F(H,D) and d==(1/e if D>=J else F(J*J,D*H))
    if (a,b) in [(5,3),(8,5)]:
        print("close powers",a,b,d)
    for n in hits:
        if D**(n+1)<=H**n and d**(2*n+2)<=H:
            hits[n].append((a,b))
print("weak and half criterion",hits)
assert [len(t) for t in hits.values()]==[0,0,7]
for j in [3,4,5,9,16,32]:
    b = j*j
    while True:
        a = (b*l3)//u2
        if F(1,2*j)<b*l3-a*u2 and b*u3-a*l2<F(1,j):
            break
        b += 1
    H = 3**b
    d,e = three(2**a,-H,[2,3])
    assert j<e<4*j and j*j<b*l3 and (b*l3/j)**2>b*u3
    print("controlled",j,a,b)
for p,q in [(101,103),(1009,1013),(10007,10009)]:
    assert supp(p)==[p] and supp(q)==[q]
    d,e = three(p,-q,[p,q])
    assert e==F(q,q-p) and e**2>=q and e<q and d==F(p*p,q*(q-p))
print("rank two PASS")
```

```text
last binary exponent within cap 144 207
last binary exponent within cap 1024 1477
binary signed, multiple, four-line, determinant checks passed
close powers 5 3 729/160
close powers 8 5 59049/3328
weak and half criterion {1: [], 2: [], 5: [(2, 2), (3, 1), (4, 2), (4, 3), (7, 4), (9, 6), (10, 6)]}
controlled 3 14 9
controlled 4 25 16
controlled 5 41 26
controlled 9 133 84
controlled 16 458 289
controlled 32 1661 1048
rank two PASS
```

#### Flags2.py

Source `d15a8a31f5b1f829864b0bb21bd5daa50d7b9ef833798750cba61417e0ed3943` · output `a3d36461b212cb03a315518b98b1e4e3044601269a9fa3b72a3fabac8c4f8313`.

```python
from fractions import Fraction as F
from itertools import combinations
from math import prod, factorial, comb, gcd, lcm
def av(t,p):
    if p==0 or not t:
        return abs(t)
    def part(n):
        a = 1
        while n%p==0:
            n //= p
            a *= p
        return a
    return F(part(t.denominator),part(t.numerator))

def dot(y,x):
    return sum(a*b for a,b in zip(x,y))

def det(A):
    if len(A)==0:
        return 1
    return sum((-1)**i*a*det([z[:i]+z[i+1:] for z in A[1:]])
               for i,a in enumerate(A[0]) if a)

def cof(A):
    return tuple((-1)**i*det([z[:i]+z[i+1:] for z in A])
                 for i in range(len(A)+1))

def canon(y):
    m = lcm(*(u.denominator for u in y))
    t = tuple(int(u*m) for u in y)
    g = gcd(*t)
    if not g:
        return t
    return tuple(v//(g if next(a for a in t if a)>0 else -g) for v in t)

def height(y):
    return max(map(abs,canon((1,)+tuple(y))))

def flags(x,L,frames):
    r,R,H = len(x),len(L),max(map(abs,x))
    assert gcd(*x)==1 and R>=r>=2
    H0 = max(map(height,L))
    B = factorial(r-1)**r*H0**((r-1)**2)
    J = B*r*factorial(r)*H0**R*(factorial(r)*H0**r)**comb(R,r)
    std = [tuple(int(i==j) for i in range(r)) for j in range(r)]
    eqs = set(std)
    gaps,info = [],[]
    lhs = F(1)
    for p,frame in frames.items():
        A = sorted([L[i] for i in frame],key=lambda a:av(dot(a,x),p))
        assert len(A)==r and det(A)
        t = [F(av(dot(a,x),p),max(av(v,p) for v in x)) for a in A]
        assert t[0]>0
        lhs *= prod(t)
        info.append((p,A,t))
        for i in range(1,r):
            if t[i-1]==t[i]:
                continue
            rows = []
            for cols in combinations(range(r),i+1):
                c = cof([tuple(a[j] for j in cols) for a in A[:i]])
                w = tuple(c[cols.index(j)] if j in cols else 0 for j in range(r))
                assert height(w)<=factorial(i)*H0**i
                if any(w):
                    rows.append(canon(w))
            eqs.update(rows)
            gaps.append((t[i]/t[i-1],i,rows))
    candidates = set()
    for E in combinations(sorted(eqs),r-1):
        y = canon(cof(E))
        if any(y):
            candidates.add(y)
    def score(y):
        return prod(g**(i-r*all(dot(y,t)==0 for t in rows)) for g,i,rows in gaps)
    best = min(map(score,candidates))
    sols = set()
    for y in candidates:
        if score(y)!=best:
            continue
        assert height(y)<=B
        z = dot(y,x)
        theta = F(1)
        for p,A,t in info:
            i = next(i for i in range(r-1,-1,-1) if det(A[:i]+[y]+A[i+1:]))
            theta *= t[i]
            Q = lambda a:max(1,*[av(u,p) for u in a])
            left = av(z,p)*av(det(A),p)
            right = t[i]*Q(y)*prod(Q(a) for a in A)*max(av(v,p) for v in x)
            assert (left<=right if p else left<r*factorial(r)*right)
        assert lhs*best==theta**r
        if z:
            assert H*theta*J>1
        else:
            sols.add(y)
    return lhs,best,sols

X,Y,Z = (1,0,0),(0,1,0),(0,0,1)
L = [X,Y,Z,(1,1,1),(1,0,-1)]
f = {0:(0,1,2),2:(0,2,3)}
for m in (4,8,32,256):
    H = 2**m
    x = (1,-1,H)
    lhs,d,s = flags(x,L[:4],f)
    assert lhs==F(1,H**4) and d==F(1,H**2) and (1,1,0) in s
    for T in [(),(5,7,11,13)]:
        fr = {**f,3:(4,1,0),**{p:(0,1,2) for p in T}}
        lhs,d,s = flags(x,L,fr)
        assert lhs==F(1,3*H**4) and d==F(3,H**2) and (1,1,0) in s
    assert flags(x,L[:4],{0:f[0]})[0]==F(1,H**2)
print("two places, incompatible three and seven places PASS")
def divide(a,c):
    return tuple(F(u,c) for u in a)
D = [divide(a,c) for a,c in zip([X,Y,Z,(3,5,1),(6,10,1),(1,1,0)],[2,3,5,2,5,7])]
f = {0:(0,1,2),2:(3,4,5)}
assert max(map(height,D))==10
assert det(D[:3])==F(1,30) and det(D[3:])==F(-2,70)
assert flags((1,11,121),D,f)[0]==F(1,79860)
lhs,d,s = flags((5,-3,2**32),D,f)
assert lhs==F(1,2**129) and (3,5,0) in s
D += [divide(X,-7),Y,Z]
flags((1,11,121),D,{**f,3:(6,7,8),5:(6,1,2),7:(7,0,8)})
print("disjoint denominators and proportional copies PASS")
L = [(1,0,0,0,0),(0,0,0,1,0),(0,0,1,0,0),(-1,0,1,0,1),
     (0,1,1,0,0),(0,1,0,0,0),(-1,1,0,0,1),(0,0,1,1,-1)]
f = {0:(0,1,2,3,4),2:(5,6,0,2,1),3:(2,7,0,5,1)}
for b in [4,8,32]:
    H = 3**b
    A = 1<<(H.bit_length()-1)
    x = (1,A,H,1,1)
    lhs,d,s = flags(x,L,f if b!=32 else {**f,5:(0,1,5,2,3),7:(0,1,5,2,3)})
    assert dot((1,0,0,-1,0),x)==0 and (0,0,0,1,-1) in s
    assert H<d*d and d<H
    assert d==F(A*A,H+A)==1/(lhs*H**5)
    print("three active places",b,d)
print("flags PASS")
```

```text
two places, incompatible three and seven places PASS
disjoint denominators and proportional copies PASS
three active places 4 4096/145
three active places 8 16777216/10657
three active places 32 1267650600228229401496703205376/2978920095694465
flags PASS
```

#### Conic2.py

Source `9176e80acde9d169287a998145c209e514b7dfec5f5b136d82a76df8aa372e63` · output `d8a972245076e7f63900c8cdf84c3668192b320daf7485e168b3cd009ac537a0`.

```python
from math import prod,gcd,comb,factorial
from fractions import Fraction as F
from itertools import product,combinations
def fac(n):
    z = {}
    p = 2
    while p*p<=n:
        while n%p==0:
            z[p] = z.get(p,0)+1
            n //= p
        p += 1
    if n>1:
        z[n] = 1
    return z

def pp(t,p):
    a = 1
    while t%p==0:
        a *= p
        t //= p
    return a

def conic(A,B,T,search=False):
    assert min(A,B)>0 and gcd(A,B)==1
    C = A+B
    hh = (A*A,A*B,B*C,C*C)
    h = max(hh[:3])
    assert sum(hh[:3])==C*C and gcd(*hh)==1 and h==max(A*A,B*C)
    assert 1<F(C*C,h)<3 and C**4-3*C*C*h+h*h<0
    if search:
        m = max(A,B)
        best = m+1
        for u,v in product(range(-m,m+1),repeat=2):
            if not (u or v):
                continue
            w = u*A*A+v*A*B
            if w%(B*C):
                continue
            z = -w//(B*C)
            assert u%B==0 and z%A==0 and v==-A*(u//B)-C*(z//A)
            best = min(best,max(abs(u),abs(v),abs(z)))
        assert best==m and h<=2*m*m
    triples = list(combinations(hh,3))
    lhs = min(F(prod(t),h**3) for t in triples)
    for p in T:
        lhs /= max(prod(pp(t,p) for t in g) for g in triples)
    a,b,c = (prod(p**v for p,v in fac(t).items() if p not in T) for t in (A,B,C))
    P = a*b*c
    Q = a*c*(P//prod(fac(P)))**2
    E = a**3*b**2*c**3
    R = prod(p for p in T if A*B*C%p==0)
    assert E*R**2==Q*prod(fac(A*B*C))**2
    assert (Q==1)==(a==c==1 and b==prod(fac(b)))
    assert lhs==F(E,C*C*h**3)
    for N in (1,2,3,6,7,11,12,44,45,72,251):
        assert ((lhs*h**3)**N*h<=1)==(E**N*h<=C**(2*N))
    return h,Q,E,next((n for n in range(1,46) if E**n*h<=C**(2*n)),None)

for A,B in product(range(1,10),repeat=2):
    if gcd(A,B)==1:
        for T in [(),(2,),(2,3),(3,5,7)]:
            conic(A,B,T,not T)
for a,b,t,n in [(1,2,(2,3),1),(1,2,(3,),3),(1,5,(2,5),12),
                (1,6,(3,7),2),(1,4,(5,),7),(1,2**37,tuple(p for p in fac(2**37+1) if p!=3)+(2,),2)]:
    h,Q,E,k = conic(a,b,t)
    print("conic",b,h,Q,E,k)
    assert k==n
assert Q==3 and Q**45<h<Q**2025 and E==27
assert 20*16**6>25**6 and 20*16**7<25**7

def sbexp(r,R,d,N):
    assert N>=1
    return (16*(r+R+1))**(3*r+70)*(d+1)**7*N**6*((d+1)*N).bit_length()**7
def ceil_log(a):
    return (a-1).bit_length()
def cost(m):
    return 1<<(12*m+90)
def ok(N,m):
    return m<N and cost(m)+2+ceil_log(N*N)<=sbexp(3,4,1,N)
def diag(r,N):
    return cost(N-1)+ceil_log((r-1)*N*N)<=sbexp(r,r+1,1,N)
assert sbexp(2,3,1,1)==2**14*96**76
assert 3**19>2**30 and 40**6*7**7>2**51
assert 3**19<2**31 and 41**6<2**36 and 7**7<2**21
assert 71**6==128100283921<2**37<139314069504==72**6
assert (5**9*3**7)**2==18245578765869140625<2**64
assert 50*251**6>51*250**6 and 51*(5**9*3**7)**2>50*2**64
for N in [*range(1,513),1023,1024,10**6,2**128]:
    t = N**6*(N.bit_length()+1)**7
    e = sbexp(3,4,1,N)
    assert e==2**560*t and sbexp(2,3,1,N)==2**387*3**76*t
    assert 2*sbexp(3,4,1,N+1)<=2187*e
    assert 0<=ceil_log((N+1)**2)-ceil_log(N*N)<=2
    M = max(m for m in range(min(N,e.bit_length()//12+1)) if ok(N,m))
    assert (M==N-1)==(N<=44)
    assert (M>=44)==(N>=72) and (M>=45)==(N>=251)
    assert cost(M)+ceil_log(2*N*(M+1))<=e
    assert cost(M)+ceil_log(4*N*N)<=e
    if N<=512:
        assert diag(2,N)==(N<=40) and diag(3,N)==(N<=44)
        if N>44:
            assert e<cost(N-1) and 2<N
        for m in range(N-1):
            assert (m+2)*(N-1)>=(m+1)*N
        for m in (N-1,N,N+1,N+10):
            assert 2*(m-N+2)<N*(m+1) or N<=2
    if N in [40,41,44,45,71,72,250,251]:
        print("N M",N,M)
for r in range(2,10):
    for R,d,N in product([r,r+3,101],[1,2,5],[1,2,45,2**32]):
        E = sbexp(r,R,d,N)
        assert E>(4*N*r**4*R**r).bit_length()
        assert factorial(r)**2>=r**r and (r==2 or factorial(r)**2>r**r)
        assert r*(r-1)**2<4**r*(r+1)**2
        assert comb(R,r)*r*r<=r*r*R**r
# 2/3 < log 2 < 7/10 and 1 < log 3 < 11/10
a,b,c,d = F(2,3),F(7,10),F(1),F(11,10)
assert 2*b<1+a and 3*a>1+b and 8*a>1+b+d
assert 2*c>1 and 4*c>1+b+d and b+d<2
assert (8*a>1+5*b)
assert 4**2*3**2==144 and 4**3*4**2==1024
print("conic, lattice, cutoffs PASS")
```

```text
conic 2 6 1 1 1
conic 2 6 1 4 3
conic 5 30 3 27 12
conic 6 42 1 4 2
conic 4 20 4 16 7
conic 137438953472 18889465931616019808256 3 27 2
N M 40 39
N M 41 40
N M 44 43
N M 45 43
N M 71 43
N M 72 44
N M 250 44
N M 251 45
conic, lattice, cutoffs PASS
```

#### Grid.py

Source `8c80fec2daaacca37e1c9e3ff766f3936ebfb4fb21c4166d0456712b3bee38a0` · output `80d773613177e90384cf9936b712acbaf5375146114cd9b137e66312411b46f5`.

```python
from fractions import Fraction as F
from math import isqrt,gcd,factorial,prod
def rankcheck(P,Q,a,b,L,K,R):
    G = [(b*i+a*j,P**i*Q**j) for i in range(R+1) for j in range(R+1)]
    assert gcd(P,Q)==1 and max(a,b)//gcd(a,b)>R
    assert len(set(t for t,u in G))==len(G)
    assert (R-L+2)*(R+1)>2**(L-1)*K
    piv = {}
    for t,u in G:
        v = [F(t**k*u**l) for l in range(L) for k in range(K)]
        for j in range(L*K):
            if not v[j]:
                continue
            if j not in piv:
                piv[j] = [z/v[j] for z in v]
                break
            v = [z-v[j]*w for z,w in zip(v,piv[j])]
    assert len(piv)==L*K
    for i,j in [(0,R),(R,0),(R-1,R)]:
        assert i*(a+b)-(b*i+a*j)==(i-j)*a
        assert j*(a+b)-(b*i+a*j)==-(i-j)*b
for P,Q,a,b in [(2,3,65,41),(8,9,19,18),(35,6,21,41)]:
    for L,K,R in [(2,2,3),(3,2,4),(4,3,7),(5,3,9)]:
        rankcheck(P,Q,a,b,L,K,R)
# No independent columns on the collapsed grid.
assert len({i+j for i in range(5) for j in range(5)})<25
print("grid rank and projection PASS")
L = 128
for q in [1,2,45,251,2**100]:
    E = 96**76*2**7*q**6*(2*q).bit_length()**7
    assert E>4096+8*q.bit_length()
    for extra in [0,1,17,4096]:
        h = 2**(4096+extra)*q**8+extra
        K = isqrt(h)
        R = isqrt((1<<130)*K-1)+1
        M = L*K
        assert (R-L+2)*(R+1)>2**127*K
        assert R**32<=h**9 and 4*h*R<h*h and 2*M<h
        assert 24**48<=h and 4*K*K>=h and 33*K<M//2
        assert 128**16<h and (8*128)**16<h**3
        assert 8*128*R<=K and 256*R<h
        # log h <= h^(1/8), hence K log h <= h^(5/8).
        assert h**7>(16*K)**8*h and h//q>=16*K
        assert 32*F(1,6)-F(1,8)>5 and K>2
print("symbolic budget boundaries PASS")
for t in [6**8,2**8*3**6]:
    assert t%6==0
    for p in [2,3]:
        y = t
        while y%p==0:
            y //= p
        assert y>1
    a = 1
    y = t
    for p in (2,3):
        while y%p==0:
            y //= p
            a *= p
    assert a==t and F(1,t*t)*F(1,a*a)==F(1,t**4)
    assert F(t,t**3)==F(1,a*a)
for a in [207,208,1477,1478]:
    H = 1<<a
    assert H**2>=H+1
    assert max(1,H)==H and max(H,H+1)==H+1
    assert H.bit_length()<2**12
print("weak equality and cap neighbours PASS")
```

```text
grid rank and projection PASS
symbolic budget boundaries PASS
weak equality and cap neighbours PASS
```

#### Field2.gp

Source `108aafd3700718366f45f38b626131a644b34eeb17b2a2093333d1a5f00ba5be` · output `bca2ec4630cdadb72db44b83b86e124a7ead3bdbe2db29d0cd7b98e29a10b09e`.

```gp
K=nfinit(x^2+5);
w=Mod(x,x^2+5);
u=(1+w)/2;
P=idealprimedec(K,2)[1];
V=concat(concat([P],idealprimedec(K,3)),idealprimedec(K,5));
L=[1,0;0,1;1,u;u,0];
z=[1,u]~;
frames=[[1,3],[4,2],[1,2],[1,2],[3,1]];
need(t)=if(!t,error("assertion failed"));
av(t,j)=if(t==0,0,if(j==1,norm(t+0*w),idealnorm(K,V[j-1])^(-idealval(K,t,V[j-1]))));
sz(y,j)=vecmax(vector(#y,i,av(y[i],j)));
need(K.disc==-20 && #V==4 && idealnorm(K,P)==2 && idealval(K,u,P)==-1);
need(idealpow(K,P,2)==idealhnf(K,2));
need(idealhnf(K,idealadd(K,2,1+w))==idealhnf(K,P));
need(prod(j=1,5,av(u,j))==1 && prod(j=1,5,av(1+u^2,j))==1);
need(prod(j=1,5,sz(z,j))==3);
need(vecmax(vector(4,i,prod(j=1,5,max(1,sz(L[i,],j)))))==3);
weights=[1,1,1];
lhs=1;
{
for(j=1,5,
  A=matrix(2,2,i,k,L[frames[j][i],k]);
  need(matdet(A)!=0);
  t=vector(2,i,av(A[i,]*z,j)/sz(z,j));
  lhs*=t[1]*t[2];
  k=if(t[1]<=t[2],1,2);
  line=if(frames[j][k]==4,1,frames[j][k]);
  weights[line]*=vecmax(t)/vecmin(t);
  for(i=1,3,
    y=L[i,];
    c=y*A^(-1);
    right=vecmax(vector(2,h,if(c[h]==0,0,t[h])))*max(1,sz(y,j))*prod(h=1,2,max(1,sz(A[h,],j)));
    left=av(y*z,j)*av(matdet(A),j)/sz(z,j);
    need(if(j==1,left<16*right,left<=right))
  )
)
}
del=prod(i=1,3,weights[i])/vecmax(weights)^2;
need(weights==[5/4,3,5] && lhs==1/27 && del==3/4);
need([-u,1]*z==0 && prod(j=1,5,sz([-u,1],j))==3);
print("quadratic result ",weights," ",lhs," ",del);
```

```text
quadratic result [5/4, 3, 5] 1/27 3/4
```

#### Endpoint.py

Source `8114241d2ba4311181f22abc36df6ba599c655afb853f75bbae2a28add07c5e9` · output `ad7a4bf134a91fd6d9993690b7ee531d7963ac5520f3fcea652aa157eac3ad1c`.

```python
from pathlib import Path
source = Path("Flags2.py").read_text()
exec(source.split("for m in (4,8,32,256):")[0])
for H in (6**8,2**8*3**6):
    lhs,d,s = flags((1,-1,H),L[:4],{**f,3:f[2]})
    assert lhs*H**4==1 and (1,1,0) in s
    equal = [d*J**3==H for J in [6**8,2**8*3**6]]
    assert d*H**2==1 and sum(equal)==1
    print("closed endpoint",H,equal)
for H in [2**207,2**208]:
    lhs,d,s = flags((1,H),[(1,0),(0,1)],{0:(0,1)})
    assert lhs*H==d*H==1 and not s and lhs*H**3>1
    assert d*16**2<H
for m in (4,8,32):
    H = 2**m
    lhs,d,s = flags((1,-1,H),L[:4],{0:(1,0,2),2:(3,2,0)})
    assert lhs*H**4==1 and d*H**2==1 and (1,1,0) in s
print("excluded weak entry and permuted ties PASS")
```

```text
closed endpoint 1679616 [True, False]
closed endpoint 186624 [False, True]
excluded weak entry and permuted ties PASS
```

### Claim cards for coordinator ingestion

The report is untracked. Bind proof commits and spans at landing. No independent audit is claimed for these records.

```claim-json
{"id":"CLM-W22B-P4-001","rev":1,"rows":[18],"bin":1,"wall":"W1","title":"Wave 22B P4 · F1 · Short minimizing covector","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Any number field, $r\\ge2$, $N=n+1$, arbitrary labelled independent local frames. Weak entry holds and selected evaluations are nonzero.","statement_tex":"For $B_f=r\\log((r-1)!)+(r-1)^2H_0$ and $J_f=B_f+\\log(r\\,r!)+RH_0+\\binom Rr(\\log(r!)+rH_0)$, $\\Delta<dh/N-rdJ_f$ implies a nonzero normal of height at most $B_f$. The threshold with $J=J_f+(r-1)\\log r$ is inclusive.","open_gap_tex":"Large deficit remains open.","constants_exact":[],"scope_counterexample":"Zero evaluations give a row directly.","next_target":"Audit cofactor completion and labelled determinant costs.","requires":[],"kills":[],"aliases":[["invariant","flag deficit"],["constant","J_f"]],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-002","rev":1,"rows":[18],"bin":1,"wall":"W1","title":"Wave 22B P4 · Reviewer · Improved F1 endpoint","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Conditions of 001, allowing equality at $dh/N-rdJ_f$.","statement_tex":"The conclusion holds under $\\Delta\\le dh/N-rdJ_f$. A nonvanishing short minimizer has $\\mathcal R(y)>-dJ_f$.","open_gap_tex":"No uniform additional margin established.","constants_exact":[],"scope_counterexample":"Both binary replacement determinants saturating at infinity would force dependent rows.","next_target":"Recheck equality for complex frames.","requires":["CLM-W22B-P4-001"],"kills":[],"aliases":[["invariant","improved flag boundary"]],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-003","rev":1,"rows":[18],"bin":1,"wall":"W1","title":"Wave 22B P4 · Common flags and incompatible three-place entry","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Both literal entrances with a common adapted basis, or the explicit rational family in 003.","statement_tex":"In the split case $\\Delta\\le0$ suffices. At $(1,-1,2^m)$ the incompatible infinity, 2 and 3 flags give $\\Delta=-2h+\\log3$ and normal $X+Y$ for $m=8S_3$ with $R=5$.","open_gap_tex":"No classification of all flag systems.","constants_exact":[],"scope_counterexample":"The extra first line lies outside the two second planes.","next_target":"Test positive large deficit.","requires":["CLM-W22B-P4-001"],"kills":[],"aliases":[["object","adapted flags"]],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-004","rev":1,"rows":[18],"bin":1,"wall":"W1","title":"Wave 22B P4 · R1 · Signed three-form criterion","three_axis":"[equivalence | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Primitive $U,V$ with $UV(U+V)\\ne0$, rows $X,Y,X+Y$. Sorted absolute evaluations $A\\le B\\le C$, $P=(ABC)_{\\rm out}$.","statement_tex":"Weak entry for some frames iff $P^NH\\le C^N$. Minimizers satisfy $H^2\\mathrm{LHS}=P/C$ and $\\ell\\le\\Delta+\\log4$. Every binary normal has height $h$.","open_gap_tex":"No large-height saving on general inputs.","constants_exact":[],"scope_counterexample":"At (1,1) with T={2} the correction is sharp.","next_target":"Preserve outside multiplicity.","requires":[],"kills":[],"aliases":[["invariant","signed binary loss"]],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-005","rev":1,"rows":[18],"bin":1,"wall":"W1","title":"Wave 22B P4 · R2 · Actual frame correction","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Primitive integral binary rows and point, selected independent pairs with nonzero evaluations. Use the common-order product $D_T$, largest aggregated gap $M$ and infinity maximum $B_\\infty$ of 005.","statement_tex":"$\\ell=\\Delta+2\\log(D_TM/B_\\infty)\\le\\Delta+2\\log(\\Lambda C_L)$ for the finite determinant lcm and infinity Cramer bound.","open_gap_tex":"No bound on the deficit itself.","constants_exact":[],"scope_counterexample":"Common-order product can equal 6.","next_target":"Check primitive signs and repeated directions.","requires":[],"kills":[],"aliases":[["invariant","determinant correction"]],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-006","rev":1,"rows":[18],"bin":1,"wall":"W1","title":"Wave 22B P4 · Reviewer · Two-base interpolation determinant","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Coprime integers $P,Q\\ge2$, $a,b,N\\ge1$ integral, $H=\\max(P^a,Q^b)$ and $h=\\log H$.","statement_tex":"If $h\\ge\\max(2^{4096}N^8,(\\log(PQ))^{32})$, then $|P^a-Q^b|/H>e^{-h/N}$.","open_gap_tex":"Independent rank and approximation audit pending.","constants_exact":["4096"],"scope_counterexample":"A common exponent is reduced before projecting the grid.","next_target":"Attempt to break shifted elimination or Taylor rank.","requires":[],"kills":[],"aliases":[["mechanism","two-base interpolation determinant"]],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-007","rev":1,"rows":[18],"bin":1,"wall":"W1","title":"Wave 22B P4 · Reviewer · R5c for every exponent and moving index","three_axis":"[implication | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Rational binary triple $X,Y,X+Y$, primitive powers $(P^a,-Q^b)$ as in 006, $D=|P^a-Q^b|$ and $h\\ge(\\log(PQ))^{32}$.","statement_tex":"If $T$ avoids divisors of $D$, weak entry forces $h<2^{4096}N^8$. If $\\log(D/D_{\\rm out})\\le h/(2N)$ replace $N$ by $2N$ in this bound. R5c never meets both entries and $\\ell<2^{513}h^{7/8}$.","open_gap_tex":"General large extra prime factors remain open.","constants_exact":["4096","513"],"scope_counterexample":"Moving close primes may violate the base-size guard.","next_target":"Audit threshold and extension to extra finite support.","requires":["CLM-W22B-P4-004","CLM-W22B-P4-006"],"kills":[],"aliases":[["object","R5c"],["invariant","subexponential loss"]],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-008","rev":1,"rows":[18],"bin":1,"wall":"W1","title":"Wave 22B P4 · G1 · Positive conic lattice and sharp supremum","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Positive coprime $A+B=C$, $x=(A^2,AB,BC)$ and $H=\\max(A^2,BC)$.","statement_tex":"Normals are $(Bu,-Au-Cv,Av)$ over the integers, minimum primitive norm $\\max(A,B)$. At strict entry all normal heights exceed $1024$. The sharp unattained supremum of $\\log(C^2/H)$ is $\\log((3+\\sqrt5)/2)$.","open_gap_tex":"No exclusion of weak entry alone.","constants_exact":["1024"],"scope_counterexample":"The crossing is irrational.","next_target":"Test the defect-zero integer slice.","requires":[],"kills":[],"aliases":[["object","positive conic"]],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-009","rev":1,"rows":[2,18],"bin":1,"wall":"W1","title":"Wave 22B P4 · C1 · One-index conic exclusion","three_axis":"[implication | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Positive conic, both entries and the open Row 02 instance at $m$. Write $k_m=\\log K_m$, $\\beta_*=\\log((3+\\sqrt5)/2)$ and $S=S_3$.","statement_tex":"$\\log Q_T/h<1/(m+2)-1/N+(2(m+1)k_m+\\beta_*)/((m+2)S)$.","open_gap_tex":"No abc index discharged.","constants_exact":[],"scope_counterexample":"At N=45 the (1,6,7) example has zero defect and misses strict entry.","next_target":"Use genuine prime factors for zero defect.","requires":["CLM-W22B-P4-008","Row 02 NaturalInequalityAt at index m (open hypothesis)"],"kills":[],"aliases":[["invariant","conic outside defect"]],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-010","rev":1,"rows":[2,18],"bin":1,"wall":"W1","title":"Wave 22B P4 · V1 · Exact admissible indices","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Let $M$ be maximal under $m\\le n$ and $2^{12m+90}+2+\\lceil2\\log_2N\\rceil\\le E_3$.","statement_tex":"The diagonal changes at $43/44$. Indices $44,45$ first pass at $N=72,251$. For $M<n$ the old complement is $Q_T^{(M+2)N}<H^{N-M-1}$. The continuous thresholds decrease through admissible indices.","open_gap_tex":"Application still assumes the abc instance at M.","constants_exact":["72,251","43/44"],"scope_counterexample":"71 and 250 fail.","next_target":"Attack the N=45 squarefree outside factor.","requires":[],"kills":[],"aliases":[["index","variable conic comparator"]],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-011","rev":1,"rows":[2,18],"bin":1,"wall":"W1","title":"Wave 22B P4 · T1 · Restricted Row 18 gives polynomial abc","three_axis":"[implication | unchecked | universal]","status":"qualified","exec":false,"hypotheses_tex":"Assume rational Row 18 at $(2,3,0)$ with $X,Y,X+Y$ for all allowed support and frames.","statement_tex":"For all coprime positive $a+b=c$, $c\\le2e^{S_0}\\mathrm{rad}(abc)^{S_0}$ with $S_0=2^{2^{14}96^{76}}$.","open_gap_tex":"Antecedent open and exponent too large for Row 02.","constants_exact":[],"scope_counterexample":"Taking the full support gives weak at N=1.","next_target":"Seek a transfer retaining the printed exponent.","requires":["CLM-W22B-P4-004","Restricted Row 18 (open hypothesis)"],"kills":[],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-012","rev":1,"rows":[2,18],"bin":1,"wall":"W1","title":"Wave 22B P4 · T2 · Binary reverse transfer","three_axis":"[implication | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Signed triple of 004 with both entrances and the open Row 02 instance at $m$. Write $D=P/\\mathrm{rad}\\,P$.","statement_tex":"$\\log D/h<1/(m+2)-1/N+((m+1)k_m+\\log2)/((m+2)S_2)$. The diagonal comparator passes precisely at $0\\le n\\le39$.","open_gap_tex":"General fields, later indices and the premise remain open.","constants_exact":["39"],"scope_counterexample":"At (1,8) with T={3} weak first holds at N=18.","next_target":"Check rank-two outside prime powers.","requires":["CLM-W22B-P4-004","Row 02 NaturalInequalityAt at index m (open hypothesis)"],"kills":[],"aliases":[["invariant","binary multiplicity defect"]],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-013","rev":1,"rows":[2,18],"bin":2,"wall":"W1","title":"Wave 22B P4 · Unresolved integer slice","three_axis":"[conjecture | unchecked | class]","status":"conditional_sketch","exec":false,"hypotheses_tex":"Positive coprime $A+B=C$, $T$ contains the support of $AC$, $B_0$ squarefree, $N=45$ and $H=\\max(A^2,BC)$.","statement_tex":"Open test: does $B_0^{90}H\\le C^{90}$ force $\\log H\\le S_3(1+\\Sigma)$?","open_gap_tex":"No integer proof or counterexample.","constants_exact":[],"scope_counterexample":"A scalar substitute lacks genuine prime support.","next_target":"Use multiplicative realizability.","requires":["CLM-W22B-P4-008"],"kills":[],"aliases":[["object","zero-defect conic"]],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-014","rev":1,"rows":[18],"bin":2,"wall":"W1","title":"Wave 22B P4 · Exact AWS controls","three_axis":"[theorem | unchecked | finite_test]","status":"qualified","exec":true,"hypotheses_tex":"Finite domains and literal code of 014, including the R5c box $1\\le a\\le160,1\\le b\\le101$.","statement_tex":"Weak entry and $\\Delta\\le h/(2N)$ give counts $0,0,7$ at $n=1,2,5$. Every box point has normal height below $144$ and misses strict entry. The quadratic test has $e^\\Delta=3/4$ and $\\mathrm{LHS}=1/27$.","open_gap_tex":"Finite controls only.","constants_exact":["144","0,0,7"],"scope_counterexample":"The old half-height criterion is separate from strict entry.","next_target":"Replay ideal normalization and cap transitions.","requires":[],"kills":[],"aliases":[["object","R5c box"]],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-015","rev":1,"rows":[18],"bin":4,"wall":"W1","title":"Wave 22B P4 · N1 · Four first lines","three_axis":"[counterexample | unchecked | class]","status":"refuted","exec":false,"hypotheses_tex":"Rows $X,Y,X+Y,X+2Y$ with the determinant-one selected pairs in 015.","statement_tex":"At $(1,2)$ with $T=\\{2,3,5\\}$, $\\ell-\\Delta=\\log(25/4)>\\log4$. The sharp supremum for the indicated frames is $\\log9$.","open_gap_tex":"No strict-entry counterexample.","constants_exact":[],"scope_counterexample":"The sharpness sequence has support cost at least h.","next_target":"Use R2 with actual frame constants.","requires":["CLM-W22B-P4-005"],"kills":[{"target":"Unchanged log 4 correction for four lines","instance":"(1,2) at infinity, 2, 3, 5","keeps":"Weak entry, primitive rows and unimodular pairs","drops":"Restriction to three directions and strict entry"}],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-016","rev":1,"rows":[18],"bin":4,"wall":"W1","title":"Wave 22B P4 · N2 · Controlled rotation obstruction","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"R5c with $b\\ge j^2$ and $1/(2j)<b\\log3-a\\log2<1/j$ for $j\\ge3$.","statement_tex":"$\\Delta,\\ell\\to\\infty$ but $\\ell=o(h)$. Weak entry forces $N^2>h$ and thus precludes strict entry.","open_gap_tex":"This rotation argument alone concerns the selected sequence.","constants_exact":[],"scope_counterexample":"At each fixed index weak fails eventually.","next_target":"Check the all-exponent extension separately.","requires":["CLM-W22B-P4-004"],"kills":[{"target":"Fixed constant loss on three places","instance":"Controlled irrational rotation of powers of 2 and 3","keeps":"Fixed field, forms, support, eventual strict entry at fixed index and absence of permitted normals","drops":"Weak entry at that index"}],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-017","rev":1,"rows":[2,18],"bin":4,"wall":"W1","title":"Wave 22B P4 · N3 · Scalar relaxation at all indices","three_axis":"[counterexample | unchecked | class]","status":"refuted","exec":false,"hypotheses_tex":"Real conic relaxation with $n\\ge44$, $C=e^{2S}$, $B=C^{1-1/N}$ and $A=C-B$, formal $\\Sigma=R_T=\\log6$, $E=2\\log B$, $\\delta=0$.","statement_tex":"Both aggregate entries and every scalar abc-index inequality hold together.","open_gap_tex":"No literal arithmetic counterexample.","constants_exact":[],"scope_counterexample":"The radical is a formal logarithmic input.","next_target":"Use actual integer prime powers.","requires":["CLM-W22B-P4-010"],"kills":[{"target":"Closure from all scalar abc inequalities alone","instance":"Real conic of 017","keeps":"Addition, maximum, aggregate entries and every printed index bound","drops":"Integrality, coprimality and genuine prime support"}],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-018","rev":1,"rows":[18],"bin":4,"wall":"W1","title":"Wave 22B P4 · N4 and N5 · Suppression and averaging","three_axis":"[counterexample | unchecked | instance]","status":"refuted","exec":false,"hypotheses_tex":"Signed binary forms with the two separate inputs in 018.","statement_tex":"At $(1,8)$ outside radical substitution gives a false pass. At $(32,-27)$ the full-space score is zero and $\\Delta>0$.","open_gap_tex":"No failure of Row 18.","constants_exact":[],"scope_counterexample":"Neither point reaches the height threshold.","next_target":"Preserve multiplicities and a common evaluation.","requires":["CLM-W22B-P4-004"],"kills":[{"target":"Outside support suffices","instance":"(1,8), empty T and N=6","keeps":"Primitive point and signed forms","drops":"Outside multiplicities"},{"target":"Average subspace score implies a line","instance":"(32,-27), U the whole plane","keeps":"Exact local intersections and positive line deficit","drops":"Simultaneous splitting"}],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-019","rev":1,"rows":[18],"bin":4,"wall":"W1","title":"Wave 22B P4 · Reviewer · Large deficit with both entries","three_axis":"[counterexample | unchecked | class]","status":"refuted","exec":false,"hypotheses_tex":"Rank five, the fixed eight rows in 019 at infinity, 2, 3, $x=(1,A,H,1,1)$ with $H=3^b$, $H/2<A<H$ a power of 2.","statement_tex":"$\\Delta=\\log(A^2/(H+A))>h-\\log8$. At $N=2$ and $b=2S_5$ both entries hold. There are height-zero normals.","open_gap_tex":"No challenge to the allowed-normal conclusion.","constants_exact":[],"scope_counterexample":"At N=1 weak fails.","next_target":"Retain the short-normal alternative in any saving.","requires":[],"kills":[{"target":"Both entries force small flag deficit","instance":"Rank-five eight-row point in 019","keeps":"Fixed three places, both entries and independent frames","drops":"Absence of allowed normals"}],"aliases":[["object","large deficit with short normal"]],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W22B-P4-020","rev":1,"rows":[18],"bin":4,"wall":"W1","title":"Wave 22B P4 · Reviewer · Moving primes defeat unrestricted subexponential loss","three_axis":"[counterexample | unchecked | class]","status":"refuted","exec":false,"hypotheses_tex":"Binary coordinate circuit with $x=(p,-q)$ for nearby primes in $[\\sqrt X,X]$, $q-p=O(\\log X)$, $T=\\{p,q\\}$.","statement_tex":"$\\ell/h$ and $\\Delta/h$ tend to 1 with weak entry at $N=2$ and no permitted normal eventually.","open_gap_tex":"Strict entry always fails.","constants_exact":[],"scope_counterexample":"The support budget is at least h.","next_target":"Impose the strict support budget before testing a saving.","requires":["CLM-W22B-P4-004"],"kills":[{"target":"Uniform subexponential loss over moving supports absent strict entry","instance":"Nearby prime pairs","keeps":"Three places, fixed forms, weak entry and eventual absence of permitted normals","drops":"Fixed prime identities and strict height entry"}],"aliases":[],"proof_path":"attacks/wave-22/astra63_w22b_triage_p4.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

### Continuation and completion record v2

```text
=== CONTINUATION_STATE ===
CLAIM REGISTER = 001–012 proved for their stated scopes. All paper cards are single-lineage and unchecked.
OPEN ASSUMPTIONS = 013. No assumed Row 02 index or T1 restriction has been proved.
HUNCHES & HALF-PROOFS = none
NEGATIVE REGISTER = 015–020. Separate fixed support, moving support and the allowed-normal escape.
DO-NOT-REDO LIST = no uniform constant, no omitted multiplicities, no dimension averaging, no scalar-only conic closure.
KILL CRITERIA A–E = Section 5.
GATE C = 0/6 anchors, 0/41 files. No frozen import or kernel result. Both target files open.
GATE D = 0/6 anchors, 0/41 files. No external theorem imports.
RESEARCH LEVERAGE = HIGH for the two-base determinant estimate and the separation in 019.
AUDIT NEEDED = Blind Carbon on 006–007, 001–002, 019 and 005, then 009–012 and 017.
NEXT ATTACK = Control the true outside factors in 013 at N=45.
DELIVERABLES = One report with six inline replay units. See digests below.
```

The record hashes the UTF-8 report with the report digest field replaced by 64 ASCII zeros, including the final LF. The literal file SHA-256 is supplied separately. The verifier digest uses the six source fences in order, including each final LF and excluding fence markers and transcripts.

```yaml
completion_record:
  proved: >-
    [theorem | unchecked | class] For any number field and labelled independent frames,
    weak entry and Delta at most dh/N-rdJ_f yield a normal of height at most B_f.
    For coprime powers the reviewer determinant gives D/H greater than exp(-h/N)
    at h at least max(2^4096 N^8, log(PQ)^32). Every R5c index is excluded at strict height.
    [implication | unchecked | class] C1 and T2 retain exactly their open abc instance.
  open_assumptions: >-
    The large-deficit case without a permitted normal, arithmetic realization of the zero-defect conic,
    every invoked Row 02 index and the T1 restricted Row 18 premise remain open.
    Finite evidence 014 covers only the coded controls.
  hunches: "none"
  refuted: >-
    The unchanged four-line constant, dimension averaging, radical substitution and scalar-only conic closure fail.
    Large deficit coexists with both entries and a normal. Without strict entry moving primes defeat uniform subexponential loss.
  do_not_redo: >-
    If support cost or allowed normals are dropped, restrict the conclusion.
    If only the telescoping identity is used, credit no saving.
    If actual prime factors disappear, reject full arithmetic closure.
  gate_c_delta: "0/6 anchors, 0/41 files. No new whole-file paper or kernel credit."
  gate_d_delta: "0/6 anchors, 0/41 files. No external theorem imports."
  research_leverage: "HIGH — a direct height bound on the fixed-prime obstruction and a simultaneous three-place separation."
  audit_needed: "Blind Carbon on the two-base determinant, endpoint strictness, rank-five example, multiplicity correction and scalar model."
  next_attack: "Prove or refute the genuine integer implication B_0^90 H <= C^90 implies log H <= S_3(1+Sigma) in 013."
  deliverables_sha256:
    report: "attacks/wave-22/astra63_w22b_triage_p4.md e9215d8230276877d34211a2fc8c830cd34f92c7757ccdb1b5b89e006b9f2f45"
    verifier: "inline sources in order 6d19bb286c73c98809a93da3b230d4e83acef5618dcd1743f6e99480378243e6"
    inbox: "none"
```

**EE Feedback** · EE retrieved the certified R5a/R5c split and the bounded-normal correction, which identified the two different entrance tests.
The composite repair card changed status during review. Surface the live subclaim scope and line 374 beside the box result.
