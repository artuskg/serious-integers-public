# The restricted response ideal at 53,130 and two translated traces

**Lane 4 · Round 7 · 13 December 2026 · Gate C 0/6 · Research leverage HIGH**

The four-entry filter generates **exactly** $1,579,253,760\mathbb Z$ at level 53,130. Its retained head already suffices. Two integral witnesses, checked on all competing directions, give a primitive lift by Bézout. Their heights are large. Cap two survives the ideal test.

At level 330 the published 79 vectors miss an index of $1,520,274,238,120,257,064$. Their entire coset through the supplied height-eight witness fails at seven. I give a saturated height-two basis and leave the unrestricted minimum at $[7,8]$.

The elliptic argument removes every condition at $M$ for the actual A14 numerator family. A separate bound removes precision at both $M,N$ under a quantitative conductor-loss test. An unconditional extension to algebraic points uses overlap of conjugate component classes. These are pointwise results. The question with arbitrary split phases, unrestricted square part and unrestricted trace remains open.

## 1. LOAD-BEARING PROVED

List B. Results below are paper proofs or exact computations. There is no Lean certification. [R6](astra63_w20_lane4_r6_hostile_audit_w20_big3_salvage.md#L47-L157) denotes the A14 audit at `dc12a72`. [T2](astra63_w20_hostile_audit_w20_big4_turn2.md#L207-L239) denotes the BIG4 Turn 2 audit. V denotes the [standalone verifier](../checks/astra63_w20_lane4_r7_r29_laurent_53130_check.py).

### 1.1 The integral response ideal, including both inclusions

**EXACT-COMPUTED [theorem | independent_audit | instance].** Use T2's $N=53130$, supplied optimal degree $m=1579253760$ and rational newform $f$ of the minimal model $[1,-24117218,0,145410048000000,0]$. The independent period calculation is [here](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L79-L123). We use the full Petersson complement at level $N$, including every old dilation. For integral $u_n$ on the prescribed base indices the row is
\[
 \sum_n u_n(a_n+a_{2n}-a_{3n}-a_{6n}).
\]
It must vanish on that complement. Its possible responses on $f$ form the same ideal on **either** the 9,216 head inputs **or** the prescribed 199,353 inputs. Both ideals are $m\mathbb Z$.

**Input.** [V coefficients](../checks/astra63_w20_lane4_r7_r29_laurent_53130_check.py#L162-L194) rebuilds $a_n$ by PARI `ellan` through 2,041,072. At $2,3,5,7,13,17$ the entries are $1,-1,1,-1,2,-2$. Take $(n,6)=1$ through 27,648. The union of all head orbits with the full Sturm prefix costs 46,080. Add 190,137 complete orbits from larger coprime bases by descending $|a_n|$, smaller index first on ties. Leave the three fillers unweighted. The sorted little-endian unsigned 32-bit base list hashes to `92b22c987a710b6ff19350e012559f810c56183194e5fc234df4eca85b0af7b7`. Its filtered mass is 964,415,828.

**Divisibility.** Every filtered integral row is an integral infinity row. The [squarefree cusp tangent argument](astra63_w20_audit_w20_big4_turn1_and_b01_divisibility.md#L56-L73) gives $m\mid q$ for every response $q$. Equivalently, the semistable optimal quotient has Manin unit at each prime and its dual has primitive differential-dual inclusion. Applying an integral Hecke word to the width-one cusp tangent gives an integral vector, here $(q/m)$ times that primitive vector up to a unit. No inversion of 2 or 3 is allowed in this inclusion.

**Proving that a small matrix suffices.** Use the right homological action and $W_2,W_3$ signs $-,+$. On a primitive packet with a raising prime $p\in\{2,3\}$, the two dilations on indices prime to $p$ give a single sequence after filtering. With $h(z),p h(pz)$ they give multiples $1+a_p(f)a_p(h),\,p a_p(f)$ of that sequence. On a native packet the multiplier is zero for a wrong sign and two otherwise. Tensor over 2 and 3. For each compatible primitive embedding there is one copy for each remaining old dilation. This is exactly the dimension count of the $(-,+)$ sign space because $W_p$ swaps the normalized raising pair. It is also a spanning list for sequences
\[
 n\longmapsto \ell(T_n v),\qquad (n,6)=1,
\]
with $v$ in that sign space and $\ell$ any linear functional. Indeed at each other raising prime the algebra on a pair is spanned by $I,U_p$ by its quadratic recurrence. Its sequences are spanned by the undilated coefficients and the shift supported on multiples of $p$, by the same recurrence and the first two coefficients. There is no assumption that $I+U_2$ kills the oldspace. At good primes use the ordinary Euler recurrence. Thus the **non-target** sequence span, even before restriction to the head, has dimension at most $3448-1$.

**Independent symbol construction.** [V graph and manin](../checks/astra63_w20_lane4_r7_r29_laurent_53130_check.py#L194-L334) works in the minus quotient of rational relative modular symbols. Complex conjugation fixes all cusps at squarefree level, so the boundary has zero minus part. Eichler–Shimura identifies the absolute minus part with one copy of the weight-two system including multiplicities. Use CRT order on $\mathbb P^1(\mathbb Z/N)$ with digit $d/c$ or infinity. Quotient bottom rows by reversal $(d,-c)$ and reflection $(-c,d)$, both with sign minus, then by oriented triangles $(c,d),(d,-c-d),(-c-d,c)$. The 165,888 rows give 41,456 signed variables, 27,664 distinct nonzero triangle relations and 27,663 independent pivots. The tree substitutions check **every** relation, including the omitted root. Their common scale is two. The dimension is 13,793.

[V paths](../checks/astra63_w20_lane4_r7_r29_laurent_53130_check.py#L55-L125) reduces the paths from infinity by consecutive convergents. For $v=\{\infty,1/37\}+3\{\infty,1/41\}$ compute $T_n v$ via the matrices $(a,b\,;0,d)$ with $ad=n,(a,N)=1,0\le b<d$. The global sign on the stored paths is immaterial. Action matrices on the lifts undo this sign. In particular `X[0]@T == 2*X[row]` at all four probe primes. The $W_p$ representative has rows $(pa,-b),(N,p)$ with $pa+(N/p)b=1$. The stored involutions square to $4I$, commute, and give $\mathrm{tr}((2I-W_2^{\rm stored})(2I+W_3^{\rm stored}))/16=3448$.

In unscaled notation form the commuting operator
\[
 P=(T_{13}-2)+3(U_5-1)+5(U_7+1)+11(T_{17}+2).
\]
Take 3,448 coordinates of $T_n v P(1-W_2)(1+W_3)$, clearing a common scale and dividing each nonzero column by its content. This gives $A$ of shape $9216\times3448$, signed little-endian 32-bit row-major SHA-256 `ff1bb40c5c5a5edafada90f0c95e14ee22db42f1917bbf26673a8ba98b86a24a`. Since $P$ kills the entire rational target summand, every column belongs to the non-target sequence span just bounded. A square minor of 3,447 chosen columns augmented by the **actual** $a_n(f)$ column has invertible reduction modulo 524,287. Thus the 3,447 columns exhaust the required span. This rank argument protects against accidental annihilation of another packet and against missing old or conjugate rows. The combination without $T_{17}$ had rank 3,435 modulo 65,521 on the same path. It was discarded as a rank certificate.

**Integer witnesses.** [V lift and product](../checks/astra63_w20_lane4_r7_r29_laurent_53130_check.py#L336-L431) contains two 3,448-row minor proposals, permutations and denominators. They came from pivoting at 2 and 3 followed by rational reconstruction. The proof checks the two modular inverses independently, lifts the last unit vector through 278 base-524287 digits and centers after multiplying by each submitted denominator. All scaled integer products are rechecked against **all 3,448 columns** and the target. In the inverse, all reduced entries have magnitude at most $p/2$, and $3448p^2<2^{51}$. In direct verification we use signed 17-bit chunks and test the absolute sum bound before integer-valued matrix products, then Horner evaluation with arbitrary precision. No real tolerance certifies a rank or equation. A separate GMP multiply-add replay agreed.

| Lift | Response before orbit factor, bit length | Orders at $2,3,5,7,17$ | Largest coefficient, bits |
|---|---:|---|---:|
| First | 5,152 | $13,4,1,1,1$ | 5,148 |
| Second | 5,149 | $19,4,1,1,1$ | 5,144 |
| Bézout | 29 | $13,4,1,1,1$ | 10,267 |

The **full** gcd of the two denominators is $394813440$, with no other factors. V takes the least nonnegative inverse of the first reduced denominator modulo the second, uses the complementary signed coefficient and checks the resulting vector directly. It has 3,453 nonzero base entries. Its 9,216 signed lowercase hexadecimal coefficients, one per line including zeros with final LF, hash to `76c9351900899e341d885fb91e8a3bab4fd8640c99ab5b040713d6977d100f13`. The orbit factor is $1+1+1+1=4$. This proves the reverse inclusion. Since $m<2(964415828)<2m$, the only nonzero cap-two candidates remain $\pm m$. The prescribed ideal kill does **not** fire.

### 1.2 Level 330, exactly what the frame can do

**EXACT-COMPUTED [theorem | independent_audit | instance].** Use the fixed $65\times144$ integral equations $Rx=b$, target index 2 and response 2240 from [T2's change of basis and LP](../checks/astra63_w20_big4_turn2_audit_check.py#L884-L936). V embeds that system, the old witness $u$, frame $F$ and LP data. This test begins at those exact rows. Modular provenance is inherited from T2. The verifications are [here](../checks/astra63_w20_lane4_r7_r29_laurent_53130_check.py#L443-L540).

* The rational supporting row $M=lR$ has $lb=2240$ and $\|M\|_1=1942395770108724296240/5992185623806478627$. A rational unit-box solution for the proportional right side proves equality in the real bound. Thus cap six fails. The supplied $u$ has height eight and $Ru=b$.
* $F$ has rank 79, height two and Smith factors $1^{78},1520274238120257064$. The full pool of 650 relations does generate the saturated kernel, since every new basis vector occurs there up to sign (checked against the recorded pool). Starting from the prior integral basis I exchanged 25 rows at unit coordinates, then optimized the largest column sum by more such exchanges. V supplies the resulting $79\times144$ matrix $B$ itself. It verifies $RB^t=0$, all 79 Smith factors one and height two. Rank-nullity then proves saturation. The largest absolute column sum drops from 77 to **57**, giving sup covering radius at most $57/2$ by coordinate rounding. The gcd in physical column 33 is two, so no full height-one frame exists. These conclusions use the new basis directly, with no reliance on heuristic search or the pool count.

**Entire old coset excluded.** Order the 80 nonzero prices by decreasing absolute value. Put $p_0=5992185623806478627$, $w_i=p_0|M_i|/560$ and $d_i=7-\operatorname{sgn}(M_i)x_i$. Necessarily
\[
 0\le d_i\le14,\quad d_i\in\mathbb Z,\quad
 \sum w_i d_i=7\sum w_i-4p_0=311204631133139195.
\]
In $u+\mathbb Z^{79}F$ the defect belongs to $d^0+\mathbb Z^{79}C$ with $d^0$ from $u$ and $C$ the signed active columns of $F$. For every prefix length $k=35,\ldots,60$, V constructs rational columns $a$ with $Ca$ integral. It eliminates the first $k$ columns by Hermite reduction, reduces the dual of the residual row lattice with weighted LLL and BKZ, tries pair sums and differences, and lifts through the leading block. **Every proposal is checked on the original $C$.** Since $Cw=0$, subtract $\min_{i>k}(a_i/w_i)w$ to make tail entries nonnegative. With $\rho=\max_{i>k}a_i/w_i$ and residual budget $L$, a necessary test is
\[
 \left\{a\cdot d^0-\sum_{i\le k}a_i d_i\right\}\le \rho L.
\]
This is the fractional part of a nonnegative tail sum. For scale $T=2^{52}$ store floors of the constant and head residues times $T$, and $\lceil T^2\rho\rceil$. The integer residue after adding one is the exact scaled tail plus an error in $[0,1+14k]$ modulo $T$. The upper test uses the floored scaled allowance plus 2048. All products fit unsigned 128 bits, and wrap in the head sum preserves residues because $T\mid2^{64}$. Thus only impossible prefixes are removed. No inactive coordinate is needed.

The [enumerator](../checks/astra63_w20_lane4_r7_r29_laurent_53130_check.py#L126-L161) visited 38,001,144 tested prefixes over levels 35–60. The last layers give the following exact counts.

| Length | Visited | Survived |
|---:|---:|---:|
| 35 | 504,059 | 50,879 |
| 55 | 977,741 | 34,383 |
| 56 | 382,389 | 7,822 |
| 57 | 94,716 | 1,566 |
| 58 | 20,563 | 118 |
| 59 | 1,713 | 3 |
| 60 | 45 | 0 |

The transcript SHA-256 is `f3cbb37417eae98f4d1128db2652d76a31b05632e75e8432ce59903f637a0ce8`. Distinct valid cut proposals can change counts. The minimum in **this coset** is eight. Negation gives the same result for the opposite coset at opposite response. The full affine problem still has other cosets.

### 1.3 Two traces remove the $M$ condition

**PROVED-FULL [theorem | independent_audit | class].** Let $p\ge11$ be odd, $4\mid M$, $M\ge16p$, $N=M+1$, $r=(M/N)^p$, $S=4M^p-N^p=S_0 f_S^2$ with $S_0$ squarefree. Put
\[
 \lambda=(1+\sqrt{-S/N^p})/2,\quad E:y^2=x(x-1)(x-\lambda),\quad
 D_M=2p\log M-8\log2,\quad D_N=p\log N,\quad D=D_M+D_N.
\]
Here $D>159$, $D_M=2D_N-\epsilon$, $0<\epsilon=8\log2+2p\log(N/M)<23/4$. For $x(P)=\alpha\lambda+\beta$ with $\alpha,\beta\in\mathbb Q$ put $b(P)=(x(P)+\overline{x(P)}-1)/2$ and $T_i=(i,0)$ for $i=0,1,\lambda$.

**A14 without any $M$ precision.** For $D\ge480$, $\alpha\ne0$ and $v_q(\alpha)\ge p v_q(N)$ at every $q\mid N$, *every* rational $\beta$ gives $\widehat h(P)\ge D/10000$, with no restriction on $S$ or denominators at $M$. This includes the original rational A14 hypothesis with all its $M$ congruences dropped. It also proves nontorsion in this range. For all $D$ the printed pointwise budget for every nontorsion $P$ of this family follows below.

**More general quantitative test.** At each bad prime use rational valuations, discriminant order $T$ in the minimal split model and the two embeddings of the quadratic coordinate field, counting local embeddings with multiplicity. Write $\theta_i$ for Tate phases, $\delta_i=1-2\|\theta_i\|_{\mathbb R/\mathbb Z}$. Set
\[
 \mathcal E=\sum_{q\mid N}T|\delta_1-\delta_2|\log q .
\]
Suppose $P,2P$ are finite and the four points $P,P+T_0,2P,2P+T_0$ are finite with nonzero centered traces. Then
\[
 \boxed{3\widehat h(P)\ \ge\ D/288-7747/5120-\mathcal E/8.} \tag{1}
\]
At $D\ge480$ this gives $D/10000$ for zero defect and $D/20000$ for $\mathcal E\le D/1024$. On $N$, already $v_q(\alpha)\ge T/2$ implies matching phases up to sign. Indeed $x-\bar x$ is integral there. If $x$ has negative order the two orders coincide, otherwise both scaled $X$ have order at least $T/2$. The valuation formula below determines $s$ by clipping the coordinate order to $[0,T/2]$. This weaker half-precision suffices whenever the four traces are usable.

**Proof.** Use [R6's local normalization](astra63_w20_lane4_r6_hostile_audit_w20_big3_salvage.md#L62-L76) and [its midpoint identity](astra63_w20_lane4_r6_hostile_audit_w20_big3_salvage.md#L116-L132). The normalized multiplicative height and the coordinate with zero at the half-component point $U$ obey
\[
 \ell=i_P+T(\delta^2/8-1/24),\qquad
 v_q(X)=s+2i_{P-U}-2i_P,\quad s=T(1-\delta)/2.
\]
Here $i$ denotes nonnegative formal intersection. It is positive only on the zero component. At $M$ use $x$ at the branch near zero and $1-x$ at the other, divided by $-4$ at 2. Thus $T=2p v_q(M)-8v_q(2)$. At $N$ use $X=x/\lambda$, $T=pv_q(N)$. The identity also gives the asserted clipping at $s=0,T/2$. The conjugates have equal archimedean modulus, $|b|\le |x|+1/2$, and $\ell_\infty\ge\frac12\log^+|x|-\log2$.

For each usable point add $1/4$ of the product formula on its own $b$. At good primes the order is at least $-4\bar i$ where bars on heights mean the local average. At $M$ twice $b$ is a difference of the two branch coordinates. Their extra dyadic order two pays the division by two. Thus $v_q(b)\ge T(1-\max\delta_i)/2-4\bar i$. At $N$ the bound is $-T\max\delta_i/2-4\bar i$. At infinity the total cost is at most $\log2+\frac14\log(3/2)<4/5$. Consequently the two adjusted lower bounds per unit $T$ are
\[
 M:\quad 1/12+g(x,y)/16,\qquad N:\quad -1/24+g(x,y)/16,\qquad
 g(x,y)=x^2+y^2-2\max(x,y),
\]
where $x,y$ now denote the two $\delta$'s.

Average this inequality for a point and its $T_0$ translate. At $M$ the translation flips exactly one of the two phases in $\delta$ coordinates, since the other branch has smooth reduction at $T_0$. At $N$ it flips both. Order $a,b$ as the smaller and larger of $\min(x,1-x),\min(y,1-y)$. Direct expansion gives
\[
 \tfrac12(g(x,y)+g(1-x,y))=-3/4+a^2+(1/2-b)^2,
 \qquad g(1-x,1-y)=g(x,y)=-1/2+(x-1/2)^2+(y-1/2)^2-|x-y|.
\]
Add half of the corresponding averaged inequality at $2P$. Doubling sends $x$ to $|2x-1|$. At $M$ put $z=\max(a,1/2-b)$. The first excess is at least $z^2$. Both folded distances after doubling are at most $2z$, so the second excess is at least $(1/2-2z)_+^2$. The weighted sum is at least $1/24$ by minimization at $z=1/6$. At $N$ the two separate squares each give $1/24$ by the same calculation, and the absolute difference at most doubles. The constant part is $-(3/2)(7/192)\epsilon$. The positive term is $(D_M+2D_N)/384\ge D/288$. With $\epsilon<8(7/10)+1/8$ this proves (1). The [phase checks](../checks/astra63_w20_lane4_r7_r29_laurent_53130_check.py#L542-L605) test both folds, the asymmetric loss and all constant comparisons.

**Zero traces.** A14 excludes $O$ and two-torsion. There is no order-four point with $x$ in $F=\mathbb Q(\lambda)$. Halving $T_0,T_1$ requires a square root of $\lambda,1-\lambda$ respectively, whose norm $r$ is nonsquare because $p$ is odd and consecutive positive $M,N$ cannot both be squares. Halving $T_\lambda$ requires $\sqrt{-r}\in F$, equivalent to $M^p/S$ being a rational square. But $(M,S)=1$ and $S\equiv3\bmod4$.

Use the involution $\sigma(x,y)=(1-\bar x,i\bar y)$ on complex points. It swaps $T_0,T_1$ and fixes $T_\lambda$. A zero trace means $\sigma P=\pm P$. A zero translated trace means $\sigma P=\pm P+T_\lambda$. If $b(2P)=0$ then $\sigma P=\pm P+U$ for $U\in E[2]$, and applying $\sigma$ twice forces $\sigma U=U$, hence one of the preceding cases. If $b(2P+T_0)=0$ then one of $\sigma P\pm P$ halves $T_\lambda$. Its $x$ is outside $F$. Yet the two addition abscissae form an unordered pair defined over $F$, since the original abscissae are in $F$ and changing a square-root sign only exchanges the sums. In the coincident-abscissa case the first zero-trace case already applies. Otherwise the other abscissa must also halve $T_\lambda$. Subtracting the doubled equations gives $4P=O$, impossible.

It remains to treat $b(P)=0$ or $b(P+T_0)=0$. In the first case $x=1/2+\alpha(\lambda-1/2)$ is integral at $N$. In the second, using $x(P+T_0)=\lambda/x$ gives $\operatorname{Norm}(x-\lambda)=r$ and
\[
 4b(P)^2=1+\alpha(2-\alpha)(4r-1).
\]
Again $x$ is integral at every prime of $N$ by full numerator precision. Thus $\delta=0$ there and both $2P,4P$ have $\delta=1$. Apply the raw heights to $2P$ and half the height of $4P$. At $M$, $\delta^2+(2\delta-1)^2/2\ge1/6$ gives $-1/24$ per unit $T$ after including the two constants. Hence
\[
 12\widehat h(P)\ge D_N/8-D_M/24-(3/2)\log2\ge D/72-21/20>12D/2000 .
\]
This finishes all zero cases without a product formula on zero.

### 1.4 A second removal of precision and an algebraic-point extension

**PROVED-FULL [theorem | independent_audit | class].** Now let $P$ be nontorsion with $x(P)\in F$, $D\ge480$, with **neither** local precision imposed. Write $x(kP)=\alpha_k\lambda+\beta_k$ in $F$, $1\le k<48$. Define $G_k=\gcd(B_k,f_S)$ for the positive reduced denominator $B_k$ of $\alpha_k$. If some $\alpha_k=1$, R6 §1.3 case 3 applies to $kP$ since $b(kP)=0$ would make it $T_\lambda$. Thus $\widehat h(P)\ge D/(800\cdot47^2)>D/2000000$. Otherwise let
\[
 X_k=\sum_{q\nmid2MN}
 \big(4\bar i_q(kP)-(v_q(B_k)-v_q(f_S))_+\big)\log q,\qquad
 Z=\frac{\sum_{k=1}^{47}2(48-k)(\log G_k-X_k)}{48\cdot47}.
\]
Then $\widehat h(P)\ge D/2000000$ whenever $Z\le D_N/4$. In particular **$f_S\le N^{p/4}$ suffices**, without any denominator or splitting restriction. This is a second family theorem. It does not need a nonzero centered trace.

**Proof and quantified residual.** Every $X_k\ge0$. At a good split prime the two coordinates differ by an element of valuation $v_q(\alpha_k)+v_q(f_S)$. Thus the total pole order is at least the displayed positive part. At an inert prime both have at least that pole order when positive. At a ramified prime with positive integer excess $u$ they both have pole order at least $u-1/2$. These are exactly the pole sums $4\bar i_q$. In particular a paid denominator at a split prime with no cancellation adds its entire excess to $X_k$. At each good prime adding $v_q(\alpha_k-1)/4$ costs at most the local part of $(\log G_k-X_k)/4$.

At $M$ take the difference of the two $x-\lambda$ values divided by $\lambda-\bar\lambda$, a unit there. Each $x-\lambda$ has order at least $s-2i_P$ in its branch, including at 2. This gives the same $M$ lower bound as in §1.3. At $N$, after division by $\lambda-\bar\lambda$ the height of poles pays any negative valuation in full, so one retains the raw Bernoulli terms. At infinity $|\alpha_k-1|\le3\max(1,|x(kP)|)$, giving cost at most $\log2+\frac14\log3<1$.

For $B_2(t)=\{t\}^2-\{t\}+1/6$, the identity
\[
 g(1-2\|s\|,1-2\|t\|)=2(B_2(s+t)+B_2(s-t))-2/3
\]
turns the adjusted $M$ bound into $1/24+(B_2(s+t)+B_2(s-t))/8$ with the two Tate phases $s,t$. At $N$ use $(B_2(s)+B_2(t))/4$. For $L=48$, sum with weights $2(L-k)/L^2$. The nonnegative Fourier coefficients of $B_2$ give a lower bound $-1/(6L)$ for each weighted sum, by including the diagonal of the $L$-point difference energy. Accordingly
\[
 \frac{L^2-1}{6}\widehat h(P)\ge
 (1-1/L)(D_M/24-1-Z/4)-(D_M+2D_N)/(24L). \tag{2}
\]
Substituting $D_N=(D+\epsilon)/3$, $\epsilon<23/4$ and $Z\le D_N/4$ proves the stated constant by an affine comparison starting at 480.

In particular a failure of the stated $D/2000000$ bound would require **simultaneously** $Z>D_N/4$, $\log f_S>D_N/4$, and, if all four traces are usable, the failure of (1) to certify that bound. Equation (2) gives the sharper threshold by solving its affine right side for $Z$. As $L$ grows the limiting loss threshold from this argument is $D_M/6-4$ for positivity before the $L^2$ height cost. This identifies precisely where this certificate stops. No assertion of simultaneous attainability is made.

**Arbitrary algebraic abscissae [theorem | independent_audit | class].** Keep this family of curves, $D>159$. Let $P,P'$ be points of equal canonical height, with $P+P',P-P'$ both of order at least 48 or infinite. At finite multiplicative places where their phases agree up to sign, count the normalized minimal-discriminant weight once. Suppose this weight totals at least $D/6$. Then $\widehat h(P)>D/10^7$. This accepts points with no rational-trace model. For example $P'$ may be a conjugate over the field of definition of $E$, and identity of component classes at the chosen places can be checked after base extension. A conjugate under the preceding semilinear isomorphism also has equal height.

At a matching place one sum or difference has zero phase. The two Fejér sums together pay at least $T(1-2/L)/12$ there and $-2T/(12L)$ elsewhere. All differences used are nonzero. The two archimedean costs sum to at most $2\log2$. By the parallelogram law the left side is at most $4L^2\widehat h(P)$. Thus
\[
 4L^2\widehat h(P)\ge (1/6-2/L)D/12-1.4>4L^2D/10^7.
\]
For quadratic abscissae, equal clipped phases at $N$ give weight $D_N>D/3$ for the involution, provided the order condition holds. The direct trace proof avoids the small-order assumption in A14.

**Literal archive cost [implication | independent_audit | class].** Use the split-semistable construction field containing $\lambda,i,\sqrt\lambda,P$ and any finite extension of degree $d$ over $\mathbb Q$. The comparison is also valid after passing to a common field to measure $P'$ since canonical height and the normalized mass are unchanged. By [R6's model and degree audit](astra63_w20_lane4_r6_hostile_audit_w20_big3_salvage.md#L88-L104), the required `Below` threshold is at most $dD/15$ for these curves, including the unnormalized bad sum. For each [archive embedding](../../statements_only/statements_only/LangSilvermanConjecture.lean#L304-L355), $c.\mathrm{canon}(mP+T)\ge3m^2\widehat h(P)$ for $m\ne0$ and torsion $T$ defined over the field. Thus $D/C$ suffices with multiplier $Cd/45$, e.g. $223d$ rounded up for the A14 result. These costs fit $(2d)^{10}$ for $d\ge2$ in the preceding large-height tests. They are far inside the printed $(2d)^{\operatorname{ack}(32,1)}$.

For $159<D<480$ and $x(P)\in F$, the construction field has degree at most 16. There are fewer than 45 rational bad primes by $\log(MN)\le2(480+6)/33+1/16$ and $\log2>0.69$. Put the first $12^{720}+1$ multiples of $P$ in a grid of 12 intervals per bad-place phase in that field. Two share a cell. Their difference $jP$ has all phase distances at most $1/12$. If $P$ is nontorsion this gives $j^2\widehat h(P)\ge13D/288-\log2>D/32$. As $j<2^{2880}$, $C=2^{5765}$ works over every further extension and fits the printed exponent (already $\operatorname{ack}(32,1)>6000$). This last argument is pointwise for nontorsion points. It does not assert nontorsion for the small-$D$ input family. These results concern the Lang–Silverman point clause, with no universal regulator or torsion claim.

**Beyond the Legendre family [theorem | independent_audit | class].** In fact let $E/K$ be any split-semistable elliptic curve with normalized minimal discriminant $D\ge1024$ and $H_\infty=\operatorname{mean}\log^+|j|\le D/32$. For the same paired-point and $D/6$ overlap conditions, $\widehat h(P)>D/10^7$ and the printed coefficient works for nonzero multiples plus torsion over any field of definition containing $K$. In particular for a quadratic extension and its conjugate pair the phase condition is automatic at inert and ramified multiplicative places of the base, because the split torus has trivial Galois action on components. The order hypothesis on both sums must still be tested.

Indeed in the fundamental region $Q=|e^{2\pi i\tau}|\le1/200$ and $-\log Q\le\log^+|j|+7$. For $Q\le1/1000$ use $|E_4-1|<1/3$ and $|\Delta_{\rm mod}|\le2Q$ as in R6, and above this cutoff use $\log1000<7$. By negation choose $0\le t\le1/2$ for the imaginary coordinate modulo the period lattice. The complex Tate product gives
\[
 \ell_\infty\ge -(-\log Q)/24-\log2-2\sqrt Q/(1-Q)\ge-\log^+|j|/24-2 .
\]
Here the first term is the Bernoulli minimum, the middle term bounds the initial factor and the last product estimate sums the two geometric series. Thus $4L^2\widehat h(P)\ge D/96-H_\infty/12-4\ge D/256$. The area formula in R6 gives stable height $\le(D+H_\infty+10)/12$ by the same estimate on $Q$, the product for $\Delta_{\rm mod}$ and $\Im\tau\ge\sqrt3/2$. The bad sum is at most $dD$. The model comparison and the embedding degree argument therefore give multiplier $10^7d/3<(2d)^{23}$. Only split semistability and the stated numerical hypotheses were used. Rational $j=2^{-k}$ for sufficiently large $k$, followed by split-semistable base change, supplies non-CM examples. On such a curve choose quadratic abscissae $x=n+\sqrt{h}$ with a fixed rational $h$ nonsquare in the base field and rational $n$ having sufficiently negative orders at every rational bad prime. Both conjugate points then lie in the formal neighborhood at every bad place. Infinitely many such $n$ avoid all equalities $x(jP)=x(jP')$ for $1\le j<48$ and the corresponding poles, since the nonconstant multiplication abscissa functions have no nonzero additive period. Use a model defined over the base and choose the ordinate square roots conjugately. The two points have equal height.

### 1.5 Full Laurent compatibility for composite pole orders

**PROVED-FULL [implication | independent_audit | class].** Assume the [full T2 Laurent dictionary](astra63_w20_hostile_audit_w20_big4_turn2.md#L207-L227) at a smooth point in characteristic zero. Finite principal parts are realized exactly when their Hecke combination vanishes. Products use actual Laurent series, regular tails included. The operators satisfy the commuting squarefree weight-two Hecke law
\[
 T_jT_a=\sum_{h\mid(j,a),\ (h,N)=1} hT_{ja/h^2}
\]
and bad $U_p$ are invertible. Let $a\ge2$ be the first positive nongap, with no primality assumption, and $b$ the least nongap not divisible by $a$. Then
\[
 \boxed{b\le2a-1.}
\]
If $T_a=0$ the stronger $b\le a+a/\ell$ holds for the smallest good prime $\ell\mid a$. Consequently for a two-generator semigroup $\langle a,b\rangle$ one has $g\le(a-1)^2$, and $g\le a(a-1)/2$ when $T_a$ is scalar. If $\gcd(a,b)=1$ these genus estimates hold even with more generators, by containment.

**Nonzero relation.** The earlier operators are independent. Write $T_a=\sum_{i\le k}c_i T_i$ with $c_k\ne0$, $k<a$, and lift $z^{-a}-\sum c_i z^{-i}$ with zero constant. In the square $T_{2a}$ reduces via $T_2T_a$ and possibly $-2T_{a/2}$ to indices at most $\max(2k,a/2)<a+k$. Every other term except $-2c_kT_{a+k}$ has smaller index. Hence $a+k$ is a nongap, giving the bound, with $k=1$ for a nonzero scalar.

**Zero relation.** If all factors were bad the operator would be invertible. For $j<\ell$ one has $T_{ja}=0$ and $T_{\ell a}=-\ell T_{a/\ell}$. Lift
\[
 X=z^{-a}+\sum_{i>0}b_i z^i .
\]
In $X^j$ for $2\le j\le\ell$, the new nonmultiple terms have coefficients $j b_{(j-2)a+r}$ at order $a-r$, $1\le r<a$. Earlier nonmultiple coefficients are zero by induction. A second regular term together with a new index cannot give a pole. Pure multiples contribute only operators already zero apart from the leading one. Independence below $a$ now forces the new coefficients zero until $j=\ell$, when precisely $b_{(\ell-1)a-a/\ell}=1$ survives.

In $X^{\ell+1}$ the leading $T_{(\ell+1)a}$ reduces to operators below $a$ by the displayed product law. Indeed any contributing $h>1$ divides $\ell+1$ and has all prime factors at least $\ell$, so $h>\ell$ and $(\ell+1)a/h^2<a$. This includes the easily missed $-3T_{a/3}$ when $\ell=2$ and $3\mid a$ is good. There is no pole of order $\ell a$ since the constant is zero. All smaller multiple operators vanish. The largest remaining nonmultiple pole has order $a+a/\ell$ and coefficient $\ell+1$. It forces that nongap.

In the **two-generator** case this last proof gives a further restriction. Every nongap $<2a$ other than $a$ equals the second generator. So $a+a/\ell=b$ and coprimality requires $a/\ell=1$. In particular **composite multiplicity and $T_a=0$ are incompatible with two generators**. Likewise $a+k=b$ in the nonzero case, forcing $(a,k)=1$. The genus bounds follow from the classical gap count $(a-1)(b-1)/2$ for coprime generators. [V laurent](../checks/astra63_w20_lane4_r7_r29_laurent_53130_check.py#L606-L630) tests the forced terms in 171 divisor cases. The proof does not replace a regular tail by a principal part or claim a converse ring construction.

### 1.6 Curved Vojta with klt ambient singularities

**PROVED-FULL [implication | independent_audit | class].** Use [R6 §1.5](astra63_w20_lane4_r6_hostile_audit_w20_big3_salvage.md#L198-L246). Allow a normal projective geometrically klt $q$-fold $Y$ in characteristic zero with $q\ge1$. Take ample Cartier $H$, Cartier $A\equiv eH$, and **Cartier** prime components $E_i\equiv d_i H$ of the section divisors, with $e>0$, $d_i\ge1$ rational. Require $(Y,\sum E_i)$ lc, including the dlt case. Use the input bases of a rank-$r$ section space. Define $c_i$ as the largest total vanishing of a basis on $E_i$ and on a fixed log resolution $\pi:Y'\to Y$ take the actual maxima $C'=\sum c'_v E_v$, $D'_j=\sum_{c'_v\ge j}E_v$. Then for a movable curve class $\gamma$ on $Y'$,
\[
 \sum_j\deg_\gamma^+\Omega^1_{Y'}(\log D'_j)
 \ge \gamma\cdot(C'-r\pi^* A).
\]
The geometric assertion is unconditional under these hypotheses. The arithmetic score bound retains [VojtaBothDegrees](../../statements_only/statements_only/VojtaConjecture.lean#L347-L354) on the smooth resolution, fixed number-field data, basepoint freedom, genericity, bounded degree and the negligible normalized discriminant and selected finite-place hypotheses of R6.

**Intersections and weights.** At most $q$ of the Cartier components meet at a geometric point. Indeed, select a prime through the point in the first effective Cartier divisor and use lc adjunction to its normalization. The different is effective and the other Cartier divisors restrict as effective Cartier divisors through a point above the given one. No other divisor contains the chosen prime, by lc. Repeat with a prime of the first remaining restriction. Coefficient one is forced by integrality and lc at its generic point. The curve case is immediate. This argument uses usual divisorial adjunction for an lc pair with a coefficient-one component, including normalization. It imposes no smooth-center blowup formula on a singular point.

Complete any list of at most $q+1$ components to $q+1$ ample Cartier divisors with empty intersection by general high multiples. Proper intersections follow by ampleness. Klt singularities are rational and Cohen–Macaulay, so these equations and their positive powers are regular sequences locally wherever they meet. For a negative ample Cartier twist its cohomology below $q$ vanishes by duality and Kawamata–Viehweg vanishing for the canonical sheaf with positive ample twist. Thus on every positive-dimensional partial intersection no negative multiple in numerical class has a section, by the Koszul complex. R6's filtration induction now applies verbatim at the level of weights. On the curve two disjoint flags split simultaneously. In higher dimension the order-$j$ graded piece for the last divisor restricts injectively with remaining weight $e-jd_i$. The other divisibility flags pass into the corresponding restricted flags because $(x^a)\cap(y^b)=(x^a y^b)$ for the two local equations. Summing the bounds and restoring the last weight proves $\sum_{i\in J}d_i c_i\le re$ for $|J|\le q+1$.

Give each $c_i$ length $d_i$ in decreasing order. If total length is at most $q+1$, set $m=0$. Otherwise take the value immediately to the right of position $q+1$. The top length uses at most $q+1$ components since $d_i\ge1$. Thus $m$ is integral and
\[
 m(q+1)+\sum_i d_i(c_i-m)_+\le re .
\]

**Repair for negative discrepancies away from the boundary.** Write $a_v$ for log discrepancy on $Y$ without boundary. The exact R6 difference
\[
 \sum_{j=1}^m (K_{Y'}+D'_j)-(C'-r\pi^*A)
\]
is the pullback of $mK_Y+rA-\sum(c_i-m)_+E_i$ plus exceptional coefficients
\[
 m(a_v-1)+\min(c'_v,m)-c'_v+\sum_i(c_i-m)_+v(E_i).
\]
Over the boundary $a_v\ge\sum v(E_i)\ge1$ by lc and Cartier orders. Use $c'_v\le\sum c_i v(E_i)$ to see nonnegativity there. Off the boundary the coefficient is exactly $m(a_v-1)$ and can be negative.

To pay it, the polynomial $\chi(\omega_Y(jH))$ has degree $q$ with positive leading coefficient by rank one. By vanishing some $1\le j\le q+1$ admits a nonzero section. Let $B\sim K_Y+jH$ be its effective Weil divisor, which is $\mathbb Q$-Cartier. The associated twisted top form extends across the resolution because $\pi_*\omega_{Y'}=\omega_Y$ for rational singularities. Consequently $\pi^* B+\sum(a_v-1)E_v$ is effective, using compatible canonical divisors. At primes over the boundary simply keep the nonnegative coefficient of $\pi^*B$ and use the full bracket above. Elsewhere use the extended section. After subtracting $m\pi^*B$ downstairs the remaining numerical class is a nonnegative multiple of $\pi^*H$ by the length inequality. This proves pseudoeffectivity of the displayed difference, also for $m=0$. Intersect and bound each determinant by positive HN degree.

The [rank-five normal coefficient](astra63_w20_lane4_r6_hostile_audit_w20_big3_salvage.md#L248-L266) is independent of the regularity of $Y$. The same original-field coefficient $27(1+H_{\rm row})$ applies when there is membership in a proper nonzero canonical HN term, by $\max_k k(\binom5k-1)=27$. Neither membership nor a singular version of the archive Vojta statement has been assumed as a conclusion.

### 1.7 Replay and hostile controls

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** Run `python3 -B attacks/checks/astra63_w20_lane4_r7_r29_laurent_53130_check.py --selftest` on the research worker. The optional `--checkpoint DIR` uses a private scratch directory. It reuses only the two hash-checked path tables. GP, a C++17 compiler, NumPy, SciPy, python-flint and fpylll are required. The frozen 330 rows and the proposed minors and denominators are compressed data within V. No repository matrices are read.

The worker ran at nice level 10 with two numerical-library threads. Its final replay exited zero. Stage receipts for the graph, integer products, frame and final verification were retained separately. The last receipt hash is `a84f78b704c2e715db4e46e015e5c62f639696185df2bf6affc4e0cfd758c741`. Of **44 deliberate mutations, 44 were rejected and none survived**. The phase and discrepancy grids each contain 4,225 tests. They are checks of formulas and constants, with the class proofs given above.

| Group | Rejected | Examples |
|---|---:|---|
| Elliptic | 12 | Mean for maximum, wrong flipped branch, doubled midpoint, missing conductor and Fejér costs |
| Laurent | 5 | Coprimality at 6, missing tail and wrong denominator |
| Geometry | 4 | Dropped negative discrepancy, false lc at a triple intersection, coefficient 26 |
| 330 | 10 | Rank as saturation, missing basis vector, clipping and cap six |
| 53,130 | 13 | Wrong native sign, wrong orbit multiplier, two-degree target and response-preserving corruption |

## 2. CONDITIONAL / PARTIAL / NUMERIC

List A. No universal anchor moves.

* **53130.** The full integral image is known on the restricted support. A cap-two solution still needs $A$-complement equations extended to the selected tail and integer coordinates in $[-2,2]$. The smallest positive certificate is a single such vector of base response $394813440$. A separating rational inequality or a complete integer exclusion would instead kill that box. The unrestricted support has its own equations.
* **330.** The unrestricted answer remains seven or eight. The saturated lattice gives substantially weaker cuts in the same order. A partial pass at depth 51 still retained 99,892,198 prefixes. No full exclusion follows. A witness on the original rows or a complete exclusion over the saturated kernel is needed.
* **R29.** With neither precision condition, a large conductor loss, little extra good-place pole cost and asymmetric or degenerate traces, the class of all nontorsion points is unresolved. The original request read literally as a positive lower bound for every nonzero centered trace without any precision is false, as §4 records. For nontorsion inputs, a uniform bound on $Z$ below the threshold of (2), or an independent payment for the deficit, would promote this route. We have no theorem that a large $f_S$ by itself forces small height.
* **R28.** The arithmetic implication still requires Vojta on the smooth resolution. For non-Cartier support one needs a replacement for the regular-sequence flags and the unit order over the boundary. No universal HN membership mechanism has been obtained.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH.** At 330 it may pay to choose a new set of residual equations after projecting out the inactive coordinates. For the full lattice a cut on two correlated tail sums might eliminate prefixes passing every one-dimensional interval. The missing step is a small, certifiable covering of the projected tail region. The large index of the first frame explains why its success alone gives little evidence for that step.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

Proposed rows for [ACTIVE_ERRATA](ACTIVE_ERRATA.md) only. The shared register was left untouched.

| Source | Tested claim | Verdict | Deciding witness and scope |
|---|---|---|---|
| T2 R21 | The $R=6$ response ideal is zero or a proper multiple of the degree | REFUTED | §1.1 supplies the primitive response already on the retained head. Cap two remains open. |
| T2 330 | The selected 79 height-two directions give the saturated kernel | REFUTED | One Smith factor exceeds $10^{18}$ in §1.2. T2 asserted a frame only. |
| T2 330 | Translating the supplied height-eight witness by that entire integer frame can reach seven | REFUTED | Exactly zero prefixes survive at 60. This concerns a single coset. |
| R29 | Drop both local conditions in R6 case 3 while keeping only $b\ne0$ | REFUTED | `[counterexample \| refuted \| class]` $x=0$ gives $T_0$ and $b=-1/2$ for arbitrarily large $D$. No obstruction to the nontorsion-only conjecture follows. |
| R29 | Pointwise combinations of raw and centered-trace phase floors alone ensure a uniform positive slope | BARRIER | On independent Haar phases the raw Bernoulli mean is zero and the mean of $g$ is $-2/3$. All nonzero integral multiplications and torsion translations preserve this distribution. The two adjusted means are $1/24,-1/12$ and $D_M/D_N\to2$. No finite fixed nonnegative combination yields a strictly positive uniform slope on unconstrained phases. This is a relaxation, with no assertion of global realization. |
| R23 | The forced second order is always coprime to composite $a$ by arithmetic alone | BARRIER | $a=6,\ell=2$ gives order 9. The numerical semigroups generated by $6,9,b$ for arbitrarily large $b$ prime to 3 have unbounded genus. No claim that they satisfy the full dictionary. |
| R28 | Ignore negative discrepancies off support or pay every non-lc center by the same local bracket | REFUTED | At an empty-support valuation with $a_v<1$ the bracket is negative for $m>0$. At the blowup of a triple point of lines on a surface, $a_v=2,c'_v=3,m=1,c_i=1$ gives $-1$. Three independent quadrics $xz,y(z+x),(x+y)(z+y)$ realize the local orders at $[0:0:1]$. This refutes a local payment rule only. |

The last example has distinct line factors and independence by the $y^2$ and $xy$ coefficients. The counterexample does not disprove the global inequality on every non-lc pair. The composite obstruction concerns a numerical inference. No squarefree modular curve counterexample is claimed.

## 5. DO-NOT-REDO & KILL CRITERIA

* **If** a proposed cap-two obstruction at 53,130 uses only divisibility by a proper multiple of $m$, **then** discard it for the stated filter. The Bézout vector settles that ideal. **If** a proposed small vector fails even one full complement row, **then** reject it before optimizing support.
* **If** a 330 proof works only in the old frame coset, **then** retire it as a global test. Use the supplied saturated basis. **If** a cap-seven vector passes all original rows and the exact box, **then** stop the exclusion.
* **If** a trace vanishes, **then** branch before taking a logarithm. **If** a proposed phase inequality is positive on every independent pair, **then** integrate it against Haar before searching examples.
* **If** the second nongap is not coprime to the first, **then** require the next gcd drop before inferring a genus ceiling. **If** a discrepancy is negative off the boundary, **then** retain the extended canonical section.

The Markdown hashes below zero only the 64 hexadecimal digits in the report and inbox slots in each document. The verifier slot uses its literal file hash.

```yaml
completion_record:
  proved: "[theorem | independent_audit | instance] The 53130 R=6 ideal is 1579253760 Z already on the retained head. The 330 frame coset has minimum eight and a new saturated basis has height two. [theorem | independent_audit | class] A14 needs no M precision for D at least 480 and admits a second conductor-loss test. [implication | independent_audit | class] Two-generator Laurent systems have genus at most (a-1)^2. R28 extends to klt ambient varieties with lc Cartier support."
  open_assumptions: "Cap two at 53130, unrestricted seven versus eight at 330, arbitrary split phases with large conductor loss, general HN membership and the arithmetic Vojta premise remain open."
  hunches: "Try joint projections of two tail sums in the saturated 330 lattice."
  refuted: "The original 79 directions are unsaturated and their supplied coset fails at seven. The unrestricted nonzero-trace height claim includes two-torsion. Empty-support negative discrepancy cannot be discarded."
  do_not_redo: "Do not repeat the 53130 ideal test or promote one coset to the full 330 lattice. If a trace vanishes, branch before taking logs."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — settles both image inclusions for the benchmark and extends the pointwise height and geometric bounds."
  audit_needed: "Review the sign-space spanning argument, the trace-zero branch, the saturated versus restricted lattice distinction and the klt canonical-section payment."
  next_attack: "Use the 3447 independent non-target sequences on the selected 53130 tail to seek a cap-two vector of base response 394813440 or a separating inequality."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_lane4_r7_r29_noncm_ls_and_laurent_53130.md acf771748e9984707c7967bfe97a9062334bd099a2fdafb5c97321042fd10c29"
    verifier: "attacks/checks/astra63_w20_lane4_r7_r29_laurent_53130_check.py cdfc843051645305de9947f9b8141bc45e200a8942e60d82daf56a160b9429ea"
    inbox: "wiki/inbox/20261213-001900_astra63-w20_lane4-r7-r29-laurent-53130_7ac4.md 374c6b4a900de614e30bfb7897a1357a34b2bfcadd4b1f5df0f05d69997a82f5"
```
