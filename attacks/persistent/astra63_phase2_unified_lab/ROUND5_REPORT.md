# Round 5 · A smaller Frey pencil, a second polynomial lift and a split-cusp test

12 December 2026 · **Gate C 0/6** · HIGH leverage proposed, independent review pending. [Active corrections](../../wave-20/ACTIVE_ERRATA.md) · [blueprint](../../wave-20/astra63_breakthrough_blueprint_v1_review.md) · [Round 4](ROUND4_REPORT.md) · [experiments](LAB_NOTEBOOK.md). The proofs below are paper arguments with finite executable checks. They do not establish a universal archive conjecture.

**Outcome.** Degree 48 can replace degree 64. Adding a degree-8 companion changes the sufficient common selector exponent from $5/4091$ to **$5/1147$**, with a strict inequality and with the companion as an extra hypothesis. The lower-degree search is exhaustive only in the stated rational coordinate. The positive split mobile lower exponent increases to **$11434759/183070848$**; a fixed-source ramification argument explains why even much broader constructions cannot pay $9/128$ *from their forced factors*. The arithmetic remainder is not bounded. For the 41959 pair, thin cubing passes the short-block test iff the original does; a different signed statistic of the same coefficients distinguishes it under a pass. The full, untruncated Euler errors are included in the finite intervals.

## List B · proved implications and exact evidence

### B1. Degree 48 and two different prices on the same starts

Follow [§4.1, (V)–(VI)](../../wave-20/astra63_breakthrough_blueprint_v1_review.md#L241-L277). Let $p$ be an odd prime, $t=p^4$, $C=t-1$, $j=0,1$ in plus, minus order. Set
$$F=(2t-1,t-2)_j,\quad A=-F^4,\quad B=(-16tC,16t^2C)_j,\quad D=(1-4tC,t^2+4C)_j,\quad G=|A+8B|.$$
Then $A-B=-D^2$. Instead of the fourth-degree map in $A/B$, use either of the following **cubic** maps:
$$\boxed{(A-B)^2(A+8B)+27AB^2=(A+2B)^3,\qquad (A-B)(A+8B)^2-27A^2B=(A-4B)^3.}\tag{1}$$
For example, $x=2(A-B)/(A+2B)$ pulls back $x^2(3-x)/4$ to the first ratio. Both identities follow by expansion. The two largest sizes are of order $p^{48}$ (the left product and the cube), not $p^{64}$. The second term is divisible by 16. No exceptional 3-content: $3\mid B$ and $\gcd(A,B)=1$, while at any prime dividing A or B the other left term is a unit except possibly at 2, where it is odd. Thus the signed triples are primitive. In particular the factor G is retained rather than being replaced by a squarefree kernel. A second, smaller pair of identities is
$$1+4tC=F_+^2,\qquad F_-^2+4C=t^2.\tag{2}$$
These are primitive and of size $\asymp p^8$. The conductor radical statement here is for the full-two-torsion curve, not the rational-three-torsion auxiliary curve.

Write $R(n)=|n|/\mathrm{rad}(|n|)$, $x_0=\log_p(R(C)R(F))$, $y_0=\log_p R(G)$. The radical costs of (2) and either (1) are respectively
$$N_8\ll p^{9-x_0},\qquad N_{48}\ll p^{49-x_0-y_0}.$$
Indeed the latter degrees after stripping multiplicities are $1+4+4+16+8+16$. The last term is the degree of $A+2B$ or $A-4B$; any further repeats improve the bound. Each of these radical polynomials has squarefree degree 49 in characteristic zero. For the two signed triples with odd term U and even term V use simultaneous sign $s=\pm1$ with $sU\equiv3\bmod4$. The integral model $[1,(s(V-U)-1)/4,0,-UV/16,0]$ has discriminant $(UV(U+V))^2/256$ and odd $c_4$; the odd bad primes are multiplicative by primitivity. Here $v_2(V)>4$, so 2 remains in the conductor.

**Conditional transfer.** Suppose size $\ll N_d^{1+\eta_d}$ on the indicated families, and put $\tau_d=\eta_d/(1+\eta_d)$. Then $x_0\le1+8\tau_8+o(1)$ and $x_0+y_0\le1+48\tau_{48}+o(1)$. The [depth-four price sheet](../../wave-20/astra63_w20_lane4_r2_exceptional_b_r8_depth4_and_48342cf_audit.md) used in the blueprint charges the C and F losses at most $32(k-1)$ each, but the G loss is only $8\lfloor k/2\rfloor\le8(k-1)$. Hence its same **unrestricted** minimum satisfies
$$\frac{\log\lambda_{32}}{32\log p}\le-\frac{77-8j}{64}+x_0+y_0/4+o(1),\qquad x_0+y_0/4\le1+6\tau_8+12\tau_{48}+o(1).\tag{3}$$
The second inequality is the $3:1$ mixture, not two independent worst cases. It suffices that $6\tau_8+12\tau_{48}<(13-8j)/64$. With the blueprint's B01, coefficient-size and **primal** period inputs, a nonzero separating integral row of height $\le N^\alpha$ on at most $N^{5/4+o(1)}$ cusp labels with indices $\le N^{3/2+o(1)}$ gives the size hypothesis for each $\eta>\alpha$. The resulting **strict** common thresholds are:

|families priced|plus|both signs|
|---|---:|---:|
|64 alone (input)|13/4083|5/4091|
|48 alone, either cubic|13/3059|5/3067|
|64 and 8|13/1395|5/1403|
|48 and 8|**13/1139**|**5/1147**|

No implication from a selector on one of these curves to a selector on a second is assumed. One may choose between the two cubics separately at each start. This is not a result about the rational direction of the minimum.

**Parallel split improvement.** On odd $r$, write $c=r^{16}+16$, $B_s=r^8$, $X=\log_r R(c)$ and $Y=\log_r(R(B_s-4)R(B_s+4))$. Price **both** $16+r^{16}=c$ and $256+(r^{32}-256)=r^{32}$. The former has good reduction at 2, which only helps. Then $X\le1+16\tau_{16}+o(1)$ and $X+Y\le1+32\tau_{32}+o(1)$. The joint loss in B5 below is at most $(X+Y/2)\log r$, hence at most $(1+8\tau_{16}+16\tau_{32}+o(1))\log r$. Equal exponents **below $1/23$** suffice for the original $r^2$ price (versus $1/31$ on degree 32 alone), and **below $1/191$** even for the separated $r^{9/8}$ mobile price, without charging fixed primes again. This is a sufficient conditional route, not an upper bound without the extra prices.

### B2. Minimality in the normalized square coordinate

Let $u=F^2/p^{8j}$. Dividing $A,B$ by $p^{16j}$ gives $-u^2,-4(u-1)$. Both cubics in (1) give degree-six rational functions in u. They are Belyi: the degree-six fibers above $0,1,\infty$ together have eight distinct points (count $0,1,\infty,2$, the two roots of $g=u^2+32u-32$ and two roots from the cube), so Riemann–Hurwitz leaves no other branch values. The following is a **finite exhaustion** over $\mathbb Q$:

> No rational Belyi map in u of degree below six sends $0,1,\infty$ and both roots of g into $\{0,1,\infty\}$.

Here the three target fibers may be permuted; the marks are not assigned colors in advance. The source coordinate is fixed. The statement does not cover maps on a different source, nonrational maps, extra heights from other polynomials or a different loss proof.

**Exhaustion argument.** A degree d map has exactly $d+2$ distinct points in those fibers. Each marked fiber product is a monic binary form up to a scalar, with powers of $u,u-1,g$ and the infinity factor. The quadratic g is irreducible. There are at most two unmarked points through degree five. If two fibers have no unmarked points, enumerate disjoint degree-d products A and B. A ratio $A/B$ must take the same nonzero rational value on every remaining mark and every critical point away from those two fibers. Use the leading coefficient ratio at infinity when needed, and reduction modulo the squarefree unassigned finite product otherwise. With no unassigned mark, take the squarefree part of $A'B-AB'$ away from $AB$: the third fiber necessarily contains a finite critical point since infinity is assigned and at most two points remain. With the forced ratio check the exact squarefree degree of all three products, including infinity once. Degrees 3,4,5 give 21,45,57 clean pairs and no solution. Degrees 1,2 cannot cover five marks.

The only other possibility has degree five and one clean fiber A; the other fibers are $B_0(u)(u-z)^m,C_0(u)(u-w)^n$, with both new points rational (each is alone in a rational fiber after removing marks). All degrees here count infinity. Order $m\ge n$. If $\deg C_0\ge2$, the vector of coefficients of $B_0(u)(u-z)^m$ in degree five must lie in the span of A and the $C_0u^i$, $0\le i\le n$. Apply every rational annihilator and take the gcd of its nonzero equations in z. If $\deg C_0<2$, then $m,n\ge4$. Divide
$$(u-z)(A'B_0-AB'_0)-mAB_0$$
by the repeated parts of A and $B_0$. This already removed $(u-z)^{m-1}$ from the Wronskian. The remainder must have degree $e=n-1$ and be a scalar times $(u-w)^e$: infinity is marked and any C mark is simple. If its coefficients are $h_i$, impose $h_{e-i}(e h_e)^i=h_e\binom ei h_{e-1}^i$ for $2\le i\le e$. The [exact sieve](scripts/cubic_r5.py) checks that the required eliminants are nonempty or the degree is impossible in **every** case. It takes all rational roots, excluding marked z, and repeats the previous two-fiber test with B now specified. There are 448 assignments, 56 retained candidates counting repetitions, zero solutions. [Counts and compressed conductors](cubic_r5.json).

### B3. The original curves are not their auxiliary curves

[Prime-start receipts](pencils_r5.json) · [construction](scripts/pencils_r5.py). For each odd prime 3 through 31 and each sign, compute $H=A^2-20AB-8B^2$, $U=A(A+8B)^3$, $V=-64B(A-B)^3$, $U+V=H^2$. The conductor is exactly $p\,\mathrm{rad}(CFGDH)$ here. In fact these six supports are pairwise disjoint: reduce at $p,C,F$ first using the formulas, and for $G,D,H$ use $A=-8B,A=B$ respectively in H, giving $216B^2,-27B^2$; the possible 2 and 3 exceptions lie in C or p and not these factors. Thus there is **no structural saving from overlap**. Odd primes of G lie in $\pm1\bmod8$ by the square root of 2 in the norm identity, those of H in $\pm1\bmod12$ by $H=(A-10B)^2-108B^2$. This restricts support, not multiplicity.

For the auxiliary model write $M=3A,R=A^2(A-B)$. The model $[M,0,R,0,0]$ has order-three point $(0,0)$ and its quotient has final coefficients $-5MR,-R(M^3+7R)$ with the first three unchanged. The replay compares the quotient j with the isogeny calculation, both discriminants, the original j relation and both global conductors. In **these 20 computations**, with $a_3=\max(2,5-v_3(B))$ the common auxiliary conductor equals
$$p\,\mathrm{rad}(CD)\,3^{a_3-1}\prod_{l^e\parallel F,\ 3\nmid e}l^2.$$
The formula at 3 is reported here as a finite check. Away from $6AB(A-B)$ good reduction is immediate from $\Delta=27A^8 B(A-B)^3$. In particular even a large G contact is invisible to the auxiliary conductor. At $p=3$ the plus/minus degree-64 conductors are respectively 37902618282271281141315415865495970 and 3451062505459933052309130876030, versus 60466175910 and 3864988890 on the auxiliary curves. The degree-8 conductors are 4830 and 2370.

All 20 G,H have trivial repeat quotient in the sample; $R(F_+(13))=239$, $R(F_+(17))=49$, $R(F_-(23))=7$, $R(D_+(19))=161$ and $R(D_-(31))=7$. Of the 40 cubic end factors only $|A+2B|$ at minus 23 has a nontrivial repeat quotient, 361. These calculations neither predict squarefreeness nor rule out savings at other starts. Each stored pencil row is p, sign, terms, auxiliary and quotient coefficients, factorizations in C,F,G,D,H order, the two Frey conductor/discriminant pairs, both auxiliary conductors, then the 2- and 3-local pairs. The cubic rows give p, sign, two conductors and the two end-factor repeat quotients.

### B4. Normalized flags: a square-root comparison and a near-isometry on three actual wide slices

Use [the exact (II) and normalized (III)](../../wave-20/astra63_breakthrough_blueprint_v1_review.md#L113-L140). For integral Y of row rank g, $K=\ker Y\cap[-1,1]^m$, $L=\ker Y\cap\mathbb Z^m$, and k independent rows Z modulo Y, let $A=[Y;Z]$, $q=\Delta(A)/\Delta(Y)=[\mathbb Z^k:ZL]$. Here $\Delta$ is the gcd of maximal minors; $b,H$ are respectively the 1- and 2-norms of the vector of maximal minors divided by that gcd. Put $I=q/\operatorname{vol}(ZK)$, $J=b(Y)/(2^k b(A))$. Thus $J/\binom{g+k}k\le I\le J$.

**Contraction bound for any flag.** Let w be the unit simple k-vector of $\operatorname{row}(A)\cap\ker Y$. Then
$$\frac{b(Y)}{b(A)}\le\frac{H(Y)}{H(A)}\max_{|D|=g+k}\sum_{J'\subset D,|J'|=k}|w_{J'}|\le\frac{H(Y)}{H(A)}\sqrt{\binom{g+k}k}.\tag{4}$$
In fact contracting the unit row wedge of A by w gives the unit row wedge of Y up to sign. Sum absolute values, collecting all contributions of each A coordinate, then apply Cauchy–Schwarz. The factor $H(Y)/H(A)$ equals $q/\sqrt{\det(Z\pi_{\ker Y}Z^t)}$ by the block determinant. This gives the normalized minor surrogate in the bulk from a height estimate, with a square root instead of paying a full pivot multiplicity or $\sqrt{\binom m g}$. It need not be efficient at low rank.

**Localized bound.** Write $Y=[M\ X]$ after reordering and let Z read the last k coordinates. Suppose $MC=X$ and every row of C has 1-norm at most $\epsilon\le1$. Then
$$ I=q/2^k,\qquad q\le b(Y)/b(A)\le q\sum_{l=0}^{\min(g,k)}\binom gl\binom kl\epsilon^l.\tag{5}$$
Indeed $(-C;1_k)$ lifts the entire cube into K. All maximal A minors not containing every last coordinate vanish. Expand the minors of Y containing l extra coordinates by substituting $X=MC$. Each old basis occurs with at most the displayed number of choices, and the l-row determinants of C cost at most $\epsilon^l$ by Hadamard. The l=0 terms give the lower bound. The index is $\Delta(M)/\Delta(Y)$, not its inverse. In particular $q=1$ and $g\epsilon=o(1)$ imply a subpower loss per rank even for small k, since the sum is at most $(1+g\epsilon)^k$. This concerns those coordinate flags, not arbitrary Z.

**Exact tests.** [Flag data](flags_r5.json) · [GP and polygon computation](scripts/flags_r5.py). The first three targets use the full infinity Sturm X and all-cusp rectangle A in common oldform coordinates as in [R4 B5](ROUND4_REPORT.md#L110-L132). The other three use the protected single sign prefix and the actual enlarged R4 sign alphabet, in that order. In each select k=1,2 coordinates of smallest diagonal leverage, ties by position, and $C=M^t(MM^t)^{-1}X_{\rm cut}$. HNF and the lift equation give **exact (II)** on the complete indicated matrices. The two q values at each support happen to coincide for k=1,2. The table gives upper bounds on $10^6\epsilon$ at k=2 and the actual normalized b comparison from (5); no enumeration of all large minors is implied.

|level|g|columns|q (first; second)|$10^6\epsilon$ up (first; second)|upper $b(Y)/b(A)$ on second, k=2|
|---|---:|---:|---:|---:|---:|
|110|15|36;32|1;1|148224;571429|$1+30e+105e^2$|
|330|65|144;144|2;1|314888;187057|$1+130e+2080e^2$|
|690|137|288;288|2;1|344995;131299|$1+274e+9316e^2$|
|2730k|19|42;569|1;1|221014;1647|1.064|
|3990g|29|60;569|1;1|254915;2052|1.121|
|4290u|33|63;666|1;1|276775;870|1.058|

In the first three rows e is the second displayed upper bound divided by $10^6$. The three primal indices $\Delta(X)/\Delta(A)$ are $1600,2^{24}3^{15}5^9 11^3,2^{50}3^{33}5^{21}23^3$. Nothing here contradicts nonmonotonicity of the supremum. The reported height and marked response concern the primal expansion image, not the Petersson dual minimum refuted in the errata.

**Exact (II) and (III) on two-free restrictions.** Keep the GP rational pivot columns and the first and last nonpivot. These are *restrictions*, not full-support obstructions. Let K' be the integral two-column kernel basis. The determinant of its last two rows equals in absolute value the pivot determinant divided by the new column gcd, checking saturation. Sum the absolute pair determinants of K' to obtain $b(Y)$ by complementary minors. For the last coordinate alone the image index is the content of the last row; take determinants with that row divided by its content for $b(A)$. For both coordinates $b(A)=1$. Intersect all strips $|(K't)_i|\le1$ by rational vertices. Width for the last row or the polygon area times the last-two determinant gives the projected volume. The full fractions are stored in `charts`, as records [matrix data, vertex count and two tests], each test $[q,b(Y),b(A),\mathrm{vol},I,J]$ with rational pairs. Examples:

|support|$b(Y)$|last-coordinate $b(A)$|I, last|I, last two|
|---|---:|---:|---:|---:|
|110 infinity|1110|101|10/13|330/29|
|110 rectangle|162|14|1|2|
|330 rectangle|659|24|1|2/3|
|690 rectangle|233468|64|115/2|77339800/968769|
|2730k enlarged restriction|14122|8|267/2|71289/724|
|3990g enlarged restriction|445344|14|2003|78733924/25475|
|4290u enlarged restriction|41167|104|313/16|195370844/1706677|

At 3990g the selected narrow restriction has $I=2003$ whereas the low-leverage singleton on the whole enlarged alphabet has $I=1/2$. Different characters **and** different supports are involved. This is a warning against reading an arbitrary pivot chart as the whole problem.

**Actual two-row projections, including the matched pair.** At each of the seven levels take two rational newform rows a,b and test both orders, in both alphabets, without deleting any label. The shared coefficient $(1,1)$ gives $q=\gcd_i(b_i-a_i)$, always 2 in this test. The width is $2\min_t\sum|b_i-ta_i|$ by real duality, computed by a weighted slope median. Sorting columns with first entry nonnegative by slope gives the entire absolute two-minor sum from prefix cross products (vertical columns separately). Divide by q. Opposite sign characters give both relative signs equally often on the rectangle; there $t=0$ is a median. The data key `marked` gives $[m,b(Y),b(A),q,D,I,J]$ in each orientation, $D$ the half-width. At 53130 the signed gap models identify as **bo2** and **cs4**, so use bo1 and cs1 for their normalized systems. At **the same 27648 labels**:

|alphabet|$b(Y)$ high; low|$b(A)$|I, high row first; low first|
|---|---:|---:|---:|
|infinity|1066853;1128443|470749732356|1/1128443;1/1066853|
|all cusps|141120;146752|7657653248|1/146752;1/141120|

Thus both projected prices worsen on this switch even though both image indices are unchanged. This is a projection onto **two forms**, not the rank-13793 complement; index two is not either modular degree. Uniform arbitrary-extension estimates and the primitive marked price remain open.

### B5. A second, cofactor-directed lift and a general fixed-source barrier

Let $r\ge3$ be odd, $f(r)=c=r^{16}+16$, $B_s=r^8$. Define $b(k)=7k/8-1+\gcd(8,k)/8$ for $k\ge1$, $L_c=\prod_{p^k\parallel c}p^{b(k)}$, $U_\pm=\prod_{p^k\parallel B_s\pm4}p^{\lfloor k/2\rfloor}$. Subscripts $\bar S$ discard primes in any fixed finite S. We use [R4 B7](ROUND4_REPORT.md#L155-L177), not the negative-orientation dyadic correction. The full target is $L_c\min U_\pm\le r^{2+o(1)}$; paying a separate fixed $r^{7/8+o(1)}$ would leave $r^{9/8+o(1)}$ for mobile loss.

**New lower bound.** For every fixed S there are unbounded odd r with
$$\boxed{L_{c,\bar S}\min U_{\pm,\bar S}\gg_S c^{11434759/183070848}.}\tag{6}$$
The new exponent lies strictly between $903/14464$ and $1/16$, still below $9/128$. Only the c factor is needed. The key is to ramify **at the old simple cofactor**, not re-ramify the eighth-order component.

Write $q(t)=1+t^{16}/16$, $a_j=(1/16)_j/j!$ with rising factorial, $R(t)=t\sum_{j=0}^7a_jq(t)^j$. Then $R'=c_0q^7$, $c_0=113a_7$, and $q(R)=q^8g$ with g simple of degree 1680, $g(0)=1$, coprime to q. Indeed truncation at $q=0$ gives leading coefficient $16a_8\ne0$; at a zero of g the derivative of $q(R)$ cannot vanish. For $i=1,\dots,7$ define
$$H_i=q^{i-8}R^{(i)}/i!.$$
These are polynomials of degrees $15(i-1)$ and $H_1=c_0$ is constant. Define $U=\sum_{j=1}^7 b_j(t)z^j$ by
$$\sum_{i=1}^7 H_i U^i\equiv R\sum_{j=1}^7a_j q^{8(j-1)} z^j\pmod{z^8},\qquad T=t+qU(t,g(t)),\qquad P=R\circ T.\tag{7}$$
There is no inversion in a varying number field: at each step divide by $c_0$ only. Taylor expansion modulo $g^8$ gives $R(T)\equiv R(t)\sum_{j=0}^7a_j q(R(t))^j\pmod{g^8}$. Hence $g^8\mid q(P)$ by the original binomial identity. Also $q(T)^8\mid q(P)$ by composition, and $T\equiv t\bmod g$ makes these two factors coprime.

**Finite polynomial proof details.** [Divided Taylor replay](scripts/contacts_r5.py) · [degree, odd-denominator and reduction checks](contacts_r5.json). The recurrence gives $\deg b_j\le128j-15$, with equality at each of the seven steps by exact arithmetic. The monomials of $b_j$ have exponents $1\bmod16$: $H_i$ has exponents $1-i\bmod16$ and q,g have exponents divisible by 16. Each successive T degree is $1+1808j$. Thus $u=\deg T=12657$, $d=\deg P=113u=1430241$. The slope of T at 0 is $\sum_{j=0}^7 a_j=c_0$ with valuation $-32$. After $t=2^{64}v$ and dividing T by $2^{32}$, the minimum dyadic valuation of a nonlinear coefficient is **508**. The odd part of the common denominator is the final D in `steps`. Take $t=2^{64}Dv$ for odd v. Then T is integral of valuation exactly 32, P odd integral by the unique top dyadic denominator of $a_7$. Also $q(T)$ and $g(t)$ are odd integers: all coefficients of g are dyadic and $q(R(t))/q(t)^8$ is a dyadic unit. By taking v a multiple of one fixed odd integer we may make both factors units at every fixed odd prime needed, since both are 1 at $t=0$.

The forced degree on $L_c$ is therefore $7(16u+1680)=112u+11760$; indeed $b(k)\ge7h$ for $k\ge8h$. This alone gives $c^{29778/476747}$. To isolate **exactly** the remaining simple divisor, $g(T)$ is divisible by $g^8$ since $q(T)$ is coprime to g, so $g^7\mid T'$ by simplicity and $T\equiv t\bmod g$. Write $W=T'/g^7$, of degree 896. The replay reduces modulo 1000000007 with degrees of T, g and W retained, leading W coefficient 369700518. There $\gcd(W,P^{32}-256)=1$, tested by first computing $R(T\bmod W)$ and then powering. Good leading reduction of W suffices to rule out a common characteristic-zero factor. Thus the entire derivative $P'=c_0 q(T)^7 g^7 W$ has, over the target set, precisely the two eighth-order families: $q(T)$ has simple roots since $T'$ is nonzero there; at g the derivative order is exactly seven. The remaining polynomial
$$J=q(P)/(q(T)g)^8$$
is squarefree, coprime to both, of degree 21250320, with $J(0)=1$. The two $P^8\pm4$ are squarefree as well.

Substitute the fixed progression above in J and clear denominators. There are unbounded primes l at which it has a simple root away from the fixed set, both forced factors and their resultants. To see infinitude, for a nonconstant integral polynomial of constant term a nonzero, evaluate at $a M n$ and divide by a for the product M of any proposed finite prime list. Lift a good root to exact order eight by omitting the one forbidden ninth digit. One can choose the odd free variable in $[l^8,6l^8)$ by adding small multiples of $l^8$. Then $c\asymp_S l^{128d}$, and the separate prime l adds $l^7$. This gives $(8(112u+11760)+7)/(128d)$ in (6). None of the exact eighth-order contacts buys a further odd tensor saving.

**How far can fixed contact methods go?** Let X be a fixed smooth geometrically integral projective curve over $\mathbb Q$, $R_0:X\to\mathbb P^1$ a fixed nonconstant map of degree d, with unbounded integral values r on rational points. By Siegel's integral-point theorem, X has genus zero and at most two geometric poles of $R_0$. Indeed the complement of the poles is finite over the affine line, so its affine coordinates are integral over $\mathbb Z[1/M][R_0]$ for a fixed M; integral values give S-integral points there. There is a rational point, hence use $[a:b]\in\mathbb P^1(\mathbb Q)$ coprime with $H=\max(|a|,|b|)$; $|r|\asymp H^d$ by the resultant height comparison. Let h be the number of poles. These are standard inputs (Siegel's theorem in its affine-curve form; Riemann–Hurwitz in characteristic zero, Stacks Project, tag 0C1B).

Factor the pullbacks of $r^{16}+16,r^8-4,r^8+4$ homogeneously after clearing the common map denominator into distinct primitive binary factors $P_i$ with multiplicities $e_i$. The target points are disjoint and simple. Write $\mathcal D=\prod_i R(|P_i(a,b)|)$ with R now meaning the repeat quotient of B1. Then, **including accidental repeated primes**,
$$L_c U_+ U_-\ll_{R_0} H^{d-2+h}\mathcal D.\tag{8}$$
Indeed the total weighted degree $\sum_i(e_i-1)\deg P_i$ is at most $(2d-2)-(d-h)=d-2+h$ by subtracting pole ramification. At prime exponent k in a source value, the target costs at most $e_i k-1=(e_i-1)k+(k-1)$. Distinct factors can collide only at fixed resultant primes; the missing subtraction of one per extra simultaneous factor costs at most a fixed product of primes, **not** a bound on their valuations. Constants from clearing denominators have the same bounded effect since both loss functions are nondecreasing with increments at most $7/4$. This proves (8).

For a polynomial source with one pole, even arbitrary additional source repeat quotient up to $H^{1+o(1)}$ gives only $c^{1/16+o(1)}$. This includes extra Hensel contacts whose **total charged repeat quotient** is at most that budget; one cannot bound all the uncharged primes by decree. With two poles, formal multiplicities alone still cost at most $c^{1/16}$. To exceed $c^{9/128}$ the source repeat quotient must be $\gg H^{d/8+2-h}$. This is a strict barrier for the entire fixed-source forcing method, not a theorem that all specializations satisfy the target. The identity map itself shows why the last distinction matters.

**The quartic field keeps the same residual.** For $\zeta=\zeta_8$, $N(r^4-2\zeta)=c$. Every odd $l\mid c$ has $r^4/2$ of exact order eight modulo l, so $l\equiv1\bmod8$; then 2 is a square, hence that element is a square and $l\equiv1\bmod16$. The norm picks one degree-one prime above l (the four roots are distinct). Its valuation is exactly $v_l(c)$, with no factor of four. Likewise for $\alpha^2=-16+12\sqrt2$, the norms of $2t-1-\alpha$ and $2-(1+\alpha)t$ give the signed $-A-8B$ before absolute value. Thus assigning the split contacts to ideals cannot create four independent budgets or remove the simple residual in (8). The field compression still supplies extra equations for a pointwise bound; the present argument does not estimate their integer solutions.

### B6. Quiet blocks survive thin cubing; a signed statistic of the same jets separates it

Use the [corrected split normalization](../../wave-20/astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L180-L199). With $x=-\log(\pi y)$ set $g(x)=4e^{-3x/2}\sum n a_n K_0(2n e^{-x})$. Then
$$C(s)=\int_0^\infty e^{-(s-1/2)x}g(x)\,dx,\qquad C(s)+D(s)=\Gamma((s+1)/2)^2 L(s),\qquad b_j=[w^j]C(2+3w/(1-w)).$$
The initial integral is on the right, D the entire negative half. In particular b is **not** the raw jet of L. Let $D_N=\lceil\log N\log\log N\rceil$ for large N. Let subscript 0 denote a genuine scalar, 1 its [thin-cubed scalar](../../wave-20/astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre.md#L149-L187). Use both orientations separately.

**Theorem.** The liminf of the mean of $|b_j|$ on $N\le j<N+D_N$ is zero for 1 iff it is zero for 0. Under a pass, both have finite critical energy, but define for $n\ge1$
$$u_n=2^{-n}\sum_{j=1}^n(-1)^j\binom{n-1}{j-1}b_j=[v^n]C(2-3v/2).\tag{9}$$
Then the genuine sequence has $|u_n|^{1/n}\to0$, whereas for the thin sequence and for its difference from the genuine sequence
$$\boxed{\limsup n^{-2/3}\log |u_n|=-\left(\frac{2}{3\log 2}\right)^{2/3}.}\tag{10}$$
Consequently fast signed-binomial decay is **not** a formal consequence of the quiet-block test plus finite energy on general Euler data. Formula (9) uses a full prefix, not only one short block. It follows by putting $w=-v/(2-v)$.

**Proof of the block assertion.** Inherit [R4 B1](ROUND4_REPORT.md#L9-L36) and the weighted Euler and energy statements of [Lane 2 §4.2](../../wave-20/astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre.md#L156-L187). A genuine pass implies entirety and then both finite energies, hence a thin pass. For the converse write $R=L_1/L_0$ as the specified local ratio. It and its inverse have absolutely summable Dirichlet coefficients with weight $n^{-1/2}e^{c(\log n)^{2/3}}$ for some $c>0$. They and every fixed derivative are bounded continuously up to the closed right half-plane $\Re s\ge1/2$. There
$$C_1=R C_0+R D_0-D_1$$
by continuation from the right. A genuine interior pole persists; finitely many at the smallest disk radius give a lower bound on every late block by the Vandermonde argument of R4. Otherwise suppose there is a boundary pole at $w_*\ne1$. On its compact arc, expand R through the order of the pole using the integral Taylor remainder on the closed half-plane. The resulting principal part still has nonzero highest coefficient; the remainder is bounded **from inside**, which suffices. No meromorphic continuation of R is being asserted. The growth estimate (2) of R4 persists on $1/2<\Re s\le2$ since the two bulk terms are bounded there; farther right $C_1$ is bounded by the absolute split integral at 2.

For clarity, a probability polynomial $Q(w)=\sum p_j(w/w_*)^j$ with $p_0p_1>0$ and $Q(1)=0$ exists by the convex hull of finitely many powers (a full period in the periodic case). Then $|Q|<1$ on the closed disk except at $w_*$ and $Q=O(1/|s+1|)$ near 1. On $|w|=1-1/k$ the R4 bound is $(2+|\Im s|)^{O(\log k)}$. Multiplying by $Q^{\lceil K\log N\rceil}$ with K sufficiently large makes the principal-part-subtracted coefficient $o(1)$ uniformly for $N+\deg(Q)\lceil K\log N\rceil\le k<N+D_N$: dominated convergence on the pole arc, strict damping on compact remaining arcs and the zero at 1 on the escaping arc. The leading principal-part convolution has modulus asymptotic to a positive constant times $k^{h-1}$ for pole order h, by positivity in the rotated variable. The multiplier has coefficient 1-norm one, so summing gives a positive lower bound on the original mean. This excludes both types of genuine poles from a thin pass. Reflection is used **only on the genuine input** to reduce to right or line poles. There is no Fricke assumption on the untested thin data.

**Proof of (10).** The genuine completed product is entire under a pass, so C is entire and (9) has root limit zero. In the finite-energy case the cited result gives $|g_1(x)|\ll_c e^{-c x^{2/3}}$ for every $c<c_0=(\log2)^{-2/3}$, and double exponential decay for $g_0$. In (9) the weight is $2/3$ times the gamma density with shape $n+1$ and rate $3/2$. Its mass below $(1-\delta)2n/3$ is exponentially small by applying Markov to $e^{-t x}$ at a sufficiently small fixed $t>0$. Take $\delta\downarrow0$ and $c\uparrow c_0$ for the upper bound.

A strict improvement would give $|u_n|\ll e^{-a n^{2/3}}$ for $a>c_0(2/3)^{2/3}$ on the thin input (adding back the genuine term if necessary). At $s=1/2$ the m-th derivative from the right is bounded by $(2/3)^m\sum n^m e^{-a n^{2/3}}$ times a constant. Bounding by the integral plus twice the maximum and using Stirling gives a polynomial times
$$(m!)^{3/2}\left[(2/3)(3/(2a))^{3/2}\right]^m.$$
The bracket is strictly smaller than $(3/(2c_0))^{3/2}$. Adding back the entire bulk, removing the genuine finite vanishing order and dividing by its analytic unit preserve this strict saving up to arbitrarily small enlargement. The same holds for the logarithm: for the Taylor coefficients the weight is $A^m\sqrt{m!}$, and $\sum_{i=1}^{m-1}\binom mi^{-1/2}=O(m^{-1/2})$ makes the reciprocal recurrence a contraction after the two endpoint terms are separated. Apply this to $R'/R$. But all first powers in $\log R$ have the same nonzero coefficient $\pm\sqrt5$, and powers two and higher are analytic near $1/2$. The single shell $k=\lfloor(3m/2)^{3/2}\rfloor$ gives at least a constant times $(k\log 2)^m e^{-k^{2/3}}$, contradicting that saved base. This is the radial derivative obstruction of the cited lane applied to a different observable.

**A test without a Fricke estimate.** On the genuine meromorphic inputs alone, for *any* prescribed integer lengths $d_N\to\infty$, $d_N=o(N)$, entirety is equivalent to
$$\liminf_N\ \max_{N\le n<N+d_N}|u_n|^{1/n}=0.\tag{11}$$
Indeed $C$ is meromorphic on the plane. If the nearest pole in the v coordinate is at distance R, the maximum tends to $1/R$: subtract the nearest principal parts, keep the largest order, and invert the fixed Vandermonde matrix on any consecutive run as long as the number of leading phases. This also proves the upper estimate by contour enlargement. Absence of poles of C is equivalent here to entirety of L via the entire bulk, nonvanishing gamma and genuine functional equation (possible gamma poles on the left cancel by reflection to the right). This reformulation alone is not a bound. The point of (10) is that the **limsup** signed diagnostic discriminates where the original block test does not. No short-run Vandermonde inference is made for the nonmeromorphic thin example.

**Hostile Adams control.** The [congruent virtual $\theta_5$](../carbon_phase1_foundational_duality_lab/ROUND2_REPORT.md) has a pole of height below 0.40 by the [imported degree-ten certificate](../../wave-20/astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre.md#L218-L270), which uses six bins **beyond** the 86 million ledger. Reflect to $\Re s\ge1/2$. Thus its (11) block maxima have limit at least $15/\sqrt{241}$. It cannot pass the original quiet test either, by the same local pole proof with the virtual induced quotient. Even replacing every local factor up to an arbitrary fixed horizon by the genuine factors preserves a right or central pole: the finite ratio is a unit on $\Re s>0$. This retains the same-index congruence modulo $\sqrt5$, not the full global functional equations of the modified function. For the patched function the nearest singularity inside $|v|<4/3$ is still a pole, so the same lower bound holds. The unpatched virtual doublet, not the patch, is the twist-functional-equation control. None of these poles is attributed to the genuine forms.

### B7. Full Euler errors at 41959, without reflecting the small cusp

[Actual intervals and thin differences](cusp_r5.json) · [ball computation](scripts/cusp_r5.py) · [exact prime bins](scripts/euler_r5.cc) · [thin error](scripts/thin_r5.py). Use $a(2)=1-\varphi$, then its conjugate, then $\theta_5$. Reuse the [oriented ledger](scripts/ray_r4.py) through $X=86000000$, 4998469 good primes, omitting 41959. Each displayed interval is outward enlarged; **the infinite tails are included**. The JSON uses integer endpoint pairs at scale $10^{18}$, thin differences at $10^{30}$, shifted majorants at $10^{40}$. The separate `center` entries omit the unknown Euler tail.

|observable|first|conjugate|virtual|
|---|---:|---:|---:|
|$b_0$|[.1640655,.1640656]|[.6215632,.6215633]|[.0322049,.0322050]|
|$b_5$|[.3788,.3838]|[1.5931,1.6041]|[.1211,.1244]|
|$b_6$|[−.0780,−.0387]|[−1.5718,−1.4821]|[.2758,.3005]|
|$b_7$|[−.0791,.1765]|[.3656,.9729]|[−.4219,−.2651]|
|$u_8$|[−.1271,−.1106]|[−.4942,−.4550]|[.0394,.0496]|
|$u_{10}$|[−.1692,−.0109]|[−.6781,−.2766]|[.0083,.1018]|

At $N=6$ the prescribed length is two. The mean of the **sum** of the two genuine absolute values is in $(.943,1.400)$. This is not a late block. The signs are resolved through $b_6$ and through $u_{10}$ in all three channels. Despite much larger uncertainty in the individual coefficients, the **correlated** thin changes $\Delta b_j$ have signs $(-1)^{j+1}$ and $(-1)^j$ respectively through 13; the changes $\Delta u_j$ have signs minus and plus respectively through 14. For example $10^{15}\Delta b_0$ lies in $[-1.546,-1.349]$ and $[2.575,2.950]$. These are not inferred by subtracting two wide independent intervals.

**Why this precision is possible.** In variable $t=2-s$ take J to be the logarithmic Euler sum over $p^a\le X$, with coefficients $\operatorname{tr}(g_p^a)/a$ and trivial ramified factor. This is not the Dirichlet prefix. Denote by $J_\zeta$ the sum with trace one including the ramified prime. Compute the positive series
$$M(t)=X^{-t}\left(\exp\{2(\log\zeta(2-t)-J_\zeta(t))\}-1\right).$$
Every term before translation has index $n>X$, even after exponentiating. The coefficients of $X^{-t}(\exp(\log L-J)-1)$ are therefore bounded in absolute value by the coefficients of M, by the trace bound and $(\log(n/X))^j\ge0$. Its constant is between $1.2098$ and $1.2099$ times $10^{-9}$. Put $U=\Gamma((3-t)/2)^2 e^J$. After either substitution $t=\xi(z)$ from B6, the omitted error at order n is bounded by
$$\sum_{k=0}^n M_k\left|[z^n](U X^t)(\xi(z))\xi(z)^k\right|.$$
This keeps cancellation inside each translated polynomial. The signed direct computation is $(U-D)(\xi)$, using notation $D=D(2-t)$. Through order 14 the two expansions are cross-checked by the binomial identity.

**Error details.** In the linear prime terms use exact signed integer power sums about bin center h through exponent 45 with $|(p-h)/h|\le1/16$. On radius $1/2$ in the relative variable and $|t|=1/2$, $|(h(1+z))^{-2+t}|\le16 h^{-3/2}$. Sum the geometric remainder with ratio $1/8$, charge 40 instead of 16 for the trace and multiply by $2^j$ for a t coefficient. Higher powers through X use the determinant-one trace recurrence, **not** the Euler-coefficient recurrence. All analytic arithmetic uses 320-bit balls. For D integrate on $[-4,0]$ in four unit panels by 96-point Gauss–Legendre; with $u=e^{-x}$ the integrand is $4u^3\sum n a_n K_0(2nu)e^{t x}$. On the complex unit disk about h use $d=e^{-h-1}$, $\Re u\ge d/2$, $|a_n|\le2n$, $|K_0(z)|\le e^{-\Re z}\sqrt{\pi/(2\Re z)}$. This gives the majorant in `bulk` by summing $n^2 e^{-nd}$ and bounding the t coefficient by $e^{|h|+1}$. Exactness through degree 191 and positive weights cost at most four times that bound times $2^{-192}$ per panel. On real nodes stop at $2nu>140$ or after 80; $1\le u<55$ gives the charged geometric tail. At $u\ge e^4>54$ integrate $16u^3e^{-2u}$ in u. Combined bulk error below $10^{-38}$ per t coefficient, apart from separately propagated ball rounding.

**Changes.** The first two thin marks are 33554593 and 67109131. Keep their first-power log change $\pm P$, $P=\sqrt5\sum p^{-2+t}$, signed. Later first powers after translating by $25\log2$ are majorized shellwise by $\sqrt5\lfloor2^{k/2}e^{-k^{2/3}}\rfloor 2^{-2k}e^{(k-24)t\log2}$ from k=27. Beyond 127 bound at $t=1/2$ by $8\cdot2^{-128}$. For log powers at least two of **all** marks, at $t=1/4$ use $\sum_{k\ge25}8\cdot2^{-3k}<10\cdot2^{-75}$. Apply Cauchy coefficient bounds to these positive majorants. Let H denote the latter series bound, W the sum of P, unshifted later-first bound and H, and $E=X^t M$. After extracting the two signed primes and pricing the later first powers separately, the nonlinear and remaining error is majorized coefficientwise by $(1+E)(e^W-1)-W+H$. This uses the same unknown genuine denominator, not independent errors. The bulk difference has zero terms through index 80 and pays the two tail bounds. The finite estimates use neither Fricke nor an assumption of finite energy.

### B8. Reproduction and coverage

Run `python -B -O -u scripts/verify_r5.py --selftest` from this lab, with Python 3.12, python-flint 0.9.0, SymPy, NumPy, GP with elldata and a C++17 compiler with GMP. [Verifier](scripts/verify_r5.py) · [successful replay](replay_r5.txt). The check regenerates the curves, low-degree maps, divided Taylor data, bulk integrals, translated Euler error and all projected flags. It uses the [frozen R3 exact helpers](scripts/verify_r3.py), [R4 old basis](scripts/verify_r4.py), [sign scaffold](scripts/core_r4.py) and [smooth-label recursion](scripts/wide.py). The native prime moments and symbol orders are hash-checked caches from the computations, not newly assumed tables. If absent, rebuild from the ledger or the [R4 chart generator](scripts/ray_r4.py) and the symbol construction. `--rebuild` also recomputes the prime moments and symbol orders even if sealed. Use a writable scratch copy. The final integrated replay reused those seals, not the optional fresh rebuild. Work was persisted on the assigned worker before 13:55 UTC. All earlier reports, scripts and receipts remain frozen.

There were **89 distinct rejected mutations**: thresholds, model coefficients, factorizations, reduction and isogeny data, signed moments, parity, powers, projected indices, lifts, widths and masked polygons. Some check deterministic equality after independent regeneration; they are not 89 independent proof methods. The exhaustions in B2 and B5 are finite parts of paper proofs. The execution does not prove the induced continuation, the unbounded prime or tail estimates, the height comparison, or the conditional selector premise. For the fixed-source theorem see also the statement of Siegel's theorem in A. Levin, *Siegel's theorem and the Shafarevich conjecture*, §1, and the Stacks Project, *Algebraic Curves*, §53.12. The GP routines are as defined in the PARI user manual, *Elliptic curves*.

## List A · residual obligations and hostile audit

1. **R-SIGN-5.** Prove just $6\tau_8+12\tau_{48}<5/64$ on the two prime starts in the sense of (3), or prove the underlying weighted loss alone. No selector with the required uniform exponent has been supplied. Neither a small unmarked flag nor a two-form projection bounds the primitive full-complement price. The height comparison uses the corrected primal period normalization, not the literal dual. For the geometric conclusion the earlier unrestricted depth-four price sheet is still an input, not a proof of a rational vector bound.
2. **R-SECTION-5.** On the identity source the residual $\mathcal D$ in (8) is itself a large moving repeat quotient. The new exponent and the fixed-source barrier leave the unconditional arithmetic inequality open. A useful sharper test is a bound on the residual simple factors after actually imposing $q(T)g$, rather than substituting formal multiplicities for integer valuations. Failure of the separated allowance would not by itself refute the simultaneous price.
3. **R-RAY-5.** Produce a genuine subsequence for the original short blocks, or for the signed full-prefix statistic (11), using undivided Hecke or trace information. Finite Euler enclosures and the congruences do not control any late block. Thin cubing is a local alteration, not a second meromorphic Galois realization. No proof of Weil positivity, Artin holomorphy, Dedekind or ERH follows.

[ABC](../../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L49), [Artin](../../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L60), [Dedekind](../../../statements_only/statements_only/DedekindConjecture.lean#L10-L13), [ERH](../../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L12) and [BMY](../../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L242-L327) remain broader. Gate C: 0/6 on ABC, AXD, ERH, ARTIN, DED, GEOM.

## Completion record

Seal convention for the two documents only: replace both report and inbox digest strings in this block by 64 zeroes before hashing the full UTF-8 document. The verifier and external handback digests use ordinary SHA-256.

```yaml
completion_record:
  proved: "Degree-48 prime-start identities; degree six minimal in the normalized square coordinate. With degree 8 and the depth-four sheet the common selector threshold is 5/1147, strict. For every fixed S mobile exponent 11434759/183070848 occurs infinitely often. Thin cubing preserves the short-block test but changes the conditional signed-binomial rate."
  open_assumptions: "No uniform selector price, mobile 9/128 upper bound, or genuine late quiet block. The marked height and depth-four transfer is conditional."
  refuted: "Lower rational Belyi degree in the stated coordinate, forcing a 9/128 violation by fixed-source ramification alone, and discrimination of thin cubing by quiet blocks."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — smaller marked curves, a strict fixed-source barrier with an explicit arithmetic remainder, and a discriminating signed test."
  audit_needed: "Check B1–2 weighted prices and degree-five elimination, B4 lattice normalization, B5 Taylor inversion and residual gcd, and B6–7 thin transfer and Euler tail."
  next_attack: "Prove 6 tau_8 + 12 tau_48 < 5/64 on the two prime starts without assuming a universal selector bound."
  deliverables_sha256:
    report: "attacks/persistent/astra63_phase2_unified_lab/ROUND5_REPORT.md d372e7b98d15b71a0fff9766ebe6f587e33aa12eac56ab71f3d4aaa58b1952db"
    verifier: "attacks/persistent/astra63_phase2_unified_lab/scripts/verify_r5.py a10190ee05fa2cf20bdd9ad6420738a42cf274d39b915628a5d82d7bc6a552ca"
    inbox: "wiki/inbox/20261212-211841_astra63-phase2-lab_round5_6de3.md 84f4238c66367043303613c098d66aa9d51d91b00e86723eb61a2ad2dd1d1ac0"
```
