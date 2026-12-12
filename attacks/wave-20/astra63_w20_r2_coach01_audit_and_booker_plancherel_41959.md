# Wave 20 · Coach 01 cross-check and a moving-angle Booker bound

12 December 2026 · Stage B · **Gate C 0/6** · **Research leverage HIGH**. Source: [review 01](../coach_reviews/review_01_carbon_20261212.md), `d118193`, SHA-256 `cdcd79b8ab8b87d97af535a655a8580dcb0ed49e4cb9ed7548af1801a9ec3470`. The independent results below are mathematical derivations and finite certificates, not formal verification. The checkout advanced during the review.

**Main new result (§5).** In the polar alternative, for either sign separately and every $\epsilon>0$, the raw principal parts of a genuine even irreducible doublet satisfy $\limsup X^{1+\epsilon}J_\rho=\infty$. The earlier power was $3/2+\epsilon$. The saving comes from averaging *integer* additive angles at a common rescaled Mellin argument; increasing the derivative order alone does not give it. This is a necessary consequence of a pole, not proof that a pole exists or that the arithmetic upper bound holds.

**Decisions.** The level-37 unit covering radius is false: the exact radius is **52/51**. The 99,865 lift is real. The transverse constant at depth two survives a different projection. The Rademacher proof needs squarefree mass, not just primes. At 41959 we obtain an explicit finite signed balance at a selected height in $(15000,15001)$, and a rigorous but **wide** derivative interval; no numerical detection of a central zero of order three.

|Claim and source lines|Verdict|What survives|
|---|---|---|
|[1.1, 13–39](../coach_reviews/review_01_carbon_20261212.md#L13-L39)|QUALIFIED|All-powers obstruction and $27/4$ on the specified triple-squarefree family, with repairs. Case A as printed gives $49/8$. The numerical density chain and the literal dyadic iff need correction.|
|[1.2, 43–53](../coach_reviews/review_01_carbon_20261212.md#L43-L53)|VERIFIED|Displayed sandwich for **every** admissible triple. Not an absolute small-norm source or a proof of the claimed uniqueness of a global mechanism. The depth-dependent coefficient can tend to zero.|
|[2.1, 59–72](../coach_reviews/review_01_carbon_20261212.md#L59-L72)|REFUTED|False radius, general separation and blanket all-cusp saturation. Full-space relations are invariant; the fixed tilt, its distance and exact optimum stand.|
|[2.2, 76–84](../coach_reviews/review_01_carbon_20261212.md#L76-L84)|VERIFIED|For the full Fourier lattice at infinity, full-level normalized rational newform and the stipulated one-cusp sparse support and radius. Includes oldforms. The assertion of an obligatory proof technique does not follow.|
|[3.1, 90–98](../coach_reviews/review_01_carbon_20261212.md#L90-L98)|QUALIFIED|Correct signed slope and positive expectation after repair. The all-prime recurrence and one-sided Parseval equality are literally false. A deterministic sign choice also fails the trace test.|
|[3.2, 102–112](../coach_reviews/review_01_carbon_20261212.md#L102-L112)|VERIFIED|Correct normalizations. Read the cusp integral initially on the right, then continue meromorphically. The Parseval equality even extends to simultaneous divergence; a finite value is not automatic.|

## 1. The quadratic tower

### 1.1 Coordinates and degrees

Use the ideals and weighted maximum over **all** embeddings of the *tower notes* *(private archive)*. $D_L=\log|\Delta_L|/[L:\mathbb Q]$, $I_m=((\mathcal O_L+v\mathcal O_L)^{-1}\mathfrak D_L^{-1})^m$. The individual surplus is the log ideal index divided by the degree plus the maximum minus the mean of the weighted archimedean logs. Both are nonnegative. A field line here always means its intersection with the fractional ideal, never that an entire rational vector space lies in a lattice.

Put $N=a+c$, $z=-a/b$, $s_0=\sqrt{-ac}$, $u=(b+2s_0)/N$. Then $u\bar u=1$, $u+1/u=2b/N$, $u-1/u=4s_0/N$. Multiplying gives $y=1-u^4=-8bs_0u^2/N^2$. Set $w_1^2=y$, $d=2u^4-1$, $v=(1+2u^2w_1)/d$, $t^4=1-v^4$. Changing the sign of $w_1$ inverts $v$; $d(1+v)^2=4u^4v$, $d^2(1-v^4)=-8u^2w_1v^2$. Thus for $W=u^2t/(1+v)$,

$$W^4=-u^2w_1/2,\qquad W^8=-2bs_0u^6/N^2,\qquad L=F(W),\quad F=\mathbb Q(s_0).$$

Indeed $W$ recovers $w_1,v,t$. There is no zero denominator: $0<b/N<1$, $|u|=1$, so $u^4\ne1$ and $d\ne0$. The [symbolic checks](../checks/astra63_w20_r2_coach01_audit_and_booker_plancherel_check.py) reduce modulo both quadratic relations.

**Degree stress test.** Write $ac=D_0 f^2$. For odd $p\mid D_0$, $p\nmid bN$; the ramified base prime has $v_{\mathfrak p}(s_0)=v_p(ac)$ odd. $W^8$ has that same odd order. Hence the relative index is eight, total index sixteen, with no assumption that a binomial generically has full degree. This part gives no such prime for $D_0=1,2$.

In fact the degree is still sixteen. The norm of $W^8$ is $4b^2ac/N^4$, nonsquare if $D_0\ne1$ (also excluding a minus-four times fourth power). For $D_0=1$, $F=\mathbb Q(i)$; a square would require $bf$ square since $(1-i)^2=-2i$. Coprimality would make $a,c$ fourth powers and $b$ a square. Impossible: if $c=h^4,a=k^4$ the legs $2h^2k^2,h^4-k^4$ would give a right triangle of nonzero square area, contrary to Fermat's right-triangle theorem. In this field $-4$ is itself a square. The binomial irreducibility criterion for exponent eight now applies (alternatively, after the first quadratic step a square root has norm minus the prior radicand; at the first step also rule out minus a square by the same norm test, then iterate). The estimate below does not need this last strengthening.

### 1.2 Ledger, class and absorption

Use $\Theta=(t/v)^8d^8u^{-16}$. At odd places of $F$, normalize by dividing the upstairs order by the relative ramification index. For a contact of $y$ with 0 or 1 of order $h$, the quadratic index is $2/(2,h)$ and the order of $1-v^4$ becomes half the pulled-back order. The total index is $8/(8,h)$; at infinity it is $4/(4,h)$. Units gain roots unramifiedly in odd residue characteristic. The relative surplus for $(t/v)^4d^4$ is respectively $(h+8-(8,h))/2$ and $-3h+4-(4,h)$. These follow by adding the tame different $4(1-1/e)$ to the raw weighted orders $h/2,-3h$. At a zero of $d$ of order $l$, $v$ has orders $\pm l$ and this factor has orders $0,4l$ as required: the zero and pole branches are both paid. There is no further odd contact.

At $p^k\parallel N$ the base splits, $u$ has orders $k,-k$, and $y$ contacts $1,\infty$ to order $4k$. Doubling the preceding surplus and including $u^{-16}$ gives $-12k+4[k\text{ odd}],-8k$. After rational scaling the first is $-8\lfloor k/2\rfloor$ relative to the second. Elsewhere conjugate zero contacts agree by $\bar y=y/(y-1)$, $u$ is a unit, and twice the relative surplus plus eight times the base different is even, removable even over a ramified base prime. At 2 the odd $b,N$ make $u,v,d$ units; $1+v^2=2v/d$ and $(1+v)^2=4u^4v/d$ fix their normalized orders at 1 and 2. The displayed formula for $d^2t^4$ gives the same raw value on all dyadic branches, even at large $v_2(ac)$. Round it by one rational dyadic power. Normalized absolute different exponents are at most $1+\log_2 16=5$ by the local different bound. This gives a **sandwich** by bounded powers of two, not a proof of an exact iff with one dyadic constant at arbitrary split places.

At infinity, inversion of $v$ changes $|t|$ to $|t|/|v|$; the weight compensates exactly. Complex conjugation handles the other embedding of $F$. After scaling, the odd condition on the residual scalar is membership in $\mathfrak A=\prod_{p^k\parallel N}\mathfrak p_+^{8\lfloor k/2\rfloor}$, where $u$ has positive order at $\mathfrak p_+$. Its ideal quotient ranges over integral representatives of the inverse class, up to the dyadic sandwich. Thus

$$0\le E_8/8\le E_8^{\rm line}/8=\tfrac1{16}\log\mu([\mathfrak A]^{-1})+O(1).$$

For a reduced norm form $[A,B,C]$, $|B|\le A\le C$ implies $3A^2\le4AC-B^2=|\Delta_F|\le4D_0$, with minimum $A$. Therefore the upper bound is $(\log D_0+\log(4/3))/32+O(1)$. As $D_0\mid R$ and $D_L\ge(15/16)\log(D_0/(D_0,2))$, this is at most $\min(\log R/32,D_L/30)+O(1)$. This proves the sandwich with $29/30$. For $D_0=1,2$ the minima are one. Large split orders cannot defeat reduction. Primes dividing $b$ have total index $8/(8,v_p b)$ at odd $p$, not sixteen. There is no lower bound from 2 in this argument.

### 1.3 Repair of the unrestricted lower bound

Take $a=1$, $N=q^2r$, $r\equiv3\pmod4$, $q\nmid r$, $q^{16s}\le r\le2q^{16s}$, with $r,b,c$ squarefree. At each odd prime other than $q$, at most three classes mod $p^2$ are forbidden. Summing rounding errors costs $O(q^{1-8s})$ in proportion: at most $\sqrt2 q^{8s+1}$ moduli and three errors of at most one per progression, versus at least $q^{16s}/4-1$ candidates. The chain $1-3\sum_{p\ge3}p^{-2}-q^{-1}>0.39$ fails already at 101. The **actual** proportion exceeds both bounds: add back the $9/225$ overlap at 3 and 5 (three distinct classes each; CRT), with at most nine more rounding errors. The finite sum through 2000 plus $1/1999$ for the tail suffices for all $q\ge101$. The coprimality exclusion is material for the printed two-prime ledger.

Let $R_0=(2N/(bc))^8$. The orders of $R_0\Theta$ equal those of $I_8$ away from 2 except for $-8$ at the plus prime over $q$. In base units the rational orders at $c,b,r,q$ are $-16,-8,8,16$; adding the preceding surplus yields exactly this ledger. In top units the ideal orders at odd $c,b$ are $-120,-56$ and the $t$ order is one; at $r$ the indices over the two base branches are $2,1$, at $q$ both one. At 2 the orders are bounded here since $v_2(c)=1$. For the four-way projection used by Coach, $W^j u^{-\lfloor j/2\rfloor}$ gives the stated odd exponents $8s-j+2\lfloor j/2\rfloor,2\lceil j/2\rceil$ at $q$ and $0,\lceil j/2\rceil$ over $r$. At $bc$ the order $j/4$ in the intermediate-field units rounds down to zero. The bound on the anti-invariant part in Case A gives only $(5s+9/8)\log q-O_s(1)$: **$49/8<27/4$** at $s=1$. Cases B and C alone do not close this gap.

Instead project $x/(R_0\Theta)^s$ onto **all eight** $W^iF$ by discrete Fourier inversion over the embeddings over $F$ (as in the [earlier unrestricted method](astra63_w20_laguerre_booker_excess_and_ideal_class.md#L201-L216), with a different normalization). The weighted prefactor sizes agree; $|W|$ is constant over each base place. At odd places the normalized constraints are branch-independent; division by eight is harmless. At 2 allow a bounded power of two for this division and the bounded different. No projection has greater archimedean weighted maximum than $x$.

For a nonzero component $(R_0\Theta)^s W^i\eta_i$ the lower exponents on $\eta_i\in F$ are

|place|$q_+$|$q_-$|each $r_+$|each $r_-$|odd $bc$|
|---|---:|---:|---:|---:|---:|
|order|$8s-i$|$2i$|$-\lfloor i/2\rfloor$|$i$|0|

Indeed $W$ has orders $k/2,-k$ at the split pair and $1/8$ at $bc$. This table allows negative valuations. The base norm gives $2\log|\eta_i|\ge(8s+i)\log q+\lceil i/2\rceil\log r-O_s(1)$. The prefactor has surplus $-4s\log q+O_s(1)$ by the single deficit and equal weighted sizes. Since $|W|\asymp c^{-1/16}$, the resulting transverse slopes in units of $\log q$ are at least

$$ (8\lceil i/2\rceil-i)s+3i/8\quad(1\le i\le7),\qquad \min=6s+3/4.$$

This gives $27/4$ at $s=1$. For $i=0$, after bounded dyadic clearing the scalar lies in $\mathfrak q_+^{8s}\subset\mathbb Z[\sqrt{-c}]$; rational elements cost at least $q^{8s}$ and nonrational ones at least $\sqrt c$. Taking $q^{8s}$ times a bounded dyadic correction gives the matching upper bound. Thus $E_{8s}=4s\log q+O_s(1)$ and all bounded-additive-error minimizers are on this line for large $q$; not uniqueness of a vector, nor optimality on every other family. Raising witnesses to the eighth power gives $E_m\ge(m/2)\log q-O_m(1)$ on the family with $s=m$. On it $D_L=(29/8)\log q+(33/16)\log r+O(1)$, so the printed negative absolute slope at $s=1$ is correct.

### 1.4 Higher depth and numerical stress

**A shrinking coefficient, not merely a constant below one.** At any admissible depth $n$ use the *iterated correspondence* *(private archive)*. Let $K$ be the field after $n-1$ quadratic steps, then $L=K(v,t)$ the final quadratic–quartic step on input $z_*$. Set $m=2^{n+1}$ and $A=((t/v)^4(1-2z_*)^4)^{m/4}$. On the line $AK$ the admissible multipliers form a fractional ideal of $K$. The odd normalized constraints are integral by §1.2 plus $m$ times the base different. At dyadic places the raw weighted valuations agree over each base place by reciprocal symmetry. Round the maximum required normalized order to the next $K$-integer. This costs at most one base unit plus $m(1+\log_2[L:\mathbb Q])$ in absolute 2-units, uniformly in the point. At infinity the weights descend place by place, not necessarily with the same size at different $K$-places.

Apply Minkowski to that ideal with these weights. Its covolume is $2^{-r_2}\sqrt{|\Delta_K|}$ times the ideal norm and the product of the weights with multiplicity. The normalized log of the last two factors is $m(h(v)-D_L)+O_n(1)$ by the finite comparison just given and the product formula on $A$. Thus

$$0\le E_m/m\le E_m^{AK}/m\le D_K/(2m)+O_n(1)\le 2^{-n-2}D_L+O_n(1).$$

The last step is the tower discriminant formula. The same coefficient for the **unrestricted** minimum follows even more directly by Minkowski in $L$; the extra point is descent to the final line over $K$. It is $1/32$ at depth three and $1/64$ at four. Odd $p\mid D_0$ keep an odd zero-contact after each quadratic step and have index $4\cdot2^n$ in the terminal field. This does **not** keep all multipliers in the original quadratic $F$, prove a recursive formula for that smaller line, or give a small absolute norm. If an intermediate input hits $1/2$ use the terminal branch of the cited transfer, not a formula dividing by zero.

[computed] Read the frozen census strictly as data from [its published container](../checks/astra63_w20_laguerre_booker_excess_and_ideal_class_check.py#L95), SHA-256 of decompressed CSV `1a4802bec1668ddd61a83f9ddb8f835d4a28b8ada90cd14a057406e27c59da14`. PARI prime-ideal form composition, with the root $-b/(2f)\bmod p$ fixing orientation, gave 2,699 ordered rows, 869 swaps to odd $b$, 147 and 145 rows with $D_0=1,2$, 106 nonprincipal minima, maximum 71 at $2047+1=2048$. Of 296 rows with $R<c$, three had nontrivial minimum. No failures of $3\mu^2\le4D_0$ or the odd different lower bound. The exact ledger uses exponents $16-(16,k),16-2(8,k),4[k\text{ odd}]$ in $\exp(16D_{L,\rm odd})$ on $ac,b,N$ respectively. No claim to have recomputed 2,699 lattice shortest vectors or reproved census completeness.

All five earlier $q=3,5,7,11,17$ controls also have squarefree $b$ and $\mu=q^8$. New $(s,q,r-q^{16s})$ tests: $(1,101,6),(2,5,14),(3,3,2)$. Six large positive-gap controls from [the preceding study](astra63_w20_laguerre_booker_excess_and_ideal_class.md#L240-L254) pass; in particular $a=10^{33}, b=1$ has $\mu=43^8$. Hensel lifting $l^2=-1\bmod5^j$ with even $l$ gives $a=1,c=l^2,D_0=1$ with exact split orders $j=1,\ldots,12$ and trivial charge.

**S1b is a separate test.** For $n=p^r$ odd and $B^4=n^4-1$, $x_1=2B^2/n^4$ has all its poles above unramified $p$, of order $4r$, with archimedean absolute values below one. $x_2=-2in^2 B^2$ is integral with absolute values $2n^2\sqrt{n^4-1}$. The corresponding $h(x_j)/4$ are $\log n$ and $\log n+\log(2)/4+\log(1-n^{-4})/8$. The [two-point identity](astra63_w20_fixed_curve_e1_f4_d8_crucible.md#L93) was tested on 24 pairs. The radical $B$ is not an integer abc summand. Denominators of codifferent witnesses are necessarily supported on ramification, but this does not imply universal disjointness or a unique payment mechanism. Even at depth two a high odd power of a prime on $ac$ can ramify when that prime is **not** in $D_0$ (e.g. $a=9,b=1$); the blanket support description on review line 53 is too narrow.

## 2. The level-37 tilt and the genuine quotient

### 2.1 Refutation and repair

[computed] PARI's normalized eigenforms through 12 are

```
a = 1 -2 -3  2 -2  6 -1 0  6 4 -5 -6
b = 1  0  1 -2  0  0 -1 0 -2 0  3 -2
```

The rows $b,d=(a-b)/2$ form a saturated Fourier basis by congruence through the Sturm bound 6 and the first two columns $(1,0),(0,-1)$. Let $C$ be this two-row matrix, $L=\ker C\cap\mathbb Z^{12}$. Use the [box-section gauge and quotient polar](astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md#L16-L38), not Euclidean length. Enumerating the last ten coordinates gives 3,453 ternary relations of rank ten, so each nonzero integral functional has polar norm at least one. The eighth coordinate gives equality.

**Exact covering radius.** The image of the binary box has 178 points versus 184 lattice points of $Z=C[0,1]^{12}$. For

$$z=(50,1,1,1,1,50,1,25,50,50,35,1)/51$$

we have $Cz=(1,6)$, an interior hole. Subtract $(1,-6,0,\ldots,0)$ to obtain a kernel point. No binary preimage, and every nonbinary integer vector is at distance at least $52/51$ from $z$. This is the missing distinction in the [earlier integer rounding test](astra63_w20_audit_w20_big2_turn1_and_theorems.md#L139-L151): rounding an integer **image** up to one more integer unit is not continuous covering within one.

For the converse write any kernel point as its coordinate floors plus $x\in[0,1)^{12}$. Need to round $x$ with the same image $p=Cx$. Let $U=C\{0,1\}^{12}$, columns $v_i$, direction $w$ perpendicular to a nonzero column (both orientations). The slack $\sum_i(wv_i)_+-wp$ is the sum of $|wv_i|$ times $1-x_i$ for positive products or $x_i$ for negative ones. In the former case mark $i$ if $p-v_i\in U$, in the latter if $p+v_i\in U$. A marked coordinate permits a shift of a binary preimage by $+e_i$ or $-e_i$, at cost at most one plus the corresponding distance. Thus one plus slack divided by the sum of **marked** weights suffices. The verifier intersects all these half-spaces (they include every zonotope facet), enumerates the lattice points and minimizes the ratio over directions with positive denominator. It is zero at $(-6,10),(-2,10),(0,-9),(4,-9)$ and $1/51$ at $(-3,-5),(1,6)$. Hence $\mu(L)=52/51$ exactly.

For the tilted row $w=b-Hd$, minimize $\|b-\alpha w\|_1$. At $\alpha=(2H+1)^{-1}$ the residual is $H(2b+d)/(2H+1)$ with $\|2b+d\|_1=21$. The tied weight $\sum_{2b_j+d_j=0}|w_j|$ dominates the modulus of the signed sum of the other $w_j$; both signed differences are affine nondecreasing for $H\ge1$, checked at 1 and 2. Thus $D=21H/(2H+1)$. The tilted annihilator has $bu=Hdu$ and the primitive response is $H$ by the first two coordinates. At $H=2^{20}$, $D=7340032/699051$, $99864D<H\le99865D$. The printed vector has $Cu=(H,1)$ and norm 99,865; thus $t=\kappa_1=99865$, including nonprimitive competitors. This refutes a bound based solely on this fixed kernel and bounded real cost **independent of the complement**, not genuine modular subpower lifting.

**General quantifiers.** The full relation space is unchanged because the rational span is unchanged. The joint change of basis has determinant $-H$, not a unit. The complement alone is primitive by its coefficient 1, and its image is saturated if the ambient evaluation is a saturated integral embedding (e.g. the one-cusp Sturm prefix). Full-space statements in [T1–T9](../persistent/twin_b_fable52_frontier/FINAL_REPORT.md#L21-L35) persist on their own specified windows. T5 and T8 statements involving the *actual* complement or modular degree are not invariant assertions about the full kernel.

Convergence of the tilted subspace is correct at a fixed level. But replacing $\gamma_2$ by $\gamma_2+B\gamma_1$ preserves a basis and makes the limiting distance at most $\|\mathrm{ev}_S\gamma_2\|_1/B$. Even on the adaptive support this can be arbitrarily small. And for $S=[1,B_{\rm Sturm}]$ the whole mass is only $N^{3/2+o(1)}$. No unrestricted $\asymp N^2$ follows. At all cusps the Fourier lattice at infinity need not even map into the ambient integer box: at 30 let $g$ be the level-15 newform, $g_2(z)=g(2z)$. Then $g_2|W_2=g/2$. A full-cusp integral structure must be specified separately.

### 2.2 Exactly when the quotient equals the modular degree

Let $f$ be the normalized rational newform of **exact** squarefree level $N$, trivial character. Use the full lattice $\Lambda$ integral in the Fourier expansion at infinity. In weight two use $\int f\bar h\,dx\,dy$ on the quotient without volume normalization. Multiplicity one for good Hecke operators, or the rational Rosati-symmetric optimal projector, gives a rational projection $P(h)=\langle h,f\rangle/\|f\|^2$. All degeneracies from lower levels are in its kernel. Thus $P(\Lambda)$ is a finitely generated subgroup of $\mathbb Q$ containing 1, necessarily $(1/r)\mathbb Z$. Its kernel is $\Lambda_-$, and the quotient modulo $\mathbb Z$ is cyclic of order $[\Lambda:\mathbb Z f+\Lambda_-]=r$. This proves the minimum, with **no** dimension factor. A nonzero primitive output of a row annihilating $\Lambda_-$ is $r$ precisely when the labels span $\Lambda^*$: an integral row is a multiple of $rP$, and $rP$ is realized. The one-cusp coefficients through the Sturm index span by the congruence theorem, including bad indices.

Use Agashe–Ribet–Stein, *The Modular Degree, Congruence Primes, and Multiplicity One*, §2.1 (squarefree elliptic case, equality prime by prime at $v_p(N)\le1$), with [the full-order convention](astra63_w20_short_hecke_frames_and_congruence_crucible.md#L222-L226). This supplies $r=m_f$ for the **optimal** quotient, not an arbitrary curve, the new-only index, or an index of separately integral old packets. The identity itself did not need this geometric theorem. At 30 the HNF of the Fourier columns through 12 in the rows $f,g,g_2$ is $((2,1,0),(0,1,0),(0,0,1))$; the projected integral basis has coordinates $(1/2,0,0)$. Deleting the two old lines gives 1 instead of $1/2$.

For [the adaptive one-cusp support](astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md#L295-L301), $D=N^{2+o(1)}$, $\|f\|^2=N^{1+o(1)}$. Uniformly in the family, $t\ge r/D$ implies $t\le N^{o(1)}\Rightarrow r\le N^{2+o(1)}$, equivalently the minimum **unnormalized** pairing is $\ge N^{-1-o(1)}$. Conversely that pairing bound gives the same upper bound on $r$, and rounding the primitive fiber gives $t\le\kappa_1\le r/D+\mu(L_S)$. Only this direction needs the subpower-radius assumption. The conclusion is a restatement of the degree-scale obstacle, not a proof or an exclusive proof method. Volume-normalizing the inner product would change the exponent of the **unnormalized** test.

This does not conflate whole-operator and first-coefficient constraints. The [separate all-cusp theorem](astra63_w20_audit_w20_big4_turn1_and_b01_divisibility.md#L52-L90) gives divisibility for genuine rows using integral tangent vectors, not integrality of $W_Q$ on all Fourier expansions. With a sufficiently long $W_N$ block it also gives equality; at arbitrary shorter windows divisibility alone is not attainment. A tilted row has no such Petersson interpretation.

## 3. Signed cancellation and actual multiplicative countermodels

Put $T(y)=4y^{3/2}\sum n a_n K_0(2\pi ny)$ for the real untwisted doublet with order-three inertia at $P=41959$ and scalar complex conjugation $-I$. At $P$ the entire local series is **one**. The stated two-root recurrence is for good primes only: at $P$ it would predict $a_{P^2}=-1$ rather than zero. At good primes the unit-root bound follows from finite image.

By the [tensor Euler factor and one-line argument](astra63_w20_audit_w20_big2_turn1_and_theorems.md#L273-L282), $\sum_{n\le Y}|a_n|^2\sim CY$, $C>0$. Abelian scaling is legitimate since $u^2K_0(u)^2$ and its weighted derivative are integrable at both ends. The diagonal tends to

$$\frac{16C}{(2\pi)^3}\int_0^\infty u^2K_0(u)^2du=\frac{16C}{(2\pi)^3}\frac{\Gamma(3/2)^4}{\Gamma(3)}=\frac{C}{16\pi}.$$

The kernel integral follows by inserting two Schwinger integral representations and the beta integral. The cosine mean costs a further half. Integrate and divide by $X$ to get precisely the iff slope $-C/(16\pi)$ with an $o(X)$ remainder. But the completed Mellin norm on the whole vertical line equals $\int_0^\infty|T(y)|^2dy/y$, **not** $A(\infty)=\int_0^1|T(y)|^2dy/y$. The omitted positive $y>1$ part is finite. Under entirety the whole norm is finite by reflection, strip growth and gamma decay.

**Repair of the probability proof.** Independent prime signs give exactly the squarefree-class squares in review line 95, by absolute convergence and $\mathbb E\varepsilon(mn)=[mn\text{ square}]$. Primes in the proposed shell supply only order $1/x$ after scaling at $y=e^{-x}$, not a constant. Also $20u^2$ gives the wrong endpoint for an upper bound. Instead, for squarefree $d$,

$$ |a_{du^2}|\le |a_d|\,d_2(u^2)\le 2u|a_d|.$$

At overlapping primes the identity is $a_{p^{2j+1}}=a_p U_j(\cos 2\theta_p)$, with $a_p=2\cos\theta_p$ and $U_j$ the Chebyshev polynomial of the second kind. It includes $a_p=0$ without division. The other primes use $|a_{p^{2j}}|\le2j+1$. The bad prime is immediate. For $z=2\pi dy\in[10,20]$, $K_0(zu^2)\le e^{-z(u^2-1)}K_0(z)$ by the hyperbolic integral. Thus the relative error after the first term is at most $\sum_{u\ge2}2u^3e^{-10(u^2-1)}\le16e^{-30}/(1-4e^{-50})<10^{-10}$.

The series of **squarefree** $|a_d|^2$ has local factors $1+|a_p|^2p^{-s}$. Relative to the full squared series they are $1+O(p^{-2\sigma})$ uniformly on compact sub-half-planes $\sigma>1/2$ by the good tensor formula. The quotient product is holomorphic there, positive at one, with no bad-prime obstruction. The same nonnegative Tauberian theorem therefore gives mass $C_{\rm sf}Y+o(Y)$, $C_{\rm sf}>0$. On the shell the first-term squares now give limit inferior at least

$$16(1-10^{-10})^2 K_0(20)^2 (10/(2\pi))^3 C_{\rm sf}>0.$$

Take a smaller constant after integration. An expectation by itself would not imply that a fixed realization fails the little-oh test. **Deterministic repair:** choose the prime signs to make all good prime traces nonnegative. Then $\log L_\varepsilon(\sigma)=\sum_p|a_p|p^{-\sigma}+O(1)\to+\infty$ as $\sigma\downarrow1$, by the split primes of positive Chebotarev density (or the squared-series pole and $|a_p|\ge |a_p|^2/2$). But $A=o(X)$ would make the cusp Mellin transform holomorphic for $\Re s>1/2$, impossible at 1. The diagonal and good recurrences alone do not suffice. These signs need not preserve a global Artin representation, its prime-class distribution or a functional equation.

## 4. Unitary split, continuation and the trace criterion

Mellin inversion of $K_0$ gives $\pi^{3/2}\int T(y)(\pi y)^{s-1/2}dy/y=\Gamma((s+1)/2)^2 L(s)$ initially on $\Re s>1$. Split at $\pi y=1$. The bulk is entire by exponential decay and the cusp piece is continued by subtraction. For $\Re s>0$ the gamma factor is regular and nonzero, so its poles have exactly the excess orders of *the monomial quotient* *(private archive)*. The Euler integral is not asserted to converge everywhere in that half-plane. The cusp transform decays as the real part goes to $+\infty$; that does not remove the obstruction to analytic continuation across the disk boundary.

Put $g(x)=T(e^{-x}/\pi)$, $K_k(-u)=L_k^{(-1)}(u)=-uL_{k-1}^{(1)}(u)/k$. Rodrigues and integration by parts give $\int L_i^{(1)}L_j^{(1)}u e^{-u}du=(i+1)\delta_{ij}$. Polynomials are dense: the Laplace transform of a putative orthogonal function times $ue^{-u}$ is analytic near zero by Cauchy–Schwarz, has all derivatives zero, and uniqueness gives zero. Multiplication by $\sqrt{u}e^{-u/2}$ is unitary onto $L^2(du)$. This proves the complete basis with the stated sign and all $1/k$ factors. Direct rational monomial integration checks the first 20 by 20 Gram entries.

The generating function $\exp(-u z/(1-z))$ gives, with $s=2+\kappa z/(1-z)$ and $k\ge1$,

$$S_{k,\kappa}=\pi^{3/2}\int_0^\infty g(x)e^{-3x/2}K_k(-\kappa x)dx
=\frac{\pi^{3/2}}{\kappa\sqrt{k}}\int_0^\infty \sqrt u\,e^{(1/2-3/(2\kappa))u}g(u/\kappa)\phi_k(u)du.$$

Therefore, for $\kappa=3,4$,

$$\sum_{k\ge1}k|S_{k,\kappa}|^2=\pi^3\int_0^\infty x e^{(\kappa-3)x}|g(x)|^2dx.$$

At 3 this is the critical line; at 4 the **amplitude** factor is $e^{u/8}=(\pi y)^{-1/2}$ and the energy weight is $e^x$. The superscript at 4 is **0**, not $1/2$. The $k=0$ coefficient is not in this basis. The constant $\pi^3$ survives because $u\,du=\kappa^2x\,dx$.

Even if the norm is not known finite this is an equality in $[0,\infty]$. Indeed a finite left side gives an $L^2$ function with the specified coefficients. The difference from the displayed input annihilates all polynomials against $\sqrt{u}e^{-u/2}du$. The crude divisor estimate gives $g(x)\ll(1+x)e^{x/2}$ by partial summation against the Bessel kernel. Hence that signed difference measure has an exponential moment for either scale; Laplace uniqueness applies again. In particular, a polar virtual example does not disprove unitarity.

**Direct bridge.** For the specified scalar-odd-at-infinity genuine doublets, either finite norm implies $A(X)=O(1)$. Conversely $A(X)=o(X)$ gives absolute holomorphy of the cusp Laplace transform on $\Re s>1/2$ by Cauchy–Schwarz. At a boundary ordinate, $\epsilon\int_0^\infty e^{-\epsilon x}|g(x)|dx=o(1)$ by the same inequality and $\int_0^X|g|^2=o(X)$; a pole of any order is impossible. Reflect to remove the other half. Entirety gives rapid cusp decay by shifting the completed Mellin line arbitrarily far left (finite order, functional equation and Stirling), hence both norms finite. Thus these trace and energy tests are equivalent **in this genuine family**. This also holds for a cubic twist using its conjugate dual. Without reflection the implication to the left half fails: the prefix-patched decoy below is an example of why the distinction matters.

## 5. New theorem: moving integer angles save a half power

[derived; independent review requested] Let $L$ be the raw primitive Artin function of a fixed genuine irreducible even doublet over $\mathbb Q$, allowing a fixed Dirichlet twist. Suppose $L$ has a pole. The [Booker theorem](https://annals.math.princeton.edu/wp-content/uploads/annals-v158-n3-p11.pdf) also gets us here if only some other twist is known polar. Write $\rho=\beta+it$, $X=1+|t|$, $B=\max(4,\log X)$, $J_\rho=\sum_{j=1}^{m_\rho} B^{j-1}|c_{\rho,-j}|$ using the **raw** principal coefficients. Then for each sign, and every $\nu>0$,

$$\boxed{\limsup_{R\to\infty}R^{1+\nu}\sum_{R\le\pm t<2R}J_\rho^2=\infty,\qquad \limsup_{\pm t\to\infty}X^{1+\nu}J_\rho=\infty.}$$

Locations are counted once. The earlier [fixed-angle argument](astra63_w20_audit_w20_big5_turn1_and_theorems.md#L28-L82) gave the second assertion only with $3/2+\nu$. The proof below uses the local Brauer count, the primitive reflection, and the degree-two structure of the boundary expansion. No zero separation, uniform order bound, or automorphy is assumed.

### 5.1 Consequence of small mass: exact leading cancellation for every integer angle

Suppose instead on the positive side that $\sum_{R\le t<2R}J_\rho^2\ll R^{-1-\nu}$, with $0<\nu<1$ after decreasing it. Brauer's finite product of primitive Hecke factors gives $O(\log R)$ locations in each unit interval, even counting orders: take real parts of the Hadamard log derivative at $2+it$, where each nearby zero contributes a positive constant, and bound the gamma and Euler terms. Cauchy–Schwarz gives $\sum_{R\le t<2R}J_\rho\ll R^{-\nu/2}\sqrt{\log R}$.

Reflection pairs $\rho$ with $\rho^*=1-\bar\rho$ **on the same side**, including complex twists since the dual coefficients are conjugate. For $\beta\ge1/2$,

$$J_\rho\ll X^{1-2\beta}J_{\rho^*}.$$

Indeed the holomorphic functional-equation multiplier on a radius $2/B$ circle is $O(X^{1-2\beta})$ by Stirling, with $X^{4/B}\le e^4$. The $l$th Taylor coefficient costs $(B/2)^l$ times this, and convolution in the weighted principal norm sums $\sum 2^{-l}$, with no factor of pole order. Small bounded heights can be omitted. Consequently $\sum X^\beta J_\rho\ll R^{1/2-\nu/2}\sqrt{\log R}$ in this block.

Let $a=0,1$ be the scalar gamma shift, $N$ the conductor and $m\ge 4$ an **even** integer to be chosen. Take $n$ a positive integer and $0<\delta<1/2$. Form the right-minus-left contour integral $S(n,\delta)$ divided by $2\pi i$ for $L(s)$ times

$$h(s)=\pi^{-s}\Gamma((s+a)/2)^2(s-1/2)^{m-a}(i n e^{-i\delta})^{1/2-s}.$$

Use the two lines $7/4,-3/4$ and the indicated argument $\pi/2-\delta$. The [admissible heights construction](astra63_w20_audit_w20_big5_turn1_and_theorems.md#L29-L37) applies for each fixed pair of parameters: avoid $\asymp1/\log T$ neighborhoods of the nearby Hecke ordinates with sufficiently small constant, obtaining $\exp(O(\log^2 T))$ on the horizontal segments. Close the negative half separately below a fixed regular horizontal edge. Its vertical integrals have exponential decay even at $\delta=0$, and along with the compact terms cost $O_m(n^{5/4})$ (or $O_m(n^2)$ suffices). No absolute sum of negative residues is required. On the positive side, Cauchy on the **kernel** at radius $1/B$ and the preceding block bound give at fixed $n$

$$S(n,\delta)\ll_{m,n}1+\sum_{R\ \mathrm{dyadic}}R^{m-1/2-\nu/2}\sqrt{\log(2R)}e^{-\delta R}\ll_{m,n}\delta^{-m+1/2+\nu/3}.$$

Here and below all implied constants may depend on the representation. This also justifies the absolute positive-half sum for each fixed $\delta$.

For clarity, write $L_\alpha$ with coefficient phase $e^{-2\pi i\ell\alpha}$, $q=Nn$, and

$$A=n^{1/2-s}L(s),\qquad B_n=W_L(-1)^a q^{s-1/2}L^\vee_{-1/q}(s),\qquad x=2\sin(\delta/2).$$

Here $W_L$ is the root number. Reflect the left integral. In both right integrals expand the gamma-polynomial factor as $\sum_{k=-1}^m b_k(2\pi)^{-s}\Gamma(s+k-1/2)$ plus an integrable remainder after multiplication by the angular phase. Matching the Stirling series down through $-1$ gives $O((1+|t|)^{-5/4})$ on $7/4$ after cancellation of the gamma exponential. The integrated error is $O_m(n^{5/4})$. Duplication gives $b_m=2^{-a}\sqrt{8\pi}$ and

$$b_{m-1}/b_m=(1-2a)/4-(m-a)/2-(m-1/2)(m-3/2)/2=-(m-1/2)^2/2.$$

For each $k$ the resulting term is the integral on $7/4$ of

$$b_k(2\pi)^{-s}\Gamma(s+k-1/2)x^{-s-k+1/2}\left(e^{i\psi_k}A-e^{-i\psi_k}B_n\right)\,\frac{ds}{2\pi i},\qquad \psi_k=k\pi/2+\delta(s-k-1/2)/2.$$

Indeed shift the gamma variable by $k-1/2$, invert the exponential, use $i e^{-i\delta}=i+x e^{-i\delta/2}$ and invert its decaying part once more. This explains why **integer** $n$ leaves the same $L$ in $A$. The dual argument is $-1/q$, not $-1/n$. This is the mechanism of Booker's equations (9), (17)–(22), here retaining the scale dependence.

For fixed $n$ multiply by $x^{m-1/2}$. Everything except the zeroth-phase term at $k=m$ is $O_{n,\lambda}(x^{-\lambda})$ on $1+\lambda$ for every small $\lambda>0$ (keep $k=-1$ on $7/4$). For the phase error use a factor $O_m(\delta(1+|s|)e^{\delta|t|/2})$. The upper bound just proved therefore implies that the inverse Mellin transform of $(2\pi)^{-s}\Gamma(s+m-1/2)(A-B_n)$ has this same bound for every $\lambda$. It decays rapidly at infinity by shifting right. Forward Mellin transformation excludes any pole in $\Re s>0$. Additive twists decompose into finitely many primitive Artin twists times Dirichlet polynomials; irreducibility and Hecke nonvanishing at one plus reflection leave no other raw poles. Hence **$A-B_n$ is entire for every integer $n$**. This argument never needs uniformity in $n$ to establish cancellation.

### 5.2 Uniformity in the moving angle

For a fixed integer $D\ge2$ on $\Re s=-D$ we have

$$|A-B_n|\ll_D n^{D+4}(1+|t|)^{C_D}.$$

Here is the conductor accounting, important when $D$ is large. In the additive series split an index as $d j$ with $d\mid q$, $(j,q/d)=1$. Expand the phase on the units mod $h=q/d$ into at most $h$ characters with coefficients of modulus at most one. Let $h_0\mid h$ be the primitive conductor. The primitive twisted degree-two factor has conductor $\ll_N h_0^2$ (twisting increases each local exponent by at most twice the character exponent), so costs $\ll_D h_0^{1+2D}(1+|t|)^{C_D}$ by reflection. At primes of $h$ remove its local factor and use the fixed coefficient at the power dividing $d$. For $p\mid h_0$, $p\nmid N$ the primitive factor is already one. The deletion therefore costs at most $O_{N,D}((h/h_0)^{2D})$ apart from coefficient factors. At primes of $d$ not in $h$, the shifted local series divided by the unshifted one is a polynomial of degree at most one: for two roots the numerator is $a_{p^v}-\det(p)a_{p^{v-1}}\chi(p)p^{-s}$, with the one-root case simpler. This costs $d^D$ apart from $O_\epsilon(d^\epsilon)$ divisor factors. The outside $d^{-s}$ costs another $d^D$. Thus the $D$-dependent power is at most $(dh)^{2D}=q^{2D}$, **not** $q^{4D}$. Counting divisors, characters and the extra $h_0$ costs at most $q^4$ in total. Multiplying by $q^{s-1/2}$ proves the assertion. The other outer line is bounded by absolute convergence. Since the difference is an entire finite-order quotient, strip Phragmén–Lindelöf after division by a fixed polynomial propagates the bound. No uniform lower bound on twisted denominators inside the strip is assumed.

Take $0<y<1/4$, $r>0$, $H=\lfloor y^{-r}\rfloor$, $H<n\le2H$, and **choose** $x=y/n$, $\delta=2\arcsin(x/2)$. Normalize by $x^{m-1}$. Put $D=m-2$. For the terms $m,m-1$ replace $B_n$ by $A$ plus the entire difference and move that difference to $-D$. The two gamma arguments there have real parts $3/2,1/2$, so no residues. The error is at most

$$O_m(x^{D-1/2}n^{D+4})=O_m(y^{D-1/2} H^{9/2}).$$

For $0\le k\le m-2$ work instead on $1+\lambda$. The factor is at worst $x^{1/2-\lambda}H^{1/2+\lambda}\ll y^{1/2-\lambda}H^{2\lambda}$. The $-1$ term and original remainder are smaller on $7/4$. In the remaining two sine terms replace $\delta$ by $x$ and retain the linear term at $m$ and the constant at $m-1$. The errors are $O_m(x^2 y^{-1/2-\lambda})$ by exponential gamma decay. After the common factor is removed, the polynomial is

$$(s-m-1/2)(s+m-3/2)-2b_{m-1}/b_m=(s-1)^2.$$

Consequently, uniformly on this dyadic interval of integers,

$$x^{m-1}S(n,\delta)=i(-1)^{m/2} b_m\,F_m(y)+O(y^c),$$
$$F_m(y)=\frac1{2\pi i}\int_{(1+\lambda)} (2\pi)^{-s}\Gamma(s+m-3/2)(s-1)^2 L(s)y^{1/2-s}\,ds,$$

for some $c>0$ once $D>1/2+5r$ and $0<\lambda<1/(4+4r)$. This common signal is the reason for varying the angular gap **inversely** with the integer. The apparent loss of one derivative in the all-cancellation case has not been assumed away.

### 5.3 The mean saving and contradiction

Let $T=H/y$, and for an ordinate $t$ let $P_H(t)$ be the maximum of

$$H^{-1}\left|\sum_{H<n\le u}(n/H)^{-it}\right|,\qquad H\le u\le 2H.$$

For the actual pole ordinates in a block,

$$\sum_{R\le t<2R}P_H(t)^2\ll (1+R/H)\log^4(2HR).$$

Proof: decompose a prefix into at most $O(\log H)$ aligned dyadic intervals, padding by zero at the end. Cauchy costs that factor. For a fixed interval, bound the supremum squared on each unit interval in $t$ by a constant times the integral there of the square plus derivative square. The derivative coefficients only acquire $-i\log(n/H)$, bounded. Integrating the square on the enlarged range costs $O((R+H\log(2H))\sum |a_n|^2)$ by separating the diagonal and bounding each cross integral by $4H/|j-k|$, then $2|a_ja_k|\le |a_j|^2+|a_k|^2$. Sum disjoint intervals on each scale, normalize by $H^2$, pay $O(\log H)$ scales and the local $O(\log(2R))$ count. This establishes the displayed inequality without treating clustered heights as separated.

Average the **normalized analytic kernels before taking residues**. On $|s-\rho|=1/B$ write $s=\sigma+i(t+v)$, separate the phase $(n/H)^{-it}$. As a function of $n/H\in[1,2]$ the remaining variable weight is a power $(n/H)^{1/2-\sigma-(m-1)-iv}$ times $\exp(i\delta(s-1/2))$. Its sup plus total variation is $\ll_m(1+R/T)e^{-c_1 R/T}$: differentiation of $2\arcsin(y/(2n))$ in that variable costs $O(1/T)$. Abel summation, Stirling and $X^{1/B}\le e$ thus bound the averaged kernel on this circle by

$$\ll_m H^{1/2}(R/T)^{m-1}\big((H/R)^{1/4}+R/H+1\big)e^{-c_2R/T}P_H(t).$$

Indeed the unabsorbed power is $(X/H)^\sigma$, with $\beta\in(0,1)$ and $|\sigma-\beta|\le1/B$. Cauchy now gives the same bound times $J_\rho$ for the averaged residue. This order of averaging matters: individual differentiated absolute values would lose the phase saving. Cauchy–Schwarz and the putative block mass bound give total block cost

$$\ll H^{1/2}(R/T)^{m-1}\big((H/R)^{1/4}+R/H+1\big)e^{-c_2R/T} R^{-(1+\nu)/2}(1+R/H)^{1/2}\log^2(2HR).$$

Sum dyadically. Below $H$ the increasing powers cost $O(H^{-\nu/2}(H/T)^{m-1}\log^2(2HT))$; above $H$ the sum is $O(y^{-1}T^{-\nu/2}\log^2(2HT))$. The bounded-height and negative contour piece costs at most $O_m(H^2 T^{1-m})$. Choose $r$ integral with $(1+r)\nu/2>1$, then $m$ even sufficiently large as in §5.2. The entire average is $O(y^{c'})$ for some $c'>0$. Thus $F_m(y)=O(y^{c''})$ at zero, for a positive $c''$. It decays rapidly at infinity. Mellin transformation therefore makes its defining integrand holomorphic in $\Re s>1/2-c''$. But by reflection at least one pole has real part $\ge1/2$, and neither the gamma factor nor $(s-1)^2$ cancels it. Contradiction.

Conjugate the representation for negative heights. The individual conclusion follows from the block conclusion and $O(R\log R)$ locations by using a smaller $\nu$. A fixed-angle absolute estimate alone does not yield the gain: the model $\beta=1/2,t=j,J_j=j^{-3/2}$ already has the correct size $\sum j^{m-2}e^{-j\delta}\asymp\delta^{1-m}$ for **every** $m\ge2$ in the cancellation case. This model is a check on that majorant, not an Artin construction.

### 5.4 Coupling to the cusp probes

For either genuine 41959 doublet, all of the following are equivalent: $R_{\rm trace}$; finite weighted coefficient norm at 3; finite weighted norm at 4; no poles; a bound $\sum_{R\le\pm t<2R}J_\rho^2=O(R^{-1-\nu})$ for **some** positive $\nu$ on **one** end. In the forward direction there is no mass. In reverse use §5 and then §4. Equivalently a single power-saving pointwise $J_\rho=O(X^{-1-\nu})$ on one side suffices. In the disk at 4, $z_\rho=(\rho-2)/(\rho+2)$, $1-|z_\rho|^2=8\beta/|\rho+2|^2$. For a simple pole the residue of the composed cusp transform is $4\Gamma((\rho+1)/2)^2 c_{-1}/(\rho+2)^2$, **not** $c_{-1}$. For higher poles compose the full principal part; the exponential gamma damping prevents reading the raw bound from a finite coefficient table. In the polar alternative there is some interior singularity and the coefficient root limsup at 4 exceeds one. No signed SVD or upper bound on actual principal parts is supplied by these equivalences.

## 6. What the 41959 coefficients actually show

[computed] Used the [independently rebuilt packet](astra63_w20_audit_w20_big5_turn1_and_theorems.md#L114-L136): all 148,933 prime records (SHA-256 `beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b`) and the paired 2,000,000-index arrays including the unused record (`efe3235f1a0564f94728769bdf61da8c2047c7819ef37767a3fb0260be3fdfe7`). This run authenticates the arrays, not another field construction. Use the basis $1,\varphi$, $\varphi=(1+\sqrt5)/2$. Name the embeddings $a,b$ in file order, i.e. traces at 2 of $1-\varphi,\varphi$. Zero out multiples of $P$ for the untwisted pair. For the cubic twist restore $6\mapsto e^{2\pi i/3}$ on the prime-to-$P$ part and retain the minus invariant at $P$.

**Three different controls.** $\theta=6_s-4_s=\psi^5 a$ has prime traces twice the sign on orders five and ten, otherwise the original trace, and no factor at $P$. Also test $\theta\chi_8$. The [biquadratic virtual rows](astra63_w20_spar3_tilted_41959_weil_converse_and_rj_crossing.md#L87-L96) are $V_D=\chi_D(\chi_{-3}+\chi_{13}+\chi_{-39}-1)$, $D=1,8$; these are the guide's $V,V'$, **not** $\theta$. Generate by prime powers, setting the series to one at 3 and 13, also 2 for $D=8$. Their respective 100,000 and million-index cross-checks match `7a1a00962fe114ba0aac01ffbf47c1f2a4adab96c9fbaa98553785cf12653034` and `51ca610b4e1a08cd9a850f56459b0051c3142715594ab72d0eeaca45d8abcb17`. The last control is the genuine-prefix Euler patch of $L(4s,\omega)/L(2s,\omega^2)$ with the true local factor at $P$. It agrees with $a\omega$ through two million by construction; the same analytic tail bounds below apply **separately**, not an assertion that the exact coefficients agree beyond the prefix.

### 6.1 Full cusp coefficients at scale 4

For $k=0,1,2$ the following centers have componentwise absolute radii **0.000015, 0.000950, 0.03146** respectively. These include the whole omitted series, not just roundoff. The complex entry is split into real and imaginary rows. Distinct full-cusp $k=1$ intervals separate these controls except for the deliberate patch.

|row|0|1|2|
|---|---:|---:|---:|
|$a$|0.16406556|−0.20002309|−0.00701900|
|$b$|0.62156327|−1.80795041|2.40425633|
|$\theta$|0.03220492|0.10165955|−0.07377614|
|$\theta\chi_8$|0.43917746|−1.11866411|0.87698207|
|$V$|0.04767691|0.26375647|−1.11665258|
|$V'$|0.38536043|−1.05126991|1.52815371|
|$a\omega$ / patch, real|0.33449511|−0.75541349|0.86078906|
|$a\omega$ / patch, imaginary|−0.06026976|0.17947453|−0.33214475|

Method: expand $\Gamma((3+w)/2)^2\sum_{j\le M}a_j j^{-2-w}$ at $w=4z/(1-z)$ then subtract the bulk, $M=2\,000\,000$. Integer moments use floors of $2^{110}\log j,2^{136}/j^2$. For order $i\le6$ the absolute error before dividing by $i!$ is at most $2M\lceil\sqrt M\rceil15^i2^{-136}+6i15^i2^{-110}$ by the mean value theorem, $\sum d_2(j)/j^2<3$ and $\log M<15$. On $A<j\le2A$ the divisor sum is at most $A(3+\log(2A))$ by counting multiples. Bound the exponential coefficient by $K_k(+4\log(2A))$, convolve with the absolute gamma coefficients, sum dyadically. After 99 doublings each positive monomial has successive ratio $\le(1+1/99)^7/2<3/5$; tripling the last shell covers the rest. Radii already exceed 12 at order four. High-order prefix jets alone are not a resolution test.

### 6.2 Windowed energy — a different observable

Set $g$ to zero **outside** $0\le x\le10$ before projection. Coefficient errors below $0.00001$, energy errors below $0.002$ including tabular rounding. The last column is $\pi^3\int_0^{10}xe^x|g(x)|^2dx$. The paired complex energies add. A finite window can have a large energy even for an entire transform; a decoy can match a genuine one within the experimental resolution.

|row|$S_{1,4}$|$S_{8,4}$|$S_{32,4}$|$\sum_{1\le k\le32} k\lvert S_{k,4}\rvert^2$|total|
|---|---:|---:|---:|---:|---:|
|$a$|−0.200022|−6.507608|0.060306|1715.770|2020.402|
|$b$|−1.807943|−49.275041|0.281090|67835.913|71578.940|
|$\theta$|0.101659|8.351513|−5.630938|120219.130|137819.844|
|$\theta\chi_8$|−1.118673|−10.998756|0.595410|36806.813|60093.703|
|$V$|0.263756|−0.309915|0.019223|88.164|88.284|
|$V'$|−1.051270|26.684478|−1.175453|35055.555|35383.979|
|twist / patch, real|−0.755413|11.482218|0.270733|4753.198|4756.900|
|twist / patch, imaginary|0.179475|−12.961344|−0.396737|6435.281|6452.005|

[Verifier](../checks/astra63_w20_r2_coach01_audit_and_booker_plancherel_check.py#L114-L249). At a node put $h=e^{-x}$, $F=4h^3\sum j a_j K_0(2jh)$; integrate $F K_k(-4x)$ and $xe^{4x} F^2$ for real coefficient channels. Group into 115 integer cells about $j_0$, $|j/j_0-1|\le1/16$. Form 32 exact integer power sums per cell. Expand $K_0(z(1+t))$ via $(1+t)f''+f'-z^2(1+t)f=0$ and seeds $K_0(z),-zK_1(z)$. On radius $1/2$ the bound $K_0(z/2)$ gives remainder $\le(8/7)8^{-32}e^{-z/2}\sqrt{\pi/z}$. At $z>77$ or beyond the ledger sum the majorant $2j^2 e^{-2jh}\sqrt{\pi/(4jh)}$ by the elementary quadratic geometric series. The cutoff avoids the region of poor absolute Bessel accuracy; it does not turn off the error bound.

For each unit panel centered at $c$, in the complex disk of radius 1 let $d=e^{-c-1}$ and $q=e^{-d}$. Since $\Re(2e^{-x})\ge d$, the continuation is bounded by $F_0=8e^{-3(c-1)}\sqrt{\pi/(2d)}q(1+q)/(1-q)^3$. The Laguerre generating circle $|z|=1/2$ costs $2^K\exp(4+\max(4c/3,-4c))$ through order $K$. The energy integrand costs $(|c|+1)e^{4(c+1)}F_0^2$. Gauss–Legendre with $l$ nodes is exact through $2l-1$; Cauchy's geometric tail on the half-radius and positivity of weights cost at most $2^{2-2l}$ times the respective suprema. Used $l=83$ for the window and 60 for bulk $[-5,0]$ through order six. Beyond that negative endpoint $h\ge e^5$, the same positive kernel bound and $|K_k(4\log h)|\le 64h^4$ for $k\le6$ bound the integral by $10^{-40}$ (even $10^4\int_{148}^\infty h^6e^{-2h}dh$ suffices). No interpolation across a possible pole is used.

**A strict separation off the genuine family.** The cubic prefix patch actually has finite scale-3 norm but infinite scale-4 norm. Its finitely many Euler corrections are units on $\Re s>0$. The denominator has infinitely many zeros $\rho$ with $\Re\rho\ge1/2$; at $s=\rho/2$, $L(2\rho,\omega)\ne0$ by nonvanishing on and beyond one. Such a pole precludes finite scale-4 norm by the Laplace integral and Cauchy–Schwarz. Yet on $\Re s\ge1/2$ up to any fixed right line the quotient and each fixed derivative grow at most polynomially. To see this for the reciprocal at the edge, use $\zeta(\sigma)^3 |L(\sigma+it,\chi)|^4 |L(\sigma+2it,\chi^2)|\ge1$ for $\chi=\omega^2$ by the nonnegative cosine polynomial. Both nonprincipal series and their derivatives are $O_j(1+|t|)$ for $\sigma\ge1$ by partial summation. At $\sigma=1+h$ the lower bound is $\gg h^{3/4}(1+|t|)^{-1/4}$; take $h=(1+|t|)^{-8}$ and bridge back by the derivative estimate, using nonvanishing on the remaining compact set. Differentiate the reciprocal. Shifting the gamma-weighted Mellin integral to the center and integrating by parts now gives arbitrarily fast log decay. Thus even **finiteness of the entire critical-line energy series** do not force the opposite half without the genuine reflection.

## 7. Explicit height for the cubic twist

Use the [Fricke kernel and sign](astra63_w20_audit_w20_big5_turn1_and_theorems.md#L119-L136), $F=\Lambda K_N$, $N=P$. The vertical sides are $2,-1$. The earlier independent calculation gives $|D|<2.471168\cdot10^{-61}$ for the two embeddings and conjugates and $|V_T|<19152917e^{-T\arctan(1/4)}$. We retain those arithmetic inputs. Here is the previously missing horizontal certificate, adapting [the log-distance method](astra63_w20_audit_w20_big2_turn1_and_theorems.md#L237-L257) to a **nonreal** twist.

Write the **uncompleted** quotient $L=U/G$ with $G=L((4_s+6_s)\otimes\omega)$ and $U=L((a+4_s+6_s)\otimes\omega)$. Both are entire induced characters: for $G$ use the order-12 dicyclic line and for $U$ a primitive order-ten rotation character ([induction check](astra63_w20_laguerre_booker_excess_and_ideal_class.md#L16-L24)). Twist only after taking symmetric powers. Counting weights $j,j-2,\ldots,-j$ congruent to $-1\bmod3$ gives conductor exponents $1,3,4$ on $a,4_s,6_s$, so $G,U$ have exponents **7,8**, not the untwisted 6,8. All gamma shifts are one.

For one such companion $H$ of degree $d$ and conductor $P^e$ on $-1/2\le\sigma\le7/2$,

$$|H(s)|\le 2^{2d}P^e|s+5|^d.$$

At left the ratio per gamma is $\pi^{-1}|1/4+it/2|$ by recurrence and the reflected Euler line is $3/2$ with $\zeta(3/2)<3$. At right use Euler convergence. Divide by the polynomial and apply strip Phragmén–Lindelöf to these finite-order entire functions. Center **two** disks at $3/2\pm i(n+1/2)$, $n=15000$. On radius 2 use

$$M=2^{20}P^7(n+12)^{10},\qquad U_*=2^{24}P^8(n+12)^{12}.$$

At each center $|G|\ge 3^{-10}>2^{-16}$. Jensen gives at most $K=681$ zeros with multiplicity in radius $3/2$, the least $K$ with $4^K\ge3^K 2^{16}M$. Divide these out by radius-two factors $2(z-\alpha)/(4-\bar\alpha z)$. Harnack on radius $9/8>\sqrt{5/4}$ costs seven, giving modulus at least $2^{-112}M^{-6}$ for the quotient. Each removed factor along the required right-half horizontal segment is at least $|T-\tau_j|/3$, using the sign-adjusted ordinate. Average **one combined sum** for both disks: $\int_n^{n+1}\log|t-u|dt\ge-1-\log2> -\log8$. Therefore at a common rational $T\in(n,n+1)$ the product of all distances is at least $8^{-m}$, $m\le2K$. To use this for each subset, replace distances by $\min(1,|T-\tau_j|)$ **before averaging**: the integral of this clipped log is also minimized at the midpoint, with the identical minimum by symmetry and monotonicity. Each subset now has at least the full product. Thus $|G|\ge2^{-112-10K}M^{-6}$ on both segments. This is an **existential selected height**, not a claim at 15000, every height, or a particular computed rational.

For $1/2\le\sigma\le2$ rotate the defining Bessel–sine Mellin integral by $\pm\theta$, $\theta=\arctan(15/32)$. For $|w|\le2$, $2\pi(\cos\theta-|w|\sin\theta)>1/3$. Taking absolute values and integrating the radial variable first costs at most $2\Gamma(\sigma)3^\sigma\int_0^\infty (\cosh u)^{-\sigma}du\le108$, times $e^{-\theta T}$. Here $\int(\cosh u)^{-1/2}du\le2\sqrt2$ on the positive axis. The prefactor per point is $y^{1/2-\sigma}$ at heights $2/P,1/(2P)$; the reflected points have height $2/5$. On the left half reflect both $\Lambda$ and the kernel to those dual points; the conjugate dual uses the opposite ordinate already covered. Bounding both points by $2^{12}P^2$ including the integral constants yields

$$M_T=\max_{-1\le\sigma\le2,\,\pm}|F(\sigma\pm iT)|\le 2^{112+10K+12} P^2 U_*M^6 e^{-\theta n}<1.878\cdot10^{-184}.$$

The integer prefactor has 8,876 bits; $|V_T|<2.450\cdot10^{-1589}$. The right-minus-left orientation gives the plus Fricke defect and costs $3M_T/\pi$ for both horizontals. Consequently

$$\boxed{\left|\sum_{|\Im\rho|<T}\operatorname{Res}_{s=\rho}(\Lambda K_P)\right|<2.472\cdot10^{-61},\qquad 15000<T<15001.}$$

No GRH or zero search. This is a **signed** aggregate of residues of the product, including all kernel derivatives at multiple poles. It neither upper-bounds $J_\rho$ nor detects a genuine pole. The two orientations of the cubic character give conjugate companion denominators; the other binary embedding uses the same denominator. The same selection suffices.

## 8. Central derivative: a rigorous bound, not a high-accuracy value

For the untwisted $Q=L(a)L(b)L(6_s)$ use [the binary tetrahedral induction](astra63_w20_audit_w20_big2_turn1_and_theorems.md#L191-L196) and Langlands, *Base Change for GL(2)*, Theorem 3.3, as a theorem input. Restriction of the natural tetrahedral doublet has inner products $1,1,0,1$ against the four spin characters (average over orders $1,2,3,4,6$ of sizes $1,1,8,6,8$). Inducing gives precisely this degree ten, not a linear-character induction. The conductor is $P^8$ and the sign is minus. If both doublets are holomorphic, the three odd-sign factors vanish centrally and $Q'(1/2)=0$. The converse is not asserted.

I get the following **unconditional enclosure in raw units** using 224-bit Arb and the signed prime data:

$$Q'(1/2)\in[-B,B],\quad B=8300030.96850770994837672614652641730061869250475477.$$

This is high precision for the **upper bound**, not for the value. The requested small-error central evaluation remains unresolved: zero is included, and no significant digit of the derivative is certified. In particular no substitution of the two-million-term series at $1/2$ is valid; the square-root conductor alone is $P^4$. The following calculation gives a rigorous alternative to extrapolation.

Let $z=s-1/2$, $a_*=3/4$ and

$$F(z)=(P^4/\pi^5)^z[\Gamma(a_*+z/2)/\Gamma(a_*)]^{10} Q(1/2+z).$$

It is odd, $F'(0)=Q'(1/2)$. On $|\Re z|<c$, $1/2<c<3/4$, divide by the strip Blaschke factor $\tan(\pi z/(4c))$. Its boundary modulus is one. At zero the subharmonic inequality gives $\log |Q'|\le\log(\pi/(4c))+\mathbb E_c\log|F(c+it)|$, where the two edges agree by reflection and the probability density is $\operatorname{sech}(\pi t/(2c))/(2c)$. This follows by the disk map, or rectangles and exponential decay of harmonic measure; the completed function decays at height infinity, and the boundary log is integrable. Zero derivative is automatic in this inequality. The characteristic function of this density is $1/\cosh(c\xi)$ and the variance is $c^2$.

The harmonic average of the two gamma logs equals the central log by zero-free harmonicity in this strip (at most linear-log vertical growth). Hence the net gamma contribution is five times the expectation of the log right/left modulus ratio. Let $c\downarrow1/2$. With $u=t/2$ the squared ratio becomes $u\coth(\pi u)\le(1+\pi^2u^2/3)/\pi$ by the partial fractions of coth. Jensen bounds the gamma multiplier by $((1+\pi^2/48)/\pi)^{5/2}$. On the Euler side first integrate the absolutely convergent log series at $c>1/2$. The Fourier transform gives an absolutely summable limit:

$$C=\sum_{l^k}\frac{2\,\operatorname{tr}(\operatorname{Frob}_l^k\mid Q^{I_l})}{k\sqrt{l^k}(l^k+1)}.$$

Here $Q^{I_l}$ denotes the invariant space of the inducing sum. For orders $1,2,3,4,5,6,10$ the traces are $10,-10,-2,0,0,2,0$. At $P$ use $2(-1)^k$. The 149,235 powers through two million give $-0.580822375048611998692529131693618947938041314493037250$ within $3\cdot10^{-55}$. The remainder is at most $40/\sqrt{2000000}$. Multiply the gamma bound by $(\pi/2)P^2\pi^{-5/2}\exp(C_{\rm finite}+40/\sqrt{2000000})$. The [Arb result](../checks/astra63_w20_r2_coach01_audit_and_booker_plancherel_check.py#L273-L290) is $8300030.96850770994837672614652641730061869250475476973$ within $5\cdot10^{-48}$. The wide interval is due to discarded interior zero information, not inadequate arithmetic precision.

## 9. Reproduction, limits and decisions

[Standalone verifier](../checks/astra63_w20_r2_coach01_audit_and_booker_plancherel_check.py). Run on the authorized worker with Python 3.12, python-flint 0.9.0, cypari2 2.2.4 and SymPy 1.14; `PACKET` denotes the genuine 2M data directory, `CENSUS` the compressed-data container identified above or the raw CSV. No delivered code is imported or executed. The verifier takes no network actions, installs nothing and produces no sidecar. From a checkout with the two data inputs supplied:

```sh
python -B -u attacks/checks/astra63_w20_r2_coach01_audit_and_booker_plancherel_check.py --selftest --packet "$PACKET" --census "$CENSUS"
```

[computed] Full run exit **0**, 16 expected rejections, stdout SHA-256 `99dabea8e3cd1099bb4355842bfb449766af20ddb4e71f01616a2da916332b30`. The checks cover the split forms, valuations and contact arithmetic, the gap between the two transverse slopes, the zonotope and exact optimum, the oldform lattice, finite Rademacher expectation, polynomial and Gram identities, angle power budgets, actual Bessel moments, selected-height constants and the derivative **bound**. Negative controls include truncation, wrong signs/factors, missing a quadratic step, the printed Case A comparison, the radius claim, changing a lift coordinate, a dropped square correlation, wrong Gram weight, wrong scale, undersized Jensen count and wrong gamma correction. Neither these tests nor the 20-row Gram check proves the infinite-dimensional arguments. Initial diagnostics caught a dummy-record convention and poor absolute Bessel radii around the crossover; the final run uses the authenticated record and a rigorously bounded earlier tail. A redundant composite-factorization diagnostic was stopped after separating the coprime factors. All scientific calculations were remote. No proof assistant or formal closure is claimed.

**Scope of the recommendations.** In [the review's synthesis](../coach_reviews/review_01_carbon_20261212.md#L116-L149), a small surplus cannot replace the absolute bound: $\log\lambda_m/m=h(v)-D_L+E_m/m$ and the sign of the last term is positive. Nor is $1/30$ an arbitrarily small fixed-depth slack. The moving-angle result gives a different sufficient upper-bound target from the stacked singular-value test, not an estimate of that test or a proof of the benchmark. The tilt preserves the full kernel but is not a competing modular projector. Thus none of these arguments licenses abandoning all other directions or naming a necessary proof method.

### List B — established within scope

* The repaired unrestricted transverse gap, depth-two Gauss absorption, and shrinking last-step-line coefficient. Exact continuous covering radius and the retained large tilted lift. The genuine full-lattice quotient identity and conditional equivalence, not the missing uniform pairing bound.
* The squarefree and deterministic sign obstructions, extended unitary split, strict nonreflecting decoy separation, and the one-sided moving-angle principal-part obstruction of §5. The latter is new here and needs independent review before reuse.
* Actual finite cusp intervals and the finite selected-height signed polar balance for the genuine cubic twist. A certified upper envelope, not a high-accuracy central derivative measurement.

### List A — open

No point-height-independent absolute norm theorem, subpower covering/repulsion theorem, measured vanishing of $Q'(1/2)$, genuine principal-part upper bound, trace estimate or Artin/automorphy conclusion. The tilt is not evidence against orthogonal lifting. No universal anchor moved: **Gate C 0/6**.

Digest convention: verifier literal. For either Markdown file, zero just the two 64-hex digest fields on the `report` and `inbox` lines below before hashing UTF-8 with LF. The separate handback lists all three literal hashes.

```yaml
completion_record:
  proved: "For a polar genuine even Artin doublet over Q, each height sign and every nu > 0, limsup X^(1+nu) J is infinite; depth-dependent last-line absorption; level-37 radius 52/51; selected-height cubic-twist balance below 2.472e-61."
  open_assumptions: "High-accuracy Q derivative, absolute norm source, uniform Petersson repulsion and a genuine arithmetic upper bound for one-sided raw principal parts remain open."
  refuted: "Level-37 continuous radius at most one, arbitrary-basis N-squared separation and all-prime determinant-one recurrence; the prime-only Rademacher shell loses a logarithm."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — moving integer angles improve the one-sided exponent and the continuous tilt obstruction is corrected exactly."
  audit_needed: "Independently challenge section 5 additive conductor uniformity and maximal-mean kernel averaging before promotion; check section 7 selected-height constants."
  next_attack: "Control a dyadic squared principal-part block by R^(-1-nu) on just one end for a genuine twist, without assuming holomorphy."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md f0ca58a966733c0954488f50772dec08e09244f94987987e78a9c745f0c6a67a"
    verifier: "attacks/checks/astra63_w20_r2_coach01_audit_and_booker_plancherel_check.py cf029844528f47992d5bb43db51bde3c1b39b5c256013632c35b31a81fe4a854"
    inbox: "wiki/inbox/20261212-170137_astra63-w20_r2-coach01-audit-plancherel_cb41.md 9d8851fc475b7ea8192056143ca4cb588e688366d7332ff94f076848d0a994e2"
```
