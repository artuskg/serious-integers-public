# Twenty-five initial 41959 base zeros, the ordinary $A_5$ obstruction and a primitive support bound

Wave 20 · Lane 2 · Round 15 · 13 December 2026 · Lane deltas **Gate C: 0/6**, **Gate D: 0/6** · [Verifier](../checks/astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit_check.py) · [Errata](ACTIVE_ERRATA.md)

**25/25 on the trusted-import track.** At 41959 the six new clearances are 10, 11, 12, 14, 23 and 25. All 3,481 ordered join–meet quotients in the ordinary quintic splitting field are regular for $|\Im s|<\gamma_{26}=92.491899\ldots$. At 25 it took 44 consecutive residual labels to force a contradiction. A separate spin calculation tightens the compensated pair to below .00088 on the high-response pole branch. The actual central doublet signs remain open.

**General reduction.** The rank criterion at 5 extends through double base zeros. Two class values modulo $5^h$ give a sharp higher-multiplicity test. For the unmodified targets, (2) below reduces the outstanding signed-order condition to a one-sided bound for one explicitly moving prime sum per representation.

**Batch C.** The degree-ten argument does reach every $\beta>4/5$ using the trusted predecessor law and the Round 10 transport hypotheses. It uses ordinary primes. The independent powerful-level calculation raises the finite support floor from 31 to **45** and retains the energy lower bound. The two arguments address different families.

## 1. LOAD-BEARING PROVED

**List B.** PROVED-FULL denotes a paper argument, EXACT-COMPUTED a finite certificate. The new deductions marked `unchecked` await independent review. The imported premises are identified in §2. No local Lean compilation or internal review of an imported proof is claimed.

### 1.1 Reading the two targets backwards [equivalence | unchecked | universal]

The [Artin target](../../statements_only/statements_only/ArtinHolomorphy.lean#L24-L55) requires a polynomial at **each** finite prime, then an entire function for **every** choice of those factors for each nontrivial irreducible. Take a prime above the base prime by lying over. Its contraction is nonzero, so it is a finite prime. The residue cardinal in the target equals the absolute norm. A lift of arithmetic Frobenius exists by surjectivity onto the residue Galois group. Conversely the displayed congruence in the target preserves the prime, by applying it to elements in the prime and using maximality. The lift normalizes inertia, so it restricts to the specified subspace. All lifts induce the same restriction, and change of prime conjugates it. This proves existence and independence of the determinant as a function of **all** complex $z$, including at ramification.

The [Dedekind target](../../statements_only/statements_only/DedekindConjecture.lean#L10-L24) requires two families, with arbitrary base in the first. In a finite Galois closure write $\pi_H=\operatorname{Ind}_H^G 1$. The nested quotient uses $\pi_H-1$ over its base. For the compositum take the common Galois closure over $\mathbb Q$ and use
$$
 \pi_{H\cap J}+\pi_{\langle H,J\rangle}-\pi_H-\pi_J.
$$
These are genuine characters without trivial summand. For the second take the quotient of the space of functions on $G/(H\cap J)$ by the sum of the two lifted function spaces. Their intersection consists of the functions invariant on the right by the generated subgroup. This also handles coincident or nested fields. Induction includes inertia factors.

For each resulting representation $\chi$, a meromorphic continuation agreeing on $\Re s>1$ is unique. The Euler product is absolutely convergent there. Brauer induction, nonvanishing of finite-order Hecke functions on the one-line away from their trivial pole and the functional equation give no additional poles outside the open strip. At 1 the net pole multiplicity is the trivial multiplicity, zero here. At the reflected boundary and farther left the reciprocal gamma factors introduce only zeros. Thus with off-line regularity the exact outstanding obligation is **no negative order anywhere on the line** for the indicated family. Once that holds, use the holomorphic representative at every removable point. Conversely the target's equalities on the initial half-plane force this condition by analytic continuation. In particular there is no assertion about the raw library Dirichlet series outside that half-plane.

### 1.2 Every multiplicity in an ordinary $A_5$ extension [theorem | unchecked | class]

Let $E/F$ be Galois with group $A_5$. All subfields considered here contain $F$. Take any strip point. Use $(m,x,y,z,w)$ for orders on $(1,3,3',4,5)$, $p=x+y$, and
$$
 b=m+z,\quad j=p+z,\quad D=\operatorname{ord}\zeta_E=b+3j+5w.
$$
The [monomial rows](astra63_w20_r12_online_artin_erh_and_green_tube.md#L13-L46) give $m,b,p,j,w,x+z+w,y+z+w\ge0$. In particular $b$ counts quintic-field zeros and $j$ counts zeros of the induced $S_3$ sign. The projection of the seven inequalities onto $(b,j,w)$ is exact for fixed $m\ge0$. In addition to their nonnegativity one needs just $j+m-b\ge0$ and $j+b-m+2w\ge0$, since we can split $p$ into two integers each at least $m-b-w$.

All 3,481 ordered join–meet tests **between these fields** reduce to
$$
 R=p+4z+3w=j+3(b+w-m),\qquad
 3R=D+8b+4w-9m,\qquad 420R=3Q_2+4Q_3.                 \tag{1}
$$
The first reduction uses the [59-subgroup enumeration](astra63_w20_r12_online_artin_erh_and_green_tube.md#L13-L46). The verifier reconstructs the two [four-point forms](astra63_w20_r14_41959_first_zero_4pt_and_folding_escape.md#L15-L32) from the permutations. Their rows on $(p,z,w)$ are $(40,220,220)$ and $(75,255,150)$. The other two exceptional orders are $(R+2j)/3$ and $R+p$. Thus only $m>0$ and $D\le9m-3$ need be tested for (1).

For **all nested quotients** between subfields of $E/F$ the exact test is $b\ge m$. Necessity comes from the quintic. Sufficiency follows since the permutation-module differences are genuine, rational, with zero trivial multiplicity, hence use the two threes equally. The same test then suffices for join–meet. For **all ordinary Artin factors**, one needs in addition $|x-y|\le p$. Equivalently write $e_\pm=x+z+w,y+z+w$ for the two oriented monomial orders. The entire set of tests is
$$
 m\le b,\qquad b+w\le m+\min(e_+,e_-).
$$
This uses just effective divisors of field zetas and monomial functions. It applies to the ordinary quotient group of a binary extension, with no automatic statement about the spin representations. If $z=-l<0$, then $p\ge l,\ p+2w\ge2l$ give $D-m\ge 3l/2$ by minimizing $3p-4l+5w$. If a triplet is negative with $z\ge0$, then $z+w\ge1$ gives $D-m\ge4$. A negative triplet with $z=-l$ needs $w\ge l+1$, giving $D-m\ge4l+5$. In particular $D\le m+1$ clears all ordinary factors and $D\le m+3$ clears the threes. The respective offsets are sharp on the cone via $(1,1,1,-1,0)$ and $(0,-1,1,1,0)$.

**Two exact information thresholds.** Let $B,C$ be the class values of the order character at orders 2 and 3. Then
$$
 B=b-j+w,\quad C=b-w,\quad 12b=D+3B+8C .
$$
Over the residue field at 5 the original convolution kernel has rank $r_5=[5\nmid b]+9[5\nmid j]+25[5\nmid w]$, as checked for all 125 residue triples by finite-field elimination.

* Knowing $(m,D,r_5)$ suffices through $m=2$. At one, failure is exactly $(D,r_5)=(3,9),(6,9)$. At two, the failure list is $(4,10),(7,10),(5,25),(6,9),(9,9),(12,9),(15,0),(8,34),(11,34)$. Enumerate $D=1,\ldots,9m-3$, $w=0,\ldots,\lfloor D/5\rfloor$, $j=0,\ldots,\lfloor(D-5w)/3\rfloor$, set $b=D-5w-3j$, and use the projection above. At $m=3$ the triples $(4,1,0),(1,2,0)$ share $(D,r_5)=(7,10)$ with opposite signs.
* For $q=5^h$, $h\ge1$, knowing $(m,D,B\bmod q,C\bmod q)$ suffices through **$m\le\lfloor3q/4\rfloor$**. This is sharp. Here the two class values are integers, avoiding any lift of a root of 5 to a root modulo $5^h$. Indeed these data recover $b,j,w\bmod q$, as 12 and 3 are units. For a negative triple $b+w<m$ and $j<3(m-b-w)$. Another triple has $b'=b+qu,\ w'=w+qv$ with $u,v\ge0$ since $m<q$. Unless identical, $u+5v$ is a positive multiple of 3 and $j=j'+q(u+5v)/3$. For $u=0$ this costs at least $5q$. For $u>0$ use $j'\ge b'-m$ to obtain $j\ge b-m+q(4u+5v)/3\ge b-m+3q$ (check $u=1,2$ separately). This contradicts $4m\le3q$. At $m=\lfloor3q/4\rfloor+1$ take $(0,3q-m,0)$ and $(q,q-m,q)$. Both are feasible, have the same data, and give $3q-4m<0<7q-4m$.

This is a universal test for the degree-37 order with digit precision depending only on **base** multiplicity. The inputs are exact character values of the order packet. No reduction of a floating-point estimate is licensed.

### 1.3 A single moving prime sum for every line sign [equivalence | unchecked | universal]

Here is a prime-side formulation of the remaining analytic input, with no enumeration of ordinates, supremum over frequencies or assumed separation. Fix any one of the genuine characters above, or any nontrivial irreducible. Assume all its nontrivial orders lie on the line. Put
$$
 t_n=(\log\log n)\sin(\log\log n),\quad
 \nu_\chi=|G|^{-1}\sum_{g\in G}\chi(g^2),\qquad n=3,4,\ldots .
$$
For unramified prime ideals of the **base** field put $v=\log N\mathfrak p$, and set
$$
 A_n(\chi)=\frac2n\sum_{v\le n}
 (1-v/n)\frac{v}{\sqrt{N\mathfrak p}}
 \Re\!\left(\chi(\mathrm{Fr}_{\mathfrak p})e^{-it_n v}\right)
 +\frac{\nu_\chi}{2}\operatorname{sinc}^2(nt_n/2).
$$
Here $\operatorname{sinc}u=\sin(u)/u$ continuously at zero. Then
$$
 \boxed{L(s,\chi)\text{ entire}\quad\Longleftrightarrow\quad
             \limsup_{n\to\infty} A_n(\chi)<1.}                       \tag{2}
$$
In the regular case the limsup is at most zero. A pole of depth $d$ gives limsup at least $d$. Only this implication uses the integrality threshold one, through $d\ge1$.

**Proof.** Use the explicit formula with $W(v)=n^{-1}(1-|v|/n)_+$ and translate to $t_n$. Its transform is $\operatorname{sinc}^2(nt/2)$. Apply Brauer term by term, pairing the dual coefficients on the reflected side. Trivial pole terms cancel by the absence of a trivial summand. Ramification and powers at least three cost $O_\chi(1/n)$ by absolute summation. The conductor and gamma terms are $O_\chi((1+\log(2+|t_n|))/n)$ by convolution with the squared sinc and the digamma bound. For squares use the fixed-extension prime ideal theorem with Frobenius weights $\chi(g^2)$, main term $\nu_\chi X$ and error $O_\chi(Xe^{-c\sqrt{\log X}})$, absorbing any fixed exceptional term. Partial summation gives error $O_\chi((1+|t_n|)/n)$ and main term
$$
 (2\nu_\chi/n)\int_0^{n/2}(1-2u/n)\cos(2t_nu)\,du
 =(\nu_\chi/2)\operatorname{sinc}^2(nt_n/2).
$$
The sign is **plus on the prime side**. Consequently $A_n=-\sum_\gamma m_{\chi,\gamma}\operatorname{sinc}^2(n(t_n-\gamma)/2)+o(1)$, with signed orders and $\sum |m_{\chi,\gamma}|/(1+\gamma^2)<\infty$ by Brauer. This proves the regular direction. For fixed $\gamma$, the continuous drift crosses it infinitely often. Rounding each such argument to a neighboring integer gives $n|t_n-\gamma|\to0$ by the derivative bound $(1+|\log\log n|)/(n\log n)$. Dominated convergence on this subsequence leaves exactly $-m_{\chi,\gamma}$. A central atom is included. This proves (2).

This supplies an exact one-sided, prime-only question for a future proof. It uses ordinary prime ideals even for composite field degrees. It does not require quantitative uniformity in the extension. The same search works with a fixed periodic schedule of finitely many characters by rounding to the corresponding residue class. For the ordinary $A_5$ case use the four and each oriented three for the full Artin test, the four alone for nested plus join–meet, or the degree 37 alone for join–meet. The square coefficients $\nu_\chi$ are respectively $1,1,1,9$ in the list four, three, conjugate three, degree 37. The degree-37 representation is $3+3'+4\cdot4+3\cdot5$.

### 1.4 Forty-five active primitive twists [theorem | unchecked | class]

Take $N=16\cdot41959^2$, any prime $p\equiv1\bmod N$, $k=4622$, $q=p^k$, $n=\varphi(q)$ and $h=n^2/q$. The finite theorem assumes exactly the rows
$$
 B(u)=\sum_{\operatorname{cond}\chi=q}z_\chi\chi(u)=C\ne0
 \quad\text{for }u\equiv1\bmod p^2,\quad Nu\mid p^{4620}-1,\quad (u,N)=1. \tag{3}
$$
Then
$$
 \#\{\chi:z_\chi\ne0\}\ge45,\qquad
 \mathcal E=h\sum|z_\chi|^2\ge5\,082\,890\,895\,360\,|C|^2 .
$$
Even after combining equal restrictions to $1+p^2\mathbb Z$ the support lower bound holds. The coefficients may be arbitrary complex numbers satisfying (3).

**Audit of the rows.** Use the [Batch C construction](astra63_w20_intake5_batch_c_p1_analysis_and_sums.md#L133-L167). Among $d>1$ dividing 4620 delete 2 and 4. Then $\Phi_d(p)\equiv\Phi_d(1)\bmod N$ is a unit, since the only remaining prime powers are odd primes distinct from 41959. The deleted factors fail at 2. There are 15 indices each of Möbius signs $+1,-1,0$. Every subset with sum zero gives a row by multiplication, using $\Phi_d(p)\equiv1-\mu(d)p\bmod p^2$ and reserving $p-1$ for $N$. At the largest differing index after cancelling common factors a primitive prime divisor distinguishes products by Bang–Zsigmondy. Here $p$ is odd and all indices used are greater than two, so the exceptions are absent. The products are positive below $p^{k-1}$. Thus $2^{15}\binom{30}{15}$ distinct rows are orthogonal by primitive orthogonality
$$
 \sum_\chi^*\chi(u)\overline{\chi(v)}
  = n[ u\equiv v\bmod q]-(n/p)[u\equiv v\bmod q/p].
$$
The squared row norm is $h$. Bessel gives the energy assertion.

**An extra annihilation per pair of generators.** Pair opposite signs of the same parity first. The odd squarefree list has counts 7 and 8, the even has 8 and 7. These give 14 products $V\equiv1\bmod p^3$. Indeed for odd squarefree $d>1$ the expansion modulo $X^3$ is $(1-X)^{\mu(d)}$ and for twice such an index substitute $-X$ in the odd polynomial. One mixed pair remains. Each of the 15 zero indices $d=4e$ gives a singleton $U=\Phi_{2e}(p^2)$, $v_p(U-1)=2$. Match 14 such $U$ with the 14 high products $V$, leaving two unused generators. All subset products of these 30 generators satisfy (3).

For any one matched pair the rows $1,U,V,UV$ can annihilate any three primitive frequencies while retaining the constant. To see this, write $z_i=\chi_i(U),y_i=\chi_i(V)$ temporarily for their values. Primitive characters are faithful on the principal units, as their kernels miss the unique order-$p$ subgroup. Thus $U$ generates $1+p^2\mathbb Z$ modulo $q$, the $z_i$ are primitive $p^{4620}$-th roots, and $y_i\ne1$ belong to the lower field $\mathbb Q(\zeta_{p^{4619}})$. Equal $z$ give identical rows. With at most two distinct $y$ use $T_V-y_1$ for the repeated group and, if necessary, $T_U-z_i$ for the remaining frequency, with $T_V B(x)=B(Vx)$. Fewer than three frequencies can also be handled one per generator.

Otherwise the four rows $(1,z,y,zy)$ for the constant $(1,1)$ and the three distinct pairs are independent. A singularity would give a fractional linear map between the two lists by a nonzero bilinear equation. A reducible equation covers at most two points because both coordinates are separately distinct. Hence the cross ratio of $1,z_1,z_2,z_3$ would lie in the lower field. Write $z_i=\zeta^{f_i}$ for a fixed primitive root and $a,b,c$ for the three nonzero residues of $f_i\bmod p$. A cross ratio $\lambda\ne0,1$ in that field gives, after choosing the ordering,
$$
 (1-\lambda)z_1z_2-z_1z_3+\lambda z_2z_3-z_2+\lambda z_1+(1-\lambda)z_3=0.
$$
By independence of $1,\zeta,\ldots,\zeta^{p-1}$ over the lower field, no exponent among $a,b,c,a+b,a+c,b+c$ occurs exactly once.

* If the residues are distinct the two triples coincide as sets. Summing gives $a+b+c=0$, making the first set closed under negation, impossible for three nonzero residues at odd $p$.
* If exactly two coincide, reorder with $a=b\ne c$. All reordered cross ratios still belong to the lower field. Avoiding a singleton forces $c=2a$. The groups at $a$ and $a+c$ give $\lambda=z_2/z_1=z_1/z_2$, impossible for distinct odd-order roots.
* If all coincide, an automorphism fixing the lower field multiplies all $z_i$ by the same nontrivial $p$-th root. This changes the cross ratio since $(Tz_1-1)/(Tz_2-1)$ is injective in $T$ and the other factor is constant in $T$.

This proves the asserted independence. A linear combination of $1,T_U,T_V,T_{UV}$ therefore kills the three nodes with value one on the constant. Multiply the 14 operators, using a single translation difference for each remaining generator. Up to $14\cdot3+2=44$ frequencies would be annihilated while the value at 1 from (3) stays nonzero. This proves the claim.

**Finite checks [theorem | independent_audit | finite_test].** The [checker](../checks/astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit_check.py#L591-L685) evaluates the cyclotomic factors at $p=N+1$ and $p=Nr+1$ for $r=8439\cdot2^{207}+1$. The second uses Proth at 5 and Pocklington at 2 with $r^2>p$, and has exactly one fixed point of quintic Frobenius by the degree-one gcd. It also checks all leading-digit cases at eight small primes, then 12,640 triples for nodes of orders $3^2,5^2,7^2$ by finite-field minors with exact cyclotomic fallback. These examples test the argument at small order. The field proof covers the large exponent.

### 1.5 Ordered zeros and a proof by empty intervals [theorem | unchecked | finite_test]

**Arithmetic input.** Use the [41959 quintic and local factors](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L181-L244). The ordinary six
$P=\zeta_{K_{12}}/\zeta_{K_6}$ is the induced $D_{10}$ sign. Its degree is six, its conductor $41959^4$, its six gamma shifts zero and its sign positive. The sign, order and gap deductions use its entireness and the line premise for positivity. It is distinct from the binary spin six.

I extended the [R14 segmented calculation](astra63_w20_r14_41959_first_zero_4pt_and_folding_escape.md#L124-L161) to $\lfloor e^{25.5}\rfloor=118\,716\,009\,132$. There are **4,854,450,592 prime powers**, with counts $80\,918\,733$, $1\,213\,591\,652$, $1\,618\,142\,078$, $1\,941\,798\,127$ for power orders $1,2,3,5$, plus two bad powers. Their traces are $6,-2,0,1$ and 2 respectively. For unramified odd $\ell$ test the first three Frobenius iterates of $X$ modulo $X^5-X^4-18X^3-15X^2+13X+3$, leaving order 5. At 2 use irreducibility. The reduction of each monomial through degree eight has coefficient one-norm at most 3020. In the extended range $25\cdot3020\,\ell^2<2^{55}\ell$ since $\ell<2^{38}$. Thus the offset $2^{56}\ell$ still keeps the Montgomery input positive and below $2^{64}\ell$, with the addition inside 128 bits.

The [moment code](../checks/astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit_check.py#L28-L151) retains 21 Taylor moments of $128(a-c)/c$ at scale $2^{60}$, $c$ the midpoint of the integer endpoints of each log cell of width $1/64$. Here $a=\ell^v$. As in R14 the error per power in moment $r$ is at most $(12r+1)2^{-60}$ including the factor $T(a)/v$, doubled in the count for spin ten. For the complex exponent $s$ on a unit Cauchy circle take integer $b_0\ge |s|$ through 130. The binomial tail is at most $2\binom{b_0+20}{21}128^{-21}$ before multiplying by the central power. Include the factor 3 for the local log shift and the derivative factorials. All ball sums use 160 bits. The cumulative table through 25.5 hashes to `2b7535a0d2353add45f037f08e204baf35044f96f5fb796c61109eed4991496b` under the checker's integer serialization.

**Order statistics.** Fix a Riemann ordinate $\gamma$. Write $t=\Im\rho-\gamma$ on the ordinary-six zero measure. For a hypothesized double zero subtract **two** atoms at $t=0$, leaving a positive integral measure $\nu$. Leave the reflected atoms in the measure. By [R14 (6)–(7)](astra63_w20_r14_41959_first_zero_4pt_and_folding_escape.md#L137-L198) the available observations at bandwidth $L$ are
$$
 Y_k=\int \operatorname{sinc}^4(t/8)e^{-ikt/4}\,d\nu(t)
   =Y_k^{\rm raw}-2,\quad 0\le k<n=4L-1,
$$
and the same smoothed count $\bar N$ at bandwidth $23.5$ throughout. The transform for $Y_k$ is the convolution of four uniforms on $[-1/8,1/8]$ shifted by $k/4$. Its support fits exactly. The gamma computation uses truncated powers at the knots and geometric tails as in R14. The count uses the continuous gamma phase from zero, including the absolute correction bound in R14 (7).

Put $b_*=47/4$ and $U(t)=\int_{-\infty}^t3b_*\operatorname{sinc}^4(b_*v/2)/(4\pi)\,dv$. Then
$$
 N_{\le}(x)=\bar N+\int(U(t)-[t>x])\,d\nu(t),\qquad
 N_{<}(x)=\bar N+\int(U(t)-[t\ge x])\,d\nu(t).                 \tag{4}
$$
Both are integers. Before subtraction they count from height zero to $\gamma+x$ with half the even central multiplicity and the specified endpoint convention. Removing the two atoms changes each count by an integer since $2U(0)=1$. More directly, (4) follows by integrating the smoothed zero density from zero and using reflection at height zero. The integrands have absolutely summable tails. Label consecutive jumps $t_j$ by their ending integer, repeating a point according to multiplicity. Then $N_{\le}(A)<j$ and $N_{<}(B)>j-1$ certify $A<t_j<B$.

**Initial endpoints.** For $h(t)=\operatorname{sinc}^4(t/8)\Re\sum_{k<n} w_k e^{-ikt/4}$ the exact available cost is $H=\Re\sum w_kY_k$. For an upper count take $c=-1$ and bound $h+cU$ on the left, $h+c(U-1)$ on the right, from below by zero after paying the corrections below. For a lower count take $c=1$. The two adjacent closed cells check both one-sided limits at the cut. With correction budget $F$ the two tests require respectively
$$
 j-\bar N>H+F,\qquad \bar N-(j-1)>H+F.
$$
The proposal interpolates values and slopes at circle quadrature nodes and one value at the jump. Only the rounded rational coefficients and the inequalities enter the proof.

**Coupled updates.** Track labels $M,\ldots,J$, with possibly overlapping brackets. All earlier atoms lie left of the first upper endpoint and all later ones right of the last lower endpoint. Assign weight $U$ to every atom through label $J$, and $U-1$ afterwards. The sum equals $J-\bar N$ by (4), also when the cut splits a multiple point. For $s=\pm1$ bound $s t_i$ as follows. On the two untracked tails enforce nonnegativity of $h+cU$ and $h+c(U-1)$ with arbitrary real $c$, charging the same kinds of corrections. On the tracked boxes compute a lower bound $D_*$ for
$$
 \sum_{j=M}^J\big(h(t_j)+cU(t_j)-s[j=i]t_j\big).
$$
Use cell minima and a prefix-minimum recursion over **nondecreasing** cell indices. Indeed extending a path to a given cell costs that cell's minimum plus the cheapest path ending no farther right. Sharing a cell is allowed. Thus
$$
 s t_i\le H+c(J-\bar N)+F-D_* .                               \tag{5}
$$
The update rounds strictly outwards to a cell boundary. Equal endpoints already contradict an open bracket. Initializing extra labels never replaces a previous bound. The stored rational proposals came from linear programming. The verifier needs no solver verdict.

### 1.6 All real ordinates in the certificate [theorem | unchecked | finite_test]

**Local errors.** With $a=4\pi$, $\delta=2a/32768$, use cells about $j\delta$ with boundary $d_j=(j+1/2)\delta$. The [ball DFT and integer recursion](../checks/astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit_check.py#L793-L942) evaluate samples of $h+cU$, scaled by $2^{37}$, to within two last units. The linear term in (5) costs two more. The quadratic interpolant through three consecutive samples $z_-,z_0,z_+$ is
$$
 z_0+(z_+-z_-)v/2+(z_++z_--2z_0)v^2/2,\qquad |v|\le1/2 .
$$
Check the cheaper endpoint or the vertex when the second difference exceeds the absolute first difference. Use integer floors, with squared first difference below $2^{62}$ in the vertex case. The interpolation error is at most
$$
 \frac{\delta^3}{16}\left(26^3\sum |w_k|+|c|(2b_*)^2\frac{3b_*}{4\pi}\right)
$$
by the Fourier support of $h$ and $U'$, and $|v(v^2-1)|/6\le1/16$. Add eight last units for sample errors, since the sum of absolute interpolation weights is at most $5/4$. The checked integer ranges keep the prefix sums and sentinel inside signed 64 bits.

**Shortfalls in the main period.** Group at most 160 cells around integer midpoint $m$. Price the worst positive deficit on the required parts of each block by adding that deficit times
$$
 \operatorname{sinc}^4(t/8)
 \left|\frac1n\sum_{k=0}^{n-1}e^{-ik(t-m\delta)/4}\right|^2
 \bigg/ \left(\operatorname{sinc}^4(t_{\max}/8)
 \operatorname{sinc}^2(81\delta n/8)\right).
$$
Here $t_{\max}$ bounds the absolute arguments in the block. This is globally nonnegative and at least one on the block by the geometric sum, $|t-m\delta|\le81\delta$, and monotonicity of sinc on the ranges used. Its cost uses the triangular Fourier coefficients on **index $-m$** of the DFT of the residual moments. The added terms can be dropped from the lower bound on the tracked boxes.

**Translates.** Let $h_+$ include these corrections, $T<3$ bound the absolute tail cutoffs, and $k_*=4|c|/(\pi b_*^3)$. Outside the primary period the excess of $U$ over the appropriate step in absolute value is at most $4/(\pi b_*^3|t|^3)$ by integration. For $u=t+2a l$, $|t|\le a$ and $l\ne0$, one has $u^4 h_+(u)=t^4 h_+(t)$. For $|t|\ge T$ bound the negative part of $t^4h_+(t)$ by $ak_*$. Inside use $B\le T^4\sum|w_k|$ or the tighter bound from uncorrected samples of $-h$ plus $13\delta\sum|w_k|$, multiplied by the fourth power of the cell's maximal absolute argument. This inner case only occurs at $|u|\ge2a-T$.

For $v=a$ or $2a-T$, on each translated ray $\sum_\nu(25+(t\mp v)^2)^{-1}<10$. The full measure dominates the residual. Use the real completed log derivative at $5.5+i(\gamma\pm v)$ divided by 5. Prime powers cost at most $6\sum_{m\ge2}\log(m)/m^5<6$ before division. The imaginary gamma argument is bounded by $(89+8\pi)/2<58$. Its real digamma part at real argument 2.75 is at most $H_{58}+58^2/(2\cdot57^2)+1.75\pi^2/6$ by the series at real part 1 and the trigamma bound along the horizontal interval. Including conductor and $-\log\pi$ gives less than 9.60 after division. Hence with $Z(v)=20(25/v^4+1/(16v^2))$ the **total extra charge** used is
$$
 k_*\left[20\left(25/a^3+4/(27a)\right)+a Z(a)\right]+B Z(2a-T).
$$
Indeed the two extra terms maximize $(x-v)^2/x^3$ and $(x-v)^2/x^4$ on $x\ge v$. Thus (5) pays for every ordinate, including translates of the unknown gaps.

### 1.7 A microscopic pair and a pole residue [implication | unchecked | instance]

Use the [R14 columns and calibrated test](astra63_w20_r14_41959_first_zero_4pt_and_folding_escape.md#L268-L324). In this subsection $b$ denotes the second doublet, $G$ the entire spin ten and $V=G b$ the corresponding entire twelve in multiplicative notation. Assume the R14 line, parity, gap and mass inputs. At $x=.01$ the single-atom response is
$$
 R(t)=\frac4{(1+(100t)^2)(4+(100t)^2)},\qquad
 A_V=\sum_V R-\sum_G R.
$$
On the branch **$A_V\ge.99$ and $\operatorname{ord}_{1/2}b=-1$**, the R14 starting conclusions are $(u,v)=(2,0)$, a unique simple positive $V$ ordinate $0<y<.00105$ through .052, and a central unit of $G$ with first positive pair in $(.101,.203)$. Then
$$
 \boxed{y<.00088,\qquad
   2.94 y^2 < \operatorname{Res}_{s=1/2} L(s,b)
      <37.8y^2 < .0000293.}                                     \tag{6}
$$
The residue is for the uncompleted doublet.

**Gap price.** The [ball calculation](../checks/astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit_check.py#L687-L762) uses the authenticated spin input through $e^{18}$, 3,878,366 prime powers and the conjugate golden ratio for $b$. For a real symmetric vector at bandwidth 18 write $a$ for its $V$ squared-value cost normalized to amplitude one at zero and $c$ for the correspondingly normalized coefficient one-norm. The centred Fourier support of its amplitude is in $[-9,9]$. Use the rounded solution of the matrix equation with two central atoms subtracted and right side the real evaluation vector at .054, symmetrized. For an amplitude lower bound $m$ on $[0,.054]$, evaluate at 4,096 midpoints and subtract $9c\cdot .054/8192$. At the tiny pair the cosine inequality gives $1-c(9\cdot.00105)^2/2$ as a lower bound. The resulting excess
$$
 2\big(m^2+(1-c(9\cdot.00105)^2/2)^2\big)-a>.000522
$$
excludes a second pair through .054. Both lower bounds are positive. The remaining $\operatorname{sinc}^2(9t)$ budget is below $3.882-2\operatorname{sinc}^2(9\cdot.00105)<1.883$. Price $R/\operatorname{sinc}^2(9t)$ on $[.054,.26]$ by the left numerator over the right denominator on each interval of length .0001. For the rest use the Poisson mass bound 50 at distance 1.5. The verified excess is
$$
 1.99+2R(.203)-1.883\max\mathrm{price}
 -\frac{4\cdot10^{-8}(2.25+.26^2)50}{1.5\cdot.26^4}-2R(.00088)>.000418 .
$$
This proves the first assertion since $R$ decreases on the positive ray.

**Residue price.** Put $F_Y(x)=\Lambda_Y(1/2+x)$ for the completed columns. Sum $\ell(t)=\tfrac12\log(1+t^{-2})$ over both signs of the remaining ordinates, removing the central $G$ unit and the tiny $V$ pair. Denote the sums by $I_G,I_V$. The order-one Hadamard products pair opposite ordinates. Parity kills the linear exponential after removing the central order. Thus $F_G(1)=F_G'(0)e^{I_G}$ and $F_V(1)=F_V(0)(1+y^{-2})e^{I_V}$. Consequently
$$
 \operatorname{Res}_{1/2} L(s,b)
 =\frac{y^2}{1+y^2}\exp(L_0+I_G-I_V),\qquad
 L_0=\log L(3/2,b)+\log(41959/\pi)
      +2\log\frac{\Gamma(5/4)}{\Gamma(3/4)}.
$$
The conductor ratio is $41959^2$ and both gamma shifts are one. The Euler factors at $3/2$ are positive. The raw log sum through $\lfloor e^{18}\rfloor$ with tail at most $4/\sqrt{\lfloor e^{18}\rfloor}$ by absolute summation gives $9.369<L_0<9.373$.

To price the remaining logarithms use the measured functions
$$
 F_x^*(t)=\frac{x^2(1-s_x\cos(18t))}{x^2+t^2},\qquad
 s_x=\operatorname{sech}(18x),\quad
 20x\in\{2,3,4,5,6,7,8,10,12,14,16,18,20\}.
$$
Their Fourier transforms and archimedean tail are [R14 §2.3](astra63_w20_r14_41959_first_zero_4pt_and_folding_escape.md#L292-L307). For each sign $\sigma$ the array `EV` divided by $10^7$ gives coefficients $c_x$ such that
$$
 \sigma(1+t^2)\big(\ell(t)-\sum c_x F_x^*(t)\big)\le e,\qquad e<.0001,
$$
on the remaining support. Here are the exact error tests. On $[h,.54]$ with $h=.101$ or $.052$, bound the second derivative by
$$
 7+h^{-2}+\sum |c_x|(2(1+s_x)/x^2+36s_x/x+324s_x).
$$
Indeed $((1+t^2)\ell)''=2\ell-2/(1+t^2)+1/t^2$, and the rational multiplier $x^2(1+t^2)/(x^2+t^2)$ and its first two derivatives cost $1,1/x,2/x^2$. Beyond .54 let $u=(1+t^2)^{-1}$, $d=(1+.54^2)^{-1}$. Test both endpoint choices $z=\pm1$ for the cosine against $-\log(1-u)/(2u)$ and $x^2(1-zs_x)/(1-(1-x^2)u)$. The common second derivative bound is
$$
 \big(1/3+\sum 2|c_x|(1+s_x)x^2\big)/(1-d)^3,
$$
by the integral representation $\tfrac12\int_0^1(1-ru)^{-1}dr$ of the log function. Both intervals use 8,192 chords and the second derivative bound times mesh squared over eight. Charge $e$ times the full measured $F^*_1$ sum divided by $1-s_1$. Remove the known atoms with $0\le y^2\le.00088^2$ and $1-(18\cdot.00088)^2/2\le\cos(18y)\le1$. This yields
$$
 19.4751<I_G<20.1754,\qquad 25.9168<I_V<27.7652.
$$
Using the unrounded balls gives (6). This supplies a quantitative residue target even with arbitrarily small pair spacing.

### 1.8 Finite replay [theorem | unchecked | finite_test]

From the root use Python with assertions enabled, python-flint 0.9.0, NumPy 2.5.5, SciPy 1.18.1 and a C++17 compiler on a little-endian platform with 64-bit long and 128-bit integer support.

~~~sh
python3 -B attacks/checks/astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit_check.py \
  --selftest --checkpoint "$NEW_DIR" --ledger "$LEDGER"
~~~

Start with a fresh directory. For an interrupted run use the same directory with `--resume`. The packed spin ledger is a two-column signed 64-bit array with 4,998,469 good primes and the bad prime. Alternatively use `--base "$PRIME_CSV" --shards "$TRACE_DIR"` for the [base and 43 shards](../checks/astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre_check.py#L38-L65). [Pinned hashes and continuity checks](../checks/astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit_check.py#L315-L396) cover the packed bytes, the spin table and six ordinary tables. The ordinary-six work uses no oriented ledger. The worker reused authenticated R14 segments through 24.5, extended them through 25.5 and replayed with the packed ledger. The verifier can generate all ordinary segments from scratch. Prior clearances, the subgroup classification and analytic lemmas are cited dependencies. The checker replays the six new cases, the two four-point rows, the rank computations, finite C2 tests and the new spin inequalities.

**333/333 planted controls rejected, exit 0.** There were 16 changed four-point weights, 11 omitted danger signatures, 13 digit precision overclaims, nine forced triplet signs, four included bad cyclotomic factors, 12 collapsed lower digits, 17 false endpoint margins, two unjustified spin estimates, 25 nonsimplicity tests and 224 one-unit shifts in strict count tests. A failed stronger certificate only rejects that inference. These checks do not certify the analytic premises or the paper proofs. For the two document hashes, zero both document slots simultaneously and keep the literal verifier hash.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**List A.** The two uses of external input below are logically separate. The first supplies line support. The second supplies primes for an implication with a seed **off** the line. Combining both premises on an actual Artin seed would make that implication vacuous.

### 2.1 Import interfaces and exact remaining obligation [implication | unchecked | universal]

Under *Rule 9* *(private archive)* I used the following statements as `[trusted_external_import]`. The check here compares interfaces, quantifiers and provenance. It does not inspect upstream proof internals.

* `[trusted_external_import | openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1 | OAI.NumberTheory.ERH.extended_riemann_hypothesis]`. *384.01* *(pinned Tier-1 external import)* quantifies over every continuation analytic away from 1 agreeing with the field zeta on the initial half-plane. The open strip is explicit. At 1 use the nonzero residue of the pole-cleared zeta, and on the rest of the one-line use classical nonvanishing.
* `[trusted_external_import | openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1 | OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction]`. The *Heilbronn interface* *(pinned Tier-1 external import)* for finite-dimensional representations gives a meromorphic function with the all-choice Euler formula. Take the omitted set empty. *RegularOffCriticalLine* *(pinned Tier-1 external import)* gives both analyticity and nonvanishing in the open strip away from the line. Apply §1.1 to pass from denominators at norm powers to the target's polynomial choices. For a quotient, one may equivalently use just the first import on its field factors. The two frozen interface files match *the manifest* *(pinned Tier-1 external import)*, SHA-256 respectively `871202bd1c397cdce9d8c8a1621c0d3e3414fc2abf8db4759e1e708ee209ef3d` and `a7c8beb0386687afb40244e7c6549b3a4fe1120a541c5e38199e9ece270f4ee8`.
* `[trusted_external_import | openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1 | 011.02 Theorem 1.1]` in [the pinned predecessor paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/paper.pdf), pp. 2–3. The paper is a separate upstream pin from the frozen Lean interfaces. I checked the staged copy against blob `c46ae43eabf76a9c1cc53655414567ba4e5b60ae`, SHA-256 `4b54d35506a1928022ac21e6d270d30f6533423ddc5990975270a1e39a87bce7`. The input is the law of ordinary prime predecessors, with multiplicity. It is used only in §2.3.

The frozen Google pins `google-deepmind/formal-papers@6fbdced1be1cb1154052f19f5ca64052e32dc819` and `google-research/symmetric-q-stability-lean@d891d0d792fccc54fb9d4cd7a61ac6756678141d` retain `[trusted_external_import]` status. No further theorem from either is needed for these implications. The challenge declarations serve to specify the trusted statements. There is no new kernel check here.

**Effect of the Guo audit.** The [promoted disk](astra63_w20_guo_3b65a17_no_siegel_zero_hostile_audit.md#L249-L264) uses $W=\max(1,\log|\Delta_{\rm normal}|)$ for the normal closure over $\mathbb Q$. Every genuine character under consideration has no trivial summand, so the disk $|1-s|\le1/(501W)$ is regular and zero-free, including its centre. This is a separate unconditional statement, available also for the subgroup and induced families. The lower bound $L(1,\chi_{-q})>1/(1000\log q)$ concerns quadratic characters. The ordinary $A_5$ group has trivial abelianization. The disk misses the whole critical line even at $W=1$, so neither result determines the missing sign.

**What a future proof must supply.** Under 384.01 prove $\limsup A_n<1$ in (2). For the full Artin statement this is required for every nontrivial irreducible and every finite Galois extension of number fields. For the Dedekind statement it is needed only for the two families in §1.1. For the ordinary $A_5$ subclass, the local tests of §1.2 are exact at all multiplicities. In particular a single scalar condition $2D+3B+4C\ge9m$ suffices and is necessary for join–meet by (1). For all nested and join–meet quotients together require just $b\ge m$ at every base zero. The triplets require the oriented comparisons at all points, including away from base zeros. These are equivalent obligations. No general bound for (2), divisor inclusion for the quintic or oriented comparison follows from this work.

### 2.2 All 25 initial indices [implication | unchecked | instance]

Use the 384.01 line support for $P$, which follows from the zeta quotient and entireness. Order the positive Riemann ordinates starting at one. The [prior 19 clearances](astra63_w20_r14_41959_first_zero_4pt_and_folding_escape.md#L227-L267) are inherited. Acb isolates the first 25 base zeros and the derivative balls exclude zero. For completeness of the height window we also use the exhausted count of [Platt–Trudgian, Theorem 1 and §2](https://arxiv.org/pdf/2004.09765). The six new contradictions from (4)–(5) are below. Entries $l,u$ mean strict bounds $d_l<t_j<d_u$, hence each row is impossible.

|Base index|Final $L$|Last label $j$|$l$|$u$|Initial endpoint checks|Updates|Initial slack exceeds|
|---:|---:|---:|---:|---:|---:|---:|---:|
|10|25|391|667|651|24|12|.01725|
|11|25|418|384|367|28|25|.00766|
|12|25|446|−232|−239|32|4|.00829|
|14|25|487|183|183|20|13|.01566|
|23|25|703|−56|−58|32|15|.01016|
|25|25.5|739|−532|−534|88|242|.00818|

**What closed 25.** The first 155 updates at $L=25.25$ tracked 15 and then 25 consecutive labels. Through update 194, now at $25.5$, the forced nearest residual jumps had labels 741 and 742 with boundaries $(-135,-133)$ and $(165,170)$. That excludes an additional atom at zero but leaves a double possible. Increasing the resolution alone did not close it. Extending the labels to **720 through 763** and retesting all new endpoints permitted 48 more updates. Label 739 would have to exceed $d_{-532}=-.40765539\ldots$ and be below $d_{-534}=-.40918937\ldots$. All coordinates of the proposals, including the final two bounds, are in the verifier. No isolated choice of a residual spectrum is assumed.

Thus $p=\operatorname{ord}P\le1$ on the first 25 base zeros and their reflections. At $m=1$ a negative $R$ requires $z=-1$, then $p\ge1$, $w=0$ and the oriented rows give $x,y\ge1$, a contradiction. Therefore $3Q_2+4Q_3\ge0$ at all 50 points. Away from base zeros $m+z\ge0$ suffices. This proves **all 3,481 ordered join–meet quotients** in this field regular for $|\Im s|<\gamma_{26}=92.4918992705\ldots$, including $\gamma_{25}=88.8091112076\ldots$. The weighted sum of $(-R)_+/(1+t^2)$ over distinct strip points for one degree-37 quotient is below **.025740**, or **.025602** including the separate [index 64 clearance](astra63_w20_r13_deg37_a5_and_scale_deriv_artin.md#L94-L129), by subtracting $4/(1+\gamma_i^2)$ per cleared positive index in R13 (3).

The conclusion concerns the weighted four-point sign and the join–meet quotients. The packet $(1,1,0,-1,1)$ has $p=1$ and $R=0$ with a negative four. Thus the nested target has a different gate even here. In the binary extension the line premise gives the starting positivity for §1.7. **The actual value of $A_V(.01)$ and the central signs are unknown.** Excluding the compensated branch by (6) requires, for example, a spacing floor $.00088$ or a polar residue floor $.0000293$, together with the high-response measurement. A mere upper bound on the residue does not prove removable singularity.

### 2.3 C1 and C2 against the folding bound [implication | independent_audit | class]

**Verdicts for [Batch C](astra63_w20_intake5_batch_c_p1_analysis_and_sums.md#L33-L168), revision `d7d189b`.** The arithmetic replay of its [checker](../checks/astra63_w20_intake5_batch_c_p1_analysis_and_sums_check.py), SHA-256 `816068682a50f02eee95e6eda764a21555d9767376108d5612c40689619f0398`, passed all 78 arithmetic controls. This separate run omits two external source-table controls. The Round 15 checker independently tests the finite C2 data.

|Claim|Verdict|Decisive issue|
|---|---|---|
|C1, determinant and fixed-character density as a source of escape|QUALIFIED|The $1/160$ real-zero calculation works at its stated interpolation inputs. It concerns a different family. Fixed-character density also permits exceptional points and thresholds varying with the character.|
|C1, at least three distinct quartets on the spin-ten order-five branch|VERIFIED for the stated observations|The certificate counts negative directions after subtracting a quartet. Its premise is already excluded by the line and parity test under 384.01.|
|C2, prime-square correction and calibrated probe|VERIFIED for the normalization, QUALIFIED for sign transfer|One needs negative mass on the line. Fixed affine correlations lack the required moving normalization.|
|C2, degree ten above $4/5$|VERIFIED as an implication|011.02 gives exactly the ordinary-prime population R10 needs. This improves the range under the trusted premise. The endpoint is open.|
|C2, selectable levels and 31 twists|VERIFIED in their separate scopes|Positive harmonic mass of levels does not privilege a given level. Section 1.4 strengthens the finite support count to 45 under (3).|

**C1 checks.** In the determinant calculation the large-conductor contradiction at $\delta=(1-\beta)\log q\le1/160$ compares $.48\cdot26/e$ with $1/2+1/\log q+676/186$ for $q\ge1000$. Even $e<11/4$ and $\log q>6.9$ suffice. For the small range $1.01\cdot32\cdot(65/14)/160<.96$ as required. Neither a one-dimensional real character at a real zero nor the fixed-character asymptotic gives a sparse-support bound for complex twists of a degree-ten denominator at a fixed possibly nonreal seed.

For the [moving quartet argument](astra63_w20_intake5_batch_c_p1_analysis_and_sums.md#L53-L89), write $\widehat H$ for the upper perturbation with inertia $(19,1)$, $X=[u,w]$, $J=\operatorname{diag}(1,-1)$. A quartet of multiplicity $m$ contributes $mXJX^t$. The test $X^t\widehat H^{-1}X-J/m\succ0$ gives three negative directions in the bordered matrix by pivoting on $\widehat H$, hence two remaining after pivoting on $J/m$. The true remainder is no larger. Each further distinct quartet can pay for at most one negative direction, and axial terms are positive semidefinite. The replay gave 6,555 leaves, 7,398 corner/mode evaluations and 3,288 boundary segments. The priced second-quartet case matters because the uniform unpriced subtraction need not pass. There is no support exponent or energy ceiling for primitive twists in these inertias.

**C2 sign and magnitude.** For the ordinary four the Frobenius–Schur indicator is 1. With $h=\log2$ the square term in the unnormalized log-derivative window has size $\tfrac12\int_{-h}^h2\sinh((h-|v|)/2)\,dv=3\sqrt2-4$. With the minus on the log-prime sum this gives $Z_j-Z_j^{(1)}=-(3\sqrt2-4)K_0(\pi j)$ up to the source's summable error, $K_0(u)=\operatorname{sinc}^2(u/2)/2$. All odd harmonics contribute. On-line growth by itself leaves the negative part of the count undetermined. For the one-bounded shifted probes, $n\mapsto n/(n+1)$ is injective on admissible residue classes modulo a prime. With the divisor bound, orthogonality and Cauchy on each class give $(q-1)\lceil Y/q\rceil Y^{-1+o(1)}$ for the sum of squared magnitudes over characters on a fixed polynomial-length block $Y\ge q\asymp X$. Even the squared number of polylogarithmically many phases costs $X^{o(1)}$. This cannot approximate unit values at $X^{1+a-o(1)}$ sightings across the prime moduli. Changing back to unscaled coefficients loses the bounded hypothesis.

**The actual escape transfer.** On this track assume [R10 §§1.4–1.5](astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate.md#L74-L164), also for the conjugate. In detail one needs the seed pole, Euler sum with finite polynomial alphabet, both row periods and reciprocal comparisons from regularity of the fixed rational leading brackets under failure. At each fixed chart a moving nonprincipal frequency must imply a twisted zero at the seed in a finite list of entire factors, with bounded relabelling. For degree $m'\le m$ take conductor $Dq^{m'}$ for fixed $D$, standard finite-order completed functional equation, bounded archimedean types with nonnegative real shifts, unit root number in modulus and coefficient bounds $O_\epsilon(n^\epsilon)$ for the bases, reciprocal and reflected dual. Twisting multiplies by the character outside fixed absorbed local changes. These hypotheses concern the analytic object. They are independent of the predecessor law.

For $1/2<a<b<1$ the one-point intensity of PD(1) is $du/u$ and at most one fragment exceeds $1/2$. By 011.02, continuity of the boundaries, $\log(q-1)/\log X=1+o(1)$ on the dyad, and subtraction at $X/2$,
$$
 \#\{X/2<q\le X:q\text{ prime},\ X^a<P^+(q-1)\le X^b\}
 \sim \log(b/a)\frac{X}{2\log X}.                              \tag{7}
$$
For the change of normalization one can sandwich by fixed slightly expanded and contracted intervals before taking limits. The R10 samples select one most frequent unit class modulo the fixed $N$ in each block. Their fixed helper list is chosen by CRT after this selection. A missing unit cell at every helper would force the remaining population density below the product of the fractions $1-1/(\ell-1)$ plus the small removed cells, contradicting the chosen lower density. After the sparse deletions these same finitely many lower densities persist. Thus (7) suffices **without** prescribed progressions, splitting independence or control uniform in varying $N$.

There is a simple general-degree version. Put $d=1-\beta$ and take
$$
 \beta>\max(1/2,1-2/m),\qquad
 \max(2/3,2d,md-1)<a<b<1 .
$$
Use the powering parameter $B=1$. A dyadic piece of logarithmic length exponent $t$ is raised to $\lceil1/t\rceil$, giving $1\le v=t\lceil1/t\rceil\le\max(2,m/2)+o(1)$ in the R10 bound. The strict gap
$$
 \max\{2-(1-2d)v,\,2dv\}\le\max(1+2d,4d,md)+o(1)<1+a
$$
survives taking the reciprocal cutoff sufficiently short after fixing $a$. This supplies the required $O(X^{1+\theta_0})$ support with $\theta_0<a$. The earlier interpolation, unramified descent and integer closure now contradict failed escape. In the notation $X_\lambda=1+|\Im\lambda|$,
$J_\lambda=\sum_{k\ge1}\max(4,\log X_\lambda)^{k-1}|[L]_{\lambda,-k}|$ over distinct poles, the conclusion for each end separately and each $\nu>0$ is
$$
 \limsup_{R\to\infty} R^{1-2\beta+\nu}
 \sum_{R\le\pm\Im\lambda<2R} J_\lambda^2=\infty,\qquad
 \limsup_{\pm\Im\lambda\to\infty} X_\lambda^{1-\beta+\nu} J_\lambda=\infty .
$$
At $m=10$ this replaces $.832297510585634\ldots$ by the **strict** $4/5$ under the new prime input. At equality $md=2>1+a$ for every allowed $a$. Even $a$ tending to one loses the fixed margin. This is a limitation of this count, with no implication of a pole at or below the endpoint.

**Selectable levels.** For $0<c<d'<1-b$ also count prime $s\in(X^c,X^{d'}]$ with $2s\mid q-1$. The PD ordered-pair density is $1/(uv)$ on $u+v<1$. For example, conditioning on the first uniform stick gives direct terms $1/u+1/v$ and the rescaled residual integral $(1-u-v)/(uv)$. The finite-coordinate law suffices since there are at most $1/c+O(1)$ relevant fragments. Repeats cost $O(X^{1-c})$ by summing multiples of $s^2$. This multiplies (7) by $\log(d'/c)$ for the pair count. Mertens bounds the contribution below $\log(b/a)X/(4(s-1)\log X)$ by half the asymptotic total. Brun–Titchmarsh on the rest gives lower limiting harmonic mass at least $(1-d')\log(b/a)\log(d'/c)/8$ with weights $1/(s-1)$. Independent enumeration at $X=2^{16}$ with exponents $(11/20,7/10,1/8,1/4)$ gave $187,100,72,52$ for $s=5,7,11,13$. Such a level can be selected after seeing the scale. A prescribed $16\cdot41959^2$ has no guarantee from this argument.

**Powerful levels.** Under the [R11 germ hypotheses](astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit.md#L15-L71), at a pole of order $l$ with leading coefficient $c_0$, (3) holds with
$$
 z_\chi=q^{2\rho-1}\tau_-(\bar\chi)[q^{2(s-\rho)}L(s,\chi)]_{\rho,-l}/n,\qquad
 C=c_0(1-a_p p^{\rho-1}+\Delta_p p^{2\rho-2}).
$$
Indeed for each of the three Euler terms $p^{k-i}\equiv p^{2-i}\bmod Nu$, $0\le i\le2$. Dual periodicity transports to the bottom and $u\equiv1\bmod p^2$ gives the same bottom row. The principal part is taken after the analytic scaling. The unit local roots give $|C|\ge|c_0|(1-p^{\beta-1})^2>0$. Because $|\tau_-|^2=q$, the left side of the energy estimate in §1.4 is $q^{4\beta-2}\sum_\chi^*|[q^{2(s-\rho)}L(s,\chi)]_{\rho,-l}|^2$. In particular each active coefficient needs an actual polar twist under these assumptions. This gives a finite lower bound at one conductor. It gives no upper bound and no positive power of the conductor. On [R14's specified sparse cubes](astra63_w20_r14_41959_first_zero_4pt_and_folding_escape.md#L66-L123) the sharp normalized exponent relation stays $\lambda+\theta\ge1$, by Cauchy at the empty row and the matching construction there. Equation (7) uses a different population and bypasses this comparison.

## 3. HUNCHES & UNEXPLORED BRIDGES

* **HUNCH [conjecture | unchecked | instance].** The high-response branch may be easier to attack through a lower bound for the first nonzero Laurent coefficient than through raw spacing. A pole residue at least $.0000293$ would contradict (6). Try a derivative estimate at the centre for the oriented twelve relative to the spin ten with the two nearest atoms factored out.
* **HUNCH [conjecture | unchecked | class].** On the prime side of (2), test just the four and the two oriented threes on three periodic subsequences. The cost of rounding to a chosen residue class tends to zero after multiplication by the bandwidth. An arithmetic upper estimate must retain the signed first-prime phases through that rounding. A bound for the degree-37 row alone would still be useful for join–meet.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

Proposed rows for [the active register](ACTIVE_ERRATA.md). No tracked file was changed.

|ID|Claim|Verdict and replacement|
|---|---|---|
|L2-R15-RANK|The pair $(D,r_5)$ at known base order always decides the degree-37 sign|REFUTED on the cone from $m=3$ by the collision in §1.2. Use both integer class residues with $4m\le3\cdot5^h$.|
|L2-R15-ORIENT|All subgroup zeta orders suffice for the signs of both threes|REFUTED on the cone. $(0,-1,1,0,1)$ and $(0,0,0,0,1)$ have identical rational permutation pairings and pass every monomial inequality. Only the first has a negative triplet. This makes no claim of an arithmetic realization.|
|L2-R15-LEVEL|011.02 fixes a moving conductor in advance or implies a support power at one powerful modulus|BARRIER. The mass argument allows choosing a level, and the finite bound in §1.4 gives no such power. The degree-ten comparison loses strictness at $4/5$.|
|L2-R15-MICRO|A large response at one positive scale excludes a compensated pole|BARRIER. The pair response tends to two as $y$ tends to zero. The conditional upper bound (6) leaves arbitrarily small residues open.|

**Development controls.** The first count implementation priced translated blocks using the wrong Fourier index. Reversing it and checking the DFT sign against direct evaluation preserved the five earlier contradictions. An exploratory extension at 25 had five outer count inequalities with inadequate slack. The delivered certificate widens those endpoints, checks all 88 again, and closes at label 739. A four-times finer mesh on 25 labels and two trial cuts at label 744 gave no proof. These exploratory runs furnish no measure-existence claim. In the cyclotomic calculation the even squarefree factor needs the quadratic term $\binom{\mu(d)}2-[2\mid d]\mu(d/2)$, with the last term used only at even indices. The final test uses this expansion.

## 5. DO-NOT-REDO & KILL CRITERIA

* If a count proposal omits translated periods, open endpoints or joint ordering, reject it before interpreting an empty cell. At index 25 the 44 labels supplied the decisive information.
* If a universal sign argument is invariant under the §4 orientation collision, restrict its conclusion to rational characters. If it also permits OA-24, it does not decide join–meet.
* If a selected-level argument requires an advance choice of progression, demand that distribution input separately. If the degree-ten upper exponent stays at two, the present sieve does not reach equality.
* If a central test allows $y\to0$ and has no lower bound on the residue, preserve the compensated branch. A proof of the actual high response is also necessary to use (6).
* **Gate accounting.** This lane adds zero archive closures. The repository's separate trusted-paper tally is unchanged. No change to the kernel tally or the strict no-import tally is claimed.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] On the seven-row A5 cone at known base order m, top order and rank at 5 decide the degree-37 sign through m=2. Top order and the two class residues modulo 5^h decide it through floor(3*5^h/4) for every h>=1. Both ranges are sharp. The aligned depth-4622 rows force at least 45 active primitive restrictions."
  open_assumptions: "[trusted_external_import] OpenAI 384.01 and HeckeArtin for line support, 011.02 with R10 separately for strict escape above 4/5. The universal prime bound, the central signs and the endpoint remain open."
  hunches: "Test a lower bound for the oriented pole residue after removing the closest pair."
  refuted: "Rank and top order alone deciding all repeated-base signs, and rational subgroup orders deciding both oriented triplets on the cone."
  do_not_redo: "Reject unpriced translated tails and transfers from selectable to prescribed levels."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — all 25 initial 41959 join–meet clearances on the trusted track and an exact moving prime test."
  audit_needed: "Review the 44-label certificate, residue bounds, digit threshold, prime drift and three-frequency separation."
  next_attack: "Test the strict limsup bound in (2) for the ordinary four with the square correction retained."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit.md 6060984beb5de31ef695f43ece288b846c7797717f54043c7f7e17ed934fdce3"
    verifier: "attacks/checks/astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit_check.py 489aad39dbca701cdf220e32c172490a3c93dffb66fe823f3b79e944339a4fa0"
    inbox: "wiki/inbox/20261213-044500_astra63-w20_r15-41959-universal-a5_e5b3.md aa00efe114eab21769f9e9e9aa518bc2fff65bbc48f322576e61eae05bd3f1c0"
```
