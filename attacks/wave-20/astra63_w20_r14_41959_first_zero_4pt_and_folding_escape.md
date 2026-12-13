# The first nine base zeros at 41959, a rank test at 5 and the cost of primitive folding

Wave 20 · Lane 2 · Round 14 · 13 December 2026 · **Gate C: 0/6** · [Verifier](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py) · [Errata](ACTIVE_ERRATA.md)

**Assuming Dedekind ERH, all 3,481 ordered join–meet quotients for the 41959 quintic splitting field are regular through the ninth positive Riemann zero and its reflection.** The calculation clears 19 of the first 25 positive indices and their reflections. The first ordinary-six multiplicity is at most one by two different tests. At indices 4 and 6 the decisive observation is that a residual count must be an integer.

**A fixed shift of 45 fails.** At a simple base zero it gives full rank even on the dangerous packets. Reduction at 5 gives an exact alternative. The degree-37 order is negative precisely when the reduced rank is 9 and the top zeta order is 3 or 6.

**The central signs remain open.** In the second orientation the entire twelve has central order at most two under ERH. A pole imitating a high calibrated response there would require a unique pair below .00105. The actual scale measurements stop short of that resolution.

**The folding inequalities and fixed Green charges still allow the sharp exponent boundary** $\lambda+\theta=1$ for normalized energy and support. This is a result about the specified constraints. The escape threshold remains $.832297510585634\ldots$.

## 1. LOAD-BEARING PROVED

**List B.** PROVED-FULL refers to paper proofs and EXACT-COMPUTED to finite integer and ball certificates. New work awaits independent review. The deductions that use positivity of arithmetic line spectra are in §2.

### 1.1 The exact four-point test [equivalence | independent_audit | class]

Use the [seven Hecke inequalities and pair enumeration](astra63_w20_r12_online_artin_erh_and_green_tube.md#L13-L48) for an $A_5$ extension. At a point in the open strip write the virtual character as $\Theta=(m,x,y,z,w)$ on $(1,3,3',4,5)$. The orders satisfy
$$
 p=x+y,\qquad m,\ m+z,\ p,\ p+z,\ w,\ x+z+w,\ y+z+w\ \ge0.
$$
The letter $p$ here denotes the order of the **ordinary** six $P=3+3'$. It is distinct from the binary spin six $H$. For the last 30 ordered pairs the quotient has order $R=p+4z+3w$. The other exceptional orders are $(R+2(p+z))/3$ and $R+p$. In particular $R\ge0$ suffices for all 240 and hence all 3,481. At $m=1$, negativity requires $z=-1$. Then $p\ge1$, so negativity forces $w=0$, $x,y\ge1$, $p=2$ or $3$. Conversely these conditions suffice.

We reconstructed both [Intake 2 forms](astra63_w20_intake2_oai_backcatalog_f3_f15_f16_f20_f182_f153.md#L207-L225) from the permutations. On the lists $(12345,13254,24531,25413)$ and $(12345,12453,23514,24531)$ in one-line notation use $K_{ij}=\Theta(g_i^{-1}g_j)$ and $Q=(a^tKa+b^tKb)/8$ with $a=(7,5,-7,-5), b=(5,7,-7,-5)$. In class coordinates $(D,B,C,A,A')$ of orders $1,2,3,5,5$ the two rows are $(37,35,0,-36,-36)$ and $(37,0,35,-36,-36)$. Thus
$$
 Q_2=40p+220z+220w,\quad Q_3=75p+255z+150w,\qquad 3Q_2+4Q_3=420R. \tag{1}
$$
The [exact replay](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L467-L508) also checks 4,910 finite cone points. On OA-24 the two values are $-140,-105$, and on $(3,2,2,-2,1)$ both are $-60$. At $(1,1,0,-1,1)$ they are $40,-30$ and $R=0$. Hence our arithmetic clearance below certifies the **weighted sign**. Separate positivity of both forms would cost more.

### 1.2 What a marked identity actually tests [theorem | unchecked | class]

Use the same kernel on all 60 elements, with one fixed enumeration of the two axes. By the central idempotent formula the eigenvalues with multiplicities are
$$
 60m\ (1),\quad 20x\ (9),\quad 20y\ (9),\quad 15z\ (16),\quad 12w\ (25).
$$
For any real $c>0$,
$$
 \operatorname{rank}_{\mathbb C}(K_\Theta+cI)\ge45
 \quad\Longleftrightarrow\quad 15z\ne-c. \tag{2}
$$
Indeed $m,w$ cannot lose a block and $p\ge0$ permits at most one triplet loss. The four alone costs 16 dimensions. At $m=1$ the shift 45 always has rank 60, including on OA-24. The shift 15 tests exactly $z\ge0$, a sufficient condition for $R\ge0$. For fixed $m$ the shifts $15,30,\ldots,15m$ together suffice. **Every one is necessary for this family of lower-rank tests alone** on the whole cone. The packet $(m,t,t,-t,0)$ has $R=-2t$ for $1\le t\le m$ and passes every other positive shift. This also rules out any finite fixed set for unbounded $m$.

**Reconstruction of the proposed comparison [counterexample | independent_audit | finite_test].** The comparison specified invariants and left the vectors unspecified. A concrete realization is $(5,3,3,\pm3,1)$. Both pass the seven inequalities. The minus and plus rows have $R=-3,21$, class values $(16,0,1,11,11)$ and $(40,0,7,5,5)$, equal matrix squares, and ranks $44,60$ after adding $45I$. The reported small-minor property follows at once. For a three-by-three restriction on distinct elements with diagonal $d$ and off-diagonals in $[0,t]$, the determinant is separately concave in each off-diagonal. Its corner values are positive for $d^2>2t^2$, here with $(d,t)=(16,11),(40,7)$. No search over triples is needed. The [integer Smith calculation](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L806-L852) gives the same nonzero factors on both, with multiplicities
$$
 1^{[16]},12^{[19]},60^{[9]},540^{[6]},2700^{[9]},13500^{[1]}.
$$
Doubling both packets preserves equality of the singular spectra and Smith factors between them and now **both shifted ranks are 60**, yet the signs remain opposite.

**The two-error hypothesis [implication | independent_audit | class].** The [terminal determinant argument](astra63_w20_lane4_r9_adelic_a1_and_abc_tower3.md#L38-L46) also works in dimension 60 directly. Write $I=Z+G_0+L_0$ with $2^B Z$ integral, $G_0$ entrywise in $2^q\mathbb Z$, $|L_{0,ij}|\le2^{-q}$, $q\ge24$ and $B\ge0$ integers. Then $0<|\det(I-L_0)|\le(1+60\,2^{-q})^{60}<2$. At rank $r$ of $Z$, expansion by rows puts this determinant in $2^{q(60-r)-Br}\mathbb Z$. Thus $r\ge\lceil60q/(q+B)\rceil$, reaching 45 for $B<4q/11$. In that regime actually $B<q$, so the entry lattice forces $L_0=0$ and $Z=I-G_0$ has full rank by reduction at 2.

There is **no direct application** to the simple-zero marked kernel. If $x\ne y$ it has irrational entries. Otherwise for an integer shift it is integral, forcing $L_0=0$ even without a bound on $B$. Its constant-vector eigenvalue $60m+c$ would have to be $1\bmod 2^q$. For $c=15$ this fails modulo 4 for every $m$. For $c=45,m=1$ it fails already modulo 16. This applies to genuine packets as well. A changed matrix needs a proved rank comparison and its own two errors. An identity marking alone provides neither.

### 1.3 A sign test at the ramified prime over 5 [equivalence | unchecked | class]

Let $r_5$ be the rank after reducing the original kernel over $\mathbb Z[(1+\sqrt5)/2]$ at the prime over 5. Write $[a]$ for the indicator of $5\nmid a$. Then
$$
 r_5=[m+z]+9[p+z]+25[w]. \tag{3}
$$
Indeed the golden ratio reduces to 3. The two triplets reduce to the same row and the four reduces to the trivial row plus that triplet. For $a=m+z,b=p+z,c=w$ the four entries by element order are $a+3b,a-b+c,a-c,a+3b$. The [exhaustive proof](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L830-L846) uses all $5^3$ triples. Index rows and columns by even permutations and count positions where they agree. Map counts $5,1,2,0$ to those four entries, reduce modulo 5 and row-reduce. The rank is the weighted support in (3) in all 125 cases. This avoids semisimplicity in characteristic 5.

At **every simple base zero** put $D=\Theta(1)=1+3p+4z+5w$ (the top zeta order), $S=1+x^2+y^2+z^2+w^2=\|K_\Theta\|_F^2/3600$. Then
$$
 \boxed{R<0\ \Longleftrightarrow\ (r_5=9,\ D\in\{3,6\})
 \ \Longleftrightarrow\ (r_5=9,\ S\le7).} \tag{4}
$$
The three negative packets of §1.1 give $(9,3,4)$ or $(9,6,7)$ for $(r_5,D,S)$. Conversely rank 9 forces $z\equiv-1$, $w\equiv0\bmod5$. With $z\ge-1$, $w,p\ge0$, either size bound in (4) forces $z=-1,w=0$. The degree test now gives $p=2,3$, and the norm test gives $x,y\ge1$, $x^2+y^2\le5$. This proves both directions. In particular an actual height-local rank **different from 9** suffices. The test is exact on signed order data. Reducing a floating-point approximation to an analytic order matrix modulo 5 would not supply the datum.

### 1.4 Sharp support and energy on an aligned primitive cube [theorem | unchecked | class]

Fix an odd prime $p\equiv1\bmod N$, write $q=p^k$, $n=\varphi(q)$ and $h=n^2/q$ for the number of primitive characters. Use the [Round 11 normalization](astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit.md#L15-L71) at a seed $\rho$ with real part $\beta$, order $j$, leading coefficient $c_0$ and good denominator $P_p(X)=1-a_pX+\Delta_pX^2$. The **retained data** are
$$
 B(u)=\sum_{\chi}^{*}z_\chi\chi(u)=C=c_0P_p(p^{\rho-1})\ne0
 \quad(u=\textstyle\prod_{i\in I}U_i,\ I\subseteq[1,r]),
 \qquad z_\chi=\frac{q^{2\rho-1}\tau_-(\bar\chi)}n b_\chi .
$$
Here $b_\chi=[q^{2(s-\rho)}L(s,\chi)]_{\rho,-j}$. In the finite problem these entries are free complex numbers subject to these rows. Let $s_0$ be their support size, $E=\mathcal E/|C|^2=h\sum|z_\chi|^2/|C|^2$. Every primitive Gauss factor is nonzero with modulus $\sqrt q$. In particular the change of variables keeps its phase.

**Sharp boundary.** In every sufficiently large dyadic depth block there are aligned cubes with
$\log r\sim(\log 2)\log k/\log\log k$ on which the following hold.

* $Es_0/h\ge1$ and $E\ge2^r$. For every integer $m$ through the box length below,
$$
 E^m(s_0/h)^{m-1}\ge\left(4^m/\binom{2m}m\right)^r. \tag{5}
$$
* For each fixed $0\le\theta<1$ there exist exact data on that **same cube** with $s_0=q^{\theta+o(1)}$ and $Es_0/h=1+o(k^{-A})$ for every fixed $A>0$. At $\theta=1$ there are full-support data with $E=2^r=q^{o(1)}$. Thus the minimum energy exponent at support exponent $\theta$ is exactly $1-\theta$. These examples satisfy the folding bounds simultaneously.

**Long product boxes.** For depth parameter $K$ choose a prime $\ell$ between $(\log K)^2$ and twice that, and the largest consecutive primorial $M\le K/(\log K)^6$. For large $K$, $\ell$ exceeds the primes of $M$, also $p,N$. Choose a multiple $L$ of $\ell^2 M$ with $K\le k=2+L<2K$. Its step is $o(K)$. Use $U_d=\Phi_{\ell^2 d}(p)=\Phi_{\ell d}(p^\ell)$ for $d\mid M$. These are 1 modulo $p^2$. They are prime to $N$ since at $b\mid N$ prime, stripping the $b$-part of the index still leaves $\ell^2>b-1$ in the required order. Their product divides $p^L-1$ and has log at most $\ell^2 M\log p=o(k)$, by factoring $p^{\ell^2M}-1$. Thus every subset product satisfies $Nu\mid p^L-1$ and $u=q^{o(1)}$, as required for [Round 12 (5)](astra63_w20_r12_online_artin_erh_and_green_tube.md#L216-L231). The prime number theorem yields the stated size of $r=\tau(M)$.

Put $D_0=p^{\lfloor\ell/2\rfloor}$. Differences $|c_d|\le D_0+1$ give
$$
 \prod U_d^{c_d}=\prod_{e\mid\ell M}(1-p^{\ell e})^{b_e},\qquad
 b_e=\sum_{e\mid\ell d,\ d\mid M}\mu(\ell d/e)c_d.
$$
The rows $e=\ell d$ are triangular. For a nonzero difference take the least $e$ with $b_e\ne0$. Then $|b_e|\le r(D_0+1)<p^\ell$. By odd-prime lifting the valuation of the product minus one is $\ell e+v_p(b_e)<\ell(e+1)<k-1$. This works also for negative powers of the units. Hence boxes through $D_0+1$ inject modulo $q/p$. Primitive orthogonality now computes every Laurent mean in that coordinate range by its constant coefficient. Bessel gives the second bound, and Cauchy at the empty subset gives the first. For (5), sum the rows, apply Cauchy on the active set to $\prod_i(1+\chi(U_i))$, then Hölder. Its primitive mean of the $2m$-th power of the modulus is $\binom{2m}m^r$ by the constant term, exactly as in [Intake 2 §1.6](astra63_w20_intake2_oai_backcatalog_f3_f15_f16_f20_f182_f153.md#L195-L206).

**Matching construction.** Write $Z_i=\chi(U_i)$ and use the Fejér weight and standardized coordinates
$$
 W_\chi=\prod_i D_0^{-1}|1+Z_i+\cdots+Z_i^{D_0-1}|^2,\qquad
 \mu_0=1-1/D_0,\quad
 (v_\chi)_I=\prod_{i\in I}\frac{Z_i-\mu_0}{\sqrt{1-\mu_0^2}}.
$$
The uniform primitive mean of $W_\chi v_\chi v_\chi^*$ is exactly $I_{2^r}$. Indeed each weighted coordinate has mean $\mu_0$ before centering and second absolute moment one. The required product means factor by the box proof. Let $e=v(1,\ldots,1)$. Then $\|e\|^2=(2/(1+\mu_0))^r=1+O(r/D_0)$. We have $W_\chi\le D_0^r$ and $\|v_\chi\|^2\le(2D_0)^r$, both $p^{k^{o(1)}}$.

For $0<\theta<1$ put $s=\lfloor q^\theta\rfloor$, and for $\theta=0$ take $\lfloor p^{\sqrt k}\rfloor$. The weights $sW_\chi/h$ lie in $[0,1]$ and realize the matrix $sI$. Take a vertex of the intersection of the box with these matrix equations. At most $4^r$ coordinates are fractional by real dimension of the Hermitian space, since more would give a perturbation in both directions. The empty coordinate fixes the integral total $s$. Round those fractions to zeros and ones preserving that total. If $V$ has the selected columns, then
$$
 \|VV^*-sI\|\le4^r(2D_0)^r=o(s k^{-A})
$$
for every fixed $A$. Set the selected entries to $z=C V^*(VV^*)^{-1}e$, the others to zero. Thus $Vz=Ce$. Expanding each subset product in the standardized basis proves **all exact rows**. Its squared norm is $|C|^2 e^*(VV^*)^{-1}e$. Cauchy gives $1\le Es_0/h\le Es/h\le1+o(k^{-A})$ and $s_0/s\to1$. For full support take the adjoint solution $z_\chi=(C/h)\prod(1+\overline{Z_i})$. No factor vanishes since the $U_i$ are in an odd-order subgroup. Orthogonality gives exactly $E=2^r$.

**Simultaneous fixed Green charges [counterexample | unchecked | class].** Use the local data at an attained rightmost seed of [Round 13 (5)](astra63_w20_r13_deg37_a5_and_scale_deriv_artin.md#L192-L223), $w=s-\rho$, $L_q=\log q$, $D_\infty=P_p(p^{-s})L(s)$. In this construction $s$ again denotes the analytic variable. Let
$$
 J_q=[w^j(q^{1-2s}P_p(p^{s-1})L(s)-D_\infty)]_{\le j-1},
 \quad D^*=D_\infty+w^{-j} e^{-L_qw}[e^{L_qw}J_q]_{\le j-1}.
$$
Use the twist germs $n z_\chi D^*/(C\tau_-(\bar\chi))$. Their unscaled primitive Gauss projections at every aligned numerator equal $D^*$ identically. Scaling by $q^{2s-1}$ recovers the full required principal part, with coefficient $C$ at order $-j$. Hence these germs implement precisely the $z_\chi$ just constructed.

For each fixed derivative order $a\ge0$, regularize the difference $D^*-D_\infty$ by $(-1)^aw^{j+a}/(j)_a$ after differentiation. The result is $e^{-L_qw}$ times a polynomial of degree $b=j+a-1$, constant $J_q(0)$ tending to a nonzero limit, and leading coefficient $J_q(0)L_q^b/b!+O(L_q^{b-1})$ for $b>0$. Indeed a derivative step on the polynomial is $f\mapsto f+(L_qwf-wf')/(j+a)$. Under $w=v/L_q$ all coefficients converge, preserving degree and nonzero constant. Thus on any fixed small disk of radius $R_0$ the envelope is $q^{-\Re w+o(1)}$ as an upper bound and the zero charge is exactly
$$
 b\log\log q+b\log R_0-\log(b!)+o(1)
$$
by the product of the roots. This includes charge zero for $b=0$. Every fixed order works on one construction. No Euler product, other numerator periods, global continuations or twisted zero loci are asserted for it.

The [finite algebra tests](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L509-L568) check the first-coefficient valuation bound for the 15 generators at $D=1155,k=4622$ with $p=17,28168922897$ (absolute first coefficient at most 60 and first valuation at most 2311). A separate exact test uses $5^6$, generators $26,126$, $D_0=3$. It computes the primitive Laurent averages including the last-digit subtraction, the weighted Gram entries and the norm of $e$. The scaled derivative recurrence is tested through $j=5,a=4$. The vertex argument and asymptotic proof are mathematical, independent of those examples.

### 1.5 Prime powers and joint value and derivative forms [theorem | unchecked | finite_test]

**EXACT-COMPUTED.** Use the [41959 local data](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L181-L244) for $X^5-X^4-18X^3-15X^2+13X+3$. Write $K_6,K_{12}$ for the fixed fields of $D_{10},C_5$ respectively. For $P=\zeta_{K_{12}}/\zeta_{K_6}$, the entire Hecke function of the sign of $D_{10}$, the conductor is $41959^4$, with six even factors and sign $+1$. Classify $X\mapsto X^l$ modulo the quintic for each good prime $l$. Iterates one through three distinguish orders $1,2,3$, leaving 5. At 2 the quintic is irreducible. For a power $l^v$ use the order divided by its gcd with $v$. The four traces are $6,-2,0,1$. At 41959 use 2 at every power. The [segmented computation](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L218-L294) reached $43,673,179,097=\lfloor e^{24.5}\rfloor$. Its counts by **power** order, followed by bad powers, are
$$
 31,039,885,\quad465,546,944,\quad620,714,957,\quad744,861,389,\quad2.
$$
The total is **1,862,163,177**. Montgomery reduction uses the squarefree polynomial away from the discriminant. Each reduced monomial through degree eight has coefficient one-norm at most 3020 by exact division. Thus a product before the Montgomery step costs at most $25\cdot3020\,l^2<2^{53}l$ per coordinate. The added $2^{56}l$ keeps it positive and below $2^{64}l$. The subsequent addition fits 128 bits. The inverse iteration deliberately uses unsigned wraparound.

**Test convention.** Write $\lambda=(\rho-1/2)/i$, $t=\lambda-\gamma$ at a base ordinate $\gamma$, $\delta=1/4$, $\mathrm{sinc}(x)=\sin(x)/x$. Use vectors of functions
$$
 \phi_j(t)=e^{-ij\delta t}\mathrm{sinc}(\delta t/2),\quad
 \psi_j(t)=e^{-ij\delta t}\mathrm{sinc}^2(\delta t/2)
$$
of lengths $n=4L$ and $n-1$ starting at $j=0$ for log horizon $L$. Denote the summed outer products of $\phi$ by $M$ and of $\psi$ weighted by $1,t,t^2$ by $Y,B,H_2$. At complex arguments the conjugate factor is continued by reversing its exponential. All entries are unconditional explicit-formula observations. The square interpretation below needs line support. The last three forms measure a function together with its Fourier derivative multiplier $t$. They do **not** evaluate $P'$.

For $h(t)=\int W(v)e^{-itv}dv$, the lag-$j$ transforms are the two-box and four-box convolutions of the uniform density on $[-\delta/2,\delta/2]$ centred at $j\delta$. Use $(-i)^b W^{(b)}$ for power $b$ of $t$. With $z=1/2+\text{gamma shift}-i\gamma$, degree $d$, conductor $F$, the sum equals
$$
 \begin{aligned}
 &(\log F+d(\Re\psi_{\rm dig}(z/2)-\log\pi))W(0)\\
 &+d\int_0^\infty
 \frac{e^{-zv}(W(0)-W(v))+e^{-\bar z v}(W(0)-W(-v))}{1-e^{-2v}}\,dv\\
 &-\sum_{a=l^\nu}\frac{T(a)\log l}{\sqrt a}
 \left(e^{i\gamma\log a}W(\log a)+e^{-i\gamma\log a}W(-\log a)\right).
 \end{aligned} \tag{6}
$$
Here $\psi_{\rm dig}$ denotes the digamma and $T(a)$ the power trace. Integrate the completed log derivative against the shifted test and reflect using the functional equation, as in [Round 12 (3)](astra63_w20_r12_online_artin_erh_and_green_tube.md#L72-L96). Subtracting the value at zero in the digamma integral gives exactly the two rays in (6). The tests decay at least quadratically on horizontal lines of bounded imaginary part in the ordinate variable, sufficient along regular heights. For a truncated power $(v-u)_+^b/b!$ at a positive knot use $\sum_{j\ge0}e^{-(z+2j)u}/(z+2j)^{b+1}$. Retain through $\lfloor80/u\rfloor$. The geometric remainder is below $10^{-60}$. At zero use polygammas after constant cancellation. The [matrix builder](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L89-L153) also checks $H_{2,j}=(2M_j-M_{j-1}-M_{j+1})/\delta^2$.

**Prime quadrature.** For cell $i$ with integer endpoints $a_0=\lfloor e^{i/64}\rfloor+1,a_1=\lfloor e^{(i+1)/64}\rfloor$, put $c=(a_0+a_1)/2$, $X=128(a-c)/c$. Every occupied cell has $|X|\le1$. The [21 moments](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L28-L88) use $T(a)X^j/\nu$ at fixed denominator $2^{60}$. Truncating the input and each product costs at most $2j$ last units per power before the trace, hence $(12j+1)2^{-60}$ per term at trace bound six. Counts double for the spin-ten moments. The fixed-point products and totals fit signed 128 bits.

For $\sigma=-1/2+i\gamma$ expand $(1+X/128)^\sigma$ about zero. Differentiation in $\sigma$ also supplies each power of $\log a-u$ on the ray cell starting at $u$, by including $e^{(\sigma'-\sigma)(\log c-u)}$ before taking derivatives. At radius one about $\sigma$, the omitted absolute sum is bounded by $2\binom{b+20}{21}/128^{21}$ with integer $b\ge|\sigma|+1$, $2\le b\le130$, by the binomial ratio. The extra exponential costs less than 3. Cauchy costs $j!$, and the prime log factor uses derivative $j+1$ plus $u$ times derivative $j$. Multiply by $|c^\sigma|$ and the absolute trace bound. For the smooth count omit the log factor. This argument also works at the real exponent offsets used in §2.3. All inversions and eigenvectors only propose witnesses. The final evaluations use rounded integer vectors and 160-bit balls.

### 1.6 Integer counts from the same table [theorem | unchecked | finite_test]

The following gives the certificate details independently of the numerical optimizer. Under the line interpretation, subtract two atoms at $t=0$ from a putative double zero. Call the remaining measure $\mu$. To exclude an additional atom throughout $[a,b]$, take a fixed vector $v$ and prove
$$
 v^*Mv-2|\textstyle\sum v_j|^2
 <\left(|v^*\phi((a+b)/2)|-(b-a)n\|v\|_1/(4\cdot4)\right)^2
$$
with positive parenthesis. The modulus permits centring all frequency cells, so the first derivative costs at most $n\|v\|_1/8$. [Recursive interval subdivision](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L185-L216) retests both halves. The numerical inequalities themselves use only (6).

**Smoothed phase.** Define $N(\gamma)$ by counting positive $P$ ordinates below $\gamma$ with half the central multiplicity added and half the multiplicity at $\gamma$ added. With $b=47/4$ use $\eta(t)=3b\,\mathrm{sinc}^4(bt/2)/(4\pi)$ of integral one. Its Fourier multiplier at $x\ge0$ is
$$
 W_b(x)=
 \begin{cases}
 1-3v^2/2+3v^3/4&v=x/b\le1,\\
 (2-v)^3/4&1<v\le2,\\
 0&v>2.
 \end{cases}
$$
Integrate the smoothed counting density from 0 to $\gamma$. Evenness cancels the signed endpoint terms at zero. For $r(t)=-\operatorname{sgn}(t)\int_{|t|}^\infty\eta(u)du$, $r(0)=0$, one gets
$$
 \begin{aligned}
 N(\gamma)&=\bar N+\int r(t)\,d\mu(t),\\
 \pi\bar N&=\gamma(2\log41959-3\log\pi)+6\Im\log\Gamma(1/4+i\gamma/2)\\
 &\quad+6\int_0^\infty\frac{e^{-x/2}\sin(\gamma x)(1-W_b(x))}{x(1-e^{-2x})}dx
 -\sum_{a=l^\nu}\frac{T(a)W_b(\log a)\sin(\gamma\log a)}{\nu\sqrt a}.
 \end{aligned} \tag{7}
$$
This follows by integrating (6) with transform $W_b/(2\pi)$, using the continuous log gamma from height zero. Removing two atoms does not change the odd remainder at zero. In the integral, extend the first polynomial of $W_b$ to the ray and use polygammas. The corrections are $-(v-1)_+^3+(v-2)_+^3/4$ in $W_b$. Their total absolute cost before division by $\pi$ is at most $12\cdot96(e^{-b/2}+e^{-b}/8)/b^4$ by integrating the shifted cubes. Three integrations by parts give [the sine-integral expression](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L661-L689) for $r$. In particular $|r(t)|\le4/(\pi b^3|t|^3)$.

**Verification of a signed upper witness.** For sign $s=\pm1$ test $s(1_I+m r)$, with the indicator optional and $m$ allowed to be negative. The [23 rational witnesses](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L853-L1390) have denominator $10^{10}$ and specify
$$
 h(t)=\mathrm{sinc}^4(t/8)\Re\sum_{j=0}^{n-2}w_j e^{-ijt/4}.
$$
Their residual totals are $\Re\sum w_j(Y_j-2)$. On $[-a,a]$, $a=4\pi$, use a ball DFT with $2^{15}$ equal cells, or $2^{17}$ with an indicator. Insert all endpoints of the excluded gaps. Every jump lies inside a gap. For step $\Delta$, linear interpolation costs at most
$$
 \frac{\Delta^2}8\left(25^2\sum|w_j|+|m|\,2b\,\frac{3b}{4\pi}\right)
$$
by Fourier support, including $|r''|=|\eta'|$ away from zero. Add the sum of this cost and the worst sampled shortfall, multiplied by $(\pi/2)^4\mathrm{sinc}^4(t/8)$. This is a global nonnegative correction with an exactly charged integral. Denote the corrected function by $h_+$.

**Aliases.** At $u=t+8\pi j$, $|t|\le a$, $j\ne0$, we have $u^4 h_+(u)=t^4 h_+(t)$. Put $k=4|m|/(\pi b^3)$. Outside gaps the negative part of $t^4 h_+(t)$ is at most $ak+\sup_{t\in I}|t|^4$ (last term zero for empty $I$). Within gaps, all inside $(-1,1)$, take the larger bound obtained from sampled $-t^4 h(t)$ and derivative cost $29\|w\|_1\Delta/2$. Call the combined bound $B_0$. Thus the remaining pointwise deficit is at most $B_0/|u|^4+k/|u|^3$ outside the main period. On each ray use $\sum_\lambda (25+(\lambda-\gamma\mp a)^2)^{-1}<10$. Indeed the real completed logarithmic derivative at $5.5+i(\gamma\pm a)$ divided by 5 equals this sum on the line. The prime contribution before division costs at most 6 by $\sum_{n\ge2}\log n/n^5<1$. For $|y|<51$ the digamma at $2.75+iy$ has real part at most $H_{50}+51^2/(2\cdot50^2)+1.75\pi^2/6$, by its series at $1+iy$ followed by integrating the trigamma. These bounds suffice since $\gamma_{25}<89$.

Consequently the [full alias charge](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L697-L758) is at most
$$
 20\left[B_0(25/a^4+1/(16a^2))+k(25/a^3+4/(27a))\right].
$$
The two extra fractions maximize $(v-a)^2/v^4$ and $(v-a)^2/v^3$ for $v\ge a$. This handles translates of every excluded gap. Simply dropping the rest of the line would not certify an integer count.

### 1.7 Reproduction and coverage [theorem | unchecked | finite_test]

In the completion record, zero the two document digest slots together before hashing either document. The verifier digest is literal.

The [standalone verifier](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py) uses Python 3.12, python-flint 0.9.0, NumPy 2.5.5, SciPy 1.18.1 and a C++17 compiler with 128-bit integers on a little-endian 64-bit long platform. From the repository root run

~~~sh
python3 -B attacks/checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py \
  --selftest --checkpoint "$NEW_DIR" --base "$PRIME_CSV" --shards "$TRACE_DIR"
~~~

Use a fresh directory, then add `--resume` to reuse completed disjoint segments. The [two-million base and 43 continuation files](../checks/astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre_check.py#L38-L65) supply only the spin orientation. The alternative `--ledger` takes a two-column signed 64-bit prime and trace-code array including 41959. Both input routes were exercised. The pinned digests for source and assembled arrays are in [the reader](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L347-L379). There are 4,998,469 good primes and one bad. The ordinary computation is independent of that orientation. Two workers produced the prime-power table from scratch. The [replay](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L381-L427) checks segment continuity and three aggregate digests before using the certificates. At log horizon 24.5 the serialized integer table has SHA-256 `0844d12c26780af3ef14ad917374f4b97a4bad4a1c885fb13c7caddad1f26728`.

**149/149 planted controls rejected, exit 0.** There were 40 perturbed Frobenius power sums against Newton identities, 16 changed four-point weights, eight wrong positive-shift implications, nine failed raw identity congruences, six faulty Fejér means, 24 missing Green polynomial coefficients, five extra reflected pairs, ten spurious scale readings, eight double atoms and 23 altered constant coefficients in the signed witnesses. These check finite identities and inequalities. The paper proofs, field identifications and line premise require separate review. The final run used the packed orientation and completed segments. In development the input digest guard caught a transcription error in the base pin. It was corrected against the prior authenticated digest. We also replaced a provisional size estimate for the last polynomial reduction by its exact one-norm 3020, and converted a rational to a ball explicitly before adding a tail.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**List A.** The analytic order deductions below assume Dedekind ERH. For §§2.1–2.2 it suffices that the entire ordinary six has all its nontrivial zeros on the line. The quotient of field zetas supplies this under ERH. For §2.3 use [the full line implication for all five spin columns](astra63_w20_r12_online_artin_erh_and_green_tube.md#L283-L298). The arithmetic observations alone do not prove those premises.

### 2.1 First zero and the four-point sign [implication | unchecked | instance]

At $\gamma_1=14.134725\ldots$ the bandwidth-23 squared-value upper bound is $2.163352812$ rounded up. **Joint kernel.** Suppose there are two atoms there and subtract them. Use $(a,b)=(-.720,-.360)$ and the test $(t-a)(t-b)|v^*\psi(t)|^2$. Its matrix before subtraction is $H_2-(a+b)B+abY$. After subtracting $2ab\,\mathbf1\mathbf1^*$ a rounded vector gives total divided by $\|v\|^2$ in $(-.105040,-.105039)$. Thus an additional atom must lie in this open interval. The [square exclusion test](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L1397-L1416) covers the closed interval by 15 cells with maximum residual-to-required ratio below $.967539$. This is impossible for integer multiplicities. Independently, bandwidth 24 gives a direct cap below 1.909 and 24.5 below 1.819. None asserts nonvanishing of the ordinary six.

At $m=1$ this forces $p\le1$ and hence $3Q_2+4Q_3\ge0$ by (1). For base simplicity we use the exhausted sign-change count of [Platt–Trudgian, Theorem 1 and §2](https://arxiv.org/pdf/2004.09765), as in Round 12. Off the base zeros regularity follows already from $m+z\ge0$. The new calculation uses the derivative of the Fourier test because it permits an exact compact prime cutoff. A nonzero tilted analytic derivative of $P$ would instead remove the line assumption, and is still missing.

### 2.2 Nineteen clearances in the first twenty-five [implication | unchecked | instance]

Rounded **up** to three decimals, the [direct caps](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L1397-L1452) at $L=24.5$ are as follows. The weight is the rounded solution of $Mv=\mathbf1$, retested as $v^*Mv/|\sum v_i|^2$. No claim of optimality enters.

|Indices|First|Second|Third|Fourth|Fifth|
|---|---:|---:|---:|---:|---:|
|1–5|1.819|1.811|.570|2.214|.764|
|6–10|2.740|1.571|2.138|2.025|2.948|
|11–15|2.306|2.545|1.957|2.570|.762|
|16–20|2.087|2.187|2.248|2.185|1.748|
|21–25|2.423|2.275|3.083|2.598|3.216|

The eight direct cases are $1,2,3,5,7,13,15,20$. At $3,5,15$, $p=0$ even implies $z\ge0$ by $p+z\ge0$.

**Integer witnesses.** In the next eleven cases suppose $p\ge2$. The exclusions in [PHGAPS](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L649-L659) are in thousandths, relative to the base ordinate after removing two atoms. All include a gap around zero. Thus $p=2$ exactly, and $N$ in (7) is integral since the central order is even by root number $+1$. These are outward enclosures of the lower and upper tests, including the charges in §1.6.

|Index|Quantity|Strict lower|Strict upper|
|---:|---|---:|---:|
|4|$\mu((0,.37))$|2.380|2.969|
|8|$N$|331.665|331.771|
|9|$N$|371.009|371.089|
|16|$N$|541.188|541.296|
|17|$N$|563.262|563.412|
|18|$N$|587.176|587.326|
|19|$N$|619.783|619.924|
|21|$N$|653.366|653.609|
|22|$N$|686.229|686.409|
|24|$N$|727.412|727.618|

The fourth index uses $L=24.25$ and gaps $[-.175,.145]$, $[.315,.418]$. The other rows above use $L=23.5$. Each open interval in the table misses every integer.

**Index 6 requires a joint count.** Use $L=24.5$ for the witnesses and $23.5$ for (7). The two excluded intervals are $[-.452,-.329]$, $[-.087,.097]$. Put $J=\mu((-.39,0))$. The three outward tests are
$$
 N-282<.35,\qquad J>2.77,\qquad J-5(N-282)<2.975 .
$$
The first two give $N\le282$ and $J\ge3$. These contradict the third. This uses the common residual measure. An independently optimized upper bound for $J$ alone allowed 3.

**Scope.** This proves the claim at the start of the report through $\gamma_9=48.005150\ldots$ and its negative, and at the additional ten signed pairs of points. The unsolved positive indices through 25 are **10, 11, 12, 14, 23, 25**. At the first four only the $p=2$ failure survives the cap. At the last two $p=3$ also remains possible from this test. By [Round 13 (3)](astra63_w20_r13_deg37_a5_and_scale_deriv_artin.md#L96-L107) the sum of $(-R)_+/(1+t^2)$ over distinct strip points for one degree-37 quotient is now below **.032179**. Including the earlier independent index 64 gives **.032041**. The calculation uses $-R\le2m$ and subtracts $4/(1+\gamma_i^2)$ per cleared positive index from $2(1+10^{-18})\xi'_{\mathbb Q}(3/2)/\xi_{\mathbb Q}(3/2)$.

### 2.3 The genuine central measurements and their resolution [implication | unchecked | instance]

Write the five entire columns additively as $G=c+H,\ H,\ Q_s=H+a+b,\ U=G+a,\ V=G+b$ where $c$ is the spin four and $a,b$ the two oriented doublets. Degrees are $10,6,10,12,12$, conductor exponents at 41959 are $6,4,8,8,8$ and gamma shifts are one. Use the [spin library](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L193-L244) and [parities](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L12-L30). At a good prime generate power traces of $a$ from the pinned $X+\varphi Y$ by $t_{k+1}=t_1t_k-t_{k-1}$ with $t_0=2$, $\varphi=(1+\sqrt5)/2$. For $b$ conjugate $\varphi$. Use $G(t)=t^5-3t^3+t$ and $H(t)=t^5-4t^3+3t$. The bad traces for $(G,H,a,b)$ at power $k$ are $(-1)^k(4,2,0,0)$. The [oriented moment code](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L295-L346) uses 3,878,366 prime powers through $e^{18}$. Orientation is inherited from the authenticated ledger.

|Column|Central cap|Order subtracted for the gap|No additional pair through|Total of $\mathrm{sinc}^2(9t)$ below|
|---|---:|---:|---:|---:|
|$G$|2.523|1|.101|2.532|
|$H$|1.301|1|.27|1.351|
|$Q_s$|4.812|3|.055|4.863|
|$U$|4.663|4|.19|4.694|
|$V$|3.843|2|.052|3.882|

The gap column applies on the indicated branch. We bound both atoms by a single real symmetric vector on 128 cells of the whole interval. In the reverse direction the test $(t^2-h^2)|v^*\psi(t)|^2$ has strictly negative residual total at $h=.203,.152,.164$ respectively for $G$ after one central atom and $U,V$ after zero central atoms. Thus the first noncentral $G$ pair lies in $(.101,.203)$, and each order-zero twelve has a pair below its indicated height.

The central orders obey $g=h_0=1$ by positivity and odd parity, $u,v$ even and $q_s=u+v-1\in\{1,3\}$. **Order 4 for $V$ is excluded.** The remaining possibilities from these constraints are
$$
 (u,v)=(0,2),(2,0),(2,2),(4,0),\qquad
 (a_0,b_0)=(-1,1),(1,-1),(1,1),(3,-1).
$$
Here $a_0,b_0$ denote orders. No claim of realizability of all four is made.

**Scale measurements.** For a completed column centred at zero, $D_Y(x)=x\partial_x\log|Y(x)|$ sums $x^2/(x^2+t^2)$ on line atoms by the paired Hadamard product. Set $\mathcal R_Y=(4D_Y(x)-D_Y(2x))/3$ and $A_Y=\mathcal R_Y-\mathcal R_G$. Its single-atom weight before subtraction is
$$
 R_x(t)=\frac{4x^4}{(x^2+t^2)(4x^2+t^2)}.
$$
The regular central unit contributes 1. Replacing it by a pole and pair at $\pm4x$ gives $-1+2/85=-83/85$ for that cluster, as in [Round 13 (4)](astra63_w20_r13_deg37_a5_and_scale_deriv_artin.md#L141-L157). This calculation cannot choose $x$ without information on the closest pair.

For actual measurements use $F_x(t)=x^2(1-\cos(18t)/\cosh(18x))/(x^2+t^2)$. Its transform on $0\le v\le18$ is $k(e^{-xv}-e^{-36x}e^{xv})$, $k=x/(2(1+e^{-36x}))$, extended evenly and zero outside. Divide its total by $1\pm\mathrm{sech}(18x)$ for bounds on $D_Y$ **before subtraction**. In (6) the archimedean integral on each ray without the degree is $k(d(x)-e^{-36x}d(-x))$ up to
$2ke^{-(1.5+x)18}(1/(1.5+x)+1/(1.5-x))$, where $d(x)=(\psi_{\rm dig}((1.5+x)/2)-\psi_{\rm dig}(.75))/2$. This is the error from extending the exponentials to infinity. The [two-scale calculation](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L587-L622) gives the following enclosing intervals.

|$x$|$A_U$|$A_V$|
|---:|---:|---:|
|.25|(2.065,2.937)|(1.457,2.293)|
|.30|(2.517,2.937)|(1.938,2.344)|
|.35|(2.838,3.036)|(2.288,2.481)|
|.40|(3.100,3.192)|(2.570,2.660)|
|.50|(3.575,3.594)|(3.054,3.074)|

These include substantial noncentral mass. At $.01$, the same correction has $\mathrm{sech}(.18)>.98$. A large positive value at the resolved scales is insufficient for a central sign.

**The unresolved branch at .01.** For $x=.01$ we obtain the following necessary tests.

* $1\le\mathcal R_G<1.004$. Hence $A_Y<.996$ forces a pole of that doublet.
* If $A_V\ge.99$ and $b_0=-1$, then $(u,v)=(2,0)$ and exactly one positive $V$ zero, simple, lies through $.052$. Its height is **below .00105**.
* If $A_U\ge.99$ and $a_0=-1$, there are at most two positive $U$ zeros through $.036$ counting multiplicity and at least one below $.009$.

Here are the [error details](../checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py#L760-L804). For $G,U,V$ use the [Poisson masses](astra63_w20_r13_deg37_a5_and_scale_deriv_artin.md#L276-L285) below $33,50,50$ at distance 1.5. The cost from $|t|\ge.2$ is at most $T(B)=4\cdot10^{-8}B(2.25+.04)/(1.5\cdot.2^4)$. Between .101 and .2 use $1.532 R_x(.101)/\mathrm{sinc}^2(1.8)$ for $G$. Combining gives the first claim. For a twelve with remaining sinc total at most $M$ the part beyond $t_0\le.1$ costs at most
$$
 F(t_0,M)=M\left(R_x(t_0)/\mathrm{sinc}^2(.9)+R_x(.1)/\mathrm{sinc}^2(1.8)\right)+T(50)
$$
by splitting at .1 and .2. At zero central order the common pair test on $[0,.036]$ gives pair counts below 1.997 for $V$ and 2.424 for $U$. Now
$2R_x(.0022)+F(.036,3.882)<1.99$ and
$4R_x(.009)+F(.036,4.694)<1.99$.

In the high $V$ branch the forced pair below .0022 leaves sinc budget below 1.89. A common symmetric test normalized at zero has total below 3.845 and absolute coefficient sum below 1.001. Its amplitude is above .962 through .052 by 256 cells and at least $1-1.001(9\cdot.0022)^2/2$ on the inner pair by the cosine bound. The two required pair costs together exceed 3.845. Thus no second pair fits. Now $2R_x(.00105)+F(.052,1.89)<1.99$. Also on $(4,0)$ the gap of $Q_s$ after three atoms, and the gaps of $U,G,H$, leave $V$ empty through .055 by the divisor identity. Then $A_V<F(.055,3.882)-1<-.96$.

More generally on a polar branch, once $x\le.01$ and $4x$ is at most the first positive twelve ordinate, the at most two inner pairs cost at most $4/85$. Together with $F(.036,4.694)$ at the larger scale .01 this gives $A_Y<-.83$. The smallest outstanding input is a microscopic scale measurement or a certified spacing bound combined with a measurement at the corresponding scale. The true oriented orders remain undetermined.

### 2.4 Exactly what would cross the escape gap [implication | unchecked | class]

At aligned prime powers let $E\le q^{\lambda+o(1)}$, $s_0\le q^{\theta+o(1)}$. A strict $\lambda+\theta<1$ contradicts alignment. Even at equality a separate uniform improvement $Es_0/h<1$ would do so. By §1.4 one cannot deduce a higher exponent floor or even a fixed relative improvement over one in the sparse interior from (5), the specified rows and the local Green constraints. For example at support exponent $.6770248941\ldots$ the energy ceiling needed by the exponent comparison is strictly below $.3229751058\ldots$ using the unrounded values. All fixed jet charges cost only $O(\log\log q)$ in log size. The constructed families meet the selected projection constraints at that scale.

The [prime-modulus comparison in Round 13 (8)](astra63_w20_r13_deg37_a5_and_scale_deriv_artin.md#L287-L302) concerns **another population**. In that normalization write $a_*=3-2.4e^{-.26096/8}$. At $\beta=.8$ an upper exponent $10(1-\beta)+\lambda'(\kappa(1-\beta)+\theta')-\delta$ for the selected mixed statistic must satisfy
$$
 \delta+\lambda'(1.6-.2\kappa-\theta')>1-a_*.
$$
For $(\kappa,\theta',\lambda')=(2,1,1)$ this leaves $\delta>.12297510585634\ldots$. No transfer from that selected support to the primitive support $s_0$ is established. The same-twist companion-pole alternative concerns a different meromorphic function. Neither its residues nor large charges there are charges on the projected germ. A genuine upper bound needs witness selection on the prime side, or a joint upper estimate with phases and arithmetic zero locations on the same powerful conductor. The result is a barrier for these observations alone. It does not exclude a stronger arithmetic method.

## 3. HUNCHES & UNEXPLORED BRIDGES

* **HUNCH [conjecture | unchecked | instance].** At index 10, constrain the first residual atom on each side and then use integer counts at the newly forced gaps. At log horizon 24.5 the basic residual phase interval still contains 387. Removing the first allowed atom may create another forbidden interval, as needed for the two-count argument at 6.
* **HUNCH [conjecture | unchecked | class].** At the signed packets in (4) target a way of detecting whether the trivial summand survives reduction at 5, with the base contribution kept in the same lattice. Equation (3) supplies the test but gives no direct prime measurement of that summand.
* **HUNCH [conjecture | unchecked | class].** On the primitive cube, measure the joint localization of actual polar characters in the short arcs selected by the Fejér weights. The construction uses freedom to choose the support after seeing the character phases. A theorem forbidding that choice for actual denominator zeros would bring in information absent from (5).

## 4. FAILED / REFUTED / NEGATIVE REGISTER

Proposed rows for the coordinator. No tracked file was changed.

|Proposed key|Failed inference|Verdict and scope|
|---|---|---|
|`L2-R14-SHIFT`|Adding $45I$ and requiring rank at least 45 decides the degree-37 sign.|**REFUTED [counterexample \| unchecked \| class]**. OA-24 has rank 60. Even matching Smith and singular data can accompany opposite signs and equal full shifted ranks by doubling the two models.|
|`L2-R14-ATG`|A global identity marking supplies the terminal two errors for $K_\Theta+15I$.|**REFUTED [counterexample \| unchecked \| class]**. Irrational entries violate dyadic integrality. For integral kernels the constant-vector congruence fails modulo 4. Transformed approximants require new hypotheses.|
|`L2-R14-FOLD`|All available primitive folds plus fixed projected Green charges force a positive extra power beyond $\lambda+\theta=1$.|**BARRIER [counterexample \| unchecked \| class]**. The weighted interpolation and germ construction attains equality of exponents. It does not model global twists.|
|`L2-R14-SCALE`|A high response at one fixed scale eliminates central compensation.|**REFUTED [counterexample \| unchecked \| class]**. The change $-2+2R_x(\epsilon)$ tends to zero as the pair approaches the centre. The new bounds constrain how close that pair must be.|
|`L2-R14-COUNT`|Each direct cap exceeding two represents a feasible double atom.|**REFUTED [counterexample \| unchecked \| finite_test]** for the line-measure relaxation with integer counts. At 4 and 6 extra count constraints contradict that inference.|

## 5. DO-NOT-REDO & KILL CRITERIA

* If a fixed shift misses $15t$, apply $(m,t,t,-t,0)$ before using its rank as a universal criterion. Retain the exact weighted combination (1).
* If a two-error construction uses the untransformed marked matrix, check dyadic entries and the constant row sum before estimating its rank.
* If a phase interval contains an integer, do not narrow it by discarding aliases. Find a second count or a genuine new observation. If line support is unavailable, return to a tilted analytic derivative or bound off-line leakage.
* If the central scale is fixed, keep the compensating pair until a spacing estimate excludes it. Never substitute the spin six for the ordinary six.
* If the proposed escape argument uses only the selected cube and fixed-order projected jets, test the simultaneous construction in §1.4. A saving on a different population needs an explicit transport.

```yaml
completion_record:
  proved: "[equivalence | unchecked | class] On the seven-row A5 cone at a simple base zero, negative degree-37 order is equivalent to rank 9 modulo the prime over 5 and top order 3 or 6. [theorem | unchecked | class] On the selected primitive cubes the minimum energy exponent at support exponent theta is 1-theta for every theta in [0,1]."
  open_assumptions: "Dedekind ERH for 19 of 25 clearances and the spin caps. Six indices, actual central signs and the arithmetic escape saving remain open."
  hunches: "Remove a first residual atom at index 10 and test two integer counts."
  refuted: "The fixed shift 45 criterion, direct marked two-error transfer and an extra power from primitive folds plus fixed Green charges."
  do_not_redo: "Retain alias costs and near pairs. Check marked row sums and the sparse interpolation model."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — exact local sign criterion, a nine-zero conditional window and a sharp support and energy barrier."
  audit_needed: "Check the rank reduction, phase and alias bounds, spin orientation, pair tests and interpolation proof."
  next_attack: "Certify a second residual count at base index 10 under line support."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape.md 79c84ada9902d5e9b51103dee9e99273d33595d2e082ad43fef3006b3080f22e"
    verifier: "attacks/checks/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape_check.py 38b3bb5e4e51d84c333d3c959be224431818c71d7f5e7f4c49feaac21cabe050"
    inbox: "wiki/inbox/20261213-025830_astra63-w20_r14-41959-4pt-folding_e5b2.md ba6f8ac9ac7787ab43f8516afb580e2b827fdf16ff28da2138744030056bea0b"
```
