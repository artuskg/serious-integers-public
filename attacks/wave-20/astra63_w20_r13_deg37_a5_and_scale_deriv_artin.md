# Degree 37 at base zeros, central scale derivatives and projected twist zeros

Wave 20 · Lane 2 · Round 13 · 13 December 2026 · **Gate C: 0/6** · [Errata](ACTIVE_ERRATA.md) · [Verifier](../checks/astra63_w20_r13_deg37_a5_and_scale_deriv_artin_check.py)

**All 3,481 ordered pairs are regular through height 56 in field 136 and through height 49 in field 536.** This includes all 30 remaining degree-37 cases. The certificate uses a derivative of an entire degree-six Hecke function at 20 positive Riemann zeros and reflection. It needs no ERH. Under Dedekind ERH the new tests at 41959 clear the 3rd, 5th, 15th and 64th positive Riemann zeros and their conjugates. The first base zero at 41959 remains open.

**At the central point** a two-scale derivative separates the two Round 12 models uniformly, at a scale tied to the compensating pair. At ordinary scale both signs still look regular. A separate arithmetic observation at height 13.5 excludes both published sets of moving boxes. Neither result determines the actual doublet sign.

**For the aligned mean** the order of its regularized germ forces Green zero charge on the scale $\log\log q$. There is a corresponding derivative test even for a simple seed. The lower bound is sharp for the local analytic data. The large-sieve input needed for a power saving remains open.

## 1. LOAD-BEARING PROVED

**List B.** PROVED-FULL denotes a paper proof. EXACT-COMPUTED denotes a finite calculation with exact or outward-rounded arithmetic. The new deductions await independent audit. No formal certification is claimed. All deductions using ERH appear in §2.

### 1.1 A degree-10 and degree-20 test for the last 30 [equivalence | unchecked | class]

Let $E/F$ be Galois with group $A_5$. Write $K_i$ for the fixed field of a subgroup of index $i$ of the indicated type. Work in the open critical strip. In additive character notation put
$$
 Z=1,\quad P=3_a+3_b,\quad C=4,\quad T=5,\quad B=1+C,\quad J=P+C.
$$
The letters also denote Artin functions, with character sums giving products. $P$ is the **ordinary** six. For the respective orders use $m,p=x+y,z,w,b=m+z,j=p+z$. The [seven Hecke rows](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L14-L38) give $m,b,p,j,w,x+z+w,y+z+w\ge0$. In particular $P$ is induced from the sign on $D_{10}$ of order ten and $J$ from the sign on $S_3$. The index-six and index-twelve fields for $D_{10}$ and $C_5$ give $P=\zeta_{K_{12}}/\zeta_{K_6}$ as functions. We always include ramification by taking inertia invariants.

Write $R=P+4C+3T$ for the degree-37 character and $R_*$ for its order. The index-ten $S_3$ has permutation character $1+C+T$, by averaging over its three involutions and two elements of order three. Index-twenty $C_3$ adds $J$ by induction in stages. Thus
$$
 L(R)=\frac{\zeta_{K_{10}}^2\zeta_{K_{20}}}{\zeta_F^3},\qquad
 d=\operatorname{ord}\zeta_{K_{10}}=b+w,\qquad
 R_*=3(d-m)+j. \tag{1}
$$
The [subgroup replay](../checks/astra63_w20_r13_deg37_a5_and_scale_deriv_artin_check.py#L575-L724) reconstructs all 59 subgroups, 28 coefficient vectors and 3,481 pairs. The 30 ordered pairs of distinct $C_5$ give this same character. The two other exceptional characters have orders $(R_*+2j)/3$ and $R_*+p$, on 150 and 60 pairs. The other 3,241 have nonnegative monomial decompositions as in [Round 12 §1.1](astra63_w20_r12_online_artin_erh_and_green_tube.md#L13-L48). For the triplets the enumeration uses their common average on the five-cycles. Each subgroup containing one such cycle contains equal numbers from both classes, by partition into order-five subgroups.

For **any** multiplicity, (1) requires testing only $d<m$ and then exactly $j<3(m-d)$ for a pole. For **simple** base zeros it fails precisely at
$$
 d=0,\qquad \operatorname{ord}\zeta_{K_{20}}=j\in\{1,2\}.
$$
Indeed $b=w=0$ forces $z=-1$ and $x,y\ge1$, so $j=p-1\ge1$. In particular **any** tilted completion of $P$ with nonzero first derivative suffices for regularity there. A double zero would kill the derivative after multiplication by every locally holomorphic unit. The zero of the base function need not be located by comparing two rounded zeros.

**An involution-only obstruction.** Put $V=1+T-P$. Its class values at orders $1,2,3,5,5$ are $(0,4,0,0,0)$, so $V\bar V=4V$. Its function is $\zeta_{K_6}^2/\zeta_{K_{12}}$, with order $v=m+w-p$. In the quadratic extension over $K_6$, the factors are 1 at split primes, $(1+X)/(1-X)$ at inert primes and $(1-X)^{-1}$ at ramified primes, $X=(N\mathfrak p)^{-s}$. At good primes over $F$ only odd powers of involutions contribute to the log derivative. There is **no square main term** in this channel. At $m=1,d=0$, $v=-j$, so just the depths one and two of this quotient are dangerous. Depth three is safe. Positivity of its logarithmic prime coefficients alone gives no regularity inside the strip. The pole at 1 must also be retained in an explicit formula for $V$.

**Countermodels [counterexample | unchecked | class].** The [OA-24](ACTIVE_ERRATA.md#L85) witness $W=(1,1,1,-1,0)$ in coordinates $(m,x,y,z,w)$ has $(d,j,v,R_*)=(0,1,-1,-2)$. Adding either individual triplet gives $(0,2,-2,-1)$. All three pass the [finite-tower self-square argument](astra63_w20_r12_online_artin_erh_and_green_tube.md#L50-L70). In brief, the restriction to every proper image is genuine by the monomial maximal subgroups. Over a full image, averaging endomorphisms over the projection kernel gives induced endomorphisms of projective multiplicity spaces. Proper stabilizers cause no problem. At full stabilizer the ordinary and binary blocks suffice by the order-two Schur multiplier. For $W$ the only negative ordinary pairs are $(1,4),(3_a,3_b)$ and the only negative binary pair is $(2_a,2_b)$. They have diagonal pairs $(1,2),(2,2),(2,2)$ and off-diagonal $-1$. The disjoint blocks are positive semidefinite and other entries nonnegative. Adding a genuine triplet cannot spoil the tests. The [checker](../checks/astra63_w20_r13_deg37_a5_and_scale_deriv_artin_check.py#L759-L793) rechecks these blocks and 22,966 admissible order vectors. Even forcing $x=y$ leaves $W$. Equality of the analytic orders of Galois-conjugate characters at a complex argument was never assumed.

The extra square of the **virtual** $V$ would kill both simple-zero failures. It is outside the genuine self-square tests. At multiple zeros even this does not suffice, as $(3,1,1,-2,1)$ has $v=2,R_*=-3$ and nonnegative class values $(6,2,0,6,6)$. There is no $S_4$ subgroup of $A_5$. A field on an auxiliary cover must supply an additional arithmetic inequality to evade the tower example.

### 1.2 The two unconditional windows [theorem | unchecked | instance]

Let the base be $\mathbb Q$. The field label $h$ is the positive square root of the quintic **field** discriminant. Use the splitting fields of the following polynomials.

|$h$|Quintic|Through $\lvert\Im s\rvert$|Positive base zeros|Coefficient limit $N$|Primes|Nonzero coefficients|
|---|---|---:|---:|---:|---:|---:|
|136|$X^5-X^4+2X^2-2X+2$|56|11|16,500,000|1,061,198|3,925,522|
|536|$X^5+2X^3-4X^2+6X-4$|49|9|202,000,000|11,183,649|35,462,194|

In both windows **all 240 exceptional pairs and therefore all 3,481 pairs have no poles**. For the ordinary four $C$ itself the value test below gives regularity through the first ten and eight positive base zeros respectively, and their negatives. The derivative test at the final two points is sufficient for degree 37 without deciding $C$ there.

**Local input and normalization.** We use the [field, index and inertia proof for O and W](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L137-L180). Both groups are $A_5$ and complex conjugation is an involution. At 2 the first two ramification groups are $V_4$, no higher group, and each triplet has no invariants. At 17 for 136, inertia $C_3$ has normalizer $S_3$ as decomposition group. At 67 for 536, inertia $C_2$ has decomposition $V_4$. In both cases each triplet has a one-dimensional invariant line with residual Frobenius $-1$ by averaging the triplet over the nonidentity coset. Thus each triplet has conductor $2^6 p^2=h^2$ and two odd gamma factors. The degree-six conductor is $h^4$, root number $+1$ by the quotient of zetas, and the completion is entire by the nontrivial Hecke realization. The polynomial discriminant at 536 is $1072^2$. Using 1072 for $h$ would give the wrong scale.

With $X=p^{-s}$ the denominator polynomials at good orders $1,2,3,5$ are
$$
 (1-X)^6,\quad (1-X)^2(1+X)^4,\quad (1-X^3)^2,\quad(1-X)(1-X^5).
$$
At 2 and the odd bad prime they are $1,(1+X)^2$. The [new coefficient calculation](../checks/astra63_w20_r13_deg37_a5_and_scale_deriv_artin_check.py#L35-L122) counts fixed roots by $\deg\gcd(X^p-X,f)$, giving $5,1,2,0$ for the four good types. Initialize the unit and primes above $\sqrt N$, then insert each exact smaller prime valuation once, multiplying only indices prime to that prime. This builds $P(s)=\sum a_n n^{-s}$ with $|a_n|\le d_6(n)\le 2n^2$. For the last inequality the prime-power ratio $\binom{k+5}5/p^{2k}$ is at most one for $p\ge3$, and at most $3/2$ at 2 by successive ratios. The signed 64-bit arithmetic fits.

**An absolute tail with a prefix subtraction.** The [interval and integer calculation](../checks/astra63_w20_r13_deg37_a5_and_scale_deriv_artin_check.py#L174-L210) proves
$$
 N\sum_{n>N}|a_n|n^{-2} < .818,\ .643 \quad\text{respectively}. \tag{2}
$$
Start at $\zeta(2)^6$ and replace the first 10,000 prime factors by the exact absolute factors. These are the same denominators as above with the signs changed to positive coefficients in the **reciprocal series**, in particular $(1-X^2)^{-2}(1-X)^{-2}$ at involutions. At each remaining prime through $N$ the correction ratio has log at most $-(6-|a_p|)/p^2$. This follows term by term from the four displayed factors, whose absolute local log coefficients at power $k$ are bounded by $6/k$. Beyond $N$ leave the majorant intact. Use a lower bound for the subtracted sum through $N$ and for the log savings, replacing $1/n^2$ by $2^{-61}\lfloor 2^{61}/n^2\rfloor$. The squared indices fit. Even a nonnegative sum reduced modulo $2^{64}$ before conversion to an unbounded integer is a lower bound. This gives $.81725997$ and $.64290787$ as rounded-up bounds. Hence on $\Re u=c\ge2$ the omitted series costs less than $N^{1-c}$.

**Cauchy mesh and error certificate.** At $s=1/2+it$ use $A=h^2/\pi^3$ and
$$
 D_b(u)=S_b(u)P(u),\qquad S_b(u)=e^{-ib(u-1/2)}A^u\Gamma(u/2)^2\Gamma((u+1)/2)^4 .
$$
A constant gamma normalization was dropped. For each test $b$ is held **fixed** during differentiation. Reflection gives $D_b(1-\bar u)=\overline{D_b(u)}$. On $u=5+iy$, the integrals with kernels $(u-s)^{-1},(u-s)^{-2}$ give $D_b(s)$ and $D_b'(s)/i$ by taking respectively the real and imaginary parts of $\int D_b(u)(u-s)^{-k}dy/\pi$. Indeed the opposite vertical enters with the opposite contour orientation and the simple denominator changes sign under reflection. Stirling and finite-order strip bounds allow horizontal limits since $b<3<3\pi/2$.

Use $y=j/H$, $H=12$, $|y|\le124$. The tail tilt at each point uses the [explicit list of $(c,1000a)$](../checks/astra63_w20_r13_deg37_a5_and_scale_deriv_artin_check.py#L251-L285) with $b=3a-1/t$. Define
$$
 C_r(a)=A^r\Gamma(r/2)^2\Gamma((r+1)/2)^4(\cos a)^{-3r-2},\quad d_r=r-1/2.
$$
Rotation of each gamma integral gives $|S_b(r+iy)|\le C_r(a)\exp(-3a|y|+by)$. The four error terms below are **before** dividing by $|S_b(s)|$ and for the first kernel. For the squared kernel multiply them in order by $1/d_c,2,1/4.5,1/4.5$.

1. Shift only the omitted series to $c$, crossing no kernel. By (2) the cost is
$$E_N=\frac{C_c(a) N^{1-c}}{\pi d_c}\left(\frac1{3a-b}+\frac1{3a+b}\right).$$
2. For the finite polynomial the strip $1\le\Re u\le9$ is free of kernel and gamma poles. On each side the polynomial is at most $(1+\log N)^6$ by divisor expansion. Poisson summation and a shift by four units on the nonzero Fourier modes give
$$E_H=\frac{1}{e^{8\pi H}-1}\sum_{r=1,9}\frac{2C_r(1)(1+\log N)^6}{\pi d_r(3-b)}.$$
3. On the omitted mesh points use $\zeta(5)^6<2^6$ and compare the decreasing exponential to its integral. This costs
$$E_Y=\frac{2C_5(1.49)2^6 e^{-124(4.47-b)}}{\pi d_5(4.47-b)}.$$
4. Form exact moments $\sum a_n(c_0-n)^k$ for $0\le k<64$ on blocks with $|c_0-n|/c_0\le1/100$ and integer centre $c_0$. In $n^{-u}$ retain the corresponding rising-factorial terms about $c_0$. Since $|u|<125$, the omitted binomial majorant starts at $\binom{188}{64}100^{-64}$ with successive ratio below $1/2$. Also $\sum|a_n|c_0^{-5}\le1.01^5\zeta(5)^6<2^6$. Bounding the weighted mesh sum by its central term plus two integrals gives the conservative cost
$$E_M=\frac{8 C_5(1)2^6\binom{188}{64}}{\pi d_5\,100^{64}}\left(H^{-1}+(3-b)^{-1}\right).$$

The [mesh replay](../checks/astra63_w20_r13_deg37_a5_and_scale_deriv_artin_check.py#L212-L372) uses 348-bit balls and resets the phase every 16 multiplications. The mesh arithmetic radii after scaling are below $10^{-30}$. FLINT's critical-zero enclosures and exact zero counts give the stated simple positive zeros and exhaust the windows, including multiplicities. At every point
$$
 |D_b'(s)|/|S_b(s)|>.43 .
$$
For the final point of each row the signed quantity $D_b'(s)/(i|S_b(s)|)$ is in $(-2.78,-1.23)$ at index 11 and $(-13.28,-11.29)$ at index 9 respectively. The smallest absolute derivative is at 536 index 6, between $.43371$ and $.43373$. The value test $|P(s)|>.15$ passes at the preceding 18 points. Reflection gives the negative ordinates. Away from the base zeros $b=m+z\ge0$ forces $z\ge0$, while (1) handles the tested points. The exterior and the endpoints introduce no poles by the functional equation for the genuine permutation cokernels and the absence of trivial constituents.

### 1.3 Global bounds and a shifted test at 41959 [theorem | unchecked | instance]

**An unconditional measure of what remains.** For base $\mathbb Q$ sum $(-R_*(s))_+/(1+(\Im s)^2)$ once per distinct strip point with a negative order. This sum is **below .036815 and .039854** respectively in the two fields. This statement includes possible off-line poles. To see it, write $z=-l<0$. Then $l\le m$, $p+2w\ge2l$ and $-R_*\le2m$. In the paired Hadamard log derivative of $\xi_{\mathbb Q}(3/2)$ a base zero at $1/2+x+it$ contributes
$$
 \frac12\left(\frac{1-x}{(1-x)^2+t^2}+\frac{1+x}{(1+x)^2+t^2}\right)
 =\frac{1+t^2-x^2}{(1+t^2+x^2)^2-4x^2}
$$
per zero after averaging the two horizontal reflections. Pairing removes the constant by symmetry about $1/2$. For $|t|\le3\cdot10^{12}$ use [Platt–Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765) for $x=0$. Above it, $(1+x^2/(1+t^2))^2/(1-x^2/(1+t^2))<1+10^{-18}$. Thus for any set $I$ of cleared simple positive indices the bound is
$$
 2(1+10^{-18})\frac{\xi_{\mathbb Q}'}{\xi_{\mathbb Q}}(3/2)
 -4\sum_{i\in I}\frac1{1+\gamma_i^2}. \tag{3}
$$
The [ball computation](../checks/astra63_w20_r13_deg37_a5_and_scale_deriv_artin_check.py#L795-L819) uses the log derivative of $s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)$, giving $.04613592806046\ldots$ before doubling. With no exclusions the bound is $.092272$. Under the location premise of [Round 12 (9)](astra63_w20_r12_online_artin_erh_and_green_tube.md#L300-L341) this bounds exactly the sparse prime-grid limit there. The old square correction $9/2$ for $R$ is unchanged.

**New finite measurement.** In the [totally real 41959 quintic](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L137-L180), $P$ has conductor $41959^4$, six even gamma factors, and traces $6,-2,0,1$ in good order $1,2,3,5$. The bad inertia and decomposition group are both $C_3$, giving trace 2 at each power. Let $\gamma$ be a positive base ordinate and for an 18-entry vector $v$ with nonzero sum use
$$
 h_v(t)=\operatorname{sinc}^2((t-\gamma)/2)
 \left|\frac{\sum_{j=0}^{17}v_j e^{ij(t-\gamma)}}{\sum_jv_j}\right|^2 .
$$
Off the real axis continue the two polynomial factors holomorphically with opposite exponents. This test is normalized to one at $\gamma$. Write $z=1/2-i\gamma$, $P_b(p^k)$ for the power trace and
$$
 F(x)=\sum_{n\ge0}\frac{e^{-(z+2n)x}}{(z+2n)^2},\qquad
 S_j=\sum_{p^k\le e^{18}}\frac{P_b(p^k)\log p}{p^{k/2}} e^{i\gamma k\log p}(1-|k\log p-j|)_+ .
$$
With $c_{-j}=\overline{c_j}$ define
$$
 \begin{aligned}
 c_0&=2\Re\{2\log41959+3(\psi(z/2)-\log\pi)+6(F(0)-F(1))-S_0\},\\
 c_j&=-6(F(j+1)-2F(j)+F(j-1))-S_j,\qquad 1\le j<18 .
 \end{aligned}
$$
The sum over zeros of the completed $P$, with arguments $(\rho-1/2)/i$, is $v^*(c_{i-j})v/|\sum v_j|^2$. Indeed reflect the zero multiset by $t\mapsto-t$ before expanding the square. Entry $i,j$ has triangular transform centred at $i-j$, modulated by $e^{i\gamma u}$ in the convention $\int W(u)e^{itu}\,du$. At positive lag only one prime half contributes. Integrating $e^{-(z+2n)u}$ against that triangle gives exactly the second difference above. At zero lag the constant term in the digamma difference gives $\psi(z/2)$ and the slope gives $F(0)-F(1)$. This is [Round 12 (3)](astra63_w20_r12_online_artin_erh_and_green_tube.md#L71-L96) by linearity, with the reflected half retained. Horizontal contour errors vanish by the inverse-square test decay and regular heights for the Hecke log derivative.

**EXACT-COMPUTED.** The [shifted test](../checks/astra63_w20_r13_deg37_a5_and_scale_deriv_artin_check.py#L377-L459) reconstructs 3,877,186 primes, 3,878,366 prime powers including first powers, through 65,659,969. It uses $F(0)=\psi_1(z/2)/4$ and 60 terms for integer $x\ge1$, whose tail is less than $10^{-50}$ by the geometric bound starting at $e^{-120.5}/120^2$. Round the real and imaginary coordinates of $10^6 M^{-1}{\bf1}$ to integers, $M=(c_{i-j})$. Retest the exact rounded vector. Optimality and positivity of the computed inverse are unnecessary. These totals are enclosed within $.000001$ of the displayed values.

|Positive index|1|2|3|4|5|7|15|64|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|Constant vector|3.185196|2.825890|1.631705|3.352053|2.036988|2.160376|1.505891|1.878501|
|Rounded vector|2.973103|2.622494|1.562360|3.268258|1.919608|2.113774|1.414529|1.806447|

The indices were selected after numerical exploration. The finite row at index 5 crosses 2 only after optimization. See §2.1 for exactly which signs require ERH.

### 1.4 What separates the two central models [theorem | unchecked | instance]

Use completed functions with centre shifted to zero. Here $G$ denotes the spin ten, $U_a=G\,L_a$ and $U_b=G\,L_b$ in multiplicative notation. Write $Y$ for either entire twelve. For a positive line spectrum define
$$ D_Y(x)=x\,\partial_x\log |Y(x)|,\qquad
 {\cal R}_Y(x)=\frac{4D_Y(x)-D_Y(2x)}3,\qquad
 A_Y(x)={\cal R}_Y(x)-{\cal R}_G(x).
$$
Use the identical definitions on the paired canonical products of the [Round 12 models](astra63_w20_r12_online_artin_erh_and_green_tube.md#L108-L159). First subtract the common ten response. The two scales cancel the full quadratic contribution of every noncentral atom. Indeed the weight per line atom of ordinate $y$ is
$$
 R_x(y)=\frac{4x^4}{(y^2+x^2)(y^2+4x^2)}, \qquad R_x(0)=1. \tag{4}
$$
Paired products have no linear exponential by parity and the derivative series converges locally on $x>0$. Formula (4) also works by subtracting two such measures, including negative atoms.

For the doublet rows enlarge **every** one of their 178 positive ordinates by an independent radius $.00171$ about its pinned centre and reflect. The smallest lower endpoint exceeds $.14$. Take the same inverse-quantile tails as in Round 12 starting at 48, of density $r(y)=\pi^{-1}\log(41959\,y/(2\pi))$. Each measure has a central unit before compensation. In the signed variant replace that unit in one row by $-1$ and a pair at $\pm\epsilon$, $\epsilon=10^{-34}$. Optional additional displacements on pairs at the first prescribed six height and above 100 sum to less than $10^{-34}$.

The interval replay bounds the contribution of all ordinary noncentral pairs by $10^5 x^4$ at $x=\epsilon/4,.01$. For the tail, $8((r(48)+1/(3\pi))/(3\cdot48^3)+48^{-4})<.001$ bounds the coefficient of $x^4$ by partial summation. The extra displaced pairs cost less than $10^{-28} x^4$ by $|R'_x(y)|\le16x^4/y^5$ for $y>0$ there. Thus, allowing a strict margin in the following bounds,

* At $x=\epsilon/4$ the regular row gives $1$ within $10^{-130}$. The compensated row gives $-1+2/85=-83/85$ within $10^{-130}$. A translated alternative, multiplying the Poisson kernel at $(d,t)=(x,x)$ by $2x$, gives central weight 1 and compensated cluster $-1+2(1/10+1/26)=-47/65$.
* At $x=.01$ both responses are within $.0011$ of 1. At **any fixed** positive scale the change $-2+2R_x(\epsilon)$ tends to zero as $\epsilon\downarrow0$. Even the original 152 measurements permit smaller $\epsilon$, since their perturbation reserve is then still sufficient. No prescribed microscopic separation for an arithmetic pair follows.

**Independent held-out arithmetic rows.** For $d=1.5$ write $K_{d,t}(y)=d/(d^2+(t-y)^2)$ per signed line atom. The [window replay](../checks/astra63_w20_r13_deg37_a5_and_scale_deriv_artin_check.py#L461-L572) compares each model row to the true completed log derivative at $2+it$. Its real part is
$$
 \log41959+\Re\psi(1.5+it/2)-\log\pi-
 \sum_{p^k\le M}\frac{\operatorname{tr}(\mathrm{Fr}_p^k)\log p}{p^{2k}}\cos(kt\log p)
$$
within $2(\log M+1)/M<.000473$ by comparison with the integer tail, $M=50000$. Use the [oriented prime encoding](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py#L216-L247) through that point, zero doublet invariants at 41959, trace recurrence $t_k=t_1t_{k-1}-t_{k-2}$ with $t_0=2$ elsewhere. The 5,133 codes were matched to the two-million input with digest `beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b`. This is an inherited orientation, not a fresh construction of the spin extension.

For $w=d+it$, the tail integral of the pair kernel equals twice the real part of
$$
 \sum_{k\ge0}(-1)^k(w/48)^m(r(48)/m+1/(\pi m^2)),\qquad m=2k+1.
$$
The integrated-density count error is at most $1/2$ and the pair kernel is decreasing above 48. Hence add half its endpoint value to the absolute error, plus $4(r(48)+1/\pi)2^{-61}$ after 30 terms, since $|w|<24$. Allow $10^{-25}$ for microscopic edits by bounded first derivatives. The resulting **model minus arithmetic** intervals cover the enlarged boxes, both signs and their infinite tails.

|$t$|First orientation|Second orientation|
|---|---|---|
|13|$(-.010,.010)$|$(-.010,.010)$|
|13.5|$(.040,.058)$|$(.038,.058)$|
|16.375|$(.059,.079)$|$(.054,.073)$|
|22|$(-.259,-.237)$|$(-.403,-.382)$|

In particular **one new scalar at 13.5 excludes both published box families**, regardless of how they are moved inside the boxes. These rows detect the rest of the fitted spectrum. They cannot be credited with distinguishing its central sign outside that restricted class.

### 1.5 S11 distinguishes three different screens [counterexample | independent_audit | class]

Take the [square-supported S11 row](astra63_w20_56pro_scouts_s01_s12_cherrypick_triage.md#L114-L120), $a_{n^2}=(-1)^{\Omega(n)}n$ and zero otherwise. The local denominator $1+pX^2$ gives $L(s)=\zeta(4s-2)/\zeta(2s-1)$ with a genuine simple pole at $3/4$ since $\zeta(1/2)<0$. We checked the following stronger screens separately.

* **Complex ring lift passes.** The proposed Laurent ring fails as recorded in [the scout audit](astra63_w20_56pro_scouts_s01_s12_cherrypick_triage.md#L210-L218). Nevertheless put $\ell(q)=\sum a_n q^n/n$. The elliptic function ring generated by $\wp(\ell),\wp'(\ell)$ for any complex lattice is a [ring lift in the stated sense](../coach_reviews/review_02_fable_20261212.md#L120-L141). Its regular intersection consists of constants. The one-pole residue pairing with $d\ell$ annihilates the principal parts. Every pole order from two on occurs, which fills the codimension-one relation space at every truncation.
* **Integral unit-leading generators fail.** Here is a direct argument avoiding a general local-factor recognition theorem. A lift generated over the integers at pole orders 2 and 3 with leading units gives a Weierstrass cubic. Choose the signs and successively subtract integral multiples of $xy,x^2,y,x$ from $y^2-x^3$. Order one is a gap, leaving an integral constant. The parameter $-x/y$ has an integral compositional inverse after choosing its leading sign. The normalized invariant differential agrees with $d\ell$ since it kills the same principal parts and has the same leading coefficient. For a singular cubic this residue statement follows on the normalization, where the dualizing differential at the node has opposite residues and the two function values agree, or at the cusp has a double pole, zero residue and no linear term in a regular local function. Hence multiplication by $p$ in this parameter is integrally conjugate to $F_p=\ell^{-1}(p\ell)$.
* At every prime the coefficients of $\ell$ below degree $p^2$ are $p$-integral, and its coefficient there is $-1/p$. In $\ell(F_p)=p\ell$ solve successively. Every coefficient of $F_p$ below degree $p^2$ is divisible by $p$ and the coefficient at $p^2$ is $-1\bmod p$, including $p=2$. The only denominator at this step multiplies $p^{p^2}$. Thus the reduction would have height two at every prime. A singular generic cubic gives multiplicative or additive type at almost all primes, of height one or infinite. For an elliptic curve take arbitrarily large good primes splitting in its 3-division field by Chebotarev. Then $a_p(E)\equiv2\bmod3$ by Frobenius on torsion. Height two forces $p\mid a_p(E)$ by the ordinary/supersingular criterion and then $a_p(E)=0$ by Hasse. This contradiction uses the particular good recurrence. It does not extend to the [nodal exceptions](ACTIVE_ERRATA.md#L35-L37).
* **First-prime excess alone fails.** In unitary normalization the function is $L(s+1/2)=\zeta(4s)/\zeta(2s)$ with the indicated pole moved to $1/4$. Every first trace is zero. Substitution in the clipped positive excess of Round 12 (9) with quaternionic correction $-1/2$ gives zero even at the central node. Its hypotheses, including the arithmetic functional equation and spectral location, are violated. In contrast the actual normalized trace of every Frobenius square is $-2$. A finite-image doublet cannot have this mean. The Frobenius–Schur indicator of an irreducible is $0,\pm1$, and two lines have nonnegative sum. Chebotarev identifies the square average with that indicator. Thus a **square consistency check** detects the counterfeit, while just using $-1$ in place of $-1/2$ inside the clip still misses it.

The [finite tests](../checks/astra63_w20_r13_deg37_a5_and_scale_deriv_artin_check.py#L820-L879) invert the logarithm through degree $p^2$ at $2,3,5,7$. The all-prime argument is independent of these examples.

### 1.6 A logarithmic improvement to the projected Green budget [implication | unchecked | class]

**PROVED-FULL, without ERH.** Take the exact hypotheses, strip $\mathcal S$, aligned cube and notation of [Round 12 (4)–(7)](astra63_w20_r12_online_artin_erh_and_green_tube.md#L161-L241). In particular use a genuine even binary icosahedral doublet with fixed twist, seed pole $\rho$ of order $j$ at $\beta=\Re\rho>1/2$, $B$ the supremum of pole real parts, and failure on one end in the form $\sum_{R\le\Im\lambda<2R}J_\lambda^2\ll R^{2\beta-1-\eta}$ for $\eta>0$. Here $J_\lambda$ sums the absolute Laurent coefficients of order $-l$ with weights $\max(4,\log(1+|\Im\lambda|))^{l-1}$. Conjugate for the other end. Let $q=p^k$ run through the selected aligned levels, $\mathcal D_q$ the **unscaled** primitive numerator mean minus $P_p(p^{-s})L(s)$, with $P_p$ the good Euler denominator, and $L_q=\log q$. Locally $w=s-\rho$. For each fixed $r\ge0$ put
$$
 F_{q,r}(w)=\frac{(-1)^r w^{j+r}}{(j)_r}\,\partial_s^r\mathcal D_q(s),\quad
 n=j+r-1,\qquad (j)_r=j(j+1)\cdots(j+r-1).
$$
Use the empty product at $r=0$. The original projection is $F_{q,0}$. On a disk $|w|\le R_0$ in the strip with no other pole, let $Z_{q,r}=\sum_{F_{q,r}(a)=0}\log(R_0/|a|)$ over interior zeros with multiplicity. Then, whenever $R_0>2(B-\beta)$,
$$
 \boxed{Z_{q,r}\ \ge\ n\log\log q+n\log(R_0-2(B-\beta))-\log(n!)+o(1).} \tag{5}
$$
At an attained rightmost pole every sufficiently small fixed disk works. Green monotonicity transfers this lower bound to the larger slit domain in Round 12 (7) containing the disk. In particular for $j\ge2$ its original zero-charge term must pay at least $(j-1)\log\log q-O(1)$ **before division** by $\log q$. For $j=1$ the first derivative pays at least $\log\log q-O(1)$ in its own budget. Neither is a positive power saving.

**Germ input.** By Round 12 (5), the entire principal part of $\mathcal D_q$ on the strip agrees with that of
$$
 (q^{1-2s}P_p(p^{s-1})-P_p(p^{-s}))L(s).
$$
Consequently $F_{q,r}(0)$ tends to the same nonzero constant for every fixed $r$. All Taylor coefficients through degree $n$ stay bounded. Terms of degrees $j$ through $n$ vanish, since the analytic remainder has no negative powers after differentiation. The first $j$ depend on only finitely many derivatives of a decaying multiplier and a fixed germ. In contrast the next coefficient is uncontrolled. The compact bound $|F_{q,r}|\le q^{B-\Re s+o(1)}$ follows from (6) of Round 12 by Cauchy on the exponentially normalized function $q^s\mathcal D_q$ off the poles, paying only fixed powers of $\log q$, and the maximum principle on the regularized functions.

**Proof of (5).** Normalize $f(w)=e^{L_qw}F_{q,r}(w)/F_{q,r}(0)$. On the disk $f(0)=1$ and $\log|f|\le M_q=(B-\beta+o(1))L_q$ with $M_q\ge0$. Write $f=I e^A$ with $I$ the disk Blaschke product over these zeros normalized by $I(0)=1$, and $A(0)=0$. Its boundary modulus is $|I|=e^{Z_{q,r}}$. Thus $\Re A\le M_q$ and $|A'(0)|\le2M_q/R_0$ by the half-plane Schwarz lemma. Each fixed higher Taylor coefficient of $A$ is $O(M_q)$ by the same real-part bound. One may use inner radii tending to $R_0$ to avoid boundary zeros. From the bounded germ coefficients,
$$
 [w^n]I = \frac{(L_q-A'(0))^n}{n!}+O_n(L_q^{n-1})
$$
for $n\ge1$, with constants depending on the fixed disk and seed. Every other term either uses a bounded positive-degree coefficient of $F_{q,r}/F_{q,r}(0)$ or consumes two or more degrees for one $O(L_q)$ factor. Now $|[w^n]I|\le e^{Z_{q,r}}R_0^{-n}$. Taking logs proves (5). At $n=0$ it asserts just nonnegativity.

**Unattained supremum.** One can still obtain the derivative result on a disk about a fixed pole sufficiently near $B$. Start with the original failure strip, take a fixed radius fitting there about every point with real part sufficiently close to $B$, and then choose such a pole with $2(B-\Re\rho')$ smaller than the radius. Use the order of this new pole. Avoid boundary poles by a small radius change. Clear the finitely many other poles on this disk by a fixed polynomial normalized to one at the new centre, after differentiating. Their leading coefficients are nonzero for sufficiently large $q$ by the same principal-part identity. Thus clearing creates no zeros at those points. The bounded Taylor coefficients used in the proof persist, although their vanishing need not. This statement concerns the disk with those poles cleared. It does not replace the slack of a different original seed by zero.

**Sharpness for the jet and envelope data.** At $\beta=B$ prescribe a bounded germ $J_q(w)$ through degree $j-1$ with constant tending to a nonzero limit. Set
$$
 \mathcal D_q^{\rm mod}=w^{-j}e^{-L_qw}
 [e^{L_qw}J_q(w)]_{\le j-1}.
$$
It has precisely the required principal part and satisfies the compact envelope, including after any fixed differentiation and regularization. Its $F_{q,r}$ is exponential times a degree-$n$ polynomial whose constant is $J_q(0)$ and leading coefficient is $J_q(0)L_q^n/n!+O(L_q^{n-1})$ for $n\ge1$. Rescaling $w$ by $1/L_q$ gives a nonzero limiting leading coefficient and constant. All roots are then of size comparable to $1/L_q$, and their product gives **equality up to $o(1)$** in (5) for $B=\beta$. The same example works simultaneously at each fixed derivative order. It specifies neither a twist family nor an Euler product.

### 1.7 Calibrating C1 and inverting signed shifts [implication | unchecked | class]

**Actual compulsory signal.** In the [C1 prime family](../coach_reviews/review_03_gpt_20261212.md#L11-L49), let $b_\chi$ now denote the companion doublet, $G_\chi$ the ten and $H_\chi$ the spin six. Use a B-type sighting at the fixed $\rho$, namely a pole of the first doublet of depth $l\ge1$ and $H_\chi(\rho)\ne0$. Entireness of the ten times the first doublet, and of the product of both doublets with the six, forces $\operatorname{ord}G_\chi\ge l$ and $\operatorname{ord} b_\chi\ge l$. In particular $G_\chi b_\chi$ has order at least $2l$.

Use exactly C1's reciprocal polynomial $M_\chi$, square-root conductor $Q_\chi$, Gaussian parameter $A=1+\kappa_0\log X$, regular horizontal edges and $u$ interval. Write
$$
 P_\chi(u)=M_\chi\sum_{\lambda}\operatorname{Res}_{z=\lambda-\rho}
 \frac{b_\chi(\rho+z)(Q_\chi e^u)^z e^{Az^2}}{z}
$$
over actual companion poles between those edges. Include all higher Laurent terms. By the **approximation step** of C1, outside $O(X^{1+2(1-\beta)+\epsilon})$ exceptions, every such sighting has $P_\chi(u)=1+O(X^{-\eta_1})$ for some $\eta_1>0$, uniformly on the stated interval. The kernel at zero contributes nothing. This uses more than the subsequent lower bound on the number or proximity of poles.

For each prime and fixed helper chart choose one such nonexceptional witness per represented frequency on the large prime-order subgroup. Let $\mathcal B$ be that list, $s=|\mathcal B|$, and
$$
 f(v)=\sum_{\chi\in\mathcal B}P_\chi(0)\chi(v),\qquad S f(v)=f(\ell v),\qquad
 D_\ell=2\ell^\rho I-S-\ell^{2\rho-1}S^{-1}
$$
with $\ell\ge2$ prime to the modulus. This uses the split-helper polynomial of S09 as a defined test. Using it as a split Euler operator requires the splitting hypothesis. These probes use the actual residues. Translation is on units. No translation in $u$ by an unlicensed $\log\ell$ is used. At 1 the identity mode sees $s+O(sX^{-\eta_1})$ and every translate costs at most $s(1+O(X^{-\eta_1}))$. Consequently
$$
 |D_\ell f(1)|\ge s\big(2\ell^\beta-1-\ell^{2\beta-1}-O(\ell^\beta X^{-\eta_1})\big). \tag{6}
$$
The left side is comparable to $s\ell^\beta$ for growing $\ell$. This proves a calibrated lower bound for **selected witnesses**. Selection is a nonlinear operation. It is essential to specify it when asking for the upper bound. This construction does not establish a lower bound for a prescribed unselected additive probe.

**General signed probes.** The [S09 failure](astra63_w20_56pro_scouts_s01_s12_cherrypick_triage.md#L210-L218) is internal. The scalar values $(1/2,13/8,13/8)$ give $-43/48<5/12$ on a complete three-cycle. For an arbitrary probe that commutes with translating the measured row, set $r_\pm=\ell^\rho(1\pm\sqrt{1-1/\ell})$. Then
$$
 D_\ell=r_+(I-S/r_+)(I-r_-S^{-1}),\qquad
 f(1)=\frac1{r_+}\sum_{a,b\ge0}r_+^{-a}r_-^b(D_\ell f)(\ell^{a-b}). \tag{7}
$$
Here $|r_+|>1>|r_-|$. The absolute coefficient sum is exactly $(2\ell^\beta-1-\ell^{2\beta-1})^{-1}$, also sharp as a uniform inverse bound by the constant row at real $\rho$. Restricting to $0\le a,b\le J$ costs at most that sum times $(|r_+|^{-J-1}+|r_-|^{J+1})\|D_\ell f\|_\infty$. Thus a polynomial sup bound $X^C$ and $\ell=X^{\lambda+o(1)}$ allow an $o(1)$ error with fixed $J$ satisfying $\lambda(1-\beta)(J+1)>C$. There are at most $2J+1$ different translates. This repairs the projection algebra with a quantitative hypothesis on the available shifts. A fixed signed functional with no translated data need not meet it.

**Why the arithmetic upper bound matters [counterexample | unchecked | class].** As a local model set $w=s-\rho$, $\delta=X^{-3}$,
$$
 a=(w-\delta)/w,\quad b=w/(w-\delta),\quad
 G=w(w-\delta),\quad H=1 .
$$
Then $Ga,Gb,Hab$ are $(w-\delta)^2,w^2,1$. At the companion pole the residue in $P_\chi$ with model $M_\chi=1$ is exactly $\exp((\log Q_\chi+u)\delta+A\delta^2)=1+O(X^{-3}\log X)$. The distance charge is $\gg\log X$. One can repeat this on any allowed list of labels while preserving these local orders and the residue approximation. Formula (6) then grows with the list. This tests the C1 conclusions and shift constraints alone. It does not realize the reciprocal polynomial, Euler products or the reciprocal charts of a genuine family. In particular neither these individual poles nor their Green charges are zeros of the projected function in (5).

### 1.8 Check coverage [theorem | unchecked | finite_test]

Run the [standalone verifier](../checks/astra63_w20_r13_deg37_a5_and_scale_deriv_artin_check.py) with `python3 -Bu CHECKER --selftest --checkpoint NEW_DIRECTORY`. For an interrupted run add `--resume` using the same directory. The slow prime-class, moment and triangular-sum files have expected SHA-256 checks. A damaged partial file fails closed. The optional `--base CSV` checks the embedded oriented spin prefix against the authenticated table. No project code is imported. The script uses Python 3.12, python-flint 0.9.0 and NumPy 2.5.5 on a little-endian host.

The checkpoint replay with the authenticated base and the fresh reconstruction both exited zero. The [mutation suite](../checks/astra63_w20_r13_deg37_a5_and_scale_deriv_artin_check.py#L943-L991) rejected **73/73** distinct changes. They comprise 24 altered local coefficients tested against Newton recurrence, five altered degree-37 multiplicities, 18 deleted jet coefficients, eight reversed shift signs, four forced height-one reductions, five wrong scale weights, two missing ordinates and seven changed prime codes. The last nine are custody checks. The analytic contour, regional zero charge, full tower and large-family arguments are paper proofs. In development a directly iterated complex phase gave excessive interval widths. Direct recentering every 16 steps fixed this. An initial combined replay also found a name collision between the subgroup vectors and the integration line. The final script separates them.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**List A.** Each conclusion here names its missing input. No new universal Artin, Dedekind or ERH proof follows.

### 2.1 The four conditional clearances [implication | unchecked | class]

Assume Dedekind ERH. In fact line support for the zeros of the entire ordinary $P$ at 41959 suffices here. This follows from the quotient of the two field zetas under ERH. The tests in §1.3 are now nonnegative at all zeros. A zero of multiplicity $p$ at the centre of the test costs $p$. At indices $3,5,15,64$ the totals below two give $p\le1$. The base zeros are simple. By §1.1 **all 30 remaining quotients are regular at all eight signed points**. In (3) the corresponding bound for the weighted excess at 41959 is $.081122$. At indices $1,2,7$ the bound $p\le2$ removes the order-three possibility for $P$ but leaves OA-24, including pole depth two for $R$. At 4 both possibilities remain. For an unconditional upgrade one needs to bound off-line contributions or certify a nonzero value or tilted first derivative there. None of the positive tests assumes that the two triplet functions separately have positive zero measures.

### 2.2 What an actual scale measurement would prove [implication | unchecked | class]

Assume Dedekind ERH for the genuine 41959 packet. By [Round 12 §2.2](astra63_w20_r12_online_artin_erh_and_green_tube.md#L282-L299) the ten has order one and either doublet has order $-1,1$ or 3. All zeros of $G,Y$ are on the line. By the [escape and six census](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L12-L30), no other $G$ zero lies through $.08$. Otherwise it would give a pole of the virtual $H^2/G$ in that range, where the six $H$ has no noncentral zero. Use the [measured $K_{1.5,0}$ mass](astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate.md#L204-L225) below 33 for $G$. For $|y|\ge h$, (4) is bounded by
$$
 \frac{4(h^2+2.25)}{1.5h^4}x^4\,K_{1.5,0}(y).
$$
It follows that $1\le{\cal R}_G(x)\le1+5\cdot10^6 x^4$. For the twelve the Poisson mass is below 50 by adding the doublet bound $\log41959+\psi(1.5)-\log\pi+4$ from absolute convergence at 2. Thus at $x=.01$:

* A certified $A_Y(x)<.95$ **forces** a central pole. A regular doublet would give a central order at least two for $Y$.
* A value $\ge.95$ with a central pole forces a **noncentral pair of $Y$ below .036**. Indeed then $Y$ has central order zero, but $\mathcal R_Y(x)\ge1.95$. The same comparison with $h=.036$ and mass 50 gives strictly less.

The precise remaining tests are a true oriented scale derivative and, in the high branch, a short exclusion interval for the twelve. The box comparison in §1.4 supplies neither. The scale limit gives the actual order by dominated convergence but has no uniform convergence speed over the compensating models.

### 2.3 Quantitative gap to $4/5$ [implication | unchecked | class]

Write $d_0=1-\beta$ and $a_*=3-2.4e^{-.26096/8}=.677024894143658\ldots$. Use the [published-component concentration result](astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate.md#L316-L338) and [C1](../coach_reviews/review_03_gpt_20261212.md#L11-L49) near $\beta=.8$. Here $6d_0<1+a_*$ and $2d_0<a_*$. For every $a<a_*$ sufficiently close, failed escape forces $\gg X^{1+a}/\log X$ distinct B-type sightings along infinitely many blocks, counted by restriction and a fixed finite list of charts. The C1 exceptions can be removed with a smaller choice of margin. Fixed helper inversions and union over charts cost only a bounded multiplicity. Use the chosen representatives of §1.7.

For $\ell=X^{\lambda+o(1)}$ admissible in each row define
$$
 \mathcal M_\lambda(X)=\sum_{q,\text{chart}:s>0}\frac{|D_\ell f(1)|^2}{s}.
$$
By (6) and the matching triangle upper bound this is comparable, up to subpower factors, to $X^{2\beta\lambda}\sum s$. Thus the missing upper estimate must **retain the witness selection** or dominate its effect. It cannot be deduced by simply multiplying by the shift polynomial, which gives equally large values in the local model. A power bound strictly below $1+a_*+2\beta\lambda$ for the exponent of this sum, uniform for each required fixed helper list, would contradict failed escape. This is an exact cost comparison for this statistic. It is not a necessity claim for other methods.

In the [S09 exponent convention](astra63_w20_56pro_scouts_s01_s12_cherrypick_triage.md#L161-L165), suppose the upper exponent is $10d_0+\lambda(\kappa d_0+\theta)-\delta$. At $4/5$ the strict condition is
$$
 \delta+\lambda(1.6-.2\kappa-\theta)>1-a_* . \tag{8}
$$
For $(\kappa,\theta,\lambda)=(2,1,1)$ the missing extra saving exceeds $.12297510585634\ldots$. Equivalently at $\delta=0$ and the other indicated costs one needs $\theta<.877024894143658\ldots$ or $\lambda>1.6148755292817\ldots$, each changed separately. The nominal zero-saving endpoint $.80878393613\ldots$ is itself conditional. Equality in (8) gives no power margin. The new logarithmic charge in (5) is too small to pay this cost. A direct use of Round 12 (7) would instead require the signed boundary deficit plus projected zero charge to exceed $(B-\beta)\log q$ by a fixed multiple of $\log q$ on the **same** projected function. No such estimate is proved. The preprint-independent endpoint $.832297510585634\ldots$ is unchanged.

## 3. HUNCHES & UNEXPLORED BRIDGES

* **HUNCH [conjecture | unchecked | instance].** For the first base zero at 41959 try the tilted derivative directly with an absolute tail subtracted in narrow dyadic intervals, then optimize a linear combination of the first two Cauchy kernels. The current prime horizon only reaches the weaker positive test. A feasibility estimate should precede any larger sieve.
* **HUNCH [conjecture | unchecked | class].** Test a mixed estimate with witnesses selected by a second short mollifier rather than by inspecting a pole. The decisive issue is how many nonwitnesses it admits with uncontrolled complex phase. A majorant of cardinality alone loses the calibration in (6).
* **HUNCH [conjecture | unchecked | instance].** In a new line fit impose 13.5 and 22 together, since their residuals have opposite signs, then minimize the distance of a twelve zero to the centre under both orientation constraints. A new fit would test the information loss in §2.2.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**Proposed errata only.** No tracked ledger was edited. Each row states the scope of the failed inference.

|Proposed key|Inference tested|Result|
|---|---|---|
|`astra_l2_r13_involution`|Genuine self-square tests extend to the involution-only virtual square.|**REFUTED [counterexample \| unchecked \| class]** by $W$ and $V\bar V=4V$ in §1.1. Even $x=y$ leaves $W$.|
|`astra_l2_r13_holdout`|The published 152-equation solution boxes can absorb a height-13.5 Poisson observation.|**REFUTED [counterexample \| unchecked \| instance]** for both rows, by gaps above .038 in §1.4. It remains possible to move outside those boxes.|
|`astra_l2_r13_S11`|A complex rank-one lift or the clipped first-prime excess detects the square-supported counterfeit.|**REFUTED [counterexample \| independent_audit \| class]**. The integral lift and the independent square-mean test do reject it.|
|`astra_l2_r13_charge`|A fixed number of germ derivatives forces order-$\log q$ Green zero charge from the scalar envelope alone.|**REFUTED [counterexample \| unchecked \| class]** by the simultaneous exponential-polynomial model. The C1 poles are on other functions.|
|`astra_l2_r13_shift`|Interior leakage disappears on any full signed orbit, or C1 calibration alone saves a power in the selected mean.|**BARRIER [counterexample \| unchecked \| class]**. The three-cycle leaks. Inverting it needs translates. The calibrated mean still scales with the number of witnesses.|

## 5. DO-NOT-REDO & KILL CRITERIA

* If only base simplicity is established, test $d=0$ and $j=1,2$ before pursuing an auxiliary tower. If the argument also works on $W$, it has missed an arithmetic input.
* If a tilted derivative excludes multiplicity two, stop the degree-37 computation there. Do not infer nonvanishing of $P$ from that derivative.
* If a central detector uses a fixed positive scale, require a spacing estimate or retain the near-pair branch. If a new fit stays inside the Round 12 boxes, test 13.5 before further optimization.
* If only the opposite channel has large charge, require a transfer to the actual projected function. If a selected mixed estimate pays at least the full cost in (8), it cannot cross $4/5$ by this comparison.

```yaml
completion_record:
  proved: "[theorem | unchecked | instance] All 3481 A5 pairs are regular through height 56 for 136 and 49 for 536. Both published 41959 boxes miss height 13.5. [implication | unchecked | class] At a rightmost seed under failed escape the projected derivative of fixed order r pays at least (j+r-1) log log q minus a bounded term in Green zero charge."
  open_assumptions: "Dedekind ERH for four 41959 base-zero clearances, the true central derivative and near-pair test, and the selected mixed upper estimate remain open."
  hunches: "Optimize a joint value and derivative kernel at the first 41959 base zero."
  refuted: "Genuine squares extending to the involution square, both published boxes fitting height 13.5, and fixed jets alone forcing power savings."
  do_not_redo: "Test OA-24 first. Keep the near-pair branch at fixed scale. Count charges on the projected function."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — two complete finite windows and a sharp local zero-charge estimate."
  audit_needed: "Check local conductors, tilted derivative errors, shifted Weil signs, moving boxes and the Blaschke argument."
  next_attack: "Certify multiplicity below two for the ordinary six at the first 41959 base zero."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_r13_deg37_a5_and_scale_deriv_artin.md bf0487110a61dcab20ccefebcff8dab99b91e0fdf2b0cd1c01f357cd85b928e5"
    verifier: "attacks/checks/astra63_w20_r13_deg37_a5_and_scale_deriv_artin_check.py a7b991f04e1bdc9e2a6ddc8ec1e6fc8f397851dfbfa877d1b6b0eafbea7adcae"
    inbox: "wiki/inbox/20261213-024101_astra63-w20_r13-deg37-a5-artin_a7df.md 73d88fd919ca4a7cc56c234971a4c4eb0a2bfa0bc33177881aa4f998dd9fa20f"
```
