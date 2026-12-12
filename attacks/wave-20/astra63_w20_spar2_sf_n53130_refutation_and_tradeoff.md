# Short Hecke frames, round 2: the exact cap fails, and where the real obstruction ends

**Verdict.** At the committed Frey triple $121+48234375=48234496$ of conductor $53130$, every isolator needs height **at least 528**, versus the proposed 118. This is a failure of **targeted** SF, hence of deleted-frame SF, universal SF and the uniform signed-cell sufficient inequality. At the wider $M_1=\lceil N^{4/3}\rceil$ even **height two** fails. These are lower bounds on the height, not claims to have found optimal operators. No finite test can reject an unspecified $N^{o(1)}$ allowance.

There is also an infinite obstruction: at either endpoint of the exponent budget, **even a fixed polylogarithmic allowance is insufficient** on the full even Frey family. In the other direction, a Fricke-transform argument gives $D_f(M)\gg_\epsilon M N^{-\epsilon}$ for every deleted space once $M$ exceeds an explicit $N^{1+o(1)}$ threshold. This includes the wide window, not in general the original constant-times-index window. It controls real separation, not integral lifting.

**Scope.** Empirical levels: only prime levels below 120 (largest with a target 113), and the seven explicitly authorized conductors above 800. They comprise **15** committed rows, not seven: I included every match in [Wave 19 Part 2, §2](../wave-19/astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L43-L71). No inspection, computation, selection, scoring or tuning on **any** level in $[120,800]$. Cusp widths, Fourier indices and finite-field primes are not levels. The new verifier neither recurses into modular spaces at divisors of the seven conductors nor imports a prior census. H4 stays sealed. No proof-assistant run.

## 1. The counterexample and its exact scope

Let $I=\prod_{p\mid N}(p+1)$, $D=\dim S_2(\Gamma_0(N))$, $B=\lfloor I/6\rfloor$, $M_0=\max(2B,4D)$, $K_0=\lceil\sqrt{M_0}/2\rceil$. Write $a=(a_n(f))_{n\le M}$, $S_f(M)=\|a\|_1$, $V$ for the real coefficient span of the entire complement of the normalized rational newform $f$ (all other newforms and **all** old copies), $\Lambda=V^\perp\cap\mathbb Z^M$, $D_f(M)=\operatorname{dist}_1(a,V)$. Let $t_f(M)$ be the least sup norm for $u\in\Lambda$ with $au\ne0$. For $M\ge B$,
$$
 r_M=\gcd(a\Lambda)=m_f,\qquad m_f\le |au|\le D_f(M)\|u\|_\infty\le S_f(M)\|u\|_\infty.
$$
Here $m_f$ is the **optimal** modular degree, not the degree to the displayed Frey model. For the last two inequalities subtract any $v\in V$, then take $v=0$. Equality of $r_M$ and the degree uses more than duality:

* Use the integral, unital, full Fourier Hecke image on $S_2$, not its new quotient or good-prime subring. The additive span of $T_n$ is a ring by Hecke multiplication, including $T_{p^e}=U_p^e$ for $p\mid N$. The complement is stable: at an added prime the two translates form the full $U_p$ block. If $T=\sum u_nT_n$, then $a_1(Tg)=0$ on this space implies $a_j(Tg)=a_1(TT_jg)=0$ for all $j$. Hence $T=(au)e_f$. This direction alone gives the divisibility needed for rejection.
* The first-coefficient pairing is perfect over $\mathbb Q$ by commutation and coefficient separation. The order is finite free (use its faithful action on cuspidal modular symbols modulo torsion). Its integral dual consists of forms with integral coefficients. Integrality through $B$ implies integrality everywhere: clear a minimal denominator, reduce at any prime dividing it and apply congruence Sturm. Thus the first $B$ operators already span integrally. The least positive response is the denominator of $e_f$ in the full image. Equivalently the integral coefficient lattice projected to $f$ has coordinate group $(1/r_M)\mathbb Z$; the gluing quotient by the two saturated summands is cyclic of exponent $r_M$ since $a_1(f)=1$.
* [Agashe–Ribet–Stein, Theorem 2.2](https://wstein.org/papers/ars-congruence/current.pdf) identifies this exponent with the optimal elliptic modular degree at every prime whose square does not divide the level. Here this covers **every** prime, including 2 and every bad prime. No multiplicity-one assertion for an arbitrary higher-dimensional quotient is needed. See also [round 1, §4.1](astra63_w20_short_hecke_frames_and_congruence_crucible.md#L217-L225).

At ID 21 the verifier independently gives
$$
 S_f(55296)=2991530,\qquad 118 S_f=353000540<1579253760=m_f,
 \quad 4.4737<\frac{m_f}{118S_f}<4.4739.
$$
Thus every short vector also lies in $a^\perp$. This is a proper hyperplane of the kernel by Sturm. For an integral dual obstruction, extend the integral functional $a/m_f$ on the primitive lattice $\Lambda$ to $z\in\mathbb Z^M$; $w=z-a/m_f\in V$, $z\notin V$ and $K_0\|z-w\|_1<1$. One need not store a basis of a 55,296-dimensional box to certify this.

**Signed cells.** With [round 1's $H,F,G,U$](astra63_w20_short_hecke_frames_and_congruence_crucible.md#L421-L436), take $b=\operatorname{proj}_{V^\perp}a^t\ne0$. Character orthogonality gives $b^t\int_H G\,b=4\pi^2\sum_{u\in\Lambda,\,\|u\|_\infty\le K_0}(b^tu)^2\prod_n(K_0+1-|u_n|)=0$. In the central cell every box frequency has cosine at least $\cos(\pi/4)>0$; the unit frequencies already give a positive definite matrix and the cell has positive Haar mass. The signed difference is **strictly negative on this direction**. This does not reverse the small-orbit positive tests or disprove the assertion on an individual irreducible orbit alone.

## 2. Exact checks on both windows

There are no elliptic fixed points on these seven curves $X_0(N)$: 2 kills order three and a prime $3\bmod4$ kills order two. Thus $D=1+I/12-2^{\omega(N)-1}$. All roots and ceilings are checked by integer inequalities.

```text
N       I       D      B      M0    K0       M1
1110    2736    221    456    912   16    11493
1218    2880    233    480    960   16    13008
2534    4368    361    728   1456   20    34547
2730    8064    657   1344   2688   26    38155
4290   12096    993   2016   4032   32    69707
39270 124416  10337  20736  41472  102  1334795
53130 165888  13793  27648  55296  118  1997346
```

$S_i=S_f(M_i)$ and $L_i=\lceil m_f/S_i\rceil\le t_f(M_i)$. The column $J$ is the measured period-lattice index divided by $5040^2$ (§3). IDs and summands are [hard-allowlisted](astra63_w20_spar2_sf_n53130_check.py#L22-L85); ID 9 is $37+32768$, ID 11 is $343+59049$.

```text
ID     N         m_f  J       S0       K0*S0   L0         S1  L1
 3  2534       49500  2    14219      284380    4    1580011   1
 9  1110       49280  2     9491      151856    6     400141   1
10  1110        1728  4     7753      124048    1     338033   1
11  1218      120960  2    10675      170800   12     506220   1
15  2730      430080  2    36624      952224   12    1904690   1
16  2730        8192  2    31750      825500    1    1627458   1
17  2730        6912  6    36910      959660    1    1924588   1
18  4290     1161216  2    68388     2188416   17    4730047   1
19  4290      168960  2    55944     1790208    4    3898261   1
20  4290       13824  6    70512     2256384    1    4859995   1
21 53130  1579253760  2  2991530   353000540  528  622718744   3
22 53130     3833856  4  3165104   373482272    2  658698774   1
23 39270    18579456  6  1920636   195904872   10  338108490   1
24 39270    61501440  2  2073936   211541472   30  365041224   1
25 39270     1327104  6  1912438   195068676    1  338214862   1
```

This test alone rejects original ternary height in **10/15** rows, original $K_0$ in **1/15**, wide heights one and two in **1/15**. All other entries are **unresolved by this test**, not passes. Neither the exact large-level LP nor a positive lattice lift was used.

For ID 21 the first Fourier lengths satisfying the **necessary** condition $K S_f(M)\ge m_f$ are as follows. Prefix monotonicity and the two adjacent sums certify the cutoffs, not sufficiency. [Continuation through four million coefficients](astra63_w20_spar2_sf_n53130_check.py#L801-L838).

```text
K rule           first M     S(M-1)       S(M)
ceil(sqrt(M)/2)   117683      9181622      9182126
118               151527     13383437     13383897
3                1784253    526417671    526418423
2                2342058    789626409    789627321
1                3729545   1579253448   1579253916
```

## 3. Independent optimal-degree calculation

This is not a replay of a table product. It uses neither the earlier quaternionic eigensolver nor a precomputed isogeny class. The asserted degree enters only as a comparison after reconstruction. Standard inputs are modularity, newform Atkin–Lehner theory, the [semistable Manin constant theorem](https://arxiv.org/abs/1703.02951) and the Mazur–Kenku rational cyclic isogeny classification (see [González-Jiménez–Najman, Theorem 2.1](https://arxiv.org/pdf/1609.02515)).

### 3.1 Signed model and all coefficients

Choose the even $B'$ and one odd $A$ from $a,b,-a-b$, reversing both signs if necessary so $A=3\bmod4$. Every row has $32\mid B'$. The raw model $y^2=x(x-A)(x+B')$ has minimal equation
$$
 Y^2+XY=X^3+((B'-A-1)/4)X^2-AB'X/16
$$
via $x=4X,\ y=8Y+4X$. Minimal $c_4=A^2+AB'+B'^2$ is a unit at each bad prime, and $\Delta=(ab(a+b))^2/256$. These models are semistable of precisely the stated conductor. At 2 the tangent cone splits iff $(B'-A-1)/4$ is even. At odd bad primes the sign is the quadratic character of (double root minus simple root). Thus $|a_{p^e}|=1$ at all bad primes. **Do not** transfer a good-reduction point count through a ramified twist at 2. The raw roots and $0,a,a+b$ differ by translation and possibly simultaneous negation, so at odd good primes the two traces differ by at most a quadratic sign; the recurrence transports this to absolute values at every power. At ID 21 the signed roots are $0,-121,-48234496$.

[Trace computation](astra63_w20_spar2_sf_n53130_check.py#L87-L207). For an odd good prime use direct character sums or exact Hasse-interval elimination. For $b'=x(x-A)(x+B')\ne0$, $(b'x,(b')^2)$ lies on the monic twist with roots $0,b'A,-b'B'$, of order $p+1-\chi(b')a_p$. All possible orders are multiples of four. Baby and giant steps list **all** multiples $4j$ in the interval killing the point, retaining repeated residues. Intersect the trace sets, stop at a singleton, or fall back to a direct count. The true order is never removed by Lagrange. Signed prime-power recurrence and multiplicativity then give all indices. Self-test compares this method, direct counts and the alternate roots at odd good primes below 487 on every row. No primality or curve-order guess is accepted.

### 3.2 Periods, not a choice of optimal model

Write $\omega=2\pi i f(z)\,dz$, $\Lambda_f$ for its lattice of closed periods. The connected kernel of the optimal Jacobian quotient gives surjection on integral first homology; the Manin constant is one up to sign, so $\Lambda_f$ is the optimal Néron lattice. A rational isogeny to the Frey curve $F$ may be chosen cyclic by removing a multiplication factor. Its degree divides $H=5040$: the 2-part divides 16, and if its odd part is $h$, the dual and full rational two-torsion on $F$ give a cyclic rational $2h$-isogeny from $F$. Even cyclic degrees are at most 18, so $h\mid 3^2\cdot5\cdot7$. The multiplier of minimal differentials is integral and divides the degree by duality. Hence $H\Lambda_f\subseteq\Lambda_F$. No guess about the optimal curve or differential multiplier is made.

For raw roots $l<m<r$ the minimal rectangular lattice of $F$ has real and imaginary lengths $2\pi/\operatorname{AGM}(\sqrt{r-l},\sqrt t)$ with $t=r-m,m-l$, respectively, by the real elliptic integrals and the factor two on minimal differentials. We round only **closed** periods scaled by $H$ in these units.

[Exact integer transforms and period pairing](astra63_w20_spar2_sf_n53130_check.py#L211-L396). Label a coset with bottom row $(c,d)$ by $s=(c,N)$ and $j=d/c\bmod q$, $q=N/s$. This parametrizes all cosets by CRT. For $g$ in this coset, $g\left(\begin{smallmatrix}q&-j\\0&1\end{smallmatrix}\right)$ is an Atkin–Lehner matrix at $q$. Thus the edge $g\infty\to g0$ has integral $P(g)-P(gS)$, with $S:z\mapsto-1/z$ and
$$
 P(g)=\prod_{p\mid q}(-a_p)\sum_{n\ge1}\frac{a_n}{n}\exp(2\pi i n(j+i)/q).
$$
Split at $gi=gSi$. The transform computes all $j$ simultaneously by folding $n$ modulo $q$. Squarefreeness gives one cusp per $s$. Fix a star of edges from cusp 1 to every other cusp; add the path to the start and subtract the path to the end. The corrected edge vectors $v_g\in\mathbb Z^2$ generate exactly the scaled lattice, since the edges generate the cycles of the compactified Farey triangulation and the tree corrections telescope. The verifier checks every reverse edge and every oriented triangle, using $R:z\mapsto1/(1-z)$.

If $J_0$ is their lattice index in $\mathbb Z^2$, then
$$
 m_f=\frac{\left|\sum_g\det(v_g,v_{gR})\right|}{6J_0}.
$$
Indeed, replace the integration map to its own period torus by the piecewise affine map with corrected edge increments. They induce the same periods on closed paths, hence the same degree (the torus is aspherical). Each triangle contributes half a parallelogram and occurs three times. Divide by the actual fundamental area $J_0$, not by the area of the Frey model. To compute $J_0$, combine columns to a vector whose first coordinate is the gcd; the gcd of its determinants against all generators is the index by first-coordinate elimination. At ID 21 the absolute area numerator **after dividing by six** is $80231144620032000$, $J_0=50803200$.

### 3.3 Explicit rounding proof

All arithmetic uses fixed integers at scale $P=2^{190}$, rational bounds, or exact ring operations. Here are conservative absolute error budgets for the accepted range $q\le53130$:

1. The alternating Machin intervals certify $\lfloor P\pi\rfloor$. The arguments of the two exponential steps have modulus $<7$ and error $\le3/P$. Through degree 108 the Taylor tail is $\le2\cdot7^{109}/109!<1/P$. At each term the multiply and divide round by $<4/P$ in complex modulus; a propagated error grows in total by at most $e^7$ (subsequent denominators dominate factorials). Including argument perturbation, the step error is $<10^{12}/P$.
2. Fewer than $10^6$ unit or contracting steps have accumulated error $<10^{19}/P$ by the geometric sum bound. Since $|a_n|/n\le2$, a bin has modulus $<21$ and error $<10^{21}/P$. Each DFT output is a sum of at most 53,130 such inputs, each multiplied by at most six approximate roots, with intermediate fixed-point errors $<2/P$ per multiplication. Even $10^{30}/P$ covers the resulting numerical error.
3. Beyond $10q$ the tail is at most $2e^{-60}(1+q/6)<2\cdot10^{-22}$ using $\pi>3$. The AGM enclosures use lower and upper square roots and means with directed rounding, checking width $<10^{10}/P$ for both scale factors and magnitude $\le10^7$. A primitive value has size $<2\cdot10^6$. A closed period uses at most six such values. Total scaled coordinate error is $<10^{-10}$, far below half an integer; the computed residual to that integer is also checked to be $<10^{-10}$. This is not a floating-point inference of integrality.

## 4. What the absolute trace mass measures

### 4.1 A finite decomposition, not an appeal to randomness

The corrected exponent is $1.3654<\log S_0/\log M_0<1.3655$; $0.5740<\log(528)/\log M_0<0.5741$. The divisor envelope is a worst case, not the typical square-root scale. To separate effects explicitly, write $n=gb$ with $b$ supported on primes dividing $N$ and $(g,N)=1$. In a counterfactual independent Sato–Tate model put $P(n)=\prod_{p^e\parallel n}\mu_e$, with
$$
 \mu_e=\frac2\pi\int_0^\pi\sin\theta\,|\sin((e+1)\theta)|\,d\theta
 =\frac{4m}{\pi(m^2-1)}\cot\frac{\pi}{2m},\qquad m=e+1\ge2.
$$
This follows by integrating on the $m$ intervals of constant sign. It does **not** replace prime powers by independent copies of $\mu_1$. [Moment calculation](astra63_w20_spar2_sf_n53130_check.py#L398-L472): outward integer bounds for square roots, the step enclosures of §3.3 for the cotangents, and interval products at scale $10^{17}$. Each displayed sum is rounded **down** to 0.001, with the same floor at both endpoints.

```text
ID 21: summand                         M0                 M1
sqrt(n) tau(n)                98898974.276    28218745473.163
sqrt(n)                        8668724.396     1881866712.239
sqrt(n) P(n)                   5611293.509     1165694107.257
sqrt(g) P(g)                   3139395.240      655023923.665
|a_g| = |a_n|                  2991530.000      622718744.000
|a_g| sqrt(b)                  6644693.097     1378504391.744
|a_g| sqrt(b) tau(b)          34821578.684     7153160799.614
sqrt(g) tau(g)                11938373.421     3206343171.158
```

At $M_0$ the successive ratios in the first five rows are **0.08765, 0.64730, 0.55948, 0.95290**: removing the divisor envelope, applying the all-good model, setting the six bad local factors to one, then replacing the model by the actual good coefficients. The product is about 0.03025. Changing the order changes the attribution. Holding the good part **exactly fixed** while changing bad factors from $\sqrt b$ to 1 retains 0.45021; from $\tau(b)\sqrt b$ to 1 retains only 0.08591. There is no canonical assignment of the divisor-envelope loss to a single cause.

### 4.2 Fixed form versus growing conductor

For a fixed non-CM elliptic newform, $h(n)=|a_n|/\sqrt n$ is multiplicative. Effective [Sato–Tate, Thorner Theorem 1.1](https://arxiv.org/pdf/2002.10450) and partial summation against $|2\cos\theta|$ give prime mean $\mu=8/(3\pi)$, with error $O_f(\log\log x/\sqrt{\log x})$ relative to $\pi(x)$, integrable against $dx/(x\log x)$. The signed prime sum $\sum_p(h(p)-\mu)/p$ therefore converges. Wirsing's mean-value theorem for nonnegative multiplicative functions applies: $h(p^j)\le j+1$, higher-power contributions are absolutely summable with weights $p^{-j}$, and the log-weighted prime mean is $\mu$. With the Euler product taken in increasing prime order, partial summation gives
$$
 S_f(X)\sim \frac{2X^{3/2}(\log X)^{\mu-1}}{3\Gamma(\mu)}
 \prod_p \left[(1-p^{-1})^\mu\sum_{j\ge0}\frac{h(p^j)}{p^j}\right].
$$
The bad subproduct is exactly $\prod_{p\mid N}(1-1/p)^\mu/(1-p^{-3/2})$. Against all-good ST local means the ratio is $\prod_{p\mid N}(1-p^{-3/2})^{-1}/(1+\sum_{j\ge1}\mu_j/p^j)$, whose log is $-\mu\sum_{p\mid N}1/p+O(1)$. Even for primorial-type conductors the loss is only of order $(\log\log N)^{-\mu}$ (Mertens and the minimal product of the first $\omega(N)$ primes); it is not a fixed power. This **does not** make the remaining good Euler product or the asymptotic error uniform as $f,N$ vary. In particular one must not fit a new power law to ID 21.

**Uniform exponent at the two windows.** In fact $S_f(M_i)=M_i^{3/2+o(1)}$ as squarefree $N\to\infty$, for rational primitive $f$, not just in a Sato–Tate model. Here and below use the unnormalized Petersson norm. The squarefree Rankin–Selberg identity and [Watkins, Lemma 3.4](https://arxiv.org/abs/math/0408126) give $\|f\|_{\rm Pet}^2\gg N/\log(2N)$; see [Wave 19 Part 1, §§5–6](../wave-19/astra_w19_z5_high_quality_abc_congruence_anatomy.md#L239-L252). Write $\eta=\sqrt3/2$. Sum the integrals of $|(f|_2\sigma)(z)|^2$ over all cosets on $|x|\le1/2,\ y\ge t$. By the width-$q$ expansions in §3 and integration over $q$ translates this is
$$
 R(t)=\frac1{4\pi}\sum_{q\mid N}\sum_{n\ge1}\frac{|a_n|^2}{n}e^{-4\pi nt/q}.
$$
$R(\eta)\ge\|f\|^2$, whereas $R(1/2)\le3\|f\|^2$. Indeed a point $z=x+iy$ of the level-one fundamental domain can have height at least $1/2$ under only the primitive bottom rows with $|cz+d|^2\le2y$. Up to sign, $c=0$ gives one and $c=1$ at most two almost everywhere, as the interval for $d$ has length $2\sqrt{2y-y^2}\le2$ when nonempty. Counting all level cosets preserves this multiplicity bound. The tail $n>M_0$ of $R(\eta)$ costs at most $3e^{-4\pi(\eta-1/2)M_0/N}\|f\|^2$, a fraction bounded away from one since $M_0/N\ge1/3-o(1)$. Thus $\sum_{n\le M_0}|a_n|^2/n\gg N^{1-o(1)}$. For any fixed $\delta>0$, terms below $N^{1-\delta}$ contribute $O(N^{1-\delta+o(1)})$ by Deligne. On the remainder $|a_n|^2/n\le |a_n|N^{-(1-\delta)/2+o(1)}$. Send $\delta$ to zero; the upper bound is immediate.

For $X=M_1$ (or $N^{1+\beta+o(1)}$ with fixed $\beta>0$), the Dirichlet series of $h^2$ is
$$
 \frac{\zeta(s)L(s,\operatorname{Sym}^2 f)}{\zeta(2s)}\prod_{p\mid N}(1+p^{-s})^{-1}
$$
in unitary normalization. Smooth on $[X/2,X]$ with any fixed nonnegative nonzero smooth cutoff of compact interior support. Mellin shifting to $1/2+\delta$ gives a residue $\gg X N^{-o(1)}$ by the same lower bound, with error $\ll_\delta X^{1/2+\delta}N^{1/2+\delta}$ by convexity of the conductor-$N^2$ symmetric square (polynomial vertical growth, rapidly decaying transform, $\prod_{p\mid N}(1-p^{-1/2})^{-1}=N^{o(1)}$). Choose $\delta$ small in terms of $\beta$. The divisor bound converts this second moment into the asserted first-moment exponent. For arbitrary $X\ge M_0$ of size $N^{1+o(1)}$ use monotonicity. These estimates are for $S_f$, **not** its distance to the complementary space.

## 5. Trade-off and an infinite barrier

For $M=N^{1+\beta+o(1)}$, $K=M^{\alpha+o(1)}$, $\alpha,\beta\ge0$, $M\ge B$, one successful isolator gives $m_f\le K S_f(M)\ll K M^{3/2}\log(2M)$. Thus the precise sufficient region **by this size argument** is
$$
 0\le\beta\le1/3,\qquad 0\le\alpha\le\frac2{1+\beta}-\frac32.
$$
For example $(\beta,\alpha)=(0,1/2),(1/7,1/4),(1/3,0)$ are on the boundary. Yes: **$N^{4/3+o(1)}$ length and subpower height pay exactly the desired exponent**, and $M/D=N^{1/3+o(1)}$ there. Ternary height is sufficient as a conditional hypothesis but false at the literal $M_1$. More columns do not by themselves solve the last direction. Outside this region the elementary size estimate loses the desired exponent; cancellation or direct control of $D_f$ could give another argument.

**Unconditional lower obstruction.** Put $F(x)=\sqrt{\log x}/\log\log x$. There are infinitely many primitive even Frey examples with $32\mid abc$, $N=\operatorname{rad}(abc)$ and $c/N\ge\exp(\kappa F(N))$ for a fixed $\kappa>0$. Indeed the Stewart–Tijdeman construction in [Bright, §§2, 4, Theorem 1](https://arxiv.org/pdf/2301.11056) produces two coprime odd smooth numbers with difference divisible by $2^s$, $s\to\infty$, so already meets the local condition. Its bound in terms of the larger number also implies the stated weaker form by monotonicity. The following elementary version suffices independently. Take the first $k$ odd primes, exponent box $0\le e_i\le L=\lceil k\log k\rceil$ and $s=\lfloor k\log_2(L+1)\rfloor$. Two products coincide among the $2^{s-1}$ odd residue classes. Cancel their odd gcd to get $u<v$ and put $c=v$ with summands $u,v-u$. Then
$$
 \frac cN\ge\frac{2^{s-1}}{\prod_{i\le k}p_i},\qquad
 \log c\le L\sum_{i\le k}\log p_i.
$$
The prime number theorem with its classical error gives $\sum_{i\le k}\log p_i=k(\log k+\log\log k-1+o(1))$, so $\log(c/N)\ge k+o(k)$ and $\log c\le(1+o(1))k^2\log^2 k$. Thus any $\kappa<2$ suffices here. Conductors are unbounded by the $S$-unit theorem (or Stewart–Yu). No abc assumption was used.

By the [Frey period and degree lower bound](../wave-19/astra_w19_z5_high_quality_abc_congruence_anatomy.md#L230-L252), $m_f\gg Nc/((1+\log(c/a))\log N)$, taking $a$ the smaller summand. Since $x/(1+\log x)$ is increasing, for every smaller positive $\kappa'$ these examples eventually satisfy
$$
 m_f\ge N^2\exp(\kappa' F(N)),\qquad
 t_f(M)\gg \frac{N^2\exp(\kappa' F(N))}{M^{3/2}\log(2M)}.
$$
Consequences on the **entire** even Frey family:

* Every strict interior exponent choice is impossible uniformly. At the boundary, $K M^{3/2}/N^2$ cannot even be bounded by a fixed power of $\log N$. This covers $M_0$ since $I/N\ll\log\log(3N)$, and $M_1$. Fixed constants in either window cannot save these versions. No fixed-$\omega$ conclusion follows.
* The genuine asymptotic versions $M_0^{1/2+o(1)}$ and $M_1^{o(1)}$ **remain open**: the required super-polylogarithmic factor is subpower. Assuming the qualitative degree bound on this family, §4 gives $m_f/S_f(M_0)\le N^{1/2+o(1)}$ and $m_f/S_f(M_1)\le N^{o(1)}$. That removes only this particular mass obstruction. Neither small $D_f$ relative to $S_f$ nor expensive integral lifting is excluded by abc.

## 6. Genuine modularity: the chain and a quantitative replacement

### 6.1 What kills the literal chain first?

Even before analysis, prime traces zero at every bad prime in sight are wrong for a semistable newform. More decisively, fix that defect or put the bad prime past the window and keep the late-contrast pattern of [round 1, §5.4](astra63_w20_short_hecke_frames_and_congruence_crucible.md#L413-L419). At least three distinct primitive forms at the common level agree through $\lfloor M_0/4\rfloor$. Two share a Fricke sign. Their nonzero difference has order $>M_0/4$ at infinity and the same order at 0 in its width-normalized parameter. The two orders already sum to more than $I/6$: twice the integer order exceeds $B$. This contradicts the weight-two valence formula. At $M_1$ eventually even ordinary Sturm kills a contrast starting after $M_1/4$. This uses a global symmetry and a divisor bound, not a new Euler identity. It is not a quantitative estimate for approximate agreement or for arbitrary linear combinations.

### 6.2 A quantitative real-distance theorem for the **full** complement

**Theorem.** Set $J_N=2+\lceil 2^{\omega(N)+1} N/\varphi(N)\rceil$. For squarefree $N$, a normalized rational primitive $f$ and arbitrary deleted complement as in §1,
$$
 M\ge100N J_N^2\log(2N)\quad\Longrightarrow\quad
 D_f(M)\gg_\epsilon M N^{-\epsilon}\quad(\epsilon>0).
$$
This threshold is $N^{1+o(1)}$; in particular it applies asymptotically at $M_1$ and $N^{2+\epsilon}$. The constants are not a claim about the finite examples. The proof permits oldforms and mixed signs in the approximation.

*Proof.* Let $g=f-v$ where $v$ is any form in the complementary span. Write $A=\sum_{n\le M}|a_n(g)|$, $S=\sup_{z=x+iy}y|g(z)|$, $G=g|_2 W_N$ and $\eta=\sqrt3/2$. The sup is finite and attained by cuspidality and is unchanged under weight-two slash by a positive determinant matrix. Put $X=M/(100\log(2N))$, $L=\sqrt{X/N}\ge J_N$.

For **every** $\sigma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\in\mathrm{SL}_2(\mathbb Z)$ and $z=x+i\eta$, choose an integer $j$ with $L\le x+j\le 2L$ and $(d-jc,N)=1$. Indeed each prime not dividing $c$ excludes one residue and the others none. Inclusion–exclusion gives at least $L\varphi(N)/N-2^{\omega(N)}>0$ choices. The primitive row $(1,j)\sigma^{-1}=(d-jc,ja-b)$ extends to the top row of $\gamma\in\Gamma_0(N)$ by Bézout. Thus $\gamma\sigma$ has top row $(1,j)$. Since $G$ is modular at $N$, we may replace $\sigma$ by $\gamma\sigma$ **before** applying the Fricke transform. Consequently, writing $z'=W_N\gamma\sigma z$,
$$
 y'=\Im z'=\frac{\eta}{N|z+j|^2}\in[1/(6X),1/X],\qquad
 |(G|_2\sigma)(z)|=\frac{|g(z')|}{N|z+j|^2}.
$$
This is the point of allowing the row to vary with $x$; the estimates are uniform on an entire line, not only on a single arc.

Subtract the first $M$ Fourier terms of $g$. The remainder vanishes to order at least $M+1$ in the disk parameter and has modulus at most $2S/y'+A$ on the line of height $y'/2$. Schwarz's lemma on that disk gives
$$
 |g(z')|\le A+(2S/y'+A)e^{-\pi(M+1)y'}.
$$
It follows that $|(G|_2\sigma)(x+i\eta)|\le P:=2A/X+12S(2N)^{-50}$ uniformly. At a cusp of width $q\mid N$, periodicity, cuspidality and the disk maximum principle give $|(G|_2\sigma)(x+iy)|\le P e^{-2\pi(y-\eta)/q}$ for $y\ge\eta$. The level-one domain and its translates cover the plane. Thus $S\le 2NP$, and absorption gives $P\ll A/X$.

Now pair with $f$, not another arbitrary cusp form. Petersson orthogonality and Fricke unitarity give $|\langle G,f\rangle|=\|f\|^2$, since $f$ is a Fricke eigenform. At the cusp of width $q$ the $q$ translates of $f$ have the expansion $\pm q^{-1}f((z+j)/q)$. Over a length-$q$ interval, Parseval and Deligne give, for any $\delta>0$,
$$
 \int_0^q |(f|_2\sigma)(x+iy)|^2 dx
 =q^{-1}\sum_{n\ge1}|a_n(f)|^2e^{-4\pi ny/q}
 \ll_\delta q^{1+2\delta} y^{-2-2\delta}.
$$
Cauchy–Schwarz in $x$, integration over $y\ge\eta$, and $\sum_{q\mid N} q^{1+\delta}\le\zeta(1+\delta)N^{1+\delta}$ bound the total integral of the absolute slash transforms by $O_\delta(N^{1+\delta})$. For weight two the two slash factors are integrated against $dx\,dy$. Therefore
$$
 N/\log(2N)\ll\|f\|^2\ll_\delta (A/X)N^{1+\delta}.
$$
Taking $\delta<\epsilon$ and the infimum over $v$ proves the theorem. $\square$

The actual remaining scale gap is substantial: at $M_1$ this gives $D_f\gg N^{4/3-o(1)}$, not $N^{2-o(1)}$. On its own it bounds the real threshold under abc only by $N^{2/3+o(1)}$ there. It **does** rule out the exponential real-distance mechanism without assuming any congruence bound.

### 6.3 At the original window

**Every prime level, full deletion.** For prime $N\ge11$, already at $M=2B$ one has $D_f\gg (\log(2N))^{-1/2}$. With the same notation, realize $S=y|(G|_2\sigma)(z)|$ at $z$ in the level-one domain. At any cusp of width $q$, such a maximum requires $y\le q/(2\pi)$: compare with the entire horizontal line just below it using the period-disk bound $S/y_0\cdot e^{-2\pi(y-y_0)/q}$ for $y_0<y$. Thus $q\ne1$. At prime level this says $c$ is a unit mod $N$, so we may take the top row of $\gamma\sigma$ to be $(0,1)$ instead. Now $g$ attains its maximum at height $y'=y/N\ge\eta/N$, and $y'\le1/(2\pi)$. Since $2B+1\ge N/3$ for odd primes, the same Schwarz estimate gives
$$
 S\le 2y'A+2e^{-\pi\eta/3} S,
 \qquad 2e^{-\pi\eta/3}<1.
$$
Thus $A\gg S\ge\|g\|/\sqrt{\pi I/3}\ge\|f\|/\sqrt{\pi I/3}$, as asserted. At composite level the intermediate cusp widths obstruct this particular last step.

**Common sign sector, squarefree levels.** When $g$ itself has all the Atkin–Lehner signs of $f$, the strip argument of §4.2 applies to $g$ with no coefficient bounds on $v$. It gives $\|g\|^2\ll\tau(N)\sum_{n\le M_0}|a_n(g)|^2/n\le\tau(N)A^2$. Thus for that restricted approximation $D_f\gg N^{1/2-o(1)}$. One must not minimize over the full mixed space using this restricted result.

### 6.4 Prime-level census, exact LP and lifting

The [standalone prime reconstruction](astra63_w20_spar2_sf_n53130_check.py#L474-L719) uses the Manin two- and three-term relations, star-plus quotient and cusp boundary kernel. On the cuspidal plus space at prime level there are no oldforms. A separating Hecke pencil $T$ has checked squarefree characteristic polynomial. Its rational roots isolate the rational lines. For root $\lambda$, flatten the matrices $(T-\lambda)T_n$ into columns: their row span is exactly the other eigenrows by simultaneous diagonalization and the checked rank. The checker uses paired primal and dual LP certificates $v\in V,\ Cx=0,\ \|x\|_\infty=1,\ ax=\|a-v\|_1$, HNF for $r_M$ and an explicit ternary $u$ with $|au|=r_M$. Therefore $t_f=1$ and $\Lambda_{\rm lift}=D_f/m_f$ on every row. Local orbit numbers follow [round 1](astra63_w20_short_hecke_frames_and_congruence_crucible.md#L135-L139), not database labels.

```text
f      D  M0  m   S       D_f           D_f/S        lift
11.1   1   4  1   6         6               1           6
17.1   1   6  1   5         5               1           5
19.1   1   6  1   8         8               1           8
37.1   2  12  2  38        34           17/19          17
37.2   2  12  2  12        12               1           6
43.1   3  14  2  36        30             5/6          15
53.1   4  18  2  42     332/9         166/189       166/9
61.1   4  20  2  46        36           18/23          18
67.1   5  22  5  70        54           27/35        54/5
73.1   5  24  3  47    557/13         557/611      557/39
79.1   6  26  2  58   2924/65       1462/1885     1462/65
83.1   7  28  2  72   1226/23         613/828      613/23
89.1   7  30  2  70  7782/163       3891/5705    3891/163
89.2   7  30  5  78 16595/278     16595/21684    3319/278
101.1  8  34  2  66     411/7         137/154      411/14
109.1  8  36  4  87 25312/439     25312/38193    6328/439
113.1  9  38  6  92 33851/481     33851/44252  33851/2886
```

Observed $D_f/S$ is between $25312/38193$ (about 0.663) and 1. There is a drop from the forced genus-one value, **not** monotone decay: it rebounds at 101 and 113. No inference of a uniform constant or of asymptotic decay is justified. Raw overhead ranges from 5 to $411/14$; all of it here is explained by rounding the positive real lower bound up to one. The rounded-baseline ratio $t_f/\lceil m_f/D_f\rceil$ equals one throughout.

## 7. Proposed H4 replacement — two modes, no draw

Retire the original fixed-cap kill test. This is a proposal to freeze **before** any release, not a change to a scored trial. Keep the [original eligibility, high/control matching, four-level draw, salted manifests, two-share seed, blind hashes and no-redraw rules](astra63_w20_strategic_deliberation.md#L231-L265). Freeze exact validators, solver hashes, compute ceilings, witness formats and scoring before the share reveal. Use two independent frozen solvers or isolated sessions, no network, previous outputs, case tables or inter-mode feedback. Any prior exposure to withheld results voids blind credit.

**Two windows on the same eight targets.** Let $b=\lceil\log_2 N\rceil$, $s(N)=2^{\min\{j\ge0:8j^3\ge b^2\}}$. Test $(M_0,s(N)K_0)$ and $(M_1,s(N))$, all Fourier indices. This is an explicit, degree-independent, subpower allowance. Both imply the desired exponent if uniform. It eventually exceeds every fixed $\exp(C F(N))$; it is **not** a prediction of a sharp rate. Both pass the necessary mass check on all 15 unsealed examples. No assertion that either passes the true distance or lattice test is built in. Do not promote the already-refuted wide ternary cap to a new primary hypothesis.

1. **Masked mode — geometry alone.** Issue the 16 deleted systems with $C$ and a marked separating row modulo its span, after secret invertible rational row changes, signed column permutations and nonzero rational scaling and row-space translation of the mark. Use the same permutation on the mark. These preserve the kernel, separation, cap, and normalized lifting ratio (undo scaling for the arithmetic data). Supply cap but no level, modular degree, labels or pairing. Mix in one length-matched synthetic chain per level per window, padded with free columns; choose chain length $d$ equal to the deleted row rank and check $2^d-1>K$ before issuance. Mark $e_1$ in the chain. Randomize order. Require one exact short integer separating vector per real system and a strict dual obstruction or an exact exhaustive integer-infeasibility certificate for each decoy. Ranks of deleted frames and of full-space relations can be scored separately by exact maximal minors; **neither is needed for target success**. Structural inference from dimensions remains possible.
2. **Unmasked mode — genuine arithmetic.** Lock the masked transcript first. Give an independent solver the actual levels, triples, windows and arithmetic conventions, with access to modular structure but not the first transcript or stored answer keys. Reconstruct $a,C$, verify the signed model and identify the orbit. Require the same 16 positive witnesses for deployment. Separately, certify $r_M$ by saturated HNF, $D_f$ by matching LP primal/dual witnesses, $t_f$ by a vector at that height and infeasibility one below. The last assertion can use $\lceil r_M/D_f\rceil=t_f$; otherwise require an exact branch cover of both signs of $au\ne0$ with rational Farkas leaves or an equivalent checkable proof. Report $D_f/S_f$, $t_f D_f/r_M$, $t_f/\lceil r_M/D_f\rceil$ and $|au|/r_M$ for both members at both windows. If minimization times out, report a certified interval and mark the exact-overhead result incomplete; do not equate a first lift with a minimum.
3. **Scoring and stop.** One submission per mode. For each window independently require 8/8 real target witnesses in each mode and 4/4 masked decoy rejections. Log exact-overhead completeness separately (8/8 per window), plus paired high/control contrasts, without inferring causation. A certified real failure retires only that explicit window/cap law, not the other window or all subpower laws. Distinguish $K S_f<m_f$ (mass), $K D_f<m_f\le K S_f$ (real cancellation), and $t_f>K\ge\lceil m_f/D_f\rceil$ (integral obstruction). A missed response or accepted decoy stops that solver deployment; a timeout is not a mathematical counterexample. After both locks disclose the masks, hashes, manifests, seed, raw certificates and exact checks. No finite pass proves a uniform bound.

## 8. Lists, Gate C and reproduction

**List B — proved / certified.** Exact-cap targeted SF and hence the two stronger uniform rank laws and uniform signed-cell bound are false. The wider integer endpoint $K=1$ or 2 is false. All 15 optimal degrees have an independent closed-period/cup-product calculation and signed coefficient checks. The two-window absolute-mass exponent, the infinite super-polylogarithmic obstruction, literal-chain contradiction, near-linear-window real-distance theorem and prime/same-sign bounds are mathematical deductions using the named standard inputs. The prime ratios and integral lifts are exact finite certificates. The numerical verifier checks the finite arithmetic, not the proofs of the general estimates or the imported theorems.

**List A — open / Gate C.** No asymptotic uniform integral-lifting bound is proved, even assuming abc. No lower bound of order $M^{3/2-o(1)}$ for the mixed-space distance, nor a polynomial lower bound here at the **original** window for arbitrary composite levels, is claimed. The new real estimate leaves an exponent gap of one half in $M$. The analytic mass or distance computation is not a short Hecke operator. For the semistable degree / qualitative Frey-abc strength target the original proposed sufficient uniform law is **refuted**, the subpower frontier remains a **conditional implication**, and neither the actual exponent nor an explicit archive intercept is established. No formalization or missing software is used as a mathematical kill criterion. H4 is unsampled and unscored.

```sh
uv run --offline --with sympy python3 -B attacks/wave-20/astra63_w20_spar2_sf_n53130_check.py --selftest
```

The standalone verifier needs no databases, network or compiled number-theory package. Optional `--checkpoint DIR` stores rowwise signed coefficient arrays and the extended ID 21 prefix, verified on load against SHA-256; default recomputes from scratch. [Controls and main checks](astra63_w20_spar2_sf_n53130_check.py#L840-L1029) include corrupted LP, response, ternary and cache fixtures, strict-threshold equality rejection and independent point counts. The full fresh self-test returned zero. All timing and finite pass statements are separate from the prospective protocol.
