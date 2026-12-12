# Primitive Gauss sums, the order-five test at 41959 and a review of Seat 2

Wave 20 · Round 11 · 13 December 2026 · **Gate C: 0/6** · [Corrections](ACTIVE_ERRATA.md) · [Verifier](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py)

**Main result.** Under the failed-escape reciprocity hypothesis, a fixed prime forces many primitive twists at the *same point and conductor*. On selected depths the normalized squared Laurent mass exceeds every fixed power of the depth. A bounded construction still defeats the proposed Cesàro cancellation. The published-input escape endpoint stays at [$.832297510585634\ldots$](astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate.md#L324-L334).

**At 41959** the moving integer model survives height 12 and a low translation at $3/8$. Height 13 separates the new boxes. **For Seat 2**, the nodal identities survive but the six claimed independence witnesses do not. The mod-12 conclusion and derivative estimates survive repairs. The table in §1.5 gives the scope of each verdict.

## 1. LOAD-BEARING PROVED

**List B.** New proofs and interval certificates carry `unchecked` pending a second reader. `independent_audit` identifies checks of existing claims. No formal verification is claimed.

### 1.1 Exact averaging before taking magnitudes [implication | unchecked | class]

Use the [Round 10 germs, periods and projections](astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate.md#L11-L38). Fix $\rho=\beta+i\tau$, $1/2<\beta<1$, a pole of order $j$ of the degree-two raw function with leading coefficient $c\ne0$. Assume equality of principal parts of
$$
 F_v(u)=v^{2s-1}L_{u/v}(s),\qquad
 G_u(v)=(-1)^e W N^{s-1/2}u^{2s-1}L^\vee_{-v/(Nu)}(s)
$$
for all positive coprime arguments prime to $N$. This is the analytic implication of a failed one-sided escape bound used in [Round 10 §1.5](astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate.md#L130-L164). Conjugation handles the other end. The additive phase in $L_\alpha$ is $e^{-2\pi i n\alpha}$. Fix an odd good $p$, $q=p^k$, $k\ge2$, $n=\varphi(q)$, $h=n-n/p=n^2/q$. Put
$$
 b_{\chi,k}^{(l)}=[q^{2(s-\rho)}L(s,\chi)]_{\rho,-l},\qquad
 \tau_-(\bar\chi)=\sum_{x\in U_q}\bar\chi(x)e^{-2\pi ix/q},\qquad U_q=(\mathbb Z/q)^\times .
$$
At any $l\ge1$ the projected row is
$$
 B_{k,l}(u)=[(I-E_p)F_q(u)]_{\rho,-l}
 =\frac{q^{2\rho-1}}{n}\sum_{\chi\bmod q}^{*}
   \chi(u)\tau_-(\bar\chi)b_{\chi,k}^{(l)}. \tag{1}
$$
The star selects conductor exactly $q$. Indeed last-digit averaging $E_p$ fixes precisely the inflated modes. Fourier transformation on units gives the Gauss identity first in absolute convergence, including zero on nonunit indices for primitive characters. Continue before extracting. In particular $b$ includes the terms $(2\log q)^a[L(s,\chi)]_{\rho,-l-a}/a!$ for **all** $a\ge0$.

Let $v_u(k)=\operatorname{PP}_\rho G_u(p^k)$ as a periodic sequence of germs modulo regular terms, with period dividing $\operatorname{ord}_{Nu}p$. Summing the $p$ lifts and using $a_{pm}=a_p a_m-\Delta_p a_{m/p}$ gives
$$
 B_{k,l}(u)=
 [v_u(k)-a_p p^{s-1}v_u(k-1)+\Delta_p p^{2s-2}v_u(k-2)]_{\rho,-l}. \tag{2}
$$
When $p\equiv1\bmod N$, $B_{k,j}(1)=C_p=c(1-a_pp^{\rho-1}+\Delta_p p^{2\rho-2})$ at **every** depth. The two unit roots give $|C_p|\ge |c|(1-p^{\beta-1})^2$. Every finite weighted mean over these depths of (1) at 1 with weights summing to one is $C_p$. In particular the phase-preserving Cesàro average is exactly this number. This places the burden on an *independent* cancellation estimate.

For general $p$ take $l$ the largest order in $v_1$, at least $j$ since $v_1(0)=\operatorname{PP}_\rho L$. On that coefficient the multiplier of backward shift $S$ in (2) is $\prod_{\lambda}(1-\lambda p^{\rho-1}S)$. Its least singular value on one period is at least $(1-p^{\beta-1})^2$. Some cyclic Fourier coefficient of $B_{k,l}(1)$ is nonzero, recovered exactly by averaging with its opposite phase over whole periods. The mean without modulation need not select that coefficient. Fix $t\ge2$ with $B_{t,l}(1)=C\ne0$. Use $t=2,l=j$ for $p\equiv1\bmod N$.

### 1.2 Many simultaneous primitive twists from one fixed prime [implication | unchecked | class]

**PROVED-FULL.** For every sufficiently large $K$ there is a depth $K\le k<2K$ and an integer
$$
 r\ \ge\ \exp\!\left((\log2-o(1))\frac{\log K}{\log\log K}\right)
$$
such that, at this *single* conductor $q=p^k$,
$$
 \boxed{\#\{\chi\bmod q\text{ primitive}: b_{\chi,k}^{(l)}\ne0\}\ \ge\ r+1,\qquad
 q^{4\beta-2}\sum_\chi^* |b_{\chi,k}^{(l)}|^2\ \ge\ 2^r |C|^2 .} \tag{3}
$$
Each counted twist has pole order at least $l$. This statement uses no bound on higher twist orders. The normalized energy even **averaged** over depths in the block beats every power of $K$, by dividing the one-depth lower bound by $K$. Both displayed growth scales are subpower in the conductor for the choices below.

**Proof.** For $k=t+L$ and $Nu\mid p^L-1$, the three germs $v_u(k-i)$ in (2) equal $v_u(t-i)$ for $i=0,1,2$. If also $u\equiv1\bmod p^t$, the period of $F_{p^{t-i}}$ and reciprocity give
$$ B_{k,l}(u)=B_{t,l}(1)=C. \tag{4} $$
This step transports entire principal parts and only then selects $-l$. It avoids comparing any uncontrolled higher coefficient across conductors.

Choose a prime $a>\max(N,t,2)$ different from $p$, $d_0=\operatorname{ord}_N p$ (take 1 for $N=1$). Let $m$ be the largest consecutive primorial omitting $a$ with $a^2 d_0 m\le K/2$. Take $L$ a multiple of $a^2d_0m$ with $K\le L+t<2K$. For each $d\mid m$ take the integer
$$ U_d=\Phi_{a^2d}(p)=\Phi_{ad}(p^a)>1 . $$
Every $U_d$ equals 1 modulo $p^t$. No prime $b\mid N$ divides $U_d$. Indeed in characteristic $b$, removing the $b$-part of a cyclotomic index leaves the exact order of any root, since $\Phi_{b^i n}(X)$ reduces to $\Phi_n(X)^{\varphi(b^i)}$ for $b\nmid n$. Here that order would still contain $a^2>b-1$. The full product divides $p^L-1$ by cyclotomic factorization and $N$ divides the same integer, so (4) holds on **every subset product**.

There are $2^r$ different products for $r=\tau(m)$, where $\tau$ here counts divisors. For the largest differing index $a^2d$ after cancellation, a primitive prime divisor of $p^{a^2d}-1$ divides $\Phi_{a^2d}(p)$ and none of the smaller factors. This is the classical Bang–Zsigmondy theorem for coprime bases $p,1$, with neither the index-two nor the $(2,1,6)$ exception. The prime number theorem gives $\log m\sim\log K$ and $\log r\sim(\log 2)\log K/\log\log K$. All products are positive and below $p^{k-1}$.

Every primitive character is faithful on $1+p\mathbb Z$ modulo $p^k$, a cyclic group of order $p^{k-1}$ whose last subgroup of order $p$ must act nontrivially. In particular $\chi(U_d)\ne1$. If there are $s\le r$ active characters, assign a different $U_i$ to each $\chi_i$ and apply $\prod_{i=1}^s(T_{U_i}-\chi_i(U_i))$ at 1 to (1), where $T_U f(x)=f(Ux)$. Its Fourier expansion gives zero. Its values (4) give $C\prod_i(1-\chi_i(U_i))\ne0$. This proves the count.

For $u,v$ among the products, primitive orthogonality gives
$$\sum_\chi^*\chi(u)\bar\chi(v)=n\,1_{u=v\bmod q}-(n/p)\,1_{u=v\bmod q/p}=h\,1_{u=v}.$$
Since every Gauss norm squared is $q$ and $qh=n^2$, the rows with entries $\chi(u)\tau_-(\bar\chi)/n$ are orthonormal. Bessel gives exactly (3). At one numerator equality in the energy bound is attained by taking every Fourier summand after normalization equal to $C/h$. More generally the minimum-energy vector for these prescribed rows alone is their adjoint applied to the prescribed vector. The new count and mass use the numerator periods missing from the single-row bound.

**[EXACT-COMPUTED](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py#L2252-L2328) [theorem | unchecked | finite_test].** At $P=41959$, $p=16P^2+1=28168922897$, primality and a linear plus two irreducible quadratic factors of the quintic are [rechecked](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py#L1835-L1852). The double transposition lifts to trace zero, so for the untwisted doublets $C=c(1+p^{2\rho-2})$. Use $L=4620$, $k=4622$ and $\Phi_{4d}(p)$ for the 15 divisors $d>1$ of $3\cdot5\cdot7\cdot11$. Exact divisibility, unit and size tests and distinct residues modulo $2^{127}-1$ certify **32,768** aligned numerators. Thus at least **16** primitive twists and the mass factor **32,768** are compulsory under the hypothesis. The same checks pass at $(N,p)=(16,17)$. A smaller three-factor example explicitly evaluates the annihilator on all eight corners over a prime field containing the character values. This is a test of the algebra, with no numerical pole assumption.

### 1.3 A bounded countermodel with both periods [counterexample | unchecked | class]

Even the full Gauss phases, the two periods, positive reciprocal comparisons, **all prime-power Euler edges on both sides** and square summability of the raw leading twist entries across a fixed tower do not give the hoped-for cancellation when $3/4<\beta<1$. Here the data are formal principal parts. We construct no Dirichlet series.

Take $N\ge5$, $p$ sufficiently large, $p\equiv1\bmod N$. The construction also covers all sufficiently large single-prime towers simultaneously. Use any unit local roots, with the dual letters on the other side. Take simple poles, base values $F_1(1)=G_1(1)=1$ and bounded remaining base values of modulus at most one. Represent both periods by assigning a common value to the terminal pair obtained from $(u,v)$ by successively reducing $u>v$ to its least positive residue mod $v$, or $v>Nu$ mod $Nu$. At most one move applies, the sum decreases, and the two forward period moves preserve the terminal pair. This is the [terminal construction of Round 10](astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate.md#L50-L72), with the following uniform bound.

After the base rows, process $F_m$ at key $m$ and $G_m$ at key $\sqrt N m$, for $m=p^k$, ties towards $F$. The domains have moduli $M=m,Nm$ respectively. Only $x\le M/\sqrt N$ can be prescribed already. Indeed later cells are terminal, and earlier rows have too small a first or second coordinate to reach them by decreasing reductions. Reducing an early cell within the same row cannot reach a later cell either. Assign unused early terminal pairs zero. In each fibre of reduction by $p$, at most $b=\lceil p/\sqrt N\rceil$ lifts were prescribed. There are $f=p-1$ or $p$ lifts. The required sum $D$ comes from the two Euler recursions
$$
 \pi_p Z_p=(a_p p^\rho-\Delta_p T_p-p^{2\rho-1}T_p^{-1})Z_1,\qquad
 \pi_p Z_{p^k}=a_p p^\rho Z_{p^{k-1}}-\Delta_p p^{2\rho-1}\iota_p Z_{p^{k-2}}\quad(k\ge2).
$$
Here $\pi_p$ sums the lifts and $\iota_p$ pulls back by reduction. Inductively $|D|\le2p^\beta+1+p^{2\beta-1}\le f-2b$ for large $p$, since $2/\sqrt N<1$. Share the deficit equally over the free lifts. The assigned value has modulus at most one because the deficit is at most the number of free lifts. Assign remaining unused terminal pairs zero. All fixed numerator periods, translated sums and equations (1)–(4) hold. For the trace-zero 41959 example $|D|\le1+p^{2\beta-1}$ already suffices through $\beta=5/6$.

Define raw primitive entries by solving (1) coefficientwise in the Fourier basis. The squared transform norm of the bounded row, with normalized Fourier coefficients, is at most one. Parseval gives
$$
 \sum_\chi^* |b_{\chi,k}^{(1)}|^2\le n^2 q^{1-4\beta}\le q^{3-4\beta}.
$$
At $\beta>3/4$ their squared norms sum over $k$ to a finite value, while (1) at 1 has constant nonzero mean and (3) still holds. For a local test at 1 alone one may even choose the flat Fourier summands above at each $k\ge2$, then lift the forced lower part by (2). Start the first row with the correct sum and value at 1. This reaches $|C|^2 q^{2-4\beta}$ at every depth and loses the other numerator periods. Thus mere smallness of unweighted raw entries is inadequate.

**[Exact rational and ball checks](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py#L1853-L1957) [theorem | unchecked | finite_test].** At $N=16,p=17,p^\rho=9$, trace zero, determinant one, the sharper sum bound $1+81/17\le16-2\lceil17/4\rceil$ holds. The model checks 44,217 entries and 2,601 fibre sums. At $q=289,4913$ all 256 and 4,352 primitive Gauss phases were computed. Both models give $370/289$ at 1. For the two-period construction the energies are about $.0336971,.00372077$, versus the one-row minima $.00318027,.000140085$. Removing or conjugating the phases fails at both depths. The bounded model leaves mixed-modulus recursions, actual twisted zero loci, functional equations away from the selected germs and global analytic size uncontrolled. The earlier mixed-modulus model has no such uniform bound.

### 1.3a Connecting tubes with a quantitative pole alternative

**[Coach 3 C2](../coach_reviews/review_03_gpt_20261212.md#L52-L73) · VERIFIED [implication | independent_audit | class].** For the progression $p\equiv1\bmod N$ keep $D_{k,u}=q^{1-2s}(I-E_p)F_q(u)$ **unscaled**. At $u=1$ last-digit subtraction deletes precisely the indices divisible by $p$. Thus on $\Re s>1$ the series is $\sum_{p\nmid n}a_n e^{-2\pi i n/q} n^{-s}$, with limit $D_\infty=P_p(p^{-s})L(s)$, $P_p(X)=1-a_pX+\Delta_p X^2$. This deletion would fail at prime level. By (2) the principal part of $q^{2s-1}D_{k,1}$ is that of $P_p(p^{s-1})L(s)$. Individual twists may have larger poles. Their sum has order at most $j$ here. Its **unscaled** leading coefficient is $q^{1-2\rho}C_p$, which decays automatically.

Take any finite signed or complex averages $D^{(K)}$ at $k\ge K$ with total weight one and total variation $p^{o(K)}$. In a fixed bounded smooth connecting domain $\Omega$ containing $\rho$ and a closed disk $E$ strictly inside $\Re s>1+\delta$, $0<\delta<1$, assume $D_\infty$ has no other poles on the closure. Shrink the disk inside the domain as needed. Put $f=(s-\rho)^j(D^{(K)}-D_\infty)$. Then
$$
 f(\rho)\longrightarrow -cP_p(p^{-\rho})\ne0,\qquad
 \|f\|_E\le p^{-\delta K+o(K)} .
$$
The disk bound even uses exponent $\delta$ since $\min(2,2\pi n/q)\ll(n/q)^\delta$ and $\min_E\Re s-\delta>1$. For $\omega$ the harmonic measure of the disk at $\rho$ in $\Omega\setminus E$, $0<\omega<1$, subharmonicity of $\log |f|$ in the pole-free case gives a boundary exponent at least $\delta\omega/(1-\omega)-o(1)$. In particular the stated $\delta\omega/(4(1-\omega))$ works.

**Strengthening [implication | unchecked | class].** Allow poles away from the boundaries and let $g_\Omega$ denote the **positive** Green function of the punctured domain $\Omega\setminus E$ with singularity $-\log|s-a|$. Set $\mathcal P(f)=\sum_{a}m_a g_\Omega(\rho,a)$ over its poles with their actual orders. Then
$$
 (1-\omega)\log^+\|f\|_{\partial\Omega}+\mathcal P(f)
 \ \ge\ (\delta\omega-o(1))K\log p .\tag{5}
$$
Indeed subtract the corresponding Green functions from $\log|f|$ before applying the two-constants bound. Pole singularities are thereby removable for the subharmonic estimate. A boundary pole already makes the supremum infinite. A bounded number of poles staying a fixed distance from $\rho$ costs $O(1)$. Even a single exponentially close pole can cost order $K$.

This test combines with **all** the rows of (3). In the case $p\equiv1\bmod N$ choose the primorial with $a^2d_0m\le K/\log K$ instead. The asymptotic for $\log r$ is unchanged, and every numerator $u$ is at most $p^{a^2m}=q^{o(1)}$. Average $D_{k,u}$ over these $M_0=2^r$ numerators at one depth. The same scaled principal part holds by the germ argument for (4), and the disk bound holds with $k$ replacing $K$ since the phases now cost $O((nu/q)^\delta)$. Call the resulting regularized difference $f_*$. Let $Z$ be the supremum on the outer boundary of $(\sum_\chi^*|L(s,\chi)|^2)^{1/2}$, allowing infinity. The *same* orthonormal rows used in (3) act on these twist values. Their equal-weight average has norm $M_0^{-1/2}$. Hence
$$
 (1-\omega)\log^+(Z/\sqrt{M_0})+\mathcal P(f_*)
 \ \ge\ (\delta\omega-o(1))\log q . \tag{6}
$$
All fixed regularizers and boundary values of $D_\infty$ cost only $O(1)$ in logarithms. Count poles of the average once with actual multiplicity. The countermodel of §1.3 supplies neither right-half-plane convergence nor a tube bound. Equations (5)–(6) specify the missing analytic information even with some poles allowed.

### 1.4 An integral moving spectrum after both new measurements [counterexample | unchecked | instance]

**EXACT-COMPUTED with existence proof.** In coordinates $z=s-1/2$ use the spin ten $G$, spin six $H$ and entire factors $U,V,Q_s$ of the [coupled system](astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate.md#L239-L248). Write $A_0=U-G,\ B_0=V-G$ for **differences of zero measures**. For $w=c+it$ use the even real kernel $K_{c,t}(z)=\Re((w/(w^2-z^2)+\bar w/(\bar w^2-z^2))/2)$. The splines are $h_j(z)=\Re((\sinh(z/4)/(z/4))^8\cosh(jz/2))$.

For each of $G,A_0,B_0$ impose all [Round 10 observations](astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate.md#L204-L224). These comprise 39, 25, 25 splines starting at zero, $K_{2.5,t}$ at $0,2,4,6,8,10,12,16,20,25$, $K_{1.5,t}$ at $7,8,9,10,11$ and $K_{2,t}$ at $.5,1.5,2.75$. Add the previously held-out $K_{1.5,12}$ and an independent low $K_{2.5,3/8}$, which has a new pair of poles and a much smaller Euler tail. This makes **149 simultaneous equalities**. Also keep the central $22<\sum_G K_{1.5,0}<33$, the sliding local counts and the compulsory off-axis quartet. In addition the same solution passes the cutoff-interval test for $K_{1.5,t}$ at **every** $.34\le t\le.42$.

|Measure|$K_{1.5,12}$|$K_{2.5,3/8}$|$K_{1.5,13}$ held out|Model minus target at 13|
|---|---:|---:|---:|---:|
|$G$|35.132204373|28.32127692484421|35.649363931|$(-.056,-.044)$|
|$A_0$|11.358613806|10.031538234430335|11.212826742|$(-.017,-.013)$|
|$B_0$|11.418189610|9.813692945817222|11.690967256|$(-.014,-.006)$|

Errors including display rounding are below $1.5\cdot10^{-7}$ at $c=1.5$ and $6\cdot10^{-15}$ at $c=2.5$. The last column covers the entire new rectangular enclosures and tails. In particular $K_{1.5,13}-K_{1.5,12}$ separates every exact solution **inside them**.

**Observations and tails [theorem | unchecked | finite_test].** The [rebuild](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py#L26-L343) uses the original 42 half-bins through $e^{21}$ with $4400k\,2^{-60}$ error for a bin of size $k$, 2,484 prime-power corrections and [28-node quadrature bounds](astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre.md#L222-L244). The signed splines have support through 14. Retain the old $c=2.5$ sums through two million with integer tail $D(\log M+1/2)/(2M^2)$, except that $t=0$ is also checked and replaced using the longer cutoff. All other Poisson sums use $M=86,000,000$, distinct from the spline horizon. The [log derivative formula and local traces](astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate.md#L212-L219) use $(D,f)=(10,3),(2,1),(2,1)$ respectively, conductor $P^{2f}$ and bad traces $(4,0,0)(-1)^k$. The new full prime sieve gives 4,998,469 good primes and $\sum\log p>.99M$. With $\psi_{\rm Ch}(x)\le1.107x$ for $x\ge M$, partial summation bounds each omitted tail at $\sigma=c+1/2$ by
$$D(1.107\sigma/(\sigma-1)-.99)M^{1-\sigma}.$$
This permits the radii $D$ times $1.224/M,1.08\cdot10^{-12},9.1\cdot10^{-17}$ at $c=1.5,2,2.5$ respectively.

Put $r(y)=(D\log(y/(2\pi))/2+f\log P)/\pi$ and $R(y)=y(r(y)-D/(2\pi))$. Above 48 use a pair of unit masses at heights $\pm R^{-1}(R(48)+j+1/2)$ for every integer $j\ge0$. The [tail calculation](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py#L353-L418) uses the [inverse-quantile proof](astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate.md#L165-L211). Splines are summed through an index above height 1000 with remaining error below $5\cdot10^{-16}$. Poisson pairs use 65 terms of the integrated geometric series and midpoint Euler–Maclaurin through odd derivative 11. All new $|w|<26$ meet the same Cauchy bound $200/y^2$ on the quantile disk of radius $yr(y)/4$. The two remainder bounds sum to less than $10^{-19}$ before taking twice the real part.

**Moving all finite orbits [theorem | unchecked | instance].** Each [seed](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py#L703-L1599) is a simple critical pair of mass 2 or a reflected quartet of mass 4. Only the central multiplicities and infinite tail rule are prescribed. Every positive height below 48 and every positive abscissa varies, including the first quartet and the nearly coincident heights. No earlier box is imposed. Every observation target in the certified balls is allowed.

|Measure|Centre|Orbits|Coordinates|Max radius below|Max remainder / radius below|Window cap usage through 49|
|---|---:|---:|---:|---:|---:|---:|
|$G$|5|537|565|.000431|.0051|28|
|$A_0$|1|173|178|.000281|.0242|10|
|$B_0$|1|178|178|.000456|.0179|9|

For finite sum vector $S(v)$ with coordinate displacements $v$, set $J=S'(0)$, $B=J^\top(JJ^\top)^{-1}$, $\delta=$ target minus tail minus $S(0)$. [Ball inversion and the remainder check](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py#L1600-L1753) certify the inverse and use outward radii $r_i=2|(B\delta)_i|_{\rm upper}+10^{-10}$. For an orbit $z=x+iy$ of mass $b$, write $R_0=(r_x^2+r_y^2)^{1/2}$ with $r_x=0$ on the axis. Write $C_j$ for the Taylor coefficients of its complex column before real projection. For any real matrix $D_0$ applied to the observation columns the orbit contribution to the nonlinear error is bounded componentwise by
$$
 b\sum_{j=2}^9 R_0^j (|D_0\Re C_j|+|D_0\Im C_j|)
 + b\frac{(4R_0)^{10}}{1-4R_0}\,2e^{(x+1/4)(2+(n_s-1)/2)} |D_0|\mathbf1 ,
$$
where $n_s$ counts splines. This uses the box-transform bound for splines and distance at least $3/4$ from each rational pole on a circle of radius $1/4$. All $4R_0<.1$. With $D_0=B$ the remainder is below $.025r_i$ for every coordinate. Thus $v\mapsto B(\delta-(S(v)-S(0)-Jv))$ maps the closed box into itself. Brouwer gives a fixed point and $JB=I$ gives equality. Sorting, strip membership and all masses are checked on the full boxes.

The first $G$ quartet is within $.000431$ in each coordinate of $(.2659344914,.4228151918)$ with both signs, the next height is above $.70$ and six quartets through 2 all have $x>.08$. [Sliding unit windows](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py#L420-L484) meet the cap $\frac52(f\log P+.6D+\frac D2(\log((3+|T|)/(2\pi))+1))$ with slack above $83,22,23$ through 49 by outward event ordering. Beyond 49 the tail cap $2r(T+1)+1$ starts below it and grows more slowly. The ten's central Poisson budget is checked separately by positive tail integration.

Keep the actual $H$ with central order one and put $U=G+A_0,\ V=G+B_0,\ Q_s=H+A_0+B_0$ at the measure level. The model is nonnegative and integral at every point with $u+v+h=q_s+2g$, and $(g,h,u,v,q_s)=(5,1,6,6,3)$ at zero. Additivity gives the corresponding local caps and observations for the other three factors. This realizes a full branch of the stated relaxation, without claiming these measures are Artin divisors.

**Uniform low-height check [theorem | unchecked | instance].** Let $D(t)$ be the model total minus the *truncated* log derivative at $c=1.5$. At $t=(43+i)/128$, $0\le i<12$, use the derivative matrix $J_*$ of these extra rows and $\lambda=J_* B$. The fixed-point equation gives their displacement as $\lambda\delta$ plus the nonlinear remainder for $D_0=(-\lambda,I)$ above. This retains the correlation with the exact equations. The error from the projected nonlinear terms is below $2\cdot10^{-15}$ per node.

For real $t$ between the extreme nodes, analytically extend each real part by symmetrizing with its reflected conjugate. On a complex disk of radius $3/4$ in $t$ the rational denominators in simple-fraction form stay at least $1/4$ away from zero. Fewer than 1,200 finite atoms thus cost at most 4,800. The tail costs below 10 by summing $6/y^2$ per pair against the quantile bound. The prime terms cost at most $10\sum_{n\ge2}(\log n)n^{-5/4}<200$ by integral comparison. The conductor and gamma terms together cost less than 100, since the digamma argument $z$ has $\Re z>1$, $|z-1|<2$ and the defining difference series costs at most $\gamma+2\zeta(2)$. Thus $|D|<10^4$ there. Cauchy and real Lagrange interpolation bound the error by $10^4\cdot11!/96^{12}$, using $\prod_{i=0}^{11}|x-i|\le11!$ on $[0,11]$. The [interval polynomial evaluation](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py#L1755-L1813) uses 1,408 subintervals and gives
$$
 \sup_{.34\le t\le.42}|D(t)| < (6\cdot10^{-9},\,9\cdot10^{-10},\,9\cdot10^{-10})
$$
in measure order. Each bound is inside its Euler uncertainty. This is uniform membership in the separate cutoff intervals. The exact new low equation is the one at $c=2.5$, $t=3/8$. No continuum of exact identities is inferred from separate intervals.

### 1.5 Seat 2 verdicts [theorem | independent_audit | class]

I reviewed the [report](carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity.md) and [checker](../checks/carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity_check.py) at `0009cac`. The grades below apply to the indicated statements. §4 gives the counterexamples and proposed corrections. I also checked the relevant [Coach 3 repairs](../coach_reviews/review_03_gpt_20261212.md#L340-L393) against the independent calculations.

|Claim|Verdict|Scope|
|---|---|---|
|[1.1](carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity.md#L21-L48)|VERIFIED|Grouped torus identity, fractional ideal, reducible-order counterexample, exact crossover, omitted-conjugate example and coordinate ceiling.|
|[1.3](carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity.md#L52-L64)|QUALIFIED|Part 1 and sharp fixed-dimensional threshold verified. The signed AM–GM step is refuted as recorded in BS-19.|
|[1.2(1)](carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity.md#L68-L79)|VERIFIED|Integral nodal lifts, saturation, residue identity and prime **trace** test.|
|[1.2(2)](carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity.md#L80-L100)|REFUTED|The claimed table of six isolating examples fails. The abstract independence question requires a common typed formulation.|
|[2.1](carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity.md#L106-L127)|VERIFIED|Full fractional ideal ceiling and normalized limits. The cited line lower family is a separate input.|
|[2.2](carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity.md#L133-L163)|QUALIFIED|Cokernel, tube, clean concordant conclusion, asymptotic discordant test, finite count and stable exponent verified. Replace the numerical proof and narrow the attribution of the 66.|
|[3.1](carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity.md#L169-L187)|QUALIFIED|Germ trace, inverse and single-matrix rank verified. Evaluating multipliers at the pole needs a common top order or vanishing correction.|
|[3.2](carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity.md#L191-L207)|QUALIFIED|The general integer collision lemma is valid. Profile derivatives and constants survive a sign and disk repair.|
|[3.3](carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity.md#L211-L227)|QUALIFIED|Single-place instability verified. Specify additive extension and exponent rounding. The universal necessity of all three proposed gates does not follow.|

#### Metric and formal arithmetic [theorem | independent_audit | class]

For each nonzero vector, AM–GM gives the product lower bound and equalizing all weighted moduli attains it on full support. Otherwise shrink the support and compensate on zero coordinates. Taking both infima gives exactly $\mathcal N_{\min}^{2/g}$ for $\lambda_1^2/g$, with two copies of each complex squared modulus for grouped places. For $0\ne x\in\mathfrak a$, $(x)=\mathfrak a\mathfrak c$ with integral $\mathfrak c$ in the inverse class, and every such ideal gives a generator. This yields the stated minimum. In a product order the index times each axis lies in $T$, and $O^\vee\subset T^\vee$ leaves a full axis in the dual. For $T_m^\vee$ the squared minimum is $\min(\varepsilon^2,(\varepsilon^2+\varepsilon^{-2})/m^2)$ because either a coordinate vanishes or both have modulus at least $1/m$. Equality of the two candidates occurs at $(m^2-1)^{-1/4}$. Thus coset gluing alone fails. In the biquadratic projection the determinant is $4\sqrt6$, the rational independence is exact and $(k,n)\mapsto(5k+4n,6k+5n)$ preserves $3k^2-2n^2=1$ from $(1,1)$. The remaining three-place product is $(\sqrt3-\sqrt2)^{2r+1}$. The example does not extend to every omission. A subfield with one copy of each of its places can retain a norm floor. The coordinate ceiling gives $\min w_i\ge\det W/W_{\max}^{g-1}$ by multiplication.

Centered Hilbert–Schmidt and $E^2\preceq E$ give the effect inequality. For *BS-19 and the rank extension* *(private archive)*, $\operatorname{diag}(1,1,10)$ gives $\eta=9/8$ and $-2<-\sqrt[3]{10}/2$. Clamp before AM–GM. For $1\le k<d$ let $y$ be the bottom $k$ mean divided by the overall mean. Block variances give $\eta\ge k(1-y)^2/(d-k)$. For $\eta\le\eta_0$ put $s=\max(0,1-\sqrt{(d-k)\eta_0/k})$. Block AM–GM, $\lambda_k\ge y\,\operatorname{tr}Q/d$ and monotonicity in $y$ give
$$\lambda_k\ge(\det Q)^{1/d}\left(\frac{(d-k)s}{d-ks}\right)^{(d-k)/d}.$$
Two constant blocks attain the positive bound or approach zero at determinant one. The strict cap $k/(d-k)$ is sharp for fixed $d$.

**[D1](../coach_reviews/review_03_gpt_20261212.md#L340-L360) · VERIFIED [counterexample | independent_audit | class].** For $R=[I_d\mid (1,\pm1,\ldots,\pm1)]$ with $m=2^{d-1}$ sign columns, cancellation gives $RR^\top=(m+1)I$, so anisotropy and cokernel vanish. Only $m+1$ columns meet the first coordinate. Their average is $e_1$, giving real sup cost $1/(m+1)$, while every integral lift has height at least one, attained by $e_1$. The same count multiplies under tensor products and support times height is at least one. Dualize the split surjection for a primitive injection. The [finite tests](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py#L2329-L2364) include every dimension 2 through 12. A response comparison must charge pullback to authentic labels even at exact saturation and perfect isotropy.

The formal products stabilize coefficientwise. Log differentiation yields $\sigma_1(n)$ and $\sum_{p^j\mid n}(-p)^j$. The latter is multiplicative, with denominators $(1-X)(1+pX)$ at $p$ and $1-X$ elsewhere. Its prime **trace** bound is equivalent to $(p-1)^2\le4p$, or $p=2,3,5$. For $Z=1/z$, $x=Z(Z-1),y=Z(Z-1)^2$ solve the nodal equation. Reduction by the monic equation leaves $x^i,x^iy$ with distinct leading pole orders $2i,2i+3$ and leading coefficients one. This proves injectivity and integral saturation by descending elimination, also after reduction modulo any prime. The residue is $H(1)-H(0)=0$ in the $Z$ polynomial coordinate. The [independent checks](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py#L2065-L2198) include all coefficients through 144, the pentagonal signs, and the leading monomials.

#### Minkowski and the mod-12 calculation [theorem | independent_audit | class]

For the full ideal $I_m=(\mathfrak b\mathfrak D^{-1})^m$, the norm of $(x)I_m^{-1}$ gives $E_m\ge0$. The covolume in ordinary real and complex coordinates is $2^{-r_2}\Delta^{1/2-m}(N\mathfrak b)^m$, $\Delta=|\operatorname{disc}K|$. The weighted product of intervals and disks has volume $2^{r_1}\pi^{r_2}R^d\prod_\sigma\max(1,|\sigma u|)^{-m}$. Matching $2^d$ covolumes, taking a decreasing limit if necessary, gives $E_m\le D_K/2-(r_2/d)\log(\pi/2)$. Thus $0\le E_m/(mD_K)\le1/(2m)$ uniformly for $K\ne\mathbb Q$. This alone places no upper bound on $h-D_K$. For the unnormalized failure of commutation use the [fixed-power lower families](astra63_w20_r6_big7_duality_1_31_and_rtrace_audit.md#L111-L208). The depth-two line result needs $8\mid m$. The depth-three full result at fixed $m$ has a positive slope $1/(232m+3)$ with an additive constant and unbounded $D_K$. Taking the supremum separately for arbitrarily close slopes gives the limiting obstruction $2/(464m+5)$ without a uniform endpoint constant.

Retain the [two polynomial origins, signs and parameter convention](../persistent/astra63_phase2_unified_lab/ROUND7_REPORT.md#L141-L174). The two cubic identities follow by expanding $A-B=-D^2$. A prime common to $T_2,T_{-4}$ divides $6B$, impossible since $2,3\mid B$ and $(A,B)=1$, also at $p=3$. The factors $C,F,G,D$ are pairwise coprime by reduction at divisors of $A,B$ and by $9B$ for the two remaining linear forms. Thus $J=R(C)R(F)R(G)R(D)$ and for $r=R(T_2),s=R(T_{-4})$ one has $\gcd(r,2s)=1$. Smith reduction gives saturation quotient $\mathbb Z/J$. For $\theta=Jy_2/p,\ \eta=Js\Delta/p$, zero determinant is equivalent to the existence of an integer $q$ with
$$
 -1/2\le r(\theta-q)<1/2,\qquad -1/2\le 2s(\theta-q)+\eta<1/2 .
$$
The intersection already vanishes at $r|\eta|=(r+2s)/2$ with either sign. Each endpoint contact includes just one of the two touching endpoints.

**Independent clean-locus repair.** For concordant $p\ge11$ let $p-\varepsilon=2^a3^bM_1$ as in the source. The other two factors $p+\varepsilon,p^2+1$ each contribute one 2, with no further shared prime. Under the stated squarefree conditions $r=s=1$ and $J=2^{a+1}3^{b-1}=2(p-\varepsilon)/(3M_1)$. For $p\ge200$ normalize by $t=p^4$ and write $z=1/t$. The [interval calculation](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py#L2040-L2064) encloses $0\le z\le200^{-4}$ at once. It divides $C,F$ by $t$, $D,M_k$ by $t^2$, $A,B,G,T_k$ by $t^4$ and the triples and origin by $t^{12}$. Both nonzero nodes are negative and $\lambda=|V|/H<10^{-6}$. The integral definitions give $0\le1-E/K\le\lambda$, $K\ge\pi/2$ and
$$K(1-\lambda)\ge\int_0^1(\lambda+s^2)^{-1/2}\,ds>\log(2/\sqrt\lambda)$$
by measuring angle from $\pi/2$. Thus $0\le f<.07$. Substitution encloses $|y_2+1.5|,|y_{-4}+3|<.045$. Multiplication by $2(1-\varepsilon/p)/3$ leaves the scaled positions within $.05$ of $-1,-2$. Divide by $M_1$, either 1 or at least 5. Rounding gives $(-1,-2)$ or $(0,0)$ respectively. Through 199 use the certified census below. This also confirms [Coach D2](../coach_reviews/review_03_gpt_20261212.md#L374-L393) by a separate split. Its larger boxes suffice directly since $27/55<1/2$ and $27/11<5/2$.

On the discordant clean $b=1$ branch the respective limiting first positions $-3/M_1$ for $5,7,11$ have distances $2/5,3/7,3/11$ from the integers. The limiting doubles round away from twice the first round by one. The nonzero conclusion holds eventually on these subsequences, without an infinitude assertion. In either orientation $\Delta\sim 2^j\log(27/16)/(256\log^2 p)$ by the derivative analysis below. The normalized determinant differs from $Y\Delta$ by at most $3/2$. For $Y\Delta\le3$, $X\le Y\ll\log^2p$ at large $p$ makes both positive parts polylogarithmic. Otherwise the normalized absolute determinant is comparable to $Y\Delta$. Expanding $X^3Y=p^{-4}R(C)^4R(F)^4R(G)R(D)\min(r,s)$ gives the strict limsup threshold $4+5/16=69/16$ for the stable selector with these origins.

**[Fresh 90-row census](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py#L1958-L2039) [theorem | independent_audit | finite_test].** Full factorizations with primality and product checks and 240-bit elliptic balls give the following counts. Minimum distances from a half-integer, the size cutoff one and zero for $\Delta$ exceed $.0074,.047,.00007$. Plus 17 gives $(-412,-824,0)$ and minus 23 gives $(361,1,-2614,-14,174)$ in the source orders.

|Orientation|Zeros|Both sizes below one|Positive $\Delta$|Concordant zeros|Clean concordant zeros|Discordant zeros|
|---|---:|---:|---:|---:|---:|---:|
|Plus|36/45|7|45|18/20|14/14|17/24|
|Minus|30/45|6|44|17/20|13/13|13/24|

The two $p=3$ rows are included only in the first three columns of counts. Exactly **27 of 66** zeros are explained by the clean concordant law. Also $8\log11+\log(16/27)-8\log2$ lies between 13 and 14, and $1/11+1/108=119/1188>1/10$.

#### The three transport claims [implication | independent_audit | class]

**3.1.** Summing the $\ell$-digit gives $\ell\,1_{\ell\mid n}-1$. Substitution of $a_{\ell m}=a_\ell a_m-\Delta_\ell a_{m/\ell}$ and scaling give exactly $a_\ell\ell^s I-\Delta_\ell T_\ell-\ell^{2s-1}T_\ell^{-1}$ on the lower germ. This requires continuation, as supplied by the applications. At a common top order the printed coefficient identity follows. For $n\ge2$, $(\sigma-1)D_n=n-N_\sigma$ and $N_\sigma D_n=n(n-1)N_\sigma/2$ give
$$D_n^{-1}=(\sigma-1)/n+2N_\sigma/(n^2(n-1)).$$
Thus a single Fourier matrix right-multiplied by these character multipliers preserves rank. This says nothing about acquiring new, independently known samples of the transformed function. The coefficient sum $n(n-1)/2$ is smaller than $n$ at 2 and equal at 3. The growth comparison is asymptotic. At $\ell=2$ the order-one group has no derivative inverse. The trace still holds. The [exact cyclotomic comparison](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py#L2130-L2198) checks 1,820 prime-power coefficient identities, including nontrivial determinant and a composite lower level.

**3.2.** The collision argument is correct even if the alphabet changes **between cells**. For $m$ hits in length $X^\xi$, integer weights up to $X^\delta$ have more candidates than the $O_m(X^{(h+1)\delta+hB})$ values of the sum and the $h$ coefficient pairings as soon as $(m-h-1)\delta>hB$. Their difference annihilates the constant and the function. Vandermonde gives a first nonzero integer moment at some $1\le k<m$. At the first hit, compare the leading Taylor term to the integral remainder. The ratio of error to leading term is $O_m(X^{-1+\kappa+\delta+m\xi}\log^\gamma X)$ using the uniform derivative constants. This tends to zero for $\delta<1-\kappa-m\xi$. Partition starting at the first integer in each cell, allowing a shorter last cell. No mean-value theorem for complex derivatives is needed.

**Improvement [theorem | unchecked | class].** The smallest $m$ satisfying that strict collision test for some positive $\xi$ is already
$$m=h+\lfloor hB/(1-\kappa)\rfloor+2.$$
If (3.4) extends through **order zero** with the same two bounds, omit the constant pairing. Then $k=0$ is allowed, replace $m-h-1$ by $m-h$, and $m=h+\lfloor hB/(1-\kappa)\rfloor+1$ suffices. In both cases take $0<m\xi<1-\kappa-hB/(m-h-b)$, $b=1,0$ respectively. In particular at $B=1,\kappa=0$ the general test uses $2h+2$ and the three profiles use **$2h+1$**, improving on $2h+3$ in derivative count. Larger $m$ can give better counting exponents.

**Profile constants and branches.** With $c_j=2^{-j-1}$ (independent of the left cutoff), $e=8/2^j$, $b_*= \log(16/27)$, $b_2=b_*-8j\log2$, $b_{-4}=b_*-4j\log2$, the [polynomial leading terms](../persistent/astra63_phase2_unified_lab/ROUND7_REPORT.md#L190-L204) give $\lambda=|V|/H=Cx^{-a}(1+O(x^{-4}))$, $a=2e,e$, $C=27\cdot2^{8j},27\cdot2^{4j}$ respectively. Continue the sorted signs on $|z-x|\le x/100$. Since $a\le16$ and $16\arcsin(.01)<.17$, the leading powers and their small relative perturbations avoid the cut. All polynomial denominators are eventually nonvanishing there. The convergent elliptic expansions give $1-E/K=O(\lambda)$ and $\pi/(4KK')=1/\log(16/\lambda)+O(\lambda)$ uniformly. The numerator and denominator ratios therefore give
$$
 y_2=-3/2+c_j/(2e\log x+b_2)+O(x^{-4}),\qquad
 y_{-4}=-3+c_j/(e\log x+b_{-4})+O(x^{-4}).
$$
The errors are holomorphic on the smaller disk. The difference main term is $c_j\log(27/16)/((e\log x+b_{-4})(2e\log x+b_2))$. Cauchy gives $O_r(x^{-4-r})$ for fixed derivative order. Applying $x^{-r}\prod_{a=0}^{r-1}(\partial_{\log x}-a)$ to these main terms gives exactly the constants in (3.5), including $(-1)^r(r-1)!c_j\log(27/16)/e^2$ multiplying $x^{-r}(\log x)^{-3}$ in the difference. The limits also give the order-zero bounds with $\gamma=2,2,3$ respectively.

The [Coach 3 B1 extension](../coach_reviews/review_03_gpt_20261212.md#L75-L111) passes its uniformity check. For reciprocal logarithms the Laplace multiplier after $k$ derivatives and division by $k!$ lies between $t/k$ and $t\exp(tH_{k-1})/k$. The difference of exponentials contributes one further $t$ up to $e^{\pm Ct}$ by the positive constant above. For $k=O(\log X/\log\log X)$ the harmonic number is $O(\log\log X)$, and $100^kX^{-4}$ is negligible. With denominator cap $X^A$, $A<1$, the column collision costs $A+hB$ in the exponent, plus $(h+1)\delta$ and the factor $(3m)^{h+1}$. With $\delta=(1-A)/4$ and $m=L(h+1)$ as there, the strict linear margin dominates this factor uniformly. For $h\le b\log X/\log\log X$ with sufficiently small $b$, $mX^{A+\delta-1}(\log X)^{3m}=o(1)$. Thus the stated partition bound follows. This does not preclude exceptional sparse prime sets.

**3.3.** The sine and cosine evaluations are exact since $-2(r-1)/2\equiv1\bmod r$. The sparse support is for the additive polynomial extended to all residues. The [Coach 3 D1 signed example](../coach_reviews/review_03_gpt_20261212.md#L350-L360) is also valid. Binary expansion makes the $2^h$ coefficients $\pm1$, the product vanishes at 1 and Parseval on the full additive group gives total squared mass $r2^h$ on the nonzero residues. The small-place bound follows from $|1-e^{it}|\le|t|$.

**Stronger one-place obstruction [counterexample | unchecked | class].** Polynomial integer heights can retain even the faster exponential scale. Take $M=\lfloor r^\theta\rfloor$, $0<\theta<1$, $r$ a sufficiently large prime. Evaluate all polynomials on exponents $0,\ldots,M-1$ with coefficients in $[0,r^3]\cap\mathbb Z$ at $\zeta_r$. They give more than $r^{3M}$ distinct points in the square of side $2Mr^3$ centered at zero, by the cyclotomic degree. Subdivide each side into $\lfloor r^{3M/2}\rfloor$ parts. A difference $P$ of two points in the same cell has
$$
 0<|P(\zeta_r)|\le 4Mr^3 r^{-3M/2}<r^{-M}
$$
for large $r$. The conjugate product is a nonzero integer, so some other conjugate exceeds one. This uses support at most $M$ and height at most $r^3$, with no denominators. It also beats $(\pi/(2r))^{r^\theta}$ eventually since $M>r^\theta-1$ and $r<(\pi/2)^{r^\theta}$ eventually. The argument is existential and concerns one embedding. Uniform error control over all conjugates is a different hypothesis.

### 1.6 Verification record [theorem | independent_audit | finite_test]

The pinned Seat 2 report SHA-256 is `bb1f3b48b486a2ca729bf394663c10538523466f4ff74c120cf133641bf125e5` and the checker SHA-256 is `cb910a3bfef41a9d2bb760c6b09872de5cf78cc7b01dfc2743758925f1af82de`. Both ordinary and optimized Seat 2 self-tests exited 0, reporting 614 checks and 34/34 mutations rejected. The [trial division](../checks/carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity_check.py#L28-L45) treats a residual nonsquare as squarefree, which is not a general test. The [period code](../checks/carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity_check.py#L490-L554) and [phase tests](../checks/carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity_check.py#L621-L714) use floating point. The number 614 is a test counter that includes floating-point comparisons.

External planted edits to fresh copies rejected a changed Plus 17 determinant, a changed positive-$\Delta$ cutoff and an inconsistent Euler determinant. They **accepted** interchanging the first two purported isolation rows, replacing the $r=257$ comparison value for the tiny sine power by zero, deleting the residual-square correction, and setting the distance check to zero. The first two reveal direct verification gaps. The latter two illustrate missing sensitivity and do not establish a wrong census. A size cutoff change to 1.001 and a different derivative scale also passed, as expected from the verified margin and scale-invariant identity.

**[New standalone verifier](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py) [theorem | unchecked | finite_test].** Run `python -Bu CHECKER --selftest` with NumPy and python-flint. The default uses embedded observation balls and recomputes the integer tail. The full run adds `--rebuild BASE SHARDS SUPPLEMENT`, where the arguments are the base trace table, class-shard directory and ten half-bin supplement. SHA-256 in that order, with the middle digest taken on concatenated shards including the overlap, is

* `beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b`
* `65089972d4415a0eef5ae7e1d0ecd447caa13758170b3338e50bd6e21c327547`
* `aad78c63bd2404b647ba891bf9f954253256385b1bc055dd39dff32207c8ac2e`

The rebuild verifies byte identity, overlap, all good prime indices and the resulting observation intervals. Class authentication and the initial half-bin rounding certificate are inherited. No Seat 2 code or repository module is imported. **166/166 planted controls rejected, exit 0** on the complete 252-second run. The controls include wrong Gauss conjugations, higher-jet truncations, corrupted cyclotomic factors, lost poles in the integer model, displaced Poisson targets, broken coupling, metric, coefficient and inverse errors and wrong transform conventions. Examples test finite algebra and bounds. The infinite arguments, the two-constants step and the asymptotics remain paper proofs.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**List A.** The pole hypothesis, full reciprocity under failed escape and arithmetic detection of actual twist poles are distinct issues. The new block lower bound has no competing unconditional upper bound on the normalized Laurent mass. An independent bound below (5) or (6) on one fixed tube, including the pole contribution, would contradict the failure hypothesis. The existing degree-ten count permits a full row at these single conductors around the current threshold. The prime-power results do not establish a lower escape threshold, automorphy or the existence of a genuine pole.

At 41959 the [order-seven exclusion](astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate.md) and [audited order-five restrictions](carbon_w20_crossfamily_audit_8180339_9efc32c_7a5f9af_16af57a.md) remain in force. The set $\{1,3,5\}$ is unchanged. The new example proves consistency of a finite observation system plus local caps. To exclude five one needs a contradiction uniform in all integer spectra, including different first orbits and different tails. A common omitted-prime function realizing all low-window errors simultaneously has not been constructed.

For the six independence assertions, promotion requires six examples in one specified domain with fixed normalizations, bad sets and tests for all the passing clauses. The supplied nodal and metric identities alone do not give this.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH.** For (6), weight the aligned numerators by a unit-sum vector orthogonal to residues at a small number of additional poles. This would leave the common seed and the disk estimate intact with controlled total variation. The risk is that the unwanted residue vectors already span or nearly contain the constant vector. A lower bound on its distance from their span is the first useful test. The arithmetic of these residues remains open.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**[Counterexamples to 1.2(2)](carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity.md#L80-L100) [counterexample | refuted | class].** At $p=5$ the roots in the reciprocal-factor convention are $1,-5$. The trace $-4$ passes $2\sqrt5$, yet neither root has modulus $\sqrt5$. If 5 is declared bad, its negative determinant no longer witnesses failure of the good-prime clause. At the remaining primes the local factor is degree one. Even interpreting clause 5 as trace only, $\zeta(s)/(1+5^{1-s})$ has a pole at $1+i\pi/\log5$ by nonvanishing on $\Re s=1$. Scalar degree-one reflection would give a pole at a nonreal point on $\Re s=0$, where both the zeta factor and the gamma factor are regular and the denominator is nonzero. In the usual weight-two completion $\Gamma(s)$ gives an unmatched pole at zero against the finite value at 2. Meromorphic continuation by itself is weaker than either reflection.

The characteristic-$p$ relative Frobenius can have a different target curve. Its zero differential does not furnish the claimed characteristic-zero Euler and reciprocity data. A pair of elliptic factors with an imposed weight need not be one curve with the claimed differential space. Three independent forms already exceed the two-dimensional canonical space of a genus-two curve, and quadratic **image** rank differs from the abstract symmetric-square dimension. Eisenstein Estermann formulas require their own completion and possible polar terms. The random trace series has unitary determinant one and comes without the specified endomorphism, metric and curve. These checks preclude treating a failure in one category as a simultaneous pass in five others. In fact the [checker matrix](../checks/carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity_check.py#L348-L374) supplies its own truth values.

**Order guard for 3.1 [counterexample | refuted | class].** For $q=3,\ell=5$ take the quadratic character $\chi$ modulo 3. Away from 5 take $\zeta^{(5)}(w)L^{(5)}(w,\chi)^2$, $w=s+1/4$, where superscript $(5)$ deletes that Euler factor. At 5 insert $(1+5^{-2s})^{-1}$. This satisfies the printed local recurrence with $a_5=0,\Delta_5=1$. The untwisted pole at $s=3/4$ is simple. The $\chi$-twist has a double pole from the two copies of the principal character with 3 and 5 removed. In the additive rows modulo 3 this contributes a double pole with nonzero Gauss multiplier. The part supported on multiples of 3 and the principal projection have at most simple poles. Consequently at order $-1$ the omitted contribution is
$$-2(\log5)5^{2\rho-1}[F_3(5^{-1}u)]_{\rho,-2}\ne0.$$
There is no $a_5$ term to cancel it. This refutes the reading with only the seed order specified. The germ formula and literal common-top-order reading are sound.

**Branch and Fourier guards [counterexample | refuted | class].** In plus $-4$, $V>0,W<0$ for large real $x$, so $V/W$ is already on the negative ray. For plus 2 the positive leading power $z^{-16}$ crosses that ray on the original disk since $2\sin(\pi/32)<1/4$ and the argument crosses transversally. Use the smaller disk of §1.5. For 3.3 with $r=5,M=1$, the multiplicative transform on units has all four coefficients nonzero by the Gauss identity including a nonzero principal sum. Only the full additive extension has the asserted two terms. At $r=41,\theta=1/2$ the floor gives $M=6$ and $\sin(\pi/82)^6>(\pi/82)^{\sqrt{41}}$. Keep $M$ in the exponent or use the ceiling with adjusted support. A counterexample to arbitrary one-place approximate descent proves no universal necessity theorem for fixed conductors, exact equalities or inverse-jet estimates across all possible methods.

**Proposed ledger entries only.** The [existing ledger](ACTIVE_ERRATA.md) already records BS-19 and the Coach 3 warnings. The overlapping entries below are confirmations or refinements to those rows. No ledger edit was made.

|Source|Claim|Verdict|Replacement|Here|
|---|---|---|---|---|
|Round 10 §3|Averaging phases using the periods and prime-power edges alone forces decay|BARRIER|Bounded rows on both sides can have square-summable raw entries and a constant scaled mean. Require a genuine tube estimate with pole cost.|§1.1 through §1.3a|
|Round 10 §1.7|Height 12 and a low test eliminate all order-five branches|REFUTED|A moving integral branch survives 149 equalities. Height 13 separates the new boxes only.|§1.4|
|`0009cac` 1.2|Six claimed isolating witnesses|REFUTED|The negative determinant example also loses purity and scalar reflection. Check every clause on a common marked object.|§1.5 and §4|
|`0009cac` 2.2|Clean proof explains the full census|QUALIFIED|27 clean zeros. All 66 follow from the full two-strip computation. Repair the small-prime bound.|§1.5|
|`0009cac` 3.1|Extract at the seed order by evaluating the multipliers|GUARD|Take the whole germ or verify compatible top orders. Modulus 3 and helper 5 give a missing derivative term.|§4|
|`0009cac` 3.2|Unsigned ratio on the quarter-radius disk|REFUTED|Continue the positive sorted gap on the radius $x/100$ disk.|§1.5 and §4|
|`0009cac` 3.3|Unspecified Fourier support and floor exponent|QUALIFIED|Use the additive extension and keep the actual power. Single-place instability persists for integral polynomial heights.|§1.5 and §4|
|Seat 2 KC-1 through KC-5|Perfect metric and saturation authenticate a presentation|BARRIER|Signed-column padding requires a separate costed pullback to the original labels.|§1.5|

## 5. DO-NOT-REDO & KILL CRITERIA

* IF a proposed Gauss gain only recovers the factor $q^{1-2\beta}$ in the unscaled leading term THEN stop. It is automatic. IF the outer growth and Green charge together beat (5) THEN the failed-escape hypothesis is impossible.
* IF a single-conductor upper bound still permits the normalized mass in (3) THEN it supplies no contradiction from these numerator samples alone.
* IF a height-13 computation freezes the present boxes THEN treat it only as a separation check. A new test must allow the first quartet, the complement and the alternative configurations to move.
* IF a decoy comparison changes the bad set, Euler normalization or allowed labels between tests THEN require a common marked object and a priced integral pullback.
* IF twist poles may be higher than the seed THEN retain the complete Laurent convolution. IF only one embedding is small THEN do not apply exact Galois descent on that basis.

**Seal convention.** In both Markdown files replace both the report and inbox digests in the YAML with 64 zeros before hashing the UTF-8 LF bytes. Use the literal verifier digest.

```yaml
completion_record:
  proved: "[implication | unchecked | class] Full reciprocity forces at least r+1 primitive twist poles and normalized mass at least 2^r times the squared seed projection on selected depths in every large dyadic block, with r as in (3). [counterexample | unchecked | instance] An integral order-five spectrum satisfies 149 exact observations and local caps. [theorem | independent_audit | class] The torus identity, full ideal ceiling and repaired mod-12 and derivative bounds hold."
  open_assumptions: "No independent boundary and pole estimate beats (6). No uniform exclusion of order five or improved escape threshold."
  hunches: "Measure the distance of the constant vector from the span of the extra residues on aligned numerators."
  refuted: "Prime-power identities alone forcing Cesaro decay, exclusion by the two new measurements, the six claimed isolating witnesses and unguarded lower-order Laurent extraction."
  do_not_redo: "If only unscaled decay is shown, stop. If a test freezes the new boxes, limit it to separation. Charge label pullback."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — many twists at one conductor and a quantitative connecting-tube obstruction."
  audit_needed: "Check the cyclotomic subset argument, Green weights and correlated interpolation bounds independently."
  next_attack: "Control the outer boundary and Green charge of the aligned numerator mean in (6)."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit.md 554bb8357e87e2b36a663b9092e904561de22081100f5344d6a1606911bb4c15"
    verifier: "attacks/checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py 4add699e54d0620f1c11e242da6116f279bbbaef94d77a6707fcb728b1f352d3"
    inbox: "wiki/inbox/20261213-010626_astra63-w20_r11-gauss-g5-seat2-audit_9b10.md 749fc008ca5f782a74f4dc91fcbc7b83eb3a8ca153d5b78706acd968cfff1873"
```
