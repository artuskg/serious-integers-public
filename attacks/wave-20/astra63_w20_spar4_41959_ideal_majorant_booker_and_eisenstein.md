# W20 · Analytic sparring 4 — ideal counts, polar sets and all-cusps frames

**Decision.** The ideal-count replacement is valid. The exact unit cutoff using the infinite quintic ideal series for $T$ is **53,580,448,171** (supplement). The explicit simple-pole estimates give **55,133,346,697** for $T$ and **98,013,397,916** for $P$; even an oracle for the sextic series cannot lower the latter below **88,079,452,555** in this moment class. None fits the proposed run. Even *before* the moment bound, a positive integral using the **actual** absolute coefficients costs more than one through 23.5 and 44 billion, respectively. This does not bound a signed remainder from below. For the genuine even Artin doublet, **one pole forces infinitely many distinct poles of the same function**, not merely of other twists. At the frame end, there are native weight-one and threshold Maass analogues; multiplying by an Eisenstein series does not give a level-uniform change of norm.

Research baseline `1280ea4717006f8906b5edf35b9553aae368d451`; archive and local bindings rechecked, continuation at `6e5f528fbe854e13c5c5fd38c9fb3bcd72ff9b7d`. [Standalone verifier](../checks/astra63_w20_spar4_41959_ideal_majorant_check.py). Prior inputs: [field and local analysis](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L133-L180), [order cone and conductors](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L125-L181), [rotated kernel](astra63_w20_spar3_tilted_41959_weil_converse_and_rj_crossing.md#L9-L83), [T1 and T9](../persistent/twin_b_fable52_frontier/FINAL_REPORT.md#L25-L35), [R-5.1](../persistent/twin_b_fable52_frontier/FINAL_REPORT.md#L82). No ERH, self-square positivity, Artin holomorphy or automorphy of an unknown packet is assumed.

## List B — Proved / certified load-bearing claims

### B1. The fields and the true absolute Euler factors

Let $p=41959$, $h=x^5-x^4-18x^3-15x^2+13x+3$, $E$ its splitting field, $K_5=E^{A_4}$ and $K_6=E^{D_5}$, with $|D_5|=10$. Write $Z=\zeta$, $B=\zeta_{K_5}$, $U=B/Z=L_4$, $T=L_5=\zeta_{K_6}/Z$ and $P=L_{3_a}L_{3_b}$. The [exact tests](../checks/astra63_w20_spar4_41959_ideal_majorant_check.py#L192-L223) give five real roots, polynomial discriminant $p^2$, cycle types 5 and $(1,1,3)$ at 2 and 3, and two simple roots plus one triple root at $p$. The square discriminant places the group in $A_5$; the 5-cycle and 3-cycle force the full group (no subgroups of order 15 or 30). Index $p$ would give field discriminant one, impossible by Minkowski. Thus the quintic has one tame totally ramified cubic local factor and two rational factors at $p$. Inertia is a 3-cycle. Decomposition fixes the two singletons separately, hence equals inertia. The sextic action on the six order-five subgroups has two inertia orbits of size three. Consequently

| Field | Signature | Absolute discriminant | Character | Relative conductor norm | Induced absolute conductor |
|---|---:|---:|---|---:|---:|
| $K_5$ | $(5,0)$ | $p^2$ | cubic on $A_4$ | $p^2$ | $p^4$ for $T$ |
| $K_6$ | $(6,0)$ | $p^4$ | sign on $D_5$ | 1 | $p^4$ for $P$ |

Indeed the permutation conductor exponents are degree minus orbit count. The nontrivial cubic line induces the five, while the sign induces the triplet pair, by character restriction. Their inertia-fixed dimensions are 1 and 2 respectively, so both exponents are 4. Equivalently apply the conductor-discriminant induction formula to recover the relative column. The sextic sign is everywhere unramified, including infinity. Both completions are entire, all shifts even, signs $+1$ by the sextic and degree-twelve zeta ratios. The root conductor for **both** functions is $q=p^2=1760557681$, not $p$.

Write $[e_1,\ldots]=\prod_i(1-x^{e_i})$. Local *denominators* are:

| Class | $K_5$ | $K_6$ | $P$ |
|---|---|---|---|
| identity | $[1,1,1,1,1]$ | $[1,1,1,1,1,1]$ | same as sextic |
| order 2 | $[1,2,2]$ | $[1,1,2,2]$ | $(1+x)^2[2,2]$ |
| order 3 | $[1,1,3]$ | $[3,3]$ | same as sextic |
| order 5 | $[5]$ | $[1,5]$ | same as sextic |
| ramified $p$ | $[1,1,1]$ | $[1,1]$ | $[1,1]$ |

For $T$ divide the sextic denominator by $1-x$. The first two columns follow from the two permutation actions and $D=I$ at $p$; the third follows from the eigenvalues of the two rotations (at order five take both conjugate pairs). The Hecke ideal description already gives $|a_m|\le r_K(m)$, where $r_K$ counts integral ideals. More precisely,

$$
 |a_m(P)|=r_{K_6}(m)\quad\text{for every }m.
$$

At order two just replace $x$ by $-x$ in the sextic series. For $T$ the absolute series is the quintic series except at order three and at $p$. At order three $(1-x)/(1-x^3)^2$ has disjoint positive and negative supports; replacing the minus by plus takes absolute values. Thus the two ratios to the quintic series are $(1-x^2)/(1+x+x^2)$ and $(1-x)^2$, respectively, both decreasing for $0<x<1$. These are [exact identities](../checks/astra63_w20_spar4_41959_ideal_majorant_check.py#L536-L550), not a splitting-density heuristic.

### B2. An explicit simple-pole upper certificate and its sharp continuous cutoffs

Put $u=9/8$, $Y=20,000,000$, $d=[K:\mathbb Q]$, $A_K=\sqrt{|D_K|}\pi^{-d/2}$ and
$$
 H_K(x)=\log(x(x-1))+x\log A_K+d\log\Gamma(x/2).
$$
For $x>1$, $\Xi_K(x)=\exp(H_K(x))\zeta_K(x)$ is increasing. Indeed the completed function with endpoint poles removed is entire of order one and even about $1/2$. Pair zeros about $1/2$ in its Hadamard product: symmetric pairing cancels the genus-one corrections, evenness kills the residual linear exponential, and any central zero contributes its multiplicity separately. Each logarithmic derivative summand has positive real part $\Re(1/(x-\rho))$ as $0\le\Re\rho\le1$; the real parts converge absolutely. This needs no critical-line assumption. We use the standard analytic continuation, FE and order theorem for Dedekind zeta, not for an unknown Artin quotient.

For $\ell\le Y$ prime with denominator $D_{K,\ell}$ from B1 take the product of
$$
 (1-x)^d/D_{K,\ell}(x),\qquad x=\ell^{-u}.
$$
For the remaining primes the ratio is at most 1. These factors decrease in $x$: extract one $1-x$ per cycle and keep the positive geometric sums in the denominator. Let $C_K$ be the outward upper rounding of this product described below and $B_K=C_K\zeta(u)^d$. The following defines the **specific** global majorant being optimized, including its continuation past $u$:
$$
 \zeta_K(\sigma)\le M_K(\sigma)=B_K
 \begin{cases} \exp(H_K(u)-H_K(\sigma)),&1<\sigma\le u,\\1,&\sigma\ge u.\end{cases}
$$
The second branch uses monotonicity of the Dirichlet series. In the sharpened $T$ row multiply **both** branches by the rounded product of the additional B1 ratios through $Y$ at $u$: use their monotonicity for $\sigma\le u$ and monotonicity of the entire positive absolute series above $u$. It is not an upper bound for the quintic zeta itself. The procedure gives, rounding up:

| Field | $B_K$ at $9/8$, upper | Residue upper $B_K e^{H_K(u)}/(A_K\Gamma(1/2)^d)$ | Partial product at 1, lower |
|---|---:|---:|---:|
| $K_5$ | 6.314761 | 1.330443 | 17.835830 |
| $K_6$ | 7.802060 | 5.167096 | 21.474928 |

The [prime sieve and Euler ledger](../checks/astra63_w20_spar4_41959_ideal_majorant_check.py#L225-L365) recover 508128, 317780, 423413, 21285 unramified primes of fixed-letter counts 0, 1, 2, 5 and one bad prime. Compute the degree of $\gcd(h,x^\ell-x)$ by powering modulo $h$; a separate small-prime polynomial check and exact prime count are included. With $V=2^{112}$ the input is $\lfloor(V^8/\ell^9)^{1/8}\rfloor/V$ by nested integer square roots. Multiply up at every step in each of eight consecutive blocks of array length $\lceil(Y+1)/8\rceil$ (last shortened), then round the product up. For the corresponding partial products at 1 use exact rational factors rounded down the same way. In order quintic, sextic, extra $T$ correction the resulting **numerators over $V$** are

```
upper at u: 702588401393333213558543857045 101099791828425512323617965420 2518798601416688527656375143983632
lower at 1: 92608929020730167371733353013293516 111504203389311485256031640579749869 1602772417991373333447780304695366
```

**Moment class.** For $s=\rho_1=1/2+it$ write $A=q\pi^{-d/2}$, $S=|A^s\Gamma(s/2)^d|$. The two theta integrals from shifting the full entire completion cost, on each side, at most
$$
 S^{-1} A^r\Gamma(r/2)^d M(\sigma) X^{\sigma-r}
 \exp(\pm a(r-1/2)-bt)\cos(2b/d)^{-dr/2},\qquad r>\sigma>1.
$$
Here $X$ is the inclusive maximum cutoff, $a$ the real log split, $|2b/d|<\pi/2$. This estimates the **finite** $L$-value. As in [the rotation derivation](astra63_w20_spar3_tilted_41959_weil_converse_and_rj_crossing.md#L11-L59), rotate the $d$ Gaussian factors, take absolute values, enlarge $y^{1/2}$ to $y^r$ on $y\ge1$, extend the moment to all positive $y$, and use $\sum_{m>X}|a_m|m^{-r}\le X^{\sigma-r}M(\sigma)$. Concavity of $\log\cos$ favors equal rotations. The minimizing $b=(d/2)\arctan(t/r)$ gives
$$
 F(r)=r\log A+d\log\Gamma(r/2)+\frac{dr}4\log(1+t^2/r^2)-\frac{dt}2\arctan(t/r).
$$

**Results.** The last column is the exact first integer giving this explicit bound strictly below $10^{-j}$. The penultimate column is a rigorous floor on the cutoff even if the corresponding *literal infinite positive series* replaced our upper majorant. The floor is the exact cutoff of a relaxation, not an evaluation of that infinite series. The supplement below additionally computes the exact literal quintic-ideal optimum. Earlier divisor cutoffs are from [Round 3](astra63_w20_spar3_tilted_41959_weil_converse_and_rj_crossing.md#L27-L45).

| Weight | $j$ | $r$ | $\sigma$ | Previous divisor | Literal-series cutoff at least | Certified cutoff |
|---|---:|---:|---:|---:|---:|---:|
| $T$: quintic ideals | 0 | 21.937183 | 1.048501 | 82,066,022,260 | 51,408,579,166 | **55,133,346,697** |
| same | 2 | 24.432822 | 1.048011 | 97,447,537,812 | 63,761,585,139 | **67,890,958,818** |
| $T$: absolute correction | 0 | 21.531914 | 1.048584 | 82,066,022,260 | 48,444,449,989 | **53,238,614,952** |
| same | 2 | 24.049340 | 1.048084 | 97,447,537,812 | 60,494,499,619 | **65,806,086,537** |
| $P$: sextic ideals = absolute | 0 | 20.850012 | 1.084470 | 156,387,932,106 | 88,079,452,555 | **98,013,397,916** |
| same | 2 | 22.994401 | 1.082860 | 187,626,542,019 | 110,966,973,118 | **122,265,173,590** |

For comparison the previous distinct $P$ estimate, subtracting 90 million terms at exponent 2, needed 108,417,958,794 and 135,144,160,291. Our explicit certificate optimizes $r,\sigma$, the tilts and real split continuously, **not** the defining choices $Y,u$, nor arbitrary other estimates or prior subtractions.

**Proof of sharpness.** Put $L=\log X$. In the symmetric case test
$$
 \log(2\cdot10^j/S)+F(r)-rL+\log M(\sigma)+\sigma L<0.
$$
On $1<\sigma\le u$ the second variable part is strictly convex: $\psi'(x)\le x^{-2}+x^{-1}$ gives $-H_K''(\sigma)\ge (\sigma-1)^{-2}-3d/2>0$. Beyond $u$ the minimum on that branch is at $u$. For the **lower relaxation** keep only the finite Euler product $D_Y$ through $Y$. Its log derivative is bounded below on $[1,\infty)$ by minus
$$
 \sum_{\ell\le Y}\sum_{e\in D_{K,\ell}}
 \frac{e\log\ell}{\ell^e-1}<23,
$$
where the inner sum uses the exponent list, and the checker replaces $\log\ell$ by $0.7\,\mathrm{bitlength}(\ell)$ and rounds up. The correction for $T$ increases with $\sigma$. Thus for $L>23$, $\log D_Y(\sigma)+\sigma L\ge\log D_Y(1)+L$; use the rounded-down product at 1. This is a lower bound on the *method's optimized positive majorant*, not a lower bound on its signed error.

In both tests $F''(r)>dr/(2(r^2+t^2))$ by $\psi'(x)>1/x$. At $X$ the [rational witnesses](../checks/astra63_w20_spar4_41959_ideal_majorant_check.py#L415-L470) give strict success. At $L=\log(X-1)$ relax the variables to independent domains. For each convex summand both neighbors at distance $2\cdot10^{-8}$ exceed the center, so the infimum is at least twice the center minus the larger neighbor, by reflection and convexity. The resulting log tests fail strictly; all success and failure margins exceed $2\cdot10^{-11}$. Monotonicity on the original domain covers smaller cutoffs.

Even allowing independent parameters on the two halves cannot evade the failure test. After relaxing the $\sigma$ part, let $E(v)=\inf_{r>1}\exp(F(r)-rL+v(r-1/2))$. For $|v|\le1/4$ both minimizers have $r>6$, since $F'(6)<L-1/4$ even with $\psi(3)$ replaced by 1. Then $E''/E=(r-1/2)^2-1/F''(r)>0$ by the bound above (check at 6 and use monotonicity). For $|v|\ge1/4$ the expensive side alone is at least $E(1/4)\ge e^{11/8}E(0)>2E(0)$. This proves the split assertion. Mixtures of these exponential shifts with the triangle inequality over the mixing measure cannot improve the infimum: the modulus of the normalization integral is at most the integral of the normalizing moduli. As usual assume absolute moments and interchange, e.g. compact tilt support inside the strip with all needed real exponential moments.

### B3. A stronger obstruction: remove the moment estimate and use actual coefficients

This check does **not** infer a wall from the large size of an upper bound on $\zeta_K$. It lower-bounds the *positive integral itself*, i.e. the would-be error estimate after taking absolute values termwise **inside** the rotated Gaussian convolution. The estimates below hold for every real split and every allowed rotation. They are not bounds on the absolute value of a sum in which phases have been retained.

Take the side for which $y'=y\exp(\mp a)$ ranges over at least $[1,\infty)$; the real outer factor cancels in $y^{1/2}$. For unequal rotations, rescale the $d$ Gaussian variables to put their geometric-mean cosine in every term, preserving their product and Haar measure. By concavity this cosine is no larger than $\cos\theta$ at their mean angle. Write $k=dt/2$. For $m\le R$ use $\lambda=\log y'\ge0$, $x_i=(my'/q)^{1/d}e^{v_i}$ with $v_d=-\sum_{i<d}v_i$. The selected term per unit of $|a_m|$ is at least
$$
 \frac{2^d e^{-k\theta}}S \int \exp\left\{\lambda/2-\pi(R/q)^{2/d} e^{2\lambda/d}\cos\theta\sum_i e^{2v_i}\right\}\,d\lambda\,dv_1\cdots dv_{d-1}.
$$
Here $\theta$ is the direct tilt convention for the normalization; the reflected cosines are unchanged. Lower-bound this integral by Jensen with an independent exponential variable of mean $h$ for $\lambda$ and centered Gaussian covariance $v(I-\mathbf1\mathbf1^t/d)$ in the first $d-1$ coordinates. Its determinant is $v^{d-1}/d$ and **all** $d$ log variables have variance $(1-1/d)v$. In $\int e^f=\mathbb E_\mu\exp(f-\log\mu)$ the density contributes its differential entropy. Consequently a bin of known absolute submass $M$ contributes at least
$$
 \frac{2^d M}{S}\exp\{H-\sup_{|\theta|<\pi/2}(C\cos\theta+k\theta)\},
$$
$$
 H=\tfrac{d-1}2\log(2\pi e v)-\tfrac12\log d+1+\log h+h/2,\qquad
 C=\pi d(R/q)^{2/d}\exp(2(1-1/d)v)/(1-2h/d).
$$
For $C\le k$ the supremum is $k\pi/2$; otherwise it is $w+k(\pi/2-\arctan(w/k))$, $w=\sqrt{C^2-k^2}$. Optimizing separately per bin only weakens this lower bound. The same mixture restriction as B2 applies.

**Which integers were counted?** Set $b=500,000,000$. For $j=20,\ldots,119$ use $(jb,(j+1)b]$, $R=(j+1)b$, and *only* $m=\ell n$ with $250000<\ell\le Y$ prime and $1\le n\le250000$. There is no duplication and $(\ell,n)=1$. The largest bin endpoint is below $250000^2$. Use the B1 coefficients for each prime power and multiply. For $T$, difference the consecutive sextic coefficients **before** taking absolute values. Prefix sums over $n$ give exact bin masses by subtraction at the two integer quotients. The 100 submasses sum to 1,942,460,788 for $T$, 10,782,791,843 for $P$. Take $h=2v$ with $1000v=70,90$ for $T,P$ when $j<31$, and $36,37$ otherwise. [Counting code](../checks/astra63_w20_spar4_41959_ideal_majorant_check.py#L367-L412) · [integral certificate](../checks/astra63_w20_spar4_41959_ideal_majorant_check.py#L472-L492).

| Function | Envelope at 10 billion exceeds | Through this cutoff still exceeds 1 | Through this cutoff still exceeds 0.01 |
|---|---:|---:|---:|
| $T$ | 3,738.41 | 23,500,000,000 (bound $>1.28235$) | 32,500,000,000 ($>0.0106377$) |
| $P$ | 275,267.86 | 44,000,000,000 ($>1.11090$) | 57,500,000,000 ($>0.0101038$) |

Thus at $10^{10}$ even just contracting this positive bound to unit size requires improvements by factors **greater than 3,738 and 275,267**, respectively; for a hundredth multiply by 100. These are necessary improvements relative to that estimator, not sufficient for nonvanishing. For example, with the actual sum of both normalized kernel weights $W_s(x)$ and signed partial sum $A_X(u)=\sum_{X<m\le u} a_m$, a sufficient new remainder test is
$$
 \int_X^\infty |A_X(u)|\,|W_s'(u)|\,du < |L_{\le X}(s)|-\epsilon_{\rm arithmetic}.
$$
This follows by partial summation, since the weights decay rapidly. One can also retain the complex phase inside the integrated kernel or prove nonvanishing without this truncation. No such signed estimate was obtained here.

**Actual 8-thread timing, not a lower bound on algorithms.** In the final replay the [wide-prime sample](../checks/astra63_w20_spar4_41959_ideal_majorant_check.py#L494-L532) sieved and classified 649,260 primes in $[50,000,000,000,50,016,000,000)$ in 2.427 s (`clang -O3 -pthread`, 128-bit products). The exact prime counts through 23.5 and 44 billion are 1,029,256,469 and 1,875,482,847; through the best displayed unit ceilings they are 2,250,950,210 and 4,039,590,695. At the sample rate this last pair would take roughly **140 and 252 minutes** for prime classification alone. A separate experimental Montgomery reduction with pseudo-remainder gcd matched the full 16-million-index class digest in **0.470 s** after correcting the gcd scaling of the lower coefficients (the first version failed the digest). Even at this faster sample rate the two projections are about **27 and 49 minutes**, excluding coefficient assembly and validated summation. The experimental path is a timing observation only; the verifier uses the simpler reference path. Neither extrapolation is a uniform throughput theorem. The explicit cutoffs exceed the proposed time at both sample rates; the pre-moment test rules out the ten-billion-index target. No full critical-line evaluation was launched or claimed.

### B4. A genuine doublet: one pole forces infinitely many poles of the same function

**Theorem (finite-pole obstruction).** Let $a$ be a nontrivial irreducible two-dimensional finite-image representation over $\mathbb Q$ with scalar complex conjugation, in particular a genuine binary icosahedral doublet. Take its actual Artin factors. For **each fixed** Dirichlet twist separately, the poles of its completion are either absent or form an infinite set of distinct points of unbounded height in $0<\Re s<1$. There is no finiteness assumption on the polar sets of the other twists. A single pole therefore cannot be the only pole, or one of a finite list, even allowing all the reflected and conjugate partners. This does **not** say that a pole recurs at its own ordinate in a different twist.

Here is a direct proof. Absorb the fixed twist into $a$. Write $N$ for its conductor, $u=0,1$ for its common shift, $W$ for its root number, $a^*$ for the dual, $\epsilon=(-1)^u W$ and $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$. We use the meromorphic completed FE with $N^{s/2}\Gamma_{\mathbb R}(s+u)^2$ and the exterior regularity of the corresponding twists. No cuspidal representation is used. Brauer induction supplies quotients of order-one entire functions after clearing endpoint factors; all completed poles are interior by exterior convergence, the FE and nonvanishing of Hecke functions on the 1-line, with the endpoint order given by the trivial multiplicity, here zero. These statements apply also to the twists because they remain irreducible of dimension two.

#### Finite polar set gives a homogeneous defect

Let $c_n$ be the coefficients, $|c_n|\le d_2(n)$ by the actual local eigenvalues, and set
$$
 F(x+iy)=\sqrt y\sum_{n\ge1} c_n K_0(2\pi n y)\,C_u(2\pi n x),\qquad C_0=\cos,\quad C_1=\sin .
$$
Define $F^*$ using $a^*$. These are 1-periodic real-analytic functions (possibly complex valued) with positive hyperbolic Laplacian eigenvalue $1/4$, by the Bessel equation and local normal convergence. Write $W_N z=-1/(Nz)$ and
$$
 D(z)=F(z)-\epsilon F^*(W_N z).
$$
For $u=0$ use $4N^{1/4}F(iy)$; for $u=1$ use $(2/\pi)N^{1/4}yF_x(iy)$. Their Mellin transforms against $(\sqrt N y)^{s-1/2}dy/y$ equal the completion, since $\int_0^\infty K_0(x)x^s dx/x=2^{s-2}\Gamma(s/2)^2$. At the axis $y\partial_x$ changes sign under $W_N$ in the scaled coordinates; the complementary datum is zero by parity.

Suppose there are only finitely many poles. Clearing them by a polynomial makes the completion entire of finite order: one may cancel the common Hadamard factors of the numerator and denominator, leaving only a subproduct and an exponential polynomial. Dividing out the gamma factors preserves finite order. On fixed exterior vertical lines the cleared finite function is polynomially bounded by absolute convergence on the right and the FE and Stirling on the left. Phragmén–Lindelöf in the bounded-width strip then gives a polynomial bound inside (divide by a sufficiently high power of a shifted linear factor with zero outside, and damp by $e^{\delta s^{2m}}$ for odd $m$ large, then let $\delta\downarrow0$). Restoring gamma gives exponential decay on the high horizontal segments. This step is for the **finite-pole hypothesis only**, not a bound for arbitrary reciprocals.

Shift the untwisted Mellin inversion across the strip, using the FE on the new line. The two Cauchy data $(D,yD_x)$ on $iy$ are now finite sums of $y^\lambda$ times polynomials in $\log y$, with $\lambda=1/2-\rho$ for poles $\rho$. A pole of order $m$ contributes a nonzero leading coefficient in degree $m-1$ to the active datum. In particular $|\Re\lambda|<1/2$.

This determines $D$ off the axis as well. In $z=r e^{i\theta}$ take the two normalized angular solutions at $\theta=\pi/2$ of
$$
 \phi''+(\lambda^2+1/(4\sin^2\theta))\phi=0.
$$
Then $r^\lambda\phi$ has the required eigenvalue; its two axis data are $r^\lambda(\phi,-\phi')$. Differentiate in $\lambda$ to match the log powers. Analytic Cauchy uniqueness on the axis and continuation on the connected half-plane give **exactly** this finite sum for $D$. Near either boundary ray the equation is regular singular with double index $1/2$. Frobenius gives $\theta^{1/2}$ times analytic series with at most one $\log\theta$ (use $\pi-\theta$ at the other end); the indicial denominators for positive steps are $j^2$, independent of $\lambda$, so the same conclusion holds after parameter differentiation. In particular near a nonzero real base point the data on an analytic transverse arc have exponents $1/2+j$, $j\ge0$, with logs. This also holds for scaled horizontal differentiation: vary the arc by $x\mapsto x+a y$ and differentiate at $a=0$.

#### A rational geodesic raises each mode by one

Choose a prime $Q=1+kN$, $k>0$ (Dirichlet's theorem). Let $T_b z=z+b$, $V=W_N T_k W_N$, $M=W_N T_{-1}V$, $z_0=1/Q$. Then
$$
 Vz=\frac z{1-Nkz},\qquad Mz=\frac kQ-\frac1{NQ^2(z-z_0)},\qquad
 V(z_0+w)-1=\frac{Q^2w}{1-NkQw}.
$$
The following is pure telescoping, **not** a modular identity assumed for $F$:
$$
 D_M(z):=F(z)-\epsilon F^*(Mz)= D(z)-D(Vz)+D(Vz-1).
$$
Indeed $W_NVz=W_Nz+k$ and both Fourier series are periodic.

On $z=z_0+iy$ the Mellin pairings of $(D_M,y\partial_xD_M)$ over $0<y<1$ against $y^{s-1/2}dy/y$ are holomorphic for $\Re s<0$ after continuation. To see this, the $M$ term is exponentially small in $1/y$ and the upper tails of the original data are exponentially small. Up to nonzero entire scale factors the remaining full Mellin transforms are the additive cosine or sine series with gamma $\Gamma_{\mathbb R}(s)^2$ for the value and $\Gamma_{\mathbb R}(s+1)^2$ for the derivative. On units Fourier expansion in multiplicative characters selects parity $u$ for the value and $1-u$ for the derivative, exactly the indicated twisted gamma shifts. On the cosine channel the multiples and principal character together give
$$
 \left[1-\frac{Q}{Q-1}(1-c_Q Q^{-s}+\det a(\mathrm{Frob}_Q)Q^{-2s})\right] L(s,a).
$$
The other terms are finite constant combinations of nonprincipal twists. All these completions are regular on the left by their own meromorphic FEs. No contour shift through their unknown poles, no twisted residue cancellation, and no assumed Voronoï formula occurs here.

Now $D(z)$ and $D(Vz)$ see nonzero real points $z_0,1$ and so have only the boundary exponents above. For the last term set $w=y(a_0+i)$ and vary $a_0$ around 0. Its argument is $Q^2y(\xi+NkQ y\xi^2+O(y^2))$, $\xi=a_0+i$. For each mode let $H$ be the nonzero homogeneous eigenfunction multiplying the highest log power. At exponent $\lambda+1$ that same log power in the two data has coefficient pair, up to the common nonzero factor $Q^{2\lambda}NkQ$,
$$
 ((\mathcal V H)(i),\partial_x(\mathcal V H)(i))=
 (-H_x(i),(\lambda+1/2)^2 H(i)),\qquad
 \mathcal V=(x^2-y^2)\partial_x+2xy\partial_y .
$$
Indeed $H_y(i)=\lambda H(i)$, $H_{yy}(i)=\lambda(\lambda-1)H(i)$ and $-H_{xx}(i)=H(i)/4+H_{yy}(i)$. Lower log powers cannot affect this coefficient. The pair cannot vanish: $\lambda\ne-1/2$ and zero Cauchy data would kill the angular solution. [Word and differential checks](../checks/astra63_w20_spar4_41959_ideal_majorant_check.py#L552-L576).

But $1/2<\Re(\lambda+1)<3/2$. No boundary exponent, no other pole shifted by an integer, and no different log degree can cancel that leading principal part. Explicitly integrate the small-$y$ expansions termwise after subtracting through this order: $y^\nu(\log y)^j$ contributes $(-1)^j j!/(s-1/2+\nu)^{j+1}$ up to an entire correction. The Taylor remainders continue past the point in question since the sum is finite. Thus at least one pairing has a pole at **$s=\rho-1$**, strictly in the left half-plane. Contradiction. Infinitely many poles, if present, must have unbounded height by discreteness and exterior regularity. This proves the theorem, also after twisting the starting representation.

#### One period, and the actual role of the symmetric powers

Within these hypotheses the following are equivalent for each fixed representation: finitely many poles; no poles; $D=0$; invariance of $F$ under the single lower unipotent $W_N T_1 W_N$. Indeed no poles gives $D=0$ by the same contour and Cauchy argument, which makes $F\circ W_N$ periodic. Conversely periodicity gives a polynomial-growth periodic eigenfunction at infinity: on a strip of width one the transformed height is comparable to $1/(Ny)$ and the Fourier bound gives polynomial growth there. Its nonzero modes are multiples of $\sqrt y K_0(2\pi|n|y)$ since the other solution grows exponentially; comparing at height one gives exponential decay of the sum and its scaled horizontal derivative at large height. The constant mode is $\sqrt y(A+B\log y)$. Back on the original axis the active scaled derivative kills this mode for $u=1$; for $u=0$ the transformed constant can only give a Mellin pole at 1. Thus there are no interior poles. Assuming this period at the start would be circular for the desired conclusion. The finite-pole proof instead tests the exterior regularity of one additive channel **pair**.

For a genuine determinant-one $2.A_5$ packet let $b$ be the other doublet, $c=\mathrm{Sym}^3 a$, $d=\mathrm{Sym}^5 a=6_s$. Use $L(R)$ for the function of a representation, with **the same** optional Dirichlet twist applied to each constituent after taking these powers. Put
$$
 G=L(c+d),\quad H=L(d),\quad U_a=L(a+c+d),\quad U_b=L(b+c+d).
$$
These and $L(a+b+c+2d)$ are Hecke-entire. For clarity, choosing a generator diagonal on $a$ with exponents $\pm1$, at a lift of order 10 the weights of $a,b,c,d$ modulo 10 are $\{\pm1\},\{\pm3\},\{\pm1,\pm3\},\{\pm1,\pm3,\pm5\}$. The lines of weights 1 and 3 induce the two $U$'s. At order 6 the two doublets both have weights $\pm1$; weight 1 induces the last degree-20 sum. In the binary dihedrals of orders 12 and 20, extend the rotation character $-1$ by sending the inverting lift to $i$. That lift squares to the center and exchanges opposite weight spaces, dividing the rotation $-1$ multiplicities equally between $\pm i$; the inductions are $c+d$ and $d$. A twist cannot make an inducing character trivial: the untwisted induction contains no one-dimensional summand. This also explains why the degree-six induction is **not** $a+c$. The normalized fourth power is the ordinary five, already entire by cubic induction.

Write $m$ for the pole depth of $L(a)$ at an interior point. Then
$$
 \operatorname{ord}G\ge m,\qquad \operatorname{ord}(U_b H)\ge m.
$$
The products with $L(a)$ are the entire $U_a$ and $L(a+b+c+2d)$. Combining with the theorem gives the nonlocal consequence
$$
 \boxed{\ \#\{G=U_bH=0\}<\infty\quad\Longrightarrow\quad L(a)\text{ entire}.\ }
$$
It suffices that the excess set $\{\operatorname{ord}G>\operatorname{ord}U_a\}$ be finite; a single pole forces infinitely many distinct shared zeros of the indicated **entire Hecke functions**. Exchange $a,b$ for the other direction. This is not a demand for every individual twist to have poles. The fourth power does not appear in those spin inequalities. In the [raw monomial projection](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L125-L143), ordinary orders zero and spin orders $(a,b,c,d)=(-1,0,1,0)$ or $(-1,-1,0,1)$ satisfy all inequalities, exhibiting respectively $H$ or $U_b$ nonzero. These are local cone examples, not Artin counterexamples. They explain why merely knowing entirety of the fourth and fifth powers does not eliminate a pole pointwise. Applying a cuspidal GL(2) lift or Rankin–Selberg theorem that already presupposes the missing automorphy does not fill the gap. The unrestricted infinite-pole case lacks control of the defect near other boundary points: one cannot take arbitrary infinite residue sums through the Frobenius expansion used above.

### B5. All cusps: the correct norms and the Eisenstein test

**Native frames.** Let $\Gamma$ be a finite-index modular subgroup with compatible unitary character; use its effective action, including the central sign in odd weight. At each cusp choose $\gamma\in\mathrm{SL}_2(\mathbb Z)$ taking infinity there, effective width $w$ and determinant-one chart $\sigma=\gamma\operatorname{diag}(\sqrt w,1/\sqrt w)$. The slash expansion is in frequencies $\nu\in\mathbb Z+\alpha$, where the translation in this chart acts by $e^{2\pi i\alpha}$ (include the sign if the effective generator lifts with a minus sign). Cuspidality eliminates zero. Write $b_{\mathfrak a,\nu}$ for the coefficients of $e^{2\pi i\nu z}$ in holomorphic weights 1, 2, or of $\sqrt y K_0(2\pi|\nu|y)e^{2\pi i\nu x}$ for a weight-zero cusp eigenfunction of eigenvalue $1/4$. The holomorphic sums take $\nu>0$, the last both signs. Define, with $a=\theta/w$,

| Form | $J_\nu(a)$ |
|---|---|
| weight 2 | $e^{-4\pi\nu a}/(4\pi\nu)$ |
| weight 1 | $\displaystyle\int_a^\infty e^{-4\pi\nu y}\,dy/y$ |
| threshold Maass | $\displaystyle\int_a^\infty K_0(2\pi\lvert\nu\rvert y)^2\,dy/y$ |

For each row use the corresponding Petersson norm $\int |f|^2 y^k d\mu$, $d\mu=dx\,dy/y^2$. At $\theta=\sqrt3/2$ the all-cusps inequality is
$$
 (1-3 e^{-2\pi(\sqrt3-1)\kappa})\|f\|^2\ \le
 \sum_{\mathfrak a}\sum_{0<|\nu|\le\kappa w_{\mathfrak a}}|b_{\mathfrak a,\nu}|^2 J_\nu(\theta/w_{\mathfrak a})\ \le\ 3\|f\|^2 .
$$
At $\kappa=1/3$ the lower constant is in $(0.35247,0.35248)$. This is a width-and-phase formulation: it does not assert a squarefree Atkin–Lehner parametrization at nonsquarefree level.

*Proof.* Unfold the level-one count $m_\theta(z)=\sum_{\delta\in\Gamma_\infty\backslash\mathrm{PSL}_2(\mathbb Z)}\mathbf1_{\Im\delta z\ge\theta}$ against the invariant norm density on $\Gamma\backslash\mathbb H$. The double cosets are the cusps; the strips have width $w$ and base $\theta$ before scaling, width 1 and base $\theta/w$ after. Parseval gives exactly the untruncated left sum with the displayed kernels. In a level-one reduced domain $y\ge\sqrt3/2$ the horizontal primitive pair contributes one, and at $\theta\ge1/2$ the other pairs up to sign must have $c=1$ and $(x+d)^2\le2y-y^2\le1$, giving at most two more almost everywhere. Thus $1\le m_\theta\le3$ for $1/2\le\theta\le\sqrt3/2$ a.e. For the tail compare with height $1/(2w)$ by translating the integration variable by $(\theta-1/2)/w$. The $1/y$ factor only decreases and $K_0(t+h)\le e^{-h}K_0(t)$ for $h\ge0$ by $K_0(t)=\int_0^\infty e^{-t\cosh v}dv$. All three tails are bounded by $3e^{-2\pi(\sqrt3-1)\kappa}\|f\|^2$. This proves the claim without multiplying forms.

**What the Eisenstein shift really transfers.** If $f$ is an odd holomorphic weight-one cusp form and $E_1^\chi$ a nonzero holomorphic weight-one Eisenstein series, $fE_1^\chi$ is cuspidal of weight two on a common level, with product character. One can pass to $\Gamma_1$ or choose inverse nebentypus if available. Multiplication is injective; the new coefficients are convolutions of the two cusp expansions, with their phases added. T9 in its original squarefree trivial-character setting, or the unfolded version above, gives the stated constants **for $\|fE_1^\chi\|_2^2$**, i.e. with extra density $y|E_1^\chi|^2$ in the weight-one norm. It gives neither the original T1 function space nor a uniform comparison to $\|f\|_1^2$.

**A concrete obstruction to that comparison.** Fix a nonzero weight-one cusp form $f$ and weight-one Eisenstein series $e$ at common $\Gamma_0(M)$ level with characters, $e$ having nonzero constant at infinity. Put $F=y|f|^2$, $E=y|e|^2$ and take primes $l\nmid M$. At level $Ml$ take the oldform $f_l=\sqrt l f(lz)$. Tracing to level $M$ gives
$$
 \frac{\|e f_l\|_2^2}{\|f_l\|_1^2}=
 \frac{\int_{X_0(M)} E(z)[F(lz)+\sum_{j=0}^{l-1} F((z+j)/l)]\,d\mu}{(l+1)\int_{X_0(M)} F\,d\mu}.
$$
Indeed the stabilizer in $\Gamma_0(M)$ of the left coset of $\operatorname{diag}(l,1)$ is $\Gamma_0(Ml)$; reducing the first column of $\operatorname{diag}(l,1)\gamma$ gives exactly the $l+1$ upper triangular representatives (the lower-left entry of the reducing matrix stays divisible by $M$). The two degeneracy maps have degree $l+1$, also seen by conjugating to the upper-right divisibility condition modulo $l$.

On the embedded strip $0\le x<1, y>Y_0$ for fixed large $Y_0$, $E\gg y$. Integrating the translates over $x$ and putting $t=y/l$ bounds this ratio below by a fixed positive multiple of
$$
 \frac{l}{l+1}\int_{Y_0/l}^\infty\int_0^1 F(x+it)\,dx\,dt/t.
$$
It diverges: at lower endpoint zero, unfold the nonnegative integral to $X_0(M)$ with multiplier $\sum_{(c,d)=1,\ M\mid c\,/\,\pm} y/|cz+d|^2$, which diverges pointwise. Indeed take $c=M r$ with $r$ prime not dividing $M$, $0\le d<c$ coprime; the lower sum is proportional at fixed $z$ to $\sum_r \varphi(Mr)/(Mr)^2=\infty$. Apply monotone convergence. The unchanged oldform $f$ at the very same levels has a constant ratio, so even level-dependent scalar renormalization of this fixed multiplier cannot give two-sided uniform equivalence on these spaces. This is an obstruction for the full spaces, not a theorem about a restricted newform family.

**The 41959 distinction.** Total reality makes projective complex conjugation trivial. In a lift it is scalar $\pm I$ and determinant-even; twisting by a line cannot change this determinant parity. A holomorphic weight-one form has odd nebentypus, equivalently the wrong infinity type for this packet. A nonzero weight-zero eigenfunction at $1/4$ cannot be holomorphic (a holomorphic function is harmonic), and multiplying it by a nonzero holomorphic weight-one series still has nonzero $\bar\partial$ on an open set and has weight one, not two. The *native* third frame is valid for a genuine automorphic cusp form. At prime level $41959$ with a compatible Dirichlet character the widths are $1,p$, phases zero at both; the window at $1/3$ takes only the width-$p$ cusp, $1\le|n|\le13986$. This is parameter arithmetic for the scalar conductor-$p$ possibility, not a form construction. For the determinant-one conductor $p^2$ use the actual cusps of that level, not the prime-level window. Periodicity alone provides neither invariant density for unfolding nor decaying Fourier expansions at the other cusps.

### B6. A polar dictionary on both sides of the parity divide

**Weight one.** Work on a neat modular curve, for example $X_1(N)$ with $N\ge5$, with cusp divisor $C$ and weight-one bundle $\omega$. The differential identity is $K_X=\omega^2(-C)$ (use $dz=dq/(2\pi i q)$ in normalized cusp charts). For an effective divisor $D$ at the cusps, the principal-part sequence for $\omega\subset\omega(D)$ says that prescribed polar parts lift to a meromorphic section iff their connecting class in $H^1(X,\omega)$ vanishes. By Serre duality the dual space is $H^0(X,\omega(-C))=S_1$. In mutually dual local frames the test is exactly
$$
 \sum_{\mathfrak a,n>0} u_{\mathfrak a,n} b_{\mathfrak a,n}(f)=0\qquad(f\in S_1)
$$
for polar coefficients of $q_{\mathfrak a}^{-n}$, by the residue formula. Use inverse characters in a character projection. This is the linear T1 analogue over $\mathbb C$; multiplication of two such sections changes the bundle, so it does not transfer the function semigroup or an integral Hecke lattice.

**Threshold Maass analogue (constant terms left free).** There is also a linear polar test for actual automorphic data at the spectral threshold. Use normalized cusps and frequencies as in B5. Put $k_\nu=\sqrt y K_0(2\pi|\nu|y)$, $i_\nu=\sqrt y I_0(2\pi|\nu|y)$. For a finite array $u_{\mathfrak a,\nu}$ with $\nu\ne0$, the following are equivalent:

1. There is a smooth automorphic eigenfunction at $1/4$ whose growing $i_\nu e^{2\pi i\nu x}$ coefficients are exactly $u$, with the remaining nonconstant modes decaying, and allowing $\sqrt y(A+B\log y)$ at each cusp admitting a constant.
2. For every threshold cusp eigenfunction $f$ of the same character, $\sum u_{\mathfrak a,\nu}\overline{b_{\mathfrak a,\nu}(f)}=0$.

*Proof.* Cut off disjoint cusp ends at common normalized height $Y_0$. Green's formula on the compact core gives necessity: $k_\nu i_\nu'-k_\nu'i_\nu=1$ by the Bessel Wronskian; outward normal derivative $Y_0\partial_y$ and arclength $dx/Y_0$ cancel. Decaying pairs have zero Wronskian and cusp forms have no constants. For sufficiency use the following real self-adjoint diagonal boundary operator $B_\tau$ at the cut: on nonconstant modes multiply by $Y_0 k_\nu'(Y_0)/k_\nu(Y_0)$, on all available constant modes by one real $\tau$. Impose
$$
 (Y_0\partial_y-B_\tau)w=\sum_{\nu\ne0}u_{\mathfrak a,\nu}(Y_0 i_\nu'(Y_0)-B_{\tau,\nu} i_\nu(Y_0))e^{2\pi i\nu x}.
$$
Here are the functional-analytic details that matter at $1/4$. On the compact core the form on $H^1$ is the Dirichlet energy minus $1/4$ times the squared $L^2$ norm minus $\langle B_\tau w,w\rangle_{\partial}$. The nonconstant symbols are $-2\pi |\nu|Y_0+O(1)$ by the positive-argument Bessel asymptotics, so the boundary map is bounded $H^{1/2}\to H^{-1/2}$ and bounded above on the trace in the quadratic-form sense. The trace inequality $\|w\|_{L^2(\partial)}^2\le\varepsilon\|\nabla w\|^2+C_\varepsilon\|w\|^2$ gives coercivity after adding a large multiple of the bulk $L^2$ form. Lax–Milgram and compactness of $H^1\hookrightarrow L^2$ give a self-adjoint Fredholm alternative. Orbifold points may equivalently be handled on a torsion-free finite cover in the equivariant space.

For distinct $\tau,\tau'$ the constant trace vectors of the two homogeneous kernels are orthogonal: subtract their weak equations, leaving only $(\tau-\tau')$ times that boundary pairing. Hence only finitely many parameters admit a kernel element with nonzero constant trace. Choose another $\tau$. Every kernel element then extends by decaying modes and zero constants to a cusp eigenfunction, and all such eigenfunctions restrict to this kernel. Indeed match traces, then normal derivatives by the boundary equation. The decaying extension of $H^{1/2}$ data is locally $H^1$ up to the seam by the exponential Bessel ratios (energy per frequency $O(1+|\nu|)$ times squared trace); the glued weak solution is smooth by interior elliptic regularity. By the same Wronskian, condition 2 is exactly orthogonality of the boundary source to this kernel. Solve on the core, then extend using the prescribed growing terms and the decaying remainder; match constant value and derivative with the two independent zero-mode solutions. The same gluing proves sufficiency. This proof does not invert the full continuous-spectrum resolvent at threshold or require absence of a threshold resonance.

**What this does not transport.** The two tests above are for Laurent parts of sections or for growing cusp Bessel modes. The interior Mellin polar distributions of B4 have power-log behavior, not a finite array of those growing modes; off the center their angular continuations enter the argument. A finite nonzero growing Bessel array has exponential growth in some Fourier mode, incompatible with mere power-log growth there. Neither test manufactures an automorphic continuation or a map from these Voronoï defects preserving the requisite pairings. Thus the automorphic linear dictionaries and native frames do **not** settle R-5.1 for the formal packet.

### B7. Replay and checks

Run the [standalone file](../checks/astra63_w20_spar4_41959_ideal_majorant_check.py) with Python 3, SymPy and a C11 clang with pthreads, for example:

```sh
uv run --offline --with sympy python3 -B attacks/checks/astra63_w20_spar4_41959_ideal_majorant_check.py --selftest
```

The [disk engine](../checks/astra63_w20_spar4_41959_ideal_majorant_check.py#L18-L191) uses integer centers and Euclidean radii in units $2^{-1024}$. Complex floor rounding costs less than two units, products add the cross errors, reciprocals use a positive lower modulus. For exponentials reduce to radius $1/8$, take degree 166 with tail $\le2/(8^{167}167!)$, and square back. Logs use dyadic scaling and the odd atanh series through 1049, argument modulus at most $1/2$ and tail at most $2\cdot2^{-1051}/(1051(1-1/4))$. Each tail costs one unit. Use Machin's identity for $\pi$. Shift gamma by 320 and apply Stirling through $B_{254}$: the Euler–Maclaurin integral bounded using $|\widetilde B_{256}|\le|B_{256}|$ (or the next-term version with twice that term) costs at most $2|B_{256}|/(256\cdot255\cdot320^{255})<2^{-1024}$. Restore the recurrence by division, or subtract the continuous individual logs when tracking argument. For zeta, Euler–Maclaurin through $B_{2M}$ with periodic Bernoulli bound gives remainder at most the modulus of the last bracket term times $|s+2M-1|/(2M-1)$ for $\Re s\ge0.49$, dropping $N^{-\Re s}\le1$. At $u$ use $N=48,M=40$.

The first ordinate is not trusted as a decimal. The checker redoes five sign brackets of half-width $10^{-83}$ using the real completed zeta on the line ($N=160,M=64$). At height 35 it checks $\Re\zeta>0$ from $1/2$ to 2 on 300 covering disks ($N=40,M=24$); on $\Re s=2$ use $\zeta(2)-1<1$. The continuous argument has $1+\vartheta(35)/\pi$ within $1/2$ of 5 and the zeta correction has magnitude below $1/2$. The argument-principle count is therefore 5, giving simplicity and order. All comparisons use the entire first bracket.

The eight-thread classifiers use positive coefficient offsets in modular reduction. At the small primes the largest unreduced convolution is bounded by $5Y^2+4\cdot38Y$; at the wide sample replace $Y$ by $50,016,000,000$ and use 128-bit unsigned intermediates. Signed linear terms fit 64 bits. Timers are not mathematical inputs. Final standalone replay on the assigned eight-vCPU host: exit **0**, **94.686 s wall**, 203.314 s user and 0.876 s system. [All 35 negative controls](../checks/astra63_w20_spar4_41959_ideal_majorant_check.py#L588-L631) were rejected, including both one-integer perturbations of all twelve thresholds, wrong ramification or coefficient signs, lost mass, altered period word/eigenvalue, Wronskian and frame bound. The checker verifies arithmetic and indicated finite identities; the analytic proofs, including Fredholm, Mellin continuation and uniqueness, are not inferred from sample success.

### B8. Supplement to B2 — exact optimum for the literal infinite quintic series

The quintic zeta itself is tractable near the needed **real** exponent: its root conductor is only $41959$. This is not evaluation of the induced $T$ at $\rho_1$. Replacing the two-branch upper certificate by the **actual** $\log\zeta_{K_5}(\sigma)$ in the same moment problem gives the following additional sharp results. Here the upper and lower tests use exactly the same infinite series. They supersede the *interval* for the first two rows of B2, not the cutoffs for the particular simple-pole estimator.

| $j$ | $r$ witness | $\sigma$ witness | $\zeta_{K_5}(\sigma)$ within $10^{-14}$ | Exact first integer |
|---|---:|---:|---:|---:|
| 0 | 21.60579894760576145 | 1.039073999638910793 | 15.779369719464929 | **53,580,448,171** |
| 2 | 24.11812088529632815 | 1.038754393720527415 | 15.904987039195618 | **66,176,638,100** |

The log of the literal series is strictly convex by positive Dirichlet weights (the second derivative is the variance of $\log n$), so the central and two neighboring enclosures again suffice globally. The success/failure log margins at the two adjacent integers are respectively greater than $(14930,23441)\cdot10^{-14}$ and $(14337,20525)\cdot10^{-14}$. The tilt and asymmetric-split proof is unchanged.

**Enclosure.** Let $A_5^*=41959\pi^{-5/2}$, $D(w)=w(w-1)(A_5^*)^w\Gamma(w/2)^5\zeta_{K_5}(w)$. For $1<s\le9/8$ shift a Cauchy integral of this entire symmetric function from 4 to $-3$ and reflect. Compute
$$
 D(s)=\frac{1}{2\pi i}\int_{(4)} D(w)\left((w-s)^{-1}+(w+s-1)^{-1}\right)dw
$$
by a mesh $w=4+i j/9$, $|j|\le360$, keeping $N=4,000,000$ ideal coefficients (sum 2,383,203). Use the exact B1 prime-power factors and multiplicativity. The full function, not its polynomial approximation, was reflected. Take $\log D(s)-H_{K_5}(s)$ after enclosing the errors. For $I(b,r)=r^2/b+2r/b^2+2/b^3$ the three absolute errors **on $D$** are at most
$$
 \frac{2(A_5^*)^{24}(11!)^5(10/9)^{60} I(1,24)\,8N\,9^5}{22\pi N^{24}},\qquad
 \frac{8(A_5^*)^6 2^5 2^{15}32 I(5/2,6)}{\pi(e^{36\pi}-1)},\qquad
 \frac{2(A_5^*)^4 4^{10}32 I(25/8,44)}{\pi e^{125}}.
$$
Their ceilings in units $10^{-25}$ are 91, 204154, 1. In order: move the discarded Dirichlet tail to 24, use $N^{9/8}\le8N$, $\zeta(9/8)\le9$, kernel distances at least 22 and rotate each gamma by 0.4 radians. For aliasing shift each nonzero Poisson frequency to the nearer decaying edge at 2 or 6 (distance 2) of the **finite-polynomial** integrand, sum the geometric bound and rotate by one radian. The kernels together cost below 4, the polynomial below $2^5$, and each real gamma at most 2 on the edges. For the missing mesh dominate by the decreasing integral beyond height 40 and rotate by 1.25 radians. The three cosine lower bounds are $0.9,0.5,0.25$. Rotation gives $|\Gamma((r+it)/2)|\le\Gamma(r/2)\cos(\alpha)^{-r/2} e^{-\alpha|t|/2}$; $|w(w-1)|\le(r+|t|)^2$ and $I$ integrates this polynomial against exponential decay.

The [earlier integer block method](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L245-L253) here uses 48 moments, $|n-c|/c\le1/32$, $|w|\le44$, and B7's precision. Sum exact $\sum r_{K_5}(n)(c-n)^k$ and scale by $c^{-4-k}$ before multiplying by $(w)_k/k!$ and the unit phase. Per block the binomial remainder is at most $128\binom{91}{48}/32^{48}$ since the successive ratio is below $1/2$ and the weighted absolute mass at most 64. The dyadic moment/binomial rounding costs at most $(8\cdot48(2^{92}+65)+4)2^{-1024}$ plus upward rounding of the tail by one unit. Phase powering adds at most twice the phase error plus three units per step because the actual modulus is one and the center stays below two. Finite Dirichlet grid radii are below $10^{-36}$, and the final $D(s)$ radii below $10^{-12}$. This supplemental calculation uses the much smaller field discriminant and supplies **no** critical-line value of the induced Hecke character.

## List A — Technical uncertainties, open gaps and Gate C verdict

**Archive binding.** The local *statement archive* *(private archive)* has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. The three `statements_only/` members were byte-compared against the linked files. The concluding placeholders provide no proof.

| Anchor and exact binding | Arrow and remaining gap |
|---|---|
| [ArtinHolomorphy.lean:24–40](../../statements_only/statements_only/ArtinHolomorphy.lean#L24-L40), [42–51](../../statements_only/statements_only/ArtinHolomorphy.lean#L42-L51), [57–60](../../statements_only/statements_only/ArtinHolomorphy.lean#L57-L60) | **Unconditional** local determinant and conductor calculations; for each even doublet, finite polar set $\Rightarrow$ entire. Finiteness of the specified Hecke intersection suffices but is not established. Neither this nor the frame provides entire continuations for all choices of inertia/Frobenius determinants of all nontrivial irreducible representations over all number fields. `ARTIN-A5-PAIR` is the ordinary pair, not the spin doublet. |
| [DedekindConjecture.lean:10–24](../../statements_only/statements_only/DedekindConjecture.lean#L10-L24) | $P(\rho_1)\ne0\Rightarrow U$ regular there since $PU$ is entire. At this base zero $T(\rho_1)\ne0$ together with the [earlier nonzero quintic derivative](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L291-L295) would exclude the two ordinary triplet poles by [the order test](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L36-L84). These are different implications. Neither value was certified. `DED-A5-RHO4` and the universal quotient **and** compositum statements remain open. |
| [ExtendedRiemannHypothesis.lean:8–14](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L14) | **Unconditional** isolation of the five Riemann zeros below height 35; no universal zero-location conclusion for the entire continuation of $(s-1)\zeta_F(s)$ in $\Re s>0$, no `ERH-F12-SIZE`. |

1. **Cost and nonvanishing.** B2 pins the exact optimal integer for the *stated explicit* ideal certificate, and the supplement resolves the literal quintic-ideal optimum. The literal sextic and sharper absolute-$T$ optima remain bracketed. The assigned compute host stopped accepting connections after the main and supplemental runs, before the additional sextic refinement could start; there was no local numerical fallback. B3 excludes the specified absolute-integrand procedure at the proposed scale, even with exact coefficients. Neither assertion rules out an improved signed kernel, faster arithmetic, different independent nonvanishing test, or success at a large error budget when a partial value itself is very large.
2. **Global polar set.** An infinite compensating set of zeros is still possible by these arguments. No positive density, common ordinate across distinct twists, or bound on infinite sums of polar distributions is established. The finite-pole obstruction is not a proof of automorphy.
3. **Frames.** Uniform constants apply to actual forms with their indicated norms. No purely formal packet-to-cusp map, uniform multiplier isomorphism, integral Maass relation lattice, or conductor-41959 automorphic realization has been obtained.

**Gate C: 0/6 universal anchors closed.** Under the [strength and scope rule](../../STRENGTH_LEDGER.md#L3-L8) and [anchor ledger](../../STRENGTH_LEDGER.md#L16-L23), the unconditional contributions are a specified class obstruction, the finite-pole theorem with a Hecke zero-intersection implication, and the automorphic frame and polar tests. The [Z2 obligations](../../STRENGTH_LEDGER.md#L35-L36) remain open; no ABC, AXD or GEOM claim. **Foundational leverage:** the two permutation actions determine both local determinants and positive ideal tails; transporting a geodesic Cauchy pair converts an interior pole into a forbidden exterior singularity under the finite-set hypothesis; the same cusp charts identify which Fourier data admit a norm or a polar pairing without providing the missing automorphy.

## Appendix — literal quintic replay

**Supplemental replay** (same integer engine, separate from the 35 controls). With the standalone file on the Python import path, the following gives the mesh and the adjacent-integer certificates. No external coefficient files are required. The original run took 31.662 s for the mesh and the test at 1.05; it stored the mesh as integer tuples between construction and the two cutoff checks.

```python
from astra63_w20_spar4_41959_ideal_majorant_check import *
from math import comb
N5=4_000_000
H=9;J=40*H;K=48;DEN=32

def ideals5(raw):
    a=[1]*(N5+1);a[0]=0
    for p in range(2,N5+1):
        if not raw[p]:continue
        ds=D5[raw[p]-1]
        if p*p>N5:
            v=ds.count(1)
            if v!=1:
                for n in range(p,N5+1,p):a[n]*=v
            continue
        v=[1]+[0]*(N5.bit_length()-1)
        for h in ds:
            for j in range(h,len(v)):v[j]+=v[j-h]
        m=p;j=1
        while m<=N5:
            if v[j]!=1:
                for n in range(m,N5+1,m):
                    if (n//m)%p:a[n]*=v[j]
            m*=p;j+=1
    return a

def binomgrid(j):
    # (w)_k/k! at w=4+ij/H, rounded down componentwise at scale U.
    r=1; b=0; q=1; out=[]
    for k in range(K):
        out.append((r*U//q,b*U//q))
        a=(4+k)*H; r,b=r*a-b*j,b*a+r*j; q*=H*(k+1)
    return tuple(out)

@lru_cache(None)
def grid():return [binomgrid(j) for j in range(J+1)]

@lru_cache(None)
def blockerr():
    # Sum absolute coefficients n^-4 <= zeta(4)^5 <= 32; c^-4
    # costs <= 2 times as much. Ratio of successive binomial bounds <=1/2.
    assert 2*(44+K)<=DEN*(K+1)
    trunc=ceildiv(128*U*comb(43+K,K),DEN**K)
    rnd=K*8*(2**(44+K)+65)+4
    return trunc+rnd

def dirgrid(coeff):
    N=len(coeff)-1; result=[C(0) for _ in range(J+1)];table=grid(); first=1
    while first<=N:
        c=first+first//(DEN-1); end=min(N,c+c//DEN)
        assert max(c-first,end-c)*DEN<=c
        moments=[0]*K
        for n in range(first,end+1):
            x=coeff[n]
            if not x:continue
            d=c-n
            if d==0:moments[0]+=x;continue
            for k in range(K):moments[k]+=x;x*=d
        first=end+1
        if not any(moments):continue
        phase=(-I*lni(c)/H).exp(); power=ONE
        # Unit modulus: reset to the proven linear phase-rounding budget,
        # not the exponentially growing componentwise L1 estimate.
        den=c**4; ms=[]
        for m in moments:ms.append((m<<BITS)//den);den*=c
        if not any(ms[1:]):ms=ms[:1]
        for j in range(J+1):
            a=b=0
            for m,(x,y) in zip(ms,table[j]):a+=m*x;b+=m*y
            result[j]+=power*C(a>>BITS,b>>BITS,blockerr())
            power=power*phase
            power.e=(j+1)*(2*phase.e+3)
            assert power.hi()<=2*U
    assert max(w.e for w in result)*10**36<U
    return result
def I2(d,r):return r*r/d+2*r/d**2+2/d**3

def quintic(raw):
    a=lni(P)-5*LNPI/2;A=a.exp()
    # Three uniform absolute errors on Xi_K(s), 1<s<=9/8.
    # cos(.4)>.9, cos(1)>.5, cos(1.25)>.25.
    for u,v in [('0.4','0.9'),('1','0.5'),('1.25','0.25')]:
        pos((I*rat(u)).exp()+(-I*rat(u)).exp()-2*rat(v))
    tail=2*A**24*factorial(11)**5*(10*ONE/9)**60*I2(ONE,24)*8*N5*9**5/(PI*22*N5**24)
    alias=4*A**6*2**5*2**15*32*I2(5*ONE/2,6)/(PI*((36*PI).exp()-1))*2
    trunc=2*A**4*4**10*32*I2(25*ONE/8,44)/(PI*ball(125).exp())
    note('analytic quintic errors x1e25 upper, rounded up',*[ceildiv(e.hi()*10**25,U) for e in (tail,alias,trunc)])
    assert 8**8>=N5 and (tail+alias+trunc).hi()*10**14<U
    c=ideals5(raw);note('K5 sum of coefficients',sum(c))
    vals=dirgrid(c)
    note('K5 mesh dirichlet ready')
    data=[]
    for j,m in enumerate(vals):
        w=4+I*j/H
        v=(a*w).exp()*gamma(w/2)**5*m*w*(w-1)
        data.append((w,v if not j else v*2))
    return data,tail.hi()+alias.hi()+trunc.hi()

def quintlog(mesh,s):
    data,err=mesh;pos(s-1);pos(9*ONE/8-s)
    y=sum((v*(1/(w-s)+1/(w+s-1)) for w,v in data),C(0))
    xi=(C(y.a,0,y.e)/(2*PI*H)).wide(err)
    assert xi.e*10**12<U
    return xi.log()-bridge(5)[1](s)

QUINT=((0,53580448171,'21.60579894760576145','1.039073999638910793'),
       (2,66176638100,'24.11812088529632815','1.038754393720527415'))

def actual5(t,mesh,row,detail=True):
    j,X,r,s=row;r=rat(r);s=rat(s);step=rat('2e-8');L=lni(X-1)
    d=5;a,norm=setup(t,d); c=LN2+j*lni(10)-norm
    def F(x):return a*x+d*gamma(x/2).log()+d*x/4*(1+(t/x)**2).log()-d*t/2*angle(t/x)
    pos(L-ONE/4-a-d*ONE/2-d*ONE/4*(1+(t/6)**2).log());pos(r-s)
    rr=[(w,F(w)) for w in (r-step,r,r+step)]
    ss=[(w,quintlog(mesh,w)) for w in (s-step,s,s+step)]
    success=(r-s)*lni(X)-c-rr[1][1]-ss[1][1]
    fail=c+floor3([y-L*w for w,y in rr])+floor3([y+L*w for w,y in ss])
    pos(success);pos(fail)
    if detail:note('literal K5',j,X,ss[1][1].exp().text(15),'margins x1e14 >',*((w.a-w.e)*10**14//U for w in (success,fail)))

mesh=quintic(prime_table())
t=bracket(rat(GAMMAS[0]))
for row in QUINT:actual5(t,mesh,row)
```
