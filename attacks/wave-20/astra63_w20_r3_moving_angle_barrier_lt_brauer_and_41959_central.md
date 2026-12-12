# The moving-angle threshold, simultaneous twist zeros and the 41959 central quotient

**Stage B · Wave 20 · Round 3 · 12 December 2026.** Baseline `0ff395765c264552165734010e903de909ada540`. [Previous theorem under review](astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L162-L255) · [arithmetic input](astra63_w20_audit_w20_big5_turn1_and_theorems.md#L92-L136) · [standalone verifier](../checks/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central_check.py) · [governance](../../tools/LANE_COMPLETION_SCHEMA.md). Paper derivations and finite checks are distinguished below. No universal anchor moves: **Gate C 0/6**. Research leverage **HIGH**: a sharp obstruction for the specified linear method and a more discriminating necessary family of twist zeros.

## 1. Decisions

* **A — sharp at the level of powers for the normalized common-signal method.** A single reflected principal-part model with $J_\rho\ll_\epsilon X^{-1+\epsilon}$ reproduces the **signed** secondary Booker signal of its *own* poles, simultaneously for all integer angles and all fixed even weights $m\ge4$. Even bounded-cost linear Hecke divisibility projections can be included. It is not an Euler product. In the genuine problem, failure to transport a single pole to just **one** suitable prime denominator gives the stronger exponents $1-2\beta+\nu$ for squared mass and $1-\beta+\nu$ individually. A critical pole then gives $\nu$ and $1/2+\nu$. For **every doublet pole in the binary family with $\beta>9/10$** a large sieve proves that the escape must occur. The obstruction to this improvement is an exact Laurent identity at **every** such prime, not a heuristic about phases.
* **B — one new column, not a pole-free quotient.** The enhanced spin semigroup forces $\operatorname{ord}(V H)\ge \operatorname{ord}G+k\ge2k$ at a depth-$k$ pole of $a$. It does not bound an isolated raw residue independently of nearby distinct poles. The ordinary four has a minimal denominator of degree **one**, not zero, in the specified induction library.
* **C — central order zero, but for the ordinary four.** $Q_4=\zeta_{K_5}/\zeta$ has $Q_4(1/2)=0.577476854066580205411025765880\ldots$ unconditionally. The [Round 2 open derivative](astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L327-L347) concerns $Q_s=L(a)L(b)L(6_s)$, **degree ten**, sign minus, conductor $41959^8$. The two functions do not even have the same gamma factors. This calculation does **not** close that item.
* **C — shape versus size.** No exact rank drop in the stated sections. At scale 4 the normalized minimum singular value of the reflected split for $a\omega$ exceeds that of the full patch by a factor $>27490$. Identifying the split with the full genuine answer requires a missing polar term to vanish. The actual two-million-term unconditional full intervals include the patch. This is not a certified separation of the matched genuine and patched full series.

## 2. A genuine escape from the common-signal case

[derived] Let $L$ be a genuine fixed even irreducible Artin doublet over the rationals, fixed twist allowed, conductor $N$, gamma shift $e\in\{0,1\}$, root number $W$. Put $L_\alpha(s)=\sum a_n e^{-2\pi i\alpha n}n^{-s}$ initially on the right. Use raw Laurent coefficients $c_{\rho,-j}$, $X=1+|\Im\rho|$, $B=\max(4,\log X)$, $J_\rho=\sum_{j\ge1}B^{j-1}|c_{\rho,-j}|$. Write $M_\pm(R)=\sum_{R\le\pm\Im\rho<2R}J_\rho^2$, once per location. Suppose $\rho=\beta+i\tau$ is a pole of order $j$ with $\beta\ge1/2$ (reflect if necessary).

### 2.1 Either a better exponent, or exact transport

For a fixed height sign and every $\nu>0$, the **improved alternative** is

$$\limsup R^{1-2\beta+\nu}M_\pm(R)=\infty,\qquad
\limsup_{\pm\Im\xi\to\infty} X_\xi^{1-\beta+\nu}J_\xi=\infty. \tag{1}$$

If the positive-side alternative fails, for **every** prime $q\equiv1\pmod N$ the following identity of complete principal parts at $\rho$ is necessary:

$$\boxed{\operatorname{PP}_\rho L_{1/q}=\operatorname{PP}_\rho(q^{1-2s}L).} \tag{2}$$

For the negative side use $-1/q$ instead, by conjugation. A failed equality for that sign at even one prime suffices for (1). For absence of a common twisted pole as below the test is sign independent.

**Proof.** Failure of either bound yields $M_+(R)\ll R^{2\beta-1-\eta}$ for some $\eta>0$ by the local $O(\log R)$ Brauer count with multiplicity, decreasing $\eta$ as needed. At a pole $\xi$ of real part $u\ge1/2$, reflection on the same half-strip gives $J_\xi\ll X^{1-2u}J_{1-\bar\xi}$. On a circle of radius $2/B$ the analytic multiplier has this bound by uniform Stirling up to a constant, and the convolution in the weighted norm sums $\sum2^{-l}$. Thus $\sum_{\xi\text{ in block}}X^u J_\xi\ll R^{\beta+1/2-\eta/2}\sqrt{\log R}$ by Cauchy–Schwarz. No spacing hypothesis.

For fixed rational $\alpha>0$ use the right-minus-left Booker integral $S$ with raw kernel

$$h_{m,\alpha,\delta}(s)=\pi^{-s}\Gamma((s+e)/2)^2(s-1/2)^{m-e}(i\alpha e^{-i\delta})^{1/2-s},\qquad x=2\sin(\delta/2),$$

$m\ge4$ even. On the outer lines $7/4,-3/4$ use the argument $\pi/2-\delta$. Cauchy on the kernel alone at radius $1/B$ costs $O_{m,\alpha}(R^{m-1+u}e^{-\delta R})$ times $J_\xi$. Close the negative end separately on admissible contours, bounded uniformly in $\delta$ by exponential decay on the outer lines. Hence $x^{m-1/2}S=O(x^{-\beta+\eta/3})$. The leading inverse Mellin term at this normalization is, up to a nonzero scalar, the transform of

$$(2\pi)^{-s}\Gamma(s+m-1/2)\left[\alpha^{1/2-s}L_\alpha(s)-(-1)^eW(N\alpha)^{s-1/2}L^\vee_{-1/(N\alpha)}(s)\right].$$

All other terms cost $O_{\alpha,\lambda}(x^{-\lambda})$ for arbitrary small $\lambda>0$: move to $1+\lambda$ after extracting a power of $x$ in the phase or a lower gamma index, keeping the bottom integrable remainder on $7/4$. This is the [fixed-angle calculation](astra63_w20_audit_w20_big5_turn1_and_theorems.md#L28-L73) with the [general weight coefficients](astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L180-L206), not the moving average. Forward Mellin transformation makes the bracket regular at $\rho$. Apply this at $1$ and $1/q$; the dual phases agree since $q\equiv1\pmod N$. Subtract after multiplication by the analytic units. This proves (2), including the derivatives of $q^{1-2s}$ at subleading orders. For negative ordinates apply the proof to the conjugate representation and $\bar\rho$.

### 2.2 The nonprincipal channels have a compulsory size

Let $a_q,\Delta_q$ be trace and determinant. For $q\nmid N$, the multiplication law at $q^2$ gives the principal channel

$$C_q(s)=1-\frac q{q-1}(1-a_q q^{-s}+\Delta_q q^{-2s}).$$

Indeed the multiples contribute $[a_q q^{-s}-\Delta_q q^{-2s}]L$ and the unit average of a nonzero additive phase is $-1/(q-1)$. Fourier inversion on the units gives for the sign in (2)

$$\sum_{\chi\ne1\ (q)}\overline\chi(-1)\tau(\overline\chi)c^{\chi}_{\rho,-j}
=(q-1)(q^{1-2\rho}-C_q(\rho))c_{\rho,-j},$$

where $c^{\chi}$ is for the primitive $L$ twisted by $\chi$; all nonprincipal characters here are primitive, the old ramified factors twist normally, and the new $q$ factor is one. Reverse the phase for the other sign. For $q>2$, Cauchy gives

$$\sum_{\chi\ne1\ (q)}|c^{\chi}_{\rho,-j}|^2\ge
\frac{(q-1)^2}{q(q-2)}|q^{1-2\rho}-C_q(\rho)|^2 |c_{\rho,-j}|^2. \tag{3}$$

Use the *fixed* Laurent index $j$, even if some twists have higher order. Since $|C_q(\rho)|\ll q^{-\beta}$ and $\beta<1$, the right side is asymptotic to $q^{2-4\beta}|c_{\rho,-j}|^2$. In particular it does not decay at the critical line. For $N=41959^2$, $q=17605576811=10N+1$ is prime and the critical-line principal amplitude is at most $(2\sqrt q+2)/(q-1)<0.000015074$. This is a size test, not an enumeration of its characters.

**Coupling to §4.** In the binary family absence of (1) therefore requires, for every sufficiently large such $q$, a nonprincipal $\chi$ with $\operatorname{ord}_\rho G_\chi\ge j$ **and** $\operatorname{ord}_\rho(V_\chi H_\chi)\ge2j$ and the exact excess for that twist. The same $\rho$, not just a nearby ordinate, is required. Thus one prime with no such simultaneous zeros gives (1) on both ends. For $\beta\le9/10$ no theorem here guarantees such a prime. Conversely a failure of (1) is stronger than merely the existence of coincidences: phases and lower Laurent jets must agree too.

### 2.3 The escape is unconditional for a pole to the right of $9/10$

[derived; independent review requested] In the $2.A_5$ situation of §4, including a fixed twist, **(1) holds on both ends if $\beta>9/10$**. In particular if the pole real parts have supremum 1, for every $\epsilon>0$ the pointwise limsup with $X^\epsilon$ and the block limsup with $R^{-1+\epsilon}$ are infinite. No claim that a pole exists or has that supremum is needed. The proof uses the actual degree-ten Hecke denominator, not a GL(2) zero-density conjecture.

**Fixed-point sieve lemma.** At any fixed $\rho=\beta+i\tau$, $9/10<\beta<1$, among nonprincipal characters of prime modulus $Q<q\le2Q$ outside the finite bad set, at most $O_\rho(Q^{1-\delta})$ have $G_\chi(\rho)=0$, for a $\delta>0$ depending on $\beta$. Indeed write $G_\chi(s)=\sum b_n\chi(n)n^{-s}$ and $1/G_\chi(s)=\sum v_n\chi(n)n^{-s}$ on the right. Both coefficient sequences are bounded by $d_{10}(n)$ from the local polynomials; the new $q$ factor is 1. All completions are entire by induction of the twisted nontrivial line. They have conductor $Dq^{10}$ with $D$ fixed and one of two archimedean types. Let $Y=\sqrt{D} q^5$.

For clarity use an asymmetric smooth weight in the Mellin variable, with no gamma in its *first* term. Integrate $G_\chi(\rho+z)Y^z e^{z^2}/z$ on 2, move to $-2$ and reflect. This yields

$$G_\chi(\rho)=\sum b_n\chi(n)n^{-\rho}V(n/Y)+W_\chi Y^{1-2\rho}
\sum\bar b_n\bar\chi(n)n^{\rho-1}V^*(n/Y).$$

Here $V$ is the inverse Mellin transform of $e^{z^2}/z$ on 2; for $V^*$ multiply the integrand by the dual archimedean factor at $1-\rho+z$ divided by the original at $\rho-z$. The numerator has no pole on $\Re z\ge0$, the denominator is inverted, and the Gaussian absorbs the fixed vertical growth. Thus both weights and their log derivatives decay to arbitrary power at infinity and have uniformly bounded variation on dyadic intervals, by shifting a little left of zero for small arguments. In fact $V(u)=1+O_L(u^L)$ for every fixed $L>0$. Only $V$ needs this last assertion. These contour shifts are justified by the Hecke continuation and vertical strip bounds. The phases $W_\chi$ have modulus one.

Set $d=1-\beta<1/10$. Fix a sufficiently small $\lambda>0$ with $10d+3\lambda<1$ and $\lambda<1/10$. Multiply by $M_\chi=\sum_{m\le Q^\lambda}v_m\chi(m)m^{-\rho}$, bounded by $Q^{\lambda d+o(1)}$. Cut both sums at $Q^{5+\lambda}$ and replace $V$ by 1 through $Q^{5-\lambda}$, at total error $O(Q^{-10})$ after multiplication, by the arbitrarily rapid bounds. For the first, now sharp, short polynomial times $M_\chi$, the constant is 1 and all other terms through $Q^\lambda$ cancel identically. The remaining coefficients have size $n^{-\beta+o(1)}$, support $Q^\lambda<n\le Q^5$, and do not depend on $q$. It is essential to multiply **before** taking high moments on short blocks.

Use the primitive multiplicative large sieve $\ll(Q^2+L)\sum|a_n|^2$ for length $L$. For these prime moduli a direct proof suffices: expand the primitive characters by Gauss sums, use orthogonality on units and $|\tau(\chi)|^2=q$, and sum additive squares over distinct reduced fractions spaced $\ge1/(4Q^2)$. On disjoint intervals of length $1/(5Q^2)$ about these points, bound each squared point value by the local mean plus $2\int |f f'|$. Parseval after shifting the initial frequency to zero proves the estimate. Maximal prefixes cost only $O(\log^2(2L))$ by binary interval decomposition and Cauchy. This also controls the smoothly weighted blocks with varying $Y$ by partial summation.

For each dyadic block of the sharp product with upper scale $Q^x$ ($\lambda\le x\le5+o(1)$), take $k=\lceil 3/(2x)\rceil$ if $x<3/2$, otherwise 1. The $k$th power is a polynomial of length $O(Q^{kx})$ with coefficients $\ll n^{-\beta+o(1)}$ supported on a comparable range, by the fixed-order divisor bound. Thus the number of characters with that block exceeding $(\log Q)^{-2}$ in modulus is at most

$$Q^{\max\{2-(2\beta-1)kx,\,2d kx\}+o(1)}.$$

Here $3/2\le kx\le5+o(1)$, so both exponents are strictly below one. On the remaining weighted first sum $Q^{5-\lambda}<n\le Q^{5+\lambda}$ simply use the pointwise mollifier bound: the corresponding second-moment exponent is at most $2\lambda d+2d(5+\lambda)$. On the reflected sum a dyadic block ending at $L\le Q^{5+\lambda}$ costs

$$\ll Q^{10-20\beta+2\lambda d+o(1)}(Q^2+L)L^{2\beta-1}
 \le Q^{10d+\lambda+o(1)}.$$

The last expression is maximal at the upper cutoff. All exponents are below one; the number of blocks is logarithmic and $k$ is bounded in terms of $\lambda$. Outside $O(Q^{1-\delta})$ characters the product therefore differs from 1 by $o(1)$, proving the lemma. The same argument works with a fixed base twist: the finite excluded primes and the coefficients are then those of its fixed companion.

The prime number theorem in the **fixed** progression $1\bmod N$ gives $\gg_N Q/\log Q$ primes in the interval. Some, in fact a relative density one of these primes, have no such denominator zero for *any* nonprincipal character. Since $L_\chi=U_\chi/G_\chi$, this contradicts (3) unless (1) holds. This argument breaks at $10(1-\beta)=1$; it does not reach critical-line poles. It uses genuine reciprocal-angle transport and a whole family of twisted Hecke companions, information deliberately absent from the decoy below.

## 3. A signed decoy and the precise scope of linear sharpness

[derived; independent review requested] The quantifier on “linear” matters. The result below concerns tests of the normalized **secondary-signal identity** with its available error, not exact knowledge of a whole meromorphic function on a continuum. A model for absolute majorants alone would not suffice.

### 3.1 Statement

Fix $N=41959^2$, shift 1 and $W=-1$. There is a real meromorphic function $D$ obeying the genuine gamma reflection, with a simple central pole of residue 1, only simple critical-line poles, $O(\log(2+|t|))$ per unit interval, and, on both ends,

$$J_{1/2+it}\ll_\epsilon (1+|t|)^{-1+\epsilon},\qquad M_\pm(R)\ll_\epsilon R^{-1+\epsilon}.$$

Use $S_D$ for its actual right-minus-left contour integral with $h$ as in §2. Put $b_m=\sqrt{2\pi}$ (shift 1). For **every** fixed $A>0$, all integers $1\le n\le y^{-A}$, all fixed even $m\ge4$ and every $\epsilon>0$, as $y\downarrow0$, $x=y/n$,

$$x^{m-1}S_D(n,\delta)=i^{m+1} b_m F_m[D](y)+O_{m,A,\epsilon}(y^{1-\epsilon}), \tag{4}$$
$$F_m[D](y)=\frac1{2\pi i}\int_{(5/4)}(2\pi)^{-s}\Gamma(s+m-3/2)(s-1)^2D(s)y^{1/2-s}ds.$$

$F_m[D]$ does not tend to zero. The *same* model also gives (4) after replacing the left side by the mean over $\alpha=n+h/d$, $0\le h<d$, $x=y/\alpha$, and $D$ on the right by $D_d D$, where

$$D_d(s)=\prod_{p^l\parallel d}p^{-ls}\big(a_{p^l}-\Delta_p a_{p^{l-1}}p^{-s}\big). \tag{5}$$

Here $(d,N)=1$, $d\le\tfrac12\log\log(1/y)$, and one may prescribe in advance *all* real determinant-one Euler recursions with unit-modulus roots, e.g. the genuine unramified packet. Formula (5) is precisely the projection to multiples of $d$ for an Euler series. It uses $a_{pq}=a_pa_q$ and $a_{p^2}=a_p^2-\Delta_p$, not a free scalar. Only the averaged identities are asserted for rational shifts.

Consequently arbitrary real or complex linear combinations of these identities have discrepancy $\ll y^{1-\epsilon}\sum|w|$ for any finite selection of fixed weights $m$. This covers smoothed or signed averages, restricted sets (including primes, smooth integers and progressions), bilinear weights after collecting repeated indices, and data-dependent weights. It also covers integrand factors $l^{-s}$ on integer angles since $l^{-s}h_n=l^{-1/2}h_{nl}$ with gap parameter $ly$ in (4), with the corresponding rescaled error whenever $ly\to0$ and the polynomial angle range holds. In particular subpower total variation cannot force a power improvement. Even a different normalization must beat the displayed error measured against its actual total variation. The [previous common-signal proof](astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L211-L255) goes the other way at exponent $1+\nu$. Subject to that proof's review, **one is the sharp power for this information set**, both pointwise and in dyadic squared mass. No logarithmic endpoint is asserted.

### 3.2 Construction of the principal parts

Write $s_t=1/2+it$, $\gamma(s)=N^{s/2}\pi^{-s-1}\Gamma((s+1)/2)^2$. Begin with $c_0=1$. Use dyadic $R\ge R_0$ with $R_0$ a sufficiently large constant. Take a smooth nonnegative partition $\sum_R p(t/R)=1$ at large $t$, supported in $1/2<t/R<2$, **Gevrey 2 in the log coordinate**. For instance difference two nested dilations of a cutoff whose transition is the normalized integral of $\exp(-1/v-1/(1-v))$ on $(0,1)$. Cauchy at radius a fixed small fraction of the distance to the endpoint gives derivatives $\ll C^{l+1}(l!)^2$ after optimizing the exponential. Let $b(u)=1$ on $[0,1/6]$, supported in $[0,1/4)$ on the nonnegative axis, smooth. Set $T_R=(\log R)^4<R/4$ and $L_R=\operatorname{lcm}\{d\le\lfloor\log\log R\rfloor:(d,N)=1\}=R^{o(1)}$.

For each $|\tau|\le T_R$ already constructed, define an $L_R$-periodic weight $\mu_{R,\tau}(k)$ with mean 1. For each $p^r\parallel L_R$, partition residues by truncated valuation $v=\min(r,v_p(k))$. Assign total mass $D_{p^v}(s_\tau)-D_{p^{v+1}}(s_\tau)$ on class $v<r$ and $D_{p^r}(s_\tau)$ on class $r$, with $D_1=1$. Divide by the uniform class probability, and multiply these densities over primes. Telescoping and CRT give mean $D_d(s_\tau)$ on multiplying by $1_{d\mid k}$ for every $d\mid L_R$. The sup is $L_R^{O(1)}=R^{o(1)}$, since $|a_{p^l}|\le l+1$. These are complex weights, not positive probabilities.

On the grid $t\in\lambda_R^{-1}\mathbb Z$, $\lambda_R=8\log_2 R$ (choose dyadic $R$), form

$$d_R(t)=\frac{p(t/R)}{t\lambda_R}\sum_{|\tau|\le T_R}
 \frac{i}{2\pi}(s_\tau-1)^2 c_\tau
 \sum_{k\ge1} b(k/t)\mu_{R,\tau}(k) k^{-1+i\tau-it}.$$

Add $d_R(t)+\overline{\gamma(s_t)d_R(t)}/\gamma(s_t)$ to $c_t$ and the conjugate to $c_{-t}$. Combine coincident grid points and discard zero coefficients. Each input is final before use: later grids cannot affect $|\tau|\le T_R$. The reflected term imposes $\gamma(s_t)c_t\in\mathbb R$. The unit count is immediate. Inductively $|c_\tau|\le1$: bounded earlier coefficients give at most a fixed power of $\log R$ from the outer sum, $R^{o(1)}\log R$ from the inner one, hence each addition is $R^{-1+o(1)}$; increase $R_0$ to cover overlap. This proves both asserted upper bounds.

An actual meromorphic interpolation is

$$\gamma(s)D(s)=\sum_\tau \gamma(s_\tau)c_\tau\frac{e^{(s-s_\tau)^2}}{s-s_\tau}.$$

The series converges normally off its divisor; its reflection is odd, and conjugation is respected. On fixed exterior vertical lines and on selected horizontal edges a reciprocal-log distance from the ordinates, the Gaussian in $\Im s-\tau$ and Stirling give polynomial growth for $D$. Hence the contour integral equals the signed polar sum. Moving the $F_m$ line to $-1/2$ yields

$$F_m[D](y)=\sum_\tau (2\pi)^{-s_\tau}\Gamma(m-1+i\tau)(s_\tau-1)^2 c_\tau y^{-i\tau}+O_m(y). \tag{6}$$

The series is absolutely convergent; its logarithmic mean at zero is its nonzero constant coefficient. Inserting (5) multiplies each term by $D_d(s_\tau)$ and costs only $d^{O(1)}$ on the shifted line. There is no Dirichlet-series assertion for $D$.

### 3.3 Why the signed signal survives every integer average

[derived] The central kernel term vanishes and the negative tail is $O_m(x^{m-1})$ by exponential decay. In one positive slab put $Y=xR$. Stirling on $s_t$, including symbol derivatives on $t\asymp R$, gives

$$h_{m,\alpha,\delta}(s_t)=i^m b_m e^{-i\pi/4} t^{m-1/2}e^{-\delta t}
 e^{i(t\log(t/(2\pi\alpha))-t)}(1+O_m(1/t)).$$

The error is a smooth symbol: $l$ scaled derivatives of the relative remainder are $O_{m,l}(1/R)$ by Stirling on a slightly larger complex sector. The principal phase derivative after $k^{-it}$ is $\log(t/(2\pi\alpha k))$. For the reflected copy the derivative of the leading phase is $-\log(N\alpha t/(2\pi k))$; the remaining multiplier is again a constant times a smooth order-zero symbol. Thus there is **no reflected saddle** on $k/t\le1/4$.

It suffices to treat $R\ge\max(y^{-1/2},\sqrt\alpha)$: smaller slabs together cost $\ll x^{m-1}\sum R^{m-1/2+o(1)}\ll y^{1-\epsilon}$ by the coefficient bound and $m\ge4$. In the retained slabs $\alpha\le R^2$, $k\ll R$, so the two phase derivatives are at most $4\log R+O_N(1)$ in absolute value. Apply Poisson summation to each smooth slab with the grid factor $1/\lambda_R$. Every nonzero alias has derivative bounded below by a constant times $|l|\log R$ at alias $l$; repeated integration by parts after $t=Rv$ costs $O_j((R|l|)^{-j})$ relative to the absolute integral bound. The zero reflected frequency has the same saving in $R$. Derivatives hitting the damping cost fixed polynomials in $Y$ absorbed in $e^{-cY}$. In these estimates the arithmetic coefficients depend on $R,k,\tau$, **not** on $v$.

For the direct integral the unique saddle is $t_0=2\pi\alpha k$. Its phase is $-t_0$, curvature $1/t_0$, and $b(k/t_0)=1$. The stationary factor $e^{i\pi/4}\sqrt{2\pi t_0}$ cancels the Stirling phase and the remaining square-root power. With the exterior $x^{m-1}$ included the result per slab, before the $\tau$ multiplier $i(s_\tau-1)^2 c_\tau/(2\pi)$, is

$$i^m b_m\sqrt{2\pi}\sum_{k\ge1} \mu_{R,\tau}(k)e^{-2\pi i\alpha k}k^{-1+i\tau}
 (2\pi y k)^{m-1} e^{-2\pi y k}p(2\pi\alpha k/R). \tag{7}$$

Here the **total** remainder per slab, including all $k,\tau$, is $O_{m,\epsilon}(R^{-1+\epsilon}Y^{m-1}e^{-cY})$. To see uniformity, when $t_0/R\in[1/4,4]$ use the smooth quadratic coordinate $\operatorname{sgn}(v-v_0)\sqrt{2(\Phi(v)-\Phi(v_0))}$ for the scaled phase $\Phi(v)=v\log(v/v_0)-v$. Its inverse and derivatives are uniformly bounded on the amplitude support. Gaussian Fourier inversion and $|e^{-i\xi^2/(2R)}-1|\le\xi^2/(2R)$ give the leading term and $O(R^{-3/2})$ integral error using four amplitude derivatives. Outside this range integrate by parts. The prefactor before stationary phase is $O(Y^{m-1}R^{1/2})$ times the summable-on-this-slab weights of total $R^{o(1)}$. The $O(1/t)$ symbol is treated by the same stationary estimate, not by a global absolute sum. Replacing $\delta$ by $x$ in the main term costs $O(Y^3/R^2)$ against an exponential. These arguments also handle saddles crossing the edge of a smooth cutoff.

For $\alpha=n+h/d$, replace the periodic factor in (7) by its mean. The error by partial summation is

$$\ll R^{o(1)}Y^{m-1} e^{-cY}\,\alpha/R,$$

since a centered partial sum costs at most twice the period times the sup, and the remaining smooth factor has that variation up to a polynomial in $1+|\tau|+Y$. This also covers replacing the mean sum by an integral over positive real $k$. Here $d\mid L_R$ for all retained slabs at small $y$. For integers the mean is 1; for the $h$-average it is (5) by additive orthogonality. In taking that average there is a detail: $p(2\pi\alpha k/R)$ still depends on $h$. First sum the integrals over $R$ **separately for each $h$**. The Fourier mean against $e^{-2\pi ihk/d}$ is independent of the larger period by the same valuation marginal construction, so it factors out. Only then average over $h$.

The $\tau$ truncation can be removed from these integrals with power accuracy. In $u=\log(2\pi\alpha k/R)$ the integral is a Fourier transform at $\tau$ of $p(e^u)(Ye^u)^{m-1}e^{-Ye^u}$ up to a unit phase. Its $l$th derivative on the fixed support is at most $C_m^{l+1}(l!)^2Y^{m-1}e^{-cY}$ by the Gevrey choice and Cauchy in a small strip. Integrating by parts $l\asymp c'\sqrt{|\tau|}$ times gives $e^{-c''\sqrt{|\tau|}}$. Thus $|\tau|>(\log R)^4$ costs less than any power of $R^{-1}$, even with polynomial weights and the unit counts. This is why an unspecified smooth cutoff and a logarithmic truncation would not suffice. Extend the partition through the omitted small scales: the same bound summed over all $\tau$ costs $\ll d^{O(1)}\sum_{R<\max(y^{-1/2},\sqrt\alpha)}Y^{m-1}$, including the dyadic scales below $R_0$.

Summing all errors gives $O(y^{1-\epsilon})$ since $\alpha/R=y/Y$, $\alpha\ll y^{-A}$ and the $R^{o(1)}$ losses can be taken arbitrarily small for fixed $A$. The resulting integral without partition is $(2\pi y)^{-i\tau}\Gamma(m-1+i\tau)$. Multiplication by $\sqrt{2\pi}\, i/(2\pi)$ gives exactly (6) times $i$, proving (4). [Finite controls](../checks/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central_check.py#L777-L838) check every divisor of $2^4 3^2 5\cdot7$, and an exact-gamma one-mode reflected saddle with a compact polynomial bump: relative errors $0.12484,0.03153$ at $n=32,128$. They are not the proof of the asymptotic.

**What breaks this decoy?** Its valuation weights are uniform within units. At a prime denominator its nonzero Fourier modes all have the principal amplitude $C_q$, incompatible with (2) at the central seed for large $q\equiv1\pmod N$. It reproduces the projected Hecke channels but **not** the individual reciprocal-angle equations, primitive-character functional equations, full Euler series or entire arithmetic companions. No assertion about all conceivable linear observables, all growing conductors or exact deconvolution is warranted. The extra arithmetic input (3) is explicit: exclude coherent nonprincipal transport at one prime, or bound the corresponding simultaneous twist zeros. Multiplicativity in the divisor projections alone does not do this.

## 4. Minimal entire-factor library and pole compatibility

[derived/computed] Use raw Artin functions; write addition of characters as multiplication of functions. Names in character equations also denote their functions in products. Ordinary characters are $1,A,B,C,T$ of degrees $1,3,3,4,5$; spin are $a,b,c,d$ of degrees $2,2,4,6$. Lowercase $c,d$ are $W_4,W_6$. Capital $C$ denotes $Q_4$ in §5. This section concerns the determinant-one binary cover; a common Dirichlet twist may be applied **after** a character identity. Denominator cost is the sum of induced degrees with multiplicity, not conductor or number of distinct factors. The library consists of inductions of all lines, all dihedral doublets and binary tetrahedral doublets from the finite group specified. It does not include hypothesized cuspidal lifts. Zeta terms are made entire by multiplying each by $s-1$ (and also $s$ for completions); numerator and denominator have the same trivial multiplicity. We state separately the option of disallowing trivial inductions altogether.

### 4.1 Character and local checks

Let $\phi=(1+\sqrt5)/2$, $\phi'=1-\phi$. On the nine classes grouped by order $1,2,3,4,6,10_a,10_b,5_a,5_b$ of respective sizes $1,1,20,30,20,12,12,12,12$, the pairs $(a,b)$ are

$$(2,2),(-2,-2),(-1,-1),(0,0),(1,1),(\phi,\phi'),(\phi',\phi),(-\phi,-\phi'),(-\phi',-\phi).$$

The remaining rows **at every class** are $A=a^2-1$, $B=b^2-1$, $C=ab$, $T=a^4-3a^2+1$, $c=a^3-2a$, $d=a^5-4a^3+3a$. These are characters by the defining binary representation, Galois conjugation and symmetric powers. Orthogonality and squared degrees 120 exhaust the table. On $A_5$ this reads $C=(4,0,1,-1,-1)$, $A+B=(6,-2,0,1,1)$, in projective order $1,2,3,5_a,5_b$. Thus $1+C$ is the permutation representation on five letters, while $A+B$ is induced by the sign of the order-ten normalizer: induction by the rotation subgroup minus the normalizer permutation. Consequently

$$L(C)=\zeta_{K_5}/\zeta,\qquad L(A)L(B)=\zeta_{K_{12}}/\zeta_{K_6}=L_{K_6}(\chi_{K_{12}/K_6}).$$

The second is a nontrivial quadratic Hecke function; the first equality is **meromorphic**, not an induction proof of global entirety. At every unramified place equality on powers identifies the entire inverse Euler polynomial by Newton identities. At any ramified place the trace of $F^l$ on invariants is $|I|^{-1}\sum_{g\in I}\chi(F^l g)$, so the same identities give all local coefficients, not just almost all of them.

For the [41959 lift](astra63_w20_audit_w20_big2_turn1_and_theorems.md#L181-L196) there is one bad finite prime $P=41959$, $I=C_3$, $F=-I_2$ modulo inertia (choose the cubic completion with the tame characters trivial at $P$). In the above character order $1,A,B,C,T,a,b,c,d$ the **inverse** Euler polynomials are $(1-X)^r$ on the ordinary rows and $(1+X)^r$ on spin, $X=P^{-s}$, with

|case|1|A|B|C|T|a|b|c|d|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|untwisted $r$|1|1|1|2|1|0|0|2|2|
|either cubic twist $r$|0|1|1|1|2|1|1|1|2|

Tame exponent is degree minus $r$; at infinity shifts are 0 on ordinary and 1 on spin. Direct coset orbit lengths at indices $5,6,12$ are $(1,1,3),(3,3),(3,3,3,3)$ with Frobenius trivial on the orbits. The corresponding field denominators are $(1-X)^{3,2,4}$ respectively: both ratios have $(1-X)^2$. No prime was deleted to get either equality.

[Exact enumeration](../checks/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central_check.py#L339-L565): generate $\mathrm{SL}_2(5)$, all 76 subgroups by adjoining generators, 12 conjugacy types. Propagate all possible root-of-unity images of the generators, rejecting inconsistent relations. Inner products are in $\mathbb Z[\zeta_{60}]$; for each induced column also check the conjugation sum on **all 120 elements**. The 32 distinct monomial columns include 20 without a trivial summand. The dihedral two-dimensional restrictions and their twists are rotation-line inductions by transitivity. More explicitly, at orders 12 and 20 the nonfixed rotation weights modulo 6 and 10 occur in pairs $\{l,-l\}$; the fixed weights extend as lines. The two spin restrictions, their line twists and the ordinary rotation inductions exhaust these pairs. Order 8 contributes the unique quaternionic doublet. On order 24 the three doublets are the natural restriction and its two cubic twists (the dimension squares $3+3\cdot4+9=24$ include the three lines and ordinary triplet). The natural one restricts from both $a,b$; its inner products with the four spin restrictions are $(1,1,0,1)$; the two others give $(0,0,1,1)$. Inducing the natural one gives the **only** new column $Q_s=a+b+d$. This uses the solvable tetrahedral Artin theorem over the quintic base (Langlands, *Base Change for GL(2)*, Theorem 3.3, as in the [prior induction](astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L327-L332)). It does not assume nonsolvable base change or that the original icosahedral doublet is automorphic.

### 4.2 All minimal denominators

Use the following generating **characters**:

$$Z=1,\quad P_0=A+B,\quad J=A+B+C,\quad B_5=1+C,\quad X=A+C+T,\quad Y=B+C+T,\quad T;$$
$$H=d,\quad G=c+d,\quad U=a+c+d,\quad V=b+c+d,\quad Q_s=a+b+d.$$

$P_0,J$ come from the signs on the projective dihedrals of orders 10 and 6; $T$ from a nontrivial cubic line of $A_4$; $X,Y$ from order-five rotation lines in the quotient. The order-20 and order-12 binary inverting lifts with the rotation mapped to $-1$ give $H,G$ respectively. Primitive order-ten rotation lines give $U,V$. The verifier checks that every raw column is a nonnegative sum of this list, and each generator occurs. In particular the old degree-20 column is $Q_s+G$. Relations in multiplicative notation are

$$XY P_0=J^2 T^2,\qquad B_5 P_0=ZJ,\qquad UVH=Q_sG^2.$$

The table lists **all** componentwise minimal denominators after splitting into these generators, with a numerator for each, sorted by degree cost. Numerators and denominators now denote functions.

|target|presentations|minimum degree|
|---|---|---:|
|$A$|$XZ/(TB_5),\ JT/Y,\ XP_0/(TJ)$|10|
|$B$|$YZ/(TB_5),\ JT/X,\ YP_0/(TJ)$|10|
|$C$|$B_5/Z,\ J/P_0,\ XY/(JT^2)$|1|
|$T$|$T$|0|
|$a$|$U/G,\ Q_sG/(VH)$|10|
|$b$|$V/G,\ Q_sG/(UH)$|10|
|$c$|$G/H,\ UV/(Q_sG)$|6|
|$d$|$H$|0|

If trivial inductions are forbidden, remove the presentations using $Z,B_5$; the first three minima become **12,12,6**. Without the tetrahedral input $Q_s$ is not a positive column; e.g. the old $a$ presentation uses the monomial degree-20 function in its numerator. The improvement is in the zero constraint, not a smaller scalar minimum for $a$.

**Unbounded minimality proof.** For an ordinary target $(a_0,b_0,c_0,d_0)$ in the four nontrivial coordinates, the signed exponents on $(X,Y,T,P_0,J,B_5,Z)$ are exactly

$$(a_0-u,b_0-u,d_0-a_0-b_0+2u,u-j,j,c_0-a_0-b_0+2u-j,a_0+b_0-c_0-2u+j),\quad u,j\in\mathbb Z.$$

For $A$, $u\ge1$ incurs $Y$; $u\le0$ incurs $T$ and either $J$ if $j<0$ or $B_5$ otherwise. Exchange for $B$. For $C$, if neither $Z$ nor $P_0$ occurs below the line then $1+2u\le j\le u$, hence $u\le-1$ and the denominator contains $JT^2$. For a spin target in the order $(a,b,c,d)$ the signed exponents on $(U,V,H,Q_s,G)$ are

$$(a_0+u,b_0+u,d_0-c_0+u,-u,c_0-a_0-b_0-2u).$$

For $a$, $u\ge0$ incurs $G$, $u<0$ incurs $VH$; exchange for $b$. For $c$, $u\le0$ incurs $H$, $u>0$ incurs $Q_sG$. These parametrizations are obtained by solving the individual character coordinates, so there are no hidden lattice congruences. Positive cross-sector factors cannot improve a minimum. The finite signed box in the script is only a check; a second breadth-first degree enumeration recovers all eight minima independently.

### 4.3 What a genuine pole forces, and what the upper envelope costs

[derived] Denote orders by lowercase $g,h,u,v,q_s$ for $G,H,U,V,Q_s$. The complete spin cone in this library is

$$g,h,u,v,q_s\ge0,\qquad u+v+h=q_s+2g.$$

An $a$-pole of depth $k$ has $u=g-k\ge0$ and

$$\boxed{v+h=q_s+g+k\ge g+k\ge2k.}$$

If $b$ also has pole depth $l$, then $h=q_s+k+l$. At the untwisted center $g,h,q_s$ are odd positive, $u,v$ even nonnegative, by the [signs](astra63_w20_audit_w20_big5_turn1_and_theorems.md#L107-L115). There $k$ is odd, $v+h\ge 2k+1$, and $h\ge k+l+1$ for a joint pole. The spin-order vector $(\operatorname{ord}a,\operatorname{ord}b,\operatorname{ord}c,\operatorname{ord}d)=(-1,-1,0,1)$, allowed by the old monomial cone away from symmetry constraints, now fails. Equality $v+h=2k$ really is possible in the new local cone: take $g=k$, $u=h=q_s=0$, $v=2k$. These are not assertions about actual arithmetic zeros.

There is exact compatibility of **all jets**, not just orders. Write $z=s-\rho$ and $D^*=z^{-\operatorname{ord}D}D$. Then

$$C(z)=\sum_{i=0}^{k-1}c_{\rho,-k+i}z^i\equiv U^*/G^*\equiv Q_s^*G^*/(V^* H^*)\pmod{z^k}.$$

For instance with both generators of orders $(u,g)=(0,1)$ the simple residue is $U(\rho)/G'(\rho)$, whereas for $v+h=2$ the other denominator has a **double** zero and the numerator has one. The leading coefficients and every higher coefficient must satisfy $U^*V^*H^*=Q_s^*(G^*)^2$. Conversely arbitrary holomorphic units satisfying that relation and the nonnegative integer orders above give meromorphic germs $a=U/G,b=V/G,c=G/H,d=H$ realizing the entire library locally. No additional independent jet inequality arises from these product identities. On the symmetry line one must impose reflection as well.

**A separation-sensitive unconditional bound.** For a pole $\rho$ of $a$, $X=3+|\Im\rho|$, let $\mathcal P$ be the other distinct poles within distance 2 and put $d_*=\min(1,\min_{\xi\in\mathcal P}|\rho-\xi|)$, using 1 if empty. With $k=\operatorname{ord}_{\rm pole}(\rho)$, $k_\xi$ defined similarly and $B=\max(4,\log X)$, one obtains

$$J_\rho\ll X^C \big(\max(B,d_*^{-1})\big)^{k-1}
 \prod_{\xi\in\mathcal P}\max(1,|\rho-\xi|^{-1})^{k_\xi}. \tag{8}$$

Constants can depend on the representation. The distinct-pole product, not the product over all companion zeros, is intentional. Proof: center a fixed disk at $2+i\Im\rho$ with outer radius 10. The raw entire Hecke companions $U,G$ are polynomially bounded there by their functional equations and strip Phragmén–Lindelöf, and $|G|$ at the center is bounded below by the Euler product. Jensen bounds the number of its zeros within 8 by $O(\log X)$. Divide those zeros out with radius-10 Blaschke factors; the quotient is polynomially bounded and has a polynomial lower bound inside 5 by Harnack on the zero-free disk of radius 8. On a circle about $\rho$ of some radius in $[1,2]$, the product of the omitted factors is at least $X^{-C}$: integrate $\log\min(1,|r-|\xi-\rho||)$ on that interval and use the uniform lower mean $-1-\log2$. Every point of this circle is inside 5. Removing **actual** poles by multiplication by $z^k\prod_{\mathcal P}(s-\xi)^{k_\xi}$ now gives a holomorphic function bounded by $X^C$ throughout the smaller disk; the extra factors on its boundary cost only $4^{O(\log X)}$. Cauchy for $z^k L(a)$ on radius $d_*/2$ gives (8) after absorbing constants to powers $O(\log X)$. Squaring and summing the right side gives the corresponding block envelope; $O(R\log R)$ locations suffice. If no other pole is close and the order is bounded, this is still a **positive** polynomial cost, nowhere near $R^{-1-\nu}$.

By contrast, $G=z(z-\delta), U=H=Q_s=1,V=G^2$ obey all relations with uniformly bounded companions on a fixed disk, even with a uniform lower bound at an exterior reference point, yet the two simple residues are $\mp1/\delta$. One can take $\delta$ arbitrarily small. The sum against a holomorphic kernel is a bounded divided difference while the unsigned square sum diverges. Thus orders, local zero counts and polynomial companion upper bounds alone cannot delete the distance losses. Neither (8) nor this countermodel rules out an arithmetic bound exploiting more than those inputs.

## 5. Central jets without assuming the desired quotient is entire

### 5.1 Degree four: unconditional result

[computed] Let $P=41959$, $f=X^5-X^4-18X^3-15X^2+13X+3$ and $K_5=\mathbb Q[X]/f$. The [central routine](../checks/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central_check.py#L41-L172) checks equality of polynomial and field discriminant $P^2$, five real roots, irreducibility, and the bad decomposition. The good orders at 2 and 3 give a five-cycle and a three-cycle in $A_5$, forcing $A_5$. At good $p$ compute $\deg\gcd(X^p-X,f)$ in the prime field: fixed-letter counts $0,1,2,5$ determine types $5,221,311,11111$. All 148,932 good primes in the two-million packet agree. Extend this **ordinary** sieve independently through 12,000,000, not the spin array. Counts in this order: $315173,196722,263001,13163$; add the bad prime with residue degrees $1,1,1$. Multiply one geometric factor per residue degree by ascending in-place summation. The norm counts including zero placeholder have sum 7,148,549, maximum 300, little-endian unsigned 32-bit SHA-256 `9af9a819a30646c1efbc6b1b3eab659210ff3d7fc4220cafe6310b76f42ff6b8`.

Here are **raw derivatives**, not Taylor coefficients. Each displayed decimal has absolute error less than $10^{-48}$, including all truncations.

|$k$|$Q_4^{(k)}(1/2)$|
|---:|---:|
|0|0.577476854066580205411025765880152474176165300779472|
|1|0.0577006836682523774396393222522152234960895144284324|
|2|−2.66520991239396684955055470213903955046490157544646|
|3|36.5418238684455977232583573916840504805422690719292|

The order of vanishing is **exactly zero**. The corresponding completed quotient has value $6506.1125806963447493185\ldots$, second derivative $81795.357112161866861934\ldots$ and **zero** odd derivatives. Raw odd derivatives need not vanish.

### 5.2 Mellin split and error ledger

[derived] Write $\Gamma_\mathbb R(s)=\pi^{-s/2}\Gamma(s/2)$. Use the entire symmetric function

$$\Xi(s)=s(s-1)P^s\Gamma_\mathbb R(s)^5\zeta_{K_5}(s).$$

Clearing the two zeta poles before splitting removes any need to estimate the regulator or assume Dedekind's conjecture. Right-minus-left and reflection give the exact smoothed incomplete Mellin formula

$$\Xi(s)=\frac1{2\pi i}\int_{(c)}\Xi(w)\left(\frac1{w-s}+\frac1{w-1+s}\right)dw.$$

Expanding the absolutely convergent Dirichlet series on the right produces the usual two incomplete multiple-gamma kernels (with $w(w-1)$ acting on the smooth weight). We evaluate on their defining Mellin lines, not by truncating the series at $s=1/2$. At $s=1/2+z$ the coefficient kernel is $(1+(-1)^k)/(w-1/2)^{k+1}$. Divide the resulting jets first by $s(s-1)\Gamma_\mathbb R(s)\zeta(s)$ (constant term strictly positive by Arb), then by $P^s\Gamma_\mathbb R(s)^4$, and multiply by $k!$.

Use $c=13$, step $1/h=1/5$, node height $Y=115$, tail line $r=56$, and $M_0=12000000$. Define for $t\ge3$, $v=5\theta/2$, $u=t+y$,

$$B_5(t,\theta,y)=\frac2\pi(P/\pi^{5/2})^t\Gamma(t/2)^5
 (\cos\theta)^{-5t/2} e^{-vy}(u^2/v+2u/v^2+2/v^3).$$

Rotate each gamma integral by $\operatorname{sgn}(\Im w)\theta$ and use $|w(w-1)|\le(t+|\Im w|)^2$. The displayed exponential integral bounds both tails and both kernels. The omitted Dirichlet tail can move alone to $r$ by absolute convergence; $\zeta_{K_5}(5/4)\le\zeta(5/4)^5<5^5$. For the infinite trapezoid use Fourier summation on the vertical parameter, shifting positive and negative frequencies separately to 3 and 33; summing the geometric factors accounts for the denominators below. On both lines the truncated Dirichlet polynomial costs $\le2^5$. Beyond $Y$ the majorant is decreasing, so the integral bounds the omitted mesh nodes.

|source|absolute error per retained Taylor coefficient of $\Xi$|
|---|---:|
|$5^5 M_0^{5/4-r}B_5(r,1/8,0)$|$<5.047\cdot10^{-51}$|
|$32\sum_{t=3,33}B_5(t,1,0)/(e^{2\pi h|t-c|}-1)$|$<1.800\cdot10^{-72}$|
|$32 B_5(c,27/20,Y)$|$<1.281\cdot10^{-86}$|
|576-bit numerical radii, including moment error|$<5.335\cdot10^{-73}$|

The original two-million cutoff at $r=29$ gives a bound above $10^{-18}$ in the first row, not enough by this proof. At a node $w=c+ij/h$, group integers about $b$ with $|n-b|\le b/12$. Expand $(1-(b-n)/b)^{-w}$ through $k-1$; the Lagrange integral remainder after multiplying by $b^{-w}$ and summing absolute coefficients of total $A$ is at most

$$A b^{-c}\binom{c+Y+k-1}{k}\,12^c/11^{c+k}.$$

Choose $k$ per nonsingleton cell to make this $\le10^{-132}$. Use exact integer moments, then ball matrix products (97 cells, maximum length 205). The alias and mesh analyses concern the exact truncated polynomial; moment errors are added only at retained nodes.

### 5.3 Cubic pair: rigorous corrected values, not a pole waiver

[computed/derived] The [binary signs and ramification](astra63_w20_audit_w20_big5_turn1_and_theorems.md#L107-L117) give $\omega(6)=e^{2\pi i/3}$, conductor $P$, gamma $\Gamma_\mathbb R(s+1)^2$, $W=\tau(\omega^2)/\sqrt P=0.53265320086237556-0.84633360302605603 i+O(10^{-16})$. Indeed the remaining tame character is $\omega^2$, its unramified twist contributes minus, cancelling the infinity minus. The conjugate character gives conjugate answers. Write $\Lambda(s)=P^{s/2}\Gamma_\mathbb R(s+1)^2 L(s)$ and define

$$L^\#(s)=\frac{1}{P^{s/2}\Gamma_\mathbb R(s+1)^2}\frac1{2\pi i}\int_{(12)}
 \left(\frac{\Lambda(w)}{w-s}+W\frac{\Lambda^\vee(w)}{w-1+s}\right)dw.$$

Off the poles this equals $L(s)$ **plus** the selected-contour sum of $\operatorname{Res}_{w=\rho}\Lambda(w)/(w-s)$ divided by the completion factor, where the residue is of the whole integrand. At a pole use analytic continuation of the combination. Even at a regular center distant poles can alter these derivatives. The two raw split jets below are unconditional for $L^\#$ and conditional on entirety for $L$; component errors $<10^{-33}$.

|$k$|$a\omega$|$b\omega$|
|---:|---|---|
|0|$1.92346270683090842374782312415244671-1.06213925109900290369393269828839318i$|$0.47513986524165594660194139763932332-0.26237301032289713809599595592437067i$|
|1|$-5.05102908036790061075518592765625746+4.90563886259920605492680319168459198i$|$-0.76425514225767991296357308571489612+2.08733105907201493646816470524758169i$|
|2|$28.01738144117346545620815046314848999-28.55783315142828891744932309740773253i$|$4.14232235639147443751184572436082488-12.58444141932024105078299220736560026i$|
|3|$-158.92805076505535552713192770984104731+172.98630811250594701880359246556948478i$|$-16.94560240707957114361246192856202623+87.75936253978270947809908628550427347i$|

[Verifier](../checks/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central_check.py#L684-L740): $c=12,h=6,Y=170,r=52$, 20,000 indices, 464 bits, shifted lines 3 and 32. Replace $B_5$ by $2\pi^{-2}(\sqrt P/\pi)^t\Gamma((t+1)/2)^2(\cos\theta)^{-t-1} e^{-\theta y}/\theta$ and $5^5$ by 25. Truncation, alias and mesh costs below $4.42\cdot10^{-71},9.37\cdot10^{-141},1.89\cdot10^{-64}$ respectively. Split the four signed real channels before conjugate-node pairing; the reflected Taylor multiplier is $(-1)^k W$ on the conjugate. No high-accuracy $L_{K_6}(\chi)$ value is claimed: its square-root conductor $P^2=1760557681$ already exceeds the spin prefix by a factor above 880, and no adequate degree-six tail was verified. Nor does any of this evaluate the degree-ten derivative.

## 6. Signed cusp coefficients and the finite singular spectrum

### 6.1 Three observables and one normalization

[derived/computed] Use the [unitary-cusp convention](astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L139-L160). Put $h=e^{-x}$, $F(x)=4h^3\sum_{n\ge1} n a_n K_0(2nh)$, $K_k(v)=[z^k]\exp(vz/(1-z))$ (the subscript zero on the Bessel function has its usual different meaning). For $1\le k\le64$ and $\kappa=3,4$ compute

$$S_{k,\kappa}=\int_0^\infty F(x)K_k(-\kappa x)\,dx.$$

Use $a,b$ for the two untwisted embeddings ($a_2=1-\phi,\phi$), deleting multiples of $P$; for $a\omega$ restore the cubic phase on the prime-to-$P$ part with $a_P=-1$. The control $G_\omega$ replaces the good primes up to $M=2000000$ in $L(4s,\omega)/L(2s,\omega^2)$ by the true $a\omega$ factors, with the true $P$ factor. It is **matched to the twist**, not to either untwisted series. Its known [scale-3 pass and scale-4 failure](astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L291-L302) are infinite-series statements.

* **Window**: truncate the integral only at $x=10$. The genuine twist and patch share the same certified window intervals, since both satisfy the divisor majorant and agree through $M$.
* **Full**: unconditionally, $S$ is the coefficient of $\Gamma((3+w)/2)^2 L(2+w)$ minus the negative-$x$ bulk, where $w=\kappa z/(1-z)$. Mellin integration of $K_0$ proves this on a neighborhood of zero, without a leftward shift. Use an explicit infinite tail for genuine rows. For the patch use the **whole** Dirichlet quotient and the finite Euler corrections as jets, not just its prefix. At a patched good prime put $t=\omega(p)p^{-s}$; the correction is $(1+t^2)/(1-a_p t+t^2)$; at $P$ it is $1/(1+P^{-s})$. The character is selected by testing its value at 6. The full patch need not satisfy reflection.
* **Reflected split**: put $x_0=\log(\sqrt N/\pi)$ and append to the window

$$W\int_{-\infty}^{2x_0-10} e^{3(y-x_0)}\overline{F(y)} K_k(-\kappa(2x_0-y))\,dy.$$

Here $N=P^2,W=-1$ for the two untwisted embeddings, $N=P$ with §5.3's $W$ for the twist. This is an unconditional, rapidly computable observable. Indeed $F(x)=\pi e^{-2x}\int_{(c)}\Lambda(s)e^{s(x-x_0)}ds/(2\pi i)$. Moving to $1-c$ gives $W e^{-3(x-x_0)}\overline{F(2x_0-x)}$ **plus** the completed polar defect. Thus if the genuine function is entire the split is its full answer. Otherwise the difference is the integral of the defect on $x>10$, not known to vanish; do not exchange an infinite sum of unbounded residues with that integral.

The verifier emits **all** 64 coefficients at both scales per row: `S` lines give the prefix-minus-bulk center (full jet for patch) and a conservative additional complex radius, `split S` gives the reflected value. The printed ball around a center must also be retained. Some illustrative values (rounding errors below $10^{-7}$ times $\max(1,|S|)$):

|scale|row|$S_1$|$S_8$|$S_{32}$|$S_{64}$|
|---:|---|---|---|---|---|
|3|twist split|$-.56656012+.13460590i$|$.04236292-.13003092i$|$-.00415938+.00007072i$|$.00003322+.00038048i$|
|3|patch full|$-.56656012+.13460590i$|$.04239326-.12957203i$|$.00406782+.01294717i$|$-.00635190+.00397344i$|
|4|twist split|$-.75541349+.17947453i$|$11.4824613-12.9617302i$|$.27120411-.39748520i$|$.00240049+.00734042i$|
|4|patch full|$-.75541349+.17947453i$|$11.4825676-12.9560827i$|$-128519.421+11878.351i$|$501700682-1284858897i$|

Full genuine componentwise tail costs at indices $1,2,3,4,8,16,32,64$ are bounded by the following, **not** by the tiny split radii:

|scale|1|2|3|4|8|16|32|64|
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|3|.000712|.01788|.313|4.28|16105|$1.365\cdot10^8$|$7.336\cdot10^{13}$|$1.633\cdot10^{24}$|
|4|.000949|.03146|.721|12.80|239570|$4.523\cdot10^{10}$|$1.349\cdot10^{19}$|$1.203\cdot10^{35}$|

### 6.2 Certification of sums and transforms

[Verifier: patch and quadrature](../checks/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central_check.py#L175-L337) · [coefficient tails](../checks/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central_check.py#L567-L585) · [mirror](../checks/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central_check.py#L742-L775). The two input digests are `beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b` for the prime table and `efe3235f1a0564f94728769bdf61da8c2047c7819ef37767a3fb0260be3fdfe7` for the paired signed arrays. These are the [previously independently rebuilt spin data](astra63_w20_audit_w20_big5_turn1_and_theorems.md#L115-L120). The new binary calculation uses those data, not a second reconstruction of the lift.

1. With centers $m$ use 115 cells $|t|=|n/m-1|\le1/16$ and exact integer moments of $n a_n(n-m)^j$ in each rational component. For the finite transform expand $(1+t)^{-3-w}$ to 122 terms. On $|t|=1/2, |w|=1$ its modulus is $\le16e^{\pi/2}<80$; the tail costs $80(8/7)8^{-122}$ times the sum of $n|a_n|/m^2$. Cauchy in $w$ bounds every jet error before composition; singletons are exact. Total $<10^{-99}$ there. The patch product uses 448-bit complex power series through degree 64; its real and imaginary jets are composed separately at 576 bits.
2. On each $A<n\le2A$, $\sum d_2(n)\le A(3+\log(2A))$ by summing $A/d+1$. On a generating circle of radius $r$ put $b=\kappa r/(1+r)<1$, $d=\kappa r/(1-r)$, $q=2^{b-1}$. The full omitted coefficient costs at most

$$r^{-k}\max\{\Gamma((3-b)/2),\Gamma((3+d)/2)\}^2 M^{b-1}
\left(\frac{3+\log(2M)}{1-q}+\frac{q\log2}{(1-q)^2}\right).$$

Use gamma log convexity and $\Re w\ge-b$. Take the best tested hundredth-radius; through order six also use the absolute convolution of gamma coefficients with $K_j(+\kappa\log(2A))$ on successive shells. Beyond shell 99 the positive polynomials of degree at most seven times $2^{-j}$ have ratio below $3/5$; tripling the last shell suffices.

3. For $K_0(z(1+t))$, $z=2mh$, use 68 Taylor terms from $(1+t)f''+f'-z^2(1+t)f=0$. The circle-$1/2$ bound $e^{-z/2}\sqrt{\pi/z}$ gives the same geometric factor $(8/7)8^{-68}$. Above $z=70$ compute both Bessel seeds of orders $\nu=0,1$ by the expansion after $e^{-z}\sqrt{\pi/(2z)}$ with coefficient ratio $(4\nu^2-(2j+1)^2)/(8(j+1))$. Sixty-four terms, remainder at most the first omitted magnitude: in the gamma-integral representation the remaining factor is $(1+u/(2z))^{\nu-1/2}$ against $u^{\nu-1/2}e^{-u}/\Gamma(\nu+1/2)$; Taylor's integral remainder is bounded by that first term for $u\ge0$. Above $z=150$ skip the entire cell and everything after it, bounding from its **first** index $n_0$ (otherwise $M+1$) by $2\sqrt{\pi/(4n_0h)}\sum_{n\ge n_0}n^2e^{-2nh}$ before multiplying by $4h^3$.
4. Gauss–Legendre on panels of length at most 1, 128 nodes on $[-5,10]$ and 138 on the reflected intervals. On a disk of radius 1 centered at $c$, let $d=e^{-c-1}$, $q=e^{-d}$. Since $\Re(2h)\ge d$, a bound for $F$ is $8e^{-3(c-1)}\sqrt{\pi/(2d)}q(1+q)/(1-q)^3$. Multiply by $2^{64}\exp(4+\max(4c/3,-4c))$ from the Laguerre generating circle $1/2$. For the mirror use center $2x_0-c>0$ for that polynomial bound, and multiply also by $e^{3(c+1-x_0)}$. Positivity and exactness through degree $2l-1$ cost at most $2^{2-2l}$ times the disk bound by a geometric Taylor tail. For $x<-5$ use $h>148$, $|K_k(\kappa\log h)|\le2^{64}h^4$; $32\cdot2^{64}\int_{148}^\infty h^6 e^{-2h}dh<10^{-84}$ suffices. On the mirrored left tail the factor $\exp(3(y-x_0)+4(2x_0-y)/3)$ is at most one; $10^{-80}$ suffices. No numerical extrapolation of a tail through a possible pole.

### 6.3 What the signed Gram matrices resolve

[computed] To fix the finite-section convention, use the **causal $64\times8$** matrix $T_{ij}=S_{1+i-j}$ for $0\le j\le i$, zero otherwise ($i=0,\ldots,63$, $j=0,\ldots,7$), without extra $\sqrt{k}$ weights. Thus $(T^*T)_{ij}$ is the complex signed correlation, not the correlation of absolute values. The leading $8\times8$ determinant is $S_1^8$. No exact rank loss occurs even for the actual full series, since their $S_1$ balls exclude zero. For each ordered singular value $\sigma_l$, a rigorous full-row lower bound uses the leading $l\times l$ block $T_l$:

$$ |S_1|^l/\|T_l\|_F^{l-1}\le\sigma_l(T_l)\le\sigma_l(T)\le\|T\|_F.$$

The [spectral routine](../checks/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central_check.py#L590-L682) outputs all eight floors and the common upper endpoint per genuine series; e.g. for the twist the eighth exceeds $3.019\cdot10^{-33}$ and $2.203\cdot10^{-40}$ at scales 3,4 respectively, with upper bounds $3.000\cdot10^{24},1.895\cdot10^{35}$. These are real enclosures but not precise spectra. For the window, split and full patch we instead isolate every eigenvalue of the midpoint Hermitian Gram by validated complex ball arithmetic, check positivity, ordering and trace, take square roots and add the input Frobenius radius by Weyl. Internal singular radii $<10^{-30}$; in this table allow $10^{-6}\max(1,|v|)$ for tabulation. Entries in decreasing order:

|scale|row|singular values|
|---:|---|---|
|3|window $a$|.9577691, .9214443, .7468411, .6463355, .5558262, .4578529, .3098562, .1844751|
|3|window $b$|5.705774, 5.224430, 3.739043, 2.608350, 1.465402, 1.036082, .7400288, .6453656|
|3|window twist / patch|2.434775, 1.466444, 1.002817, .7724674, .6308271, .5566717, .4387474, .3548913|
|3|split $a$|1.675640, 1.426320, .9446291, .9010076, .6933978, .5830315, .3569246, .1895463|
|3|split $b$|9.139552, 8.384685, 2.927250, 2.654975, 1.439299, 1.072567, .7288891, .6449776|
|3|split twist|2.434808, 1.466443, 1.002795, .7724449, .6308069, .5566700, .4387487, .3548911|
|3|full patch|2.513796, 1.590764, 1.005371, .8451811, .6295009, .5691897, .4352429, .3552182|
|4|window $a$|24.54812, 19.58312, 13.53508, 10.21683, 10.13852, 7.439037, 2.822399, .7526194|
|4|window $b$|160.8583, 142.5690, 104.1487, 65.20088, 37.45955, 21.28070, 10.43211, 2.926898|
|4|window twist / patch|64.61937, 51.85527, 39.70940, 28.73310, 18.79989, 9.574681, 3.165882, .7289696|
|4|split $a$|6532.999, 6490.969, 5197.852, 4525.791, 4185.443, 2346.701, 690.2544, 118.0783|
|4|split $b$|23854.70, 21994.22, 15653.12, 9346.537, 4726.189, 1846.214, 511.9830, 86.83192|
|4|split twist|64.62579, 51.85674, 39.70595, 28.72724, 18.79678, 9.575577, 3.167456, .7295626|
|4|full patch|4635293551, 624896059, 83402790, 12827515, 780599.1, 64149.28, 9478.958, 1903.463|

The dimensionless ratio $(\sigma_8/\sigma_1)_{\rm split\ twist}/(\sigma_8/\sigma_1)_{\rm full\ patch}$ lies in $(1.03149,1.03150)$ at 3 but $(27490.93,27490.94)$ at 4. **This is shape, not a scalar rescaling.** Even the smallest full-patch direction at 4 exceeds the largest split-twist direction. Quantitatively, if the actual full twist had $\sigma_8/\sigma_1\le 10^{-6}$ there, its polar-defect Toeplitz norm would be at least $(.72956-10^{-6}\cdot64.626)/(1+10^{-6})>.7294$ by Weyl. This is a falsifiable consequence, not a measured polar defect.

A genuinely unconditional lower-dimensional comparison is also possible. For the leading $2\times2$ triangle the relative floor is $4/(\sqrt{4+u^2}+u)^2$, $u=|S_2/S_1|$. The **full** intervals give:

|scale|$a$|$b$|$a\omega$|patch|
|---:|---|---|---|---|
|3|.6738–.8554|.4753–.4876|.5087–.5536|.53061–.53062|
|4|.8245–1|.2829–.2917|.3078–.3408|.32380–.32381|

Thus even the small signed block separates both *untwisted* embeddings from the patch beyond scalar norm. It does **not** separate the intended matched twist from the patch. Nor do arbitrary fixed sections give asymptotic coercivity.

## 7. Reproduction and limits

[computed] With the three authenticated input files `prime_traces.csv`, `a0.i32`, `a1.i32` in the same data directory, run from the repository root on the designated compute worker:

```sh
python -u attacks/checks/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central_check.py "$PACKET" --selftest
```

Python 3.12.3, python-flint 0.9.0, cypari2 with PARI 2.17.2, SymPy 1.14.0. The fresh, no-checkpoint `--selftest` took **749.91 s**, peak 242364 KiB, exit **0**, 22 negative controls rejected. Its standard output (SHA-256 `7ffdc8390d37ce34b0d0f4c0ff722752953ee04aec146bc400857b4bd9b16f12` in that environment) includes 512 `S` lines, 384 `split S` lines and 14 high-accuracy `SVD` rows. The optional restart mode checks the hashes of three earlier stage outputs before use; a separate restart integration also passed. Neither mode imports delivery scripts. Earlier development runs caught unsupported character exponentiation, the need to bound skipped cells from the correct index, and an interval square-root problem in a preliminary Frobenius upper bound; the final version uses character products, an explicit skipped range and outward endpoints with finiteness checks. A slow preliminary general-purpose Bessel pass was stopped and replaced by the proved large-argument expansion. No such intermediate output is used as a certificate.

The group table, inertia and minima are finite exact checks. The saddle controls, local germs, input mutations and spectra check specific instances, **not** the asymptotic theorems. The external mathematical inputs are the standard Hecke continuation, zero count and functional equation, Artin formalism, the tetrahedral theorem cited in §4, prime number theorem in a fixed progression, and the Booker boundary expansion (A. R. Booker, *Poles of Artin L-functions and the strong Artin conjecture*, Annals 158, (9), (17)–(22); local derivation cited in §2). No claim of an independent proof of those inputs or of a new literature priority check. The all-weights decoy and the fixed-point family sieve are proposed paper results for separate audit.

### List B — obtained

* Signed linear power barrier in the precise class of §3, and the genuine alternative (1)–(3). In particular both improved lower bounds for an actual binary pole with $\beta>9/10$, and for any $\beta\ge1/2$ if the specified transport fails. No requirement that the original pole be simple.
* Entire-factor semigroup, all minimal denominators, joint vanishing constraint and separation-sensitive upper bound (8). Arbitrary local unsigned amplification is compatible with the entire-factor identities.
* Unconditional nonvanishing and four raw jets for $Q_4$; two corrected cubic jets through order three. Finite signed spectra, the unconditional rank and two-row shape comparisons, and the quantitative split-versus-patch contrast.

### List A — open

For a possible polar set confined to $1/10\le\Re s\le9/10$, the sieve does not exclude coherent transport at every relevant prime. Neither a universal subunit exponent nor a sufficient unsigned upper bound is obtained. The genuine matched full high-coefficient spectrum, the polar corrections to the cubic split, an accurate degree-six value and $Q_s'(1/2)$ remain unresolved. No Artin, Dedekind or other universal closure follows. **Gate C 0/6.**

Digest convention: verifier literal. For either Markdown file zero only the two 64-hex digest fields on the `report` and `inbox` lines before hashing the LF UTF-8 bytes. The handback supplies all three literal SHA-256 digests.

```yaml
completion_record:
  proved: "For a binary doublet pole of real part beta > 9/10, on each end and every nu > 0 the limsups of R^(1-2beta+nu) M and X^(1-beta+nu) J are infinite; signed linear threshold model, enhanced denominator cone and ordinary 41959 central order zero."
  open_assumptions: "Critical-line transport, separation-free raw bounds, true matched full high spectrum, cubic polar corrections, degree-six value and degree-ten spin derivative remain open."
  refuted: "A power improvement from the normalized common-signal and divisor-projection identities alone; a uniform raw residue bound from companion orders and local growth alone; exact rank loss in the tested causal sections."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — a fixed-point twist sieve beats the linear threshold for rightmost-strip poles and exposes the simultaneous-zero condition left at the center."
  audit_needed: "Independently check reciprocal-angle transport, the degree-ten fixed-point sieve, signed saddle recursion, enhanced cone and the distinction between full and reflected spectra."
  next_attack: "Exclude nonprincipal twist transport at one prime for a critical-line pole by using the joint G and VH vanishing multiplicities."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md 6d4974ddbbfbaa0fb7829ad21014fc7ebc89880cad957500f5d9b514435257fe"
    verifier: "attacks/checks/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central_check.py 1e762b190001c6d60ca50a0c86e13dc9b1c4eb35dc8a27eb52159da789705435"
    inbox: "wiki/inbox/20261212-174154_astra63-w20_r3-moving-angle-lt-brauer-41959_9959.md 0a5c2e060d2d8512c6ca53e1b9bb784ab86708722aa82b42558d71813ee7f6a4"
```
