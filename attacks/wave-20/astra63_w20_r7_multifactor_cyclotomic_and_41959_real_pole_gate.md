# Exact transport via ordinary primes; the coupled real-pole test at 41959

**Wave 20 · Round 7 · 12 December 2026 · Gate C 0/6.** Starting point: [Round 6, `476be47`](astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre.md#L12-L99). [Active corrections](ACTIVE_ERRATA.md) · [architect §§3.2–3.3](astra63_breakthrough_blueprint_v1_review.md#L186-L230) · [standalone verifier](../checks/astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate_check.py). New paper proofs require independent review. The executable checks the constants, finite counterexample, interval certificates and numerical diagnostics; it does not prove the analytic or prime-distribution inputs.

## 1. List B — results

* **[derived] Both one-sided escapes hold for $\beta>3399/4000=0.84975$.** This passes $6/7$. No joint shifted-prime theorem for a nonabelian splitting condition is required. A fixed set of auxiliary denominators lets ordinary primes with a large factor transmit a **finite set of exact row values** to other primes. A second, much longer sampling step lets us use smaller factors there. The two prime sets need not intersect. A separate, conditional marginal-law calculation passes $5/6$.
* **[derived/refuted]** A large *product* of medium factors cannot replace a large prime in the prime-minor argument just from distinct residues, fourth moments, complete Galois orbits and good cofactor coverage. There is an exact missing-fiber counterexample. This is not a counterexample with the prescribed samples of rational primes at every modulus.
* **[derived/computed]** For the virtual quotient, the central multiplicity of the completed denominator is in $\{1,3,5,7\}$. A real pole requires at least seven denominator zeros counting the center, one extra real pair (possibly at zero) and one quartet in the escape box. **Seven is attainable in the constrained low region of the relaxation**, even with ten translated Poisson equalities and simultaneous companion constraints. We give both minimal real branches, two integer extensions through height $.66$, and precise fractional defects. These are not spectra of the actual functions. The real-pole gate remains open.
* **[certified + numerical]** At section length four with common damping exponent ten, each genuine block and each stack has exactly two small modes. The sine of the largest angle between right small-mode spaces is below $.010$ for one embedding and above $.041$ for the other, including all prime tails. Longer finite-horizon scores are diagnostics only.

## 2. List B — two different prime populations suffice

### 2.1 Statement and exact rows

For a genuine even binary icosahedral doublet over the rationals, allowing a fixed Dirichlet twist, let $\rho=\beta+i\tau$ be a pole of order $j$, $c=[L]_{\rho,-j}\ne0$, $d=1-\beta$. Put $X_\lambda=1+|\Im\lambda|$, $J_\lambda=\sum_{k\ge1}\max(4,\log X_\lambda)^{k-1}|[L]_{\lambda,-k}|$ for the raw function and $M_\pm(R)=\sum_{R\le\pm\Im\lambda<2R}J_\lambda^2$ once per pole location. For $0<d<601/4000$, on **each** end for **every** $\nu>0$,

$$\limsup_{R\to\infty}R^{1-2\beta+\nu}M_\pm(R)=\infty,\qquad \limsup_{\pm\Im\lambda\to\infty}X_\lambda^{1-\beta+\nu}J_\lambda=\infty.\tag{1}$$

More generally suppose on all sufficiently large blocks $[c_0 X,X]$, for a fixed $0<c_0<1$, we have $\gg X/\log X$ primes of each kind:

* auxiliaries $q$: $P^+(q-1)>X^a$, $a>2/3$, **no trace or congruence condition**;
* targets $p$: $P^+(p-1)>X^b$, $b>1/2$, $a_p\ne0$, where $a_p$ is the trace.

Then (1) holds if $4d<\min(a,b)$ and $10d-1<\min(a,b)$. All primes below are good and outside fixed finite lists. Choose $\max(0,10d-1)<\theta<\min(a,b)$ and $x<1$ sufficiently close to 1 that

$$x-1+a>\theta,\qquad 3(1-a)<2x-1,\qquad 4xd<2x-2+a.\tag{2}$$

In the unconditional case take $(a,b,\theta,x)=(.675,.601,.51,.999)$. All density constants may depend on fixed data.

Suppose a positive-end assertion fails. The [fixed-angle leading bracket](astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral.md#L105-L115) then gives, for **every** fixed coprime positive $u,v$ away from $N$ (the conductor),

$$A_v(u)=[v^{2s-1}L_{u/v}]_{\rho,-j}=[\epsilon N^{s-1/2}u^{2s-1}L^\vee_{-v/(Nu)}]_{\rho,-j}=B_u^{v\bmod N}(v).\tag{3}$$

Here $\epsilon=(-1)^e W$, the archimedean shift sign times root number, and subscript $r$ uses phase $\exp(-2\pi i n r)$. In $B_u^t(z)$ choose the numerator agreeing with $z$ modulo $u$ and $t$ modulo $N$. All factors are inside extraction: multiply the holomorphic leading bracket by $(uv)^{s-1/2}$ first. Neither an angle-uniform estimate nor a bound on twisted pole orders is used. For the other end conjugate the input and seed.

Use rows $B_q^t$ for every unit $t\pmod N$, $A_p$ at prime targets and **charts** of $A_{\ell q}$, fixing the argument modulo the fixed prime $\ell$ and varying it over units modulo $q$. All transform on the units at the moving prime. The [Round 4 support count](astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral.md#L39-L60) applies to every such row even without splitting: separate the fixed phase by CRT, split off parts supported on the fixed modulus, expand the remaining phase in its finitely many unit characters. The local sums are normally convergent in $\Re s>0$ by divisor bounds. For $A_{\ell q}$ the fixed phase is determined by the chart and $q\bmod\ell$; the moving one is scaled by $\bar\ell$, which changes coefficients but not frequency counts. Multiples of the moving prime are constant in the moving argument. Nonprincipal frequencies require a fixed-point zero of one of finitely many degree-ten twisted Hecke denominators; the primitive nonprincipal twists have conductor $Dq^{10}$. The cited Mellin split and large sieve bound their total by $X^{\max(1/2+3d,10d)+o(1)}$. Thus off a power-saving exceptional set every row has at most $X^\theta$ frequencies, principal included. This uses only the ten, **not** nonvanishing of the six for $d\ge1/6$.

The mean on $A_p$ is

$$u_p=c\,(a_p p^\rho-\Delta_p-p^{2\rho-1})/(p-1),$$

by the degree-two local recurrence with determinant $\Delta_p$. Thus $|u_p|\asymp p^{-d}$ on targets (finite trace alphabet). On $B_q^t$ the mean is $O(q^{-d}(1+\log q)^C)$, **also at trace zero**. Indeed average the moving phase to $-1/(q-1)$ plus $q/(q-1)$ on multiples. The fixed additive phase with argument $t\bar q$ modulo $N$ produces a fixed twist from a finite list. For multiples, the recurrence gives two such twists with arguments multiplied by $q,q^2$ and multipliers $a_q^\vee q^{-s},-\Delta_q^\vee q^{-2s}$. This proves the bound after Laurent extraction. The mean of a composite chart will not be needed.

### 2.2 Obtaining the populations without an independence assertion

Use S. V. Konyagin, C. Pomerance and I. E. Shparlinski, *On the Distribution of Pseudopowers*, §3, (6)–(9) and the proof of Lemma 6 (average Brun–Titchmarsh bounds of Baker–Harman, Fouvry and others). In their notation $H(X,t)=\sum_{X^{1/2}<r\le t}\pi(X;r,1)\log r$ over prime $r$, and $H(X,X)=(1/2+o(1))X$. For $u\in[.6,.675]$ we use

$$H(X,X^u)/X\le I(u)+o(1),\qquad I(u)=.01005+.005\,(21.535)+\frac{14}{13}\log\frac{472}{420}+8\log\frac{2.4}{3-u}.\tag{4}$$

For clarity this is an upper integral, **not** a numerical lower bound on the number of primes from an infinitude theorem. The cited monotone admissible constants use $1+150(t-.5)^2$ through $.51$; sum the ten right endpoints at step $.005$ through $.56$ (their constants sum to $21.535$); then integrate $14/(12-13t)$ to $.60$ and $8/(3-t)$ thereafter. Here is a uniformity detail. For each fixed $t$ take the sum over $X^t/2<r\le X^t$, multiply it by $\log X/(X\log 2)$ and call this $J_X(t)$. Its limsup is at most the admissible constant: each exceptional modulus costs $O(X^{1-t}\log X)$ before normalization and there are $O_A(X^t/\log^A X)$ of them; for the rest use $\sum (\log r)/(r-1)=\log 2+o(1)$ over this interval and send the admissibility slack to zero. Ordinary Brun–Titchmarsh and the prime number theorem bound $J_X$ uniformly on the compact range. Integrate from $.5$ to $u$ and apply reverse Fatou: each interior modulus is counted over length $\log 2/\log X$ and the two partial endpoint blocks cost $o(1)$ after normalization. This proves (4) without uniformity in the exceptional-set constants. No estimate for primes splitting in any extra extension is invoked.

[Outward arithmetic](../checks/astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate_check.py#L1110-L1202) gives $I(.675)<.4975$, $I(.601)<.2468$. A prime predecessor has at most one factor above $\sqrt X$, and its log is at most $\log X$. Consequently the two proportions before removing trace-zero primes are at least $.0025-o(1)$ and $.2532-o(1)$ respectively. Trace zero means precisely a projective involution, unchanged by scalar twist. Their fixed-field Chebotarev density is $15/60=1/4$. **Subtract** this cost only from the second proportion. Removing primes below $c_0X$ with, say, $c_0=10^{-4}$ still leaves both required positive proportions by the prime number theorem. Nothing here proves the suggested distribution of products of medium factors among completely split primes.

### 2.3 Ordinary primes as auxiliary rows: the CRT issue

Use block endpoints $X=2^i$ and smaller index $k=\lfloor xi\rfloor$, $Y=2^k$. Constant overlaps of blocks do not matter. Independently color rational primes red or blue; give an auxiliary prime the color of its unique factor $r>X^a$ in $q-1$. Fix a coloring giving both lists size $\gg X/\log X$ on every sufficiently large block: only pairs sharing $r$ can covary; each index has $O(X^{1-a}+1)$ neighbors. Chebyshev and summability over $i$ suffice. In each color and block choose a most frequent unit class $w$ modulo $N$. Keep that class. It need not recur in the next block.

For each upper class $w$ and required $t$, choose $\ell\equiv t/w\pmod N$ from a **fixed finite** family of primes so that *both* lower colored lists at $k$ have $\gg Y/\log Y$ primes in **every** unit class modulo $\ell$. This choice uses the lists **before** sparse/rank deletions. Here is the elementary reason it is possible. Let both lists have density at least $\delta$ relative to $Y/\log Y$. In each required progression take a finite family of $J$ primes with $\sum 1/(\ell-1)>2\log(4/\delta)$, by divergence in a fixed progression. If every choice fails, assign to each a failing list and one unit residue containing fewer than $\delta Y/(4J\log Y)$ members. One list receives at least half the reciprocal sum. Remove all its designated residues, costing at most a quarter of the lower bound. Yet by CRT and the prime number theorem for the **fixed product** the total remaining prime density is at most $\prod(1-1/(\ell-1))+o(1)<\delta/4+o(1)$. Contradiction. Power-saving deletions preserve every required subsample. Use one $\ell$ for each index-block, color and $t$, the same throughout its upper list.

At a prime $q$ of upper class $w$ keep $B_q^t$ and all charts of the selected $A_{\ell q}$ with $\ell q\equiv t\pmod N$. For each lower color and prime $p$ use the following **two** directions of (3):

* a chart of $A_{\ell q}$ sampled at $p$ of its specified class modulo $\ell$ equals $B_p^t(\ell q)$;
* $B_q^t$ sampled at $\ell' p$, where $\ell'$ is the **lower** list's selected multiplier for $t$, equals the appropriate chart of $A_{\ell' p}(q)$.

In particular the recursion is closed without knowing any splitting statistics conditional on large factors. The finitely many bottom indices may retain every multiplier and chart. Large moving primes exceed all multipliers, and the two scales are disjoint eventually. The multipliers must be chosen from the finite families **before** the sample-dependent rank tests.

### 2.4 Rank, exact descent, and why a finite set of values results

For a common lower sample write $R_q(\chi)=\operatorname{avg}_n\chi(n)$, $M_q=\sum_{\chi\ne1}|R_q(\chi)|^4$. The multiplicative large sieve gives $\sum_{q\asymp X}M_q\ll X^{2-2x+o(1)}$ by applying it to products of two sample integers. In each test these are primes or primes times **one fixed multiplier**, product multiplicity at most two. Thus except $O(X^{1-\epsilon+o(1)})$ indices, $M_q\le X^{1-2x+\epsilon}$ for each required sample. Choose $\epsilon>0$ smaller than the strict margins in (2). Filter inductively from a fixed sufficiently large start, at each step against the already retained lower lists, both colors. The finitely many choices, uniform lower densities and uniform sieve permit the same fixed fractional retention at every step. Use unfiltered lower lists for bottom samples.

Write $q-1=rD$, $D\le X^{1-a}$, $r$ prime. On every log fiber modulo $D$ the relative count is $1+o(1)$ by Fourier inversion: the relative error is at most $D^{3/4}M_q^{1/4}=o(1)$. Each fiber contains $\gg X^{x-1+a}/\log X>2X^\theta$ distinct residues modulo $r$ in log coordinates: the sample integers are distinct and smaller than $q$. For a linear combination of at most $2X^\theta$ characters vanishing on the sample, group by $r$-frequency. Each group coefficient on a fixed fiber is zero by the prime Fourier minor theorem. Indeed after division by the Vandermonde, the determinant at distinct $r$th roots and distinct exponents $e_j\in[0,r)$ is an integral polynomial reducing modulo $1-\zeta_r$ to $\prod_{i<j}(e_j-e_i)/(j-i)\ne0$ modulo $r$. Invert over the $D$ fibers. Thus every such column set has full rank, also for a **union of two supports**.

Under (3) reconstruct each blue row on its actual support against the lower blue list by solving an invertible minor. Its coefficients are combinations of finitely many bottom coefficients over the cyclotomic fields of the row orders involved. Reconstruct each red row through the lower **blue** list likewise. Take a basis of the complex bottom span over $\overline{\mathbb Q}$; the coordinates of the finitely many bottom coefficients generate a fixed number field. Work separately in each coordinate. For a sufficiently high red row, $r$ is unramified in this fixed field, does not divide $D$ and divides no blue ancestor order: a blue large factor has the wrong color, and its cofactor is too small. Thus every automorphism at $\zeta_r$ extends fixing the right sides and $\zeta_D$ (total ramification versus unramified). Conjugate the interpolation; uniqueness on the union forces the support to contain whole orbits. A nonzero $r$-frequency costs $r-1>X^\theta$ eventually. Hence red rows depend only on the log modulo $D$. No unknown complex coefficient has been assumed algebraic.

Now switch to the lower **red** samples, also tested above. Every $D$-fiber is hit; every value of either red row equals an actual lower red row value by (3). Iterate. There exists **one finite set $\mathcal C\subset\mathbb C$** containing every red row value, across all large blocks and all unit classes $t$. It consists of values of finitely many rows below the fixed descent threshold. This step uses attained values, not Cramer's rule or a condition number. In particular all red row Fourier norms are bounded absolutely in the scale.

### 2.5 Transfer to targets at a different scale, then compare means

At target scale $Y$, first take a common red sample at scale $Z\asymp Y^3$. For every unit class $t$ we have $B_q^t$ at those red primes. For $p\equiv t\pmod N$, $A_p(q)=B_q^t(p)\in\mathcal C$. The **second** moment now gives

$$\sum_{p\asymp Y}\sum_{\chi\ne1\bmod p}|\operatorname{avg}_{q\ {\rm red}}\chi(q)|^2\ll (Y^2+Z)\log Z/Z.$$

Outside $O(Y^{1-\epsilon+o(1)})$ primes the inner sum is $\le Y^{-1+\epsilon}$. Each missing unit residue contributes $1/(p-1)$ to this sum by Parseval. Hence on all but $O(Y^\epsilon)$ cells the row is known to take values in the **fixed** set $\mathcal C$. Here and below choose $\epsilon$ also with $\theta+\epsilon<1$.

Unknown cells cause no rank loss: a function supported on $H$ cells with Fourier support of size $S$ must vanish if $HS<p-1$ (bound the maximum by $\sqrt S$ times the RMS). Apply this to any union of two candidate supports, each of size $\le Y^\theta$. Reconstruct from hit cells and use the basis of the span of $\mathcal C$ over $\overline{\mathbb Q}$ and its fixed coordinate field. For $p-1=r'D'$, $r'>Y^b$, the identical conjugation argument fixes sampled values and excludes all $r'$-frequencies since $r'-1>Y^\theta$. All $D'$-fibers have $r'$ cells, so none can be missed. Thus these $A_p$ have bounded RMS and support $\le D'\ll Y^{1-b}$, **even for $b<2/3$**. In fact they too take only values in $\mathcal C$.

Return to $Y=2^{\lfloor xi\rfloor}$ and $X=2^i$, not the long scale. Select a most frequent class $t$ among retained targets at $Y$. Pair $A_p(q)-B_q^t(p)=0$ against $\overline{Y^d u_p}$ over these targets and all retained red $q$ at $X$. The test is bounded; the smaller principal contribution is $Y^{-d}\operatorname{avg}|Y^d u_p|^2\gg Y^{-d}$, the other $O(X^{-d}(1+\log X)^C)=o(Y^{-d})$. For a row with $S$ frequencies the nonprincipal average costs at most its RMS times $S^{1/4}$ times the fourth root of the sample fourth moment, by Hölder. The weighted version of the product sieve above still holds; in reverse its sum over $p$ is $X^{o(1)}$ because $Y<X$. Averaging over rows gives respective costs

$$Y^{-b/4+o(1)},\qquad X^{(2-a-2x)/4+o(1)}.$$

Both are $o(Y^{-d})$ by hypothesis and (2), a contradiction. The proof controls the **exact** obstruction, not small nonzero discrepancies. In particular neither the color descent nor the finite-value step follows from polynomially accurate reciprocity.

### 2.6 What a product does not do; conditional extension

Let $m=q-1$ be divisible by two different primes $r,s$ of sizes $X^{\gamma_1+o(1)}, X^{\gamma_2+o(1)}$ with $1/3<\gamma_i<1/2$ and $m\asymp X$. Even though $rs>X^{2/3}$, on log residues $z\bmod m$ omit just $z\equiv1\pmod r$. The polynomial

$$r^{-1}\sum_{j=0}^{r-1}\zeta_r^{j(z-1)}=1_{z\equiv1\pmod r}$$

vanishes on the entire sample. The $r$ columns have rank exactly $r-1$, by the full quotient Fourier matrix with one row removed. Both the support and its primitive part are whole Galois orbits or unions of orbits. The value is rational, and conjugating the coefficients and frequencies together never repairs the ambiguity. The nonprincipal fourth moment is $(r-1)^{-3}=o(X^{-1})$, and the log cofactor $m/(rs)$ has perfectly uniform coverage when coprime to $r$. A random size $L\asymp X^x/\log X$ subsample without replacement also has expected fourth moment $O(r^{-3}+m/L^2)$: the centered fourth moment of each bounded average is $O(L^{-2})$ by bounded-difference martingale tails for exposing the permutation (replacement changes the conditional expected sum by at most two). Since $3\gamma_1>1$, this meets the scale of the one-row test. If needed, simultaneous cofactor concentration follows from the same fourth-moment bound and (2) with $a$ replaced by the product exponent. This is an obstruction at sparsity $\theta>\gamma_1$, in particular near the suggested $5/6$ route. It applies unchanged with additional factors. Even requiring **each frequency to be faithful on the product** does not suffice. Omit cells 1 and 2 modulo $r$ and multiply the difference of their indicators by $\zeta_s^z$. Its support consists of the $r-1$ nontrivial $r$-frequencies paired with one fixed nontrivial $s$-frequency. Every order is $rs$; the sampled rank is $r-2$ by ordinary Vandermonde on the remaining $r$-cells after removing the common modulation. The moment is $(6r-16)/(r-2)^4$ by fourth-power orthogonality on $1+\zeta_r^j$ with $j=0$ deleted. Here the support is not yet Galois closed: each conjugate still vanishes on the sample, so one cannot deduce closure by uniqueness. **If** closure were already proved, a faithful frequency would cost $(r-1)(s-1)$; that last orbit calculation is correct.

[Exact example](../checks/astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate_check.py#L1139-L1202): $q=10169$, generator 3, $m=8\cdot31\cdot41$. For $r=31$ there are 9,840 distinct unit residues retained, 1,230 on each cofactor fiber, rank 30 and moment $1/27000$. With the two holes the 30 faithful columns have rank 29 on 9,512 distinct residues. This refutes a blanket composite-minor or fourth-moment rank argument. It does not show that the true prime samples miss a fiber, or construct global reciprocal prime rows. The preceding proof bypasses this question.

**Conditional corollary, not included in the unconditional bound.** Suppose for ordinary primes $p$ the proportion with $P^+(p-1)>(p-1)^t$ tends to $-\log t$ for each fixed $1/2<t<1$. This is the large-piece marginal of the 24 September 2026 preprint *The Poisson–Dirichlet law for prime predecessors*, Theorem 1.1 (PDF SHA-256 `4b54d35506a1928022ac21e6d270d30f6533423ddc5990975270a1e39a87bce7`); no independent verification of that manuscript is claimed. Indeed the limiting stick pieces have intensity $dt/t$: their product remainders before cutting are 1 and points of intensity $dv/v$ on $(0,1)$ by exponential spacings in negative logs. A cut from $v$ is uniform on $(0,v)$, giving density $1+\int_t^1 dv/v^2=1/t$. Above $1/2$ there is at most one piece. Take $a=b<e^{-1/4}$ sufficiently close to that endpoint and use a slightly larger $t<e^{-1/4}$ before passing to fixed blocks. Subtract $1/4$ for trace zero. This gives (1) for

$$\beta>1-(1+e^{-1/4})/10\simeq .82211992,$$

including $5/6$. Only the ordinary marginal is needed, not joint splitting or the complete limiting law. A weaker sufficient test for all $\beta>5/6$ is an ordinary upper log charge below $1/4$ through exponent $2/3$, together with the auxiliary population already proved.

## 3. List B — real-pole gate: a bound and exact surviving relaxations

### 3.1 Observations, central census and certified regions

Write $P=41959$, $z=s-1/2$, and use the [spin library](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L175-L245). Let $G=4_s+6_s$, $H=6_s$, $U=G+a$, $V=G+b$, $Q_s=H+a+b$ in character notation; $a,b$ now denote the two doublets. Let $F=P^{3z}\Gamma_{\mathbb R}(s+1)^{10}L(G,s)$ and $V_6=P^{2z}\Gamma_{\mathbb R}(s+1)^6L(H,s)$. These are real odd entire completions. The virtual completion is $\sqrt P V_6^2/F$; never divide by $V_6$ to claim entirety. Use [the numerator census and escape implication](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L9-L65): $V_6$ has a simple center and no other real zeros, no zeros at $|\Re z|\ge.06$ through height 4, and only four positive imaginary zeros through $.93$, at $.27981644,.40669760,.51884976,.87935736$ within $10^{-6}$. A real pole forces a pole quartet $x>.08$, $0<y<2$ in absolute coordinates. This uses the actual $F$ constraints; the quartet is not an unconditional assertion. [Round 6](astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre.md#L216-L264) already gives a pole below $.40$ without identifying it.

For a symmetric measure count full masses, e.g. one quartet contributes four times the value at $x+iy$ of a symmetric test. Use the 39 real tests

$$h_j(z)=\Re\left[(\sinh(z/4)/(z/4))^8\cosh(jz/2)\right],\qquad 0\le j\le38.$$

The [replay](../checks/astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate_check.py#L51-L157) uses the authenticated 42 half bins through $e^{21}$, including the six beyond the separate 86-million ledger, radii $4400k\,2^{-60}$ for recorded absolute trace mass $k$. It adds the 2,484 nonzero higher-power and ramified terms and evaluates each archimedean contribution by the [28-node analytic error bound](astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre.md#L222-L244), adding $10^{-14}$ per full moment. In general for spin degree $D$, conductor $P^{2f}$, the full sum is

$$2\left[(f\log P+\tfrac D2(\psi(3/4)-\log\pi))W(0)+D\int_0^\infty\frac{e^{-3u/2}(W(0)-W(u))}{1-e^{-2u}}du-\sum_{p^k}\frac{b(p^k)\log p}{p^{k/2}}W(k\log p)\right],$$

with $W$ the bilateral transform density for the complex test before taking real parts (eight convolved uniform boxes, shifted and averaged). The two extra signed differences below use $D=2,f=1$ by subtraction, not assumed entirety. Their tests stop at $j=24$ (support 14). Good power traces use $t_0=2,t_1=a_p,t_k=a_pt_{k-1}-t_{k-2}$, with the two values $x+y\varphi,x+y(1-\varphi)$ in the ledger's last columns, $\varphi=(1+\sqrt5)/2$. For $G$ use $t_k^3-2t_k+t_k^5-4t_k^3+3t_k$ or its equivalent integral class table. At $P$ the traces on invariants for $G,H,a,b$ are $(4,2,0,0)(-1)^k$. The ledger's ramified cubic-twist entry is **not** the untwisted trace.

Add ten equalities. For $w=5/2+it$, $t\in\{0,2,4,6,8,10,12,16,20,25\}$, the symmetrized Poisson column is

$$K_t(z)=\tfrac12\Re\left(\frac{w}{w^2-z^2}+\frac{\bar w}{\bar w^2-z^2}\right).$$

By the paired Hadamard product the sum is the real log derivative in shifted coordinates:

$$f\log P+\tfrac D2\Re(\psi(2+it/2)-\log\pi)-\sum_{p^k\le M}\frac{b(p^k)\log p}{p^{3k}}\cos(t\log(p^k))\quad\pm\quad\frac{D(\log M+1/2)}{2M^2}.$$

Indeed $s=3+it$, and the remainder integrates $D\log u/u^3$ from $M=2\cdot10^6$. For $F$ the ten totals to $10^{-8}$ are $(28.282539375,29.207600542,30.795709540,32.208285708,33.493492346,34.468546027,35.282202198,36.678562919,37.816437296,38.900909432)$. Both signs and every linear combination are enforced, not just upper costs.

**Central cap.** Put $K(z)=\Re(1.5/(2.25-z^2))$; $22<\sum_F K<33$ by the earlier Poisson bound. The [integer row CENTER](../checks/astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate_check.py#L519-L590) divided by $10^{13}$ gives $h=\sum c_j h_j$, $h(0)=-1.0000000000001$, $\sum_F h=-7.461333771089\pm10^{-11}$. On the **whole strip**, $h\le.01K$. Here are details so this is not a test on a discrete mesh:

* $\sum |c_j|\cosh(j/4)<31$. At $|y|\ge40$, $|h|\le62(4/|y|)^8$, $K\ge1/(1+y^2)$. By symmetry and the harmonic maximum principle only $x=.5$, $0\le y\le40$ remains.
* On $[0,10]$ the absolute second derivative of the difference is $<16000$ by $31\cdot21^2\cosh(1/8)^8+1$ from transform support. On $[10,40]$ Cauchy with radius $.2$ gives $50\cdot31e^{3.8}(4\cosh(.175)/9.8)^8+1<100$. Here 1 more than covers the rational term by its two simple fractions. Linear interpolation on meshes $1/6000,1/2500$ costs $B/(8D_{\rm mesh}^2)$, less than the respective checked node margins $.0001456,.00000935$.

For $g=\operatorname{ord}_0 F$, $\sum_Fh\le g h(0)+.33$. Thus $g<7.792$; odd parity leaves **1, 3, 5, 7**. If $g=1$ a real pole needs a nonzero real pair; if $g\ge3$ the central virtual pole has order $g-2$.

### 3.2 Remaining integer occupancies and companion coupling

The relaxation retains: reflection, nonnegative residual measures in the open strip for the five entire factors, the pointwise identity $u+v+h=q_s+2g$ in local order notation, the **actual** $H$ divisor, all 49 observations for $G$, the old two-sided $K$ budget for $G$, and all 25 shorter moments and ten translated Poisson sums for each of $U,V,Q_s$. Require integer central charges, the compulsory real and escaped atoms, and in the first four cases integer occupancies throughout the indicated lower open-height window and the **entire** escape box. Elsewhere allow real nonnegative weights. This explicitly states what is being minimized; the relaxation is not the entire analytic problem.

For each case charge $g$ at zero, the indicated unit real pair, **four unit atoms at the same reflected coordinates** $(x,y)$, and any indicated unit imaginary pair. The final column is the rigorous deficit $4-w_1$ of the **first residual** quartet from a single complete quartet, rounded within $10^{-6}$. $T$ is the start of allowed fractional $G$ mass. Rows 4–5 relax integrality in the escape box beyond the mandatory quartet.

|case|$g$|real pair $\pm r$|$(x,y)$|extra axis pair|$T$|minimum residual mass exceeds|first deficit|
|---:|---:|---:|---|---:|---:|---:|---:|
|0|3|none|$(.114554,.336722)$|none|.625|.01259|1.236303|
|1|1|.040|$(.120310,.337026)$|none|.625|.16813|1.710426|
|2|3|none|$(.113792,.338168)$|.637529|.660|.01400|2.952436|
|3|1|.040|$(.119078,.338566)$|.647720|.660|.01483|2.805906|
|4|5|none|$(.100000,.400000)$|none|.300|.06578|3.536190|
|5|7|none|$(.120000,1.700000)$|none|.200|.01281|3.618964|

[Exact node lists and linear solves](../checks/astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate_check.py#L149-L518). In each row let $C(z)$ be the 49-component test column, $o$ the true observation vector, $A$ the matrix whose columns are at the tabulated nodes (in thousandths). **The exact masses are**

$$w=A^{-1}\left(o-g C(0)-2\,1_{r>0} C(r)-4C(x+iy)-2\sum C(i y_{\rm extra})\right).\tag{5}$$

This specifies atoms and residuals without rounding a nearly singular system to define a purported witness. At 240 bits the interval inverses exist and all masses are strictly positive, maximum radius $<.000826$. In cases 0 and 1 the first residual location is $.08+.625i$; in 2 and 3 it is $.08+.660i$. All remaining nodes below 2 have $x=.08$ in those four cases, not inside $x>.08$. For example the ten Poisson right sides **after** charges in case 0 are $(25.50803285,27.49497766,30.00539019,31.79273060,33.24384446,34.30359448,35.16560376,36.61179035,37.77334252,38.87317921)$ within $10^{-8}$. The executable prints all such residuals and all component mass enclosures as midpoints and radii (floating displays only). All six total $K$ costs are in $(26.2714,26.2716)$. This does **not** enforce the exact $K$ equality at $c=1.5$; the ten new equalities are at $c=2.5$.

To enforce the other factors, let $\mu_G$ be the resulting measure, $\mu_H$ the actual six-divisor, and form **signed differences** $A_0,B_0$ from the observations of $U-G,V-G$. These symbols here mean differences of zero measures, not division of Dirichlet series at a zero. Their data are exactly the $D=2$ formulas above by linearity. Take the following two alternatives; each listed positive ordinate contributes an imaginary pair of mass one per sign:

|difference|center|positive ordinates below .66|
|---|---:|---|
|$A_0$ minimum-payment choice|−1|.099000, .101234|
|$A_0$ alternative|+1|.140000|
|$B_0$ either choice|+1|.245000|

Complete each by the [35-node inverse certificate](../checks/astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate_check.py#L855-L1108) analogous to (5), using its signed central mass. Every additional orbit is positive, total mass per orbit $>.020$, enclosure radius $<.0002$, height $\ge.66$, on the axis if below 2. Now set

$$\mu_U=\mu_G+A_0,\quad\mu_V=\mu_G+B_0,\qquad \mu_{Q_s}=\mu_H+A_0+B_0.$$

All are nonnegative, including at zero. Their prescribed sums hold exactly by the representation identities, at every included test, with the same orientation. The first choice pays $(u,v,h,q_s)=(g-1,g+1,1,1)$ centrally, the second $(g+1,g+1,1,3)$. The former attains $u+v=2g$; it is a witness, **not** a requirement that this particular factor have a pole. At the mandatory quartet and noncentral real pair the payment per point is $(1,1,0,0)$, by the six-census. The pointwise relation holds **everywhere**, including the fractional remainder. In cases 0–3 all five measures are integral on the required low strip and on the escape box. The earlier known $H$ zeros there are retained, not forced to match in $G$.

Thus the minimum number of $G$ atoms on the union of the real axis and the open escape box, counted with multiplicity and reflection, is **exactly seven** in this relaxation. The lower bound is the central odd zero, two real excess charges and the forced quartet; cases 0 and 1 attain it and require no more $G$ atoms through height $.62$. The witnesses disprove exclusion by these particular tests with the remaining masses relaxed. They do **not** exclude stronger Poisson systems, integer continuation, or the full Euler constraints. In particular the fractional masses at $.08$ are not legal integer poles. A dual search that simply refines the tile of the first quartet while keeping this residual cone cannot succeed.

## 4. List B — stacked undivided jets

### 4.1 A genuine short section, including the unseen tail

Use exactly the [repaired cusp and stacked system (IV)](astra63_breakthrough_blueprint_v1_review.md#L186-L216). Here $z$ is now a disk variable, $s=2+3z/(1-z)$ and $w=(1-z)^A$. For target $a$, denominators are $(G,VH)$, numerators $(U,Q_sG)$ in **function** notation with uncompleted factors; for $b$ swap $U,V$. Let $T_i$ be the lower triangular Toeplitz matrix of $wD_i$ and $T$ their vertical stack. Small means $\sigma\le n^{-1/3}$. We use the same damping on both blocks, no separate column normalization.

[Arb calculation](../checks/astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate_check.py#L593-L675), $A=10,n=4$. For each prime power $m=p^k$ the log jet is the invariant power trace times $1/(km^2)$ times the coefficients of $\exp(-t z/(1-z))$, $t=3\log m$. The first four are $1,-t,t^2/2-t,-t^3/6+t^2-t$. Use $H$ trace $t_k^5-4t_k^3+3t_k$, add the other doublet to $G+H$, and use $6(-1)^k$ for this second block at $P$. Exponentiate **after** adding $A\log(1-z)$.

Let $M=2000000$ and $f(m)=(1+t+t^2/2+t^3/6)/m^2$. Beyond $M$ this decreasing function majorizes the sum of absolute jet factors including $m^{-2}$. Apart from pure powers of $2,3,5,7$, only 48 classes modulo 210 are possible. A residue class costs $f(M)+\int_M^\infty f(u)du/210$. Each exceptional prime costs $2f(M)$ by geometric decrease ($f(2u)<f(u)/2$ there). The log-tail convolution norm for either block is at most

$$E=18\left(48\left[f(M)+\frac1{210}\int_M^\infty f(u)du\right]+8f(M)\right),\qquad e^E-1<.039.$$

Thus each true matrix is the finite one left-multiplied by $I+E_i$, $\|E_i\|<.039$; for the stack use the block diagonal. Every singular value is within multiplicative $[.961,1.039]$ of its finite counterpart. The next table gives lower endpoints for the two **finite** small singular values (add $10^{-9}$ for upper endpoints). The counts of two small singular values are for the **genuine** sections as well: leading principal minor signs certify inertia at the endpoints and at the threshold moved both ways by the tail.

|section|smaller|larger|
|---|---:|---:|
|$G$|.004421930|.257755096|
|$VH$|.004675389|.278136421|
|$UH$|.003471121|.180324688|
|stack $a$|.006500580|.383031673|
|stack $b$|.006642190|.367811504|

**Principal angles with tail.** For the first three rows respectively the finite high singular values are above $H_0=7,8,4$ and the low ones below $L=.259,.280,.182$. The [projector check](../checks/astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate_check.py#L813-L852) uses a floating proposal $R$ but certifies entrywise Gram error $<10^{-9}$, $\|M_0^*M_0R-R\Lambda\|_F<10^{-8}$ and $\|\Lambda\|<.1$ by interval arithmetic for the finite block $M_0$. Project onto its high subspace; dividing by the gap $H_0^2-.1$ and accounting for $\sigma_{\min}(R)$ shows the exact range projector of $R$ is within $10^{-8}$ of the finite low projector. Sylvester's positive-definiteness criterion on $xI\pm(P_1-P_2)$ brackets the two proposed projector distances in $(.0028,.0029)$ and $(.0490,.0491)$.

For the tail let $M=(I+E_i)M_0$, $r=.039$, $\eta=2r+r^2$. Take orthonormal true low right vectors $Z$ with squared values $\Lambda'$, $\|\Lambda'\|\le(1+r)^2L^2$. In finite high coordinates $X=R_H^*Z$,

$$\Sigma_H^2X-X\Lambda'=-\Sigma_H U_H^*((I+E_i)^*(I+E_i)-I)M_0 Z.$$

Divide by $\Sigma_H^2$ before taking norms, use $\|M_0 Z\|\le(1+r)L/(1-r)$, and solve for $\|X\|$. The additional projector distance is at most

$$\eta(1+r)LH_0/((1-r)(H_0^2-(1+r)^2L^2)).$$

For equal dimensions this norm equals the sine of the largest principal angle. Triangle bounds including both block errors give **$\sin\theta_{\max}<.010$ for $G,VH$**, and **$.041<\sin\theta_{\max}<.057$ for $G,UH$**. The second embedding is provably less aligned at this section. Neither stack has lost its small modes.

### 4.2 Finite longer sections and numerator projections — diagnostic only

[Full numerical sweep](../checks/astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate_check.py#L677-L810): horizons $200000,2000000$ on prime **powers** in log jets, both embeddings, $A=6,10$, $n=4,6,8,12,16,24,32$. For $n\le12$ also form the undivided right sides $Y_i=w(\Gamma((s+1)/2)^2 P_i-D_i B)$ with $B=4\int_0^\infty e^{(s+1)u}\sum m a_m K_0(2me^u)du$. Use 128 Legendre points on $[0,4]$ and $m\le32$ for this rapidly decreasing bulk, polygamma composition for log gamma and the common signed Euler chart. Only after computing $Y$ check against direct finite target jets; no $Y$ is obtained by inverting the stack. Report $n^{-1}\sum_{\sigma_i\le n^{-1/3}}|u_i^*Y/\sigma_i|^2$ with $u_i$ the left singular vectors. No raw Dirichlet-energy test is used.

Below: $A=10$, longer horizon. Counts are first block, second block, stack. Angles are **degrees**, largest among the paired directions, not a statement about unpaired dimensions. A dash means the numerator projection was not run.

|target|$n$|counts|smallest stacked $\sigma$|largest angle|IV divided by $n$|
|---|---:|---|---:|---:|---:|
|$a$|4|2,2,2|.00650058|.16238|.005451|
|$b$|4|2,2,2|.00664219|2.81164|.063882|
|$a$|6|3,3,2|.00068771|.33762|.031734|
|$b$|6|3,3,2|.00075361|5.90198|.451759|
|$a$|8|3,3,3|.00011938|.70940|.001086|
|$b$|8|3,3,3|.00012617|4.81166|.150515|
|$a$|12|5,5,4|$6.93\cdot10^{-6}$|2.55877|.009116|
|$b$|12|5,5,4|$7.44\cdot10^{-6}$|8.35101|.163080|
|$a$|16|6,6,6|$7.85\cdot10^{-7}$|4.11386|—|
|$b$|16|6,6,5|$8.31\cdot10^{-7}$|8.54597|—|
|$a$|24|9,9,8|$2.93\cdot10^{-8}$|11.41976|—|
|$b$|24|9,8,8|$3.05\cdot10^{-8}$|8.14777|—|
|$a$|32|11,11,11|$2.51\cdot10^{-9}$|22.61027|—|
|$b$|32|11,10,10|$2.54\cdot10^{-9}$|13.46891|—|

At $n=12$ the shorter horizon gives $.008995,.146106$ for the two normalized projections; changing **damping** to 6 at the longer horizon gives $.000999,.069389$. A common damping zero alone can produce strong alignment. Some smallest angles are near floating precision. These data neither certify the longer sections nor show an asymptotic rate. The certified conclusions of §4.1 concern denominators only.

## 5. Replay and List A

Run `python -Bu CHECKER prime_traces.csv moments10.txt --selftest` with NumPy, SciPy, python-flint and assertions enabled. [Inputs](../checks/astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate_check.py#L14-L23): the earlier two-million prime CSV (`beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b`) and the separate degree-ten fixed-point receipt (`aad78c63bd2404b647ba891bf9f954253256385b1bc055dd39dff32207c8ac2e`). This reuses authenticated data, not the code that produced them. The remote replay at nice level 10 with two-thread caps exited 0, **44 distinct negative controls rejected**. No local numerical computation or project modules are required. Earlier optimizer fits were exploratory; no LP status, least-squares residual or proposed spectrum is trusted by the interval proof.

**List A.** The $5/6$ conclusion is not claimed from the established prime estimates here. The complete split-prime multifactor sampling problem is not decided by the one-row obstruction. The proof of (1) does not give an approximate transport bound. Real and central pole exclusion is **open**: the first nonintegral residual at $.625$ or $.660$ is the next place to enforce discrete continuation, including additional quartets and the option of no atoms in each tile. No assertion of an actual zero at any proposed position, sublinear (IV), holomorphy, or universal anchor closure. **Gate C: 0/6.**

Digest convention: verifier literal. In each Markdown file replace the 64 hex digits on both the `report` and `inbox` digest lines by zeros before hashing LF UTF-8 bytes. The handback gives literal SHA-256 for all three files.

```yaml
completion_record:
  proved: "Both one-sided escapes for beta > 3399/4000 by ordinary-prime descent. At 41959 the ten has central order at most seven; the coupled relaxation admits both minimal real branches. The two genuine length-four stacks each have two small modes."
  open_assumptions: "The 5/6 extension needs stronger ordinary-prime input. Fractional residuals do not settle the real-pole gate; longer sections and sublinear (IV) remain open."
  refuted: "Automatic full rank from a product of medium factors, even on faithful columns; exclusion of all real branches by the specified finite coupled relaxation."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — finite row values remove the joint splitting hypothesis and pass 6/7; the coupled witnesses identify the remaining integer constraints."
  audit_needed: "Check the integrated prime bounds, CRT charts, two-color and long-scale transfer, joint moment inverses and multiplicative spectral-tail estimate."
  next_attack: "Enforce integer continuation past height 0.66 on the coupled five-factor cone, including no-atom branches and all additional reflected orbits."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate.md 11d02a5d090a1c21029cab66f07ef4af81081024818d7c50e6e02df146d8c9ba"
    verifier: "attacks/checks/astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate_check.py 8c1085873b321ad723c8bbd39827e6b34086222438056237da16774d45701106"
    inbox: "wiki/inbox/20261212-211302_astra63-w20_r7-multifactor-41959-realpole_d929.md 8940954677766860237ef4a5b2630f3f0405ab771f47d906cdf55445f1806c66"
```
