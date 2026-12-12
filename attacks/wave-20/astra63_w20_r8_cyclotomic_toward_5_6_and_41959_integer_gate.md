# Squarefree transport, integer zero spectra and the 41959 stacked test

Wave 20 · Round 8 · 12 December 2026 · **Gate C 0/6**. [Active corrections](ACTIVE_ERRATA.md) · [Round 7](astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate.md) · [Turn 2 audit](opus55_w20_big5_turn2_hostile_audit.md) · [standalone verifier](../checks/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate_check.py).

The one-sided escape threshold passes $5/6$. The 41959 integer test has a different outcome. Three branches survive **all** retained equalities with integer multiplicities, and one more translated Poisson measurement rejects the exhibited spectra. The two genuine stacks have **three** small modes at lengths seven and eight. Even their normalized numerator scores can be separated at these lengths. Independent mathematical review is requested before downstream use.

## List B · LOAD-BEARING PROVED

### 1. Exact transport through squarefree denominators [PROVED-FULL, paper proof]

#### 1.1 Range and statement

Use the genuine even binary icosahedral doublet over $\mathbb Q$ of [Round 4 §2](astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral.md#L14-L115), allowing a fixed Dirichlet twist. Use primitive notation, conductor $N$, shift $e\in\{0,1\}$, root number $W$, $\epsilon=(-1)^eW$, raw Artin function $L$ and dual $L^\vee$. Let $\rho=\beta+i\tau$ be a pole of order $j$ and $c=[L]_{\rho,-j}\ne0$. Brackets take the indicated Laurent coefficient. For any pole $\lambda$ put

$$X_\lambda=1+|\Im\lambda|,\qquad J_\lambda=\sum_{k\ge1}\max(4,\log X_\lambda)^{k-1}|[L]_{\lambda,-k}|,\qquad M_\pm(R)=\sum_{R\le\pm\Im\lambda<2R}J_\lambda^2.$$

Count each location once. Define

$$a_*=3-\tfrac{12}{5}\exp(-.2609/8),\qquad \beta_*=(9-a_*)/10\in(.83229925282,.83229925283).$$

For **$\beta_*<\beta<1$**, on **each end separately**, for **every $\nu>0$**,

$$\boxed{\limsup_{R\to\infty}R^{1-2\beta+\nu}M_\pm(R)=\infty,\qquad
\limsup_{\pm\Im\lambda\to\infty}X_\lambda^{1-\beta+\nu}J_\lambda=\infty.}\tag{1}$$

The decimal interval only locates the open endpoint. The arithmetic proof uses ordinary primes with a single large predecessor factor, followed by **squarefree products of trace-zero primes with no predecessor condition**. There is no shifted-prime independence assumption. Even the more conservative published table worked out separately below gives $\beta>.83241$.

#### 1.2 Analytic input and sparsity

Write $d=1-\beta$. Suppose either positive-end conclusion fails. Then $M_+(R)\ll R^{2\beta-1-\eta}$ for some $\eta>0$, using the Brauer count $O(R\log R)$ in the pointwise case. The [fixed-angle bracket proof](astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral.md#L105-L115) only needs this saving here. To spell out the scope, reflection bounds the right-half $J$ by $O(X^{1-2\Re\lambda})$ times its partner's on the same end, by Cauchy applied to the gamma multiplier at radius $2/\max(4,\log X)$. Thus $\sum X^{\Re\lambda}J_\lambda\ll R^{\beta+1/2-\eta/2}\sqrt{\log R}$ on the positive block. At fixed positive rational angle and even kernel order $m\ge4$, the analytic kernel on radius $1/\max(4,\log X)$ costs $O(R^{m-1+\Re\lambda}e^{-\delta R})J_\lambda$ per residue. The opposite end converges absolutely. With $v_0=2\sin(\delta/2)$ the normalized boundary integral after multiplication by $v_0^{m-1/2}$ is $O(v_0^{-\beta+\eta/3})$, decreasing $\eta$ if necessary. The leading Booker inverse Mellin term has bracket

$$\alpha^{1/2-s}L_\alpha-\epsilon(N\alpha)^{s-1/2}L^\vee_{-1/(N\alpha)}$$

times $(2\pi)^{-s}\Gamma(s+m-1/2)$ and a nonzero constant. Here $L_\alpha$ has phase $e^{-2\pi i n\alpha}$. The lower terms are $O(v_0^{-\lambda_0})$ for arbitrarily small $\lambda_0>0$ as in the cited computation. Mellin inversion gives regularity at the seed. This argument takes each angle separately. For positive coprime $u,v$ with $(uv,N)=1$, substitute $\alpha=u/v$, multiply by $(uv)^{s-1/2}$ **inside** the germ. This gives the identity

$$A_v(u):=[v^{2s-1}L_{u/v}]_{\rho,-j}
=[\epsilon N^{s-1/2}u^{2s-1}L^\vee_{-v/(Nu)}]_{\rho,-j}
=:B_u^{v\bmod N}(v).\tag{2}$$

$B_u^t(z)$ uses the numerator equal to $z\bmod u$ and $t\bmod N$. This keeps all higher-pole cross terms. For the negative end use the conjugate representation at $\bar\rho$.

We recall why the support count in [Round 4 §2.2](astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral.md#L39-L60) works at this larger $d$. At ordinary moving primes $q$ we need $B_q^t$ and charts of $A_{\ell q}$ with argument fixed modulo a helper prime $\ell$ from a finite list, varying on the units modulo $q$. CRT separates the fixed additive phase. Split off parts supported on the fixed modulus and expand the unit phase in fixed characters. The local sums converge normally for $\Re s>0$ by divisor bounds. Multiples of $q$ are constant in the moving argument. Each nonprincipal frequency requires a fixed-point zero of a degree-ten entire Hecke denominator for a fixed base twist followed by a primitive character mod $q$ (up to inversion). This uses the [spin inductions](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L168-L245). The inducing character cannot become trivial since its induction has no linear constituent. Conductor $Dq^{10}$ has fixed $D$ for each base, and the gamma types form a finite set.

Over $q\in[c_0X,X]$ the nonprincipal count is $\ll X^{\max(1/2+3d,10d)+o(1)}$. In detail, split the entire denominator by the smoothed functional equation at $\sqrt D q^5$ with Mellin weight $e^{z^2}/z$. The weights have bounded dyadic variation and rapid decay, the first is $1+O_L(t^L)$ at zero. Multiply by a reciprocal polynomial through $X^\lambda$ with $\lambda$ arbitrarily small and fixed. The sharp first part through $X^{5-\lambda}$ becomes one plus blocks at lengths $X^t$, $\lambda\le t\le5$, coefficients $\ll n^{-\beta+o(1)}$. Power by $k=\lceil3/(2t)\rceil$, $3/2\le kt\le5$, then the multiplicative large sieve above threshold $(\log X)^{-2}$ costs $X^{\max(2-(1-2d)kt,2dkt)+o(1)}$ possible bad characters. In the transition and dual sum use maximal partial sums and the trivial reciprocal bound $X^{\lambda d+o(1)}$. The reflected second moment at length $L_0\le X^{5+\lambda}$ costs $X^{10-20\beta+2\lambda d+o(1)}(X^2+L_0)L_0^{2\beta-1}$, at most $X^{10d+2\lambda+o(1)}$. The first transition has the same upper exponent. Rapid decay handles the truncations after fixing $\lambda$. Off these exceptions the product is $1+o(1)$. No six-factor nonvanishing or independence of zeros is required even when $d>1/6$.

#### 1.3 Ordinary prime input and exact endpoint

Let $H(X,t)=\sum_{\sqrt X<r\le t}\pi(X;r,1)\log r$ over primes. $H(X,X)=(1/2+o(1))X$ by the standard shifted-prime log sum (Konyagin–Pomerance–Shparlinski, *On the Distribution of Pseudopowers*, arXiv 0712.1080, (7) and discussion at (12)). Use the **integrated** estimate from Baker–Harman, *Shifted primes without large prime factors*, Acta Arith. 83 (1998), p. 356, §7 (7.2)–(7.3), up to $.6$. For the rest use the Fouvry envelope $8/(3-u)$ for $.6<u\le5/7$ as recorded in the proof of Lemma 6 of Konyagin–Pomerance–Shparlinski. For fixed $2/3<a<a_*$ this gives

$$\limsup_{X\to\infty}H(X,X^a)/X\le .2391+8\log\frac{2.4}{3-a}<.5.\tag{3}$$

The first input is the paper's published integral bound, including its numerical integration, not a recomputation of the underlying sieve regions. The log budget through $.677$ alone is already explicit in Baker–Harman (7.1)–(7.4). For clarity on extending the integral, at each fixed $u$ on the latter range sum over $X^u/2<r\le X^u$ and normalize the weighted sum by $\log X/(X\log2)$. In (10) of the pseudopowers paper the exceptional moduli contribute $o(1)$ by the trivial progression bound, and $\sum\log r/(r-1)=\log2+o(1)$ there. Brun–Titchmarsh gives a uniform majorant away from 1. Integrate in $u$ by reverse Fatou. Interior primes are counted for length $\log2/\log X$, with negligible endpoint blocks. This justifies the integral without a uniform exceptional-set constant.

A second check using only that Lemma 6 table replaces $.2391$ by

$$ .01005+.107405+\frac{14}{13}\log\frac{472}{420}
-\int_{.56}^{4/7}\log\frac{4(1-u)}{3u}\,du.$$

The $.107405$ includes the step at $.533$. The total through $.6759$ is below $.49999$ and through $.67591$ above $.50001$. [Endpoint arithmetic](../checks/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate_check.py#L259-L412) is outward rounded. In either argument at most one divisor prime can exceed $\sqrt X$ in a predecessor and its log is at most $\log X$. The strict deficit therefore supplies $\gg X/\log X$ primes $q$ with $P^+(q-1)>X^a$, even after discarding $q<c_0X$ for a sufficiently small fixed $c_0>0$. A mere infinitude statement would not suffice.

#### 1.4 The finite alphabet and its actual range

Choose $a<a_*$ above $2/3$ so $10d-1<a$, then $x<1$ close to 1 and $\theta$ with

$$\max(0,10d-1,3d-1/2)<\theta<x-1+a,\qquad 3(1-a)<2x-1.\tag{4}$$

Here is the part of [Round 7 §§2.3–2.4](astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate.md#L55-L80) used in this proof. We give the details because its old subsequent restriction $4d<b$ would lose the improvement.

* At $X=2^i$ use lower scale $Y=2^{\lfloor xi\rfloor}$. Color rational primes independently red or blue, passing the color of the unique large factor $r$ of $q-1$ to $q$. Both colors have $\gg X/\log X$ members for all large $i$ for some coloring. Only entries sharing $r$ can covary, with $O(X^{1-a}+1)$ neighbors each, so Chebyshev gives summable failure probabilities. Keep a most frequent unit class $w\bmod N$ in each color and block.
* For each upper class $w$ and required $t$ choose a helper $\ell\equiv t/w\bmod N$ so that **both** lower lists contain $\gg Y/\log Y$ primes in **every** unit class mod $\ell$. For lower densities at least $\delta$ take a finite family of $J$ helper primes in that progression with $\sum1/(\ell-1)>2\log(4/\delta)$. If every choice fails at threshold $\delta/(4J)$, assign each a failed list and residue. One list receives half the reciprocal sum or more. Removing its assigned cells costs at most a quarter of its lower bound, but by CRT and the prime number theorem for the fixed product the remaining density is at most $\prod(1-1/(\ell-1))+o(1)<\delta/4+o(1)$. Choose before rank and sparsity deletions. Only finitely many families are needed.
* Keep each $B_q^t$ and all charts of the selected $A_{\ell q}$. By (2) a chart sampled at a lower prime $p$ in the indicated class equals $B_p^t(\ell q)$. In reverse, $B_q^t(\ell' p)$ equals the relevant chart of $A_{\ell' p}(q)$ for the lower list's own multiplier $\ell'$ for $t$. These samples are common across the upper list.
* Remove rows with more than $X^\theta$ frequencies including the principal one. This costs a power saving by (4). For each required lower sample, including both colors, let $M_q=\sum_{\chi\ne1}|\operatorname{avg}_n\chi(n)|^4$. Products of two samples have bounded multiplicity since we use primes or primes times one fixed multiplier. Thus $\sum_{q\asymp X} M_q\ll X^{2-2x+o(1)}$ by the large sieve on the squared sum. Require $M_q\le X^{1-2x+\epsilon_0}$, with $\epsilon_0$ smaller than the strict margins. Filter from the bottom up against already retained lower lists. Uniform power savings and the fixed subsample densities preserve the lower bounds with a fixed fractional loss at each block relative to its original list.
* Write $q-1=rD$. On every discrete-log fiber mod $D$ the relative error is at most $D^{3/4}M_q^{1/4}=o(1)$ by Fourier inversion. Each contains $\gg X^{x-1+a}/\log X>2X^\theta$ distinct log residues mod $r$ since the sample integers are distinct and smaller than $q$. Group a vanishing combination by $r$-frequency on each fiber. Prime Fourier minors are nonzero. Indeed the determinant divided by the Vandermonde is integral polynomial and at the roots reduces modulo $1-\zeta_r$ to $\prod_{i<j}(e_j-e_i)/(j-i)$ for increasing distinct exponents in $[0,r)$. This is nonzero modulo $r$. Invert over the $D$ fibers. Uniqueness holds even on a union of two supports.
* Interpolate each blue row against lower blue samples using its actual support. Interpolate red rows through lower blue samples too. Each coefficient is a linear combination of finitely many bottom coefficients with cyclotomic scalars from the intervening orders. Take coordinates in a basis of the bottom span over $\overline{\mathbb Q}$. The coordinates of bottom coefficients generate a fixed number field. For a high red row, $r$ is unramified there, divides neither $D$ nor any blue ancestor order (wrong color for the large factor, cofactor too small). Thus all automorphisms of $\zeta_r$ extend fixing the right sides in each coordinate and fixing $\zeta_D$, by total ramification versus unramifiedness. Conjugate the interpolation. Uniqueness on the union forces whole orbits. A nonzero $r$-frequency costs $r-1>X^\theta$, impossible. No complex Laurent coefficient was assumed algebraic.
* Switch now to lower **red** samples. Every remaining log fiber is hit, so every value is attained by a lower red row. Descend to finitely many bottom rows. This gives **one finite set $\mathcal C$** containing every $B_q^t(z)$ for every unit input and every $t$ at all sufficiently large retained red primes. Bottom indices can include every helper and chart. The red lists still have positive lower block density.

#### 1.5 New closing step by product means

Pass to a diagonal subsequence of blocks on which the retained red counts, normalized by $X/\log X$, converge in every residue class of every fixed modulus. These limits are consistent under refinement. Discarding finitely many primes changes none. By the prime number theorem in progressions each unit class mod $m$ has mass at most $1/\varphi(m)$.

Fix a positive-mass cell mod $m$. The primes $p\nmid mN$ for which **some** unit subclass mod $p$ inside this cell has zero mass satisfy $\sum_p1/p<\infty$. In fact for any finite selection remove one such missing subclass at each prime. CRT bounds the unchanged cell mass by $\varphi(m)^{-1}\prod_p(1-1/(p-1))$. A divergent reciprocal sum would force zero. This argument never multiplies marginal densities of the red primes.

Trace zero means a projective involution. These primes have Chebotarev density $15/60$, unchanged by a scalar twist, hence divergent reciprocal sum. Starting at $m=1$, choose a trace-zero prime outside the exceptional sets of **all** current positive cells and the finite bad list. Multiply $m$ by this prime and continue. By induction every unit cell at every finite stage has positive mass. In particular for **every squarefree subproduct** $v$ of the chosen primes every unit class mod $v$ contains arbitrarily large red $q$. Equation (2) gives $A_v(q)=B_q^{v\bmod N}(v)\in\mathcal C$. Hence the **entire** row $A_v$ takes values in $\mathcal C$, without sieving the twists at $v$.

For any such $v$ the mean is
$$\operatorname{avg}_{(u,v)=1} A_v(u)
=c\prod_{p\mid v}z_p,\qquad z_p=\frac{a_p p^\rho-\Delta_p-p^{2\rho-1}}{p-1},\tag{5}$$
with $\Delta_p$ the local determinant. Indeed the unit additive mean is $1$ on multiples of $p$ and $-1/(p-1)$ otherwise, multiplicative across squarefree $v$. With $X=p^{-s}$ the local quotient relative to $L$ is $(-1+p a_p X-p\Delta_p X^2)/(p-1)$ by the quadratic Euler recurrence. Multiply by $p^{2s-1}$ first. The remaining germ is holomorphic times $L$, so extraction at the leading order gives (5), even though individual additive twists could have higher poles.

All squarefree products of $z_p$, including 1, lie in the finite-dimensional rational span of $\mathcal C/c$. Let $W_0$ be the rational span **of the products themselves**. A basis uses only finitely many of our primes. For every later $p$, multiplication by $z_p$ carries that basis into $W_0$ by squarefreeness, so $z_pW_0\subset W_0$. The multiplier ring $\{z\in\mathbb C:zW_0\subset W_0\}$ is a number field. It lies in $W_0$ since $1\in W_0$, and a nonzero multiplier acts injectively and hence surjectively.

Since $a_p=0$, all later $p^{2\rho-1}$ belong to one fixed number field after adjoining the finitely many determinant roots. Apply the classical **six exponentials theorem** (two and three rationally independent inputs on the respective sides force a transcendental exponential) to $1,2\rho-1$ and the real logarithms of three distinct later primes. Unique factorization gives independence of the logarithms. All six exponentials are algebraic, so $2\rho-1=m/n$ is rational in lowest terms. At a later prime unramified in this one field, the normalized valuation of $p$ is one. Taking valuations of $(p^{m/n})^n=p^m$ forces $n=1$. This contradicts $0<2\beta-1<1$, proving (1). Merely knowing that individual powers are algebraic would miss the final valuation step.

### 2. Exact loss of rank on a two-prime grid [PROVED-FULL + EXACT-COMPUTED]

In log coordinates on $C_r\times C_s$ for distinct primes, first keep **one** nonzero $s$-frequency and all nonzero $r$-frequencies. Divide out the common modulation. The functions are exactly the zero-sum functions on $C_r$. With $h$ omitted $r$-cells the nullity is $(h-1)_+$. For **all faithful frequencies** the functions are exactly the matrices with every row and column sum zero, by Fourier inversion. Form the bipartite graph of missing grid entries on $r+s$ vertices, including isolated vertices. Negating the column equations gives the oriented incidence matrix. Thus the nullity is
$$\#\text{missing edges}-(r+s)+\#\text{components}.$$
Leaf elimination or a spanning forest proves the incidence rank. Full sampling is equivalent to a forest in this full faithful subspace. A cofactor can be held fixed, or ignored for columns constant on it.

[Exact check](../checks/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate_check.py#L292-L365) at $10169-1=8\cdot31\cdot41$, generator 3. Omit log cells 1 and 2 modulo 31, retaining 9,512 units. The 30 columns paired with frequency 1 modulo 41 have rank **29**. Their kernel is the difference of the two missing indicators times that modulation. Restoring one cell raises rank to 30. For the whole faithful space the missing graph is $K_{2,41}$ plus isolated vertices, so rank **$1200-40=1160$**. The verifier computes the small ranks modulo 10169 at a primitive root of order 1271 (a nonzero reduced minor gives a nonzero complex minor) and exhausts all 64 masks of the $2\times3$ analogue. The sampled inputs are selected units, without a primality assertion about the inputs.

### 3. The 41959 gate with integral multiplicities everywhere [EXACT-COMPUTED]

#### 3.1 What is enforced

Use $P=41959$ and $z=s-1/2$. In character notation let $G=4_s+6_s$, $H=6_s$, $U=G+a$, $V=G+b$, $Q_s=H+a+b$ for the two oriented doublets. In function notation $F$ and $V_6$ denote the completed ten and six. The virtual completion is $\sqrt P V_6^2/F$. The [six-census and escape result](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L9-L65) gives a simple center for the six, no further real zeros, and no zeros at $|\Re z|\ge.06$ through height 4. The real-pole branch requires a quartet with $x=|\Re z|>.08$, $0<y=|\Im z|<2$. [Round 7 §3](astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate.md#L110-L178) bounds $g=\operatorname{ord}_0F$ to $1,3,5,7$.

Keep the **actual** six-divisor. For $G,U,V,Q_s$ require nonnegative integer measures with both reflections, correct central parity, and pointwise $u+v+h=q_s+2g$ at every location. A quartet has mass $4m$, an axis pair $2m$, with integer $m$. Retain the following observations exactly, including the signs.

* For $G$, 39 spline sums of $h_j(z)=\Re[(\sinh(z/4)/(z/4))^8\cosh(jz/2)]$, $0\le j\le38$, and ten sums of $K_{c,t}(z)=\frac12\Re(w/(w^2-z^2)+\bar w/(\bar w^2-z^2))$, $w=c+it$, $c=5/2$, $t=0,2,4,6,8,10,12,16,20,25$. Also keep $22<\sum K_{1.5,0}<33$.
* For the other three constructed factors retain all 25 shorter spline sums through $j=24$ and all ten translated Poisson sums. Equivalently use the signed differences $A_0=U-G,B_0=V-G$ and the pointwise relation with $H$. They are divisor differences. No holomorphy of the doublets is assumed.

[Data reconstruction](../checks/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate_check.py#L21-L217) uses the [Round 7 explicit formulas](astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate.md#L114-L139), including the authenticated 42 half bins through $e^{21}$ for the ten and 2,484 corrections. The shorter sums stop at support 14. The 86-million class file alone does not supply the 39 moments. For degree $D$ and conductor $P^{2f}$ the Poisson total at $c>1/2$ is

$$ f\log P+\tfrac D2\Re\left(\psi((c+3/2+it)/2)-\log\pi\right)
-\sum_{p^k\le M} b(p^k)\log p\,\cos(t\log(p^k))/(p^k)^{c+1/2}$$

with error at most $D\int_M^\infty(\log v)v^{-c-1/2}dv$ for $M=2,000,000$. This follows from the paired logarithmic derivative. Use $(D,f)=(10,3),(2,1),(2,1)$ for $G,A_0,B_0$ respectively. At $P$ the untwisted invariant traces for $G,H,a,b$ are $(4,2,0,0)(-1)^k$.

#### 3.2 Three complete witnesses for the finite system

Here are **all** positive-height $G$ orbits below 2. Each displayed coordinate is within $10^{-6}$ of the certified solution. Each entry $(x,y)$ denotes all four unit atoms $\pm x\pm iy$, and $iy$ denotes the two unit atoms $\pm iy$. The real pair is exact.

|$g$|extra real pair|quartets|imaginary pairs|
|---:|---|---|---|
|1|$\pm.04$|$(.121936,.335966)$, $(.070298,.672166)$, $(.190474,.985541)$, $(.211690,1.238507)$, $(.190364,1.479586)$|$1.722812i,1.774535i,1.905646i$|
|3|none|$(.115957,.336255)$, $(.053345,.672915)$, $(.185372,.986403)$, $(.206685,1.238545)$, $(.185736,1.478269)$|$1.714382i,1.769879i,1.918687i$|
|5|none|$(.265930,.422834)$, $(.343902,.754255)$, $(.413271,1.038603)$, $(.450366,1.305378)$, $(.463587,1.572870)$, $(.468023,1.849494)$|none|

The two smaller branches leave an **empty** $G$ window $.45\le y\le.66$ and have no atom from $.66$ up to $.672$. Their next payment is a whole quartet **inside** $x<.08$, followed by three more quartets with $x>.08$. The $g=5$ solution pays six off-axis quartets below 2. These are feasible continuations, not a census of all solutions. All remaining atoms, including those far above 2, have integer multiplicities in the [complete seed arrays](../checks/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate_check.py#L555-L1247). The ten has $K_{1.5,0}$ sum in $(26.27149,26.27151)$ in each case.

Take $A_0,B_0$ with central charge $+1$ each. Their respective positive ordinates through 2 are
$$ (.142160,.736217,1.080961,1.459477,1.546009,1.785371),\qquad
(.243936,.894885,1.162721,1.493981,1.921572),$$
all unit axis pairs. Set
$$\mu_U=\mu_G+A_0,\qquad\mu_V=\mu_G+B_0,\qquad\mu_{Q_s}=\mu_H+A_0+B_0.$$
This pays $(u,v,h,q_s)=(g+1,g+1,1,3)$ centrally. Alternatively replace the central $+1$ in **either one** of the differences by $-1$ and a unit pair at $\pm 10^{-16}i$, then solve again. Both variants are interval checked. They pay $(g-1,g+1,1,1)$ or its swap, achieving the minimum $u+v=2g$. All five measures remain nonnegative integers. At every required quartet $h=0$ and the two twelves both pay one per point. The group identities hold even at coincidences. The separate signed measures are auxiliary variables only.

#### 3.3 Why these really are integer solutions

The search allowed two imaginary pairs to meet and become a quartet by varying their common ordinate and **signed squared separation**. Spacing later trial ordinates by the archimedean count made the Poisson residuals tractable. No optimizer status enters the proof.

[Interval existence certificate](../checks/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate_check.py#L1249-L1382). Read the seed decimals as rational coordinates. Freeze centers, specified real pairs, any tiny replacement pair, and all orbits above 120. Move the $y$ coordinate of each other orbit, and its $x$ coordinate only off the axis. Let $S(u)$ be the full observation map at displacement $u$, $o$ its prescribed true totals, $J=S'(0)$ and $B=J^\top(JJ^\top)^{-1}$. The interval inverse exists, so $JB=I$ exactly. For $\delta=o-S(0)$ the program chooses outward radii $r_i=2|(B\delta)_i|_{\rm upper}+10^{-13}$ rounded up. It permits a further $10^{-60}$ uncertainty in **every** observation.

Let $R(u)=S(u)-S(0)-Ju$. On $|u_i|\le r_i$, for each holomorphic column $C(z)$ before real parts, the contribution to $|(BR)_i|$ from mass $k$ is at most
$$\frac{k}{2}(r_x^2+r_y^2)\left(\sup|\Re (BC''(z))_i|+\sup|\Im(BC''(z))_i|\right).$$
Use $r_x=0$ on the axis. This follows by Taylor's integral remainder on the straight segment, with $|\Delta z|^2\le r_x^2+r_y^2$. The code encloses the whole box, multiplying by $B$ before taking absolute values. In every run $\max r_i<3\cdot10^{-7}$ and $\max_i |(BR)_i|/r_i<4\cdot10^{-6}$. Coordinates stay inside their assigned orbit types. Thus $u\mapsto B(\delta-R(u))$ maps the closed box into itself. Brouwer gives a fixed point. Multiplication by $J$ gives $S(u)=o$. This proves existence for the actual totals throughout their enclosures. The weights never move.

|measure|positive-height orbit seeds|moving coordinates|largest radius below|remainder ratio below|
|---|---:|---:|---:|---:|
|$G$, $g=1$|170|165|$2.53\cdot10^{-7}$|$1.17\cdot10^{-6}$|
|$G$, $g=3$|170|165|$2.51\cdot10^{-7}$|$1.16\cdot10^{-6}$|
|$G$, $g=5$|156|164|$2.54\cdot10^{-7}$|$1.00\cdot10^{-6}$|
|$A_0$ either charge|91|73|$1.25\cdot10^{-7}$|$2.89\cdot10^{-6}$|
|$B_0$ either charge|93|73|$2.40\cdot10^{-7}$|$3.58\cdot10^{-6}$|

Even infinite cardinality and the leading zero count do not suffice to reject the construction. Above $Y=10^{100}$, for $G,A_0,B_0$ separately, insert in each unit interval $[m,m+1)$ as many distinct simple positive ordinates (and their negatives) as the increment of
$$\left\lfloor \frac t\pi\left[f\log P+\frac D2\left(\log\frac{t}{2\pi}-1\right)\right]\right\rfloor.$$
This is positive and at most $100\log m$ there. Spline columns on the axis cost at most $(4/m)^8$, the indicated Poisson columns at most $100/m^2$. Total perturbations are below $10^{-60}$, so re-solve by the same certificate. The resulting large-$T$ counts have the usual main terms with bounded offsets for the three constructed measures. The very large finite high clusters are still artificial. Uniform local zero-count constraints and the full analytic functions are outside this relaxation.

#### 3.4 One genuinely missing observation

[Additional measurement](../checks/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate_check.py#L502-L517) at **$c=1.5,t=9$**. The actual $G$ total lies in $(33.9418,33.9420)$ including the tail $10(\log M+1)/M$. The three solution boxes give respectively $34.001927,34.001731,34.085234$ within $2\cdot10^{-6}$. Hence every exhibited box misses this new datum by **more than .0597**. This excludes these boxes, not all nearby or alternative spectra satisfying the enlarged system. It also explains why the old upper and lower budget at $t=0$ was ineffective.

### 4. The genuine stacked near-kernel [PROVED-FULL + EXACT-COMPUTED]

#### 4.1 Sublinear count, with a growing lower bound

Use the [undivided system (IV)](astra63_breakthrough_blueprint_v1_review.md#L186-L216). Now $z$ is a disk variable, $s=2+3z/(1-z)$, $w=(1-z)^{10}$. For target $a$ the denominator pair is $(G,VH)$ and the numerator pair $(U,Q_sG)$ in function notation. Swap $U,V$ for $b$. Write $T$ for the vertical stack of length-$n$ lower triangular convolution sections of $wD_i$, and $Y$ for the undivided jets of $w(\gamma P_i-D_i B_{\rm bulk})$, where $\gamma=\Gamma((s+1)/2)^2$. The two formal identities at $s=2$ give $Tb_{<n}=Y$ for the **split** cusp jets of $\gamma L-B_{\rm bulk}$. With $\sigma_i$ the singular values, $u_i$ left singular vectors and $\Pi$ the right projector for $\sigma_i\le n^{-1/3}$, the normalized (IV) score equals

$$E_n=\frac1n\sum_{\sigma_i\le n^{-1/3}}|\langle Y,u_i\rangle/\sigma_i|^2
=\frac1n\|\Pi b_{<n}\|^2.$$

For **either genuine stack** the count $k_n=\operatorname{rank}\Pi$ satisfies, for every $\varepsilon>0$,

$$\boxed{n^{31/33-\varepsilon}\ll_\varepsilon k_n\ll n/\log n.}\tag{6}$$

Indeed the two uncompleted entire Hecke products have degrees 10 and 18. Standard fixed-conductor convexity on $\Re s\ge1/2$ gives $O_\delta((1+|s|)^{9/2+\delta})$ for either (absolute convergence to the right of 2). This follows also by interpolating the functional equation and Stirling from $-\eta$ to $1+\eta$. Thus $(1-z)^{9/2+\delta}D_i$ are bounded analytic using the disk branch. The stack norm is bounded, and $\prod_i\sigma_i\ge|D_1(2)|^n>0$ by the first triangular block. Taking logs gives the upper bound.

For the lower bound use coefficient vectors in the span of the cyclic Fourier modes $|j|\le K<n/2$ on $n$ letters. Impose zero in the last six coordinates at a cost of at most six dimensions. For the associated polynomial $p$, ordinary sixth differencing now agrees with cyclic differencing, with no tail beyond degree $n-1$. Therefore
$$\|(1-z)^6p\|_{H^2}\le(2\pi K/n)^6\|p\|_{H^2}.$$
Hölder on the circle gives this estimate with 6 replaced by $\lambda=11/2-\delta$. Factoring each bounded multiplier above yields $\|Tp\|\le C_\delta(2\pi K/n)^\lambda\|p\|$. Take $K=\lfloor c_\delta n^{1-1/(3\lambda)}\rfloor$ with small enough constant. The min-max principle gives at least $2K+1-6$ small directions. Let $\delta$ be sufficiently small for the stated exponent. This explains why bounded mode count cannot persist even for entirely regular denominators. The damping is part of the theorem.

#### 4.2 Tail-certified counts **and** normalized (IV) scores

Use $M=86,000,000$ on **prime powers**. The [authenticated shards](../checks/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate_check.py#L218-L248) contain 4,998,469 good primes after assembly and an exact prime sieve check. [Arb jets](../checks/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate_check.py#L1383-L1474) include the ramified terms separately. For $m=p^k$ the log coefficients are power traces times $1/(km^2)$ times the coefficients of $\exp(-3\log(m)z/(1-z))$. Good doublet power traces satisfy the determinant-one recurrence, the six trace is $t^5-4t^3+3t$, and the ten adds $t^3-2t$. The second denominator adds the six and the opposite doublet to the ten. Damping is common, never fitted separately.

Below, $(U_*,L_*)$ are outward bounds on the **largest small** and **smallest remaining** singular values respectively, valid simultaneously for both embeddings. The last columns are strict enclosures for the genuine $E_n$ including omitted terms.

|$n$|$k_n$, each|$U_*$|$L_*$|$E_n(a)$|$E_n(b)$|
|---:|---:|---:|---:|---|---|
|5|2|.101|2.409|$(.023,.030)$|$(.219,.300)$|
|6|2|.038|.740|$(.027,.037)$|$(.378,.532)$|
|7|3|.301|3.426|$(.009,.026)$|$(.363,.724)$|
|8|3|.188|.889|$(.00027,.024)$|$(.027,.561)$|

At $n=9$ the count is in $\{3,4\}$ by prepending one zero to the two witness subspaces at 8, since $.188<9^{-1/3}<.889$. The proved separation through 8 is finite. It makes no prediction that $E_n\to0$.

**Prime tail.** Put $t=\log M$. For $j=0$ take $p_0(u)=1$, otherwise
$$p_j(u)=\sum_{l=1}^j(-1)^{j+l}\binom{j-1}{l-1}(3u)^l/l!.$$
For $j\le7$ all coefficients $b_i$ of $p_j(t+v)$ in $v$ are positive, as are those of $2p_j-p'_j$ after the same shift. Thus the absolute Euler jet is controlled by $p_j(\log m)/m^2$, decreasing beyond $M$.

We use $\psi_{\rm Ch}(x)=\sum_{m\le x}\Lambda(m)\le1.107x$ there. To verify this elementary constant set $F(x)=\log\lfloor x\rfloor!-\sum_{k=2,3,5}\log\lfloor x/k\rfloor!+\log\lfloor x/30\rfloor!$. The coefficient of $\Lambda(m)$ is a nonnegative 30-periodic function of $\lfloor x/m\rfloor$ and equals 1 at 1 through 5, so $\psi_{\rm Ch}(x)\le F(x)+\psi_{\rm Ch}(x/6)$. Comparing log factorials with $v\log v-v$ costs at most $1+\log(v+1)$ each by integration. Iterate to below 1. The main coefficient is at most $\frac65(\sum_{k=2,3,5}\log k/k-\log(30)/30)$ and the error divided by $x$ is at most $5(1+\log(x+1))(1+\log x/\log6)/x$, decreasing in range. The actual good prime logs alone exceed $.99M$.

Since $1/k=\Lambda(m)/\log m$ on prime powers, partial summation using $1/\log m\le1/t$ bounds the absolute omitted **log** jet for degree 18 by
$$e_j=\frac{18}{Mt}\left(.117 b_0+1.107\sum_i i! b_i\right).$$
Use $.117=1.107-.99$ at the boundary. Positive series exponentiation gives an entrywise Toeplitz error majorant $E$ from $\exp(\sum e_j z^j)-1$. Each true section is $(I+R_i)T_i^0$ with $|R_i|\le E$ entrywise for the cutoff section $T_i^0$. The last coefficient at length 8 exceeds 2.77, so a single worst-case relative norm estimate would be insufficient.

**Subspaces.** [Interval check](../checks/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate_check.py#L1475-L1623). Floating singular vectors propose real matrices $V$ for low columns, and high columns divided by nominal singular values. Treat all proposed entries as exact floating rationals. Write $W=V^\top V$, $Z=\sum_i(T_i^0V)^\top T_i^0V$. For both use
$$\|(T-T^0)V\|\le e(V)=\left(\sum_i\|E|T_i^0 V|\|_F^2\right)^{1/2}.$$
The check uses leading minors on $W$ and every following positive-definiteness comparison. For low columns verify $W>I/1.000001$, $Z<c^2W$, giving $U=c+1.000001e(V)$. For high columns verify $Z>.999999I$, $Z>c^2W$, giving $L=c(1-1.000001e(V))$. Dimensions sum to $n$ and the bounds straddle the threshold with a strict gap. For the proposed low projector $P_0$, $\|\Pi-P_0\|\le U/L$ by projecting onto the true high space and using equal ranks.

**Numerators.** The exact right-space equality above permits using the absolutely convergent center jets to enclose the score, without assuming divisibility in the disk. For the target log apply $e_j/9$ and convolve the resulting positive exponential error with the absolute finite $\gamma L$ coefficients. The bulk is
$$ B_{\rm bulk}=4\int_0^\infty e^{(s+1)u}\sum_{m\ge1}m a_m K_0(2me^u)\,du.$$
Use $m\le48$ and 144 Legendre nodes over $[0,4]$, adding $10^{-14}$ per coefficient through index 7. For details, on $|z|=1/2$ we have $|s+1|\le6$ and coefficient cost at most 128. On the Bernstein ellipse of parameter $3/2$ over $[0,4]$, $|u|<4.5$, $\Re u\ge-1/6$, $|\Im u|\le5/6$ and $2\Re e^u>1$. The integral formula gives $|K_0(v)|\le e^{-\Re v}\sqrt{\pi/(2\Re v)}$. With $|a_m|\le m$ the coefficient integrand is bounded by $10^{18}$. Truncating the Chebyshev expansion at 287 and using positive quadrature weights costs at most $16\cdot10^{18}(3/2)^{-288}/(1-2/3)<10^{-20}$. On the real ray the two omitted tails are bounded by $1024\cdot49^2e^{-98}$ and $1024e^{24-2e^4}$, since the geometric sums of $m^2 e^{-2me^u}$ from their first terms cost less than a factor 2 and the remaining integrands decay at least exponentially with rate 1. Both are below $10^{-30}$.

For nominal cusp vector $b^0$ and coordinate errors $\delta$, compute $\|P_0 b^0\|$ by the true Gram inverse of the proposed columns. An error bound on the projected norm is $\|\delta\|+(U/L)\,\||b^0|+\delta\|$. At 8 improve the lower bound with a single vector $v$ in the proposed low space using
$$\|\Pi b\|\ge\frac{|\langle v,b^0\rangle|-|v|^\top\delta-\||b^0|+\delta\|\,\|Tv\|/L}{\|v\|}.$$
Use the same entrywise majorant on $Tv$. The proposals are signed combinations of the three smallest right vectors in decreasing singular order, first coordinate of each vector made positive. The weights are $(-.06,1,.43)$ and $(.55,-1,-.30)$. Their quality is certified by the displayed inequality.

### 5. Import checks and replay scope [EXACT-COMPUTED]

[Independent checks](../checks/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate_check.py#L413-L554) of the [Turn 2 audit](opus55_w20_big5_turn2_hostile_audit.md#L47-L65).

* **N01.** Recomputed at $n=16600$ for the cubic twist with the **twisted** conductor $P^7$ of its ten. The Jensen count is 1367, versus 1288 on substituting $P^6$ in that count. The selected-height upper expression is $1.18168424628048\ldots\,10^{-70}$. For the horizontal contribution use the outward number $1.1284253339\cdot10^{-70}$. The signed polar aggregate remains below $2.472000002\cdot10^{-61}$ at an existential $16600<T<16601$. This is one linear functional for a different twist. Two opposite contributions already show why such data alone furnish no absolute bound. The variables of §3 are orders of **untwisted** zeros, and (2) needs regularity at an exact seed for every angle. N01 supplies neither missing datum.
* **N17.** Enumerating all $120^2$ pairs of $\mathrm{SL}_2(\mathbb F_5)$ over $\mathbb Z[\varphi]$, $\varphi=(1+\sqrt5)/2$, gives maximum defects $(0,0,5)$ for $a,b,\psi^5a=6_s-4_s$. The defect is the maximum of $|t(g)t(h)-t(gh)-t(gh^{-1})|$. The two oriented characters exchange the order-five classes, order ten follows by the central sign. The test already separates the virtual character on the group. It adds no equality between analytic orders in the five-factor system, nor any sparsity statement for a fixed complex seed. The determinant-one conclusion requires the **maximum**. The standard $S_3$ character has RMS squared 2 and maximum 4. No test on a cubic scalar twist is treated as a determinant-one test.
* **N04.** The endpoint concerns $L^1$ polar mass with the stated logarithmic weights. The $M_\pm$ in (1) count squared $J$ at distinct locations. No transfer of that endpoint to the squared mass enters the proof.

Run `python -Bu CHECKER prime_traces.csv CLASS_SHARD_DIRECTORY moments10.txt --selftest` with NumPy, SciPy, python-flint and assertions enabled. The ordered inputs are the two-million prime table `beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b`, the concatenated class shards `65089972d4415a0eef5ae7e1d0ecd447caa13758170b3338e50bd6e21c327547` and the ten's fixed-point bins `aad78c63bd2404b647ba891bf9f954253256385b1bc055dd39dff32207c8ac2e`. The replay authenticates these inputs and reuses their earlier arithmetic provenance. It imports no project modules. The remote run with nice increment 10 and two-thread caps exited **0** with **69/69 negative controls rejected**. [Mutation suite](../checks/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate_check.py#L1733-L1866) covers the range and rank hypotheses, CRT and Euler signs, custody, conductors and maximum defect, the local order cone, missing or altered orbits, exchanged companions, Poisson reversal, modified jets and swapped bulk halves. These tests audit finite statements and arithmetic, not the published analytic inputs, six exponentials or the paper proof as a whole.

## List A · CONDITIONAL / PARTIAL / NUMERIC

**Threshold.** In the proof of (1), the same argument with a positive lower block proportion for every ordinary predecessor exponent $a<a_0$, $a_0>2/3$, reaches $\beta>(9-a_0)/10$. Reaching $.8$ this way requires exponents arbitrarily near 1. Stronger distribution in the remaining range, or a support estimate beating $10d$, is missing. The proof uses exact reciprocity and does not give a quantitative bound for approximate transport.

**Real-pole gate.** Open. The constructed spectra solve the retained system, including all reflections and integer occupancies. They are not asserted to be divisors of Artin functions. A search for $g=7$ approached the strip edge and did not produce a certificate. No branch is excluded by that search. A proof of exclusion must handle additional reflected orbits, empty tiles, the possible central payments and the high remainder after adding stronger tests. The new $(1.5,9)$ sample separates only the displayed boxes.

**Longer sections.** [Numerical sweep](../checks/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate_check.py#L1624-L1732) at prime-power cutoffs 2, 20 and 86 million, lengths up to 256, both orientations and damping exponents 6 and 10. Below are results at 86 million and exponent 10. Angles are the largest paired right-space principal angles of the two separate blocks in degrees. Counts are stacked. Scores through 32 use the two separately formed undivided numerators, followed by a right-space check.

|length|$k(a),k(b)$|angles $a,b$|$E(a),E(b)$ finite proxies|
|---:|---|---|---|
|8|3, 3|.71, 4.81|.001085, .150478|
|12|4, 4|2.56, 8.35|.009499, .163701|
|16|6, 5|4.11, 8.55|.011924, .142627|
|24|8, 8|11.41, 8.19|.000833, .040174|
|32|11, 10|22.59, 13.55|.001264, .002607|
|48|16, 14|13.73, 8.56|—|
|64|19, 19|37.63, 69.14|—|
|96|29, 27|27.11, 88.79|—|
|128|38, 36|38.77, 89.32|—|
|192|56, 54|53.45, 89.51|—|
|256|75, 72|75.40, 89.87|—|

At 256 the other cutoffs give $(75,72)$ and $(74,71)$. At exponent 6 and 86 million the counts drop to $(63,59)$. The length-32 $b$ score changes from $.000581$ to $.000372$ to $.002607$ across cutoffs. At 86 million the two routes to this score differ by about $1.3\cdot10^{-6}$. Near 256 the smallest singular values are at floating noise scale compared with the largest. No long-section tail certificate is inferred. Although (6) proves sublinear **count**, deciding (IV) requires uniform control of $E_n$ as $n\to\infty$ for the genuine, untruncated sections.

## HUNCHES & UNEXPLORED BRIDGES

**HUNCH.** Differences of translated Poisson kernels with a common leading $y^{-2}$ tail canceled may constrain the region around heights 7–11 more efficiently than an additional global budget. The observed failure at shift 9 and success at the old translations motivate this test. Whether the residual can move to a new integer spectrum is unknown.

## FAILED / REFUTED / NEGATIVE REGISTER

* **REFUTED in the finite model.** The proposed exclusion of all real branches by requiring integrality at every ordinate in the Round 7 coupled system fails. Sections 3.2–3.3 exhibit both a simple center with a noncentral pair and higher odd centers. This is an obstruction to that inference only.
* **BARRIER.** A product of medium factors need not provide full rank even on faithful columns. The exact loss is a missing-cell cycle dimension for the full two-factor faithful subspace, with the one-modulation loss computed separately in §2. No conclusion about all arithmetic prime samples follows.
* **ERRATUM, last digit only.** In the [N01 numerical line](opus55_w20_big5_turn2_hostile_audit.md#L61-L63), $3M_T/\pi$ for the stated bound evaluates to $1.128425333816155\ldots\,10^{-70}$. The printed strict upper rounding $1.1284253338\cdot10^{-70}$ is inward. Use $1.1284253339\cdot10^{-70}$. Neither the aggregate nor its logical scope changes.

## DO-NOT-REDO & KILL CRITERIA

* Do not repeat the Round 7 search with a finer fractional grid. The integer counterexamples already solve those equalities exactly. **If** the extra measurements also admit a Brouwer box, **then** retire exclusion by that enlarged finite system and add a local zero-count constraint.
* Do not replace prime Fourier minors solely by product size. **If** a faithful two-coordinate sampling mask misses a cycle, **then** reject full faithful rank immediately.
* Do not use a fixed number of small singular vectors as an asymptotic test. **If** an estimate controls only their count, **then** it leaves the weighted sum in (IV) unproved.

**Gate C 0/6.** No universal anchor moved. To reproduce the two Markdown digests, replace the final 64 hex digits on **both** the `report` and `inbox` digest lines by zeros before hashing LF UTF-8 bytes. The verifier digest is literal. Literal digests for all three accompany handback.

```yaml
completion_record:
  proved: "Both one-sided escapes for (9-a*)/10 < beta < 1, a* = 3 - 2.4 exp(-.2609/8). Integral 41959 witnesses for g = 1, 3, 5 in the retained system. Both damped stacks have 2, 2, 3, 3 small modes and disjoint normalized IV scores at lengths 5 through 8."
  open_assumptions: "The real-pole gate, g = 7, and weighted IV limit remain open. Long sections lack Euler tail control."
  hunches: "Poisson differences canceling the common tail may constrain the remaining integer orbits near heights 7 through 11."
  refuted: "Integer occupancy alone cannot exclude real branches here. A missing cycle defeats full faithful rank. N01 needs upward rounding to 1.1284253339e-70."
  do_not_redo: "Retire finer fractional meshes. If new translations admit an integer box, add local zero-count constraints."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — squarefree means pass 5/6 and the integer spectra identify a missing measurement."
  audit_needed: "Review the prime integral, finite alphabet, multiplier field, interval existence and spectral tail proofs."
  next_attack: "Enforce K(1.5,9) and adjacent tail-canceling differences on all reflected integer branches."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate.md 44fdeb267f702acefdd35d869fb13ca4561712f74ac2e72f28923feb1aeba5f2"
    verifier: "attacks/checks/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate_check.py bdf6726ca5df645d8aa68d9392c031b071fc3da2edde27733f36ba6784e41979"
    inbox: "wiki/inbox/20261212-213500_astra63-w20_r8-cyclotomic-41959-intgate_e842.md 625374d6a3714b5a17d301b479ccf1dfc4fa4d33a97d35f514cab33fb9ade924"
```
