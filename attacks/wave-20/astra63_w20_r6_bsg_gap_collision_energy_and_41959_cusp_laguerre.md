# Exact reciprocity below 13/15, critical cusp energy and a low virtual pole at 41959

**Wave 20 · Round 6 · 12 December 2026 · Gate C 0/6 · research leverage HIGH.** [Round 5, `716421e`](astra63_w20_r5_twist_below_13_15_and_grid_diagonal_41959.md) · [architect's countertests](astra63_breakthrough_blueprint_v1_review.md#L155-L184) · [corrected split and earlier pole bound, `a515b6f`](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md) · [standalone verifier](../checks/astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre_check.py). These are new paper arguments for independent review. The executable certifies finite statements, not the infinite descent or sieve theorems.

## 1. List B — results and limits

* **[derived] Strict gain, not a numerical claim of practical size.** There is an absolute $\Delta>0$ (one deliberately conservative choice is $e^{-896}/60$) for which both one-sided escapes of Round 4 hold for **$\beta>13/15-\Delta$**, including equality at the old endpoint. The decisive distinction is between *exact* and *very accurate* reciprocal identities. A Galois conjugate can certify rank without certifying any useful condition number at the original embedding. A recursion through primes of a second color then forces closure under whole cyclotomic orbits. No algebraicity of a pole, Laurent coefficient or period is assumed. Under a stronger shifted-prime input §2.6 reaches $5/6$; that input is **not proved** here.
* **[derived] The answer to the GAP test depends on the question.** Large energy survives on every cyclic group; even the proposed bounded-rank extraction is false. A progression bump survives all power-precision tests on the nearby rectangles, with the full multiplicative large sieve. But **no exact reciprocal countermodel** retaining that sieve, the sparse sizes and both principal asymptotics exists on the filtered exact orders in the new range. This does not prove a power saving for the *entire* joint-zero set.
* **[derived/computed] The repaired critical energy cannot certify genuineness.** Thin cubing passes the finiteness test iff the original passes, in either embedding. Conditional on a pass the exact stretched-exponential upper-limit rate is computed in §4.2. At window 15 the two genuine energies straddle the Adams value; the thin squared change is about $1.075\cdot10^{-22}$. Thick cubing and balanced sign changes are quite different from thin cubing. This uses the actual coefficient recurrence through 86 million, not just prime terms.
* **[derived/computed] The virtual $6_s-4_s$ has a pole below height $0.56$** with the degree-ten prime input restricted to $e^{18}$ inside the ledger. **Below $0.40$** after adding six separately authenticated bins up to $e^{21}$. Both use the earlier numerator census. The new step charges an entire mandatory quartet before tightening the exterior region. Neither conclusion specifies a nonreal pole or excludes the real-pole alternative.

## 2. List B — exact sparse transport cannot hide on divisor-filtered orders

### 2.1 Statements and inherited analytic input

Use the [Round 4 hypotheses and rows](astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral.md#L14-L115): an irreducible even binary icosahedral doublet over the rationals with any fixed Dirichlet twist, a pole $\rho=\beta+i\tau$, depth $j$, $c=[L]_{\rho,-j}\ne0$, $d=1-\beta>0$. With $X_\lambda=1+|\Im\lambda|$, $J_\lambda=\sum_{k\ge1}\max(4,\log X_\lambda)^{k-1}|[L]_{\lambda,-k}|$ and $M_\pm(R)=\sum_{R\le\pm\Im\lambda<2R}J_\lambda^2$ (once per pole location), the conclusion is, on **each** end for every $\nu>0$,

$$\limsup_{R\to\infty} R^{1-2\beta+\nu} M_\pm(R)=\infty,\qquad \limsup_{\pm\Im\lambda\to\infty} X_\lambda^{1-\beta+\nu}J_\lambda=\infty.\tag{1}$$

Choose split primes as in Round 4: over the cyclotomic field of fixed modulus $N_0$ containing the conductor and twist data one need only add the binary field, degree at most 120. Thus their relative density among $q\equiv1\pmod{N_0}$ is at least $1/120$. All density comparisons below are asymptotic for **fixed** fields and parameters. Constants need not be uniform in the starting scale.

Failure on the positive end gives, for every distinct pair of such primes,

$$ A_q(p)=B_p(q),\qquad B_q(p)=A_p(q).\tag{2}$$

Here $A_q(a)=[q^{2s-1}L_{a/q}]_{\rho,-j}$, $B_q(a)=[(-1)^e W N^{s-1/2}q^{2s-1}L^\vee_{-b/(Nq)}]_{\rho,-j}$, $N$ the conductor, $e$ the common gamma shift, $W$ the root number, $b\equiv a\pmod q$, $b\equiv1\pmod N$, with phase $\exp(-2\pi i n\alpha)$ at subscript $\alpha$. The [fixed-angle Mellin argument](astra63_w20_r5_twist_below_13_15_and_grid_diagonal_41959.md#L12-L32) uses the factor $(pq)^{s-1/2}$ **before** taking the coefficient. Only exact equalities, not an estimate uniform in the angles, are needed. Conjugate for the other end.

The row means are $u_q=(2q^\rho-1-q^{2\rho-1})c/(q-1)$ and $v_q\ll q^{-d}(1+\log q)^D$. In particular $|u_q|\asymp q^{-d}$. By the [fixed-point denominator counts](astra63_w20_r5_twist_below_13_15_and_grid_diagonal_41959.md#L27-L47) the combined Fourier support, including the principal, has size $\le X^\theta$ off a power-saving fraction in $(X,2X]$ whenever $\theta>\max(0,10d-1)$ in our range. A contributing nonprincipal pole requires a zero of the ten $G$; for $d<1/6$, off negligible exceptions, the six $H$ does not vanish and the twelve $V$ must vanish to order at least $g+j\ge2j$. This notation is local to §§2–3. The new argument uses the size estimate, **not** independence of these events.

For any **common** sample of $Y^{1-o(1)}$ primes at $Y\asymp X^x$, $x<1$, put $r_q(\chi)=\operatorname{avg}_p\chi(p)$ and $M_q=\sum_{\chi\ne1}|r_q(\chi)|^4$. The multiplicative large sieve on products of two sample primes gives

$$\sum_{q\asymp X}M_q\ll X^{2-2x+o(1)},\tag{3}$$

also for common bounded weights. In reverse the bound is $X^{o(1)}$. Only distinct prime samples are used; the product multiplicity is at most two. Through §2.5 we may even replace residues by completely multiplicative labels as in [Round 5 (4)](astra63_w20_r5_twist_below_13_15_and_grid_diagonal_41959.md#L62-L80), provided the orders really are $q-1$. Label evaluations are roots of unity. No compatibility with integer addition is needed for that result.

### 2.2 A sufficient shifted-prime lemma, including splitting

Write $X=2^i$, choose an absolute sufficiently small **fixed** $a>0$, and set $g=a^{7/8}$, $l=1/3-g$, $h=1/3+g$. A positive fraction in every sufficiently large block can be required to split, and to satisfy

$$ m=q-1,\qquad m_{\rm small}=\prod_{r\le X^a}r^{v_r(m)}\le X^{g/4},\qquad m\text{ has no divisor in }[X^l,X^h].\tag{4}$$

Here $r$ ranges over primes. We give a proof so that neither an independence assumption about the splitting nor a claimed uniform version of a shifted-prime theorem is needed. It proves enough density, **not** the sharp Ford exponent.

Work among primes $q\equiv1\pmod{N_0}$ in the block. The expectation of $\log m_{\rm small}$ is $O(a\log X)+O_{N_0}(1)+o(\log X)$ with absolute leading constant. For first powers outside $N_0$ use Brun–Titchmarsh for $N_0r$ and $\sum_{r\le Z}(\log r)/r\ll\log Z$; apply the same estimate with the lcm for powers through $X^{1/4}$ (fixed primes of $N_0$ cost a bounded sum). Above that cut use the trivial progression count $O(X^{3/4}+1)$ for each of $O(X^a\log X)$ powers. Thus the excluded fraction is $O(a/g)+o(1)$. Repetitions $r^2\mid m$ with $r>X^a$ cost $o(1)$ by the integer count. Put $Z=X^{1/100}$, $L=\log(1/a)$ and $\omega_*(n)=\#\{X^a<r\le Z:r\mid n\}$. The classical Bombieri–Vinogradov theorem for $N_0r,N_0rs$ gives mean $\log((1/100)/a)+o(1)$ and variance $\le L+O(1)+o(1)$ for $\omega_*(m)$: the first and distinct second factorial moments use $1/(r-1)$ and $1/((r-1)(s-1))$, respectively. Product moduli have multiplicity at most two and are far below the level of distribution. Discard $\omega_*(m)>1.05L$ at cost $O(1/L)+o(1)$.

If a divisor in (4) exists, remove its small part to find $m=uv$ with $u$ free of primes $\le X^a$, and $X^{1/3-5g/4}\le u\le X^{1/3+g}$. On the retained integers the weight $2^{-\omega_*(u)-\omega_*(v)}$ is at least $2^{-1.05L}$. The following two estimates hold uniformly for dyadic $u\asymp U$ meeting this range:

$$\sum_{u\asymp U,\,P^-(u)>X^a}2^{-\omega_*(u)}\ll \frac{U\sqrt a}{a\log X},\qquad
\sum_{v:\,uv+1\,\text{prime in the progression and block}}2^{-\omega_*(v)}\ll \frac{X\sqrt a}{u\varphi(N_0)\log X}.$$

Indeed randomly forbid residue zero with probability $1/2$ at each star prime. For the first sum also forbid zero through $X^a$. For the second, $N_0\mid v$ since $(u,N_0)=1$; on writing $v=N_0w$ forbid the root of $uN_0w+1$ through $Z$ when it exists. This is distinct from zero. The usual upper sieve gives interval length times $O(\prod_{r\le Z}(1-\nu_r/r))$ for the selected $\nu_r\le2$ classes. The averaged extra factor is at most $\prod_* (1-1/(2r))\ll\sqrt a$ by Mertens; the prime sieve loses at most $(N_0/\varphi(N_0))(u/\varphi(u))$, with $u/\varphi(u)=1+o(1)$ on the rough $u$. These constants are absolute once $X$ is sufficiently large for the fixed parameters.

For detail on the upper sieve, put $f(r)=\nu_r/r$, omit zero factors and use squarefree weights supported below $D=X^{.06}$. Squaring $\sum_{d\mid\text{hit product}}\lambda_d$ with $\lambda_1=1$ majorizes avoidance. The main quadratic form $\sum\lambda_d\lambda_e f([d,e])$ diagonalizes to $\sum_j y_j^2/b(j)$, $y_j=\sum_{j\mid d}\lambda_d f(d)$, $b(r)=f(r)/(1-f(r))$, all weights extended multiplicatively on squarefree integers. Choose $y_j=\mu(j)b(j)/\sum_{k<D}b(k)$. Inversion gives $|\lambda_d|\le\prod_{r\mid d}(1-f(r))^{-1}=X^{o(1)}$, and residue-count errors cost $D^2 X^{o(1)}$. The truncated $b$-sum retains a fixed fraction of the Euler product: the product-distribution mean of $\log j$ is $\sum f(r)\log r\le(.02+o(1))\log X$. Both interval lengths exceed $X^{.29}$ eventually. This proves the two estimates including the case of random selections.

Summing over $O(g\log X)$ intervals and undoing the weight costs a fraction $O(g\,2^{1.05 L})=O(a^{7/8-1.05\log2})$. All three losses tend to zero as $a\downarrow0$ **after** the large-$X$ limit. Take their sum below $1/240$ and subtract from the split density. Fix this $a$ henceforth. This proof only uses the classical prime theorems just specified and fixed-field Chebotarev. It supplies an absolute existence constant, not a useful numerical cutoff for the first eligible block.

**An explicit, intentionally small choice.** Take $a=e^{-1024}$, $g=e^{-896}$, and in the filter proof change $Z$ to $X^{1/400}$ and the $1.05L$ cutoff to $1.14L$. Instead of Chebyshev use the 128th falling factorial moment. Its limsup is at most $1024^{128}$ by the same Bombieri–Vinogradov calculation (moduli $\le N_0X^{.32}$, multiplicity at most $128!$). The discarded fraction is at most $\prod_{j=0}^{127}1024/(1167-j)+o(1)<.00017$ eventually: use $\log(1+u)\ge u/(1+u)$, summing $(143-j)/1167$. The small-part loss has limsup at most $100a/g$ by the preceding progression estimate. To track the remaining constants, the truncation in the upper sieve costs at most 2, the star product at most $40\sqrt a$ and the Mertens products through $X^a,Z$ at most $1/(a\log X),400/\log X$, respectively, for sufficiently large $X$. Allowing for interval endpoints and the negligible sieve errors, the two displayed dyadic bounds hold with multipliers 200 and 200,000. At most $5g\log X$ dyadic intervals suffice, so the remaining limsup cost is below $10^{10}g\,2^{1.14 L}<10^{-26}$. This proves (4) with these parameters. The resulting absolute improvement is only about $1.24\cdot10^{-391}$; the structural gain is passage through the endpoint, not a practical approach to $6/7$.

### 2.3 Galois rank instead of conditioning

Take $d<2/15+g/60$, $\theta=1/3+g/5$, $x=1-g/40$. These give $10d-1<\theta$ and

$$3l<2x-1,\qquad 4\theta-h<2x-1.\tag{5}$$

At a row satisfying (4) and $M_q\le X^{1-2x+\epsilon}$ with $\epsilon>0$ sufficiently small, **every** set of at most $2X^\theta$ character columns has full rank over the sample. This is simultaneous, not a union bound on supports.

Proof: apply a uniformly random cyclotomic automorphism $\chi\mapsto\chi^k$, $k\in(\mathbb Z/m)^*$. The normalized Gram matrix has diagonal one. Off-diagonal entries whose ratio has order $\le X^l$ have absolute row sums bounded by $X^{3l/4+o(1)}M_q^{1/4}=o(1)$, for every $k$, since there are at most $X^{l+o(1)}$ such characters by the divisor bound. Every other ratio has order $t\ge X^h$. Its conjugate is uniform on $\varphi(t)$ characters. Its expected squared entry is at most $(M_q/\varphi(t))^{1/2}$. Hence the high-order part has expected squared Frobenius norm $\ll X^{2\theta-h/2+o(1)}M_q^{1/2}=o(1)$. Some conjugate has invertible Gram matrix. A nonzero evaluation minor remains nonzero under inverse conjugation. This proves the claim even when the original Gram matrix is very poorly conditioned. The union-of-two allowance is essential below.

### 2.4 Descent through blue primes, orbit closure on red primes

Independently color every rational prime red or blue with probability $1/2$. In each block retain as red (respectively blue) split indices satisfying (4) whose factors $r>X^a$ of $q-1$ are all red (respectively blue). The prescribed color has probability at least $2^{-2/a}$; the two lists are disjoint. A single coloring works with positive proportions on both lists for every sufficiently large dyadic block. Indeed indicators for different $q$ are independent unless they share such a factor. Each $q$ has $O_a(1)$ factors, each shared by $O(X^{1-a}+1)$ indices; the relative variance is $O_a(X^{-a}\log^2 X)$ with fixed field constants, summable on dyadic scales. Use Chebyshev and Borel–Cantelli. No randomization of the arithmetic rows is involved.

From some large starting index, recursively filter both lists at $i$ for support size and the rank test of §2.3 against the **same already retained blue sample** at $\lfloor xi\rfloor$. If the smaller index is below the start, use the original blue list there; choose the start so that these bottom blocks already have positive proportions. By (3) rank exceptions cost $O(X^{1-\epsilon+o(1)})$. Induction retains at least half the original lower density of each color. The sample may depend on the rows, since (3) holds for every common choice. The bottom collection is finite, though potentially huge.

Suppose (2) holds. Every blue row at level $i$ is uniquely reconstructed, on its **actual fixed support**, by solving an invertible square subsystem of its evaluations against the smaller blue list; the right sides are opposite-row evaluations by (2). Iterate to the bottom. This also reconstructs each red row with the first step red-to-blue. Consequently every coefficient is a linear combination of the finitely many complex bottom coefficients with scalars in the compositum of the cyclotomic fields of the row orders along the recursion. Choose a basis for the span of the bottom coefficients **over $\overline{\mathbb Q}$**. Their finitely many coordinates generate a fixed number field $K$. Equality of complex linear combinations of these basis elements means equality separately in every algebraic coordinate. No conjugation of an unknown complex period is being asserted.

For a large red row $q$ let $B=m/m_{\rm small}$. All primes of $B$ exceed $X^a$ and are red. None divides a blue ancestor order: its small factors are at most $2^{a\lfloor xi\rfloor}$ and its other factors are blue. Nor do these primes ramify in $K$ eventually. The field generated by $K$, all ancestor roots and the $m_{\rm small}$-th roots is unramified at all primes of $B$. Its intersection with $\mathbb Q(\zeta_B)$ is trivial, since that intersection is unramified at **every finite prime** over the rationals (Minkowski). Thus every automorphism of $\mathbb Q(\zeta_B)$ extends fixing that field, by Galois disjointness.

In every algebraic coordinate the right sides of the red reconstruction are fixed. Conjugation gives a second expansion with identical sampled values and support in $kS$, where $k$ is arbitrary on $B$ and 1 on $m_{\rm small}$. Apply §2.3 to $S\cup kS$. The two coefficient vectors coincide after extension by zero. Thus each actual support is a union of whole orbits. A frequency of order $t$ on the $B$ component costs $\varphi(t)$ columns. As $t\mid m$, (4) and $\theta<h$ force $t<X^l$. There are at most $X^{l+o(1)}$ such component characters. Including the small factor gives on **both** red rows

$$ |S|\le X^{l+g/4+o(1)}\le X^{1/3-g/2}.\tag{6}$$

This is a power saving for actual support energy **under exact transport**, on a positive fraction of primes: $E(S)\le |S|^3\le X^{1-3g/2}$. We have not bounded the number of zeros with vanishing residue, or proved such a saving for the full joint detector.

### 2.5 Contradiction and exact scope

For clarity, apply the [two-rectangle norm argument](astra63_w20_r5_twist_below_13_15_and_grid_diagonal_41959.md#L46-L60) **afresh** on the retained red lists using $b=1/3-g/2$ in place of $\theta$. Take $y<1$ sufficiently close to one that $1+3b<2y$, $4yd<2y-1-b$, $4d<1-b$. Use smaller index $\lfloor yi\rfloor$ and every larger index mapping to $i$ (boundedly many). Relative error in the sampled squared Fourier norm is at most $X^{3b/4}M_q^{1/4}$ by autocorrelation and Hölder. Filter downward on the already selected smaller list, upward on each unfiltered larger red list. By (3) the fraction lost to errors above $1/2$ tends to zero in both directions. Keep a fixed positive proportion. Exact reciprocity and enlarging the upward sum of nonnegative squares to the unfiltered larger sample now give $D_i\le C D_{\lfloor yi\rfloor}$ for the RMS of both Fourier norms. Hence $D_i\ll(1+i)^{O(1)}$.

Pair $A_p(q)-B_q(p)$ with $\overline{Y^d u_p}$, $Y=2^{\lfloor yi\rfloor}$. The two nonprincipal averages cost $Y^{(b-1)/4+o(1)}$ and $X^{(1+b-2y)/4+o(1)}$: for one row use its Fourier norm times support size to the quarter power times the fourth-root moment, then Cauchy across rows and (3). Both costs and the large mean are $o(Y^{-d})$. The smaller principal term is $Y^{-d}\operatorname{avg}|Y^d u_p|^2\gg Y^{-d}$, impossible. This proves (1) with **$\Delta=g/60>0$**. No estimate on the size of an inverse minor has entered the proof.

The proof also rules out an exact multiplicative-label countermodel on the filtered orders with the stated prime blocks, support sizes, principal bounds and operator sieve. It tolerates principal terms accurate to every power. It does **not** tolerate a tiny nonzero error in (2). The near-order construction in Round 5 can introduce a divisor in the forbidden interval and is not contradicted. A filter consisting of an arbitrary vanishingly small set of primes need not have the required two colors or samples.

### 2.6 A stronger, explicitly conditional arithmetic version

Suppose that on a positive fraction of split primes in every large dyadic block $q-1$ has a prime factor $r>X^\alpha$ for a fixed $\alpha>2/3$. Then (1) holds at least for **$d<1/6$**, i.e. $\beta>5/6$. No such **joint** density is used as a theorem. Write $m=rD$, $D\ll X^{1-\alpha}$, $(r,D)=1$. Color the single large factor. Choose $10d-1<\theta<\alpha$ with $\theta>0$ and $x$ close to one. On a rank-good sample as in (3), every discrete-log fiber modulo $D$ has relative count $1+o(1)$, since the sum of the nonprincipal absolute means on the quotient is at most $D^{3/4} M_q^{1/4}=o(1)$. Each has more than $2X^\theta$ **distinct** residues modulo $r$ in log coordinates since $x-1+\alpha>\theta$ and the distinct sample primes are less than $q$. This last fact requires actual reduction, not abstract labels.

On each fiber a vanishing combination of at most $2X^\theta$ columns has all grouped $r$-frequency coefficients zero by the prime Fourier minor theorem. Indeed the determinant of distinct powers at distinct $r$-th roots divided by their Vandermonde is an integral polynomial with value at all ones $\prod_{i<j}(e_j-e_i)/(j-i)$ for increasing exponents $0\le e_i<r$ (Taylor expansion). This value is nonzero modulo $r$, hence also after specialization modulo $1-\zeta_r$. Vary the fiber and invert the $D$-transform. This proves the required simultaneous rank. For a red row the large factor divides no smaller blue ancestor order, since all cofactor sizes there are $o(X^\alpha)$. The same descent excludes all nontrivial $r$ frequencies, leaving at most $D$ columns. Section 2.5 applies since $1-\alpha<1/3$ and $4d<2/3$. This conditional route needs neither bounded Freiman rank nor a joint-zero moment conjecture.

**Separate exact check for a real rational seed.** Suppose $1/2<\rho<1$ is rational. If in every large dyadic block a positive fraction of split primes have both row supports inside intervals of $X^\theta$ consecutive powers of a faithful character, $\theta<1$ (the two intervals and generators may differ), then (1) follows even without (4). Indeed use $\theta<x<1$ and descend through these lists: distinct smaller primes give distinct roots, so each interval matrix has full column rank by Vandermonde after a common column shift. Normalize both rows by $c$ and include 1 in the bottom span basis. For large $q$ its algebraic principal coefficient $u_q/c$ must be in the fixed number field extended by roots of orders $q-1$ and the smaller row orders, unramified at $q$. But $(q-1)u_q/c+1=2q^\rho-q^{2\rho-1}$ has nonintegral $q$-adic valuation $2\rho-1$ with $v(q)=1$. This excludes the faithful interval hypothesis on positive proportions at all scales **under failure of (1)**. It is not a claim of algebraicity at general complex seeds.

## 3. List B — countermodels, collisions and a remaining arithmetic target

### 3.1 The growing-rank test really does obstruct bounded-rank extraction

In $\mathbb Z/m$ with $m\asymp X$ set $H=\lfloor\sqrt{\log X}\rfloor$, $L=\lfloor X^{1/(3H)}\rfloor$. Use $H$ digits $0,\ldots,L-1$ in base $L^2$. There are no carries in ordinary two-fold sums and no reduction for $a+Lb$, since $L^{2H}<m$ eventually. Thus

$$ |S|=L^H=X^{1/3+o(1)},\quad |S+S|=(2L-1)^H,\quad E(S)=((2L^3+L)/3)^H=X^{1-o(1)}.$$

The energy formula multiplies the one-digit triangular counts squared. The map $(a,b)\mapsto a+Lb$ is injective by reading both digits. If $S'\subset S$ of size $X^{1/3-o(1)}$ lies in a rank-$r$ coset progression $P$ of size $X^{1/3+o(1)}$, then $|S'|^2\le (L+1)^r|P|$: subdivide each coordinate interval in the $(L+1)$-fold sumset; the subgroup is unchanged. Hence $r\ge(1-o(1))H$, **even without properness**. This strengthens the [architect's test](astra63_breakthrough_blueprint_v1_review.md#L170-L179). In the exact enumerations with $(m,H,L)=(65536,3,3),(16777216,4,4),(1000000006,4,5)$ the energies are 6,859, 3,748,096 and 52,200,625. The last order is twice a prime. No bounded-rank BSG corollary follows from the given losses.

### 3.2 Near-reciprocity survives at every power precision

Here is the quantitative control, **not an exact solution of (2)**. Use all large split indices, including the filtered ones. Write $m=q-1$, $t\in m^{-1}\mathbb Z/\mathbb Z$ for a label, choose even $K\asymp X^{1/3}/\log X$, $H=\lceil\log X\rceil$, $s=H(K-1)$ and

$$D(t)=\left|K^{-1}\sum_{j=0}^{K-1} e^{2\pi ijt}\right|^{2H},\quad \mu=\operatorname{avg}D,\qquad f_q(t)=D(t)+(u_q/\mu-1)D(t-1/2).$$

Take real $\rho=1-d$, $c=1$, $2/15\le d<1/6$. The mean is exact, $f_q(0)=1$, and $1/(2s+1)\le\mu\le1/K$ by positivity of the Fourier coefficients (each at most $\mu$) and comparison with the first power of the Fejér kernel normalized at 0. The support of $A_q=B_q=f_q$ is exactly $[-s,s]$ for large $X$, since $u_q/\mu\to\infty$ and shifting multiplies by alternating signs. Its energy is $(2n^3+n)/3$ with $n=2s+1$, and $n\asymp X^{1/3}$. At $q=1000000007$, $K=64,H=15$, the checked support size is 1,891 and energy 4,507,994,611. Formal individual order germs can be assigned as in [Round 5 §3.2](astra63_w20_r5_twist_below_13_15_and_grid_diagonal_41959.md#L80-L96). No global analytic companions are built.

Outside arcs of radius $w=(\log X)/K$ at 0 and $1/2$, both terms are smaller than every power of $X^{-1}$ by the geometric sum bound $(2K\|t\|)^{-2H}$ applied at the two centers. For prime arguments $p\ne q$, $p\le X^{5/4}$, independently draw labels with density proportional to $1-1_{2\mathcal A}*(D/\mu)$, where $2\mathcal A$ doubles the radii of these arcs, convolution using uniform mass. Other primes have uniform labels; kill multiples of $q$ and extend by addition of labels on multiplication. The density is bounded by 2, its probability in the original arcs is smaller than any power, and its nonconstant Fourier coefficients are supported in $[-s,s]$, bounded by $X^{-1/3+o(1)}$. The union bound and Borel–Cantelli exclude arc hits eventually in every such block. Thus both discrepancies decay faster than any power on all fixed rectangles $Y\asymp X^y$, $4/5<y\le1$ (distinct primes). No all-scale exact matching is claimed.

**Uniform operator check.** The construction still admits [Round 5 (4)](astra63_w20_r5_twist_below_13_15_and_grid_diagonal_41959.md#L62-L126) for all polynomial lengths and coefficients. Here are the changes to its proof, since a sharp cutoff in the *law* without smoothing would not have the asserted frequency support. In an $L$-column Gram matrix a nontrivial small order $\le1+\log_2 L$ has zero bias at exponent difference one; the total over the $O(\log^2(2L))$ small orders costs $L^{1/2+o(1)}$ per modulus by counting powerful parts away from the row integer. Among larger orders only $O(s\log^2(2L))$ can have a nonzero power of exponent at most $1+\log_2 L$ in the short interval (count preimages); the rest contribute diagonal only. For each exceptional order use Schur weights $\prod_{p\mid n}h_p$ with $h_p=X^{-1/3+o(1)}$ dominating the bias on $p\le X^{5/4}$ and $X^{-A-3}$ beyond, $L\le 2X^A$. Each prime new to the column costs $h_p^2$, primes on the row cost at most 1 and have $X^{o(1)}$ possible smooth parts by Rankin's bound. The new-prime sum, separating one prime power from at least two distinct primes, is at most

$$ X^{o(1)}\big(1+X^{-2/3}\min(L,X^{5/4})+LX^{-4/3}\big).$$

Multiplied by $X^{4/3+o(1)}$ this is $\ll X^{o(1)}(X^2+L)$; the other costs $X^2+X\sqrt L$ also fit. For the random block norm expose successive squarefree co-parts of a fixed powerful part in a fixed moment. Any nonempty fresh squarefree part has probability at most $2/m$ at any prescribed label by conditioning on one fresh prime. Old-prime parts have $X^{o(1)}$ choices for each fixed moment. Thus for co-parts through $B$ the count at any label has $k$-th moment at most $X^{o(1)}(1+2B/m)^k$. Markov, a union bound and summation over powerful parts give maximum load times $m$ at most $X^{o(1)}(X\sqrt L+L)$ in the arbitrarily-small-power sense. As in the linked proof, truncate independent positive blocks at $R=X^\epsilon(X^2+L)$; Golden–Thompson and $e^t\le1+(e-1)t$ on $[0,1]$ bound the expected trace exponential at $1/R$ by $L\exp((e-1)\sum\|\mathbb E Z_q\|/R)$. Use a logarithmic cushion, summable failure probabilities and countably many lengths/exponents. This is one realization for all weights. The distinction with §2 is exact rank, not an improved norm inequality for these matrices.

### 3.3 Actual additive translates and the quantitative gap

For a polynomial $P_\chi=\sum b_n\chi(n)$ on actual units, with principal removed, the nonnegative detector $w_\chi=|P_\chi|^2$ has transform

$$D_q(a)=(q-1)\sum_{an-m=hq}\! b_n\overline{b_m}-\left|\sum b_n\right|^2,\qquad
\sum_{\chi\ne1}|P_\chi|^4=(q-1)\sum_{n_1n_2\equiv n_3n_4} b_{n_1}b_{n_2}\overline{b_{n_3}b_{n_4}}-\left|\sum b_n\right|^4.$$

All indices are units; the integer $h$ in the first formula ranges over **all** shifts. Use $(D(a)\pm D(-a))/2$ for parity and invert $a$ for the dual. At a short ratio $a=r/s$ the literal diagonal is $n=sk,m=rk$ for coprime $r,s$; the rest is $rn-sm=hq$, $h\ne0$. Short ratios $|r|,s\le R$ cost at most $2R^2$ residues before any cancellation. For $w\ge1_S$, nonnegative, $E(S)\le(q-1)^{-1}\sum_a |D_q(a)|^4$ by expanding the count. If $\sum w,\sum w^2\le X^{\theta+o(1)}$, $\theta$ close to $10d-1\le3/7$, one can afford $X^{2-4\theta-\epsilon}$ exceptional ratios by mass, and $|D|\le X^{(1-\theta)/2-\epsilon}$ elsewhere by Parseval. This is a sufficient **hypothesis**, not the second moment of a clipped detector silently charged to the original polynomial.

A different concrete sufficient target uses **only the single-shift quadratic dispersion at $a=1$**, but needs a saving in the *count*. In the [degree-ten split](astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral.md#L47-L58) use reciprocal length $X^\lambda$, $\lambda$ small. For $d<1/7$ the sharp mollified blocks of length exponent $t\le 23/5$ cost in total $O(X^{4/3-\epsilon})$ exceptions: take $k=\lceil3/(2t)\rceil$, $3/2\le kt\le23/5+o(1)$, so $\max(2-(1-2d)kt,2dkt)<4/3$. Reflected blocks through that length cost $X^{10-20\beta+2\lambda d}(X^2+X^t)X^{t(2\beta-1)+o(1)}$, also below the target. For the remaining direct mollified blocks, and transition and reflected blocks **including** the scalar reciprocal bound $X^{\lambda d+o(1)}$ and the reflected conductor factor where applicable, it suffices, for each parity and fixed base twist, to show

$$ \sum_{q\asymp X}\left[(q-1)\sum_{n-m=hq} b_{q,n}\overline{b_{q,m}}-\left|\sum b_{q,n}\right|^2\right]\ll X^{4/3-\epsilon}.\tag{7}$$

Here use the actual dyadic polynomial coefficients of each such block (extend parity weights to both signs for an upper bound). Length exponents are in $[4.6,5+O(\lambda)]$; on the dual take conjugates to remove character inversion, and discard unit root numbers before squaring. Each bracket is nonnegative. A zero forces one block above inverse-log-square size off the earlier exceptions. Hence (7) implies a sub-$X^{4/3}$ total count and the original recursion for $d<1/7$. The large-sieve cost at the longest scale is $X^{10d+O(\lambda)+o(1)}$, a gap of at most $2/21+O(\lambda)$ in the exponent. The literal diagonal alone costs at most $X^{2-(1-2d)4.6+O(\lambda)+o(1)}$ on the direct side, and $X^{12-20\beta+(5+\lambda)(2\beta-1)+2\lambda d+o(1)}$ on the dual. The problem is cancellation of **nonzero shifts against the principal term**, not a large diagonal. The joint $G,V,V'$ filter may improve this; no independence or such estimate is asserted.

[Computed control](../checks/astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre_check.py#L430-L471): reconstruct the genuine ten's coefficients by Newton recurrence, convolve with the reciprocal through 7, retain through 2048, remove the constant. This is an integral-weight test of the identities, **not** evaluation at a putative zero. For $q=17,23,47$ respectively, $D_q(1)=37244,44516,80073$, and $(q-1)^{-1}\sum |D_q|^4$ equals 146003502752134400, 193541178851795904, 996984698313621537. Residue products, additive shift expansion and an independent discrete character transform agree. Omitting shifts, omitting centering, or substituting a diagonal product count fails on all three.

## 4. List B — what the critical split can and cannot separate

### 4.1 Functional and the relabelings

The [raw formula](../persistent/carbon_phase1_foundational_duality_lab/FINAL_REPORT.md#L149-L168) is not the tested functional. It generates $L(2+3z/(1-z))$ and already has infinite Dirichlet area in $2\le\Re s\le3$ by vertical mean square. Use the [repair](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L179-L194), scalar complex conjugation $-I$, determinant one, $\Gamma_{\mathbb R}(s+1)^2$. For $r=e^{-x}$ define

$$g(x)=\pi^{3/2}T(r/\pi)=4r^{3/2}\sum_{n\ge1} n a_n K_0(2nr),\qquad \mathcal E(X)=\int_0^X x|g(x)|^2\,dx.$$

The bilateral Laplace transform with exponent $s-1/2$ is $\Gamma((s+1)/2)^2 L(s)$ initially on $\Re s>1$. The negative half is entire. For the positive half $C(s)$, $b_j=[z^j]C(2+3z/(1-z))$, the [Laguerre isometry, including the infinite case](astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L141-L161) gives $\mathcal E(\infty)=\sum_{j\ge1}j|b_j|^2$. In particular **window $X$ is not a coefficient cutoff in $j$**. No reflection is imposed in the quadrature. Finiteness rules out a right-half pole by absolute convergence and a line pole by the logarithmic radial bound or Cauchy–Schwarz. The genuine series then has both cusps rapidly decreasing by reflection. For $w=\psi^5(a)=6_s-4_s$, reflection and §5 give **infinite** energy.

Use [Round 5's exact orientation and shell choices](astra63_w20_r5_twist_below_13_15_and_grid_diagonal_41959.md#L170-L223), $a(2)=1-\varphi$, $b(2)=\varphi$, $\varphi=(1+\sqrt5)/2$. On shells $[2^k,2^{k+1})$, $k\ge12$, cube the first $\lfloor 2^{\alpha k}e^{-k^{2/3}}\rfloor$ labels of trace $a=\varphi$ for $\alpha=1$ or $1/2$. Cubing interchanges the embeddings and leaves $w$ unchanged. For balanced signs flip the thick quota **in each** of the two classes $a=-\varphi,1-\varphi$, pairing consecutive opposite labels greedily in the subsequence. The prefix is extendible by the linked balanced construction; no high-degree moment exactness is ascribed to the small shells. Both sign classes change $a$ in the positive direction and $b$ in the negative direction; their Adams changes have opposite signs. Late shells may use the moment-balanced extension, which preserves the companion divisors in $\Re s>0$ by normally convergent log ratios. In that extension balanced $w$ still has infinite energy.

### 4.2 Thin cubing preserves finiteness, with an exact conditional tail rate

Let $g_0,g_1$ denote one genuine embedding and its thin version. **Unconditionally** $\mathcal E_1(\infty)<\infty$ iff $\mathcal E_0(\infty)<\infty$. Put $c_0=(\log 2)^{-2/3}$. **If finite**, for either $f=g_1$ or $g_1-g_0$,

$$\limsup_{x\to\infty}\frac{\log|f(x)|}{x^{2/3}}=-c_0,\qquad
 \limsup_{X\to\infty}\frac{\log\int_X^\infty x|f(x)|^2 dx}{X^{2/3}}=-2c_0.\tag{8}$$

These are upper limits, not lower bounds at every endpoint. In particular, a finite critical norm **even as an infinite test** does not distinguish the original from this local counterfeit, whose Mellin ratio is not meromorphic through $1/2$.

Proof. Write $R=L_1/L_0=\sum d_n n^{-s}$ on the right. For $0<c<c_0$ both $R$ and $1/R$ have absolutely summable coefficients with weight $n^{-1/2}\exp(c(\log n)^{2/3})$. Indeed the weight is submultiplicative, the two local quotient coefficients at power $j$ are $O(j+1)$, and the marked prime sum converges by the shell quotas. The translate identity is

$$g_1(x)=\sum_n d_n n^{-1/2}g_0(x-\log n).$$

It follows by coefficient convolution, absolutely for fixed $x$; the reverse identity also holds. On the full line a translate by $t\ge0$ costs at most $\sqrt{1+t}$ in $L^2((1+|x|)dx)$. The negative side is doubly exponentially decreasing and the functions are locally bounded. This proves the equivalence. In the finite case $g_0$ decays doubly exponentially on both sides by the genuine Fricke identity. The weighted sum gives $|f(x)|\ll_c\exp(-c x^{2/3})$ for $x\ge0$, proving both upper bounds.

For the lower bounds a strict improvement in either limsup gives, at $s=1/2$ from the right, a derivative bound for the bilateral transform of $g_1$ of the form

$$ |F^{(m)}|\ll (1+m)^C(m!)^{3/2} A_c^m,\qquad A_c=(3/(2c))^{3/2},\qquad c>c_0.$$

For the first statement integrate $x^m e^{-c x^{2/3}}$ and use Stirling. For the second use Cauchy–Schwarz on successive unit intervals with the improved tail bound and decrease $c$ slightly. Adding back $g_0$ does not change this class. The bilateral transform is the genuine analytic completion times $R$ on the open right half-strip by continuation. Divide out its finite vanishing order at the center (a fixed index shift costs a polynomial), then its analytic unit. The one-sided jets of $R$ exist by the weighted coefficient estimate and $R(1/2)\ne0$.

Here is the no-loss detail for taking a logarithm. Absorb all polynomial factors in a slightly larger $A$ still below $A_{c_0}$; for Taylor coefficients the bounds are $C A^m\sqrt{m!}$. Products obey the same estimate since $\sum_{j=1}^{m-1}\binom mj^{-1/2}=O(m^{-1/2})$ (separate the first two and last two terms, use $\binom m3$ on the rest). In the reciprocal recurrence after division by the constant term the interior terms are thus a contraction for all large $m$; enlarge the induction constant for initial terms and the endpoint. Apply this to $R'/R$ with one further arbitrarily small increase of $A$. This bounds the logarithmic jets with a base still strictly below $A_{c_0}$.

But the prime-power terms $j\ge2$ of $\log R$ are analytic near $1/2$, while the first terms have constant coefficient $\pm\sqrt5$ on all marks. A single shell $k=\lfloor(3m/2)^{3/2}\rfloor$ contributes derivative magnitude $\gg (k\log2)^m e^{-k^{2/3}}$, with no cancellation among first terms. After division by $(m!)^{3/2}$ the $m$-th root has lower limit at least $A_{c_0}$ by Stirling. The analytic remainder cannot cancel this growth. This proves (8).

For **thick** cubing and balanced **doublet** signs the same first-power obstruction occurs at 1, with one sign and weights bounded away from zero; the higher powers are regular there. The log ratio has finite limit but is not analytic, hence the ratio has no meromorphic continuation there. For the changed embedding and its difference from the original,

$$\limsup_{X\to\infty}X^{-1}\log\mathcal E(X)=1.$$

The upper bound is $g(x)\ll (1+x)e^{x/2}$ by the divisor summatory bound and Bessel decay. A smaller exponent would give an absolutely convergent Laplace transform across 1 by Cauchy–Schwarz on unit intervals, hence a meromorphic ratio on division by the genuine transform. These arguments concern fixed infinite extensions with the specified late quotas. Any finite changes can be delayed beyond a prescribed finite window to defeat a fixed tolerance.

### 4.3 Direct evaluation at 41959

[Inputs and recurrence](../checks/astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre_check.py#L38-L160). The original CSV is pinned to `beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b` and 43 ordered class shards (overlap first) to `65089972d4415a0eef5ae7e1d0ecd447caa13758170b3338e50bd6e21c327547`. The run checks all 714 overlap rows and sieves exact coverage of the **4,998,469** good primes through 86,000,000 (last 85,999,937). This inherits the [oriented lift identification](astra63_w20_r5_twist_below_13_15_and_grid_diagonal_41959.md#L187-L193), not a fresh class-field computation. At $P=41959$ the three untwisted inverse factors are 1. At good primes use $a_{pn}=a_p a_n-1_{p\mid n}a_{n/p}$ in $\mathbb Z[\varphi]$, and the same recurrence with $w_p=a_p^5-5a_p^3+5a_p$. The native code generates **every** coefficient through the cutoff, with separate change arrays. Thick changes: 28,006. Balanced changes: 56,012. Thin changes: **33,554,593 and 67,109,131 only**. The bin stream digest is `fb2b36b29dcf5b34e09319184fb90a4a2c094fae79b26fcf949553c62f83842b`.

[Computed] Entries below have rounding error below $10^{-6}$, except for the separately stated tiny differences. The last column is the **different**, inherited [corrected GRID maximum at $T=18$](astra63_w20_r5_twist_below_13_15_and_grid_diagonal_41959.md#L202-L223), not an energy. No finite value proves the genuine limit finite.

| Input | $\mathcal E(9)$ | $\mathcal E(12)$ | $\mathcal E(14)$ | $\mathcal E(15)$ | GRID |
|---|---:|---:|---:|---:|---:|
| $a$ | 2.449331 | 2.794579 | 4.819451 | 6.330405 | .731097 |
| $b$ | 47.467849 | 78.305529 | 121.775085 | 124.633426 | .726163 |
| $w$ | 14.601576 | 30.767453 | 42.749195 | 48.503717 | .666927 |
| thick $a$ | 4.355428 | 17.695877 | 22.057409 | 23.656348 | 4.463171 |
| thick $b$ | 43.414451 | 616.331507 | 1592.208385 | 1928.150806 | 5.175017 |
| thin $a$ | 2.449331 | 2.794579 | 4.819451 | 6.330405 | .731089 |
| thin $b$ | 47.467849 | 78.305529 | 121.775085 | 124.633426 | .726151 |
| balanced $a$ | 5.120726 | 78.507785 | 132.244261 | 155.368638 | 9.863063 |
| balanced $b$ | 69.905053 | 993.402712 | 2828.253312 | 3887.424777 | 8.463757 |
| balanced $w$ | 14.606311 | 30.795877 | 42.786777 | 48.555193 | .666550 |

At 15 the **energies of the differences**, not differences of energies, are $30.416033,1243.749011$ (thick), $(1.075\pm.001)10^{-22}$ for each thin embedding, $122.939508,4863.889287,0.00009300244$ (balanced). The thin endpoint changes are $\mp(1.70\pm.01)10^{-11}$. At the Fricke center $y=1/P$ the directly enclosed $2T$ has modulus below $3.60\cdot10^{-22}$ on both genuine embeddings, whereas $w$ gives $0.38425889526097277\pm10^{-16}$. The **changes** there are $(-.197105,.620393)$ thick and $(.379847,-1.162726,.000270327)$ balanced, within $10^{-6}$; the thin changes are unresolved there. This compares two statistics, not two evaluations of the same functional.

### 4.4 Error proof for the full-series windows

[Quadrature](../checks/astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre_check.py#L142-L200) uses 260-bit balls. Bin indices are $n=H+Bt$, $|t|\le1/2$, $B$ a power of two, $B/H\le1/8$ except for direct unit bins. Compute 39 signed moments by flooring absolute powers after each rescaling at unit $2^{-88}$. The first two powers are exact and contraction by at most $1/2$ costs at most two units thereafter, charged against each absolute coordinate mass. Coordinates are checked below 32,000 before narrowing; a difference is below 64,000. Bin sums are bounded by $2^{23}\cdot64000\cdot2^{88}<2^{127}$, and intermediate rescaling products are below $2^{112}$.

With $v=B/H,z=2Hr$ the series of $F(t)=K_0(z(1+vt))$ starts with $K_0(z),-zvK_1(z)$ and satisfies $(1+vt)F''+vF'=(zv)^2(1+vt)F$. Multiply by $H(1+vt)$. On $|vt|=7/8$, the real part of the Bessel argument is at least $He^{-15}/4$; its integral and $\cosh u\ge e^u/2$ give $|K_0|<20$. The geometric ratio is at most $1/14$ and the remainder per index before coefficients is below $40H(14/13)14^{-39}$. Use $H\le(16/15)n$ in nonunit bins (the last center can exceed the cutoff), $|\Delta a_n|\le4\sqrt n$, $4r^{3/2}\le4$. With $N=86\,000\,000$ this costs at most $40(16/15)N(14/13)14^{-39}\cdot16\sqrt N\cdot N<1.01\cdot10^{-22}$, covered by the $10^{-21}$ allowance.

The omitted terms are beyond $M=\min(86\,000\,000,\lfloor36/r\rfloor)$, possibly with some extra terms already included. For one input, $K_0(t)\le e^{-t}\sqrt{\pi/(2t)}$ gives a tail at most $4\sqrt\pi\,r\sum_{n>M}n e^{-2rn}$, below $10^{-13}$ at all evaluation points; double it for a difference. For the 40-point Legendre rule on each half interval continue the square (all inputs real) to the complex disk of radius one about its midpoint. There $R=|e^{-x}|\ge e^{-16}$, $\Re(e^{-x})\ge R/2$, and the same majorant gives $|g|\le 8\sqrt{\pi/2}\,R\sum n e^{-Rn}\le11/R<10^8$. A difference costs twice that. Polynomial exactness through degree 79 and positivity give total error at most $2\cdot15\cdot16(2\cdot10^8)^2 4^{-80}/(1-1/4)<10^{-26}$. This bounds the integral of the **full series**, not of a visually converged prefix.

## 5. List B — integer quartet costs lower the virtual pole height

### 5.1 What is inherited and what changes

Here use the [pole calculation's notation](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L9-L65), not the degree-twelve $V$ of §2. Put $z=s-1/2$, $\gamma=\Gamma_{\mathbb R}(s+1)$,

$$V=P^{2z}\gamma^6L(s,6_s),\qquad F=P^{3z}\gamma^{10}L(s,6_s)L(s,4_s),\qquad \Lambda_w=\sqrt P\,V^2/F.$$

$V,F$ are odd entire Hecke completions, real under conjugation, with all zeros in $|\Re z|<1/2$. No holomorphy of $F/V$ is assumed. Import the [numerator winding census](astra63_w20_r3_t1mult_modular_covering_and_deg10_41959.md#L88-L102) (previous 12-billion exclusive coefficient cutoff, **not** repeated here): through height .93 the only $V$ zeros are simple at 0 and $\pm i y_j$, with $y_j=(.27981644,.40669760,.51884976,.87935736)_j\pm10^{-6}$. Also import the [paired Hadamard budget](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L41-L48) $K(z)=\Re(1.5/(2.25-z^2))>0$, $\sum_{F(\alpha)=0}K(\alpha)<33$. All sums count multiplicity.

The previous positive-measure relaxation admitted a configuration with no pole below .665. The following step does **not** separate that relaxation. It uses the fact that one off-axis point strictly above height zero costs four zeros, not an arbitrarily small fractional atom.

### 5.2 Two independent prime horizons

Use [eight new integer rows](../checks/astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre_check.py#L201-L212) scaled by $10^{-14}$, zero-based. In each row set

$$ h(z)=\left(\frac{\sinh(z/4)}{z/4}\right)^8\sum_{j=0}^J c_j\cosh(jz/2)=\int W(u)e^{uz}du.$$

$W$ combines translates by $\pm j/2$ of eight convolved uniform densities on $[-1/4,1/4]$ with weights $c_j/2$. The [full explicit formula](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L21-L40), from $hF'/F$ and gamma inversion, is

$$\tfrac12 w(h)=\tfrac12\sum_{F(\alpha)=0} h(\alpha)=(3\log P-5\log\pi+5\psi(3/4))W(0)+10\int_0^\infty\frac{e^{-3u/2}(W(0)-W(u))}{1-e^{-2u}}du-\sum_{p^j}\frac{b(p^j)\log p}{p^{j/2}}W(j\log p).$$

Rows 0–5 use $J=32$, support through 18. [Direct moments](../checks/astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre_check.py#L215-L277) rebuild the 36 half bins from the ledger through $\lfloor e^{18}\rfloor=65,659,969$ (1,357,298 nonzero good first traces). Rows 6–7 use $J=38$ and add **six** half bins from the [separate fixed-point receipt](../checks/astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit_check.py#L1415-L1478), `aad78c63bd2404b647ba891bf9f954253256385b1bc055dd39dff32207c8ac2e`. This sieve went to $e^{21}$ (23,143,860 nonzero first traces total). Charge $4400k\cdot2^{-60}$ per moment for its recorded absolute trace mass $k$, and verify containment of **all** overlapping direct moments. The higher six are not inferred from 86 million. For good prime powers the trace of the ten is $10\epsilon^j$ at scalar lifts, $10(-1)^{j/2}1_{2\mid j}$ at projective order two (zero for odd powers), $(-a_p)^j(1+9\cdot1_{3\mid j})$ at order three and $10\epsilon^j1_{5\mid j}$ at order five, $\epsilon$ the sign against the odd-order lift. At $P$ use $4(-1)^j$. Rebuild all 2,484 nonzero supplementary terms through the larger horizon, with support truncating them automatically for the smaller rows.

For the archimedean part evaluate the individual splines on half intervals in $v=2u-i$ using the sum over $\pm j$ of $\sum_{k=0}^8(-1)^k\binom8k(v+i+4\pm j-k)_+^7/7!$. Use 28-point Legendre quadrature per half interval to 32. On the complex circle of radius .7 around each midpoint, continue the **individual polynomial piece**: $|v|\le1.9$, and after dropping identically zero eighth differences the active integer shifts before subtracting $k$ are 0 through 7. Thus $|W_j|\le 2\cdot256\cdot8.9^7/5040$. Except on the first interval $\Re u\ge.05$ on the disk. On the first, the apparent pole is removable, and on the circle $|u|\ge.45$, $|\sinh u|\ge 2|u|/\pi$. These bounds give $10^7$ for the individual weighted difference integrand. Positivity and exactness to degree 55 give error $\le20\cdot64\cdot10^7(5/14)^{56}/(1-5/14)<9\cdot10^{-15}$ per **full** basis sum, and the tail beyond 32 costs $<10^{-18}$. Charge $10^{-14}$ before combining rows.

The resulting **full**, not half, observed sums (absolute error below $10^{-8}$ here) are

| Row | $w(h)$ | Row | $w(h)$ |
|---:|---:|---:|---:|
|0|1237.49798929141|1|646.63109881257|
|2|868.52628005968|3|639.97854650348|
|4|−8524.4419668232|5|−3576.73788120583|
|6|48.5487531813|7|238.3695457125|

### 5.3 Excluding an outer quartet, then excluding the smaller exterior

Assume no pole of height $<H$. Below $H$ the central multiplicity of $F$ is one (odd and at most two) and the only other possibilities are $m_j\in\{0,1,2\}$ copies at **each** sign of $iy_j$ in that window. Missing matches are allowed. All other zeros have $|\Im z|\ge H$. Write $x=|\Re z|$, $t=|\Im z|$ and $B=[b,.5]\times[H,T]$.

| $H$ | $b$ | $T$ | patterns | even rows | odd rows | minimum exclusion slacks (even, odd) |
|---:|---:|---:|---:|---|---|---|
| .56 | .32 | .82 | $3^3$ | 0,2,4 | 1,3,5 | $>1.4028,\ >9.2185$ |
| .40 | .35 | .76 | $3^1$ | 6 | 7 | $>7.2125,\ >5.5769$ |

For every even row check $\Re h\le K/25$ on the **whole** exterior $t\ge H$, $x\le.5$. If even one zero lies in $B$, it belongs to a quartet. Deduct four times the upper bound $U_h=\max_B\Re h$ for that quartet; the remaining exterior sum costs at most $33/25$. With $\widehat y_j$ the stated centers, form

$$R_h(m)=w(h)-h(0)-2\sum_j m_j h(i\widehat y_j)-2\sum_j m_j\cdot21\|c\|_1\,10^{-6}-33/25.$$

The first slack is $\min_m\max_{\rm even}(R_h(m)-4U_h)>0$. Thus **no** point of $B$ can occur under this hypothesis. For every odd row check the same bound on the smaller exterior $H\le t\le T,\ x\le b$ together with $t\ge T,\ x\le.5$. The second slack is $\min_m\max_{\rm odd}R_h(m)>0$. This contradicts all remaining patterns. Signs matter: $U_h$ may be negative, and one selected quartet is removed before estimating all other zeros. The code checks that charging only a pair spoils the indicated row-6 inequality. Boundary equality is harmless throughout. These two contradictions prove the claimed **strict** height bounds, allowing arbitrary numbers and orders of higher zeros.

[Directed boundary proof](../checks/astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre_check.py#L279-L352): use the harmonic maximum principle with both symmetries, so axes internal to the reflected region need no artificial test. On $t\ge65$, $|h|\le 2\cdot1501(4/t)^8$ and $K\ge1/(1+t^2)$. On the matching axis $|h'|\le21\|c\|_1$. All rows have $\|c\|_1<825$, $\sum|c_j|\cosh(j/4)<1501$. On each remaining boundary segment with spacing $a\le1/D$, use an extra neighboring value at each end. Add to the larger endpoint value one eighth of the larger absolute endpoint second difference plus $5B_4/(192D^4)$, where $B_4$ bounds the fourth derivative. Indeed central differencing costs $1/12$ and interpolation of the second derivative $1/8$ before the final $1/8$ factor. Take $(D,B_4)=(1600,410000000)$ through height 12, $(500,300000)$ above. The first bound follows from $1501e^{19/1600}21^4\cosh(.501/4)^8+24$ by the transform support, the second by Cauchy on radius .2 from $24\cdot5^4\cdot1501e^{3.8}(4\cosh(.176)/11.79)^8+24$, including the rational term. The minimum exterior slack exceeded $1.40\cdot10^{-5}$. Search for rows was numerical; these integer rows and interval inequalities alone certify the conclusions.

## 6. Replay and List A

[Replay](../checks/astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre_check.py): in a fresh writable scratch directory run `python -Bu CHECKER PRIME_CSV CLASS_SHARD_DIRECTORY MOMENT_FILE --selftest`. Use `prime_traces.csv` and `moments10.txt` with the hashes in §§4.3, 5.2; the class directory has the Round 5 ascending shards including overlap. Requires an unoptimized interpreter, python-flint, NumPy and a C++17 compiler named `g++`. The final remote run used Python 3.12.3, python-flint 0.9.0, NumPy 2.5.5, nice level 10 and two-thread caps. Exit 0 in 198 seconds; **45 distinct negative controls rejected**. Earlier test harness attempts caught a duplicate control name and an exact integer-root rounding ambiguity; the final version checks uniqueness at registration and uses integer powers for digit widths. No delivery code is imported. The verifier checks the finite constructions, arithmetic and integral inequalities, **not** the asymptotic proofs or the inherited analytic input.

**List A.** The unconditional gain $\Delta$ depends on choosing a sufficiently narrow fixed divisor window; this argument does not reach $6/7$ unconditionally. It rules out exact transport, not a small quantitative discrepancy. Bound (7), a subquadratic sum of full joint-set energies, and positive density of the large-prime-factor **split** set in §2.6 remain open here. The highest-leverage next test is to obtain the full-sampling-rank property of §2.6 for split orders with several medium factors, without demanding one prime factor larger than $X^{2/3}$. No genuine critical finiteness claim, nonreal identification of the new low pole, or exclusion of the forced off-axis quartet from a real pole is made. No universal anchor moves. **Gate C 0/6.**

Digest convention: verifier literal. In either Markdown file replace just the 64 hex digits on the `report` and `inbox` digest lines by zeros before hashing the LF UTF-8 bytes. The final handback uses literal file digests for all three.

```yaml
completion_record:
  proved: "Both one-sided escapes for beta > 13/15 - exp(-896)/60 by exact cyclotomic descent. Thin cubing preserves critical finiteness. A virtual 41959 pole lies below 0.56 using degree-ten primes through exp(18), below 0.40 with six more bins."
  open_assumptions: "No unconditional 6/7 or full joint-zero energy saving. The 5/6 route requires split primes with a factor of q-1 above exponent 2/3. Genuine critical finiteness and nonreal identification remain open."
  refuted: "Bounded-rank extraction from near-cubic energy, exact reciprocal GAP countermodels on the filtered orders in the new range, and discrimination of thin cubing by critical finiteness."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — exact rank passes the old endpoint where power-precision norm estimates fail; integer orbit costs improve the pole certificate."
  audit_needed: "Check the shifted-prime filter, conjugate Gram rank, two-color descent, thin logarithmic jets, full-series quadrature and two-stage quartet certificates."
  next_attack: "Prove full sampling rank for split orders with several medium factors in place of one prime factor above exponent 2/3."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre.md 33efe58a14702f63ee9a7eba50b6a6891fbff5d42e596480fba656488598070a"
    verifier: "attacks/checks/astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre_check.py 8f132e764d9236b46ce45ce81d3e2e5a821fba8b5441a2987c090f4c88502c3b"
    inbox: "wiki/inbox/20261212-200833_astra63-w20_r6-bsg-gap-energy-41959-cl_4287.md a2dcef2b3c13c7ff4fbe60db29bee8e3e605e956bc23f0082820af3144261a39"
```
