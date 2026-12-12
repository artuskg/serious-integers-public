# Two-prime transport, pointed Laurent measurements and the 41959 spin derivative

**Wave 20 · Round 4 · 12 December 2026.** Research baseline `d2f22a39ee6c196a114e16b4b5c70da7dfdb5df5`. [Round 3](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L12-L89) · [directional lab B6–B7](../persistent/astra63_phase2_unified_lab/FINAL_REPORT.md#L176-L254) · [standalone checker](../checks/astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral_check.py). Paper proofs below are submitted for independent cross-family review. Finite tests do not certify the asymptotic arguments. **Gate C 0/6; research leverage HIGH.**

## 1. List B — decisions

* **[derived] The threshold drops from $9/10$ to $13/15$ (strict).** A single zero-free twisting modulus is no longer needed. At a fixed pole the two orders of a rectangular pair of primes cannot both transport: there is an explicit positive lower bound on the normalized mean square of the Laurent discrepancies. The new input is sparsity of the multiplicative Fourier rows **in both directions**, tested on a recursively chosen set of smaller primes. It does not bound individual twisted residues.
* **[derived] The lower bound is measurable by directed jets.** Fixed polynomial deflation using only denominator zeros recovers full Laurent jets on each prescribed ray, even behind other poles. This gives a cross-twist energy law and a high-tail criterion without first assuming interior regularity. An actual non-Galois Dirichlet series can satisfy every single-prime transport identity, with the correct principal Fourier amplitude and any fixed number of prime factors matched, and still have a detectable central pole. It satisfies the directional detection law, **not** the zero-liminf pass at the pole.
* **[computed/derived]** In the normalization of [the earlier spin calculation](astra63_w20_r2_t1_semigroup_polar_and_coherence_lift.md#L143-L160),
  $$U_6'(0)=0.3832040485567332168730436604390\ \pm 2\cdot10^{-32},\qquad L'(1/2,6_s)=19.538973459961549112432770143289\ \pm 9\cdot10^{-31}.$$
  The degree-ten derivative is a different problem. In the explicit two-tail certificate of §5, absolute error below $1/20$ first costs **11,152,662,484,489,833,910 retained indices**. This does not prove that any amount of computation will show nonvanishing.
* **[computed/derived]** At scale 4 the sharp signed Frobenius distance of the split to **all complex multiples** of the full matched patch is $>98.60531298$. It gives a polar-budget test, not an unconditional bound on the defect. A separate window past the old split point **does** separate the two full series and their reflection defects without a bound on poles. It uses additional arithmetic data, not the common prefix alone.

## 2. List B — the two-prime discrepancy theorem

### 2.1 Statement and normalization

Fix an irreducible even doublet of the binary icosahedral family over the rationals, allowing a fixed Dirichlet twist. Use primitive Artin factors. Write $L=L(s)$, dual $L^\vee$, conductor $N$, common real gamma shift $e=0$ or $1$, root number $W$, $\epsilon=(-1)^eW$. Subscripts $\alpha$ on functions mean coefficients multiplied by $\exp(-2\pi i n\alpha)$. Suppose $\rho=\beta+i\tau$ is a pole, $13/15<\beta<1$, $d=1-\beta$. Let $j$ be its order, $c=[L]_{-j}\ne0$, where brackets refer to the Laurent expansion in $s-\rho$. At any pole $\lambda$, put

$$X_\lambda=1+|\Im\lambda|,\quad J_\lambda=\sum_{k\ge1}\max(4,\log X_\lambda)^{k-1}|[L]_{\lambda,-k}|,\qquad M_\pm(R)=\sum_{R\le\pm\Im\lambda<2R}J_\lambda^2.$$

One location, one summand; the coefficients are raw, not completed. **On each end separately, for every $\nu>0$,**

$$\limsup_{R\to\infty}R^{1-2\beta+\nu}M_\pm(R)=\infty,\qquad \limsup_{\pm\Im\lambda\to\infty}X_\lambda^{1-\beta+\nu}J_\lambda=\infty.\tag{1}$$

Here is a stronger fixed-point result which gives (1). Use primes splitting completely in one fixed finite Galois field cutting out the representation, its fixed twist and the $N$th roots of unity. Omit the finite bad set. Denote those in $(X,2X]$ by $\mathcal P_X$. Their count is asymptotic to a positive constant times $X/\log X$ by the prime number theorem for this fixed field (degree-one primes in a Galois extension). In particular $q\equiv1\bmod N$, $a_q=2$, $\Delta_q=1$. For $a$ a unit modulo $q$ set

$$A_q(a)=[q^{2s-1}L_{a/q}]_{-j},\qquad B_q(a)=[\epsilon N^{s-1/2}q^{2s-1} L^\vee_{-b/(Nq)}]_{-j},\quad b\equiv a\ (q),\quad b\equiv1\ (N).$$

CRT makes the second row well defined. All units multiplying the germs are **inside** the brackets, even for higher-order twisted poles. For $Y=X^x$, let $E(X)$ be the larger of the following two means over $q\in\mathcal P_X,p\in\mathcal P_Y$:

$$\operatorname{avg}|A_q(p)-B_p(q)|^2,\qquad \operatorname{avg}|B_q(p)-A_p(q)|^2.$$

For each $x<1$ sufficiently close to one,

$$\boxed{\displaystyle\limsup_{X\to\infty}Y^{2d}E(X)\ \ge\ 4|c|^2\int_1^2 t^{-2d}\,dt.}\tag{2}$$

Both orientations are needed in the proof; a maximum is **not** a minimum. For negative height apply the statement to the conjugate representation at $\bar\rho$, equivalently reverse the phases with conjugate scalars treated accordingly. There is no cancellation between the two height signs.

### 2.2 Arithmetic Fourier supports

Use the multiplicative characters of $\mathbb F_q^*$ with the uniform probability measure. The constant coefficient of $A_q$ is

$$u_q=q^{2\rho-1}C_q(\rho)c,\qquad C_q(s)=1-\frac q{q-1}(1-2q^{-s}+q^{-2s}).$$

Multiples of $q$ contribute $(2q^{-s}-q^{-2s})L$ by the genuine Euler recurrence, and the remaining phases have mean $-1/(q-1)$. Thus $u_q=(2q^{\rho-1}+O(q^{-2d}+q^{-1}))c$, uniformly, and $\operatorname{avg}_{p\in\mathcal P_Y}|Y^d u_p|^2\to 4|c|^2\int_1^2t^{-2d}dt$. For $B_q$ the phase factors as $\exp(2\pi i n/N)\exp(2\pi i n\bar N a/q)$, with $N\bar N\equiv1\bmod q$. Since $q\equiv1\bmod N$, the constant germ is $\epsilon N^{s-1/2}q^{2s-1}C_q(s)L^\vee_{-1/N}$. Its coefficient at $-j$ is $O(q^{-d}(1+\log q)^D)$ for a fixed $D$, **without** assuming the base additive twist has order $\le j$ or has a pole at all.

The nonprincipal support of each row is contained, up to inversion and a fixed character relabeling, in a union of fixed-point zero sets of degree-ten Hecke denominators $G_\chi$ from the [spin induction library](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L168-L245). Indeed the Fourier expansion on the units at $q$ gives primitive nonprincipal twists there; $q$-multiples are constant. For the extra phase at $N$, write $n=v m$ with $v$ supported on primes dividing $N$, $(m,N)=1$. Expand $\exp(2\pi i vm/N)$ in the finitely many characters on the units modulo $N$. Each resulting coefficient in $v$ sums absolutely and locally normally in $\Re s>0$ by the divisor bound; deletions at $N$ also have no poles there. This produces only finitely many fixed base twists before twisting at $q$. The inducing line for each twisted $G$ stays nontrivial: otherwise the untwisted induction would contain a one-dimensional summand. Away from the fixed bad set, primitive twisting therefore gives entire Hecke completions of conductor $Dq^{10}$, with $D$ fixed per base twist and just two archimedean types. The quotient $U/G$ applies to each of them. A contribution at $-j$ in fact requires a twist of pole order at least $j$. In Round 3 notation this entails $g\ge j$ and $v+h\ge g+j$ for the companion orders. Here $H$ denotes the six and $V$ the twelve; the degree-ten tetrahedral column is $Q_s$. We need only $G$, not independence of its zeros and those of $VH$.

**Sieve count with the exponent retained.** Over all prime moduli in $(X,2X]$ the total number of nonprincipal frequencies for either kind of row is

$$\ll X^{\max(1/2+3d,\,10d)+o(1)}.\tag{3}$$

Here and below an $o(1)$ loss in an upper bound permits every fixed positive power loss. To check extension of the [earlier argument](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L61-L89), split the entire primitive Hecke denominator at $\sqrt D q^5$ by Mellin shifting $G_\chi(\rho+z)e^{z^2}/z$ with the scale raised to $z$. The archimedean ratio on the reflected side has no poles for $\Re z\ge0$, $\beta<1$. Both weights are rapidly decreasing with bounded variation on each dyadic block; the first weight is $1+O_L(u^L)$ at zero for every $L>0$. Multiply by the reciprocal polynomial through $X^\lambda$ **before** powering short blocks. The first sharp sum through $X^{5-\lambda}$ times this polynomial is 1 plus blocks $X^\lambda<n\le X^5$ with coefficients $\ll n^{-\beta+o(1)}$ independent of $q$, from divisor bounds for both factors. At scale $X^t$ use $k=\max(1,\lceil3/(2t)\rceil)$; $3/2\le kt\le5+o(1)$. The primitive large sieve applied after powering gives exceptional count above $(\log X)^{-2}$ at most

$$X^{\max(2-(1-2d)kt,\,2dkt)+o(1)}.$$

On the weighted transition $X^{5-\lambda}<n\le X^{5+\lambda}$ use $|M_\chi|\le X^{\lambda d+o(1)}$ for the reciprocal and maximal partial sums. On a reflected block of length $L\le X^{5+\lambda}$ the second-moment cost is $X^{10-20\beta+2\lambda d+o(1)}(X^2+L)L^{2\beta-1}$. Both ends cost $\le X^{10d+O(\lambda)+o(1)}$. The discarded weight errors are negligible by choosing the rapid-decay powers after fixing $\lambda$. Off the exceptions the product is $1+o(1)$ and cannot vanish. Let $\lambda$ be arbitrarily small. This proves (3) even where the count exceeds the number of moduli. The large sieve used here and below is $\sum_{q,\chi\ne1}|\sum_{n\le L}a_n\chi(n)|^2\ll(X^2+L)\sum |a_n|^2$ for prime moduli: Gauss expansion and unit orthogonality reduce it to additive frequencies spaced $\ge1/(4X^2)$, then disjoint short intervals, the fundamental theorem of calculus and Parseval give the bound. Binary prefixes cost only logarithms.

### 2.3 The norm recursion: no size assumption on the exceptional twists

Choose parameters

$$\max(0,10d-1)<\theta<1/3,\qquad 1+3\theta<2x,\quad 4xd<2x-1-\theta,\quad 4d<1-\theta,\quad x<1.\tag{4}$$

They exist since $d<2/15$. By (3) all but a power-saving fraction of the primes at scale $X$ have at most $X^\theta$ Fourier frequencies, **including** the principal one, for both rows. This follows by Markov with strict slack, not by assuming the vanishing characters independently distributed.

For any set $S$ of $\gg Y/\log Y$ primes in $(Y,2Y]$, and arbitrary bounded weights $w_p$, put $r_q(\chi)=|S|^{-1}\sum_{p\in S}w_p\chi(p)$. Then

$$\sum_{q\in\mathcal P_X}\sum_{\chi\ne1}|r_q(\chi)|^4\ll X^{2-2x+o(1)}.\tag{5}$$

Square the polynomial: each product of two primes has at most two ordered representations. Its squared coefficient norm after normalization is $O(|S|^{-2})$. Apply the large sieve of length $4Y^2$. In the reverse direction with $\gg X/\log X$ large primes as sample and moduli $p\in\mathcal P_Y$ the bound is $X^{o(1)}$. These estimates hold even when the sample was selected using the row data; it must be a **common** sample for the entire sum, not a different subset for each character.

For a row $f=\sum b_\chi\chi$ let $R(f)^2=\sum |b_\chi|^2$ and $s$ be its support size. With $w=1$, Fourier convolution gives

$$\left|\operatorname{avg}_{p\in S}|f(p)|^2-R(f)^2\right|\le s^{3/4}R(f)^2\left(\sum_{\chi\ne1}|r_q(\chi)|^4\right)^{1/4}.\tag{6}$$

Indeed the autocorrelation has sup at most $R^2$, sum of magnitudes at most $sR^2$, hence $\ell^{4/3}$ norm at most $s^{3/4}R^2$. The samples are units for all sufficiently large $X$ because $2Y<X$. Thus for both sparse rows (6) has relative error $\le1/2$ except for $O(X^{2-2x+3\theta+o(1)})=o(X/\log X)$ primes. This is why charging just the number of zeros in a **single** modulus loses a power.

If $\limsup Y^{2d}E(X)=\infty$ we are done. Otherwise construct sets $S_X\subset\mathcal P_X$ recursively. Above a fixed starting scale require both sparse rows and two sample tests:

1. (6) has relative error at most $1/2$ on $S_{X^x}$;
2. the same comparison has relative error at most $1/2$ on **all** $\mathcal P_{X^{1/x}}$.

The second, upward test is not circular: the larger sample is the **unfiltered** set, already fixed. By the reverse (5), at scale $X$ it costs at most $X^{3\theta+o(1)}$ exceptions. Below the starting scale use all primes. This is well founded by descending through $X,X^x,X^{x^2},\ldots$. The estimates are uniform if the smaller sample has at least half the primes, so by induction this fraction is kept at every step and in fact $|S_X|/|\mathcal P_X|=1-o(1)$. Choose the start high enough that all needed small intervals are nonempty.

Define $D_X^2=\operatorname{avg}_{q\in S_X}(R(A_q)^2+R(B_q)^2)$. For large $X$ use the probability space $S_X\times S_Y$. The two-component vector $(A_q(p),B_q(p))$ has RMS at least $D_X/\sqrt2$ by test 1. The vector $(B_p(q),A_p(q))$ has RMS at most $\sqrt3D_Y$: enlarge the $q$ sum of squares to **all** $\mathcal P_X$, losing a factor at most two, then apply test 2 on the smaller rows. In particular no point value has been bounded by a Fourier $\ell^2$ norm. The discrepancy has RMS at most $\sqrt{8E(X)}$. Hence

$$D_X/\sqrt2\le\sqrt3D_Y+\sqrt{8E(X)},\qquad D_X\ll (1+\log X)^{O_x(1)}.\tag{7}$$

There are only $O_x(\log\log X)$ steps to bounded scales, with finitely many finite Laurent coefficients at the bottom. Clusters of zeros or arbitrarily large individual twisted principal parts do not invalidate this recursion.

### 2.4 Recover the smaller principal channel

On that same rectangle test $A_p(q)-B_q(p)$ against $\overline{w_p}$ with $w_p=Y^d u_p$. The weights are bounded. For a row of support $s$, the nonprincipal contribution to a weighted mean costs at most $R(f)s^{1/4}(\sum_{\chi\ne1}|r(\chi)|^4)^{1/4}$. Average over the moduli by Cauchy–Schwarz twice, using (5) and (7). For the smaller rows use the unweighted mean over $S_X$ before multiplying by $\bar w_p$. For the larger rows use the weighted mean over $S_Y$. The respective losses are

$$Y^{(\theta-1)/4+o(1)},\qquad X^{(1+\theta-2x)/4+o(1)},$$

both $o(Y^{-d})$ by (4). The principal coefficient of the larger $B$ rows also costs $O(X^{-d}(1+\log X)^D)=o(Y^{-d})$. We obtain

$$\operatorname{avg}_{S_X\times S_Y}\bar w_p(A_p(q)-B_q(p))=Y^{-d}\left(\operatorname{avg}_{S_Y}|w_p|^2+o(1)\right).$$

Cauchy, the principal asymptotic in §2.2 and the relative sizes of the sets prove (2). This proof uses **neither** the single-prime identity **nor** the leading Booker bracket. More generally it applies to any such reciprocal pair with the stated principal terms and support $\le X^\theta$ outside a vanishing fraction of primes, whenever $0<x<1$ and $1+3\theta<2x$, $4xd<2x-1-\theta$, $4d<1-\theta$ hold. The $13/15$ breakpoint is where the current count $10d-1$ meets $1/3$ from (6). It is not an impossibility result for all family sieves.

### 2.5 Why this gives the one-sided escape

For clarity here is the analytic implication from the [Booker boundary calculation](astra63_w20_audit_w20_big5_turn1_and_theorems.md#L28-L73) and [general even weights](astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L168-L206). Failure of either positive-side claim in (1) gives $M_+(R)\ll R^{2\beta-1-\eta}$ for some $\eta>0$, using the $O(R\log R)$ Brauer count in the pointwise case. Decrease $\eta$ as needed. Reflection pairs $\lambda=u+it$ and $1-\bar\lambda$ on the same side. On the right half, $J_\lambda\ll X_\lambda^{1-2u}J_{1-\bar\lambda}$ by Stirling on a radius $2/\max(4,\log X_\lambda)$ circle for the gamma multiplier; weighted convolution costs $\sum 2^{-k}$. Thus the sum of $X_\lambda^u J_\lambda$ on the block is $\ll R^{\beta+1/2-\eta/2}\sqrt{\log R}$. This uses no pole spacing.

At any **fixed** positive rational $\alpha$ take the right-minus-left integral of $L(s)\pi^{-s}\Gamma((s+e)/2)^2(s-1/2)^{m-e}(i\alpha e^{-i\delta})^{1/2-s}$, $m\ge4$ even, on $7/4,-3/4$. With $v=2\sin(\delta/2)$, multiply by $v^{m-1/2}$. Cauchy on the analytic kernel alone at radius $1/\max(4,\log X_\lambda)$ costs $O_{m,\alpha}(R^{m-1+u}e^{-\delta R})J_\lambda$ before this normalization. Close on admissible Brauer heights for each $\delta>0$; the negative end separately costs $O(1)$ before normalization by exponential decay. Dyadic summation bounds the normalized integral by $O(v^{-\beta+\eta/3})$.

Reflecting the left line and expanding the gamma-polynomial through index $-1$ gives the inverse Mellin transform, up to a nonzero scalar, of

$$(2\pi)^{-s}\Gamma(s+m-1/2)\left(\alpha^{1/2-s}L_\alpha-\epsilon(N\alpha)^{s-1/2}L^\vee_{-1/(N\alpha)}\right)$$

plus $O(v^{-\lambda_0})$ for every small $\lambda_0>0$. Indeed the top coefficient is $2^{-e}\sqrt{8\pi}$, both phases at $v=0$ equal $(-1)^{m/2}$, and either a phase difference or a lower gamma index saves $v$ on $1+\lambda_0$; retain index $-1$ and the integrable remainder on $7/4$. This is the leading-term calculation of A. R. Booker, *Poles of Artin L-functions and the strong Artin conjecture*, equations (9), (17)–(22), with the normalization specified above. At infinity the leading inverse transform decays faster than any power by moving right. Forward Mellin inversion makes the bracket regular at $\rho$. For $\alpha=p/q$ multiply by $(pq)^{s-1/2}$ **before** extracting $-j$. This gives $A_q(p)=B_p(q)$; interchange $p,q$ for the other orientation. The contradiction to (2) proves (1). There is no need for bounds uniform in $\alpha$ or an exchange of the moving-prime and angular limits. Conjugation proves the other sign.

## 3. List B — what the pointed jets now see

### 3.1 An external extractor, including intervening poles

[derived] For the genuine untwisted 41959 channels use the prescribed $\Xi$ of [B6](../persistent/astra63_phase2_unified_lab/FINAL_REPORT.md#L176-L215). For a right-half candidate $\rho$ of the home Hecke denominator let $w=(\rho-2)/(\rho+1)$, $r=|w|$, $\xi=w/r$, $z_0=5r/(4+r)$. Put

$$s_\xi(z)=2+12\xi z/(5-(1+4\xi)z).$$

The following applies also to each fixed twist using its own denominators. For the two-prime measurement take the same **home** $\rho,\xi,z_0$ for both rows. At each fixed pair form the raw additive jets with that direction, and include the analytic powers in §2.1 by causal Taylor convolution. Equivalently use the finite set of primitive multiplicative twists and their analytic local corrections. No numerical zero-finding assumption is made: the prescriptions are mathematical tests indexed by the denominator divisors, not a claim these divisors have been located.

For the selected channel or difference use a common upper divisor of poles on $|z|\le1$ from the denominators of all involved functions, with the home candidate included. This set is finite: $\xi\ne1$, the image is compact, $\Re s_\xi\ge1/2$ and the derivative never vanishes there. Let $m$ be the upper order at $z_0$. Take a polynomial $D$ vanishing at every other location to its upper order, with $D=1+O((z-z_0)^m)$ at $z_0$. Explicitly take the product for the other locations times the Taylor inverse of that product through order $m-1$ at $z_0$. **No numerator test enters this filter.**

For the filtered coefficients $a_n$ the following formula holds at each fixed collection of moduli:

$$z_0^n a_n=\sum_{k=1}^m b_k\binom{n+k-1}{k-1}+O(\lambda^n),\qquad 0<\lambda<1.\tag{8}$$

Here $b_k$ are the principal coefficients in $(1-z/z_0)^{-k}$. Remove that principal part; the remainder extends past the compact disk. The same statement holds for the finite B6 measurements: on $|z|=1/6$, $\Re s_\xi\ge18/11$, and truncation at $32^n$ costs $O((6\,32^{-25/44})^n)$ by absolute summability at $47/44$. For nonpolynomial analytic multipliers either multiply **before** truncating, or convolve the sequence of these finite measurements, since each fixed multiplier used here extends beyond the unit disk. In the latter case enlarge $\lambda<1$ slightly. No rate uniform in $q,p$ is asserted.

Solve the $m$ consecutive binomial equations starting at $n$ and then let $n\to\infty$. The determinant is a fixed nonzero Vandermonde divided by factorials and the inverse entries have only polynomial growth. The $b_k$ are therefore recovered exactly as limits. Invert the local Möbius substitution $z=5w(s)/(4\xi+w(s))$ in the finite principal polynomial and keep the negative powers of $s-\rho$. This recovers **every** raw Laurent functional, including lower orders from a twist of order $>j$. At $\xi=-1$, for instance, $(1-z)^{-1}=15/(16(s-1/2))+3/8$; dropping the constant corrupts lower jets. The [finite tests](../checks/astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral_check.py#L702-L776) include a third-order pole behind a double competitor.

### 3.2 The new consequences and the critical-line limit

[derived] Apply (8) to the difference in each orientation. **First** take the fixed-ray jet limits, **then** the prime means. The resulting signed cross-twist measurements satisfy (2) for every right-hand pole beyond $13/15$. Thus $o(Y^{-2d})$ mean square on both orientations for all possible Laurent indices excludes that candidate even though no individual ray norm was assumed to decay. A failure of the improved escape would force *every* such measured difference to vanish. This is stronger than a test at $1/q$ alone. Regularity of the home function alone need not imply that all its auxiliary twists are regular; this particular cross-test is sufficient for exclusion, not claimed necessary.

There is a separate high-tail **equivalence**. Reconstruct $J$ from (8) on right-half home candidates of just **one** height sign, outside any fixed compact interval, assigning zero for removable points. For each off-axis candidate add the square of the reflected raw norm obtained from its Laurent jet by the genuine gamma ratio and conjugate reflection; count a point on the axis only once. Denote the block sum by $D_\pm(R)$. It equals $M_\pm(R)$, since all possible poles are included. By the [one-sided moving-angle argument](astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L162-L255), $D_\pm(R)=O(R^{-1-\nu})$ for **some** $\nu>0$ on **one** end is equivalent to entirety. Unlike the unfiltered boundary-only calibration this statement does not require excluding interior poles first. Whenever a pole with $\beta>13/15$ exists, (1) strengthens the compulsory block limsup to exponent $1-2\beta+\nu$. For all-simple high boundary poles with no interior poles, $|c_{-1}|=5(t^2+9/4)|b_1|/12$ gives the moving-angle $X^{3+\nu}|b_1|$ infinite limsup on either end, versus the older $7/2+\nu$. None of these estimates is a finite precision rule for high rays.

At $\beta=1/2$, even $\theta=0$ would not supply $4d<1-\theta$ in (4). If the improved mass claim fails, [Round 3 (2)–(3)](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L16-L59) still implies at each sufficiently large $q\equiv1\bmod N$ an unnormalized sum of squared reconstructed nonprincipal $-j$ coefficients at least $(1-o(1))|c|^2$. This follows by Gauss inversion and Cauchy, not independence. The B7 phase variance at a fixed angle is an expectation for randomized arithmetic, not a deterministic bound on these limits or on a product of growing deflation filters.

### 3.3 A non-Galois twisted decoy with real Dirichlet series

[derived] Here is a stronger control than freely prescribing Laurent data. Match the untwisted real determinant-one 41959 doublet and use $N=41959^2$. For each prime $q\equiv1\bmod N$ put $t_q=a_q$ equal to its genuine trace. Prescribe the normalized additive Fourier coefficients of a real function $W_q$ modulo $q$ by

$$\widehat W_q(0)=\widehat W_q(1)=\widehat W_q(-1)=1,\qquad \widehat W_q(h)=\frac{\sqrt q\,t_q-4}{q-3}\quad(h\ne0,\pm1).$$

Thus $W_q(0)=\sqrt q\,t_q-1$, and the mean of the nonzero Fourier modes is $(\sqrt q\,t_q-2)/(q-1)=C_q(1/2)$ with the genuine trace. All these primes exceed 3. On $2^k\le n<2^{k+1}$ put $d_n=n^{-1/2}\prod_{q\le\log(k+2)} W_q(n)$ using only the selected primes. The product period and sup are at most $2^{o(k)}$ by the elementary product bound and $\|W_q\|_\infty\le 7+2\sqrt q$. For any fixed periodic twist, CRT makes the block mean of the product times the twist eventually constant (only primes dividing its period matter). The centered partial sums up to $X$ are $X^{o(1)}$ by summing period times sup over the blocks. Hence the twisted series is that constant times $\zeta(s+1/2)$ plus a function holomorphic in $\Re s>-1/2$ by partial summation.

The home residue and both additive residues at $\pm1/q$ are 1. This is exactly $\operatorname{PP}_{1/2}L_{\pm1/q}=\operatorname{PP}_{1/2}(q^{1-2s}L)$, and the principal character contribution also has the correct value. Every even nonprincipal character contributes a pole: on units $W_q$ is a constant plus a nonzero multiple of $e(n/q)+e(-n/q)$, since $|t_q|\le2$; the even Gauss sums are nonzero. The support is emphatically **not sparse**.

One can match any fixed prefix and **all** coefficients at integers with at most any fixed $l$ distinct prime factors. At each prescribed sufficiently large $n$ add the required correction $v_n=O(n^{o(1)})$ at $n$ and its negative at $m_n>n$ congruent to $n$ modulo $\operatorname{lcm}(1,\dots,\lfloor\log\log n\rfloor)$ and divisible by $l+1$ distinct new primes larger than $\log\log n$. Choose the next $l+1$ primes, then the first positive CRT gap; Bertrand's bound gives $m_n-n=n^{o(1)}$. No target is hit by a compensator, and collision counts are $n^{o(1)}$. Adjust the remaining finite prefix separately. For every fixed periodic twist the paired corrections converge normally on $\Re s>0$ by the mean value bound on $n^{-s}-m_n^{-s}$, with finitely many exceptions to equal phases. Thus they preserve all these principal parts. A further change at one unconstrained composite can explicitly violate multiplicativity.

Give this model the external candidate $1/2$ (e.g. denominator $s-1/2$). Its B6 measurement tends to $16/15$ at $-1$, exponentially to zero on every other fixed admissible ray. This follows by removing $1/(s-1/2)$ on the compact image. Thus **yes** to simultaneous single-prime transport and the B6 measurement/detection law, **no** to passing the zero-liminf test at a pointed pole. An entire finite polynomial passes the latter only with vacuous transport. The model does not have genuine global multiplicativity, Hecke companions, the functional equation or the full rectangular identities. It explains why testing just local Euler data and one transported phase cannot replace the sparse two-direction argument.

## 4. List B — high-precision central derivative of the spin six

### 4.1 Which completion and which data?

[derived/computed] Write $P=41959$, $R=P^2$, $G(w)=\Gamma_\mathbb R(3/2+w)$ with $\Gamma_\mathbb R(u)=\pi^{-u/2}\Gamma(u/2)$. Here $V_6=L(6_s)$, the function called $V$ in the [earlier derivative report](astra63_w20_r2_t1_semigroup_polar_and_coherence_lift.md#L143-L194). Its degree is six, conductor $P^4$, real shift one six times, and

$$U_6(w)=R^w G(w)^6 V_6(1/2+w)$$

is entire and odd by the [order-20 induction and local signs](astra63_w20_audit_w20_big2_turn1_and_theorems.md#L181-L196). This is **not** the ordinary sextic pair. No holomorphy of a doublet or spin four is used. Thus $V_6(1/2)=0$, $V_6'(1/2)=U_6'(0)/G(0)^6$.

The [integer engine](../checks/astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral_check.py#L18-L260) starts with the authenticated two-million packet (prime SHA-256 `beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b`, paired arrays `efe3235f1a0564f94728769bdf61da8c2047c7819ef37767a3fb0260be3fdfe7`). It takes all $n<C=48\,000\,000\,000$ with no prime factor $\ge B=36\,000\,000\,000$. The only missing indices below $C$ are primes. The calculation **extends** the arithmetic, not a truncation of the original two million.

* Projective orders two and three have trace zero. For the other primes use the [oriented determinant chart](astra63_w20_r2_t1_semigroup_polar_and_coherence_lift.md#L168-L178) for $x^5-x^4-18x^3-15x^2+13x+3$. For a five-cycle use its Frobenius orbit in the quintic algebra; when split actually factor into five roots. Orient by Vandermonde $+P$ and take a nonvanishing even-permutation chart, using the quadratic character of $-P\beta$ for the scalar chart and its field norm in degree five. The traces are the sign times 1 or 6, respectively. The checker includes the scalar engine, not just a prime table. Montgomery polynomial products use unsigned and signed 128-bit intermediates: reducing the five monomials of degrees four through eight by the quintic gives coefficients of magnitude below $10^4$, so even $25\cdot10^4p^2<p2^{56}$ for $p<B$. The added $p2^{56}$ makes the input positive below $p2^{64}$; multiplication by the chart entries fits signed 64 bits. Small prime powers come independently from the authenticated order column.
* Inverse Euler polynomials at orders $1,2$ are $(1\mp X)^6$; at $3,6$, $(1\mp X^3)^2$; at 4, $(1+X^2)^3$; at $5,10$, $(1\mp X)(1\mp X^5)$; at $P$, $(1+X)^2$. At 2 use the order-ten row. Expand **before** coprime multiplication. Recurse over ascending prime powers through $\lfloor\sqrt{C-1}\rfloor=219089$ for the smooth part. Every other index is uniquely $ph$ with $p>219089$ and $h\le219089$, so only the signed prime trace and a short cofactor table are needed. Terms with zero coefficients need not be enumerated. The first twelve billion prime-index positions used the earlier dense stream; the extension through $B$ was computed in this run, with the new primes stored in prime order. A clean replay can regenerate both.
* In cells $[b,b+L)$ of width $L=2^{\max(0,\lfloor\log_2 n\rfloor-9)}$, store the absolute mass and 30 signed moments. Start at $2^{100}$, multiply by $(n-b)/L$ and floor after each step. This costs at most $k$ units at order $k$, **zero** for $k\log_2 L\le100$. Products fit unsigned 128 bits since $L\le2^{26}$; each shard-cell has absolute mass $<2^{26}$, tested before signed accumulation. The [eight pinned integer shards](../checks/astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral_check.py#L637-L695) cover: below twelve billion; the higher smooth and small-largest-prime part; then six four-billion prime bands. A first serializer shifted a 32-bit cell label before widening it. The affected three tables were rebuilt with the cast before the shift; they agreed byte for byte with the corrected labels. Independently rebinning the first shard gives exact mass and all 16 old moments within their floors on **1,698** coarser cells. This is not a second independent lifting theorem.

### 4.2 A smoothed Mellin split with a curved tail contour

[derived] For **any real even polynomial** $K$ with $K(0)=1$, shift the right line to its reflection. The residue of $U_6(w)K(w)/w^2$ at zero is $U_6'(0)$, so

$$U_6'(0)=\frac1{2\pi i}\int_{(4)}\frac{2K(w)}{w^2} R^wG(w)^6\sum_n a_n n^{-1/2-w}\,dw.\tag{9}$$

The odd sign doubles rather than cancels the two tails. Finite order, the exterior absolute bound and the completed Hecke functional equation justify the contour. The [multiplier](../checks/astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral_check.py#L262-L379) is $K(w)=\sum_{j=0}^{144}a'_j(w/40)^{2j}$ with dyadic coefficients in $2^{-700}\mathbb Z$. Least squares on a sampled contour **proposes** the coefficients with $a'_0=1$. It does not certify them. The proposed table in this run has SHA-256 `71d951c91d351d597e0a8bf071351167a31286caa8d7ed0d9310166177cf1442`. The gain comes from bounding the modulus of the **combined** polynomial on a curved contour, not adding absolute errors for separate smoothings. No optimality is claimed.

For $\sigma=3/5$, use the pointwise majorant $|a_{p^j}|\le\binom{5+j}5$. From $\zeta(1.1)^6$ multiply for each prime $p\le2\,000\,000$ by

$$1-(1-x)^6\sum_{p^j\le2\,000\,000,\ j\ge1}(\tbinom{5+j}5-|a_{p^j}|)x^j,\quad x=p^{-1.1}.$$

This is the positive multiplicative envelope with those local powers replaced, not subtraction of overlapping global sets. It gives $\sum |a_n|n^{-1.1}<8.557<9$. For $w=t+iy$, $t\ge\sigma$, the omitted absolute Dirichlet sum is bounded by

$$9C^{\sigma-t}+6B^{1/2-t}\left(\frac{1}{4(t-1/2)}+10^{-6}\right).\tag{10}$$

Indeed the extra missing primes have $|a_p|\le6$ and count through $B+u$ at most $u/4+210$ by coprimality to 210, since $48/210<1/4$. Integrate the count by parts and use $210/B<10^{-6}$. Inclusion of primes above $C$ in the extra term only overestimates.

Move **only the omitted sum** to $w=\sigma+40\cos v+35i\sin v$, $0\le v\le\pi/2$, then up $\sigma+iy$ from 35 to infinity; use conjugation below. Every abscissa stays inside absolute convergence of the uncompleted series. Factor out $A^\sigma$, $A=40\,000\,000\,000$, leaving $(R/A)^t$ and the two ratios $(A/C)^{t-\sigma},(A/B)^{t-\sigma}$ in (10). On the arc use 1,400 equal parameter panels, disk about each midpoint of radius $40\pi/5600$ and length at most twice the radius. Use vertical panels of length at most $1/20$ up to 140. On each disk maximize the elementary ratios separately. For the gamma argument $b=(w+3/2)/2$ at the center and radius $h$ in $w$, a log-gamma variation bound is

$$\frac h2\left(|\psi(b)|+\frac h2(u^{-1}+u^{-2})\right),\qquad u=\Re b-h/2,$$

by the trigamma series. Isolate all 144 roots of $\sum a'_j z^j$ by complex balls and multiply the leading coefficient by the distance bounds to them: the squared-variable radius is $h(2|w|+h)/40^2$. This avoids catastrophic cancellation in panel bounds. On the final vertical ray rotate each gamma integral by $7/5$ radians according to the height sign. For $y\ge T=140$ the positive polynomial majorant grows from its value at $T$ at most as $\exp(288(y-T)/T)$ while the six gammas give $\exp(-4.2 y)$. The normalized coefficient budget there is below 10. Including $2/\pi$ for the two reflected and two conjugate halves, the **total derivative tail is below $1.203\cdot10^{-32}$**.

### 4.3 Mesh and finite arithmetic

[computed/derived] For the exact retained series use step $1/10$ on $\Re w=4$ through $|\Im w|=140$. For the infinite trapezoid use the two boundary $L^1$ integrals on $t=3/5,12$, each divided by $\exp(20\pi|4-t|)-1$ (geometric cotangent kernels). Bound the Dirichlet series by $11^6$. Rotate as above; integrate each absolute polynomial term by expanding $(t^2+y^2)^j$ against $e^{-4.2 y}$, keeping $1/t^2$ for the denominator. For the removed grid tail the decreasing exponential majorant gives the continuous integral from 140. Costs below $5.42\cdot10^{-75}$ and $3.36\cdot10^{-50}$ respectively.

[Finite evaluator](../checks/astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral_check.py#L381-L473): merge four adjacent nonsingleton cells by the binomial formula, leaving $(n-b)/b\in[0,4L/b)$ with $4L/b\le1/128$. At each node $s=w+1/2$ use the coefficients $(-1)^k(s)_k/k!$ through 29 for $(1+(n-b)/b)^{-s}$. For the real nonnegative argument the integral remainder costs at most the absolute first omitted coefficient times the 30th power. Let $H_k$ be the sum over nodes of the absolute mesh weights including these binomial factors but before $b^{-s}$. For cell mass $m$, the two costs are

$$m b^{-9/2} H_{30}(4L/b)^{30},\qquad m b^{-9/2}2^{-100}\sum_{k\log_2 L>100}^{29} kH_k(4L/b)^k.$$

In the latter sum the merged shifts are $0,1,2,3$ in fine-cell units, giving the factor $4^k$ by the binomial theorem. Singletons use the constant exactly. The respective totals are below $1.87\cdot10^{-43}$ and $3.03\cdot10^{-40}$. The actual interval calculation uses 448-bit complex kernel weights, 320-bit phase panels restarted every 24 powers, and 352-bit accumulation from decimal balls. A pilot with unrestarted phase intervals was too wide and was not used. Before adding the analytic errors the result is $0.383204048556733216873043660438992669619844261828388\pm2\cdot10^{-52}$. Adding **all** errors gives §1. This proves a simple central zero independently of any degree-four division.

## 5. List B — what a degree-ten horizon can and cannot certify

[derived/computed] $Q_s=L(2_a)L(2_b)V_6$ is the [entire tetrahedral induction](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L193-L218), odd completion $P^{4w}G(w)^{10}Q_s(1/2+w)$. If both doublets are holomorphic at the center their odd signs and §4 force order at least three. **There cannot be a tail-only minimum horizon guaranteeing $Q_s'(1/2)\ne0$ without a separation premise.** Even zero tail error need not exclude zero. We therefore specify a reproducible accuracy class and solve its exact minimum; this is not a lower bound on all weighted algorithms or the true signed remainder.

Use (9) for degree ten with $K=1$, dividing by $G(0)^{10}$ for the **uncompleted** derivative. Keep $n<D$; move the tail to $\Re w=r$ with $r+1/2>s>1$. Use $|w|^{-2}\le r^{-2}$, six real-axis gamma suprema and integrate the remaining four exactly. Put $u=3/2+r$. The beta integral (or Barnes' first lemma) gives

$$\int_{\mathbb R}|\Gamma_\mathbb R(u+it)|^4\frac{dt}{2\pi}=2\pi^{-2u}\Gamma(u)^4/\Gamma(2u).$$

Indeed the Fourier transform of $(2\cosh(x/2))^{-u}$ is $|\Gamma(u/2+it)|^2/\Gamma(u)$ by $y=e^x$, and Plancherel followed by rescaling gives the formula. Define $Z_{10}(s)$ by the degree-ten version of the Euler budget in §4.2, with $p^{-s}$ in place of $x$. The good inverse polynomial is the spin-six one times $1-(2a+b)X+(2+a^2+ab-b^2)X^2-(2a+b)X^3+X^4$ for the two conjugate traces $a+b\phi,a+b(1-\phi)$; at $P$ only $(1+X)^2$ remains. Then the two-tail bound $E$ is

$$\log E=F(r)+\log Z_{10}(s)-(r+1/2-s)\log D,$$
$$F(r)=\log4+4r\log P+6\log\Gamma_\mathbb R(u)+4\log\Gamma(u)-\log\Gamma(2u)-2u\log\pi-2\log r-10\log G(0).$$

Here **both** $r$ and $s$ range continuously. $F$ is strictly convex since $\psi'(u)>\psi'(2u)>0$, and $\log Z_{10}$ is strictly convex by the variance of $\log n$ under its positive Dirichlet weights. [Exact verifier and witnesses](../checks/astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral_check.py#L475-L529):

|budget $b$|least first omitted $D$ for $E<b$|$r,s$ (abbreviated)|upper $\log(E/b)$ at $D$|lower at $D-1$|
|---|---:|---|---:|---:|
|1|7,262,592,017,823,215,356|7.2537785131, 1.0987079460|$-5.95\cdot10^{-19}$|$3.20\cdot10^{-19}$|
|1/20|11,152,662,484,489,833,911|7.9205865167, 1.0980830811|$-2.98\cdot10^{-19}$|$3.58\cdot10^{-19}$|

At the predecessor, for each separated convex term including its log-linear part, both offsets $\pm10^{-17}$ exceed the center. Thus the unrestricted minimum lies between them; reflecting the minimizer about the center bounds it below by twice the center minus the larger endpoint. Adding the two lower bounds proves failure even after relaxing the coupling. Monotonicity then excludes all shorter horizons. If the retained sum has modulus greater than the corresponding error bound, it certifies nonvanishing; **no such sum or gap is asserted**. Neither $U_6'$ alone nor the [known partial spin moment](astra63_w20_r2_t1_semigroup_polar_and_coherence_lift.md#L195-L205) decides $Q_s'$.

## 6. List B — a polar budget and an unconditional matched-patch test

### 6.1 Distance to the signed patch line

[computed/derived] Use [the same cubic match and scale convention](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L325-L400). For $h=e^{-x}$ put $F(x)=4h^3\sum n a_n K_0(2nh)$ with the modified Bessel function; the Laguerre polynomials here are $K_k(v)=[z^k]\exp(vz/(1-z))$ for $k\ge1$. The true coefficients are those of $2_a\omega$ with $\omega(6)=e^{2\pi i/3}$, $a_P=-1$. The patch replaces all good factors through $M=2\,000\,000$ in $L(4s,\omega)/L(2s,\omega^2)$ by the genuine ones and restores the true $P$ factor. It is not a control for the untwisted series.

Let $g$ be the **split** coefficient vector and $p$ the **full patch**, $1\le k\le64$. The split integrates $F(x)K_k(-\kappa x)$ to 10 and uses the reflected tail $W e^{-3(x-x_0)}\overline{F(2x_0-x)}$ afterwards, $x_0=\log(\sqrt P/\pi)$, $W=\tau(\omega^2)/\sqrt P$. The genuine full vector is $g+e$, where $e$ integrates the actual reflection defect against the same rows after 10. This formulation requires no rearrangement of infinitely many residues.

Use the signed Frobenius inner product on the causal $64\times8$ Toeplitz sections, i.e. coefficient weights $\min(8,65-k)$. With $u=g-p\langle p,g\rangle/\langle p,p\rangle$, the functional $\langle u,\cdot\rangle/\|u\|$ kills **all complex multiples of the patch**. The [replay](../checks/astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral_check.py#L572-L606) uses the three byte-pinned Round 3 Arb tables, not rounded singular values. Entries below have absolute display errors $<10^{-12}$ except the largest norm, error $<10^{-5}$.

|scale|$\|g\|$|$\|p\|$|$\|u\|$|$\|u\|/\|g\|$|
|---|---:|---:|---:|---:|
|3|3.272195167640|3.407443360567|0.912797269407|0.278955631508|
|4|98.605312990463|4677987021.561116|98.605312980830|0.999999999902|

Thus even a nonzero polar correction with $|\langle u,e\rangle|<\|u\|^2$ preserves separation. The sufficient ball $\|e\|<\|u\|$ is **sharp for arbitrary signed perturbations**: $e=-u$ puts the answer on the line. This does not assume the full correction is small or that an extremal perturbation can be realized by Artin poles. The scale-4 **shape** is far more robust in this metric than an estimate based only on the smallest singular value. It is a different statistic from the earlier $27490$ ratio.

### 6.2 An actual window with no polar assumption

[computed/derived] Rather than extrapolate $e$, compare the two full cusps on $I=[\log80000-10^{-8},\log80000+10^{-8}]$, a window **past** the common split. The common prefix cancels algebraically. Up to $2M$ the only possible differences are primes $p>M$: a larger unpatched prime times any cofactor $\ge2$ lies beyond that range. The patch prime trace is zero there. The [direct calculation](../checks/astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral_check.py#L532-L570) extends the lift by GP factorization and the oriented $-2\det(P I+TB)$ chart through four million; **134,213** additional primes. On the 714-prime overlap the packet coordinates are $(x+y,-y)$ from the chart coordinates $(x,y)$, not $(x,y)$ (only 417 would agree without conjugating). The extended table including overlap has SHA-256 `c9f469d8f689ce41a11e43004f90939cdc14c16931f321a0cb10ab0d9ecf6f89`.

For the difference $\Delta F=F_{\rm true}-F_{\rm patch}$ set

$$Z(x)=\frac{e^{50}}{4M(1/80000)^3}\Delta F(x).$$

The same enclosure holds if $\Delta F(x)$ is replaced by $\Delta F(x)-W e^{-3(x-x_0)}\overline{\Delta F(2x_0-x)}$, i.e. applying the **same** reflection diagnostic to both inputs, not claiming a functional equation for the patch. Uniformly throughout $I$,

$$\Re Z\in -4.063\pm0.0003,\qquad \Im Z\in 7.565\pm0.0003.$$

For example the unscaled scale-4 first-row integral of either difference over $I$ is $(1.1059-2.0591i)10^{-35}$ with component errors below $8\cdot10^{-40}$. This is a signed **window** measurement, not a resolution of the high-index full singular spectrum.

[Error audit](../checks/astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral_check.py#L608-L635): evaluate $e^zK_0(z)/\sqrt{\pi/(2z)}$ to 12 terms with ratio $-(2k+1)^2/(8(k+1)z)$ and remainder at most the magnitude of the next term. This follows by Taylor's integral remainder for $(1+t/(2z))^{-1/2}$ against $e^{-t}t^{-1/2}/\sqrt\pi$. For the unknown difference use $|\Delta a_n|\le2d_2(n)\le2n$ and $K_0(z)\le e^{-z}\sqrt{\pi/(2z)}$, giving before the factor $(80000h)^3$ a cost at most

$$\frac2M\sqrt{\frac\pi{4Lh}} e^{50-2Lh}\left(\frac{L^2}{1-r}+\frac{2Lr}{(1-r)^2}+\frac{r(1+r)}{(1-r)^3}\right),\qquad r=e^{-2h},\quad L=2M.$$

Use the same bound at the reflected location from $L=M$ with the reflection and $h^3$ multipliers. The combined omitted cost before the final scale factor is below $1.6\cdot10^{-11}$. Most displayed uncertainty is variation on the interval. Thus this is an unconditional distinction even if the genuine function has poles. The high dynamic range, extra prime data and chosen localization are real costs; this is not a generic test of automorphy.

## 7. Replay scope and List A

**[computed]** All scientific runs used the assigned remote worker, Python 3.12, python-flint 0.9, SymPy, GP, and C++17 with OpenMP. From a fresh private output directory with the [standalone script](../checks/astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral_check.py), the authenticated packet directory and the three Round 3 receipts in a directory of their own, use:

```sh
OMP_NUM_THREADS=4 python -B -u "$CHECKER" "$PACKET" "$R3" --selftest
```

The names in the packet are `prime_traces.csv`, `a0.i32`, `a1.i32`; the three signed receipts are `patch2.json`, `cusp2.json`, `mirror1.json`. Add `--dense "$R2"` to use the existing dense streams below twelve billion and also check the 16 earlier moment columns. `--part transport`, `degree6`, `degree10` or `spectral` isolates one stage. Use a private directory, not untrusted compiler outputs. A cold run without `--dense` rebuilds all prime shards. The actual run used `--dense`, the new prime extension, and the corrected-width integer generation; the final all-stage replay used the eight pinned integer checkpoints and GP extension, recomputed the mesh, contours, minima and diagnostics, and exited **0**, **26/26** negative controls rejected. Final replay stdout SHA-256 `459b6b92db9579d1d171f967a0e69b032afd5184a5695922c38a27dfce1136a3`. The arithmetic chart and data pins are shared prior inputs, not claimed as independent rediscoveries. Finite Fourier, CRT and jet controls exercise the formulas, not the infinite large-sieve argument.

**List A — open.**

1. No escape proof here for $\beta\le13/15$; in particular no critical-line nontransport theorem. Beyond the current support breakpoint one needs a better restricted Gram estimate, a sharper joint-pole count, or a different signal. The primary priority is to beat the $s^{3/4}$ loss on **the actual supported twist frequencies**, not by assuming random phases. Coincident orders alone give no such estimate.
2. No unconditional evaluation or sign for $Q_s'(1/2)$; the sharp minimum is for the stated absolute envelope and fixed smoothing only. No statement that nonvanishing is true. No calibrated bound on the full polar vector in §6.1, and no claim that §6.2 resolves the full unwindowed spectrum.
3. The two-prime result and its combination with the Booker expansion need independent review, as do the spin signs, curved-contour majorant and interval normalization. No formal archive result or universal anchor closure is claimed. **Gate C 0/6.**

Digest convention: verifier literal. For either Markdown file zero only the two 64-hex digest fields on the `report` and `inbox` lines before hashing the LF UTF-8 bytes. The handback supplies the three literal digests.

```yaml
completion_record:
  proved: "For every even binary icosahedral doublet pole with beta > 13/15, including a fixed twist, both one-sided escape limsups hold for all nu > 0 via a two-prime jet discrepancy bound. Certified 41959 spin-six derivatives and a localized full matched-patch separation."
  open_assumptions: "Critical-line transport, the global polar budget, the unwindowed high spectrum and the degree-ten spin central order remain open."
  refuted: "Single-prime transport plus finite-order Euler matching does not force holomorphy; a tail-only horizon does not guarantee nonvanishing."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — sparse two-prime Fourier rows replace the need for a zero-free twist modulus."
  audit_needed: "Independently check the two-direction norm recursion, ramified Fourier support, Booker normalization, curved tail and signed spectral window."
  next_attack: "Beat the sparse autocorrelation loss on the actual simultaneous G and VH twist-pole supports."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral.md 38d6fd8fd6a33a3a9f472f063e3ccd29c66fed13d888386e39b280bd1144e961"
    verifier: "attacks/checks/astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral_check.py 756ebb3e692d9d4aeec7c16d2e7dc1bf19bc9980347076eebb9e8bfa348a630e"
    inbox: "wiki/inbox/20261212-182827_astra63-w20_r4-twist-sieve-41959-spectral_d71b.md 11200d59b954a351de7d7d461b6ab9431c4185b49972e089dd56d02280165fde"
```
