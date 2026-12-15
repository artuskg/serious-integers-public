# Duel 2 · OBS-W2-SIGN · Prover · A limit and a necessary prime correlation

**Scope.** Frozen blind first pass on revision 2, rows 4 and 10 (ANCHOR-ARTIN, ANCHOR-DED), base `b0ebb4cb`. One lineage `[unchecked]` throughout the new work. `exec: false`.
**Limit.** I obtain an ordinary limit for both genuine expressions and a counterexample to forcing its positivity by local signs and progression estimates. The actual sign and positive attainment remain open. No award claimed. Gate C and D deltas each 0/6 anchors, 0/41 files.

## 1. LOAD-BEARING PROVED

### Statement and inputs

[theorem | unchecked | instance] Use either binary icosahedral doublet of CP-W2-105 (field and lift G, P), $Q=1762$, $N=Q^2$. The real multiplicative coefficients vanish on bad multiples and have good factors $(1-a_p z+z^2)^{-1}$ with unit roots.
Let $w\ge0$ be smooth of compact support in $(0,\infty)$, at least one on $[1/2,1]$, $W_0=\int w(y)dy/y$. Write $b_a=d_aW_0=\pi R_{aa}(1)\mathfrak A_{aa}(1)W_0$ with the primitive omissions in CP-W2-155.
For $x=6/5$, in fact every fixed $x>0$, and the CP-W2-182 cutoffs including $R=\exp(\lambda(\log X)^{1/3})$ with sufficiently small fixed $\lambda>0$, I get
$$
 \lim_{X\to\infty}\mathcal V_x(X)/W_0=\lim_{X\to\infty}\mathcal K_x(X)/W_0
      =s_a\in(-d_a,d_a].                                                     \tag{A}
$$
The same real $s_a$ works for all those heights and windows. If $s_a\ne0$, some **fixed** trivial-character cuspidal Hecke system $b$ at level $M=N r^2$, $r$ squarefree prime to $Q$, satisfies
$$
              \sum_{p\nmid M}(a_p-b_p)^2/p<\infty.                           \tag{B}
$$
Allow all rotation weights. There is at most one such system up to agreement outside the levels. Below, (H) expresses the limit through finitely many level projections with an explicit tail bound. (B) alone is only necessary for nonzero signed mass.

Here and below CP numbers are CP-W2 in `attacks/persistent/astra63_phase2_unified_lab/` at the base. Use the repaired endpoint 182:14–86 and the audit in `55d34216`, ACTIVE_ERRATA:410. The obstruction baseline stays `none`. Use $\tau(\psi)=\sum_{u\bmod m}\psi(u)e^{2\pi i u/m}$, $W_\psi=\psi(N)\tau(\psi)^2/m$ and sum over primitive even characters. Put
$$
 P(u+iy)=\sqrt y\sum_{n\ge1}a_n K_0(2\pi ny)\cos(2\pi nu),\qquad
 U_\psi(x)=4\sqrt{x/(Qm)}\sum_{n\ge1}a_n\psi(n)K_0(2\pi nx/(Qm)),
$$
$$
 C_X=\sum_{(m,Q)=1}\frac{w(m/X)}{m^2}
        \sum_{\psi\bmod m}^{*,+}\frac{\psi(N)\tau(\psi)^2}{m}
                     \overline{U_\psi(x)U_\psi(1/x)} .                       \tag{C}
$$
The two arithmetic sums use $n=uv>X^2/R^2$. In (1) keep $X/R<|k|<2XR$, $D=Nk^2-4\sigma d^2 n=t z^2$ with $|D|>X^2/R^2$, $t\ne1$ signed squarefree, $1\le z<X^{1/2-1/10000}$. In (3) keep all $1\le h\le R$ coprime to $mQ$ jointly and all $(n,Q)=1$ after masking $a\in\Omega_m^\sigma$. Use the exact smooth factors of 182, with the odd-valuation correction of 157.
Both (1) and (3) of 182 equal (C) up to any inverse log power by subtracting the two signs in (4), since conjugate characters pair into a real sum. This works **before** estimating a single shift. No truncation of $t$ at large $z$, new sieve or change of $h$ weights occurs below.
The proof uses 152(1) for fixed-period cancellation and 155 for $\sum_{n\le Y} a_n^2\sim c_a Y$ and smooth boundary values of $(s-1)\sum a_n^2/n^s$ on $\Re s=1$, also after finite prime deletions. At prime level $\sum_{p\le Y}a_p^2=\operatorname{Li}(Y)+O_D(Y/\log^D Y)$ for each $D$ by fixed-field Chebotarev.

### Fixed cuspidal tests, with the analytic input made explicit

[theorem | unchecked | class] Work at any fixed $\Gamma_0(M)$, $N\mid M$, with probability Haar on the quotient of $G=\mathrm{PSL}_2(\mathbb R)$. Write $n_u z=z+u$, $A_y z=yz$, $S z=-1/z$, $w_B z=-1/(Bz)$, $R_g f(h)=f(hg)$, $S_jf(h)=f(A_jh)$.
Use Selberg's discrete cuspidal spectral theorem at fixed level, decomposing into smooth rapidly decreasing rotation types and simultaneous eigenfunctions of the commuting self-adjoint good Hecke operators. No assumption about the spectrum containing the doublet is made.
For such a test $f$ let $f_l(y)$ denote its Fourier coefficients on $n_u A_y$. Write $b_p$ for the eigenvalue of $p^{-1/2}(\sum_{j\bmod p} f(A_{1/p}n_j\,\cdot)+S_p f)$. Then
$$
 f_{\pm rn}(y)=b_n n^{-1/2} f_{\pm r}(ny),\quad (n,M)=1,\quad r\mid M^\infty,
$$
where $b$ is multiplicative with factors $(1-b_p z+z^2)^{-1}$. This follows by comparing coefficients at each prime, including the slot $p\mid l$.

Here is a short justification of the Rankin facts needed for these auxiliary tests. For any smooth rapidly decreasing $F$ with rapidly decreasing right derivatives at fixed level,
$$
 \int_0^1 F(n_u A_y)\,du=\int F+O_F(\sqrt y\log^2(2/y)),\quad 0<y\le1.
$$
Indeed periodize $\Phi(g)=F(g)Y(g)^6/E(g)$ where $Y(g)=\Im(gi)$ and $E$ is the sum of $Y^6$ over translation cosets in $\Gamma_0(M)$. The latter converges by the lattice sum, each right derivative is $O(E)$, and $1/E$ grows at most polynomially at each cusp by the identity term in a cusp chart.
Thus the $u$ Fourier coefficients of $\Phi(n_u A_v k)$ and their first log-height derivatives are $\ll(1+|n|)^{-3}\min(1,v^2)$ by three integrations by parts, each horizontal derivative costing $O(1/v)$ at small $v$.
The identity row costs $O(y^6)$. For bottom row $(c,d)$, $c>0$, $M\mid c$, unfold $d$ modulo $c$ by $z=(u+d/c)/y$. The new coordinates are $\bar d/c-zv$, $v=(c^2y(1+z^2))^{-1}$, rotation depending only on $z$, with measure $y\,dz$.
Nonzero modes cost a Ramanujan sum $\le(n,c)$ in magnitude, so at fixed $z$ the sum before $y\,dz$ costs $O(\min(T,T^4))$ with $T=(y(1+z^2))^{-1/2}$.
For mode zero replace $\sum_{M\mid c,\ c\le t}\varphi(c)$ by $c_M' t^2+O_M(t\log(2t))$ for $t\ge1$ by Möbius inversion. The main integral scales as $T^2$, giving a constant after integration. Partial summation costs $O(T\log(2T))$ for $T\ge1$ and the sum and integral are $O(T^2)$ for $T<1$. Indeed $y\int_{T\ge1} T\,dz\ll\sqrt y\log(2/y)$ and $y\int_{T<1}T^2\,dz\ll\sqrt y$ as $y\downarrow0$. Ordinary expanding-period equidistribution identifies the constant.

For the selected eigenfunction pick a nonzero profile $f_{\pm r}$, available by the recurrence, cuspidality and rotation type. Average $f(A_{1/r} n_j g)$ over $j\bmod r$, then remove frequencies divisible by each $p\mid M$ by subtracting the mean over left $n_{j/p}$. These are rapid functions on some $\Gamma_0(L)$ with the same prime support. Indeed for the first average right multiplication permutes $j$ by $j'\equiv(b+jd)/(a+jc)\pmod r$ for matrices with $Mr\mid c$, and each second average works on multiplying the level by $p^2$. These finite rational substitutions preserve cusp decay because they map rational cusps to rational cusps.
Right convolution along $n_t$ with a Schwartz kernel now multiplies frequency $l$ by any smooth compact cutoff in $ly$ away from zero. Rapid decay persists since translations and derivative costs grow at most polynomially in $t$ in cusp height comparisons. Thus one can realize just the selected sign with coefficients $b_n n^{-1/2}h(ny)$ on $(n,M)=1$ for any smooth $h$ supported in a small interval where $f_{\pm r}(v/r)\ne0$, by division there.
Apply the period estimate to its squared modulus. Mellin integration in $dy/y$ against $y^{s-1}$ gives
$$
    F_{bb}(s)\int |h(v)|^2 v^{s-1}dv/v,\qquad
    F_{ab}(s):=\sum_{(n,M)=1}a_n b_n n^{-s}
$$
with analogous subscripts. The period vanishes for large $y$. Its Mellin integral has just the mean pole for $\Re s>1/2$ by the rate above. Choosing narrow support so the profile integral is nonzero at each chosen ordinate proves $F_{bb}$ regular on $\Re s=1$ except a simple pole of positive residue $c_b$ at one. Tonelli first gives convergence for real $s>1$, hence absolute convergence throughout the open half-plane. The same pole assertion holds with any further finite prime deletions since frequency one remains. Hence the local square series converge at $1/p$ by taking ratios, and the good Satake roots have moduli $<\sqrt p$. Wiener–Ikehara gives the linear square mean. In the mixed mean below residues always omit the indicated primes.

### A mixed mean at ordinary scales

[theorem | unchecked | class] For every such $b$, as $t\to\infty$ in the ordinary sense, the following holds vaguely on the line. Write $L_{ab,p}(z)=\sum_{\nu\ge0}a_{p^\nu}b_{p^\nu}z^\nu$ and use $c_a,c_b$ with $M$ omitted.
$$
 \sum_{(n,M)=1}\frac{a_n b_n}n\delta_{\log n-t}\ \longrightarrow\
 \sqrt{c_a c_b}\prod_{p\nmid M}
    \frac{L_{ab,p}(1/p)}{\sqrt{L_{aa,p}(1/p)L_{bb,p}(1/p)}}\,dv.            \tag{D}
$$
The product is positive exactly in (B). The proof matters here since a logarithmic mean alone does not evaluate (C).

First suppose (B) holds. At a good prime put $u=a_p,v=b_p$ and
$D(u,v)=(1-z^2)^2-z(1-z)^2uv+z^2(u-v)^2$. Multiplying the two geometric differences gives $L_{ab,p}=(1-z^2)/D(u,v)$, positive at $z=1/p$. The normalized product in (D), evaluated at $p^{-s}$ with square roots continued from zero, is a Dirichlet series $H(s)$ absolutely convergent at one.
Indeed $v/\sqrt p\to0$ and the local factor squared minus one is
$$
 -\frac{(u-v)^2}{D(u,v)^2}
 [ (1-z^2)^2 z(1-z)^2+2z^2((1-z^2)^2-z(1-z)^2uv)+z^4(u-v)^2 ] .
$$
Its absolute power-series norm at $1/p$ is $O((u-v)^2/p)$ for large $p$ by geometric inversion. Take the binomial series there. Each fixed prime is regular on a larger disk by the root bounds. This proves positivity as well.

For $\Re s>1$, $F_{ab}=H\sqrt{F_{aa}F_{bb}}$ with positive branch on the real axis. After subtracting $\sqrt{c_a c_b}/(s-1)$ from the square root, the remainder has locally bounded boundary values by the diagonal regularity. At a boundary zero the modulus tends to zero for the root, elsewhere choose a local branch. Interior branches exist by the absolutely convergent nonvanishing Euler factors.
Test against a Schwartz function with compact smooth Fourier support. Damp by $n^{-\delta}$, invert on $1+\delta$, then send $\delta\downarrow0$. The remainder tends to zero as $t\to\infty$ by dominated convergence on the compact band and Riemann–Lebesgue. The pole times $H$ gives the translate of Lebesgue measure on $[0,\infty)$ convolved with the finite measure of the coefficients of $H$ divided by their index at the log indices. This gives (D). All unit-interval variations are bounded by the two square means, so smooth Fourier cutoffs approximate compact smooth tests in Schwartz norms and yield vague convergence.

Now suppose (B) fails. Divide the left measure by $\sqrt{c_a c_b}$. On any sequence take simultaneous vague limits with all finite sets $E$ of additional good primes deleted, normalizing each by its own residues. Each limit $\nu_E$ has density bounded by one by Cauchy against positive tests and the two square means. Factoring the $E$-parts gives
$$
 \nu_\varnothing=(*_{p\in E}K_p)*\nu_E,\qquad
 K_p=\frac{\sum_{j\ge0}a_{p^j}b_{p^j}p^{-j}\delta_{j\log p}}
                  {\sqrt{L_{aa,p}(1/p)L_{bb,p}(1/p)}}.                      \tag{E}
$$
Truncation for each fixed $E$ is justified by the uniform unit-interval bounds and finite total variations. Write $m_p=\|K_p\|_{\rm TV}\le1$. If $\prod m_p=0$ we are done.
Otherwise $\sum_p(1-m_p)<\infty$. Twice each loss is the squared distance between the two unit vectors of absolute local coefficients weighted by $p^{-j/2}$. Coordinates zero and one give $L_{bb,p}(1/p)\to1$ and $\sum_p(|a_p|-|b_p|)^2/p<\infty$ (use coordinate zero to remove the normalization on the bounded $a_p$).

We show that $\nu_\varnothing$ is translation invariant. Fix $\Delta>0$ and a small $0<\eta<\Delta/2$. In disjoint blocks starting at $u=3k\Delta$ take primes with logs in $[u,u+\eta]$ and $[u+\Delta,u+\Delta+\eta]$.
Each bin has $\sum a_p^2/p\sim\eta/u$. Discard primes with $|b_p|<|a_p|/2$ or $|b_p|>2|a_p|$. The total lost $a_p^2/p$ is finite, so blocks retaining at least $\eta/(2u)$ in **both** bins have divergent $\sum 1/u$.
Use in (E) just retained primes in such blocks. In each block convolution the atoms selecting exponent one at exactly one prime and zero elsewhere have absolute weight $\gg\eta/u$ in each bin. Indeed the product of all zero-coordinate factors is $1-o(1)$ since the retained traces are bounded and $\sum 1/p=O_\Delta(1/u)$.

Regard each signed kernel as sampling an atom with its absolute weight and returning its sign, returning zero for unused probability. In each bin restrict to a majority sign by weight. Extract equal submasses in the two bins as a fair coin, with total probability $\gg\eta/u$. Pass to blocks of one fixed ratio of the two signs with divergent probability sum.
For any fixed $J$, using sufficiently many independent blocks makes the probability of fewer than $J$ coins arbitrarily small by the variance bound. Condition on which blocks gave coins and on all other outcomes. In the first $J$ coins replace the two locations by their bin starts at total translation cost $\le J\eta$.
For a smooth compact test $\phi$ paired with the remaining bounded density the cost is $\le J\eta\|\phi'\|_1$. The resulting signed binomial weights have sign proportional to $(\pm1)^j$ at displacement $j\Delta$. Translating by $2\Delta$ changes the signed measure in total variation by $O(J^{-1/2})$ by unimodality and the maximal binomial mass. Thus the translation difference tested on $\phi$ is bounded by
$2J\eta\|\phi'\|_1+O(J^{-1/2})\|\phi\|_1$ after sending the failure probability to zero. Let $\eta\downarrow0$ then $J\to\infty$. All positive translations occur.

The constant density has magnitude at most $\prod_{p\in E}|K_p(\mathbb R)|$ by averaging (E) over long intervals, since a fixed shift changes a bounded average by $o(1)$. The two-coordinate Gram minor gives
$1-|K_p(\mathbb R)|^2\ge(a_p-b_p)^2/(p L_{aa,p}(1/p)L_{bb,p}(1/p))$.
The product therefore vanishes. This proves (D) without a mean-value hypothesis on signed primes.
In particular (B) is equivalent to $\lim_{u\downarrow0}u F_{ab}(1+u)>0$. Integrate translates of a smooth compact bump of integral one against $u e^{-ut}dt$ over $t\ge0$ and use bounded unit-interval variation. No meromorphic continuation of $F_{ab}$ is asserted.

Two passing systems agree at every common good prime. Delete the union of their bad primes, and form the two isolated-frequency tests above on a common level, choosing the same nonzero profile by right dilation to align the open intervals, and reflection if necessary. They remain eigenvectors at every common good prime. Indeed for coefficients of $f(n_u g)$ the recurrence reads $f_{pn}(A_{1/p}g)\sqrt p+\mathbf1_{p\mid n}f_{n/p}(A_pg)/\sqrt p=b_p f_n(g)$. The first average replaces $f_n(g)$ by $f_{rn}(A_{1/r}g)$, preserving that equation, and deleting frequencies at other primes preserves it too. Right convolution commutes with Hecke.
Their period pairing tends to a strictly positive number by the finite-distance proof of (D) applied to the two systems (both traces are $o(\sqrt p)$, sufficient for the series norm). Equidistribution and self-adjointness exclude distinct common good eigenvalues.

### From weak limits to primitive rows

Let $\mathcal T$ be the closure of the union of trivial-character $\Gamma_0(M)$ spaces, $N\mid M$, lifted with probability Haar. Let $\Pi_M$ denote the level projection. For the wave at height $1/Z$ test against $f(n_u A_{1/Z})$ by integration over one period. As $Z\to\infty$ its weak projection onto $\mathcal T$ is a **unique** vector $F_a$, independent of every fixed rescaling of $Z$.
Indeed take the weak maps of 045:59–78 on common principal covers. They live in the Hilbert completion over principal congruence covers, on which rational left substitutions are unitary by intersecting conjugate groups. Parseval and expanding-period equidistribution give the uniform bound $\sqrt{c_a}\|(h,h)\|_2$ for unomitted $c_a$, as in 045. Each fixed-level projection is cuspidal. In the compact periodization of 045:79–143 the constant term bound $O_B(\sqrt y(1+\log Z)^{-B})$ applies at each integral cusp, so every smoothed limit has zero constant term. Concentrate its smooth packet at $(s,\theta)=(0,\pi/2)$ with nonzero modulus bump there. By strong continuity the resulting vector is the right $S$ translate of the level projection up to a nonzero scalar. Cuspidality is closed and right invariant.
For the discrete tests above, put $h(v)=e^{v/2}K_0(2\pi e^v)/2$ on both signs. The pairing is the sum over $\pm$ and $r\mid M^\infty$ of
$$
 \frac{a_r}{\sqrt r}\sum_{(n,M)=1}\frac{a_n b_n}{n}
       h(\log(rn/Z))\,\overline{f_{\pm r}(n/Z)} .                           \tag{F}
$$
First truncate $h$ smoothly in log scale by Parseval and the linear square mean. For compact profiles the squared wave tail at $r>R_0$ is $O_h(\sum_{r>R_0,\ r\mid M^\infty}\tau(r)^2/r)=o(1)$ by that mean. Test norms are bounded. Thus (D) evaluates (F) by replacing the sum measure by its limiting density in $v=\log(rn/Z)$, with argument $e^v/r$ in $f$. This proves uniqueness and vanishing of $\Pi_M F_a$ unless (B) holds at $M$.
Conversely a passing test at any such $M$ makes $F_a\ne0$ on the tower. Choose the isolated sign profile above nonnegative and nonzero. Its period pairing with the wave is strictly positive in the limit by (D) and positivity of $K_0$. This separates existence of a weak component from the sign of its reflected pairing.

Write $t=x/Q,t'=1/(Qx)$ and $P_t(r;m)=P(r/m+it/m)$. The primitive orthogonal projection on $U(m)=(\mathbb Z/m)^\times$ is the product of $1-E_p$ over $p\mid m$, where $E_p$ averages fibers modulo $m/p$. For $s=-\overline{Nr}\bmod m$, inversion preserves fibers. By the primitive Gauss transform, (C) has inner sum
$16\varphi(m)/m$ times the counting pairing of the projected $P_t(r;m)$ with $P_{t'}(s;m)$, conjugating the first wave. Indeed the transforms with $\bar\psi(r)$ are $\tau(\bar\psi)U_\psi(x)/4$ and $\psi(N)\tau(\psi)\overline{U_\psi(1/x)}/4$. Odd rows vanish.

Fix $Y\ge2$, $D_Y=\prod_{p\le Y,p\nmid Q}p$. Keep only projector factors with $p\le Y$ and replace $\varphi(m)/m$ by $\rho_Y(m)=\prod_{p\mid(m,D_Y)}(1-1/p)$. Call the result $C_{X,Y}$. Set
$$
 B_t=\sqrt{t\sup_{z\ge1}z^{-1}\sum_{n\le z}a_n^2}
       \sum_{i\in\mathbb Z}\sqrt{2^i(1+2^i)}K_0(\pi t2^i).
$$
On all residues $\|P_t\|_2\le B_t\sqrt m$ by grouping $2^{i-1}<n/m\le2^i$ modulo $m$ with multiplicity at most $1+2^i$. The part $p\mid n$ gains $\sqrt{10/p}$ by $a_{pj}=a_pa_j-a_{j/p}$. On units $\|E_pP_t\|_2\le8B_t\sqrt{m/p}$ since a complete average retains this part, and for $p\parallel m$ one multiplies by $p/(p-1)$ and subtracts the missing lift divided by $p-1$, costing at most $B_t\sqrt{m/(p-1)}$ extra.
The discarded orthogonal projection is dominated by $\sum_{p>Y,p\mid m}E_p$. Bounding both projected norms and the change of scalar gives
$$
 \limsup_X |C_X-C_{X,Y}|/W_0\le1040 B_tB_{t'}\sum_{p>Y}p^{-2},               \tag{G}
$$
since $16(64+1)=1040$ and $\sum_{m:\,p\mid m}w(m/X)/m$ for fixed $p$ (dropping $(m,Q)=1$ for this upper bound) tends to $W_0/p$ and is $O_w(1/p)$.

### Explicit signed formula with a shrinking error

For $e\mid D_Y$, write $m=ed$. The product of $E_p$ for $p\mid e$ averages over the fibers above $U(d)$. Sum the direct wave over one such fiber above $r$. For each $\ell\mid e$ coprime to $d$ inclusion-exclusion removes multiples of $\ell$ with weight $\mu(\ell)$. The $k=e/\ell$ lifts divisible by $\ell$ keep just frequencies $kn$ with phase $n\bar\ell r/d$ in turns. Expanding $a_{kn}=\sum_{j\mid(k,n)}\mu(j)a_{k/j}a_{n/j}$ gives the fiber sum
$$
 \sum_{\ell\mid e,\ (\ell,d)=1}\sum_{j\mid e/\ell}
   c_e(\ell,j) P\left(j\left(\bar\ell r/d+i t/(\ell d)\right)\right),
 \qquad c_e(\ell,j)=\mu(\ell)\mu(j)a_{e/(\ell j)}\sqrt{e/(\ell j)} .
$$
Use primed indices on the opposite side. The new residues $u=\bar\ell r,v=\bar\ell' s$ obey $Buv=-1\bmod d$ with $B=N\ell\ell'$. The base heights multiply to $1/(Bd^2)$.
The pairing divides the product of fiber sums by the fiber size. Its reciprocal is $\varphi(d)/\varphi(ed)$, turning $\rho_Y(ed)/(ed)^2$ into $\rho_Y(d)/(e^3d^2)$. Expand $\rho_Y(d)=\sum_{b\mid D_Y}\nu_b\mathbf1_{(b,d)=1}$ with $\nu_b=b^{-1}\prod_{p\mid D_Y/b}(1-1/p)$.
Set $M=[B,b]$ (lcm), $\alpha_M=(6/\pi^2)\prod_{p\mid M}(1+1/p)^{-1}$ and $\mathcal W_B f(g)=f(w_Bg)$. With inner product linear first,
$$
 \boxed{Z_Y:=\lim_X C_{X,Y}/W_0=
 16\sum_{e\mid D_Y}\frac{\mu(e)}{e^3}
 \sum_{\ell j\mid e,\ \ell'j'\mid e} c_e(\ell,j)c_e(\ell',j')
 \sum_{b\mid D_Y}\nu_b \alpha_M
   \langle \mathcal W_B S_{j'} F_a,\Pi_M R_S S_j F_a\rangle .}             \tag{H}
$$

Here are details on using 045(4) without multiplying weak limits. Partition $w(ed/X)$ smoothly into pieces of log width $\delta$, with center $d_0$ proportional to $X$ on each. Freeze the base heights at $1/Z,Z/(Bd^2)$ where $Z=\ell d_0/t$. For a nonnegative partition of unity the total cost is $O_Y(\delta)$ by the same residue bound as in (G) with one log derivative (use $|zK_0'(z)|$ on dyads), since both log changes are $\le\delta$. For $P(jz)$ the multiplicity bound uses $1+j2^i$ instead.
Apply the compact period pairing of 045(4) with both lengths and modulus reference $Z$, level $M$, inversion parameter $B$, point filter, character and sign one. Its contribution for weight $\Phi(\log(d/Z))$ is $\alpha_M\int\Phi$ times the displayed inner product. Specifically, the direct limit is rotated by $S$, and the opposite frame uses the fixed height shift $2\log(d/Z)+\log B$. To see the frame change, take $\gamma$ with first row $(d,-u)$, lower left $-Bv$ and $M/B\mid v$. A displacement $z$ at $u/d$ becomes $-1/(Bd^2 z)$ at $v/d$ after $\gamma$ and Fricke. The lifts of $v$ unfold the opposite period $M/B$. In 045:125–154 one periodizes the first displaced wave against a smooth packet, pairs its strong Sobolev limit with the weak opposite wave by the trace bound and returns to the vertical displacement by equicontinuity.
The mass factor follows from $2B(M/B)/(\pi \alpha_M)=\operatorname{vol}(\Gamma_0(M)\backslash G)$ with unnormalized modular area.
The fixed dilations require only the pairing proof there. In the packet insert frequencies $jn$ instead of $n$, shifting the profile by $\log j$. In the cusp estimate at principal level $K$ the divisor condition $h_0\mid nK$ becomes $h_0\mid jnK$. With $l=h_0/(h_0,jK)$ one still has $h_0/l\le jK$, and after $n=ln'$ the residual phase is periodic modulo $K$. Thus the same recurrence and fixed-period estimate give compactness. The trace estimate permits pairing with the weak second wave. Equicontinuity persists by the same spacing estimate with lengths multiplied by fixed $j,j'$. Fixed dilation on the orbit itself changes variable to $ju$ and length to $Z/j$, hence gives $S_j$ on the weak vector from that length.

Only the $\mathcal T$ projections enter. Indeed pull a level test back by either substitution, using the inverse substitution on the test. It is invariant by matrices with $u_0\mid b_\gamma,v_0\mid c_\gamma$ for some positive integers $u_0,v_0$, since the matrices are diagonal or anti-diagonal. The weak vector has period one. Averaging the test over left $n_i$ modulo $u_0$ puts it at level $[N,u_0,v_0]$ by the same permutation as above. This removes all dependence on subsequences or fixed height shifts by (F). Summing the piece integrals gives $W_0$, then let $\delta\downarrow0$.
In particular for the **direct** test one can take $u_0=j,v_0=M$, so a nonzero term requires a nonzero projection at a level dividing $N D_Y^2$. This proves (B) on lifting to that level, since (F) still applies there. By (G) the $Z_Y$ converge to $s_a$ with the same tail bound, proving (A) with the strict endpoint from 182(5).

### What the two monomial pieces must do

[implication | unchecked | instance] For a passing system set $H_u=\log(1/u)$, $u\downarrow0$. At good primes write $a_p=T_{12}(p)-T_{10}(p)$ from 152(2), using the appropriately oriented faithful character. Then
$$
 \sum_{p\nmid M}\frac{b_p(T_{12}(p)-T_{10}(p))}{p^{1+u}}
       =H_u+O(1),\qquad
 \frac1{H_u}\sum_{p\nmid M}\frac{b_p(T_{12}(p),T_{10}(p))}{p^{1+u}}\to(1,0).
$$
Indeed (B) implies $\sum b_p^4/p^2<\infty$ by boundedness of $a_p$ and summability of the squared differences divided by $p$. Thus $\log F_{bb}(1+u)=\sum b_p^2/p^{1+u}+O(1)$ by the local formula, giving $H_u+O(1)$, as for $a$. Subtract the distance. In the second assertion replacing $b_p$ by $a_p$ costs $O(\sqrt{H_u})$ before division by Cauchy. The center contributes $20/60$ to $\langle A,T_{10}\rangle$, projective order three contributes $-1/3$, and all other terms vanish. Then $\langle A,T_{12}\rangle=1$ by $\|A\|^2=1$. Fixed-field Chebotarev gives the limits.
This tests a **mixed** correlation. Induction gives a quotient of Hecke functions over the two subfields. Subtracting their Dirichlet coefficients is invalid. At a completely split prime the degree-two local coefficient at $p^2$ is $3$, while $78-55=23$.

### Guardrail 2 and the sign

- **Satisfier.** The discriminant-229 cubic has $(a_p,\det)=(2,1),(0,-1),(-1,1)$ on the three good types, hence squared prime mean one. With $Q=\sqrt{229}$ and the required extra $(229/m)$ in (C) on odd $m$ prime to 229, quadratic lattice Poisson gives $U_\psi(x)=W_\psi\overline{U_\psi(1/x)}$ by 122(1). The cross equals the direct square exactly and reaches its own $+b_a$ by the direct mean. For the direct mean, the proof of 154 uses the same free-factor bound, here from the nonreal cubic class character of $\mathbb Q(\sqrt{229})$. The cyclic cubic extension is disjoint over that quadratic base from cyclotomic extensions pulled back from $\mathbb Q$ since the splitting group is $S_3$ with abelianization $C_2$. Thus 152's prime proof applies, and 155 uses the cubic square factors and omissions. The determinant-one Hecke formula above is specific to the binary input.
- **Excluded virtual input.** $V_5=\chi_6-\chi_{4g}$ gives $\kappa=2$ and a direct term growing as $d_V W_0\log X$ by 155(1). Thus (G)'s fixed square-mean bound fails. Its macroscopic finite loss in 145 is a separate control.
- **Excluded sign.** Let $\xi=(\cdot/881)$. Replacing $a_n$ by $\xi(n)a_n$ preserves every square and the conductor. In (B) the candidate can be twisted too. Indeed after isolating frequencies as above, averaging left $n_{h/881}$ with weights $\xi(h)/\tau(\xi)$ multiplies coefficients by $\xi(n)$, preserves trivial character at a sufficiently divisible level and twists good eigenvalues by the recurrence in the proof of uniqueness. Applying twice restores all frequencies prime to 881. Thus absence of any passing system across all levels transfers both ways. The twisted prime bound follows by splitting progressions modulo the lcm with 881, so the two-cut transfer below applies unchanged. The two prime sequences themselves have $1/p$-weighted squared distance $\sim 2\log\log Y$ through $Y$ by disjointness of the perfect binary field and the quadratic field.
- At both ramified primes the inducing cubic residue character is trivial on base scalars, uniformizer value $-1$. The trace-zero line contributes Gauss sign $+1$, hence local constants $-1,-1$. At 881 the norm twist is quadratic on $\mathbb F_{881^2}^\times$, still trivial on scalars, but equals $(-1)^{(881+1)/2}=-1$ on that line. Summing scalars gives $p-1$ on it and $-1$ elsewhere, hence the Gauss sum changes from $881$ to $-881$. At 2 the unramified twist contributes $\xi(2)^2=1$. Global $+1$ becomes $-1$.
- **Exact edge pairing.** If either wave has its full laws, the other is the above translation sum on the plane. It stays cuspidal of level $N$ since $881^2\mid N$ and $h'\equiv d_\gamma^2 h\bmod881$ permutes the translates preserving $\xi$. Its Mellin transform is entire by cusp decay at both ends. The meromorphic Artin functional equation and Mellin uniqueness give the appropriate Fricke sign on the imaginary axis, hence everywhere by evenness (zero normal derivative) and analytic uniqueness for the Laplace equation. Thus the two edges occur together with opposite signs. Without attainment the root calculation only excludes the wrong edge by 182's rigidity. No intermediate sign rule follows here.
- **Small modulus.** At $m=5$, the $e=5,d=1$ lift is $\sqrt5 a_5P(5iy)-P(25iy)-P(iy)$ at height $y=t/5$ by the displayed fiber formula. This subtracts the missing zero residue. At $m=9,e=3$ each fiber has all three lifts and no $\ell=3$ subtraction. Independently $k=d=\sigma=1,n=7$ in the local kernel of 182(1) before cutting gives $v_3(D)=1$, $B_9/9=-2/3$ by 157(1).

## 2. CONDITIONAL / PARTIAL / NUMERIC

[equivalence | unchecked | instance] For the actual $a$, a positive signed lower bound is equivalent to finding **one** $Y$ with
$$
             Z_Y>1040 B_t B_{t'}\sum_{p>Y}p^{-2}.
$$
This follows in both directions from (G)–(H). It would give the difference times $W_0$ as a lower bound. The test still needs infinite prime data for fixed-level systems. I have neither a passing $b$ for the genuine labels nor a proof excluding all of them. The next test is (B) for one fixed cuspidal system. It does not settle the sign of (H).
The rival $s_a=0$ survives. Attaining $s_a=d_a$ still requires the full signed value, equivalently the $(8/3)T d_aW_0$ benchmark and positive laws by 182. No finite $5\le m\le25$ observation is used as limiting evidence.

## 3. HUNCHES & UNEXPLORED BRIDGES

[conjecture | unchecked | instance] A possible way to use global reciprocity is to detect the residue of $F_{ab}$ using a cusp test and the **quotient** of the two induced local products simultaneously. A proof would have to use compatibility across primes beyond the separate progression bounds. Testing for a nonzero mixed residue comes before evaluating the rotation and Fricke pairing.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

### A fixed density-zero change can kill the whole signed limit

[counterexample | unchecked | class] Fix any finite prime prefix, the two bad local types and the infinite type. Outside the prefix at good primes independently multiply the lifted Frobenius by central $-I$ with probability $\theta_p=1/(4+\log\log p)$ and leave it unchanged otherwise. Write $\eta_p=\pm1$ for the sign and extend completely multiplicatively. This gives a **single** array $a'_n=\eta(n)a_n$ by the local recursion. It preserves every projective class, all prime-power squares, all $a_n^2$, the full direct Euler factors and $b_a$, and the local product of epsilon factors $+1$ (unramified factors contribute one). It also preserves the pointwise character identities of 152 at the modified classes, multiplying all the spin columns together by $\eta_p$ at primes.

Almost surely the changed primes have relative density zero by the bounded independent strong law. For each fixed real good system $b$, at every prime with $a_p\ne0$ the probability that $a'_p b_p\le0$ is at least $\theta_p$. The sum of the corresponding $a_p^2/p$ diverges almost surely. Indeed $\sum\theta_p a_p^2/p=\infty$ by the prime mean, while the centered sum has summable variances. Hence (B) fails. There are countably many systems by fixed-level cuspidal discreteness and countably many levels and weights, so this happens simultaneously for all of them and both orientations.

The progression estimate 152(3) persists. For each fixed integer $C>0$, the expected prime sum in every class modulo $q\le\exp(C\sqrt{\log y})$ has the factor $1-2\theta_p$ in the summand. Partial summation on $[\sqrt y,y]$ uses the old bound with $2C$ and bounded variation. Smaller primes cost $O(\sqrt y)$.
The centered sums are $O(y^{3/4})$ simultaneously for all such classes eventually by Hoeffding and the summable union bound $O(\exp(2C\sqrt{\log y}-c\sqrt y))$ over integer $y$ (enlarge $C$ for rounding). The proof from 152(3) to (1) now applies verbatim by largest-prime extraction. The separate induced prime bounds also persist by the same proof.

Here is the precise transfer to both cuts. In 154 the free $j$ sum and the small primitive conductors need only 152(1), and the diagonal of 155 is unchanged. The dual route 149, 175–178 uses the Hecke identity and divisor envelope. For the localized route, 153 uses 152(1) with $\prod_{p\mid n}p/(p+1)$, 161–162 use it on the longer factor with cofactor, and 165,169 use it at small conductors. The larger-conductor sieve in 169 uses the recurrence and envelope. Thus 170–173 and the cut restoration in 182:76–86 use no further lift data. Keep 157's mixed selectors and odd-valuation term throughout. Decrease $\lambda$ if needed.
Consequently (A)'s limit calculation applies to the modified arrays and gives
$$
          \mathcal K_{6/5}(X),\ \mathcal V_{6/5}(X)\longrightarrow0,\qquad
          D_X^\pm(6/5)\longrightarrow 2b_a .
$$
This refutes a positive lower bound from those local and free-factor data even with arbitrary finite agreement. The model cannot satisfy the claimed automorphic laws by the direct positive benchmark. It **does not** give a global Galois lift, genuine inducing Hecke characters realizing the changed Frobenius data, or a meromorphic functional equation. The retained product of local constants is only that product. This is no counterexample to Artin, Dedekind, or the genuine edge.

### A deterministic obstruction with explicit prime sets

[theorem | unchecked | class] Beyond the prefix, choose either even or odd integers $k$ and flip exactly the primes with
$$
             k\le\log p<k+1/\log(k+2).
$$
Among the original and these two fixed variants **at most one** can satisfy (B), hence at least two have zero cross limit. This avoids choosing signs using an unknown cusp spectrum.
Each flip set has relative density zero by the prime number theorem with classical error, summing the geometrically increasing counts through the last block. Each has divergent $\sum a_p^2/p$ by partial summation of the squared prime mean, giving $(1+o(1))/(k\log k)$ per selected block. Bound 152(3) persists by differencing $O(\log y)$ intervals above $\sqrt y$ and counting below it trivially. Thus the previous transfer applies.

In fact take any two such arrays differing on a density-zero prime set with divergent squared distance. Passing systems $b,c$ would have $\sum (b_p-c_p)^2/p^{1+u}=o(H_u)$ by partial summation, bounded input traces and (B), omitting both levels. Both fourth-power tails $\sum b_p^4/p^2,\sum c_p^4/p^2$ converge. The local formula and the two diagonal poles therefore give
$$
 \log F_{bc}(1+u)=H_u-\tfrac12\sum (b_p-c_p)^2/p^{1+u}+O(1)\to+\infty .
$$
If any common good eigenvalues differed, the two isolated-profile functions used after (E) would be orthogonal. Their period pairing would then be $O(\sqrt y\log^2(2/y))$ by the rate proved above. Its Mellin integral with the common nonzero profile would bound $F_{bc}(1+u)$ at one, a contradiction. Equality at all common good primes contradicts divergent distance by (B) twice.
This proves an incompatibility, without identifying which of the three, if any, passes.

### Finite perturbations even retain meromorphic continuation

[theorem | unchecked | class] For any fixed large $Y$ flip **all** good signs on $Y<p\le T$, fixing $T$ before $X\to\infty$. These arrays retain meromorphic continuation by finite rational Euler correction and 152(3) by differencing prime intervals. Their cross limits can be made arbitrarily small in modulus as $Y$ then $T$ are chosen.
Indeed fix $Y$ in (H). At each level used to test the direct projection the modified primes are good. If there is no passing system there, (F) vanishes also after the finite changes. Otherwise it multiplies every nonzero coordinate by the common factor
$$
  \prod_{Y<p\le T}
  L_{ab,p}(-1/p)/L_{ab,p}(1/p)
$$
by (D) and uniqueness, since bad seeds and square means are unchanged. This tends to zero. Its logarithm is $-2\sum a_p b_p/p+O_Y(1)$ by (B) and the local formula (the squared small terms are summable), and the sum diverges by the prime mean and (B).
Thus for fixed $Y$ every direct projection in (H) tends to zero in norm, whereas opposite vectors are uniformly bounded by the unchanged square mean. Take $Y$ large for (G), then $T$ large for (H). These edits generally lose the functional equation. This argument rules out a uniform positive fraction in this larger class.

## 5. DO-NOT-REDO & KILL CRITERIA

- IF a proof survives the central sign changes using only the retained data, THEN the zero limit defeats it. Escape requires extra arithmetic such as the actual global reciprocity law.
- IF no system satisfies (B) on the indicated levels, THEN the genuine limit is zero. IF (B) holds, THEN check the signed pairing before claiming positivity.
- IF using odd $v_p(D)=2e+1$, THEN retain $-(1-1/p)\mathbf1_{p\mid t}p^e z^{2e+2}$ in the local generating variable $z$. Never take absolute values inside $1\le h\le R$, reimpose $(n,m)=1$ after the $\Omega_m^\sigma$ mask, or discard the $p\parallel m$ missing lift.

Seal convention replaces the report digest alone by 64 zero digits. The preflight digest covers the resulting finished file.

```yaml
completion_record:
  proved: "[theorem | unchecked | instance] Both genuine signed windows have a common limit per W0 at every fixed positive height. Nonzero requires a fixed cuspidal system at N times the square of a squarefree integer with finite squared prime distance. Formula H has the tail G."
  open_assumptions: "Neither the genuine mixed prime match nor the sign or equality in H is proved. No genuine deficit established."
  hunches: "Test the mixed residue for the two induced products jointly using global reciprocity."
  refuted: "[counterexample | unchecked | class] Local epsilon product, projective classes, squared coefficients, progression bounds and any fixed prefix permit a density-zero change with zero signed limit. Global Artin compatibility is outside the countermodel."
  do_not_redo: "If using local signs alone apply the density-zero obstruction. Keep the complete signed shift sum, nonunit products, terminal increment and missing lifts."
  gate_c_delta: "Gate C and D each 0/6 anchors, 0/41 files"
  research_leverage: "MEDIUM — a limit theorem and a necessary fixed-level prime test, with no genuine positivity yet."
  audit_needed: "Check the mixed mean including signed binomial smoothing, fixed-level cusp pairing, dilated fiber formula, error constant and preservation of the two cuts."
  next_attack: "Detect or exclude a nonzero normalized mixed Euler residue on the true binary lift at a fixed cuspidal level."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_duel2_obs_w2_sign_prover.md 027d46ba25e7efc93b6f3668d0895dbeb73a3cef63dd61b17a630b504bcafc86"
    verifier: "none"
    inbox: "none"
```
