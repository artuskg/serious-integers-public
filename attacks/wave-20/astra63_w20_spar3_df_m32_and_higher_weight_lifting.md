# Short Hecke frames, round 3: the real exponent and the price of integral lifting

Wave 20 · Lane 2 · 12 December 2026 · [standalone verifier](astra63_w20_spar3_df_m32_and_higher_weight_lifting_check.py)

**Result.** I obtain the sharp real exponent for the **full mixed complement** at $M=N^{5/3+o(1)}$ and above, and already at $N^{3/2+o(1)}$ for prime level. These are sufficient thresholds ($\beta=2/3,1/2$ respectively), not assertions of optimality. At $M=N^{4/3+o(1)}$ the general lower exponent in $N$ improves from $4/3$ to $7/4$, still short of 2. The key intermediate estimate is an inverse first-moment bound on the Petersson norm, not subconvexity for one pair of eigenforms.

**The integer problem is real.** In the cuspidal space of weight 16, level 6, at $M=2B=32$, one rational target has $1<r_M/D_f<2$ but **minimum separating height 1084**. A minimizing vector gives $533r_M$, and every primitive-response lift costs at least 1691. Even away from this near-one regime there are large losses. The same conclusion cannot simply be assigned to the original longer window or to weight two.

**Boundary.** Weight-two arithmetic here is restricted to the unsealed squarefree calibration $N<120$ (maximum level 119). Higher-weight targets have $N\le20$. No construction, inspection or test of a weight-two matrix, coefficient, invariant or relation at any level in $[120,800]$; no H4 draw, scoring or training. No proof-assistant or build-store use. Mathematical estimates below are deductions, **not** certified by the finite replay.

## 1. Problem and two forms of duality

Use unnormalized Petersson measure: weight-two products integrate against $dx\,dy$. For a normalized rational primitive weight-two target $f$ of squarefree level $N$, delete its line and let $V$ consist of coefficient vectors of the other primitive lines and **all** old spaces. We take real spans, including all real embeddings. For $g=f-v$, $v$ in this complement, write $a_n(g)$ for the classical coefficients, $A=A_M(g)=\sum_{n\le M}|a_n(g)|$, and $D_f(M)=\inf_v A_M(f-v)$. In particular $\langle g,f\rangle=\|f\|^2$. Put $a=(a_n(f))$ and let $C$ have row space $V$. Then
$$
 D_f=\max\{a u: C u=0,\quad \|u\|_\infty\le1\}.
$$
This is finite-dimensional real norm duality. No integral conclusion is automatic.

**Sol's residual.** With $0\le w_n\le1$ supported on $[M/2,M]$, write $H=\operatorname{diag}(w_n/n)$ and $R=(I-P)H^{1/2}a^t$, with $P$ orthogonal projection onto $H^{1/2}V^t$. Then $u=H^{1/2}R$ kills the complement and $a u=\|R\|_2^2$. For $R\ne0$,
$$
 D_f\ge \frac{\|R\|_2^2}{\|H^{1/2}R\|_\infty}
 \ge \sqrt{M/2}\;\frac{\|R\|_2^2}{\|R\|_\infty}.
$$
If $R=0$ the lower certificate is zero, not a division by zero. Energy $\ge M N^{-o(1)}$ and peak $\le N^{o(1)}$ would suffice; the generic $\ell_2$ bound on the peak loses half a power. Even a well-conditioned embedding and a small **relative** projection in $\ell_2$ need not control every coordinate: an error of size $\sqrt M\,\delta$ can sit in one entry. The proof below bounds the original dual problem without asserting that this particular top-half residual has either property. In particular, its witness is **not** claimed supported on the top half.

## 2. A mixed-space real-distance theorem

Let $M=N^{1+\beta+o(1)}$, fixed $\beta>0$. Constants may depend on a fixed positive lower bound for $\beta$ and a fixed polynomial upper bound for $M$. Write $U\preceq V$ for $U\ll_\epsilon N^\epsilon V$ for every $\epsilon>0$. Then for **arbitrary** $g\in S_2(\Gamma_0(N))$,
$$
 \boxed{\ \|g\|_{\rm Pet}\preceq A_M(g)\,N/M^{3/2}.\ } \tag{1}
$$
For $g=f-v$ as above,
$$
 \boxed{\ D_f(M)\succeq \min\{M^{3/2},\; M(M/N)^{5/4}\}.\ } \tag{2}
$$
For prime $N$ the $5/4$ can be replaced by $3/2$ **inside the second term**. Thus Deligne's upper bound $D_f\le\sum|a_n(f)|\preceq M^{3/2}$ matches at the thresholds stated above. At the $4/3$ window the prime-level lower exponent is $11/6$. No claim at the literal $2B$ window follows by taking $\beta=0$.

### 2.1 Inputs and scales

Use the usual determinant-normalized slash. We use the squarefree cusp and new/old decompositions (Atkin–Lehner, *Hecke operators on $\Gamma_0(m)$*, 1970), Deligne's Ramanujan bound, Weil's complete Kloosterman bound, Poisson summation and the second derivative oscillatory integral estimate. The only target-specific norm input is $\|f\|^2\succeq N$ from the [squarefree Rankin identity and Watkins' Lemma 3.4](../wave-19/astra_w19_z5_high_quality_abc_congruence_anatomy.md#L239-L252), as in [round 2](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L144-L164). We give the local factors and the required uniform estimates explicitly.

A useful elementary coefficient bound, with the divisor factor retained for unbounded $n$, is
$$
 |a_n(h)|\preceq \tau(n)\sqrt n\,\|h\| \qquad(h\in S_2(\Gamma_0(N))). \tag{3}
$$
Indeed at each primitive level $L\mid N$, normalized primitive forms $b$ satisfy $\sum_b\|b\|_L^{-2}\ll1$ by Bessel for the first Fourier coefficient: the strip $0<x<1,\ 1<y<2$ embeds up to boundary and Parseval bounds that functional. In an old block use $b_t=t b(tz)$, $t\mid N/L$. Their common squared norm is $[\Gamma_0(L):\Gamma_0(N)]\|b\|_L^2$. The normalized Gram matrix is a tensor of two-by-two matrices with diagonal 1 and off-diagonal $a_p(b)/(p+1)$ at $p\mid N/L$: in passing from level $L'$ to $pL'$, tracing $h|\operatorname{diag}(p,1)$ gives $T_p h$ (the $p+1$ double-coset representatives), while the other copy traces to $(p+1)h$. The two norms agree by $W_p$ interchanging the copies; the other prime degeneracies commute with $T_p$. This proves the tensor statement by induction. The inverse norm is at most $\prod_{p\mid N}(1-2\sqrt p/(p+1))^{-1}\preceq1$. Now $|a_n(b_t)|\le\sqrt{tn}\,\tau(n)$ and the index is at least $t$. Cauchy–Schwarz over the orthogonal primitive blocks and the divisor bound prove (3). There is no assumption of orthogonality between the two degeneracies themselves.

Take $X=M/(10^5\log(2NM))$, $Y=X/N$, $P=A/X$, $G=g|W_N$, and $\eta=\sqrt3/2$. In estimates powers of $\log(2NM)$ cost $N^{o(1)}$. For $\eta\le y\le Y$, put $L_y=\sqrt{yY}$. The [round 2 top-row argument](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L196-L244) with $3L_y\le x+j\le4L_y$ gives, uniformly in $\sigma\in\mathrm{SL}_2(\mathbb Z)$,
$$
 |(G|\sigma)(x+iy)|\ll P/y,\qquad S:=\sup_z \Im z\,|g(z)|\ll NP.
$$
Indeed for bottom row $(c,d)$ of $\sigma$ choose $(d-jc,N)=1$ by inclusion–exclusion, possible since $L_y\gg N^{\beta/2+o(1)}$. Extend $(1,j)\sigma^{-1}$ to the top row of $\gamma\in\Gamma_0(N)$. At $z'=W_N\gamma\sigma z$ the height $y'=y/(N|z+j|^2)$ lies between $1/(17X)$ and $1/X$. The Fourier tail after $M$ is bounded by $(2S/y'+A)e^{-\pi(M+1)y'}$ by the disk Schwarz lemma. On the line $y=\eta$, exponential decay above it with cusp width at most $N$ gives $S\ll N(P+S(2NM)^{-100})$; absorb and substitute back. In particular we may truncate $g(z')$ at $M$ in these formulas with error $\ll A(2NM)^{-90}$.

### 2.2 A cusp mean-square saving by translating the top row

For $q\mid N$ put $s=N/q$, $\sigma_q=\left(\begin{smallmatrix}1&0\\s&1\end{smallmatrix}\right)$, $G_q=G|\sigma_q$. Its period is $q$; the $q$ translates for all $q\mid N$ give the level-one cosets. We claim the strip estimate
$$
 \left(\int_T^\infty\int_0^q|G_q(x+iy)|^2\,dx\,dy\right)^{1/2}
 \preceq P\sqrt q\,Y^{-1/4}T^{-3/4}\qquad (\eta\le T\le Y). \tag{4}
$$
This step uses cancellation, not just the cusp maximum. Here are details including the nonunit residue issue.

Fix $y\le Y$, $y\ge\eta$, put $L=L_y$, and take a smooth nonnegative $w$ supported inside $(3,4)$ with integral one. Multiply $G_q$ by the periodic averaging factor
$$
 H(x)=\frac{q}{\varphi(q)L}\sum_{r\in\mathbb Z,\ (1-sr,q)=1} w((x+r)/L).
$$
It has mean one and $\|H-1\|_\infty\preceq1/L$ by inclusion–exclusion and bounded variation. For each eligible $r$ the matrix with rows $(1,r),(b,1+br)$ satisfies $\gamma\sigma_q=\left(\begin{smallmatrix}1&r\\b&1+br\end{smallmatrix}\right)$ with $\gamma\in\Gamma_0(N)$ when $b=s\overline{1-sr}\pmod N$ (inverse modulo $q$). Thus
$$
 G_q(z)=\frac{1}{N(z+r)^2}g\left(-\frac{\overline{1-sr}}q-\frac1{N(z+r)}\right).
$$
At $q=1$ use the trivial residue convention. For the period-$q$ Fourier coefficient of $H G_q$ at positive $m$, change variables $x+r=Lt$. Each eligible residue of $r$ modulo $q$ then tiles the real line once. For input $n$ the residue sum is
$$
 \sum_{r\bmod q}^{(1-sr,q)=1} e\left(\frac{mr-n\overline{1-sr}}q\right),\qquad e(t)=e^{2\pi i t}.
$$
Since $s$ is a unit modulo $q$, this is a complete Kloosterman sum up to a phase, of size at most $\tau(q)\sqrt{q(m,n,q)}$. The remaining integral, with $b_0=y/L\le1$, $\rho=n/(NL)$, $\xi=mL/q$, is
$$
 \int\frac{w(t)}{(t+i b_0)^2}\,e\big(-\rho/(t+i b_0)-\xi t\big)\,dt
 \ll_j(1+\xi)^{-1/2}(1+b_0\xi)^{-j}.
$$
For $\rho$ below a small multiple of $\xi$ integrate by parts in the real phase, whose derivative is then bounded away from zero on scale $\xi$. Otherwise, for $\xi\ge1$ the second derivative has size $\asymp\rho$ on $[3,4]$ since $t^2-3b_0^2>0$ there. Amplitude derivatives of any fixed order are $O_j((1+b_0\rho)^{-j})$ by exponential damping. Bounded $\xi$ is immediate. Consequently, for the truncated product the coefficient is
$$
 \preceq \frac P y\sqrt{\frac{(m,q)}q}\,(1+mL/q)^{-1/2}(1+my/q)^{-j}. \tag{5}
$$
The normalization here is $1/(\varphi(q) N L^2)$ before summing $a_n(g)$ and the residue sum. The tail of the product is negligible in normalized $L^2$ by §2.1. Summing squares in (5) costs $\preceq1/L$ after extracting $(P/y)^2$: use $(m,q)\le\sum_{d\mid(m,q)}d$ and the harmonic sum. Since $G_q$ has only positive frequencies, projection to those frequencies and absorption of $\|H-1\|_\infty$ give $\int_0^q|G_q|^2dx\preceq q(P/y)^2/L$. This proves (4) up to height $Y$.

For the infinite tail one needs a **low-frequency** estimate, not just a maximum. At $y=Y/2$ write $c_m$ for the Fourier coefficients of $G_q$ on that line, zero for $m\le0$. In the norm $\sup_m |c_m|/\sqrt{(m,q)}$, convolution by the coefficients of $H-1$ has operator norm $\preceq L^{-1/2}$. Indeed for $r\ne0$ the Ramanujan sum gives
$$
 |\widehat H(r)|\preceq \frac{(r,q)}q(1+|r|L/q)^{-3}.
$$
Group by $b=(r,q)$, write $r=bu$, $Q=q/b$. The ratio $\sqrt{(m-r,q)/(m,q)}\le\sqrt{(m-bu,Q)}$. On $0<|u|\le U$, $U\ge1$, its sum is $\preceq U+\sqrt Q$ by counting $u$ in one residue class per divisor of $Q$ (squarefree gives $(b,Q)=1$). Multiplying by $1/Q$ and summing dyadic lengths with weight $(1+UL/Q)^{-3}$ costs $\preceq L^{-1/2}$: for $Q\ge L$ use $1/L+1/\sqrt Q$, and for $Q<L$ use $(Q/L)^3/\sqrt Q$. Summing $b\mid q$ is harmless. Absorb this small norm using (5) without the decay factors and the negligible uniform truncation error. Thus $|c_m|\preceq(P/Y)\sqrt{(m,q)/q}$. Parseval integrated above $Y$ now costs at most
$$
 \preceq q(P/Y)^2\sum_{m\ge1}(m,q)e^{-2\pi mY/q}/m\preceq q(P/Y)^2.
$$
This completes (4). For $f$ or $f|W_N$, which have all the Atkin–Lehner signs, the corresponding strip norm is $\preceq \sqrt{q/T}$ for $T\ge\eta$ by the width-$q$ expansion $\pm q^{-1} f((z+\theta)/q)$ and Deligne. No sign restriction was made on $g$.

### 2.3 The smoothed Rankin test and the bad-index correction

Rather than shifting a separate $L(s,f\times b)$ for each competitor, use an incomplete Eisenstein series with **all** square multiples. Its unfolded test is not compact at $n=M/2$; its coefficient norm is just as good. Choose real smooth $\psi$ supported in $(1,2)$ with
$$
 \int_{\mathbb R}\psi(t^2)\,dt=0,\qquad c=\int_{\mathbb R^2}\psi(|v|^2)\,dv>0.
$$
Two disjoint bumps suffice since the two moments are not proportional. Let
$$
 T_Z(z)=\frac1{c Z}\sum_{(a,b)\ne(0,0)}\psi\left(\frac{|az+b|^2}{Z\Im z}\right).
$$
This is level one. On its standard domain at height $y$, for $Z\ge1$,
$$
 |T_Z-1|\ll_j\min(1,(y/Z)^j).
$$
For $y\le Z$ use two-dimensional Poisson on the unimodular lattice, whose dual shortest length is $\gg 1/\sqrt y$ (sum rapid decay by packing). For $y>Z$ only $O(1)$ rows $a$ can contribute. If $y>2Z$ only $a=0$ remains and one-dimensional Poisson, with zero line integral, makes $\sum_b\psi(b^2/(Zy))$ rapidly decreasing as $Zy\to\infty$. For $0<Z<1$ we have $\|T_Z-1\|_\infty\ll 1/Z$ and $\int_{\rm SL_2(\mathbb Z)\backslash\mathbb H}|T_Z-1|^2d\mu\ll1/Z$: for small $Z$ only $a=0$ contributes, supported on $y\gg1/Z$, with the same decay beyond there. In particular for **any** $Z$,
$$
 \|f(T_Z-1)\|\preceq\sqrt{N/Z},\qquad
 \int_{\rm SL_2(\mathbb Z)\backslash\mathbb H}|T_Z-1|^2d\mu\ll1/Z. \tag{6}
$$
The first estimate follows by dyadic strips and the target estimate after (4). For very small $Z$ no uniformity in a growing auxiliary level is required: Deligne's strip bound for $T\ge1$ is $\ll_\epsilon q^{1/2+\epsilon}T^{-1/2}$ even for $T>q$. Here norms of nonholomorphic products are the corresponding weighted $L^2$ norms.

Set $\mathcal P=\{l\ge1:p\mid l\Rightarrow p\mid N\}$, $\lambda=l^2 d$, $Z=Y/\lambda$. In Fricke coordinates put
$$
 \Theta=\sum_{l\in\mathcal P}\sum_{d\mid N}\frac{\mu(d)}{\lambda}T_Z(dz),\qquad
 c_N=\sum_{l,d}\frac{\mu(d)}{\lambda}=\prod_{p\mid N}(1+1/p)^{-1}\succeq1. \tag{7}
$$
Here and below $T_Z(dz)=T_Z(W_d z)$ by level-one invariance. The weighted series converges in the needed norms by (6) and $\sum_{l\in\mathcal P}l^{-\delta}\preceq1$ for every fixed $\delta>0$ (split small primes off the Euler product). More generally, $\sum_{l,d}\lambda^{-\delta}\preceq1$, so all sums over polynomial ranges have subpower cardinality. The constant $c_N$ is the Rankin main term in these coordinates.

**Why both sums are necessary.** After expanding $T_Z(dz)$, the $d$ sum imposes $(a,N)=1$ on the first coordinate in $\psi(l^2|az+b|^2/(Yy))$. Under $W_N$ the pair becomes $(Nb,-a)$ with scale $X=NY$. Its gcd is $(b,a)$ prime to $N$. Multiplication by $l$ makes the total gcd run through **all** positive integers exactly once for each primitive pair with first coordinate divisible by $N$. An unrestricted level-one theta without this correction includes other cusps. Keeping only the $d$ sum leaves a coprimality restriction on the square multiplier and spoils the following Poisson cancellation.

For $H=h|W_N$ unfold the integral against $G\overline H$. With $U(v)=\sum_{j\ge1}\psi(j^2/v)$ and $F(t)=\int_0^\infty U(v)e^{-4\pi tv}dv$ it is
$$
 \langle G\Theta,H\rangle=\frac{2}{cYX}\sum_{n\ge1}a_n(g)\overline{a_n(h)}F(n/X).
$$
The factor two counts signs of primitive rows. Indeed $v=Xy$ after unfolding at infinity. Absolute unfolding against cusp forms is valid (even replacing the bumps by their absolute values gives at most $O(1+\sqrt v)$ before the cusp decay). The signed $U$ vanishes for $v<1/2$ and is rapidly decreasing at infinity by the one-dimensional zero moment and Poisson. Thus $|F(t)|\ll e^{-c' t}$ for some $c'>0$ (one can take $c'=\pi$). These two facts, not a formal exchange of an infinite imprimitive sum and a contour, control the low and high ends. By (3), for $h=g$,
$$
 |\langle G\Theta,G\rangle|\preceq P\sqrt{N/Y}\,\|g\|+(2NM)^{-30}\|g\|^2. \tag{8}
$$
Indeed $\sqrt X/Y=\sqrt{N/Y}$, and the exponential cutoff beyond $M$ beats all displayed powers. For $h=f$ use Deligne **instead** of (3) on the first $M$ coefficients, replacing the first $\|g\|$ factor on the right of (8) by 1; the tiny tail is $\ll(2NM)^{-30}\|g\|$. This is where the distinguished target saves a full norm factor.

### 2.4 Controlling the remainder, including the intermediate cusps

Split $E=\Theta-c_N$ at $\lambda\le R=\sqrt Y\, N^{-\delta}$ for arbitrarily small fixed $\delta>0$ with $R$ still a positive power of $N$. Write $E_{\le},E_>$ for the two parts. We keep factors $N^{O(\delta)}$ until the end. For a small term, $Z/d\ge N^{2\delta}$. The following estimate is the point of tracking the cusp width **before** the $W_d$ change:
$$
 \|G\,|T_Z(dz)-1|^{b}\|\preceq P\sqrt N\,Y^{-1/4}Z^{-3/4}d^{1/4},\qquad b=1/2,1. \tag{9}
$$
To see it, work on $\sigma_q$ times the level-one domain and its $q$ translates. Write $e=(d,N/q)$ and $h=d/e$, so $q\le N/e$. A level-one left multiplication takes $\operatorname{diag}(d,1)\sigma_q$ to upper triangular form with diagonal $e,h$ by the Euclidean algorithm. The imaginary part becomes $(e/h)y$. The reduced height is at most $\max((e/h)y,h/(ey))$ by the bottom-row formula. The second term is at most $d/\eta$, negligible against $Z$ by rapid decay, with any desired power saving (constants depend on $\delta$). For a dyadic piece where the reduced height is at least $2^{-j}Z$ from the first term, require $y\ge2^{-j}Zh/e$. Apply (4), using the endpoint $Y$ if this lower limit is larger and $\eta$ if smaller. In the large-limit case one can replace $h/e$ by $1/e$ throughout, since $Z\le Y$: the weaker lower limit $2^{-j}Z/e$ always suffices. Summing $q\le N/e$ over divisors gives at most
$$
 P\sqrt{N/e}\,Y^{-1/4}(2^{-j}Z/e)^{-3/4}
 \le 2^{3j/4}P\sqrt N\,Y^{-1/4}Z^{-3/4}d^{1/4}
$$
up to subpowers; arbitrarily fast dyadic decay absorbs the $j$ sum. The negligible region uses $\|G\|\preceq P\sqrt N$ from (4). This proves (9). In particular, for $F_0=f|W_N$, (6) and its identical bound with the square root of the absolute discrepancy (for $Z\ge1$), Atkin–Lehner unitarity and the signs of $f$ give
$$
 \|G E_{\le}\|\preceq P\sqrt N/Y,\qquad
 |\langle G E_{\le},F_0\rangle|\preceq \frac{PN}{Y^{3/2}}\max_{\lambda\le R}(d\lambda)^{1/4}
 \le \frac{PN}{Y^{5/4}} \quad\text{up to subpowers}. \tag{10}
$$
For the first bound the per-term factor is $(d/\lambda)^{1/4}\le1$. For the second use Cauchy with a half weight on each form, not a bound on $f$ at a single point.

For $\lambda>R$ and $\lambda\le (NM)^{20}$ the sup bound per weighted term is $O(1/\lambda+1/Y)$. Their sum is $o(1)$, so their contribution to $\|G E_>\|$ is $o(\|g\|)$. Beyond that cutoff use (6), change variables by $W_d$, and bound the invariant magnitude $y|G|$ by $S\ll NP$: the tail is
$$
 \ll S\sqrt{[\mathrm{SL}_2(\mathbb Z):\Gamma_0(N)]/Y}\sum_{\lambda>(NM)^{20}}\lambda^{-1/2}\preceq (NM)^{-3}P
$$
by reserving a quarter power for summability. Apply (8) to $c_N\|g\|^2=\langle G\Theta,G\rangle-\langle GE,G\rangle$ and absorb (the $o(1)$ is power-saving, hence also $o(c_N)$). This proves (1), since $P\sqrt{N/Y}=A N/X^{3/2}$. It improves the previous $O_\epsilon((A/M)N^{3/2+\epsilon})$ by a factor $\sqrt{NM}$ up to subpowers.

For the remaining target error use (6) and $\sum_{\lambda>R}\lambda^{-1/2}\preceq R^{-1/2}$ (reserve an arbitrarily small power). Thus
$$
 |\langle G E_>, F_0\rangle|\le\|g\|\,\|F_0 E_>\|\preceq P\sqrt{N/Y}\sqrt{N/(Y R)}.
$$
Consequently $N\preceq c_N\|f\|^2=|c_N\langle G,F_0\rangle|\preceq P(\sqrt{N/Y}+N/Y^{5/4}) N^{\delta/2}$ by (8)–(10). Send $\delta$ to zero and take the infimum to prove (2). For prime $N$, all terms other than $l=d=1$ have $\lambda\ge N$. Use (9) for the unit term alone ($Z=Y,d=1$), and (6) for the others at cost $\preceq P\sqrt{N/Y}/\sqrt Y$. This gives the claimed prime improvement.

**Bottleneck, not impossibility.** For $\lambda=l^2d$ the small-term cost relative to $PN/Y^{3/2}$ is $(d\lambda)^{1/4}$; the large-term cost relative to $PN/Y$ is $\lambda^{-1/2}$. At $l=1,d\asymp\sqrt Y$ they balance at $PN/Y^{5/4}$. The mixed bound loses at a specific intermediate cusp, not in inversion of the old Gram matrix. Even removing these factors leaves the unit-term estimate $PN/Y^{3/2}$, which meets $P\sqrt{N/Y}$ only at $Y\ge\sqrt N$. At $Y=N^{1/3}$ an additional $N^{1/4}$ saving in the general error or $N^{1/6}$ in the prime error would suffice. Weil was applied to one complete sum at a time; cancellation with the target coefficients across output frequencies, or a different delocalized dual test, is missing. This does not prove that subconvexity, let alone a particular subconvexity exponent, is necessary. The top-half residual criterion remains an independent sufficient route.

## 3. Integer fibers: exact covering law and a hand-checkable modular failure of cheap rounding

In **any weight** take the integral target row $a$, rational complement $C$ and full row rank after stacking. Let $\Lambda=\ker C\cap\mathbb Z^M$, $a\Lambda=r\mathbb Z$, $r=r_M>0$, $\Lambda_0=\Lambda\cap\ker a$, and $\rho=\operatorname{covrad}_\infty(\Lambda_0)$ in its real span. Put $h=r/D_f$, $\kappa_j=\min_{u\in\Lambda,\ au=jr}\|u\|_\infty$ for $j\ge1$, $t=\min_{j\ge1}\kappa_j$. Then
$$
 jh\le\kappa_j\le jh+\rho,\qquad
 \boxed{\ h\le\lceil h\rceil\le t\le\kappa_1\le h+\rho.\ } \tag{11}
$$
The first inequality is real duality. Let $x$ maximize the real unit-box problem and take $u_0\in\Lambda$ with $a u_0=r$. Then $j u_0-jh x$ lies in the real kernel of the stacked rational system, the real span of $\Lambda_0$ by clearing denominators. Subtract a nearest vector of $\Lambda_0$ from $j u_0$. This proves the other side including attainment (the lattice is discrete and cocompact in that span). In particular a better lift than a current height $T$ need only consider $1\le j\le\lfloor(T-1)/h\rfloor$, with negative signs removed by symmetry. The difference $\kappa_1-h$ samples **one translate**, not the worst translate defining $\rho$.

For a certified lattice basis $B_0$ of rank $b>0$ and any $b$ independent coordinate rows $J$,
$$
 \max\left(\kappa_1-h,\,\tfrac12\max_i\gcd_j |(B_0)_{ij}|,\,\tfrac12 |\det B_0[J,:]|^{1/b}\right)
 \le\rho\le\tfrac12\max_i\sum_j |(B_0)_{ij}|.
$$
Use one-coordinate projection, projection onto $J$ followed by the volume necessary for a cube to cover a fundamental domain, and coordinate rounding in the basis. A sublattice would suffice only for the upper bound. The replay floors the root before halving, chooses a minor by strictly increasing determinant swaps, and uses a certified lower endpoint for $\kappa_1$ when necessary. For rank one the bounds coincide. Set $\rho=0$ for rank zero.

**A two-integer example with a genuinely large real threshold.** At $(N,k,M)=(2,16,4)$ the full row-reduced basis and target are
$$
 F=\begin{pmatrix}1&0&0&-5984\\0&1&0&216\\0&0&1&8\end{pmatrix},\qquad a=(1,-128,6252,16384).
$$
The two old competitors are degeneracies of the level-one weight-16 form. The exact positive-response fibers are
$$
 u=j(3348,0,1,0)+b(5984,-216,-8,1),\qquad a u=9600j,\quad b\in\mathbb Z.
$$
For $j=1$ the real minimizer is $b=-27/50$, equating the first two coordinates to $2916/25$ (one increases, one decreases, and the others are smaller). Thus $h=116.64$, $\lceil h\rceil=117$. The primitive integer optimum is $b=-1$, height 2636. For height $<712$, only $j=1,\ldots,6$ can occur. Their least absolute first coordinates modulo 5984 are $2636,712,1924,1424,1212,2136$. Hence $t=712$, attained at $j=2$, $b=-1$. Here $t/\lceil h\rceil=712/117$, $\kappa_1-h=2519.36$, and $\rho=2992$ exactly. Bad rounding is not a rounding-to-one artifact, nor does it require a long synthetic chain.

## 4. What the verifier constructs and what it proves

The [coefficient construction](astra63_w20_spar3_df_m32_and_higher_weight_lifting_check.py#L225-L443) uses every squarefree $1\le N\le20$, $k=4,6,8,10,12,14,16$, with $D=\dim S_k(\Gamma_0(N))\le15$ (including zero spaces). There are **74 spaces, 67 rational primitive targets**. No weight-two degree identity is used. Write $I=\prod_{p\mid N}(p+1)$, $B=\lfloor kI/12\rfloor$. The three windows are Sturm-short $B$, doubled Sturm $2B$, and the direct round-one convention $M_0=\max(2B,4D)$. All use **all integer indices**, including every bad index, not just good primes. This distinction changes the result decisively.

* Put $c=2^{\omega(N)}$, $e_j=\prod_{p\mid N}(1+\left(\frac{-a_j}{p}\right))$ with Kronecker symbol and $(a_2,a_3)=(4,3)$. Use the standard genus $g_0=1+I/12-e_2/4-e_3/3-c/2$ and Riemann–Roch dimension $(k-1)(g_0-1)+(k/2-1)c+\lfloor k/4\rfloor e_2+\lfloor k/3\rfloor e_3$. For each sign character on the primes take $\sum_{d\mid N}\chi(d)d^{r/2}G_r(dz)$ where $G_r$ has constant $-B_r/(2r)$ and divisor-sum coefficients. At $r=2$ use only nontrivial sign characters, so the nonholomorphic corrections cancel. Each $W_p$ interchanges the two degeneracies at $p$ in this sum. Products of two such sign vectors minus the matching constant times the weight-$k$ Eisenstein vector, after cross-multiplying constants, are cuspidal: all cusps are Atkin–Lehner translates of infinity. Take Hecke translates and require full rank through Sturm; no general spanning assertion about the seeds is needed.
* For weight 4 at $N=13,17,19$, instead form a complete Fricke-signed weight-16 basis by good translates. Impose orders at least 2 at infinity and $N+1$ at zero in width-normalized parameters. Divide by $\Delta$, which has orders 1 and $N$ there and no interior zero. This gives precisely the weight-four cusp space, checked again by rank.
* In the pivot-normalized full row matrix $F$, the pivot columns are the identity. Compute the Hecke action by the $q$-expansion formula, including $U_p$ at $p\mid N$. A rational pencil with checked squarefree characteristic polynomial splits the whole space into simple lines over the algebraic closure. Commuting operators preserve them. Each rational root gives a rational simultaneous eigenline; conversely every rational normalized eigenform occurs this way. An old prime $p$ would give a root of $X^2-a_p(b)X+p^{k-1}$, of modulus $p^{(k-1)/2}$ by Deligne, impossible for a rational root with $k$ even. Thus the rational lines counted here are exactly primitive. Coefficients are checked integral and $a_p^2=p^{k-2}$ for every bad prime. Local IDs $N.k.i$ sort rational forms by the full $M_0$ coefficient vector, starting at 1.
* If $a$ comes from the left pencil eigenvector, choose the right vector $z$ normalized by $a_{\rm piv} z=1$. Then the row span of $F-za$ is precisely the full complement, since all other left eigenvectors kill $z$. Separation is $F u=(a u)z$. Clear $F$ to $L=bF$ integral and compute a basis $H$ of $L\mathbb Z^M$ by column HNF. Then $r$ is exactly the denominator of $H^{-1}b z$, not a determinant bound. **Do not saturate the image to the ambient integer space.** The relation kernel must be saturated: when $F$ is integral use its identity columns and the nonpivot free coordinates; otherwise the unimodular right Smith transform supplies a basis and one primitive lift. The LLL changes are verified unimodular. The [LP replay](astra63_w20_spar3_df_m32_and_higher_weight_lifting_check.py#L444-L582) checks both $Cx=0,\ \|x\|_\infty=1$ and $v\in V,\ a x=\|a-v\|_1$ exactly.
* For small affine fibers write $u=y+B_0 b$. The [integer branch proof](astra63_w20_spar3_df_m32_and_higher_weight_lifting_check.py#L615-L758) splits integral functions of $b$ at two consecutive integers. At each negative leaf a nonnegative rational combination of the **original** box constraints with height variable $s$ and the path's cuts yields $-c s+b'\le0$ with $c\ge0$ and $b'>cK$; the replay checks that combination independently of the pivot heuristic. Both branches must close. Positive leaves are checked by substitution. A final rejected cap one below the primitive optimum and the finite $j$ test from (11) prove the minima.
* For larger ranks the [second exact exclusion](astra63_w20_spar3_df_m32_and_higher_weight_lifting_check.py#L760-L879) enumerates the enclosing Euclidean ball $\|u\|_2^2\le MK^2$, using a reduced basis $T$ of either $\Lambda_0$ with fixed offset or all of $\Lambda$ with zero offset. The latter basis is obtained by adjoining one primitive lift. Orthogonal Gram–Schmidt components give a sum of nonnegative rational squares. Flooring each after multiplying by $10^{16}$ only **enlarges** the search; the integer square-root limits include every feasible child. A rational left inverse of $T$ gives independent coefficient bounds. At leaves, packing signed coordinates into disjoint digit fields tests both $K+u$ and $K-u$; the field is wider than twice the largest possible magnitude, so the least negative digit forces a flagged high bit. A positive-response witness at a higher cap is not evidence of infeasibility below it. All displayed lower endpoints are actual exclusion proofs or follow from (11), never a timeout.

Two traps in the suggested examples: the 691 congruence for $\Delta$ is Eisenstein, and the one-dimensional cusp space has $r=1$. At level one in weight 24 the $T_2$ polynomial is $X^2-1080X-20468736$, with roots $540\pm12\sqrt{144169}$: one quadratic orbit, not two rational targets. Large discriminants alone do not predict $h$.

## 5. Sol's residual in the calibration set

Use $w_n=1$ for $\lceil M/2\rceil\le n\le M$, zero elsewhere. On this band let $C'$ be any independent row basis of the restricted complement, $H=\operatorname{diag}(n^{1-k})$, and $b=a-aH C'^t(C' H C'^t)^{-1}C'$ (take $b=a$ for an empty basis). All arithmetic is rational:
$$
 E=\|R\|_2^2=bH b^t,\qquad p^2=\|R\|_\infty^2=\max_n b_n^2 H_{nn},\qquad L^2=(M/2)^{k-1}E^2/p^2.
$$
Take $L=0$ if $E=0$. The checker verifies annihilation, the pairing identity, and $L^2\le D_f^2$. The weight-two [Manin plus reconstruction](astra63_w20_spar3_df_m32_and_higher_weight_lifting_check.py#L25-L222) is the first-round calibration: impose Manin, triangle and conjugation relations and cusp boundary, extract the joint $U_p^2=1$ primitive module, split a separating pencil, and insert all degeneracies. [First-round construction](astra63_w20_short_hecke_frames_and_congruence_crucible.md) gives the justification; no answer table was used as input.

For **all 73** weight-two targets, $E>0$. Across this sample $E/M$ runs from about 0.06649 (106.4) to 1.30221 (37.1); the peak runs from 0.73865 (46.1) to 2.85120 (102.1). The certified lower bound accounts for between 0.18681 (106.2) and 0.66701 (19.1) of the exact LP distance. Modest peaks here do not constitute an asymptotic estimate. In the higher-weight tests the top-half residual actually **vanishes** for 33 of the 67 Sturm windows, all with $h>1$; at $2B$ and $M_0$ it never vanishes. A full-prefix separator need not have a band-limited analogue.

Exact examples (take **positive square roots** of the last two squared columns to recover the requested peak and lower bound); `--details` prints these exact rational triples for all 73, and also for all 201 higher-weight window pairs:

```text
 N.i    M         E                  p^2                       L^2                 D_f
11.1    4       10/3                  2                         100/9                6
14.1    8      199/168                2/3                       39601/4704           9
15.1    8      209/120                9/8                       43681/4050           9
17.1    6       21/20                 4/5                       1323/320             5
19.1    6       62/15                 9/5                       3844/135             8
21.1   10     6919/2520               9/8                       47872561/1428840    14
37.1   12     3766/241                6                         14182756/58081      34
37.2   12    94150/58959              227127296/386240409       2216055625/85172736 12
```

<details>
<summary>All weight-two observations at the original window (display truncated down to 0.001)</summary>

```text
   N.i   M     E     peak    lower    D_f   lower/D_f
 11.1    4   3.333   1.414    3.333         6   0.555
 14.1    8   1.184   0.816    2.901         9   0.322
 15.1    8   1.741    1.06    3.284         9   0.364
 17.1    6    1.05   0.894    2.033         5   0.406
 19.1    6   4.133   1.341    5.336         8   0.667
 21.1   10   2.745    1.06    5.788        14   0.413
 26.1   14   3.243   1.461    5.872        20   0.293
 26.2   14   3.568   1.576    5.987    22.666   0.264
 30.1   24   5.498   1.451   13.121        39   0.336
 33.1   16   3.378    1.06    9.009      25.5   0.353
 34.1   18   4.752   1.809     7.88    27.333   0.288
 35.1   16   4.444   1.444    8.702        23   0.378
 37.1   12  15.626   2.449   15.626        34   0.459
 37.2   12   1.596   0.766      5.1        12   0.425
 38.1   20   4.853   1.305   11.758        29   0.405
 38.2   20   3.021   1.015    9.408      36.5   0.257
 39.1   18   1.914   0.915    6.276        28   0.224
 42.1   32   5.114   1.668   12.262    57.333   0.213
 43.1   14   6.913   1.581   11.565        30   0.385
 46.1   24   1.915   0.738    8.984    36.875   0.243
 51.1   24   5.014   1.131   15.354        44   0.348
 53.1   18   6.617   1.226    16.19    36.888   0.438
 55.1   24   4.504   1.422   10.968        33   0.332
 57.1   26  10.659   1.937   19.836        60    0.33
 57.2   26  12.252   2.047   21.576    57.818   0.373
 57.3   26   7.046   1.689    15.04    42.857    0.35
 58.1   30  12.139    1.64   28.658    82.333   0.348
 58.2   30   5.649   1.359   16.092    48.082   0.334
 61.1   20   4.474   1.291   10.958        36   0.304
 62.1   32   3.744   0.966   15.491     41.75   0.371
 65.1   28   9.676   1.407   25.729      63.2   0.407
 66.1   48   6.667   1.093    29.86   106.375    0.28
 66.2   48  11.164   1.831   29.859   119.358    0.25
 66.3   48   9.564   1.769   26.477   109.664   0.241
 67.1   22   8.662   1.727    16.63        54   0.307
 69.1   32   5.362   1.049   20.446    62.833   0.325
 70.1   48   6.031   1.044   28.291        93   0.304
 73.1   24   6.855   1.518   15.643    42.846   0.365
 77.1   32  10.095   1.806    22.35        72    0.31
 77.2   32   7.662   1.453   21.086    57.333   0.367
 77.3   32   8.458   1.464   23.108    72.782   0.317
 78.1   56  10.127   1.547   34.636    138.89   0.249
 79.1   26   4.003   0.971   14.863    44.984    0.33
 82.1   42   7.869   1.666   21.644   106.451   0.203
 83.1   28   5.977    1.23   18.176    53.304    0.34
 85.1   36   7.374   1.657    18.88        68   0.277
 89.1   30   3.458   1.198   11.176    47.742   0.234
 89.2   30   5.709   1.169   18.916    59.694   0.316
 91.1   36  10.596   1.423   31.586    95.559    0.33
 91.2   36   8.724   1.787   20.711    69.075   0.299
 94.1   48   3.368    0.88   18.748    71.238   0.263
101.1   34   5.917   1.193   20.442    58.714   0.348
102.1   72  20.104   2.851   42.307   222.774   0.189
102.2   72   8.367   1.169   42.932    153.37   0.279
102.3   72  13.025   1.489   52.481   180.068   0.291
105.1   64   8.601   1.322     36.8    159.68    0.23
106.1   54    5.65   1.009    29.08   126.521   0.229
106.2   54   4.745   1.249    19.73    105.61   0.186
106.3   54  10.651   1.521   36.385   138.268   0.263
106.4   54    3.59   0.827   22.543   115.475   0.195
109.1   36    3.36   0.883   16.126    57.658   0.279
110.1   72  11.461   1.399   49.157   193.289   0.254
110.2   72   8.862     1.2   44.292   174.366   0.254
110.3   72   9.122   1.621   33.764   151.903   0.222
113.1   38   6.654   1.382   20.977    70.376   0.298
114.1   80  17.057   1.754   61.505   214.735   0.286
114.2   80  13.665   1.646   52.497   194.728   0.269
114.3   80  13.748   1.449   59.985   220.653   0.271
115.1   48   7.661     1.4   26.793    92.436   0.289
118.1   60   9.434   1.304   39.618   132.014     0.3
118.2   60   6.302   0.948   36.402   139.225   0.261
118.3   60   4.371   0.784   30.525   127.424   0.239
118.4   60   6.712   1.016   36.151   141.935   0.254
```

</details>

## 6. The integral census

```text
weight                      4   6   8  10  12  14  16   total
rational newforms          11  16  12   8   9   4   7     67
h > 1 at B                  3  13  10   7   8   4   6     51
h > 1 at 2B                 0   3   5   1   3   0   2     14
h > 1 at M0                 0   0   1   0   0   0   0      1
```

The denominator was unchanged across the three windows on every target. The real distance was not. At $M_0$, just **one** of 67 has $h>1$: $N=17,k=8$, $D=10$, $M=40$, $r=510952$,
$$
 h=36224841058859256664/30751612458090727521,\quad
 \lceil h\rceil=2,\quad t=\kappa_1=4.
$$
In particular, a battery with dozens of $h\gg1$ examples **at this window** would be misdescribed. Shorter windows are declared separately below. For level 6 weight 16 target 1, the $M_0=52$ threshold drops below 0.002259; the $M=32$ result must not be carried over.

Every row with $h>1$ follows. `t` and `kappa` are the separating and primitive-response minima. A colon denotes a **certified interval**, not an estimate of its center. `j` is the response multiplier of the displayed **upper** $t$ witness: when $t$ is exact this exhibits a minimizing multiplier, not necessarily its uniqueness. `loss` is $\kappa_1-h$ and `rho` brackets the covering radius. Single real quantities are truncated down to three decimal places for display (so a printed 1 need not mean exact equality); bracket endpoints are rounded outwards. The replay prints full fractions. In particular $r,D_f,h$ are exact on every row even if an integer minimum is bracketed.

### 6.1 Original length $M_0$

```text
 N.k.i  M      r        D_f     h ceil t kappa j   t/h t/ceil  loss    rho
17.8.1 40 510952 433752.017 1.177    2 4     4 1 3.395      2 2.822 4.5:41
```

### 6.2 Doubled Sturm $2B$

```text
  N.k.i  M           r             D_f      h ceil         t     kappa   j              t/h     t/ceil              loss          rho
 17.6.2 18        4046         572.954  7.061    8         9         9   1            1.274      1.125             1.938       2.5:19
 19.6.1 20        2033         897.777  2.264    3         5         5   1            2.208      1.666             2.735     3.5:24.5
 19.6.2 20        5054         533.877  9.466   10        10        10   1            1.056          1             0.533     3.5:24.5
 13.8.1 18       12506        4129.381  3.028    4         8         8   1            2.641          2             4.971     7.5:32.5
 14.8.2 32      680512      212190.989  3.207    4        13        13   1            4.053       3.25             9.792    13.5:93.5
 15.8.1 32     2133000      275180.921  7.751    8     15:16     15:16   1      1.935:2.065    1.875:2       7.248:8.249      13.5:85
 15.8.2 32      154926        90952.81  1.703    2        13     15:18   4            7.631        6.5     13.296:16.297      13.5:85
 17.8.1 24      510952        5399.747 94.625   95    96:100    96:100   1      1.014:1.057 1.01:1.053       1.374:5.375        11:63
10.10.1 30     1680000     1565450.549  1.073    2        33        37  10           30.749       16.5            35.926     37.5:295
10.12.1 36    24960000    11570473.533  2.157    3   120:138   158:195  12    55.627:63.972      40:46   155.842:192.843 179.5:1422.5
10.12.2 36   141120000     29547653.02  4.776    5   129:166   158:192  13    27.009:34.758  25.8:33.2   153.223:187.224 179.5:1422.5
10.12.3 36   696000000     16665793.14 41.762   42   142:170   154:170   1        3.4:4.071 3.38:4.048   112.237:128.238 179.5:1422.5
 6.16.1 32 15552000000 11819535141.987  1.315    2      1084 1691:1842 533          823.841        542 1689.684:1840.685   1792:12645
 6.16.3 32  7148445696  6785498607.596  1.053    2 1091:1178      1555 246 1035.606:1118.19  545.5:589          1553.946   1792:12645
```

At level 10, weight 10, target 1, the exact pair is $t=33$ versus $\kappa_1=37$; a minimizing witness gives $10r$. At level 6, weight 16, target 1 the exact rounded overhead is $1084/2=542$. The primitive-response cap 1690 is impossible, hence **every** minimizer must take a proper multiple. For target 3 the rounded overhead lies in $[1091/2,589]$ and even the upper endpoint of the $t$ interval is below the exact $\kappa_1=1555$. Here $\rho\ge1792$ independently by the projected lattice. The shortest-direction problem is real even in small dimension. It is not evidence of exponential growth in dimension.

### 6.3 Sturm $B$

```text
  N.k.i  M           r     D_f            h     ceil        t    kappa j    t/h t/ceil       loss              rho
 13.4.1  4          26     6.5            4        4        4        4 1      1      1          0                1
 17.4.1  6          34   12.75        2.666        3        3        3 1  1.125      1      0.333            1.5:3
 19.4.1  6          38      12        3.166        4        4        4 1  1.263      1      0.833              1:2
  7.6.1  4          98  30.947        3.166        4        4        4 1  1.263      1      0.833                5
 10.6.1  9         400 107.549        3.719        4        6        6 1  1.613    1.5       2.28           7.5:20
 10.6.2  9         700  67.346       10.394       11       13       13 1   1.25  1.181      2.605           7.5:20
 10.6.3  9          80    68.9        1.161        2        6        6 1  5.167      3      4.838           7.5:20
 11.6.1  6         242  13.368       18.102       19       19       19 1  1.049      1      0.897            2.5:5
 14.6.1 12         344  27.187       12.652       13       20       20 1   1.58  1.538      7.347             8:18
 14.6.2 12         308  29.381       10.482       11       13       13 1   1.24  1.181      2.517             8:18
 15.6.1 12         900  22.411       40.157       41       41       41 1   1.02      1      0.842           5:13.5
 15.6.2 12        1170   35.35       33.096       34       35       35 1  1.057  1.029      1.903           5:13.5
 17.6.1  9         238  37.389        6.365        7        7        7 1  1.099      1      0.634            2:5.5
 17.6.2  9        4046  11.855      341.269      342      342      342 1  1.002      1       0.73            2:5.5
 19.6.1 10        2033  10.668      190.562      191      192      192 1  1.007  1.005      1.437              3:5
 19.6.2 10        5054   6.193      815.968      816      818      818 1  1.002  1.002      2.031              3:5
  5.8.1  4         250  13.698        18.25       19       20       20 1  1.095  1.052       1.75               14
  6.8.1  8         288 149.845        1.921        2       22       58 3 11.446     11     56.078       56.078:102
  7.8.1  5          98  15.058        6.507        7        7        7 1  1.075      1      0.492              3:7
 10.8.1 12        6080  73.128       83.141       84       96       96 1  1.154  1.142     12.858         93.5:164
 13.8.1  9       12506  29.241       427.68      428      429      429 1  1.003  1.002       1.32            4:6.5
 14.8.1 16       87232 153.518      568.219      569      597      597 1   1.05  1.049      28.78           65:167
 14.8.2 16      680512 150.986     4507.114     4508     4539     4539 1  1.007  1.006     31.885           65:167
 15.8.1 16     2133000 366.599     5818.344     5819     5846     5846 1  1.004  1.004     27.655           62:170
 15.8.2 16      154926 149.333     1037.448     1038     1062     1062 1  1.023  1.023     24.551           62:170
 17.8.1 12      510952   9.992    51135.135    51136    51138    51138 1      1      1      2.864            4.5:9
 3.10.1  3          54      20          2.7        3        9        9 1  3.333      3        6.3             13.5
 3.10.2  3          54      20          2.7        3        9        9 1  3.333      3        6.3             13.5
 5.10.1  5         250     8.8       28.409       29       30       30 1  1.056  1.034       1.59          5.5:8.5
 6.10.1 10        6336 332.746       19.041       20      240      488 4 12.604     12    468.958        506.5:970
10.10.1 15     1680000 147.155    11416.524    11417    11544    11544 1  1.011  1.011    127.475       467.5:1206
10.10.2 15      320000  96.062      3331.17     3332     3376     3376 1  1.013  1.013     44.829       467.5:1206
10.10.3 15      422400 124.816     3384.177     3385     3506     3506 1  1.035  1.035    121.822       467.5:1206
 3.12.1  4         102  15.937          6.4        7       24       24 1   3.75  3.428       17.6               88
 5.12.1  6       14500   5.559         2608     2608     2608     2608 1      1      1          0               45
 6.12.1 12     8118144 181.249    44789.991    44790    47131    47131 1  1.052  1.052   2341.008     5664.5:10368
 6.12.2 12     2239488 204.443    10954.068    10955    13172    13172 1  1.202  1.202   2217.931     5664.5:10368
 6.12.3 12      138240 190.311      726.388      727     5324     5796 2  7.329  7.323   5069.611     5664.5:10368
10.12.1 18    24960000  105.44   236721.559   236722   238492   238492 1  1.007  1.007    1770.44   5447.5:11158.5
10.12.2 18   141120000 262.737   537114.349   537115   541451   541451 1  1.008  1.008    4336.65   5447.5:11158.5
10.12.3 18   696000000 136.829  5086636.102  5086637  5088726  5088726 1      1      1   2089.897   5447.5:11158.5
 2.14.1  3         128  33.553        3.814        4       20       64 5  5.242      5     60.185              150
 2.14.2  3         128  22.588        5.666        6       29       64 5  5.117  4.833     58.333              150
 3.14.1  4        1458   3.925      371.377      372      378      378 1  1.017  1.016      6.622               27
 6.14.1 14    60984576 200.354   304383.751   304384   314031   314031 1  1.031  1.031   9647.248     59062:139979
 2.16.1  4        9600  82.304       116.64      117      712     2636 2  6.104  6.085    2519.36             2992
 3.16.1  5       72900  28.187     2586.254     2587     2624     2624 1  1.014  1.014     37.745              927
 3.16.2  5       46656  16.779      2780.51     2781     2944     2944 1  1.058  1.058    163.489              927
 6.16.1 16 15552000000 377.311 41217958.234 41217959 41442930 41442930 1  1.005  1.005 224971.765 825312.5:1921447
 6.16.2 16  2768007168 284.285   9736700.72  9736701 10181056 10181056 1  1.045  1.045 444355.279 825312.5:1921447
 6.16.3 16  7148445696 230.325 31036261.431 31036262 31463729 31463729 1  1.013  1.013 427467.568 825312.5:1921447
```

All 51 Sturm minima in **both** fibers are exact. Ten attain the rounded real threshold and six require proper multiples. The largest rounded ratio here is **12** at $6.10.1$: $h=57683080/3029333$, $\lceil h\rceil=20$, $t=240$ at $4r$, $\kappa_1=488$. Even at $h=10913979030400/15024997171>726$ the target $6.12.3$ has $t=5324$, $\kappa_1=5796$ and rounded ratio $5324/727>7$. By contrast, $6.16.1$ at $B$ has $h>41$ million and ratio below 1.006. A large real threshold alone predicts neither a near-unit ratio nor a large one.

### 6.4 What is and is not decided

Across the 66 nontrivial tests, **60** values of $t$ and **59** values of $\kappa_1$ are exact. All remaining intervals have endpoint ratio at most $166/129$ for $t$ and $195/158$ for $\kappa_1$. There are **11 proved strict** $t<\kappa_1$ cases (six at $B$, five at $2B$) and **53 proved equalities**. Two equalities follow even with intervals: at $17.8.1$ with $M=24$, $100<2h$; at $15.8.1$ with $M=32$, a strict improvement below 16 would have to be at most 15, also below $2h$. The two unsettled comparisons are $10.12.2$ and $10.12.3$ at $M=36$. For 46 tests $h\ge5$; six of these alone have certified $t/\lceil h\rceil>2$. These counts are window-specific observations, not 66 independent levels. At $M_0$ the only observation above one has ratio exactly two. No statement that the other $M_0$ integer minima equal one has been tested here.

## 7. Proposed H4 amendment, lists and replay

Keep the [round-two masked and unmasked locks, both windows, cap and decoy rules](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L272-L286). Add the full-system lattice $\Lambda_0$, the primitive-response minimum $\kappa_1$, the additive loss $\kappa_1-r_M/D_f$, a **certified interval** for $\rho_\infty(\Lambda_0)$, and the comparison $t<\kappa_1$ with a multiplier at the best proven cap. Report the raw and rounded ratios separately. These geometry observables survive the allowed common column isometries, mark translation by the complement and rational rescaling of the mark, with its response generator rescaled too. A proof of $t$ need not give a proof of $\kappa_1$. Keep exact or bracketed status for each, and mark any unresolved strict comparison explicitly. Only **after the masked lock**, also compute the prescribed top-half $E,p^2,L^2$ and $L/D_f$ in the actual Fourier order; a secret permutation is not a spectral band. Zero residual is a failure of that diagnostic, not a failed targeted lift. No change to a scored protocol or holdout access is implied.

**List B — mathematical deductions.** Equations (1), (2), the prime variant, the residual inequality and (11) with the projection/rounding bounds are proved above with the indicated classical inputs. The derivation uses a smooth signed Rankin test, not a claim about the absolute value of every off-diagonal term. The level-2 hand calculation proves a proper-multiple improvement even with real threshold above 100.

**List B — exact finite certificates.** The guarded verifier reconstructs the 73 weight-two residuals, the 74 higher-weight spaces and their 67 targets, all 201 higher-weight HNF and LP results, and the 66 pairs of nontrivial lift certificates and covering bounds above. In particular **a universal factor-two rounding law is false** across these higher-weight windows. A single well-separated real quotient need not have cheap integral representatives. No elliptic modular-degree equality has been imported into higher weight.

**List A — open, with Gate C verdict.** There is still no sharp mixed lower law here at $N^{4/3+o(1)}$ or the original weight-two window, no proof of delocalization of the designated band residual, and no general subpower bound for lattice covering or for target-specific rounding. Six $t$ and seven $\kappa_1$ minima are bracketed, not certified exact. The experiments do not settle asymptotic growth in dimension, fixed weight two, or a uniform theorem at $M_0$. The sharp analytic ranges exceed the $\beta\le1/3$ size frontier needed for the proposed degree argument. A real lower bound **permits** a small real lift given control of $r_M$; it does not bound $r_M$ from above or produce a small integer lift. **Gate C: no clearance** for the semistable degree / qualitative Frey-abc target; no explicit archive intercept follows. H4 is untouched and unscored.

```sh
uv run --offline --with sympy python3 -B attacks/wave-20/astra63_w20_spar3_df_m32_and_higher_weight_lifting_check.py --selftest --details
```

`--selftest` adds guard, LP, wrong response, cap, corrupted vector, false universal/affine exclusion, residual and level-one controls. `--details` adds exact `RESIDUAL` rows (`N i M E p² L² D_f`), higher-weight `LP` rows (`window N k i M r D_f h E p² L²`) and the two explicit `WITNESS` vectors. `LIFT` rows are `N k i M r D_f h ceil(h) t_lo t_hi kappa_lo kappa_hi j`, followed by the two endpoints each for raw ratio, rounded ratio, additive loss and covering radius, then branch-node count. The branch count is implementation data, not an invariant. The replay checks the arithmetic and finite exclusions, not the general analytic proof or its literature inputs.
