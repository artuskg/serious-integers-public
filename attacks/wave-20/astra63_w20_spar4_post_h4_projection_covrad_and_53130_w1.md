# Short Hecke frames after H4: simultaneous Fricke translation, integral fibers and the long window

Wave 20 · Lane 2 · Round 4 · 12 December 2026 · [standalone exact replay](../checks/astra63_w20_spar4_post_h4_projection_covrad_check.py)

**Main result.** For a rational weight-two primitive target of squarefree level, against the **full** complement, I obtain
$$
 D_f(M)\gg_\epsilon N^{-\epsilon} M^{3/2}\min\{1,M^{1/2}/N^{3/4}\},
 \qquad M=N^{1+\beta+o(1)},\quad \beta>0. \tag{1}
$$
In particular $D_f(\lceil N^{4/3}\rceil)\succeq N^{23/12}$, up from $N^{7/4}$ in general and $N^{11/6}$ at prime level. The sufficient sharp threshold drops from $\beta=2/3$ to $1/2$ for general squarefree level. This is a **full-prefix** theorem, not a delocalization claim for a specified top-half residual. The gain comes from transforming **both** forms in the cusp error, using orthogonality in the difference of their input frequencies and keeping the width change at an intermediate cusp. The remaining loss at the long window is $N^{1/12}$, not zero.

**Arithmetic.** The record curve has $S_f(1997346)=622718744$: height two is impossible, but $16S_f>m_f$. Its all-cusps mass at $\kappa=1/3$ is only $1064133$, forcing height at least **1485** for an integral endomorphism isolator. For the three new complete-space calculations at levels 1110 and 1218, exact primitive lifts have heights **2, 1, 2**. One is optimal; for the other two I do not rule out 1. Of eleven exact long-window sign-zonotope tests just **one** passes, despite all eleven having $D_f/S_f>0.99$.

The arithmetic uses the [public H4 disclosure](../h4_blind/H4_FINAL_SCORING_REPORT.md#L48-L100) after scoring, not a new blind test. Earlier inputs: [round 2](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md), [round 3](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md), and [Twin B's sealed report](../persistent/twin_b_fable52_frontier/FINAL_REPORT.md#L23-L36). The new mathematical arguments are proofs on paper; the replay checks finite claims, **not** those proofs.

## 1. Notation and the exact residual test

Use classical coefficients, real spans, $D=\dim S_2(\Gamma_0(N))$, unnormalized Petersson product (weight two: $dx\,dy$), $a=(a_n(f))_{1\le n\le M}$, $S_f=\|a\|_1$. The matrix $C$ spans the coefficient image $V$ of $f^\perp$, including every old copy, not just one eigenvector per packet. Put $D_f=\inf_{v\in V}\|a-v\|_1$. Write $\preceq$ for $\ll_\epsilon N^\epsilon$ times the right side, for fixed positive $\beta$ and polynomial lengths. In particular the squarefree Rankin identity and adjoint lower bound give $\|f\|^2\asymp N$ up to subpowers; the lower bound and Deligne-based upper bound are as in [round 2 §4.2](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L144-L164). The $\ell_1$ upper bound is $S_f\preceq M^{3/2}$.

For $0\le w_n\le1$ supported on $M/2\le n\le M$, let $B(h)_n=\sqrt{w_n/n}\,a_n(h)$, $P$ project onto $B(f^\perp)$, $R=(1-P)B(f)$, $E=\|R\|_2^2$, $L=\|R\|_\infty$. For $R\ne0$ the vector $u_n=\sqrt{w_n/n}R_n$ gives
$$
 Cu=0,\qquad au=E,\qquad D_f\ge E/\|u\|_\infty\ge\sqrt{M/2}\,E/L. \tag{2}
$$
At the measured weights $w_n=n/M$ on the band the exact first bound is **$\sqrt M\,E/L$**, stronger by $\sqrt2$ than the frozen diagnostic. A zero residual gives no lower certificate. With arbitrary weights there is no positive uniform energy bound (even all weights zero are allowed). For fixed smooth nonzero bands §3 gives a quantitative result and explains the distinct frame threshold. First I give the stronger result about the actual optimization problem.

## 2. A sharper real-distance theorem

### 2.1 Inputs, scales and the signed test

Set $g=f-v$ with $v\perp f$, $A=\sum_{n\le M}|a_n(g)|$. Put
$$
 X=M/(10^5\log(2NM)),\quad Y=X/N,\quad P_0=A/X,\quad G=g|W_N,\quad F=f|W_N.
$$
It suffices to treat $0<\beta\le 2/3$; [round 3, (1)–(10)](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L26-L167) already gives the result for longer lengths. We use the following established estimates there, including the versions for **arbitrary mixed** $g$. Write $s=N/w$, $\sigma_w=\left(\begin{smallmatrix}1&0\\s&1\end{smallmatrix}\right)$, $G_w=G|\sigma_w$, $F_w=F|\sigma_w$ of period $w\mid N$:

* $\|g\|\preceq P_0\sqrt{N/Y}$, and $\sup_z y|g(z)|\ll NP_0$. At $y'\ge1/(17X)$ the part of $g$ after $M$ is negligible, $\ll A(2NM)^{-90}$, by the Fourier disk estimate there.
* On the strip $0\le x<w,\ y\ge Y$, $\|G_w\|_{\rm strip}\preceq P_0\sqrt w/Y$ by the **tail** of (4), not just the bound on a finite strip. On $y\ge T\ge1$, $\|F_w\|_{\rm strip}\preceq\sqrt{w/T}$ by the width-$w$ expansion and Deligne. Only the target has prescribed Atkin–Lehner signs.

Fix $0<\delta<\min(\beta/20,1/100)$ and use a slightly smaller test scale $Y_0=Y N^{-6\delta}$, $X_0=NY_0$. Factors $N^{O(\delta)}$ below have absolute exponents; at the end let $\delta$ decrease to zero. Take the smooth bump $\psi$ on $(1,2)$ of round 3 §2.3 with zero line integral $\int\psi(t^2)dt=0$ and positive plane integral $c=\int_{\mathbb R^2}\psi(|z|^2)dz$. Write
$$
 T_Z(z)=\frac1{cZ}\sum_{(a,b)\ne(0,0)}\psi\big(|az+b|^2/(Zy)\big),\quad
 \Theta=\sum_{l,d}\frac{\mu(d)}{\lambda}T_Z(dz),\quad
 \lambda=l^2d,\quad Z=Y_0/\lambda,
$$
where $d\mid N$ and all prime factors of $l$ divide $N$. The operator $T_Z$ here denotes a theta **function**, not a Hecke operator. Recall the two useful features of the signed test:

1. The $d$ sum enforces $(a,N)=1$ in Fricke coordinates and $l$ restores all square multipliers. Thus only the infinity cusp is unfolded in $\langle G\Theta,F\rangle$. With $U(v)=\sum_{j\ge1}\psi(j^2/v)$, zero for $v<1/2$ and rapidly decreasing at infinity by Poisson, the unfolded kernel is $2(cY_0 X_0)^{-1}\int U(v)e^{-4\pi n v/X_0}dv$. Deligne on $f$ gives
$$
 |\langle G\Theta,F\rangle|\preceq N^{O(\delta)} P_0\sqrt{N/Y}. \tag{3}
$$
Indeed the maximum of $\sqrt n\,\tau(n)e^{-\pi n/X_0}$ costs $\preceq\sqrt{X_0}$; beyond $M$ use the mixed coefficient bound (3) of round 3. This uses the whole prefix, not a signed replacement for a positive dyadic weight.
2. $c_N=\sum_{l,d}\mu(d)/\lambda=\prod_{p\mid N}(1+1/p)^{-1}\succeq1$ and $\sum_{l,d}\lambda^{-\epsilon}\preceq1$ for every fixed $\epsilon>0$, by the Euler product. The norm bound $\|F(T_Z(dz)-1)\|\preceq\sqrt{N/Z}$ is round 3 (6) by $W_d$-unitarity and the signs. Terms $\lambda>(NM)^{20}$ in $\Theta-c_N$ cost $\preceq\|g\|\sqrt{N/Y_0}\sum_{\lambda>(NM)^{20}}\lambda^{-1/2}$, negligible. Polynomial ranges contain only subpower many terms.

### 2.2 The new simultaneous-translation estimate

For $w\mid N$ put $J_w(t)=\int_0^w G_w(x+it)\overline{F_w(x+it)}dx$. I claim
$$
 \begin{array}{ll}
 |J_w(t)|\preceq P_0\sqrt N\,t^{-3/2}, & 0<t\le Y,\quad L_t=\sqrt{tY}\ge N^\delta,\\
 |J_w(t)|\preceq (P_0/Y)\sqrt{N/t},& Y\le t\le\max(Y,\sqrt N).
 \end{array} \tag{4}
$$
The key is a short-range **mean absolute value** estimate for a residue sum. Merely bounding a Kloosterman sum separately gives the wrong answer.

Use $b=\min(t,Y)$, $b'=2t-b$, $L_0=\sqrt{bY}$. The horizontal integral is unchanged if the two imaginary parts are replaced by $b,b'$: the constant Fourier mode depends only on their sum. For each $r\in\mathbb Z$ with $(1-sr,w)=1$, the top-row identity from [round 3 §2.2](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L56-L92) reads
$$
 G_w(z)=\frac{1}{N(z+r)^2}\,g\left(-\frac{\overline{1-sr}}w-\frac{1}{N(z+r)}\right),
$$
and **the same identity with the same $r$ holds for $F_w,f$**. The bar on the residue denotes inversion modulo $w$. For example the lower left entry in the matrix with top row $(1,r)$ is $s\overline{1-sr}\bmod N$. Use the trivial residue at $w=1$.

Take $\chi\ge0$ smooth, supported in $(3,4)$, integral one, and
$$
 H(x)=\frac{w}{\varphi(w)L_0}\sum_{r:(1-sr,w)=1}\chi((x+r)/L_0).
$$
It has period $w$, mean one, and $H-1\ll N^{o(1)}/L_0$ by inclusion-exclusion. Insert **$H/H$**, and change $x+r=L_0 u$. Every allowed residue tiles the line once. The remaining dependence on the residue is
$$
 K_\Delta(u)=\sum_{r\bmod w}^{(1-sr,w)=1}
 \frac{e(-\Delta\overline{1-sr}/w)}{H(L_0u-r)},\qquad e(z)=e^{2\pi iz},\quad \Delta=n-m. \tag{5}
$$
Here $n$ is the index for $g$ and $m$ for $f$. There is no factor $1/w$ in (5); the common prefactor is $w/\varphi(w)$. **Dropping the denominator** can lose the desired power when $t$ is small.

**Residue lemma.** For each fixed $j\ge0$, uniformly in $u$, the mean of $|\partial_u^j K_\Delta(u)|$ on any interval of at least $w$ consecutive integers $\Delta$ is $\preceq1$.

*Proof.* Up to an error $O(N^{-50})$ with the required derivatives, replace $1/H$ by a fixed sufficiently long geometric polynomial in $1-H$. Indeed $L_0\ge N^\delta$, the scaled derivatives of $H(L_0u-r)$ are $\preceq1$ by direct summation, and the degree may depend on $j,\delta$. For fixed $u$, regard each derivative as a function of $r\bmod w$. Its normalized discrete Fourier coefficient at $k$ of additive order $b_0=w/(k,w)$ is $\preceq1/b_0$. For $H$ this follows directly by summing in $r$: the allowed-residue transform has absolute value $\le (k,w)$ by the Ramanujan sum, the bump contributes $O_j(L_0)$, and the prefactor including the Fourier normalization is $1/(\varphi(w)L_0)$. The same holds for a fixed product: for orders $b_i\mid w$, the number of tuples of frequencies in the respective subgroups summing to $k$ is either zero or $\prod b_i/\mathrm{lcm}(b_i)$, with $b_0\mid\mathrm{lcm}(b_i)$ in the latter case. Sum over divisor choices. This argument does not assume a small Fourier $\ell_1$ norm after pointwise inversion.

Group the result by exact order $b_0$. Since $w$ is squarefree, the Chinese remainder theorem splits (5) into a Ramanujan factor on $w/b_0$, of mean absolute value $\preceq1$ (bound by the gcd), and a transform on $b_0$. On $b_0$ the input Fourier series has normalized squared norm $\preceq b_0(1/b_0)^2=1/b_0$ by Parseval. Restrict to allowed residues and permute by inversion of $1-sr$; restriction only decreases this norm. The **unnormalized** output transform therefore has mean square $\preceq1$ over $\Delta\bmod b_0$. The two means separate by CRT; phases from units do not affect them. Sum over $b_0\mid w$. Periodicity covers longer intervals, and the geometric remainder multiplied by $w$ is negligible. This proves the lemma. In particular the conclusion is not a claimed pointwise bound on (5).

**Low part of (4).** For $t\le Y$ the transformed heights are $\asymp 1/X$ and at least $1/(17X)$. Truncate $g$ at $M$. For $z=L_0u+it$, after extracting $(NL_0^2)^{-2}$ the phase in the two Fourier terms is
$$
 e\left(\frac{m-n}{N L_0}\Re (u+i t/L_0)^{-1}\right).
$$
The phase function has derivative bounded away from zero on $[3,4]$ since $t/L_0\le1$. The remaining smooth amplitude, excluding $K$, and all fixed derivatives are $O_j(e^{-c'(n+m)/X})$ for some $c'>0$ by damping. Integrating by parts twice, or estimating directly for $|m-n|\le NL_0$, costs
$$
 \ll e^{-c'(n+m)/X}\big(1+|m-n|/(NL_0)\big)^{-2}
 \int_3^4\sum_{j=0}^2|\partial_u^j K_{n-m}(u)|\,du.
$$
The residue lemma applies before the $u$ integral: $NL_0\ge w$. Use Deligne with half the damping to bound the target coefficient by $\preceq\sqrt X$, then sum over $m$ in successive intervals of length $\lceil NL_0\rceil$ at cost $\preceq NL_0$. Thus
$$
 |J_w(t)|\preceq \frac{A\sqrt X\, NL_0}{(N L_0^2)^2}=P_0\sqrt N\,t^{-3/2}.
$$
**High part of (4).** Keep $g$ at height $Y$ so its transform still truncates at $M$. The other denominator now has size $\asymp Nt^2$ and the transformed height for $f$ is $\asymp1/(Nt)$. No integration by parts is needed: by the lemma and Deligne the sum over $m$ with its damping costs $\preceq(Nt)^{3/2}$ since $Nt\ge w$. The resulting bound $A(Nt)^{3/2}/(NY^2\cdot Nt^2)$ is the second line of (4). In both cases the discarded $g$ tail is harmless even with trivial absolute estimates because all parameters are polynomial and $\beta\le2/3$.

**Check on the high-strip input.** The same reciprocal trick directly recovers the tail estimate used in §2.1. Expand just $G_w$ on the line $b=Y/2$ by inserting $H/H$ and testing frequency $m\ge1$. There is now an extra normalization $1/w$ and a phase $e(mr/w)$ in the residue sum. A reciprocal harmonic $k$ contributes a complete Kloosterman sum bounded by $\tau(w)\sqrt{w(m+k,n,w)}$ up to changing the sign of $k$. For frequencies of order $b_0$, the sum of $\sqrt{(m+k,w)}$ is at most $b_0\tau(b_0)\sqrt{(m,w/b_0)}$: away from $b_0$ the frequency vanishes, and on $b_0$ enlarge the sum to all residues and count by divisors. With the $1/b_0$ Fourier bound above and trivial absolute integration, the coefficient on that line is $\preceq(P_0/Y)\sqrt{(m,w)/w}$. The uniformly negligible Fourier truncation error also fits this bound. Parseval integrated from $Y$ to infinity costs at most $\preceq w(P_0/Y)^2\sum_{m\ge1}(m,w)e^{-2\pi mY/w}/m\preceq w(P_0/Y)^2$. This also indicates where single-sum Weil is still used, in contrast to the two-form residue lemma.

For $T=\max(Y,\sqrt N)$, Cauchy and §2.1 give $\int_T^\infty|J_w(t)|dt\preceq P_0 w/(Y\sqrt T)$. Combining with the second line of (4),
$$
 \int_Y^\infty|J_w(t)|dt\preceq P_0 N^{3/4}/Y. \tag{6}
$$
This is the remaining loss: if $Y<\sqrt N$ the two estimates for a cutoff $T$ have sizes $P_0\sqrt{NT}/Y$ and $P_0 N/(Y\sqrt T)$, balancing at $T=\sqrt N$. No assertion that other arguments must lose this much is intended.

### 2.3 Changing widths and finishing (1)

By level-one invariance $T_Z(dz)=T_Z(W_d z)$. Change variables by $W_d$ on the modular curve. In a width-$q$ cusp $W_d$ toggles precisely the primes of $d$. With $e=(d,N/q)$, $h=d/e$, the new width is $w=qe/h$. In equivalent cusp coordinates the map is upper triangular with slope $w/q=e/h$ (conjugate the translation generators of their stabilizers; equivalently use the bottom-row gcd). Thus a **full** horizontal period of $G|W_d, F|W_d$ at height $y$ becomes one of $G_w,F_w$ at $t=(e/h)y$. The product of slash factors cancels the Jacobian for $dx\,dy$. In particular this is not a reduction to eigenforms for the old part of $g$.

For each $\lambda$ below the polynomial cutoff there are two regimes.

* **$Z\ge N^{2\delta}$.** On the level-one fundamental domain $T_Z-1$ is negligible to arbitrary polynomial order for $y<Z N^{-\delta}$ by two-dimensional Poisson as in round 3. Above this height it is a bounded function of $y$ alone up to a negligible error. Indeed apply Poisson in the second summation variable: the zero frequency is independent of $x$, and the others decay to every power of $\sqrt{Zy}$, with only $O(1+\sqrt{Z/y})$ possible first coordinates. The zero vector is outside the support. The boundedness follows from the zero line moment as in round 3. The region now consists of full periods, since $Z N^{-\delta}>1$. Thus, after the width change, we pay at most $1/\lambda$ times a constant times $\int_{t_0}^\infty |J_w(t)|dt$ per cusp, with $t_0=(e/h)Y_0 N^{-\delta}/\lambda$. We have $h\le d\le\lambda\le Y_0 N^{-2\delta}$, so $Y t_0\ge N^{2\delta}$ and
$$
 \lambda^{-1}t_0^{-1/2}=\frac{N^{\delta/2}}{\sqrt{Y_0}}\sqrt{h/(e\lambda)}\le N^{\delta/2}/\sqrt{Y_0}.
$$
* **$Z<N^{2\delta}$.** Do **not** approximate the transition by a vertical function. Unfold $T_Z$ exactly into its primitive level-one rows with all square multiples. Equivalently sum over the level-one cosets of $\Gamma_0(N)$, then unfold their invariant trace on the strip of width one. This gives each period $q$ with weight $2U(Zy)/(cZ)$, hence after $1/\lambda$ a bounded multiple of $1/Y_0$, supported on $t\ge t_0=(e/h)\lambda/(2Y_0)$. This is an unfolding of the signed summand, not of its absolute value. It is justified first with the absolute bumps by exponential cusp decay for fixed $N,Z$. Here $Yt_0\ge Y/(2Y_0)$ and
$$
 Y_0^{-1}t_0^{-1/2}=\sqrt{2/Y_0}\sqrt{h/(e\lambda)}\le\sqrt{2/Y_0}.
$$
The subtracted constants in this regime contribute a coefficient $\preceq N^{2\delta}/Y_0=o(c_N)$ times $\langle G,F\rangle$ and may be absorbed. This uses the pairing itself, not the product of the two norms.

The low integral in either regime is bounded using (4) by $\preceq P_0\sqrt N\,t_0^{-1/2}$ if $t_0<Y$, and zero otherwise. For the high integral use (6). Sum over the subpower many terms and widths; negligible errors use §2.1. Combining with (3) gives
$$
 N\preceq c_N\|f\|^2=c_N\langle G,F\rangle
 \preceq N^{O(\delta)}P_0\left(\sqrt{N/Y}+N^{3/4}/Y\right).
$$
Send $\delta$ to zero, restore $A=P_0 X$, and take the infimum. This proves (1). In exponent form the new sufficient lower exponent is $\min(3(1+\beta)/2,5/4+2\beta)$. No individual Rankin–Selberg subconvexity, prime-aspect equidistribution of zeros, or lower bound on the shortest Hecke relation is assumed. The hardest remaining strip is already present at prime level, $w=N$ and $Y\ll t\lesssim\sqrt N$; an improvement only in the number of intermediate cusps cannot remove it.

## 3. What is actually provable for the weighted projection?

Here is a separate smooth-band estimate with a sharp **full-frame** transition in the power scale. It is weaker for $D_f$ than (1). In this section $Y=M/N$ (no logarithmic shrink), $J=\psi(N)/N=\prod_{p\mid N}(1+1/p)$ with $\psi(N)$ the index, and $w_n=W(n/M)$ for a fixed nonnegative nonzero $C_c^\infty((1/2,1))$ function $W\le1$. For $Y\ge1$,
$$
 \left|\langle B(h),B(k)\rangle-c_W\frac{Y}{J}\langle h,k\rangle\right|
 \preceq \sqrt Y\,\|h\|\left(\int T(z)|k(z)|^2 dx\,dy\right)^{1/2},\qquad
 c_W=48\pi\int_0^\infty W(u)du, \tag{7}
$$
where $T$ is the reduced level-one height of $Nz$, equivalently of $W_N z$. The last norm is $\preceq\sqrt N\|k\|$ in general and $\preceq\|f\|$ for $k=f$. In particular for $Y\ge N^{1+\epsilon_0}$ with fixed $\epsilon_0>0$,
$$
 E\asymp M\ \text{up to subpowers},\qquad
 \|R\|_\infty\preceq 1+\sqrt{N/Y}\preceq1. \tag{8}
$$
For arbitrary fixed positive $\beta$, (7) already estimates the target diagonal and every mixed target pairing, with **no** $\sqrt N$ in the latter error. Turning this into a statement about the projection requires care.

### 3.1 Proof of (7): a directional strip count

It is useful to retain the angle instead of estimating a separate Rankin convolution for every basis vector. For real $v$ first take
$$
 I_v=\int_{y\ge1/M,\ 0\le x<1} h(z)\overline{k(z+v/M)}\,dx\,dy
 =\frac1{4\pi}\sum_{n\ge1}\frac{a_n(h)\overline{a_n(k)}}n e^{-4\pi n/M}e(-vn/M).
$$
In this integral the shifted form alone is not automorphic. To unfold correctly let $g_z:i\mapsto z$ be the upper triangular matrix with entries $\sqrt y,x/\sqrt y;0,1/\sqrt y$, $n_u$ the translation by $u$, $k_\theta$ the ordinary rotation, and $k^\#(g)=j(g,i)^{-2}k(gi)$, $j(g,i)=ci+d$ for bottom row $(c,d)$. Write $H^\#(g_z)=y h(z)$. For a primitive row $(c,d)$ up to sign with $N\mid c$, put
$$
 r=(cz+d)/\sqrt{Ny},\quad \theta=\arg r,\quad u=v|r|^2/Y.
$$
The contribution at $z$ with measure $d\mu=dx\,dy/y^2$ is $H^\#(g_z)$ times the conjugate of $e^{-2i\theta}k^\#(g_z k_{-\theta}n_u)$, for $|r|\le\sqrt Y$. Indeed $\gamma g_z=g_{\gamma z}k_\theta$ and $u=v/(M\Im\gamma z)$. This proves the unfolding without imposing invariance on the translate. At a fixed radius, angular averaging of the last factor before conjugation gives
$$
 (1+u/(2i))^{-2} k^\#(g_z).
$$
To see it, set $\xi=e^{2i\theta}$, $d_0=1+(u/(2i))(1-\xi)$. The expression is $y d_0^{-2} k(z+yu\xi/d_0)$. It is holomorphic in the disk and continuous through the circle: $d_0$ has no zero there and the argument stays in the upper half-plane by the minimum principle on its imaginary part. Use its value at zero.

Here are the uniformity details for replacing the sum by the disk integral. In the covolume-one lattice $(\mathbb Z Nz+\mathbb Z)/\sqrt{Ny}$ the shortest length is $1/\sqrt T$. For a disk function scaled to unit radius with bounded value and first derivatives, the count over our primitive points equals the plane integral times $1/(2\zeta(2)J)$, up to $\preceq\sqrt{YT}$ times these bounds. The factor two uses evenness under sign. Indeed write $c=Na$, impose $(d,N)=1$ and $(a,d)=1$ by inclusion-exclusion. The sublattices are $j(\mathbb Z Nz+b\mathbb Z)/\sqrt{Ny}$ with $b\mid N$, $(j,N)=1$, covolume $j^2 b$, shortest length at least $j/\sqrt T$. For a lattice of shortest length $\ell$ the disk error is $O(1+\sqrt Y/\ell)$: sum along rows parallel to a shortest vector, then apply the one-dimensional bounded-variation estimate to the row integrals (the circular boundary has finite total variation). Omit the origin. Sum to $j\le\sqrt{YT}$, bounding the remaining main-term tail by $O(Y/\sqrt{YT})$ per divisor. For $T$ larger than $Y$ one can instead use the trivial primitive count $O(1+Y)$: when $T>Y$, only the shortest line can enter the disk, up to the equality boundary. The density product is $\sum_{(j,N)=1}\mu(j)/j^2\cdot\sum_{b\mid N}\mu(b)/b=1/(\zeta(2)J)$.

The disk function just used has the needed derivative bounds even at radius zero: $u\xi$ and $u(1-\xi)$ are quadratic polynomials in the scaled real coordinates. Its value and derivatives are bounded by a polynomial in $1+|v|$ times
$$
 K_v(z)=\left(\int_{B_{\mathbb H}(z,R_v)} |k(\tau)|^2\,d\Re\tau\,d\Im\tau\right)^{1/2},\quad R_v=O(1+\log(2+|v|)).
$$
Indeed $|d_0|$ and its reciprocal are $O(1+|v|)$, and a translation by $u$ at $i$ moves by hyperbolic distance $2\operatorname{arsinh}(|u|/2)$. Apply the holomorphic disk mean and derivative bounds on a fixed additional hyperbolic disk. These are integrals upstairs, **with multiplicity** after projection. Fubini on the quotient gives $\int T K_v^2 d\mu\ll(1+|v|)^C\int T|k|^2dx\,dy$: the disk area and the factor $e^{R_v}$ comparing heights are polynomial. The latter comparison holds since $T$ is a supremum of heights of isometric images. Cauchy against $|H^\#|$ now gives the error in (7) with polynomial dependence on $v$.

Integration in $|r|^2/Y$ gives the main term of $I_v$ as $3Y\langle h,k\rangle/(\pi J(1+iv/2))$. Expand $W(t)e^{4\pi t}$ by ordinary Fourier inversion; the transform decays faster than any polynomial. Since $1/(1+iv/2)=4\pi\int_0^\infty e^{-4\pi t}e(-vt)dt$, the result is precisely (7). For the $T$ moment change by $W_N$, use the level-one cosets and the width-$q$ strips. Below height $N$ the crude bound costs $N\|k\|^2$; higher dyadic strips decay exponentially on scale $q\le N$ by Fourier expansion above height 1, where full strips embed in the corresponding union of cosets. For $f$ the mass above height $t\ge1$ is $\preceq N/t$ by Deligne on each width, with exponential decay beyond $N$. Summing dyadically and using the target norm lower bound proves the two stated estimates.

### 3.2 Projection, conditioning and the obstruction

Let $g_*=f-v_*$ minimize the weighted Euclidean distance. When $Y\ge N^{1+\epsilon_0}$, (7) is a two-sided frame of scale $Y/J$ on the whole cusp space. By orthogonality of $f$ to $v_*$ and $R$ to $B(v_*)$,
$$
 (Y/J)\|v_*\|^2\ll\|B(v_*)\|^2=\langle B(f),B(v_*)\rangle\preceq\sqrt Y\|v_*\|\|f\|.
$$
Hence $\|v_*\|\preceq\sqrt{N/Y}$. The coefficient large-sieve bound $|a_n(h)|\preceq\sqrt n\,\|h\|$ for polynomial $n$ is [round 3 (3)](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L41-L54): Bessel for $a_1$ at primitive levels, Deligne, and inversion of the old Gram tensors with off-diagonal $a_p/(p+1)$. Together with Deligne on $f$ and the frame on $g_*$ this proves (8). More generally if the complementary frame lower bound is $\gamma Y/J$ then $\|v_*\|\preceq\sqrt{N/Y}/\gamma$ and the lost energy is $\preceq N/\gamma$. These inequalities need no independence model.

**Sharp obstruction to this uniform-frame step.** The first Petersson representer $P_1$ of $a_1/(4\pi)$ has norm squared $\asymp1$ for large $N$. For $n>1$ Petersson, $|J_1(x)|\ll x$ and Weil give
$$
 |a_n(P_1)|/\sqrt n\ll\sqrt n\sum_{N\mid c}\tau(c)c^{-3/2}\preceq\sqrt n/N^{3/2}.
$$
Consequently $\|B(P_1)\|^2\preceq M^2/N^3$, a ratio $\preceq M/N^2$ to the desired frame scale. Even subtracting the $f$ projection of $P_1$ costs energy only $\preceq M/N^2$, since that coefficient is $O(1/\|f\|^2)$. The orthogonal remainder has norm $\asymp1$. Thus even the complementary lower frame degenerates for every $\beta<1$, **including prime levels**. The power threshold for a uniform smooth-band frame is 1 (strict inequalities either side); this is not a necessary threshold for $E$ or $L$ of one distinguished target. In particular (7)–(8) do **not** improve (1). At the H4 scale I have only $E\preceq M$, $L\le\sqrt E$ in full generality for the prescribed hard band. A smooth-band proof is not transferred to its discontinuous endpoints by assertion. The improvement in §2 comes from a different dual test.

**A quantitative hard-cutoff variant for longer windows.** For the measured weights and $\beta>1$, domination of a smooth interior minorant gives $E\succeq M$ by taking the infimum over the same affine set. One conservative peak bound here is $L\preceq 1+\sqrt N\,Y^{-1/34}$. To check the dependence, write $V_0=2+|v|$. The disk estimate in §3.1 costs at most $O(V_0^8)$: in scaled coordinates $|d_0|^{\pm1}\ll V_0$, the derivative of the argument is $O(y V_0^3)$, and its height is $y/|d_0|^2$. The value and first derivatives, including the prefactor, cost $O(V_0^5 K_v)$ by Cauchy. The ball can have radius $2\log V_0+O(1)$, so integrating $K_v^2$ and taking the square root loses at most another $O(V_0^2)$. Smooth the two cutoffs on width $\Delta=Y^{-1/17}$ inside the band. The eighth weighted Fourier $L^1$ norm is $O(\Delta^{-8})$ by integration by parts once up to frequency $1/\Delta$ and ten times thereafter. On the removed intervals Deligne bounds the target norm by $\preceq\sqrt{M\Delta}$, and the competitor norm is $\preceq\sqrt Y\|v_*\|$ by a smooth majorant (the argument of (7) works on any fixed compact positive band). Thus $\|v_*\|\preceq\sqrt{N/Y}\Delta^{-8}+\sqrt{N\Delta}$, proving the bound. This deliberately conservative smoothing loss is absent from (8); neither estimate determines the optimal target-specific threshold.

## 4. All cusps: what the frame repairs and what it does not

### 4.1 Audit of T6, T9 and D-6

I use [Twin B's T9](../persistent/twin_b_fable52_frontier/LAB_NOTEBOOK.md#L265-L281) with the following bookkeeping. The rows at cusp $Q$ have heights $y/(Q|Cz+D'|^2)$ for primitive $(C,D')$ up to sign with $(C,N)=N/Q$: divide the bottom row of an Atkin–Lehner representative by $Q$ and solve $Qa'D'-(N/Q)b'c'=1$ with $C=(N/Q)c'$. This works in both directions, once per row modulo translations. The height cut $\theta/Q$ thus partitions one **level-one** count. For $1/2<\theta\le\sqrt3/2$ it is between 1 and 3: Hermite gives a shortest vector, and in a reduced basis only the shortest line and at most two lines with second coordinate 1 fit in squared radius less than twice the covolume. Parseval gives the exact weight $e^{-4\pi n\theta/Q}/(4\pi n)$. Subtract the tail at $\theta=\sqrt3/2$ by comparing to $\theta'\downarrow1/2$. This proves for arbitrary $h$ the lower and upper constants
$$
 c(\kappa)=1-3e^{-2\pi(\sqrt3-1)\kappa},\quad 3
$$
for the weighted squared norm of $(a_n(h|W_Q):Q\mid N,1\le n\le\kappa Q)$. No factor $\tau(N)$ is lost. At $1/3$ the lower constant exceeds $0.35247$; the resulting sine guarantee is $\sqrt{c/3}=0.3427685\ldots$, so **$\ge0.3427$** is safe, not $\ge0.343$ from this calculation alone. The number of labels is $\sum\lfloor Q/3\rfloor$, **not** always $\psi(N)/3$, and labels need not be distinct indices at infinity.

For [T6](../persistent/twin_b_fable52_frontier/LAB_NOTEBOOK.md#L149-L161), apply the identity to $h|W_N$ at prime level. The omitted $Q=1$ strip above $\eta=\sqrt3/2$ costs at most $e^{-4\pi(\eta-1/N)}\|h\|^2$ by the embedded strip above $1/N$ and Parseval. The displayed T6 inequality follows. Using the **first omitted integer** $M+1$ instead of $M$ in its tail improves the constant to $1-e^{-4\pi(\eta-1/N)}-3e^{-2\pi(\sqrt3-1)(M+1)/N}$. At $M\ge2\lfloor(N+1)/6\rfloor$ and prime $N\ge11$ this exceeds $0.3524$ because $(M+1)/N\ge1/3$. The original formula with $M$ gives $0.27137\ldots$ at 13 (zero space); at primes of positive genus its stated $0.298$ bound is safe: separate 11 and the two classes modulo 6, with worst $1\bmod6$ prime 19 giving $0.2980159\ldots$.

For [D-6](../persistent/twin_b_fable52_frontier/LAB_NOTEBOOK.md#L390-L404) the determinant of two different cusp classes is a nonzero multiple of $N/\mathrm{lcm}(Q_1,Q_2)$, giving the stated height product. Thus the mass of $P_1|W_p$ above height $H>2p/(\sqrt3 N)$ at cusp $p$ is disjoint from the infinity strip. Its fraction is at least $a_1(P_1)e^{-4\pi H}$ by the first term and injectivity. The upper multiplicity three and $H\downarrow2p/(\sqrt3N)$ give $3(1-a_1(P_1)e^{-8\pi p/(\sqrt3N)})$; the Petersson–Weil diagonal estimate $a_1(P_1)\ge1-4\pi^2\zeta(3/2)^2\tau(N)N^{-3/2}$ gives the quoted $<0.0059$ at 53130 with $p=2$. This concerns the **T6 weights**, even if not truncated, not the W1 top-half weights. Section 3 gives an independent obstruction for the latter.

For the all-cusps analogue of (2) with the T9 weights the energy is at least $c\|f\|^2$; in fact $\|x\|_1\ge\|x\|_2\ge\sqrt{4\pi}\|x\|_{\rm weighted}$ immediately gives $D_{f,\mathrm{ac}}\ge\sqrt{4\pi c}\|f\|$. This repairs the mixed-space frame but **not** the $\ell_1$ exponent or the lifting problem. The weights favor small indices. It also does not furnish a one-cusp solution of length $N^{4/3}$: the newspace substitution $a_n(h|W_Q)=\mu(Q)a_{Qn}(h)$ can reach $Q^2/3$ and does not hold throughout old blocks.

### 4.2 The endomorphism qualification matters

If an integral sum of the correspondences $T_n W_Q$ **as operators** is $q e_f$ then $m_f\mid q$. Indeed for the optimal quotient $\pi$ we have $\pi\pi^\vee=[m_f]$, $e_f=\pi^\vee\pi/m_f$. The map on integral homology induced by $\pi$ is surjective by connected kernel and the dual inclusion is primitive. Integrality of $q e_f$ therefore forces $q/m_f$ integral. Use the order of composition giving the indicated action on differentials (pullback reverses composition). For ordinary Hecke sums one can test by the first coefficient since the operators commute with every $T_j$. **Not so for arbitrary sums involving $W_Q$ on oldforms.**

For example $S_2(22)$ consists of the two old copies of the level-11 newform $b$ with $a_2=-2$. On $(b(z),2b(2z))$, in column coordinates,
$$
 U_2=\begin{pmatrix}-2&2\\-1&0\end{pmatrix},\qquad W_2=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
The first row of $U_2+2I-2W_2$ vanishes but the second does not. Multiply on the right by the scalar $W_{11}$: the terms are allowed labels $(11,2),(11,1),(22,1)$ at $\kappa=1/3$. Thus the all-cusp polar-part relation alone need not be an operator relation. On a wholly new space the obstruction disappears. The mass bounds below for this architecture concern **operator** isolators, or any other scheme independently known to have response divisible by $m_f$.

## 5. The lattice, its dual, and what a transference argument can buy

### 5.1 Exact relationships, not a determinant heuristic

Let $U=V+\mathbb R a$, $K=U^\perp$, $\ell=M-D>0$, $L_U=U\cap\mathbb Z^M$, $L_V=V\cap\mathbb Z^M$, $\Lambda=V^\perp\cap\mathbb Z^M$, $\Lambda_0=K\cap\mathbb Z^M$, $r=r_M=\gcd(a\Lambda)>0$. A primitive lattice extends to an integral basis of the ambient lattice, so integer functionals extend. Thus, using orthogonal projection $P_K$,
$$
 \Lambda_0^*=P_K\mathbb Z^M\simeq\mathbb Z^M/L_U,\quad
 \lambda_2=\min_{z\in\mathbb Z^M\setminus U}\operatorname{dist}_2(z,U),\quad
 \lambda_{\rm pol}=\min_{z\in\mathbb Z^M\setminus U}\operatorname{dist}_1(z,U).
$$
These are **first** minima in two norms. The polar of the sup box **section** in $K$ is its quotient $\ell_1$ norm by Hahn–Banach, not generally the ambient $\ell_1$ of the orthogonal representative. The latter minimum is $\lambda_{1,\rm amb}=\min_{z\notin U,\ z\in\mathbb Z^M}\|P_Kz\|_1$; $\lambda_2\le\lambda_{\rm pol}\le\lambda_{1,\rm amb}\le\sqrt M\lambda_2$. In particular the projection of an integral lift $z$ of $a/r\bmod V$ is **zero in this dual**. More precisely $a/r$ gives the primitive class $\xi=P_{V^\perp}(a/r)\in\Lambda^*$ by the definition of $r$, with quotient norms $D_f/r$ and $d_2/r$, $d_2=\operatorname{dist}_2(a,V)$. Restriction to $\Lambda_0$ gives the group $\Lambda_0^*\simeq\Lambda^*/\mathbb Z\xi$ with norms induced by the **real** quotient by $\mathbb R\xi$. The deleted-lattice obstruction does not survive as a short nonzero vector of the full dual.

Writing $\det$ for Euclidean covolume, we have [T4](../persistent/twin_b_fable52_frontier/LAB_NOTEBOOK.md#L105-L111)
$$
 [L_U:L_V+\mathbb Za]=r,\qquad \det\Lambda_0=\det L_U=\det L_V\,d_2/r,\qquad
 \det\Lambda_0^*=1/\det L_U. \tag{9}
$$
The first assertion follows by the primitive class above, the second by perpendicular primitive minors (the Hodge star) and taking the height of $a$ over $V$. For any integral basis matrix $B_U$ of $L_U$, $(\det L_U)^2=\det(B_U B_U^t)$. More sharply, $\|P_Kz\|_2^2$ is the ratio of the Gram determinants after and before adjoining $z$. Hence $1/\det L_U\le\lambda_2\le1$ (choose a coordinate outside $U$). A single covolume does not give the minimizing augmented minor.

For $M$ at least the Sturm bound, the full integral Hecke ring $\mathbb T$ includes the bad $U_p$. The integral Fourier pairing is perfect with the lattice of forms integral in all coefficients: commutativity and $a_1(T_n h)=a_n(h)$ give rational duality, the Hecke multiplication rule gives integral spanning by all $T_n$, and the integral Sturm principle gives spanning through $M$ (a proper finite-index sublattice would admit a nonzero mod-prime functional vanishing through Sturm). Thus $L_U$ is this integral dual in window coordinates. In $\mathbb Q\times\mathbb T'_{\mathbb Q}$, let $\mathbb T'$ be the projected order on the complement. The kernel of this projection on $\mathbb T$ is $r\mathbb Z\times0$: killing all complementary first coefficients kills the whole invariant complementary space by commutation. Subtract a lift of any second coordinate, so $[\mathbb Z\times\mathbb T':\mathbb T]=r$. Therefore
$$
 \operatorname{disc}\mathbb T=r^2\operatorname{disc}\mathbb T'.
$$
When the rational algebra is étale and $A_{\rm eig}$ uses **all** characters with normalized Fourier rows, $\det(A_{\rm eig} A_{\rm eig}^*)=|\operatorname{disc}\mathbb T|\,(\det\Lambda_0)^2$: change the integral dual basis by the full embedding matrix, taking its absolute determinant squared. In particular this applies at prime level. A degenerate trace determinant must not be divided out; the primitive formula (9) does not require separability.

**Not a formula for a first minimum.** The rank-one data rows $(1,5,0)$ and $(1,3,4)$ both have $r=1$, order $\mathbb Z$ of discriminant 1 under the column map, and squared row volume 26. In the first case $z=e_2$ has projected length $1/\sqrt{26}$ (optimal by minors), ambient projected $\ell_1=6/26$, quotient $\ell_1=1/5$ (optimal by an integral minor). In the second every nonzero integral cross product has length at least $\sqrt2$ since it is perpendicular to a row with no zero coordinate. Some minor has magnitude at least one, so even the quotient $\ell_1$ is at least $1/4$. These are linear-algebra examples, not modular data. Conversely fix the full plane $U=\mathbb R^2\times0$, $a=e_1$ and take complementary row $(1,r,0)$: the full dual stays fixed while the deleted index is arbitrary.

### 5.2 The proposed square-root transference is false

Write $\rho_\infty=\operatorname{covrad}_\infty(\Lambda_0)$, in $K$. For $h=r/D_f$, $t_f$ the least height with nonzero response, $\kappa_1$ the least with response $r$, we have
$$
 h\le\lceil h\rceil\le t_f\le\kappa_1\le h+\rho_\infty,\qquad
 \frac1{2\lambda_{\rm pol}}\le\rho_\infty\le \rho_2\le\frac{\ell}{2\lambda_2}. \tag{10}
$$
The first line of reasoning is [round 3 §3](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L169-L181): subtract a closest full relation from the difference of a primitive lift and the real optimum. The polar lower bound tests a half-integral layer of a shortest functional. The last step is Banaszczyk's Euclidean transference bound, **linear** in dimension, not $O(\sqrt\ell)$. Indeed by Siegel's mean-value theorem some unimodular dual lattice misses a ball of radius $c\sqrt\ell$ (choose its volume below one). Its primal has covering radius $\gg\sqrt\ell$ by volume, giving product $\gg\ell$. This refutes a universal square-root premise, not an improved inequality on a special modular family. Norm comparison gives $\rho_2/\sqrt M\le\rho_\infty$, not a free $1/\sqrt M$ on the upper side.

Because $\lambda_2\le1$, the displayed upper-bound **method** alone cannot certify a subpower radius. Even a good bound on the full radius would be separate from controlling $h$; using an estimate for the *deleted* shortest dual to control $h$ already implies a degree estimate. At W1, if $\rho_\infty\preceq1$ and $D_f\succeq N^2$ were both known, subpower targeted lifting would be equivalent up to subpowers to $r\preceq N^2$. Neither an upper bound on $\rho_\infty$ nor a lower bound on $D_f$ by itself proves the degree bound. Conversely, an independently constructed short separating vector, not a search with $r$ presumed small, would really imply it. On squarefree weight-two levels the full congruence identity $r=m_f$ is used only on its stated domain as in [round 2 §1](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L9-L28).

### 5.3 Ring structure, small codimension and an unbounded weight-two family

The [polar-part dictionary](../persistent/twin_b_fable52_frontier/LAB_NOTEBOOK.md#L67-L82) follows by residue duality: pairing a principal part with every holomorphic differential detects its obstruction in $H^1(\mathcal O)$. For weight two these are exactly the coefficient equations. Pole orders form a semigroup, but taking products convolves the principal and regular terms; it gives no bounded-height integral section.

**Genuine unbounded example, with the window specified.** Let $p\equiv1\pmod{12}$ be prime, $g=(p-13)/12$, $M=g+1$. By the prime case of Ogg's non-Weierstrass criterion cited in Twin B T3, the full relation lattice has rank one. The modular unit $(\eta(z)/\eta(pz))^2$ has its only pole there of order $(p-1)/12$ (the eta criterion has both order congruences and square character). Its reversed polar coefficients are $b_n=[x^n]\prod_{k\ge1}(1-x^k)^2$, $0\le n\le g$. This generates the integral lattice because $b_0=1$. In particular
$$
 \rho_\infty=\tfrac12\max_{0\le n\le g}|b_n|,\qquad
 |b_{(13^j-1)/12}|=j+1.
$$
For the second assertion Euler's pentagonal identity counts ordered $u,v\equiv-1\pmod6$ with $u^2+v^2=2\cdot13^j$, weighted by $\chi_{12}(u)\chi_{12}(v)$ where $\chi_{12}$ is $+1$ on $\pm1$ and $-1$ on $\pm5$ modulo 12. Both components are odd and prime to 3. Each independent sign orbit contributes exactly once and the weight is unchanged by units and conjugation. Gaussian unique factorization gives $4(j+1)$ signed ordered pairs, up to a unit $(1+i)(3+2i)^a(3-2i)^{j-a}$. Stepping $a$ multiplies by $(5+12i)/13\equiv5\pmod{12}$, so all products of characters have the same sign. This proves the formula and $\rho_\infty\gg\log p$ on this family. It refutes boundedness from the modular ring alone **at the first nongap**, not a subpower law and not a counterexample at W1.

**Positive theorem at W1.** There are at least $M-O(D\log M)$ linearly independent ternary full relations for squarefree levels. Use all conjugates of normalized primitive rows and their old copies $b(tz)$. Their entries are algebraic integers of size $\preceq\sqrt M$ in every embedding. The image of $\{0,1\}^M$ has at most $M^{O(D)}$ values: distinct images are separated by at least 1 in sup norm by the nonzero algebraic norm in some block. A fiber has at least $2^M M^{-O(D)}$ elements, and a real affine space of dimension $s$ contains at most $2^s$ cube vertices by an injective coordinate projection. Subtract a fixed element of the fiber. Moreover $\det\Lambda_0\le M^{O(D)}$: the primitive Plücker vector of $U$ is proportional to the vector of minors in the same conjugate-row basis, with common scalar an algebraic integer by Bézout on the primitive minors. Every conjugate of that scalar has the same magnitude since conjugation permutes the rows, so it has magnitude at least one. Hadamard and Cauchy–Binet now suffice. Thus $(\det\Lambda_0)^{1/\ell}=1+o(1)$ and all but $O(N^{1+o(1)})$ directions are covered by this ternary rank argument at W1. Neither assertion controls the last direction or the worst translate.

**Why not just $D/M$?** At arbitrarily large $M$ a single equation with row $(1,H,0,\dots)$ gives radius $H/2$ by the primitive direction $(-H,1,0,\dots)$ and the free coordinates. Even a polar-part ring in characteristic zero can realize these jets: choose a local parameter $q$ on a smooth elliptic curve by inverting the formal integral of a nonzero invariant differential so that the integral equals $q+Hq^2/2$. Then the differential is $(1+Hq)dq$, with gap 1. This is **not** a canonical modular parameter. It separates what follows from the ring and dimension data from what requires arithmetic of the genuine $q$. In [round 3](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L344-L360) the weight-16 level-6 fiber has $h\simeq1.315$, $t=1084$ at $533r$, $1691\le\kappa_1\le1842$, $1792\le\rho_\infty\le12645$. The factor 542 is $t/\lceil h\rceil$, **not** a covering radius; the integer translate itself is expensive. The rank-one weight-16 example even gives $\rho_\infty=2992$ exactly. In W1 the available dimension and weight-two heights force small *average* logarithmic volume, but the measured cheap fibers are not measurements of the full radius. I have neither a uniform weight-two W1 radius bound nor an unbounded W1 modular family.

## 6. The sign zonotope: exact equality versus a small loss

Set $I=\{i:a_i\ne0\}$, $J_0=I^c$, $s_i=\operatorname{sgn}a_i$. For $v\in V$ define $B_v=\sum_I s_i v_i$, $Z_v=\sum_{J_0}|v_i|$, $O_v=2\sum_I(s_i v_i-|a_i|)_+$. Then
$$
 \begin{aligned}
 D_f=S_f &\iff -C_I s_I\in C_{J_0}[-1,1]^{J_0}
 \iff |B_v|\le Z_v\quad(\forall v\in V),\\
 S_f-D_f &=\max_{v\in V}(B_v-Z_v-O_v)
 =\min_{Cx=0,\ \|x\|_\infty\le1}\sum_I |a_i|(1-s_i x_i).
 \end{aligned}\tag{11}
$$
The first equivalence is equality in the real box dual, the second the support-function test on a centrally symmetric zonotope. For the maximum formula subtract $\|a-v\|_1$ from $S_f$ one coordinate at a time. In particular a minimizing $v$ when $D_f<S_f$ gives a **strict separating direction** already for the unsmoothed containment, with margin $B_v-Z_v\ge S_f-D_f$. Overlooking the overshoot $O_v$ can considerably overstate the actual loss.

Two useful quantitative substitutes follow without a residual bound. If $|B_v|\le Z_v+\alpha\|v\|_1$ for all $v$ with $0\le\alpha<1$, then $D_f/S_f\ge(1-\alpha)/(1+\alpha)$ by $\|v_*\|_1\le S_f+D_f$ for an $\ell_1$ minimizer. Or permit freedom also on $0<|a_i|\le T$: containment for the remaining fixed signs implies $D_f\ge S_f-2\sum_{0<|a_i|\le T}|a_i|$. Conversely a box optimum has total sign deviation on $|a_i|>T$ at most $(S_f-D_f)/T$. This is a clean sufficient route if one can prove **uniform** restriction and signed-discrepancy estimates on $V$. Density of zeros alone does not even imply that the zero columns have the necessary span: a direction supported on $I$ with nonzero sign sum defeats exact containment irrespective of $|J_0|$. Neither positive density for a fixed curve nor bounds on individual eigenvalues give the requisite simultaneous assertion, especially with sparse degeneracy rows. I obtain no improved unconditional exponent from (11) alone.

### 6.1 Exact primal and separating tests on all eleven W1 rows

The first eight are the disclosed H4 high/control pairs, ordered by level; the last three IDs are from round 2. Here `off` counts $i\in I$ with $x_i\ne s_i$, `free` counts $i\in J_0$ with $|x_i|<1$ in this particular optimal certificate. They are not minima over certificates. The last four columns display rounded **exact** values for a maximizing $v$ in (11). `--exact` prints the rationals.

```text
 ID    N    (a,b)           |J0| off free       S-D          Z_v       B_v-Z_v       O_v
101   210   5,1024           191   38   25      78.910      173.082      110.197      31.287
102   210   7,128            200   17   33      30.131       65.950       39.138       9.006
103   330   25,704           450   30   49      69.037      228.419       83.957      14.920
104   330   9,55             485    6   60      15.782       52.713       19.621       3.839
105   690   23,2025         1600    0  136       0            0            0           0
106   690   96,529          1166   20  126      49.680      656.081       58.654       8.974
107   714   289,6272         535  228   68    1182.923     1113.669     1866.513     683.590
108   714   9,119           1107   45  116     117.941      726.422      165.092      47.152
  9  1110   37,32768         848  395   81    2960.696     2639.309     4292.455    1331.759
 10  1110   640,729         1767  123  169     511.608     1778.668      709.488     197.880
 11  1218   343,59049        684  473   83    3997.723     2476.331     6200.164    2202.441
```

At 105 every one of the 4498 nonzero signs is fixed, and the 1600 zero columns absorb their negative sum with all coordinates in the box, giving $D_f=S_f=120903$. The ten strictly positive margins are certificates **against** literal equality. The exact containment condition is much more fragile than near equality.

## 7. Three new full-matrix stress cases

The new levels are squarefree, with $(N,D,M_1,s)=(1110,221,11493,8),(1218,233,13008,8)$. These are full rational calculations, not isolated new blocks. In the table $h=r_M/D_f$; the column `lift` is the verified primitive height, **not** an assertion of minimum when it is two.

```text
ID     r_M       S_f        D_f         D_f/S_f      h          lift  t_f   kappa_1    kappa_1-h
 9    49280    400141    397180.3040   .99260087   .12407463     2   [1,2]   [1,2]   [.875925,1.875926]
10     1728    338033    337521.3918   .99848651   .00511968     1     1       1      [.994880,.994881]
11   120960    506220    502222.2767   .99210279   .24084953     2   [1,2]   [1,2]   [.759150,1.759151]

ID   E=norm2^2    peak      argmax n   frozen lower (2)   nonzero integral entries   response/r_M
 9   2079.1971    3.57861      6251         44043.61                 910                     1
10   1648.5921    3.32080     10879         37633.27                 320                     1
11   2591.9555    4.73245     12857         44170.44                1502                     1
```

Thus all three have $D_f/S_f>0.99$. **All three peaks exceed the H4 maximum**, so the narrow empirical range did not persist. That is not evidence of a particular growth law. All three have $\kappa_1-h<2$ and $t_f\le2<s$. The rounded overhead equals $t_f$ here; the unrounded overhead is between $1/h$ and `lift`$/h$. Large unrounded ratios in this regime mostly reflect the integer floor. The data do not distinguish a ternary proper multiple from a ternary primitive solution or ternary infeasibility for 9 and 11. No result about the worst translate of the relation lattice is inferred from cheap lifts.

### 7.1 Construction and certificate boundary

The [integer engine](../checks/astra63_w20_spar4_post_h4_projection_covrad_check.py#L1-L420) adapts the disclosed Mode 2 source, SHA-256 `20caf4bc927895874484d4bed749a9510f0509d441aeecf266ff4204874d48b0` as pinned in the [scoring report](../h4_blind/H4_FINAL_SCORING_REPORT.md#L33-L43). It does not need any H4 files. It constructs the CRT projective-line Manin presentation, takes the minus quotient (rational cusps, no minus boundary), checks the genus, and acts by exact continued fractions including the bad $U_p$. Eichler–Shimura gives a full weight-two Hecke module. For a proposed cyclic vector $v$, the columns $X_n$ are a common denominator times $T_n v$; every coordinate sequence is a cusp row by the Hecke pairing. Full rank through Sturm is proved by modular elimination. Left and right simultaneous good eigenspaces are cut to lines with exact kernels; the signed target is independently generated by character sums and checked on **every** index. Self-adjointness of the good operators identifies the complementary rows, including all old multiplicities.

For each new stress target, scale the right line to $t$ satisfying $y t=r\alpha$, $yX=\alpha a$ for the left eigenrow $y$. Thus $Cu=0$ iff $Xu$ belongs to this right line. The proof of the gcd does **not** trust a proposed value or a truncated HNF: check
$$
 Xu=t,\quad au=r,\quad b t=q,\quad bX\equiv0\pmod q
$$
for an integer row $b$ and $q>0$. Every other isolator with $Xu'=c t$ then has $c=bXu'/q\in\mathbb Z$. This is an exact saturation certificate along the needed line. A modular HNF suggested $b/q$; folded columns $\sum_{d\mid k}a_d(f)X_{dn}$ on $(n,N)=1$ with $k=3,30,3$ respectively, a reduced integral correction lattice, continuous centering and randomized nearest-plane rounding supplied the three candidate lifts. Discovery algorithms, including unsuccessful reductions, are not used as proofs. The first large generic HNF route was slow; the smaller along-line certificate removes that bottleneck from replay.

For every row the embedded LP basis/signs are only hints. [The decoder](../checks/astra63_w20_spar4_post_h4_projection_covrad_check.py#L431-L462) solves the primal equations and transposed dual over the rationals, checking feasibility and equality of objective values. In particular the basic solution and vanishing auxiliary entries prove $Cx=0$ without a dense rational matrix multiply. The projection solves the exact band Gram system for the complementary projection, with $E,L^2$ and the squared diagnostic computed over $\mathbb Q$. The [replay and controls](../checks/astra63_w20_spar4_post_h4_projection_covrad_check.py#L543-L678) check the pinned rational results, sign losses, and lifts, including rejection of a response-preserving alteration at a zero coefficient. No floating output determines a verdict.

## 8. Mass tests: seven conductors, all 15 previously certified curves

Use $M_1=1+\lfloor\sqrt[3]{N^4-1}\rfloor$, $s=2^j$ for the least $j$ with $8j^3\ge\lceil\log_2 N\rceil^2$. Check adjacent integer cubes. Degrees below are the [round-2 period results](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L30-L119), not newly inferred from curve labels or from the masses. [This replay](../checks/astra63_w20_spar4_post_h4_projection_covrad_check.py#L463-L541) checks the signed minimal model, conductor and coefficients by PARI/GP `ellan`, a second route to the earlier trace sums. For every $Q\mid N$, $|a_{Qn}|=|a_n|$ by multiplicative reduction even if $(Q,n)>1$. Thus $S_{\rm ac}=\sum_{Q\mid N}\sum_{n\le Q/3}|a_n|$ with multiplicities; $L_{\rm ac}=\lceil m_f/S_{\rm ac}\rceil$. `L1` below is the analogous necessary height for W1.

```text
ID     N         m_f        M1    s         S1             s*S1    L1    S_ac    L_ac
 3   2534       49500     34547   8     1580011        12640088     1     9003       6
 9   1110       49280     11493   8      400141         3201128     1     4366      12
10   1110        1728     11493   8      338033         2704264     1     3722       1
11   1218      120960     13008   8      506220         4049760     1     5174      24
15   2730      430080     38155   8     1904690        15237520     1    14100      31
16   2730        8192     38155   8     1627458        13019664     1    11722       1
17   2730        6912     38155   8     1924588        15396704     1    14880       1
18   4290     1161216     69707   8     4730047        37840376     1    26862      44
19   4290      168960     69707   8     3898261        31186088     1    21788       8
20   4290       13824     69707   8     4859995        38879960     1    27932       1
21  53130  1579253760   1997346  16   622718744      9963499904     3  1064133    1485
22  53130     3833856   1997346  16   658698774     10539180384     1  1127689       4
23  39270    18579456   1334795  16   338108490      5409735840     1   677299      28
24  39270    61501440   1334795  16   365041224      5840659584     1   728253      85
25  39270     1327104   1334795  16   338214862      5411437792     1   676549       2
```

At ID 21, $121+48234375=48234496$, the correct ceiling is **1997346**, not 1987510. Thus $14/15$ meet the necessary ternary W1 mass test and **15/15** the slack mass test. The sole ternary failure was already present in round 2; the all-cusp comparison is new. Control 22 is $15625+48384=64009$. Both have 55280 labels and 39743 distinct indices $Qn$ versus 55296 in W0. At 21, $1484 S_{\rm ac}<m_f\le1485 S_{\rm ac}$, much stronger than the W0 necessary 528. This rules out raw cap 118 for these all-cusp endomorphism sums, but not slack W0 cap $16\cdot118=1888$. No full monster matrix, LP, degree recomputation, or positive W1 lift is asserted.

## 9. Replay, lists and Gate C

On a Linux worker with Python 3.12, NumPy, PARI/GP, clang and ld, run from the repository root:

```sh
python3 -B attacks/checks/astra63_w20_spar4_post_h4_projection_covrad_check.py --selftest
```

Add `--exact` for full rational diagnostics. The script is self-contained; the C continued-fraction kernel compiles to anonymous memory. Three replay processes by default; integer products have explicit size guards or arbitrary precision. The final fresh three-worker AWS self-test exited 0 in **67.239 s** wall (163.385 user, 2.181 system seconds). Discovery time is separate. Negative controls include the erroneous cube cutoff, wrong cap, both mass perturbations, altered dual denominator and target, nonintegral and response-preserving lift corruptions, changed zonotope data and changed projection digest. The script also checks the constant roundings, the two-by-two counterexample calculation and the first seven eta coefficients in the indicated subsequence. No full-wiki or proof-assistant run is part of this task.

### List B — proved / certified

* **Unconditional mathematical deduction**, using the standard inputs and round-3 estimates specified above: (1), the strip lemma (4), the smooth projection estimate (7)–(8), and the obstruction to a uniform complementary band frame below $M=N^{2-o(1)}$ in the fixed-power sense. The residual alone does not prove the stronger prefix result.
* **Structural deductions:** T9 and D-6 survive with the specified scopes; first-coefficient annihilation need not be an operator identity at old levels. The polar and discriminant formulas, the loss in Euclidean transference, the first-nongap unbounded weight-two family, and the W1 ternary bulk theorem distinguish four different notions of shortness.
* **Finite certificates:** fifteen positive slack mass inequalities, one W1 height-two mass refutation, eleven complete-space LP/zonotope and residual calculations, and three new signed primitive lifts. H4 was already public. No claimed minimum of two without an infeasibility proof.

### List A — open gaps and archive binding

* The $N^{1/12}$ real loss at W1, the hard-band residual of one target at that scale, and a genuinely uniform bound on last-direction or translate costs remain open. Exact heights for IDs 9 and 11 remain in $[1,2]$. No transfer of a higher-weight counterexample, or of a first-nongap one, to weight-two W1 is justified.
* **Logical arrow:** a W1 integral targeted operator of subpower height for every squarefree semistable target $\Rightarrow m_f\le |q|\le N^{o(1)}S_f\preceq N^2$ by Deligne. The converse does not follow from (1) or (10). The degree conclusion is of the strength of the qualitative Frey benchmark on its stated domain, not an unconditional result here. No odd-part or dyadic accumulation bound on $(k-2)U_2$ for the full family follows.
* **Archive-name audit.** There is no literal `ModularDegree.lean` or `AbcConjecture.lean` in the supplied statements archive. The actual degree target is [OBL-Z5-AXD and the six anchors](../../STRENGTH_LEDGER.md#L13-L32); the actual ABC clauses are [NaturalInequalityAt](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L18) and [the explicit tower and Statement](../../statements_only/statements_only/AbcInequalityRationals.lean#L27-L49). They require the specified tower of height 3 at $12n+90$, not just an unspecified all-epsilon constant. [SzpiroConjecture](../../statements_only/statements_only/SzpiroConjecture.lean#L169-L193) requires `OverField`, `ConstantComputable` and `OverRationals`, the latter bounding the maximum of $|c_4|^3,c_6^2,1728|\Delta|$ by the prescribed twelfth power for every globally minimal model. None is established by these cusp-space results.
* **Gate C: 0/6 universal anchors closed.** No new implication to ERH, Artin, Dedekind or the geometry anchor. Foundational leverage: the same cusp-width coordinates govern analytic separation and the operator test, while the saturated dual quotient distinguishes the arithmetic of one response from the geometry of the entire relation lattice. Neither distinction renames a degree bound into a proof.
