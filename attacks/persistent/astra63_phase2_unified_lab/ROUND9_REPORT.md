# Round 9 · What a double zero costs, and what a moving mesh detects

13 December 2026 · Gate C 0/6 · *Research plan* *(private archive)* · [Active corrections](../../wave-20/ACTIVE_ERRATA.md) · [Round 8](ROUND8_REPORT.md) · [Replay](replay_r9.txt)

The degree-twelve reflection formula admits simultaneous double zeros on every nonprincipal row of almost every prime modulus through $\beta=5/6$ **in a model with changed transition coefficients**. A moving grid of logarithmic size rules out that repair when theta inversion is retained. This distinguishes two concrete sets of analytic inputs. The arithmetic escape exponent is unchanged. The centre computation reaches 31. The selector test prices a genuine two-row word. The new square-divisor estimates save logarithms inside the former middle range, including for prime arguments. All new paper proofs await independent review.

## 1. LOAD-BEARING PROVED

### 1.1 The costs on one coset

**PROVED-FULL [theorem | unchecked | class].** Use the [spin characters and inertia table](../../wave-20/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L170-L212). Put $H=6_s$, $G=4_s+6_s$, $U=G+2_a$, $V=G+2_b$ in character notation. At $P=41959$ the untwisted conductor exponents for $H,G,U,V$ are respectively $4,6,8,8$, since the invariant dimensions are $2,4,4,4$. A nonprincipal character at a different prime q gives the following conductors and square-root lengths.

|channel|conductor|length|
|---|---:|---:|
|H|$P^4q^6$|$P^2q^3$|
|G|$P^6q^{10}$|$P^3q^5$|
|U and V|$P^8q^{12}$|$P^4q^6$|

A fixed base twist changes the fixed factors. The change at q is from tensoring an unramified representation by a conductor-one line. Write $\rho=\beta+i\tau$, $1/2<\beta<1$, $d=1-\beta$, $X\le q\le 2X$. For genuine primitive twists the [R8 sieve](ROUND8_REPORT.md#L155-L182) with degree $J=6,10,12$ gives a total zero count at most
$$
 X^{\max(1/2+3d,Jd)+o(1)}. \tag{1}
$$
Indeed the reciprocal length is $X^\lambda$ with $\lambda$ arbitrarily small. Power the sharp blocks of length $X^t$ by $\lceil 3/(2t)\rceil$, giving $3/2\le kt\le J/2$ up to the transition loss. The reflected bound is $X^{J-2J\beta+2\lambda d+o(1)}(X^2+L)L^{2\beta-1}$ at $L\le X^{J/2+\lambda}$, hence at most $X^{Jd+2\lambda+o(1)}$. A fixed number of derivatives adds powers of logarithms in these absolute moment bounds. Counting a double zero by inclusion in the value-zero set incurs (1) just once. In particular for any fixed $\eta>0$, outside $o(X/\log X)$ primes the largest single B coset has size at most $\min(r,X^{\max(1/2+3d,10d)-1+\eta})$ by Markov using the ten. This gives no automatic power saving from r when the second entry exceeds r.

Let $q-1=rD$, r prime with $r\nmid D$, and $\omega$ a character of order r. For one full coset $\psi\langle\omega\rangle$ and $H_0=\ker\omega$,
$$
 \sum_{j\bmod r}\left|\sum_{n\in I}a_n\psi(n)\omega^j(n)\right|^2
 =r\sum_{C\in\mathbb F_q^*/H_0}\left|\sum_{n\bmod q\in C}a_n\psi(n)\right|^2. \tag{2}
$$
The inner sums use $n\in I$. Orthogonality proves (2). Its squared operator norm is exactly r times the largest cell population by Cauchy and equality on a phase-aligned cell. On $I=[N,2N)$ it is $(1-1/q)N+O(q)$. For the pair with the centered derivative add the weight $\log(n/N)$. Each cell now has a two-row Gram matrix r times the sum of $(1,\log(n/N))^{\otimes2}$. Dividing by N gives uniformly the positive definite integral of $(1,\log u)^{\otimes2}$ on $[1,2]$ times $1-1/q$, up to $O(q/N)$ by summing over D progressions. Both squared singular values have order N for $N/q\to\infty$. There is no factor $r/q$ on these long blocks. An imposed zero and a vanishing derivative are unchanged by centering $-\partial_s$ at $\log N$, and dividing the derivative by a logarithm costs only a log power. This is an operator statement. The coefficients of the true twists are specified.

### 1.2 Simultaneous interpolation with the reflected term present

**PROVED-FULL [theorem | unchecked | class].** Here is an obstruction with common coefficients across the primes, genuine kernels and genuine root numbers. Fix one of the real, self-dual base representations $G,U,V$ above. Set $J=2b$ ($b=5,6$), $N=X^b$, $L_q=\sqrt{\operatorname{cond}}$ as in §1.1. Use $e=e_\chi\in\{0,1\}$ for the common real gamma shift in the twist. Let $f_e$ have Mellin transform
$$
 B_e(z)=\Gamma_{\mathbb R}(z+e)^J,\qquad
 \Gamma_{\mathbb R}(z)=\pi^{-z/2}\Gamma(z/2).
$$
Use the true real Dirichlet coefficients $a_n$ and root numbers $\epsilon_\chi$. For a real sequence A of subpower growth set
$$
 \Theta_{\chi,A}(t)=\sum_{n\ge1} A_n\chi(n) f_e(nt/L_q),\qquad
 \mathcal T_{\chi,A}(s;y)=
 \int_y^\infty\Theta_{\chi,A}(t)t^s\,\frac{dt}t+
 \epsilon_\chi\int_{1/y}^\infty\Theta_{\bar\chi,A}(t)t^{1-s}\,\frac{dt}t. \tag{3}
$$
For $A=a$ this equals the completed twist at all positive y. Indeed the monomial inductions stay entire, and Mellin inversion and their functional equations give $\Theta_\chi(t)=\epsilon_\chi t^{-1}\Theta_{\bar\chi}(1/t)$. The strip shifts here use the usual vertical decay of completed Hecke functions. For any A, (3) is entire and obeys exact reflection exchanging $(\chi,s,y)$ with $(\bar\chi,1-s,1/y)$, since $\epsilon_\chi\epsilon_{\bar\chi}=1$. In particular $y=1$ gives a genuine functional identity for the model. No unfolding of (3) for modified A is asserted.

**Interpolation theorem.** Fix $\rho$ as above, any fixed derivative order $h\ge0$, and any fixed finite set of distinct positive split points including one. For each X prescribe any collection of M distinct nonprincipal rows $(q,\chi)$, with
$$
 M\le X^{2bd+o(1)},\qquad 2bd\ge 1/2+3d. \tag{4}
$$
On these rows prescribe arbitrary jets through h of size $O(1)$ **in completed units** at each split. At real $\rho$ require conjugate data on conjugate rows and real data on real characters. There is a deletion of $o(X/\log X)$ whole moduli and one common real sequence A, differing from a only on $N<n<2N$ by at most $X^{o(1)}$, that attains every remaining prescription exactly. One can simultaneously preserve the separate theta values and any fixed number of their log derivatives at any fixed finite set of positive t on these rows. These additional constraints fix the point evaluations of the integrands.

For $V$ at $\beta\le5/6$ take **all** rows and prescribe $(0,0,1)$ for value, first and second derivatives. For $G$ at $\beta\le4/5$ take all rows and prescribe $(0,1,0)$. Intersect the retained primes and use separate sequences for the two degrees. One may give U value one as well. The genuine six can be left untouched. By (1) its zero count is $o(X^2/\log X)$ for $\beta>2/3$. Thus almost all rows can have the order pattern $(g,u,w,h_6)=(1,0,2,0)$ in this model for $2/3<\beta\le4/5$. At smaller real parts the interpolation of G, U and V still holds, while this argument gives no such conclusion for H. At such a point the local quotient $UVH/G^2$ is regular and nonzero. There is no assertion that the quotient extends holomorphically everywhere.

#### Proof of the interpolation theorem

**Independent residue norm.** Use independent uniform residues $v_q\bmod q$, including zero. For centered real functions $X_q(v_q)$ bounded by a fixed constant put
$$
 \mathcal N(X)=\mathbb E\left|\sum_q X_q\right|.
$$
With n sampled with a fixed smooth nonnegative probability bump in $n/N\in(1,2)$, the expectation of $|\sum X_q(n)|$ is comparable to $\mathcal N(X)$ up to an additive $O_A(X^{-A})$ for every A. The comparison constants are absolute. The negligible error may depend on the bump and A. For any four or fewer different primes, the joint law has this accuracy in total variation by Poisson summation on a modulus $\le16 X^4$ and $b>4$. We give the extra step needed to use just four such coordinates.

Take $\varepsilon=1/64$. Choose t so that $\sum_q E\min(|X_q|^2/t^2,1)=\varepsilon$, taking $t=0$ when the total nonzero probability is at most $\varepsilon$. Split into small $Y_q=X_q1_{|X_q|\le t}$ and large $Z_q=X_q-Y_q$. Put $A_1=\sum E|Z_q|$, $P_1=\sum\Pr(Z_q\ne0)$, $S^2=\sum E|Y_q|^2$. Then
$$
 P_1\le\varepsilon,\quad S^2=t^2(\varepsilon-P_1),\quad A_1\ge tP_1,\quad
 \sum |E Y_q|\le A_1 .
$$
Under either law the first moment is comparable to $A_1+t$, up to the negligible error. The upper bound is the triangle inequality and the small second moment after centering. Events with one large coordinate give at least $(1-P_1)A_1$ in large mass, by subtracting pair collisions. On those events the other small terms cost at most $P_1(A_1+S)$ by Cauchy applied with the one-large indicator for the specified coordinate, dropping the other restrictions, and three-coordinate independence. In particular $P_1S\le\sqrt\varepsilon A_1$. This covers $t=0$, $P_1\ge\varepsilon/2$, or $A_1\ge c t$ for any fixed small c. Otherwise the small sum has second moment at least $S^2-A_1^2\gg t^2$. Its fourth moment is $O(t^4)$ by centering, expanding and using $\sum E|Y_q-EY_q|^4\le 4t^2 S^2$. Interpolating between first and fourth moments gives first moment $\gg t$. Subtract $A_1$ with c sufficiently small. Polynomially many errors and square roots are harmless by taking larger A initially, or discarding $t+A_1\le X^{-A}$ in the lower bound. This proves the comparison.

For independent residues, multiplying each centered function by an arbitrary real scalar of magnitude at most one costs at most two in this norm. Introduce independent copies and apply Jensen, then condition on magnitudes of the symmetric differences and use the contraction inequality for independent signs (convexity in one sign at a time). The triangle inequality gives the factor two. Taking even or odd parts in $v_q$ costs at most one by simultaneous sign reversal of the residues.

**Polar estimate.** For a single character polynomial $X_q=\sum_\chi w_{q,\chi}\chi(v_q)$ and test data $b_{q,\chi}$,
$$
 \left|\sum w_{q,\chi} b_{q,\chi}\right|
 \ll \left(\|b\|_2+\max_q\|b_q\|_1\right)\mathcal N(X). \tag{5}
$$
Use the truncation above on real and imaginary parts. On small parts Bessel costs $O(S\|b\|_2)$, and on large parts each Fourier coefficient costs at most $2E|Z_q|$ since the unit mass is $1-1/q$. This also gives $\sum|w|\ll(\sqrt M+\max M_q)\mathcal N(X)$, where $M_q$ is the row count at q. Conversely an average of random signs costs only $\sqrt M$ in first moment by the second moment. On a full coset the coefficient sum r can have first moment at most one by summing the characters. These are the two obstructions for the unweighted single-value character polynomial.

**Uniform kernel inversion.** Write
$$
 W_{s,i;y}(u)=\int_y^\infty f_e(ut)t^s(\log t)^i\,dt/t.
$$
Its Mellin transform in u for $\Re z>\max(0,\Re s)$ is $B_e(z)\partial_s^i(y^{s-z}/(z-s))$. Include $s=\rho,1-\rho$ and the conjugates, merging equal s, with the respective lower limits y and $1/y$. Also include the separate theta kernels and their log derivatives at the chosen evaluation points. After division by $B_e$ these last transforms are $(-z)^i y^{-z}$. The whole list is independent over the complex numbers after removing duplicates. Distinct exponentials in z are independent over rational functions by ordering the positive bases along the real ray. For each base use distinct poles, triangular principal parts, and finally polynomials. The kernels are analytic for positive u by the gamma integral. Thus the corresponding real basis (real and imaginary parts for a nonreal pair) is independent on $(1,2)$ after any common positive dilation.

At $u=n/N$ the dilation is $N/L_q$ in a fixed compact subinterval of $(0,\infty)$. There is a finite grid in $(1,2)$ giving a uniformly bounded left inverse for these basis evaluations for every such dilation and both parities. Take local nonsingular minors and use compactness. All derivatives in u on the closed interval are bounded uniformly as well.

Apply a real dual functional to the desired jets. Normalize its total absolute coefficient mass to one. Use real-linear complex pairings $\Re\sum c\,\mathcal T^{(i)}$. At real $\rho$ symmetrize the coefficients on conjugate rows, adding the opposite rows when necessary. This costs at most a constant in sizes. For the additional theta constraints use the same conjugacy convention. The response per changed coefficient is
$$
 F(u,v)=\sum_q F_q(u,v_q)
$$
with centered functions of the residues. On each parity, the grid left inverse extracts the forward coefficient polynomials $\sum_\chi c_{q,\chi,i,y}\chi(v_q)$ in real and imaginary parts. Indeed the reflected functions have distinct s, even when the dual root numbers vary with the character. At real $\rho$ the symmetrized forward polynomials are real. At nonreal $\rho$ both parts are read from the two real basis entries. After discarding dual functionals annihilating the conjugacy-compatible subspace, use the symmetric representative for the mass normalization. The independent-norm contraction and parity projection show that the norms of all extracted polynomials, and $\mathcal N(\partial_u F(u))$ everywhere, are bounded by a constant times the largest grid norm D. The latter bound follows by applying the grid inverse to *all* components and then evaluating their derivatives.

Choose a fixed small smooth bump around a maximizing node. The comparison lemma there gives mean absolute response $\gg D$ at the frozen node. Replacing u by $n/N$ costs at most a constant times the bump width times D plus negligible error, by integrating the derivative estimate over the bump interval under the same sampling law. The negligible errors are absorbed since (5) and the mass normalization give $D\gg X^{-2}$. The bump is bounded, hence $\sum_{N<n<2N}|F(n/N,n)|\gg ND$. By (5) the support function of the unit coefficient box therefore dominates all target differences whose Euclidean norm plus largest per-prime absolute sum is at most $cN$ for a fixed sufficiently small c. Real convex separation proves simultaneous solvability. Additional homogeneous theta constraints cause no loss because their coefficient polynomials were included in the same norm estimate.

**Paying for genuine data.** Divide the genuine completed jets by $N^\beta$. Their Euclidean norm on the requested rows is at most $X^{bd+o(1)}$. Here are details to account for conductor variation and short blocks. On $n\asymp X^t\le N$, the kernels divided by $N^\beta$ have supremum plus dyadic variation $O(X^{-\beta t+o(1)})$ by contour shift or the integral for W. For the reflected part use $1-\beta<\beta$. Partial summation reduces to maximal sums of the same true coefficients against characters or conjugates. The coefficients are divisor bounded. Above $X^\lambda$, power by $k=\lceil3/(2t)\rceil$ and apply the primitive large sieve as in (1). The $2k$ moment is at most $X^{\max(1/2+3d,2bd)+o(1)}$ for fixed $\lambda>0$. For maximal prefixes one may first form the kth power with the cutoff on the **largest factor**. Binary partition that cutoff. Each product n has divisor-boundedly many factorizations and at most a logarithmic number of enclosing nodes per factorization, so summing squared coefficient norms costs only $X^{o(1)}$. Hölder on M rows and (4) give the claimed second moment. Below $X^\lambda$ use the trivial $X^{\lambda d+o(1)}$ and send $\lambda$ down to zero. Above N rapid decay and the ordinary second moment suffice, even for a fixed split below one. The estimates hold on the conjugate union as well.

Undo the division. The global Euclidean cost is $NX^{o(1)}$. The sum of squares of per-prime absolute sums is $\ll X N^2 X^{o(1)}$ by Cauchy. Discard $o(X/\log X)$ moduli to make their individual sums at most $NX^{o(1)}$, choosing a slowly growing subpower majorant with an extra logarithmic margin. The prescribed bounded jets cost less. Apply the box result with subpower radius. This completes the proof.

**Integral precision [theorem | unchecked | class].** For the ten, the changed coefficients may instead be integers with jet error $O(\sqrt{M\log(2M)})$ in completed units. Round fractional changes in their unit intervals while preserving the linear constraints until at most the number of real constraints remain fractional (an extreme point of the affine slice). Round those independently with unchanged expectation. Hoeffding and a union bound give the stated error because all transition weights are bounded. The same argument for U and V together rounds in the two embedded coordinates of $\mathbb Z[(1+\sqrt5)/2]$ by using its fixed real lattice basis. This preserves the conjugate pair and the divided-difference integrality of the coefficients. The error after division by $N^\beta$ is at most $X^{b(1-2\beta)+o(1)}$. Rounding therefore gives approximate zeros in the stated normalization.

### 1.3 Logarithmically many moving theta probes detect the repair

**PROVED-FULL [theorem | unchecked | class].** Fix a channel from §1.2, a compact subset of the s-plane, finitely many derivative orders and any $A>0$. Put $x=\log X$, $M=\lceil Kx\rceil$, $R=J(M+1)$, $t_0=x^{-3b}$, $h=b\log(x)/R$. For a real change $|\delta_n|\le X^{o(1)}$ supported in $N<n<2N$, let $F(t)=\Theta_{\chi,\delta}(t)$ and $F^*$ be the conjugate twist. The following estimate holds uniformly with K sufficiently large and any fixed $c>0$:
$$
 \max_{0\le i<R}|F(t_0 e^{ih})-\epsilon_\chi(t_0 e^{ih})^{-1}
 F^*((t_0 e^{ih})^{-1})|\le e^{-c x^2}
 \quad\Longrightarrow\quad
 \left|\partial_s^j \mathcal T_{\chi,\delta}(s;1)\right|\ll X^{-A}. \tag{6}
$$
Here i is a nonnegative integer in a **real** exponent, and the maximum starts at i equal to zero. In contrast to finitely many fixed split tests, the number and location of these tests both move. This is a stability theorem for the indicated interval of changes.

First $f_e(u)\ll\exp(-c_0 u^{1/b})$ for $u\ge1$ with some positive $c_0$. Invert on a positive line of real part comparable to a sufficiently small constant times $u^{2/J}$. Rotating the real gamma integral by $\pm\pi/8$ gives exponential decay in the imaginary part at a fixed exponential cost in the real part. Stirling on the real axis gives the bound. The ratios $n/L_q$ here are bounded above and away from zero. The reflected samples in (6) are thus $\ll\exp(-c_1 x^2)$ including all polynomial factors. The same estimate with another positive constant holds for the forward samples.

Move the Mellin line to $-e-2M-1$. The residues give powers $t^{e+2m}$ times polynomials in $\log t$ of degree at most $J-1$ for $0\le m\le M$. The remaining integral **after division by $t^{2M+e}$** is
$$
 \ll N X^{o(1)}\frac{C^{M+1}}{(M!)^J}\,t . \tag{7}
$$
Indeed recurrence from the gamma line with real part $1/2$ to $-M-1/2$ gives a denominator $\ge M!/2$ per factor. The fixed ratios and powers of $\pi$ cost $C^{M+1}$. The imaginary integral is absolutely convergent.

Let P be the scaled residue sum. At $t=t_0e^{kh}$ it is a sum of $z_m^k$ times polynomials of degree below J in k, where $z_m=e^{-2(M-m)h}\in(0,1]$. For real $R\le k\le 6R$, interpolate $z^k$ in z with multiplicity J at the $M+1$ nodes. The Newton coefficient of order i has magnitude at most $\binom{k}{i}$ by the divided-difference mean value theorem. The ith Newton basis polynomial has coefficient sum in absolute value at most $2^i$. The monomial coefficient sum is therefore at most $3^{\lceil k\rceil}$. Applying $(z\partial_z)^j$ at each node shows that these same coefficients extrapolate P from $k=0,\ldots,R-1$, including every log power.

For $1\le t\le Y=(B x)^b$ with B fixed, k lies in that interval for large X. On the probes the scaled data are still $\ll\exp(-c_2 x^2)$ since the scaling costs $\exp(O_K(x\log x))$. Apply (7) at the probes and the evaluation point. The contribution to $|F(t)|$ from the errors is bounded by
$$
 N X^{o(1)}\exp(O_J(M)) C^{M+1}(1+Y)^{2M+e+1}/(M!)^J .
$$
Choose B first to make the integrals above Y smaller than $X^{-A-2}$ by direct decay. Since $2b=J$, the $M\log x$ terms cancel in this last bound. Increasing K gives a saving of any prescribed power by the $-JM\log K$ term. The factors from integrating on $[1,Y]$ are polylogarithmic. Use $F^*=\overline F$ on the real ray. This proves (6).

**An exact-input consequence for genuine twists [theorem | unchecked | class].** The completed jets can be evaluated to $O(X^{-A})$ with the entire open interval $(N,2N)$ omitted from the input sequence. Keep the ordinary outside integrals in (3). For the missing band infer its samples by negating the inversion defect of the outside coefficients and dropping the reflected band there, exponentially small as above. Use the displayed interpolation on these samples, undo the scaling and integrate through Y. The proof of (7) gives the same error. One can truncate the outside input at $N(\log X)^{6b}$ by direct decay even at the smallest probe. This representation uses weights bounded by $\exp(O_A(\log X\log\log X))$ by the same estimates. It is a reconstruction statement. It does not replace (1) with a smaller absolute moment estimate.

### 1.4 One helper on all B-type orders

**PROVED-FULL [theorem | unchecked | class].** Use the [R8 split-prime descent and identity (5)](ROUND8_REPORT.md#L121-L182). The rank question concerns one $\chi_j=\psi\omega^j$ coset at a time. Label the additive Fourier modes by $\chi_j$, so that the corresponding raw twists use $\bar\chi_j$. Work with the negative additive phase and the scaling $q^{2s-1}$. On nonprincipal rows the raw anti-invariant difference has the additive factor
$$
 q^{2s-1}\frac{\sum_{u\in\mathbb F_q^*}e^{-2\pi i u/q}\overline{\chi_j(u)}}{q-1}.
$$
This is a holomorphic unit at $\rho$. At a B-type pole of $2_a$ of order $k_j$, the six has order zero, the ten has order $g_j\ge k_j$ and the partner has order $b_j\ge k_j$. Indeed the entire $H\,L(2_a)L(2_b)$ has nonnegative order and $G\,L(2_a)$ is entire. The companion V thus has order $g_j+b_j\ge2k_j$. The pole of the difference has precisely depth $k_j$. Interchange the labels for the other direction. Keep the required subset of B modes by coordinate projection, zeroing the others including the principal row. This projection assumes the subset for purposes of stating the identity. It does not decide it arithmetically.

Take a common trace-zero helper $\ell$ away from the conductors and the same determinant $\Delta_\ell$ on both channels. Put $\omega(\ell)=\zeta^h$ with $\zeta=e^{2\pi i/r}$. On the Fourier transform $x_t=\sum_j c_j\zeta^{jt}$ of the coefficients at the **largest** depth, the summed lift is
$$
 (T_\ell x)_t=-A x_{t+h}-B x_{t-h},\qquad
 A=\Delta_\ell\psi(\ell),\quad B=\ell^{2\rho-1}\overline{\psi(\ell)} . \tag{8}
$$
One may instead stratify the modes by exact depth before taking each leading term. The two shift terms in R8 (5) give (8). Unequal helper traces mix in the sum channel with coefficient $(a_\ell-b_\ell)\ell^s/2$, so this simplification is unavailable there. Equation (8) preserves every active pole order since $|B|>1=|A|$. For any shift-invariant norm the lower and upper factors are $|B|-1,|B|+1$. In the normalized inner product linear in the first variable put $w=-\langle T_\ell x,x\rangle$. Then
$$
 C_h=\sum_j |c_j|^2\zeta^{jh}=\frac{\bar A w-B\bar w}{1-|B|^2}.
$$
This follows by solving $w=A C_h+B\bar C_h$. Thus the mixed correlation also gives the phase of this autocorrelation.

**Rank including depths.** Keep the full principal parts of the difference, writing $z=s-\rho$. Apply the analytic multiplier of (8) on each coordinate modulo holomorphic germs. For $h\ne0$ the eigenvalues $-\lambda_j=-A\zeta^{jh}-B\zeta^{-jh}$ are distinct, since a collision of two unit nodes would imply $|A|=|B|$. The derivative of each multiplier is nonzero. For an input with depths $k_j$ its cyclic minimal polynomial is exactly
$$
 \prod_{k_j>0}(T+\lambda_j)^{k_j}. \tag{9}
$$
Indeed an analytic multiplier minus its value has a simple zero, so the jth principal part is killed exactly by a polynomial having that multiplicity there. Distinct factors are coprime. Thus the orbit rank is $\sum k_j$, and the squarefree degree is the desired support count. For a fixed helper the exceptional $h=0$ implies $q\mid\ell^D-1$. Over $r>X^a$ with $a>1/2$ this costs $O_\ell(X^{2-2a}/\log X)$ primes by taking the log of the product over $D\le2 X^{1-a}$. No bound on k is inferred from a cyclotomic linear combination.

**Actual lifts versus algebraic iteration.** Write S for multiplication of the argument by $\ell$ at level q and $b=\ell^s$. The complete norm from $\ell^m q$ over all lifts has operator $C_m=b^m a_{\ell^m}-\Delta_\ell b^{m-1}a_{\ell^{m-1}} S$ for $m\ge1$, $C_0=1$, by additive orthogonality and the unramified Euler recurrence. Removing nonunit lifts gives $C_m-(b^2/\ell)S^{-1} C_{m-1}$. At trace zero this equals
$$
 (-\Delta_\ell b^2)^{m/2}(1-1/\ell)\quad(m\text{ even}),\qquad
 (-\Delta_\ell b^2)^{(m-1)/2}T_\ell(s)\quad(m\text{ odd})
$$
for positive m. Here $T_\ell(s)=-\Delta_\ell S-(b^2/\ell)S^{-1}$. In particular the algebraic iterates in (9) are not supplied by higher powers of the same helper. Two *different* trace-zero helpers in the same residue class modulo q with the same determinant give a nonsingular two by two system for $S,S^{-1}$ since their $|b^2/\ell|$ differ. For the determinant-one lift such pairs exist in every unit class at fixed $q\ne P$ by Chebotarev. The two fields are disjoint because the lift is unramified at q and each nontrivial subfield of the qth cyclotomic field ramifies there. There is no uniform bound on helper sizes in this assertion.

### 1.5 Finite tests of the preceding assertions

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Kernel, alias, mesh and helper script](scripts/packet_r9.py) · [receipt](packet_r9.json). At $q=83,r=41$ all odd characters form one nonprincipal coset. On $[8300,16600)$ each of the 41 cells has 200 terms, giving squared norm 8200. The smaller eigenvalue in the first centered two-column cell is between 277 and 278, the larger between 9466 and 9467.

At $\rho=4/5$ take the six indices congruent to one modulo q given by $n_i=83\lfloor L_q(7+i)/(7\cdot83)\rfloor+1$, $1\le i\le6$. Use the actual conductors of G and V. The odd twists have $e=0$. The six rows are the three kernels at $\rho$ and the three at $1-\rho$, split at one. Their determinant signs are both positive and their base-ten log floors are $-125,-141$. The solves give forward increments $(0,1,0)$ and $(0,0,1)$ respectively with all reflected increments zero, simultaneously for the 41 twists since $\chi(n_i)=1$. This tests linear response with very large coefficients. It is not a computation of 41 L-values or a finite small-coefficient bound.

For reproduction, invert $B_0(z)i!/(z-s)^{i+1}$ on $\Re z=2$ with step $1/48$ and height 64. On the closed strip $1\le\Re z\le3$, the gamma rotation by $\pi/8$ gives $|\Gamma_\mathbb R(z)|\le4 e^{-\pi|\Im z|/8}$. The remaining rational factor is at most 250, and $u^{-\Re z}\le1$. The trapezoid strip bound (shift the two geometric correction integrals to the edges) and the geometric tail are together at most $10^{13}(e^{-96\pi}+e^{-80\pi})<10^{-85}$ per entry. The interval solve checks residual widths below $10^{-30}$. The Cauchy columns after removing gamma were also checked by exact determinants modulo 1000003 at $4/5$ and $1441/2000+i/3$ including conjugates. The extrapolation check uses multiplicities 10 and 12 at $1,1/4,1/16$, both $k=4R$ and $4R+1/2$, and verifies all confluent identities over the rationals.

Helpers 17 and 23 have trace zero on the oriented ledger and shifts 15 and 19 for generator 2. On the specified **synthetic** depth vector with $(\beta,\tau)=(4/5,1/7)$ the support and cyclic degrees are 32 and 63. The two squared norm ratios are in $(30,31)$ and $(45,46)$. The script checks transformed coefficients, autocorrelations, companion orders and the first ten prime-power formulas. The receipt contains no observed pole.

### 1.6 The actual signed centre through order 31

**EXACT-COMPUTED [theorem | unchecked | instance].** Keep the [R8 normalization and sign theorem](ROUND8_REPORT.md#L9-L44), $s=2-3v/2$, $\gamma=\Gamma((s+1)/2)$. Include $\gamma^{\deg}$ but omit the conductor and $\pi$ exponentials as there. For the true functions
$$
 D=(a-b)^2/5,\qquad T_n=[v^n]G^2(1-D)/(1-v)^{11},
$$
all $T_0,\ldots,T_{31}$ are strictly positive. In particular $189\cdot10^6<T_{31}<3775\cdot10^6$. The computed enclosure for $T_{32}$ contains zero. The coefficients of D are positive through six and negative from seven through eleven. Its order-twelve enclosure contains zero. [Ledger extension](scripts/gcells_r9.cc) · [input seals](scripts/chart_r9.py) · [interval proof](scripts/centre_r9.py) · [all endpoints with scale $10^{18}$](centre_r9.json).

**Arithmetic.** At the earlier cut $Q=1206000000$ retain 60,741,361 oriented unramified primes and 4,011 higher powers. For each power take the doublet traces by the determinant-one recurrence. The ten has trace $x^5-3x^3+x$ on a powered element of trace x. At P the ten contributes $-4$, the doublets zero, and $P^2>Q$. Use the scalar zeta logarithm with P included. The prime bins have centre h and relative displacement at most $1/16$. Write $u=2-s$, expand $(1+w)^{u-2}$ through degree 45. For $|u|=|w|=1/2$ its modulus is at most $4\exp((\log 2)/2)$ using the absolute log series. Cauchy thus bounds the dropped prime terms per bin of m primes in coefficient j of u by
$$
 2^j\,100m\,h^{-3/2}8^{-46}\cdot 8/7
$$
including the trace bound ten. The prime powers use direct series arithmetic. The coefficient intervals include all these errors before the change of variable.

**Common error.** Let $A,B,G_0$ denote the partial products including the full gamma factors. Write $W=G_0^2/(1-v)^{11}$, $T^0=W(1-(A-B)^2/5)$. The omitted scalar log $R=\log\zeta(2-3v/2)-J_\zeta(3v/2)$ has nonnegative coefficients, where $J_\zeta$ is the matching log through Q. Put $E=e^{20R}, H_1=e^{2R}-1$. The ten-square relative error is majorized by $E-1$ and each doublet relative error by $H_1$. Expanding the square difference, bound the following pairs (known germ, majorant of multiplier) separately and sum:
$$
 (T^0,E-1),\quad
 (2W(A-B)A/5,EH_1),\ (2W(A-B)B/5,EH_1),\quad
 (W A^2/5,EH_1^2),\ (2WAB/5,EH_1^2),\ (W B^2/5,EH_1^2).
$$
For every pair $(F,M)$ use $|[v^i](F e^{Lv})|$ convolved with the coefficients of $e^{-Lv} M$ where $L=3\log Q/2$. This is valid before taking absolute values because every omitted Euler log is a sum of exponentials with rate at least L. Products with at least one omitted factor retain nonnegative rates after the shift, term by term in the majorant. This also justifies applying the shift to the unknown signed multiplier. Independent estimates on the four terms of degrees $20,24,24,24$ instead reach order 29. The script retains the smaller error. The distinction between a positive finite prefix and the eventual signed polynomial in R8 is essential.

### 1.7 Square cofactors in the upper part of the middle range

**PROVED-FULL [theorem | unchecked | class].** All logarithms are natural. For odd $r\in[X,2X)$ let $P_*(r)=r^{16}+16$. Count arguments with **any** $y>0$ satisfying $y^2\mid P_*(r)$ and
$$
 y\ge X^{15/2}/(\log X)^\kappa . \tag{10}
$$
Use $h=0$ for odd integers, $h=1$ for prime arguments. For fixed $0\le\kappa<(\log16-h)/2$ the count is
$$
 \ll X(\log X)^{-h-\lambda+o(1)},\qquad
 \lambda=\frac{1-16^{-\theta}-\theta(2\kappa+h)}{1+\theta}>0 \tag{11}
$$
for any fixed $\theta>0$ giving positive numerator. The two limiting cutoffs are $1.38629436\ldots$ and $.88629436\ldots$. For instance $(h,\kappa)=(0,1),(1,1/2)$ each give $\lambda>.03209$ at $\theta=1/16$. Compare the earlier integer-only limit $15/32$ from [R8 §1.8](ROUND8_REPORT.md#L278-L319). Keep that earlier bound where stronger. These are **argument counts**. There is no division by the number of possible moduli.

**Simultaneous selector version.** In the following table $t=p^4$. Use $C=t-1$, $A=-F^4$, $B=-16tC$ on plus and $B=16t^2 C$ on minus. Polynomial signs do not affect divisibility.

|factor|plus|minus|
|---|---|---|
|F|$2t-1$|$t-2$|
|D in the pencil|$1-4tC$|$t^2+4C$|
|G in the pencil|$-A-8B$|$-A-8B$|
|two endpoints|$A+2B,A-4B$|$A+2B,A-4B$|

For each of these ten polynomials P of degree m in p replace $15/2$ by $(m-1)/2$ in (10). The same conclusion holds with
$$
 \lambda=\frac{1-(2^{-\theta}+4^{-\theta})/2-\theta(2\kappa+h)}{1+\theta},
 \qquad 0\le\kappa<\frac{(3/2)\log2-h}{2}. \tag{12}
$$
For $h=1$, the upper limit is $.01986038\ldots$. At $\kappa=.01,\theta=1/64$ one has $\lambda>.0001599$. The union over all ten factors has this bound. In particular, on a density-one set of prime arguments the upper edge for F is below $X^{3/2}$ by a log power, and that for **both** G factors and every endpoint is below $X^{15/2}$ by a log power.

#### Recording the roots of the cofactor

Write $s=|P(n)|/y^2$. Omit finitely many bad primes throughout the root counts, including those of the leading coefficient, constant term, discriminant and 2. Write $\rho_l$ for the number of roots modulo l. Call a cofactor admissible when every good prime dividing it has a root. Write $W_0(s)=\prod_{l\mid s,\ \mathrm{good}}\rho_l$ on admissible s, zero otherwise. In each case
$$
 \sum_{s\le T} W_0(s)\ll_P T. \tag{13}
$$
Indeed the polynomials are irreducible over $\mathbb Q$. For the good part choose, at each prime power, a degree-one prime ideal in a root field raised to that exponent. This gives distinct ideals for the choices counted by the weight. The usual fixed-field ideal counting bound is $O_P(T)$, and summing over the bad part costs a convergent geometric product.

For the binomial, at most eight odd arguments in the block have a given s by the [determinant spacing](ROUND8_REPORT.md#L280-L295). Every good root prime splits completely in its degree-sixteen field and $\rho_l=16$. For F and D there are $O(1)$ arguments per s by the same fixed-ratio spacing for $x^2-c=s' y^2$ with $s'=s$ or $2s$. Use $2F=(2p^2)^2-2$ on plus, $F=(p^2)^2-2$ on minus, $-D=(2t-1)^2-2$ on plus and $D=(t+2)^2-8$ on minus. For example the nonzero absolute integer $|x_2y_1-x_1y_2|$ is at most $c(x_2/x_1-x_1/x_2)/\sqrt{s'}$ for large x, giving the uniform bound.

For a quartic in t, let $m_l$ count the roots t modulo l attained as fourth powers of units. Thus $\rho_l=m_l d_l$ with $d_l=\gcd(4,l-1)$. The following sharper bookkeeping permits the reciprocal G and all endpoints:
$$
 \#\{n:|P(n)|=s y^2\text{ for some positive }y\}
 \ll_P \prod_{l\mid s,\ \mathrm{good}}m_l . \tag{14}
$$
Count positive n and admissible s. For each indicated l record the actual t root. Work in the fixed splitting field of the quartic in t, with distinct roots $\alpha_i$. Outside the fixed bad places the factors $t-\alpha_i$ are integral and pairwise coprime. At places over $l\mid s$ the selected t residue specifies the unique vanishing factor at that place. Its valuation has parity $v_l(s)\bmod2$ since these primes are unramified. At other good places all valuations are even. Hence for fixed labels each $t-\alpha_i$ lies in a bounded number of square classes, uniformly in s. Ratios with the same parities belong to the finite group of classes with even valuations outside the bad set, by the S-unit theorem and finiteness of the class group.

For each of these boundedly many tuples adjoin the corresponding square roots of class representatives. This is a field of uniformly bounded degree, although the field can vary. In it let $z_i^2=t-\alpha_i$. All $z_i\pm z_j$ for $i\ne j$ are units away from the fixed bad rational primes because their product is a root difference. Apply the uniform two-variable unit equation theorem (Beukers–Schlickewei, *The equation $x+y=1$ in finitely generated groups*, 1996) to
$$
 \frac{z_1-z_2}{z_1-z_3}+\frac{z_2-z_3}{z_1-z_3}=1.
$$
The ranks are bounded by the degree and the number of bad primes alone. Each value $u=(z_1-z_2)/(z_1-z_3)$ determines only boundedly many t. Put $v=z_1-z_3$. Then $2z_1v=v^2+\alpha_3-\alpha_1$ and
$$
 u(1-u)v^2=\alpha_2-\alpha_1-u(\alpha_3-\alpha_1).
$$
Here $u(1-u)\ne0$. This proves (14). Recording **only the root t** saves the fourth-root multiplicity at every good prime.

Consequently, in all selector cases the number per admissible s is at most a constant times $W_0(s)/\prod_{l\mid s,\ \mathrm{good}}d_l$, since each attained root has $d_l$ preimages. For the binomial take $d_l=16$ on its support. The same estimate holds there by spacing.

#### Lower tail of the logarithmic weight

Set $L=\log\log X$ and $z=X^{1/(200L)}$. For a random argument in the designated block define
$$
 S(n)=\sum_{\substack{l\le z\ \mathrm{good}\\ v_l(P(n))=1}}\log d_l .
$$
Every such prime survives in the cofactor for **every** square extraction. For $\theta>0$ let $\gamma=1-16^{-\theta}$ in the binomial case and $\gamma=1-(2^{-\theta}+4^{-\theta})/2$ in the selector case. We claim
$$
 \mathbb E e^{-\theta S}\le(\log X)^{-\gamma+o(1)}. \tag{15}
$$
At a good prime the exact-once density is $\rho_l(1/l-1/l^2)$ for integers and $\rho_l/l$ for prime arguments, using the unique lift of every simple root. For the binomial the sum of $\rho_l/l$ through z is $\log\log z+O(1)$ by splitting. For the selector root fields the same sum divides equally, up to $O(1)$, between the two odd classes modulo four. Indeed each field has a real embedding, hence is disjoint from $\mathbb Q(i)$. The group fixing a chosen root surjects onto the order-two group on i. Counting fixed points on each coset gives mean one in each class. The fixed-field Chebotarev prime theorem and partial summation give the asserted Mertens estimates. This proves the needed weighted mean even when a prime has several attained t roots.

For detail on the growing cutoff, apply the even Bonferroni truncation at $2\lceil10 L\rceil$ to the product with factors $1-(1-d_l^{-\theta})1_{v_l=1}$. In each term expand the exact-once indicator as the difference of the root tests modulo l and $l^2$. The resulting moduli are at most $X^{.22}$ for large X. Each modulus occurs from a unique set and exponent pattern. It carries at most $16^{2\lceil10L\rceil}$ residue classes. Thus integer counting errors are negligible, including parity restriction. For prime arguments Bombieri–Vinogradov on these moduli absorbs the fixed power of $\log X$ in the number of classes with arbitrarily many log powers to spare. All classes are units. After dividing by the prime count the same conclusion holds. In the independent product the discarded tail is bounded by $\sum_{j>2\lceil10L\rceil}((1+o(1))L)^j/j!$, negligible compared with $e^{-\gamma L}$. The full product gives (15) since $\log\log z=L+o(L)$.

Now $S<aL$ costs $O(X(\log X)^{-h-\gamma+\theta a+o(1)})$ by Markov. On the rest $s\ll X(\log X)^{2\kappa}$ by (10), and the product of $d_l$ over s is at least $(\log X)^a$. Equations (13)–(14) and spacing give $O(X(\log X)^{2\kappa-a})$ arguments there. Balance at $a=(\gamma+2\kappa+h)/(1+\theta)$. This proves (11) and (12). The allowed limits follow by taking $\theta$ down to zero.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Field and local tests](scripts/arithmetic_r9.py) · [receipt](arithmetic_r9.json). The two degree-four and two degree-eight polynomials each have two real roots. The six degree-sixteen selector polynomials have four each. The binomial has none. The script certifies irreducibility, verifies the root counts by both fourth-power enumeration and polynomial gcd at the good primes from 5 through 700, and encloses the exponents by directed arithmetic.

### 1.8 What remains in the moving selector price

**PROVED-FULL [theorem | unchecked | class].** Use the [R8 repeat notation and moderate-prime estimate](ROUND8_REPORT.md#L232-L277). For $Z=X^{31/32}$ let $R_{>Z}(P)=\prod_{l>Z}l^{(v_l(P)-1)_+}$ and
$$
 W=R_{>Z}(F)^4 R_{>Z}(D)R_{>Z}(G)
       \min_{k=2,-4}R_{>Z}(T_k).
$$
Write $Y(P)=\prod_{l>Z}l^{\lfloor v_l(P)/2\rfloor}$ and $O(P)=\prod_{l>Z,\ v_l(P)\ \mathrm{odd}}l$. Then exactly
$$
 R_{>Z}(P)=Y(P)^2 O(P)/\operatorname{rad}_{>Z}(P).
$$
In particular $Y(P)\le R_{>Z}(P)\le Y(P)^2$, and at valuations at most two equality holds on the left. Equations (10)–(12) bound every Y simultaneously, with all hits included. They do not allow replacing an arbitrary R by Y. Off the $O_\epsilon(X^{31/32+\epsilon})$ moderate exceptional set,
$$
 W\le J_8^3 J\min(r,s)\le X^{1/8}W.
$$
Thus at prime arguments, after the further log-saving deletion, a single double hit responsible for $J_8^3J\min(r,s)\ge X^{69/16-\eta}$, $0\le\eta<1/8$, must lie in
$$
 [X^{67/64-\eta/4},X^{3/2}/(\log X)^{.01})\quad\text{on F},\qquad
 [X^{67/16-\eta},X^{15/2}/(\log X)^{.01})\quad\text{on G}.
$$
D alone is too small in this case, and an isolated endpoint hit drops out. The new G statement works on both orientations.

**A limitation of complete local statistics [counterexample | unchecked | class].** Consider the data of both tuples of polynomials at every finite place as functions of one local argument, up to a common argument isometry at each prime. Include all joint complete-period counts of output valuations or congruences at all depths, all joint frequencies across any finite prime set, the unit restriction, the fourth-root rotations and inversion on units. Inputs are unlabelled within each complete period. Even keeping the argument maps equal to the identity at all primes up to X, these data admit realizations in which the formal W exceeds $X^{69/16}$ at **every** prime start in $[X,2X)$ in **both** orientations, for every sufficiently large X. The construction is blockwise and only changes the local parametrizations. Integer polynomial evaluation at the diagonal lies outside this example.

Assign distinct primes $l\asymp X^{11/10}$ to the pairs $(p,j)$, splitting completely in the fixed splitting fields of both F factors and $\mathbb Q(i)$. There are enough by the prime theorem for a fixed Galois extension. For each p discard primes dividing $(p^8-1)F_+(p)F_-(p)$, costing $O(1)$ per assignment. Choose a unit b with $v_l(F_j(b))=2$ by simple lifting and choosing the third digit. The two orbits of p and b under the order-eight group generated by fourth-root rotations and inversion are free and disjoint modulo l. Indeed their fourth powers are compared up to inversion and the marked root has fourth power 2 or $1/2$. Swap the residue balls of p and b by translation, and transport that swap to all translates by conjugation. Fix the remaining balls. This is an involutory isometry, commuting with the group. Apply it to the input of **every** polynomial at l. All specified full-period statistics are preserved by a permutation modulo every power and CRT. The new factor $l^4\gg X^{4.4}$ alone crosses the budget. Its square fits within the quartic size and within the surviving middle interval.

The same construction can isolate the multi-hit issue. For each pair assign five different completely split primes of order $X^{1.01}$, one for each of $F,D,G,T_2,T_{-4}$ in the tuple. The defining polynomials in t are separable, nonzero at $0,\pm1$. Exclude their finitely many bad primes and the $O(1)$ per p making $p^4$ or $p^{-4}$ a selected root modulo l, or $p^8=1$. The same argument works on every assigned orbit. The designated F contribution alone has order $X^{4.04}$, while the designated joint contributions give $W\gg X^{7.07}$ including the minimum. This assertion only uses lower bounds from the designated coordinates. Neither construction preserves a simultaneous archimedean product formula for these new values. A proof using the actual diagonal or incomplete argument intervals lies outside this obstruction.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Six swaps](arithmetic_r9.json) for $p=1009,1013,1019$ use $l=2089,2113,2129,2273,2281,2393$ in order. The [checker](scripts/arithmetic_r9.py) verifies the exact depth, free orbits, group commutation, involution and distance on 64 probes modulo each $l^3$. The numerical crossing uses $l^{64}>p^{69}$.

### 1.9 The centered finite frame on a projected modular word

**EXACT-COMPUTED [theorem | unchecked | instance].** Use the *finite test at the specified revision* *(private archive)* on the [frozen 2730k selector](selectors_r3.json). The comparison here is on a modular projection with specified metrics. It supplies no identification with a period map of a separate reconstruction.

**Rows and scalar.** Project the 66 signed entries onto $2730\mathrm{k}1$ and $2730\mathrm{l}1$, both of sign $(+,-,+,+,+)$ in order $2,3,5,7,13$. One map reads the signed Fourier coefficients. For the other, take both rational modular symbols of each elliptic curve. Check each Atkin–Lehner sign on both symbols and apply the entire signed sum over 32 involutions. Then apply the prime operators and prime-power recurrences on those same symbols. The maximum prime used is at most 41. Recover each scalar from a nonzero entry and check the whole vector. At bad primes the recurrence is the ordinary U-power on these newforms. The two flattened projected maps satisfy every cross-product equality on the $132$ entries. The common ratio is **32**, of norm 32 over $\mathbb Q$, with valuation five at 2 and zero at all odd primes. The signed word totals are $(13440,0)$ and $(430080,0)$. This compares the same identified signed chain, prior to metric normalization.

**Integral charges.** Partition into whole signed Walsh sums at $n=1,2,3$ and all the remaining terms together. This is a map from four integral generators, with the fourth mapping to the sum of its 63 indicated columns. No term is dropped. In Fourier normalization the four images are
$$
 (-1,-1),\quad(-1,-1),\quad(1,1),\quad (13441,1).
$$

|map to $\mathbb Z^2$|Smith factors|index|common multiplier for every ambient vector|
|---|---|---:|---:|
|66 Fourier columns|$1,10$|10|10|
|66 Walsh columns|$32,320$|10240|320|
|4 Fourier blocks|$1,13440$|13440|13440|
|4 Walsh blocks|$32,430080$|13762560|430080|

The largest Smith invariant is used only for the exponent of the finite cokernel. Grouping costs index 1344 inside either preceding image. Use the four-block image lattice as target for the surjection.

**Metric and slopes.** In Fourier normalization give the target the Euclidean metric and each source generator the length of its displayed image. The four complex maps in orthonormal coordinates are the unit directions. Thus $\Delta=t=4$, $D=D'=2$, $G_{\rm source}=I$, $e=0$ and
$$
 Q=3P_{(1,1)}+P_{(13441,1)},\qquad
 \eta=\frac{2\operatorname{tr}(Q^2)}{16}-1
 =1-\frac{3\cdot13440^2}{8(13441^2+1)}
 =\frac{56461441}{90330241}.
$$
Here $P_v$ denotes the orthogonal projector onto the indicated line. With the first three sources active and the fourth inactive, $p=c_e(p)=1/4$ and $y=1/2$. Writing $F_\eta(c)=(2c+\eta+\sqrt{\eta^2+4\eta c(1-c)})/(2+2\eta)$, the centered bound gives $y\le F_\eta(1/4)\in(.63140,.63141)$. The one-cut inverse lower bound on $\eta$ is $1/4$.

For the integrated inequality use slopes minus log length and the image lattice just specified. The diagonal vector is primitive and shortest, since every independent vector has perpendicular length at least $13440/\sqrt2$. The quotient has exactly this length by the determinant. Write $a=-\log\sqrt2$ and $B=\tfrac12\log((13441^2+1)/2)$. The source slopes are $a,a,a,a-B$ and the target slopes $a,a-\log6720$. On the full interval $[a-B,a]$ the high sources map into the first target line at every interior cut. The target low-rank fraction is bounded by y, becoming zero below its lower slope. Thus $s=a-B/4,\ U=B/4,\ H=3B/4,\ \alpha=1$ in the supplement and
$$
 c=c_e(U/B)=1/4,\qquad x=\frac{U+s-\mu(C)}B=\frac{\log6720}{2B}\in(.48107,.48108),
 \qquad \eta\ge\frac{(x-c)^2}{x(1-x)}\in(.21389,.21390).
$$
The inequality passes with room. Scaling the target image and corresponding source lengths by 32 shifts every slope by $-\log32$ and preserves this test. These choices of metrics and the partition are explicit inputs. [PARI and interval replay](scripts/frame_r9.py) · [projected entries, lattices and bounds](frame_r9.json).

### 1.10 Verification boundary

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Verifier](scripts/verify_r9.py) · [worker replay](replay_r9.txt). In a writable scratch copy with the earlier lab scripts, Python 3.12, python-flint 0.9.0, SymPy, PARI/GP with elldata, a C++17 compiler and GMP, use `python3 -B -O -u scripts/verify_r9.py --selftest`. Supply the authenticated R6 prime segments and moment cells as in [R6](scripts/cusp_r6.py), the earlier R6 and R3 receipts and selector. The integrated run recomputed all four receipts, reusing the source-keyed ten moments and symbol projection produced in this round. A fresh scratch directory with those two caches absent recomputes them. The driver checks the ledger and moment fingerprints.

|receipt|rejected|direct invariant|regeneration|
|---|---:|---:|---:|
|centre|106|56|50|
|frame|156|156|0|
|moving arithmetic|64|55|9|
|twist packets|268|240|28|
|total|594|507|87|

All 594 distinct changes were rejected. They include corrupted cutoffs, interval endpoints, scalar disagreement confined to one block, Smith factors, lift digits, Mellin ranks, jet increments, companion orders, mesh coefficients, wrong phase shifts and conductor exponents. This does not independently verify the complex analysis, large sieve, class-field arguments or asymptotic constants.

## 2. CONDITIONAL / PARTIAL / NUMERIC

* **B-type escape.** Keep the [R8 closing theorem](ROUND8_REPORT.md#L139-L182). For $a=.67701,\beta=.7205$, the six-count margin $1+a-6d$ is $.00001$. The ten and twelve exceed $1+a$ by $1.11799,1.67699$ respectively. A power saving from r on the largest genuine B subset of the required cosets on the retained prime blocks is still missing. At $\beta=.8322975,a=.67702489$ the ten excess is $11/10^8$. A family with one coset per q and $r\le X^{a+o(1)}$ would then fit the simultaneous model. The predecessor theorem supplies a **lower** bound on r, not this upper bound. For larger r the twelve alone still fits the all-row model. There is no new unconditional improvement over the audited published-component $.83229751058563\ldots$ here. The $.832078115333\ldots$ preprint shift remains subject to the quadrature check in the active corrections.
* **Moving mesh.** Equation (6) detects an isolated transition repair. To use it for actual repulsion, control the signed outside contributions reconstructed in §1.3 uniformly on a concentrated coset. Their absolute extrapolation cost is too large for (1). In particular a fixed nonvanishing mollifier preserves zero orders of the model at a split. An argument using full coefficient multiplication after unfolding has further information.
* **Centre.** The [R8 eventual polynomial](ROUND8_REPORT.md#L23-L44) has positive sign for two regular channels and negative sign for a central pole. Infinitely many nonnegative coefficients would suffice. The interval through order 31 does not supply them. No central order is excluded here.
* **Selectors.** Prove $J_8^3 J\min(r,s)\le p^{69/16-\eta}$ for some $\eta>0$ to win the strict exponent on the desired set. The single-hit intervals, several large factors and valuations above two remain. The frame tests a fixed choice of metrics and chain. Transferring any slope bound to the moving polynomial family needs a comparison of these lattices and metrics.
* **Moving squares.** For arguments, the lower pair count of [R8](ROUND8_REPORT.md#L309-L317) goes through $X(\log X)^{1-\epsilon}$ with a saving relative to X. Equation (11) extends the opposite edge. A bound for the polynomial middle, including $X^{9/8}$, is open. In particular a modulus-density bound for short lifts does not give a prime-argument or integer-argument density bound there.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH.** Combine the outside formula of §1.3 with the helper correlation in §1.4 before taking absolute values. The same isometry acts on the twists at all mesh points. Test whether arithmetic multiplication of the outside coefficients reduces the cost of the signed interpolation weights in the direction of the polar vector. The model in §1.2 sets a minimum test of how much moving information a proposed estimate uses.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

No new refutation of a standing result. The interpolation examples delimit the specified reflection data. They do not realize Artin series. Operator norms at powers of one helper must account for the parity collapse. The local swaps delimit arguments using complete-period counts. They do not give integer examples. Positivity at finitely many indices gives no eventual sign.

## 5. DO-NOT-REDO & KILL CRITERIA

* If the only subgroup gain is the number of rows divided by q, apply (2) on one cell before using it.
* If a zero argument uses a fixed finite set of split identities, test the two-sided interpolation data, including both orders and reflected jets. If using a moving mesh, price the outside coefficients.
* If trying to generate the operator powers in (9) via one prime's higher lifts, check the parity formula first. Do not turn cyclotomic combinations into an integer alphabet.
* If a selector estimate treats $Y(P)$ as $R_{>Z}(P)$, test a valuation of three. If it uses local statistics alone, test both orbit constructions before claiming a density estimate.
* If a frame comparison uses a common denominator, keep the full index for every volume charge. Check cross-products across the entire projected word.

**Next attack.** Prove a signed outside-band estimate for the genuine companion twelve on one B coset using the actual theta inversion defects at the moving probes. The first test is whether the leading helper correlation controls a signed interpolation sum at cost $X^{o(1)}$.

For both document digests below replace both document digest strings by 64 zeros before hashing each full UTF-8 document. The verifier digest and all handback digests are literal.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] A common transition change fits fixed reflected jets on M <= X^(2bd+o(1)) rows with 2bd >= 1/2+3d after negligible modulus deletion. Logarithmically many moving theta probes detect power-sized changes. [theorem | unchecked | class] The cofactor cutoff for odd arguments reaches every kappa < log(16)/2 and for prime arguments every kappa < (log(16)-1)/2. [theorem | unchecked | finite_test] At 41959 T_0 through T_31 are positive. The 2730k projected word has scalar 32."
  open_assumptions: "Genuine B-coset savings, late centre signs, the moving selector exponent below 5/16 and the polynomial middle square range remain open."
  hunches: "Pair the signed outside coefficients of the moving mesh with the actual helper correlation before taking absolute values."
  refuted: "none"
  do_not_redo: "Do not infer a subgroup saving from the row count, count powers of one helper as operator iterates, or infer diagonal repeat bounds from complete local counts."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — separates finite reflected data from moving theta inversion and extends argument-density bounds to the reciprocal pencil."
  audit_needed: "Check four-coordinate comparison, kernel interpolation and extrapolation, helper orders, centre tails, unit-equation labels, weighted sieve and projected lattices."
  next_attack: "Estimate the signed outside contribution for a genuine degree-twelve B coset using the moving inversion probes."
  deliverables_sha256:
    report: "attacks/persistent/astra63_phase2_unified_lab/ROUND9_REPORT.md faa8cccea0beaa38fdd3df6c29f0857f40500960bba7b83544e2f48114597d19"
    verifier: "attacks/persistent/astra63_phase2_unified_lab/scripts/verify_r9.py 2306d6681136869eed82c84960e35a1f77340ea4948e22aa2b97107969b37203"
    inbox: "wiki/inbox/20261213-004631_astra63-phase2-lab_round9_2dae.md 7cd9b2a4b78528d3c944771fc30088330533df0932fbd44bf4673fc7208102c0"
```
