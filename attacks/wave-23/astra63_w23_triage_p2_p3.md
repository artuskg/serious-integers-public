# Wave 23 · Hostile first pass on P2 and P3

**Decision.** Keep the arithmetic questions open. No witnessed failure of a certified claim or of the active Phase-2 reduction. The two returns have different scientific value.

| Return | Disposition | Frontier change on first review |
|---|---|---|
| P2 · Rows 04 and 10 | QUALIFIED · mostly recovered results | Correct mixed congruence proof, normalized division and arithmetic partial isometry. The Gauss rate is weaker than CP-W2-119. The sign for the genuine lift is unevaluated. The assertion that a main term must be near resonance needs an extra estimate. |
| P3 · Rows 18 and 02 | KEEP restricted advances · correct provenance | The finite-place $7/32$ extension, high-order excess, common-power bounds and no-$B$ obstruction survive. Reviewer deductions improve the height intervals to $15/32$ and $3/4$ times $S\log S$. A new rank-five example kills even existence of an annihilating minimizer. The printed short-normal conclusion survives it. |

Web 6 Pro and this review share **one Astra lineage**. All new statements, repairs and counterexamples below are unchecked. P3's self-awarded independent-audit labels, including those on new class and numerical claims, have no effect. Bucket 1 means a complete paper derivation or an identified exact computation within its scope. A distinct blind referee is required before reuse of new material. No Bedrock, new compute allocation, kernel run or closure claim. Gate C delta **0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files**. Gate D delta **0/6, 0/41**. Baselines at review were 1/6, 1/41, 3/41 and 0/6, 0/41 respectively.

## Evidence and notation

Both prompt and response pairs were read only. Line numbers P2:L and P3:L refer to the response bytes below. The prompt Lean blocks match the four archive files after trimming outer whitespace. Row 04 requires every admissible factor family and an entire function, Row 10 two entire multiplier identities on $\Re s>1$. Row 18 uses projective heights of points and normals, a 1 adjoined only to forms, multiplicity two at complex places and strict height entry. Row 02 uses $T_3(12n+90)$. The terminal proof holes remain.

| Input | Prompt SHA-256 | Response SHA-256 |
|---|---|---|
| P2 | `593f75925cbb3749bde84492434c7b3894debee7ebff08b142f571591483d943` | `36bb01cd198be9c7e71ddd94503187dab9bb0f90cb1c6a7d394b1833bd034d51` |
| P3 | `fe0b650e992d401c32ad6f0c9986a23600f5c1f868cdf173d676999a02d491cd` | `1081f15d4e73030f29f132d8792468ba79a7d6c0910fdec889b0110c240a5fb3` |

I checked the live errata, calibration and strength ledger against the register. Source bytes matched the register pins for CP-W2-093/096 (0792d503), 105–109 (9fdaeffe), 119–133 (47b4e978), 134–142 (9c24578b), Coach 06 §§1.5–1.8 (db8fcbbf) and W22B-P4 (776b787a). The latter's 001–003 and 006–007 have two families. Its original 019 needs the $b=3S_5$ repair. The subsequent CP-W2-143–157 batch includes the growing signed energy problem and the lab’s own correction of CP-W2-148 (2) at odd valuation. Read CP-W2-148 and its use in CP-W2-151 with CP-W2-157. No result here needs that provisional batch. All finite replays in the appendix ran separately on the existing AWS worker. They test algebra, finite signs and boundary arithmetic. None simulates an asymptotic proof.

## P2 · Wall 2

### 1. LOAD-BEARING PROVED

**P2-001 · Local factors and the two transports.** [implication | unchecked | universal] PROVED-FULL · `exec: false` · L7–193.

For a finite Galois extension $L/K$, prime $v$, $q=Nv$ and any finite-dimensional complex representation, there is a unique reciprocal local polynomial $P_v$. A prime $Q$ above $v$ exists by lying over. Two prime orbits would let the norm of a CRT element be both 0 and 1 mod $v$. At $Q$ choose a nonzero residue field generator and lift it to $x$ with zero residues at the other primes above $v$. The integral orbit polynomial reduces to a polynomial over $\kappa(v)$ with that generator as root, hence has its $q$-th power as root. A conjugate realizing this nonzero residue stabilizes $Q$ and acts by $q$-power on the whole residue field. Conversely the archive predicate forces stabilization by applying it to $Q$. Lifts differ by inertia, and moving the prime conjugates the operator on inertia invariants. Thus the determinant is independent of choices. The log series of the inverse factors is bounded normally for $\sigma\ge1+\delta$ by $\dim V\sum_v (Nv)^{-\sigma}/(1-2^{-\sigma})$, using at most $[K:\mathbb Q]$ primes above a rational prime. This proves the initial unordered product, including zero-dimensional invariant spaces.

For the even wave with local roots bounded by one, $|a_n|\le\tau(n)$ and $F(iy)=4\sqrt y\sum a_nK_0(2\pi ny)$. Reflection at $1/(Ny)$ gives exponential decay at zero from decay at infinity. Mellin transform against $y^{s-1/2}dy/y$ is entire and equals $\Gamma_{\mathbb R}(s)^2 L(s)$ on $\Re s>1$ since $4(2\pi)^{-s}2^{s-2}\Gamma(s/2)^2=\Gamma_{\mathbb R}(s)^2$. Divide using the entire reciprocal gamma. No modular law is required for this implication. For odd parity the axis vanishes. Use $(2\pi i)^{-1}\partial_x$ and the weight $y^{s+1/2}dy/y$ to obtain $\Gamma_{\mathbb R}(s+1)^2 L(s)$. For real coefficients, reflection with root $-1$ makes the completed transform odd at the center. A positive odd zero order uses holomorphy and nontriviality. The doublets and quadratic twists are even. An order-three inertia element still has no fixed vector after the quadratic twist, giving factor 1 at 2 and 881.

For a Galois closure with group $G$ and subgroup $H$, inertia-orbit sums on $G/H$ form an invariant basis. In each decomposition orbit the arithmetic Frobenius cycles them with length $[D:I(D\cap gHg^{-1})]$, the residue degree of the corresponding prime. This gives the Dedekind factor also in ramification. The augmentation kernel has no trivial constituent. For $H,J$ the connected components of the bipartite coset graph are indexed by $G/\langle H,J\rangle$ by alternating paths. The oriented incidence kernel $V$ has no invariant vector since the sum of all edges has nonzero boundary. Exactness after taking inertia invariants follows by averaging. Thus $L(V)\zeta_K\zeta_M=\zeta_{KM}\zeta_{K\cap M}$ in the initial half-plane. Complete reducibility and Row 04 give the two entire multipliers, without dividing by zeta on the critical line. Nested subgroups give $V=0$. Distinct index-two subgroups of the Klein four give dimension one. Replacing the component module by a single trivial line fails already at $H=J<G$. These recover W22B-P2-007–009, with the local predicate made explicit. The four labels alone are insufficient.

**P2-002 · Gauss replacement.** [theorem | unchecked | universal] PROVED-FULL · `exec: false` · L195–341.

Put $R=\sqrt m,\ \ell=\log m,\ J=\lceil\ell^6\rceil$, $e(x)=\exp(2\pi i x)$ and take real smooth $\eta$ compactly supported in $(1/8,1/4)$ with $\int\eta^2=1$. Extend characters by zero. Set
$$
 U_j=R^{-1/2}\sum_n\psi(n)\eta(n/R)e(jn/R),\quad
 V_j=R^{-1/2}\sum_k\bar\psi(k)\widetilde\eta(k/R-j),\quad
 S_m=\frac{\sum_{j=1}^J U_j\overline{V_j^{0}}}{Jd_m},\qquad
 d_m=R^{-1}\sum_{(n,m)=1}\eta(n/R)^2,
$$
where the transform uses $e(-xy)$ and the superscript cuts at $|k|\le2JR$. For either primitive parity and denominator $\varphi(m)$, $g=\tau(\psi)/\sqrt m$ satisfies
$$
 \mathbb E_*|S_m-g|^2\ll_\eta\ell^{-3},\qquad
 \mathbb E_*|S_m^2-g^2|\ll_\eta\ell^{-3/2}.
$$
Möbius quadrature gives $d_m=\varphi(m)/m+O_\eta(2^{\omega(m)}/R)\gg1/\ell$ eventually by $p_i\ge i+1$ and $2^{\omega(m)}\ll m^{1/4}$. Small $m$ can have $d_m=0$. All-character mean of $J^{-1}\sum|U_j|^2$ equals $d_m$. Its variance is bounded by
$\ll\sum_{A\le R/4} A^{-2}\sum_{h=1}^{A-1}\min(1,4A/(Jh))^2\ll\ell/J$.
Indeed congruent cross-products below $m/16$ agree as integers. Off the diagonal the common reduced ratio has maximum $A$, difference $h$, each multiplier $\asymp R/A$, and the two geometric averages give the displayed factors.

For the dual tail the mixed congruence is $n_1k_1\equiv n_2k_2$. Cancel only the unit gcd of the $n_i$. For reduced $a,b$ with maximum $A$, $ak_1-bk_2=lm$ allows $O(1+AK/m)$ integers $l$ and $O(1+K/A)$ solutions per $l$ on $|k_i|\le2K$, with both signs. Summing their product times $O(R)$ per $A$ gives $O(R^2+RK\log(2R)+K^2)$. On dyadic $K\ge2JR$ the squared mixed norm costs this times $R^{-2}(K/R)^{-4}$. Summing norms gives $O(J^{-1})$. Periodization gives $U_j=gV_j$ on primitive rows, including odd parity, since nonunit frequencies vanish by primitivity. Thus the uncut expression equals $g$ times the energy divided by $d_m$. Restrict the nonnegative norm to the desired parity, divide by $d_m$, and use Cauchy on the difference of squares. Primitive-only renormalization would fail at 18. The phase is the unconjugated square.

The primitive count is $(\mu*\mu*{\rm id})(m)$ and its parity difference is $\mu(m)+{\bf1}_{2\mid m}\mu(m/2)$ by evaluating at $-1$. Harmonic averaging over $L\le\log m\le L+B$, $B=\beta L$, $(m,M)=1$ with $m^{-2}/B$ and integration on $I$ gives $c_*=(|I|/2)\prod_{p\mid M}(1-p^{-1})\prod_{p\nmid M}(1-p^{-2})^2$ by domination with $\sum\tau(k)/k^2$. The disk-bounded replacement costs $O(L^{-3/2})$ uniformly in the predictor index. Coach 06 §1.6 already gives convergence and CP-W2-119 (2),(4) gives the stronger $O(\ell^{-5/2}\log(2\ell))$ norm and square error plus a synchronized product phase. The mixed count is an alternate proof. It does not improve the frontier.

**P2-003 · Growth, sublevels and normalized division.** [implication | unchecked | class] PROVED-FULL · `exec: false` · L343–499, 748–773.

Use CP-W2-096 profiles, $0<\beta\le10^{-3}$, $1+8\beta<b<2$, $F_0(x)=f((x-1+4\beta)/\beta)$, $C=Nm^2$, $\lambda=\log C/L$. Here $N\mid M$, $|\varepsilon|=1$, $\chi$ even mod $N$, $\psi$ primitive of fixed parity, $W=\varepsilon\chi(m)\psi(N)g^2$, $\gamma(t)=\bar\Gamma_t/\Gamma_t$, $\Gamma_t=\Gamma_{\mathbb R}(1/2+it)^2$, $w=WC^{-it}\gamma(t)$. Let $U,V$ be the same-coefficient Dirichlet waves on $1/2+it$ with weights $F_0(x),F_0(\lambda-x)$ at $x=\log n/L$. $P$ is the local Euler log through $p^k\le e^{bL}$, $P_h$ its average over $t-v/L$ against the even Schwartz probability $h$, $D(v)=P(t+v/L)-P_h(t)$. The measure $\omega_0$ is the primitive parity average above including $dt$.

Growth needs only bounded local roots and $\sum_{\log p\le y}|a_p|^2\log p/p\ll y$. For length $X\le e^{bL}$, sampling an exponential polynomial at reduced fractions of dyadic denominators $[Q,2Q)$ costs $(4Q^2+4\pi X)\sum|c_n|^2$ by disjoint averaging arcs and integrating $2|T T'|$. Expand primitive characters by Gauss inversion and extend the nonnegative sum to all characters on the additive side. Orthogonality gives the factor $m/\varphi(m)$ on the primitive side. With the row weights, $X/Q^2=O(1)$ and $O(B+1)$ dyads prove (7). Partial summation at $L/(1+|v|)$ with multiplier $\min(1,(1+|v|)\log p/L)$ costs $O(\log(2+|v|))$ in squared norm. Each derivative through two supplies a $\log p/L$ at first primes. Higher powers cost $O_b(\sum_p\sum_{k\ge2}p^{-k}/k^2)$. On a unit interval use $\sup(|D|+|D'|)\le\int(|D|+2|D'|+|D''|)$, then Cauchy with constant 6 after squaring. The weighted sum converges for growth exponent $>1/2$. In the convolution use $5/8<3/4$.

With $E=e^{-P_h}$, $A(u)=EU(t+u/L)$, $B_0=\overline{EV(t)}$, $z=\bar w\exp(P_h-\bar P_h)$, $T=|A(0)|^2+|B_0|^2$, write $j_0=2w\overline{UV}/(|U|^2+|V|^2)$ and $J_L=\int j_0\,d\omega_0$. The conjugations give
$$
 T(1-\Re j_0)=|zA(0)-B_0|^2,\qquad |1-j_0|^2\le2(1-\Re j_0).
$$
At $T=0$ the quotient is zero and the loss one. With $K(v)=(2\pi)^{-1}\int F_0(x)e^{ivx}dx$, Fourier inversion gives $A(u)=\int K(v-u)e^{D(v)}dv$ and $B_0=\int K(v)e^{-iv\lambda}e^{\bar D(v)}dv$. Both log supports end below $bL$ for large $L$. Gevrey integration by parts at complex frequency gives $|K(v-u)|\ll\exp((1-3\beta)|\Im u|-c|v-\Re u|^{3/4})$. Hence $T$ is tight and responses are locally bounded on each growth event.

Fixed positive lower anchors exclude identically zero compact limits. Isolation of zeros gives uniform small sublevel length on $[0,1]$. Since $P_h(t+u/L)-P_h(t)=\int h(v)(D(u-v)-D(-v))dv$ is bounded there on the good set, average the full indicator, paying $O(1/L)$ in interval endpoints. A lower local energy on $[-R,R]$ for fixed $R>0$ works too. For return to integer anchors, a nonzero limit vanishing on every positive integer contributes **at least** $r-O(\log r)$ in Jensen at radius $r$, after removing any zero at zero. The upper bound is $(1-3\beta)r+O_\eta(1+r^{5/8})$. Compactness supplies a finite positive maximum test. Conversely a fixed lower value at zero and a local derivative bound give positive local energy. In the class $\sum_{\log p\le y}|a_p|^2\log p/p=\kappa y+O(1)$, $1\le\kappa\le2$, CP-W2-124 (1),(4) already supply unshifted small values and fixed anchors. P2's (13) is redundant here.

Given a failure event $|zA(0)-B_0|\ge d_0$ of mass $\ge c_0$, choose $M_0$ with upper tail mass $<c_0/2$. Then $\limsup\Re J_L\le c_*-c_0d_0^2/(2M_0)$ without anchors. Conversely discrepancy tending to zero in probability plus unshifted small values gives $J_L\to c_*$. CP-W2-093 (7)–(9) supplies these comparisons under the **full** CP-W2-096 (1), including the all-twist strip. The smoothed carrier differs by $O_I(1/L)$, harmless by tightness. This leaves the strip for the lift open.

For $H=2|E|^2\overline{UV}$, $|H|\le T$. Truncating $H\int_0^\infty e^{-yT}dy$ to $[l,h']$, $0<l<h'$, costs zero at $T=0$, otherwise at most $1-e^{-lT}+e^{-h'T}\le1$. On $\delta\le T\le M_0$ this is at most $lM_0+e^{-h'\delta}$. Choose the probability tails first and fixed integration endpoints next, then take $L$ large before refining. The extra $|S_m|^2$ is allowed here by $||S_m|^2-1|\le|S_m^2-g^2|$. No unbounded coefficient follows from this estimate.

**P2-004 · Reviewer transfer of extremality.** [equivalence | unchecked | class] PROVED-FULL · `exec: false`.

For these waves assuming tight growth, the CP-W2-124 small-value bound and CP-W2-125 (4), the two real upper-limit saturation tests agree without invoking a match or the strip. Let $t_j=t+j/L$, $\nu_j=2^{-j-1}$, $T_j=|E(t)|^2(|U(t_j)|^2+|V(t_j)|^2)$ and $Q=\sum\nu_jT_j$. Write $j_j$ for the pointwise quotient at $t_j$ using $w(t)e^{-ij\lambda}$ in place of $w(t_j)$. At fixed $j$ the integrated losses at $j$ and 0 differ by $O_{I,j}(1/L)$ by the gamma ratio and the interval ends. For $Q>0$, the translated quotient $\mathcal H_+$ of CP-W2-125 is their convex combination with weights $\nu_jT_j/Q$. Both $Q$ and $1/T_0$ are tight in probability in the limit. Indeed on growth events the convolution gives $T_j\ll_H\exp(2H(1+j)^{5/8})$. Thus the weight tails tend uniformly to zero off arbitrarily small mass and the weight of $j=0$ is bounded below there.

Along **any** sequence $L\to\infty$, vanishing mean loss at zero therefore implies vanishing mean translated loss by a finite truncation. Conversely keep only the nonnegative $j=0$ term and use its weight lower bound. Both losses are bounded by 2. CP-W2-125 (4) then gives
$$
 \limsup_L\Re J_L=c_*
 \quad\Longleftrightarrow\quad
 \limsup_{n\to\infty}\limsup_L\Re\mathcal J_{n,L}=c_*
$$
because the inner upper limits for the predictor and $\mathcal H_+$ differ by $O((\log n)^{-1/32})$. This concerns attainment of the boundary only. Two rows of equal mass with pointwise quotients $1,-1$ and unequal amplitudes show why an energy-weighted mean need not equal a bounded mean. The cubic control attains the boundary, $V_5$ has the CP-W2-133 disk gap, and a moving trace-zero prefix lacks the lower-mean hypothesis. For $A,B$ the prime mean is one by the fixed-field input of CP-W2-125. The quadratic twists preserve squared good traces. No sign is deduced for them.

**P2-005 · Packed violation.** [implication | unchecked | class] PROVED-FULL · `exec: false` · L501–598.

Fix same-twist net divisors $\mu,\nu$ with combined unit-interval variation $\le K(L+\log(2+|y|))$ at starting point $y$. On each assumed packed row there are $\ge cL$ groups inside $I_0\Subset I$, centers separated by $>4/L$, net $\mu$ mass $\le-1$, variation $\le J_0$, scaled diameter $\le b_j<d_j/10$ and exterior $\mu$ separation $>d_j$, $h_0\le d_j\le1$, for a list of $q\ge1$ pairs. Retain $aL=cL/q$ or more with one pair. Write $I_0\subset[-R,R]$, $R\ge1$. The sum of the weights $(1+L|t_i-\gamma|)^{-4}$ over centers is at most $2\sum_{n\ge1}n^{-4}\le8/3$. Outside $[-R-1,R+1]$ use $(R/2+1)L/(Lj)^4$ in the $j$-th unit shell, $j\ge1$, and $\log(R+j+3)\le\log(R+4)+j$. Integration gives at most $C_RKL$ with $C_R=100(R+4)^2(1+\log(R+4))$ for $L\ge1$.

Convolve the indicator of $[-d_j/3,d_j/3]$ with $A k(A\cdot)$ for a nonnegative even band-limited Schwartz probability $k$. Over translations $\le h_0/12$ the internal margin is $\ge3h_0/20$. For $|y|>d_j$, distance to the integration interval remains at least $7|y|/12$. With $C_6=\sup(1+|x|)^6 k(x)$ the exterior bound divided by the weight is $\le C_H A^{-5}$ for $C_H=(2/3) C_6(12/7)^6 h_0^{-2}(1+h_0^{-1})^4$. The full bound is $\max(16,C_H)$ for $A\ge1$.

Take $q_0=\eta/30$, $\epsilon=(1-q_0)/8$ for fixed $0\le\eta<30$. Make internal error $\le\epsilon$ after charging $J_0$, and $C_H A^{-5}C_RK\le a\epsilon/4$. Markov discards at most $aL/4$ groups for exterior error and as many for companion bound $B_0=4\max(16,C_H)C_RK/a$. Choose $r=\phi^{4J_1}$ with $r(1-2\epsilon-q_0)>B_0+q_0$. Then $30(r\mu+\nu)/(1+r)$ tested against the rescaled kernel is $<-\eta$ on length $\ge ch_0/(12q)$ per row. Swap labels for the other orientation. Singleton poles at spacing $5/L$ with zero companion witness the assumptions. At $\eta=30$ a lone normalized pole cannot force strict violation. Coach 06 §1.8 already gives the implication and length $ch_0/16$ allowing the test index to vary. The new length need not be larger for $q>1$.

**P2-006 · Operator and mixed coefficient.** [theorem | unchecked | class] PROVED-FULL · `exec: false` · L600–630, 668–721.

For unit $r$, $K_m^{(e)}(r)=\sum_\psi^* g_\psi^2\bar\psi(r)$. Primitive inversion for the Gauss variables $a,b$ imposes $ab\equiv\sigma r\bmod d$ with weight $\sigma^e\mu(j)\varphi(d)/(2m)$ for $dj=m$, keeping units mod $m$. If $p\mid(d,j)$, translation $a\mapsto a+m/p$ preserves units and congruence and kills the sum. Otherwise CRT gives two Ramanujan factors $\mu(j)$ and additive coefficient $\bar j$ at $d$. Substituting $x=a\bar j$ yields $S(1,\sigma r\bar j^2;d)$ including value 1 at $d=1$. This is CP-W2-120 (3). For $(N,m)=1$ the matrix $K_m^{(e)}(s/(Nr))/\varphi(m)$ acts on $\bar\psi$ by $\psi(N)g_\psi^2$ on the indicated character set and zero elsewhere. Both squared norms give the same orthogonal projection.

Let $X,Y$ have absolutely convergent Dirichlet expansions with coefficients $x_n,y_q$ independent of $\psi,t$ at fixed $m,L$. Integrating $wX\bar Y$ gives exactly
$$
 \frac1B\sum_m\frac{\varepsilon\chi(m)}{m^2}
 \sum_{(nq,m)=1}\frac{x_n\bar y_q}{\sqrt{nq}}
 K_m^{(e)}(q/(Nn))\,H_I(\log(Cn/q)),\qquad
 H_I(v)=\int_I\gamma(t)e^{-itv}dt.
$$
P2 (12) thus gives **half** the constant Laplace coefficient when $X=E,Y=EUV$. Restore the 2. At degree $k$ the factors $X=E^{k+1}U^aV^{k-a}$, $Y=XUV$ carry $2(-1)^k\binom{k}{a}/k!$ for $0\le a\le k$. Absolute convergence at fixed $L$ for these factors follows by exponentiating a finite log polynomial. It gives no uniform integration of the Taylor expansion. At $m>1$, $q=Cn$ contradicts the unit mask. This Mellin equality differs from the integer equality in CP-W2-142.

**P2-007 · Finite signs.** [theorem | unchecked | finite_test] EXACT-COMPUTED · `exec: true` · L632–664. See `cyclo.gp`. For $m=7$ even, exponent counts for arguments 2 and 4 are $(2,3,0,2,2,0,3)$ and $(2,0,2,3,3,2,0)$. At $\zeta=e(1/7)$ the kernels equal $(6\sum c_j\zeta^j-2)/14$, giving $0.77302714551831\ldots,-1.98395583281704\ldots$. The signs follow also by bounding the cosines in the conjugate pairs. With $N=1762^2\equiv4$ the two unit eigenvalues have real part $K_7(2)/2$ and imaginary parts $\pm0.9222837188593\ldots$. At 15 even and $r=1$ the full kernel minus the top term is $-2/5$. At 18 reduction to 9 is an isomorphism on units and both primitive lists are empty.

At $5,7,11,13$ the Vandermonde orientations are $-,+,-,+$. With CP-W2-105's lift signs from the certified digit prefix `908767`, the $A$ traces are $\phi,1-\phi,-\phi,1-\phi$, $B$ conjugate, fifth powers $-2,-2,2,-2$. The quadratic multipliers are $+,-,+,+$. For the input root check, the local cubic residue character is trivial on base scalars. Line summation gives its Gauss sum equal to $p$ times its value on the trace-zero line, which is 1 by squaring and cubing. At 881 the quadratic norm twist gives $-1$ on that line since $(881+1)/2$ is odd. Thus with the supplied local induction normalization the global roots switch from $+1$ to $-1$. The finite computation checks orientations and quadratic multipliers. It assumes the field and lift identification and does not reconstruct their existence.

### 2. CONDITIONAL / PARTIAL / NUMERIC

**L668–744 · [implication | unchecked | instance].** The genuine mixed sum for $A,B$ and their twists remains unknown. Even (12) with its constant restored needs uniform control of the rest of the normalized integral. CP-W2-096 needs the integer second means, prime mean and strip for every Dirichlet twist when used to deduce a match. CP-W2-105–109 certify a virtual pole-order sum $\ge80$ with multiplicity, with no positive lower bound on the number of genuine doublet poles. CP-W2-121, 125 and 133 already separate the three controls. CP-W2-134–142 reduce genuine $A$ to a corrected, synchronized two-leg sum with both signs and $(h,NPu)=1$ for every shift. Even the cubic control needs the lower-conductor correction of CP-W2-140. No argument in P2 estimates that genuine sum or supplies an $o(1)$ fixed-test violation mass under the separate divisor assumptions.

### 3. HUNCHES & UNEXPLORED BRIDGES

**L748–793 · [conjecture | unchecked | class].** The local-energy suggestion is available in the prime-mean range by P2-003. The proposed bandpass eighth moment already occurs in Coach 06 §1.7. With its localization, overlap and Gram inputs, $b_1<1/2$ keeps four-prime products below $m$. Enlarge to all characters for the nonnegative exception bounds. The second and fourth empirical moments tend to $v,2v^2$, giving the $1/8$ fraction. In the filtered sum the integrated squared covariance is $O(L^3)$ by the lag bound and Parseval. The fourth-moment variance is $O(L^7)$ since at least two cross-pairings remain. This yields the stated $L^1$ lower bound by interpolation and costs $O(L)$ in the kernel derivative. This addresses PREMISE-9 under its hypotheses, with no absolute phase. A useful open test would bound the far part of (12) using the **actual** Euler coefficients and then the full bounded denominator.

### 4. FAILED / REFUTED / NEGATIVE REGISTER

**P2-008 · Reviewer qualification of L719.** [counterexample | unchecked | class] PROVED-FULL · `exec: false`. Integration by parts gives $H_I(v)\ll_I(1+|v|)^{-1}$. This cannot localize the main term from absolute convergence separately at each cutoff. For any fixed $m,L$ and any $D>0$, take $X=1$. In **each** unit residue class $r$ use only $q>Ce^D$. The functions $q^{-it}$ in that class span a dense subspace of $C(I)$. Indeed a nonzero annihilating finite measure would have a nonzero entire Fourier transform of exponential type (uniqueness follows also from polynomial moments). Its zeros up to radius $R$ number $O(R)$ by Jensen at $2R$ after removing a zero at the origin. It vanishes at the $\gg_m e^R$ distinct $\log q$ in that class, impossible. Hahn–Banach and measure representation give density. Approximate $\varphi(m)^{-1}\sum_\psi^* w_\psi(t)\bar\psi(r)$ to error $\epsilon/\varphi(m)$ by a finite combination there, absorbing $\sqrt q$ in $y_q$. Summing with $\psi(r)$ gives $Y_\psi=w_\psi+O(\epsilon)$ on every selected row. Thus $wX\bar Y=1+O(\epsilon)$ with all frequencies outside the prescribed window. Choose this separately on each finite block. This kills a localization inference from the transform and unit masks alone. It leaves the specific $E,EUV$ problem intact. A uniform $o(1)$ weighted far sum for those factors would escape the example.

**P2-009 · Formal positivity barrier.** [counterexample | unchecked | instance] PROVED-FULL · `exec: false` · L797–896. $\Theta=-A+B+\chi_{4g}$ is already a ray of CLM-W21-E4R1-002, with $a+b=0$. Upper and lower unipotents are commutators with $\operatorname{diag}(2,3)$ and generate $G=\mathrm{SL}_2(\mathbb F_5)$. Its unique involution is $-I$, so a proper subgroup has proper projective image. In $A_5$ orders 20 and 30 are impossible by perfectness and coset actions. Order 15 forces both Sylow subgroups normal and an impossible element of order 15. A proper subgroup meeting order five therefore has possible element orders $1,2,4,5,10$. On these $\chi_{4g}=A+B$ by $t^3-2t$ and central sign, so $\Theta|_H=2B|_H$. Otherwise $A=B$ on $H$ and $\Theta|_H=\chi_{4g}|_H$. Every proper induction test passes. For $\Theta\boxtimes\psi$ with finite abelian factor, a subgroup projecting onto $G$ has commutator $G\times1$ by perfectness. A linear test there pairs to zero. This extension does not cover all nonlinear tests of such subgroups.

Only $H=1,C_3$ have nonzero invariant multiplicities, 4 and 2. Even subgroups contain the center and $C_5$ has no invariants. Thus all nested differences are nonnegative. For nonnested pairs the graph pairing is 0 for two $C_3$ or two even groups, 2 for $C_3$ with $C_5$ or even, and 4 otherwise. The central pairing is 4. The packet excludes sign recovery from these tests, with no claim of an actual divisor.

**P2-010 · Slack.** [equivalence | unchecked | class] PROVED-FULL · `exec: false` · L898–928. Put $h=c+d$, $e=a+b+d$, $T=4h+2e$ with integral orders and $h,d,e,a+h,b+h\ge0$. For even $T\ge4$, $J\ge0$ integral and $0\le C_0<30$, both normalized bounds $R_{\pm J}\ge-C_0$ force signs exactly when $r+1>15T/(30-C_0)$, $r=\phi^{4J}$. If $a=-k<0$, $b\le T/2-k$ so $R_{-J}=30(ra+b)/(1+r)\le-30+15T/(1+r)$. Swap for $b$. The tuple $(-1,T/2-1,1,0)$ attains this with the other test nonnegative. At $(4,1,10\sqrt5)$ equality passes. At slack 30 even $(-1,1,1,0)$ passes for all finite $J$. At $T=0,2$ signs are automatic. This recovers W22B-P2-003. The cone concerns one point and one twist.

**L930–962.** Growth alone allows $D=0$, giving the zero response $F_0(0)=0$. This model drops prime energy. A single atom $\sqrt{vb_1L/2}\,\delta_0$ has the required Fourier sizes but bounded-Lipschitz norm only $O(\sqrt L)$, dropping the arithmetic spread. A normalized denominator 1 can have raw scale $e^{\pm L}$ and unit relative truncation error in the limit for fixed endpoints and saturated numerator. Neither positivity of the kernel nor replacement by $|S_m|^2$ survives the 7 test.

### 5. DO-NOT-REDO & KILL CRITERIA

* If a claimed sign survives erasing $g^2$, changing the twist root or dropping the proper divisors, test 7, 15 and the cubic overshoot before reuse. Reject the affected extraction.
* If a proof only distinguishes labels by increments or assumes positivity of induced lines, apply the constant rotation or $\Theta$ barrier. Require a same-label signed comparison.
* If a main term uses exact equality, an unpriced far tail, a raw Laplace cutoff from normalized tightness, or a diagonal predictor limit, withhold it. Reopen on a genuine coefficient estimate with the actual measure, full remainder and $L$ first.

## P3 · Many places and Row 18

### 1. LOAD-BEARING PROVED

**P3-001 · Frame endpoint.** [implication | unchecked | class] PROVED-FULL · `exec: false` · L552–641. This recovers W22B-P4-001–003. Write $N=n+1$, $S_r$ for the literal singleBound, $h=h(x)$ and $H_0=\max_jh(1,L_j)$. Use the archive's independent labelled frames in rank $r\ge2$ over a number field of degree $d$, at infinity and $T$, with absolute values as in the target. Return a selected nonzero row first if it evaluates to zero. Otherwise sort each frame by $t_{vi}=|L_{vi}x|_v/\|x\|_v$, set $g_{vi}=\log(t_{v,i+1}/t_{vi})$, and let $F_{vi}$ be the first $i$ rows' span. Use multiplicities $a_v=2$ at complex places and 1 elsewhere. Define
$$
 \Delta=\min_{y\ne0}\sum_{v,i<r}a_vg_{vi}(i-r{\bf1}_{y\in F_{vi}}),\qquad
 B_f=r\log((r-1)!)+(r-1)^2H_0,\quad
 J_f=B_f+\log(r\,r!)+RH_0+\binom Rr(\log(r!)+rH_0).
$$
Intersect a minimizing pattern's containing prefixes. Its wedge equations have adjoined height at most $\log((r-1)!)+(r-1)H_0$ by the minor bound. Complete their independent rows to $r-1$ with coordinates. Cofactors give a nonzero $y$ of adjoined height $\le B_f$ still minimizing, since extra incidences only help. Suppose $yx\ne0$. At first containing prefix $i_v$, Cramer uses at most $i_v$ summands, with factor $r\,r!$ at infinity and 1 at finite places besides $\max(1,\|y\|_v)\prod_{j\in A_v}\max(1,\|L_j\|_v)t_{v,i_v}/|\det A_v|_v$. Outside the selected set use the first maximum alone. The product formula charges the adjoined rows once per label and inverse determinants once per unordered labelled basis via $\sum_v a_v\log^+|\det A|_v^{-1}=d h(1,\det A)$. Uniform denominators are unnecessary.

Strictness holds already at one infinite place. A proper prefix saves a summand. For $r\ge3$, Hadamard saves since $r^{r/2}<r!$. At $r=2$, simultaneous saturation of both replacement determinants forces the two rows to have the same coordinate ratio $-y_1/y_2$ even over $\mathbb C$ (all coordinates must be nonzero). Hence $\mathcal R=dh+\sum_v a_v\log t_{v,i_v}>-dJ_f$. Telescoping under weak entry gives $\Delta=-\log\mathrm{LHS}-rdh+r\mathcal R>dh/N-rdJ_f$. Therefore the **closed** reverse bound forces a short annihilator.

If all positive-gap prefixes use subsets of one basis, its line scores sum to zero, so $\Delta\le0$. For $q=r+R+1$ one has $J_f/(1+H_0)\le2q^3+2^{R+1}q^2\le2^{R+1}q^3$ by $\binom Rr\le2^R$ and $\log(r!)\le r^2$. The base-two log of $rN2^{R+1}q^3$ is $\le5q+N<16qN^6\le\log_2 S_r$. Thus strict entry covers $rNJ_f$ and $B_f\le r(r-1)^2(1+H_0)$ fits the cap.

For a witness at weak equality with nonzero evaluations, take $x=(1,1,H)$, $H=2^b$ and rows $X,Y,Z,X-Y+Z$. Choose $X,Y,Z$ at infinity and $Z,X-Y+Z,X$ at 2. The two small planes share $X-Y$, and $X-Y,X,Z$ is adapted. Extra odd primes may use $X,Y,Z$. The product is $H^{-4}$, exactly weak at $N=1$. Take $b>S_3(1+\Sigma)/\log2$ for strict entry, with $\Sigma=\sum_{p\in T}\log p$. A zero evaluation needs no such calculation. P3-010 below exhibits incompatible flags.

**P3-002 · Integral reduction.** [equivalence | unchecked | class] PROVED-FULL · `exec: false` · L27–78. For positive coprime $A+B=C$ use $(A^2,AB,BC)$ and $X,Y,Z,X+Y+Z$. With $H_2=\max(A,B)$, $H_c=\max(A^2,BC)$, $h_c=\log H_c$, $H_2^2\le H_c\le2H_2^2$. Reducing the normal equation modulo $B,A$ gives $(Bu,-Au-Cv,Av)$ with integral $u,v$. If both are nonzero the outer entries give the lower bound $H_2$, otherwise use the middle too. It is achieved by $(B,-A,0)$. Primitive scaling thus gives minimum projective height $\log H_2\ge(h_c-\log2)/2>1024$ at strict entry.

Subscript 0 denotes the full outside-$T$ part. Put $P_0=A_0B_0C_0$, $Q_T=A_0C_0(P_0/\operatorname{rad}P_0)^2$, $E=\log(A_0^3B_0^2C_0^3)$, $G=\log(C/P_0)$. Omitting a largest evaluation maximizes the omitted factor because all triples are frames. The infinity omission is $C^2$, and finite valuation totals are $3v_p(A),2v_p(B),3v_p(C)$ for the three disjoint supports. Thus the minimum is $e^E/(C^2H_c^3)$ and existence of weak frames is equivalent to
$$
 G\ge h_c/(2N)+\tfrac12\log(A_0C_0). \tag{A}
$$
The rank-two minimum at $(A,B)$ is $P_0/(CH_2^2)$, so weak entry transfers at the same places and index. Strict entry transfers by $S_3>2S_2+\log2$ for $R=4,3$ respectively, since the exponents are $128^{79}2^7N^6J_N^7$ and $96^{76}2^7N^6J_N^7$. The binary normal height then exceeds 144. Neither transfer is an unconditional bound on the conic.

**P3-003 · Interpolation price.** [theorem | unchecked | class] PROVED-FULL · `exec: false` · L80–269. Write $H=\max(P^a,Q^b)$, $u=\log H$, $\ell=\log u$, $W=\log(PQ)$, for coprime integers $P,Q\ge2$, $a,b\ge1$. Assume $u\ge2^{4096}$, $W\le u^{1/32}$, $\ell>2^{80}$. Set $K=\lfloor\sqrt u\rfloor$, $R=\lceil2^{65}\sqrt K\rceil$, $M=128K$, $D=|P^a\pm Q^b|$. The claims are
$$
 \log^+(H/D)<16K\ell,\qquad v_p(D)\log p<16K\ell\quad(p\le u^{7/32}). \tag{B}
$$
The real bound follows already from Coach 06 §1.5. The larger finite cutoff is new relative to that proof. The extra log condition is sufficient for this argument. Necessity is unproved.

Write $a=ga',b=gb'$ with coprime reduced exponents. For any integer $e\ge1$ put $U=P^e,V=Q^e$. When $\max(a',b')>R$, the grid $0\le i,j\le R$ has distinct $t=b'i+a'j$ because a difference must be $(a'z,-b'z)$. Rows $t^k (U^i V^j)^l$, $0\le k<K,\ 0\le l<128$, have full rational rank. A relation $F(t,w)=\sum f_l(t)w^l$ can be divided by its lowest power of $w$ at each step. Eliminate its constant term by
$$
 \big(f_0(t)F(t+b',Uw)-f_0(t+b')F(t,w)\big)/w .
$$
Each positive-degree coefficient with $f_l\ne0$ survives by its leading factor $U^l-1$. Lose one grid column per step and at most double the degree in $t$. The final nonzero polynomial of degree $<2^{127}K$ would have $(R-126)(R+1)>R^2/2\ge2^{129}K$ roots. The boundary $\max(a',b')=R$ belongs to the small branch. The grid can collide there.

At infinity in the small branch the distinct primitive powers have relative gap $\ge e^{-RW}$ and taking a common power cannot shrink it. Otherwise set $e=1,\ T_0=(a'+b')R<u^2,\ s=t/T_0$. A nonzero minor with normalized $s^k$ has absolute determinant $\ge T_0^{-M(K-1)/2}>u^{-MK}$. Failure including equality implies $|\delta|=|a'\log P-b'\log Q|\le2u^{-16K}$ for the difference. The sum has zero loss. The log of the base monomial equals $RW s+(i-j)\delta/(a'+b')$. With $\lambda=128RW\le K/8$, truncating the exponential at degree $32K-1$ gives rank $\le33K$ and error
$$
 256R e^\lambda u^{-16K}+e^\lambda(\mathrm e\lambda/(32K))^{32K}<u^{-5K}.
$$
Indeed $R\le u^{9/32}$, $\mathrm e\lambda/(32K)\le24u^{-3/16}\le u^{-1/6}$, and the exponential prefactor consumes less than the spare $K\ell/3$. Entries cost $\le u^K$. More than half the rows must be errors in any nonzero multilinear term, so $2^MM!u^{-2MK}<u^{-MK}$ contradicts integrality.

For $p\mid PQ$ the valuation is zero. Else take $s$ least with $p^s\ge u^{3/32}$ and $e=(p-1)p^{s-1}$. If $s=1$ then $e\le u^{7/32}$, otherwise $e<u^{3/16}$. This is even also at 2. Both bases become 1 mod $p^s$, mod 4 at 2. For either sign,
$$
 v_p(D)\le v_p(U^{a'}-V^{b'})+v_p(g)
$$
by divisibility and binomial lifting. Here $eRW\le2^{66}\sqrt u\le2^{67}K$, so the small branch costs at most this plus $\log(2u)$. Otherwise a failure implies congruence of $U^{a'},V^{b'}$ mod $p^E$ with $E=\lceil6K\ell/\log p\rceil$ after paying $\log g$. Swap to $p\nmid b'$, take $c\ge1$ inverse to $b'$ mod $p^E$, and use the principal-unit exponent dividing $p^E$ to write
$$
 (U^iV^j)^l\equiv (U^l)^{ct}\equiv\sum_{m<64K}\binom{ct}m(U^l-1)^m\bmod p^E.
$$
Precisely $64Ks\ge E$ since the left side is integral and $64(3/32)=6$. After multiplying by $t^k$ the rational rank is $\le65K$ and every **value** is integral. No denominator of $m!$ is inverted mod $p$. Thus at least $63K$ error rows force $\log|\det|\ge378K^2\ell$. The direct estimate $\log M!+M(2K\ell+2^{74}K)<320K^2\ell$ is strict since $2^{74}<\ell/4$ and $\log M<K\ell/4$. This verifies the ceiling and equality cases. The boundary $\ell=2^{80}$ would also leave slack.

**P3-004 · Tail and first expanded interval.** [implication | unchecked | class] PROVED-FULL · `exec: false` · L271–427.

From now on $J_N=\lfloor\log_2 N\rfloor+2$, $\mathcal E_N=2^{560}N^6J_N^7$ and $S=S_3=2^{\mathcal E_N}$. For **any** two entries of the triple equal to the two powers, $D$ is the third and $2(u-\log2)\le h_c\le2u+\log2$. Check separately when $C$ is a chosen entry ($H=C$) and when $H=H_2$. Strict entry implies
$$
 u>S/4>2^{4096}N^8,\quad \ell>2^{565}N^6,\quad \Sigma<2u/S,
$$
using $\log S\ge(\log2)2^{567}N^6$. For $\alpha=7/32$ let $\mathcal J_\alpha=\sum_{p\in T,\ p>u^\alpha}(v_p(D)-1)_+\log p$. Since $P_0\ge D_0$, pay $\log(C/D)\le\log2+\log^+(H/D)$ and the inside valuations. By (B)
$$
 G<\log2+16K(1+u^\alpha)\ell+\Sigma+\mathcal J_\alpha
 \le33u^{27/32}+\Sigma+\mathcal J_\alpha .
$$
Here $\ell\le u^{1/8}$. For $p>u^\alpha$, $p\nmid PQ$, put $e_p=\operatorname{lcm}(2,\operatorname{ord}_pP,\operatorname{ord}_pQ)$ and $B_N=\lfloor\sqrt u/(\sqrt N R W)\rfloor\ge1$. If $e_p\le B_N$, the proof works with $e=e_p,s=1$ because $64K\log p>6K\ell$ and $e R W\le\sqrt u$. The number of such primes is bounded by $32B_N^2\log P/(7\ell)$ using $\prod_{e=1}^{B_N}(P^e-1)$. Their total valuation cost is below
$$
 \frac{512}{7}K B_N^2\log P
 \le\frac{2^{-121}}7\frac uN\frac{\log P}{W^2}<2^{-123}\frac uN
$$
by $R^2\ge2^{130}K$ and $W\ge\log6$. The losses $\log2/N,33u^{27/32},2u/S$ and this last cost are each $<u/(256N)$ (in particular $u^{5/32}>8448N$). Under both entries, (A) forces
$$
 \mathcal J_{\rm high}:=\sum_{\substack{p\in T,\ p>u^{7/32},\ p\nmid PQ\\ e_p>B_N}}
 (v_p(D)-1)_+\log p
 >\frac{63u}{64N}+\tfrac12\log(A_0C_0). \tag{C}
$$
For $N=45$, $63\cdot46=2898>2880$, giving $>u/46$ and positive log-weighted average excess $>S/92$ since the denominator is at most $\Sigma<2u/S$. At $h_c\le(7/32)S\log S$, $u\le x=(7/64)S\log S+\log2$. Then $\log x>64x/(7S)$ by $\log S\ge64$, so monotonicity of $u/\log u$ forces every selected prime strictly below $u^{7/32}$. This contradicts (C) including the upper height endpoint. Coach 06 §1.5 and the prompt had $1/32$, $u/180$ and $S/360$ at 45. W22B-P4-006–007 already handle the small-base, no-extra-prime R5c class for moving $N$.

**P3-005 · Common powers.** [theorem | unchecked | class] PROVED-FULL · `exec: false` · L429–499.

Take any two entries $U^g,V^g$, coprime $U,V\ge1$, $M_0=\max(U,V)\ge2,\ w=\log M_0,\ u=gw,\ w\le u^{1/4}$. The difference has magnitude $\ge M_0^{g-1}$ and the sum has zero real loss. An odd prime dividing $D$ avoids $UV$ and $d=\operatorname{ord}_p(U/V)$ divides both $p-1$ and $2g$. Lift $U^d-V^d$ to exponent $2g$. At 2 start at the odd-base squares congruent to 1 mod 8. Thus $v_p(D)\log p\le pw+\log(2g)$, including one base 1. With $Y=u^{1/4}$, $\sum_{p\le Y}p\le Y^2$ and $g<2u$, strict size gives $G<5u^{3/4}+\Sigma+\mathcal J_{1/4}$. So both entries require $\mathcal J_{1/4}>u/(4N)$ and exclude $h_c\le S\log S/4$ by the preceding endpoint argument at $x=S\log S/8+\log2$. Both results allow arbitrary $Q_T$.

**P3-006 · No selected $B$ prime.** [implication | unchecked | class] PROVED-FULL · `exec: false` · L501–550.

Suppose $A=U^g,C=V^g$, $1\le U<V$ coprime, $T\supseteq\operatorname{supp}(AC)$ and $B_T=B/B_0$. Weak entry and $H_c\ge BC$ give $B_T^{2N}\ge B^{2N+1}/C^{2N-1}\ge V^{2g-2N-1}$ from $B\ge V^{g-1}$. When $B_T=1$ this gives $g\le N$. If $g=N\ge2$ and $U\ge2$, $H_c\ge A^2$ forces $UB\le C$, whereas $U(1-(U/(U+1))^2)>1$. If $U=1$, $(C-1)^{2N+1}/C^{2N-1}\ge(3/4)(9/4)^N>1$. Thus $g\le N-1$. Missing primes of $AC$ only make (A) harder. At $N=1$ equality $g=1$ occurs for $(1,1,2)$ with $T=\{2\}$.

For $g=N-1$, $U=g^N,V=U+1$, the inequalities $B\le gV^{g-1}$ and $H_c<C^2$ give $B^{2N}H_c/C^{2N}<g^{2N}/V^2<1$. This works also for $g=1$ where the first estimate is equality. It proves weak sharpness without claiming squarefreeness. At $(64,17,81)$, $T=\{2,3\}$, $B_0=17$ is squarefree and $g=2=N-1$ at first weak entry. Including $B$ primes defeats this argument, for example $T$ containing the whole support gives $E=0$ and $H_c<C^2$ for all $g$.

**P3-007 · Reviewer strengthening by varying the determinant dimension.** [implication | unchecked | class] PROVED-FULL · `exec: false`. This deduction extends the submitted argument.

In the two-base class of P3-004, both entries force $\Sigma>(15/32)\ell$. Suppose instead $\Sigma\le(15/32)\ell$. Then $\#T\le2\ell$ and $\sum_{p\in T}p^2\le e^{2\Sigma}\le u^{15/16}$ since the sum of squares of distinct primes is bounded by the square of their product. For each $p\nmid PQ$ in $T$, take $s,e$ as in (B) but **rebuild** the minor with
$$
 K_p=\left\lceil \sqrt u+2^{160}e^2 W^2/\ell^2\right\rceil,\qquad
 R_p=\lceil2^{65}\sqrt{K_p}\rceil .
$$
If $s>1$, $e<u^{3/16}$ and the added term is $\le\sqrt u$ by $\ell>2^{565}N^6$. Otherwise $e<p$. Hence
$$
 \sqrt u\le K_p\le3\sqrt u+2^{160}p^2 W^2/\ell^2\le u,\quad
 128eR_pW\le2^{73}\sqrt{K_p}eW\le K_p\ell/128.
$$
The argument bound $t\le4uR_p<u^2$ still holds. Apply the small branch if $\max(a',b')\le R_p$. Otherwise the rank proof and the congruence argument use $K_p$ throughout with $64K_ps\ge\lceil6K_p\ell/\log p\rceil$. The lower price is $378K_p^2\ell$ and the upper price is $<320K_p^2\ell$ by the new displayed bound. No claim about a common minor across primes is needed. This proves $v_p(D)\log p<16K_p\ell$ individually. Retain the original real estimate. Consequently
$$
 G\le\log(C/D)+\sum_{p\in T}v_p(D)\log p
 <128\sqrt u\,\ell^2+2^{164}u/\ell< u/(2N).
$$
The last step uses $\ell^2\le u^{1/4},\ u>2^{4096}N^8$ and $\ell>2^{565}N^6$. This contradicts (A).

**P3-008 · Reviewer common-power price and both endpoints.** [implication | unchecked | class] PROVED-FULL · `exec: false`.

For P3-005 assume $\Sigma\le(3/4)\ell-\log(2N)$. Use $\sum_{p\in T}p\le e^\Sigma$ and $\#T\le2\ell$ directly. Then
$$
 G\le\log2+w+w e^\Sigma+2\ell\log(4u)<3u/(4N),
$$
since $w e^\Sigma\le u/(2N)$ and the other terms sum to $<u/(4N)$ at strict size. Again (A) fails. For either $(\alpha,b)=(15/32,0)$ or $(3/4,\log(2N))$, if $h_c\le\alpha S\log S$ then
$$
 S/4<u\le x=(\alpha/2)S\log S+\log2,\qquad
 \Sigma<2u/S<\alpha\log u-b.
$$
Indeed $\alpha\log t-b-2t/S$ is concave, positive at $S/4$ and at $x$. The latter value exceeds $\alpha\log((\alpha/2)\log S)-b-1>0$ since $\log S\ge2^{566}N^6$. This proves the **inclusive** $15S\log S/32$ and $3S\log S/4$ exclusions with the original guards and arbitrary $Q_T$.

For nonvacuity of the guarded strict range take $b_0=\lfloor S\log S/16\rfloor$, $C=3^{b_0},A=2^{b_0}$ or $2^{b_0-1}$, $T=\{2,3\}$. Then $h_c=2b_0\log3+O(1)$ is strictly above $S(1+\log6)$ and below $7S\log S/32$. These examples test the small and large reduced-exponent branches. Weak entry fails as $B_0=C-A$ is coprime to 6 and $G$ tends to zero with $b_0$. Taking $A=1,C=2^{b_0},T=\{2\}$ tests the one-base endpoint. No simultaneous witness is claimed in an excluded range.

**P3-009 · First scalar boundary.** [theorem | unchecked | finite_test] EXACT-COMPUTED · `exec: true` · L643–693. The index $0\le m<N$ is admissible if
$2^{12m+90}+2+\lceil2\log_2 N\rceil\le\mathcal E_N$. Use the bit length of $N^2-1$ for the ceiling including $N=1$. At $45$, $45^6 7^7=6838508054109375$ lies between $2^{52},2^{53}$, so $m=43$ passes ($2^{606}$ plus the additive cost) and 44 fails ($2^{618}$). At fixed $m=44$ the scaled prices $N^6J_N^7$ at $71,72$ are $268645766625492992,292162779488452608$, straddling $2^{58}$. For $m=45$ at $250,251$ they are $1167717041015625000000,1196024001258868923969$, straddling $2^{70}$. The integer margins times $2^{560}$ exceed the ceiling cost. The right side grows by more than the ceiling increment, so these transitions are first. Diagonally $\mathcal E_{N+1}/\mathcal E_N\le2^6(3/2)^7<2^{12}$. The scaled ratio to $2^{12N+78}$ strictly decreases and has ample additive slack through 44 by the price at 44. It is below one from 45 on.

The independent enumeration in `conic.py` uses the sorted place values and the integer difference $H_c(e^E)^N-C^{2N}$. For $(1,5,6),T=\{2,5\}$, $(1,6,7),T=\{3,7\}$ and $(1,4,5),T=\{5\}$ it gives $(H_c,Q_T,e^E)=(30,3,27),(42,1,4),(20,4,16)$ and first indices $12,2,7$. The last two differences at $6,7$ are $91403695,-734806505$. These miss strict entry. The first example also separates inside and outside support. This boundary was already in W22B-P4.

### 2. CONDITIONAL / PARTIAL / NUMERIC

**P3-013 · Conditional scalar and radical transfer.** [implication | unchecked | class] · `exec: false` · L695–775. $Q_T=1$ is exactly full support of $AC$ in $T$ with squarefree $B_0$. For $N=45$ the missing implication is $B_0^{90}H_c\le C^{90}\Rightarrow h_c\le S(1+\Sigma)$. Within the two-base guard an upper bound $\mathcal J_{\rm high}\le u/46$ would suffice. The full case still needs an actual support inequality outside both guards. The high-order hypothesis uses inside multiplicity even if $B_0=1$.

For $\delta=\log Q_T,\ R_T=\sum_{p\in T,p\mid ABC}\log p,\ \beta=2\log C-h_c$, one has $\log\operatorname{rad}(ABC)=R_T+(E-\delta)/2$. Since $H_c/C^2=\max(t^2,1-t)$ at $t=A/C$ and the crossing is irrational, $0<\beta<\beta_*=\log((3+\sqrt5)/2)$. Write $Z_m=2^{2^{12m+90}},\ K_m=2^{Z_m},\ k_m=\log K_m$. **Assuming** just the Row 02 inequality $\mathscr A_m$ at this index, substitution of (A) gives
$$
 \delta\le(1/(m+2)-1/N)h_c+2(m+1)k_m/(m+2)+2R_T+\beta/(m+2).
$$
For $45,43$ this is $Q_T^{45}H_c\le K_{43}^{88}\exp(90R_T)C^2$. The height coefficient is zero. Under strict entry $\delta/h_c<t_m=1/(m+2)-1/N+A_m^*/((m+2)S)$ with $A_m^*=2(m+1)k_m+\beta_*>2(m+2)$. For admissible $m$, $Z_m/S\le1/(4N^2)$, so the positive correction is $<1/(2N^2)$. For **successive admissible** $m,m+1$, $N\ge2$ and $(m+2)(m+3)\le N(N+1)<2N^2$, giving strict decrease. On an admissible diagonal the correction is smaller than $1/(N(N+1))$ including $N=1$. At $45$ the best admissible index still leaves zero defect possible. No unconditional use of $\mathscr A_m$.

**L777–830, 901–915 · [implication | unchecked | class].** With $c=a+b$ positive primitive, $\mathcal D=(abc)^2/256$, $\mathcal N_0=\operatorname{rad}(abc)$, $ab\le c^2/4$ gives $\mathcal D\le2^{-12}K_m^6\mathcal N_0^{6+6/(m+1)}$ assuming $\mathscr A_m$. Slack $\eta>0$ takes $m=\max(0,\lceil6/\eta\rceil-1)$ with log cost $6k_m-12\log2$. On $1/2<a/b<2$, $ab>2c^2/9$ gives $\mathcal D>c^6/5184$ and the stated converse with sixth root. For the given Frey family, $x=4X,y=8Y+4X$ yields coefficients $[1,(b-a-1)/4,0,-ab/16,0]$, discriminant $\mathcal D$ and $c_4=a^2+ab+b^2$ a unit at the bad primes. Applying the multiplicative reduction criterion gives the semistable interpretation for that family. The arithmetic inequalities themselves require no reduction theory.

On $y^2=x(x-a)(x+b)$ a nontorsion point with rational abscissa has rational multiple abscissae by conjugacy up to sign. Equality or a 2-torsion abscissa would imply a torsion multiple. The denominator product $D$ clears them. This proves integrality and distinctness only. The distinguished differences give the primitive triple $(b,a,c)$ with radical dividing the radical of the full difference product. If the proposed radical estimate and $\mathscr A_m$ hold, then
$$
 \big(1-7200(1+1/(m+1))/M^{5/3}\big)\log c\le k_m .
$$
At $0<\kappa\le2^{-36}$ one has $M=\lfloor\kappa^{-3/10}\rfloor\ge1024$, $14400/M^{5/3}<1/4$, hence $\log c<(4/3)k_0$, $H_F=\log(abc)<4k_0$ conditionally. The separate upper endpoint $\log c\le H_F/2$ requires $ab\ge c$. It fails at $b=1$, but no qualifying tiny-height point is supplied. The missing tests are the simultaneous radical estimate, the lower height assertion for all triples and either exclusion of $b=1$ or a corrected upper endpoint. No counterexample to the full small-height hypothesis follows.

### 3. HUNCHES & UNEXPLORED BRIDGES

**L832–842 · [conjecture | unchecked | class].** A modified determinant could retain a defect at large common order by using the actual multiplicity across primes. P3-011 rules out a specific uniform rank prediction for the present grid. A replacement must price the residue blocks or exploit a further hypothesis, such as the depth of divisibility forced by (C). Free choice of first powers violates the base guards. The proposed possibility of always choosing an annihilating minimizing line is disposed of next.

### 4. FAILED / REFUTED / NEGATIVE REGISTER

**P3-010 · Reviewer counterexample to existence of an annihilating minimizer.** [counterexample | unchecked | class] PROVED-FULL · `exec: false` · L842, 846–856.

First, the supplied example works at the repaired $b=3S_5$, since $3\log3>1+\log6$ whereas $2\log3<1+\log6$. With $H=3^b,\ A$ the largest power of 2 below $H$, $x=(1,A,H,1,1)$, infinity $X,D,Z,Z+E-X,Z+Y$, at 2 $Y,Y+E-X,X,Z,D$, at 3 $Z,Z+D-E,X,Y,D$, the pairwise disjoint second planes have weights $h=\log H,a=\log A,h$. The fourth infinity prefix contains both weight-$h$ planes. Thus $X$ and $X-D$ both minimize, only the latter annihilates, and $\Delta=\log(A^2/(H+A))>h-\log8$. The earlier $2S_5$ is not revived.

Now keep $r=5,R=8,H_0=0,N=2,T=\{2,3\},b=3S_5$ and put
$$
 H=5\cdot3^b,\quad H/2<A=2^{\lfloor\log_2 H\rfloor}<H,\quad
 x=(1,A,H,2,1),\quad h=\log H,\quad a=\log A,\quad \eta=\log(1+A/H),\quad F=Z+D-E-X.
$$
Use exactly the following sorted frames. All selected evaluations are nonzero.

| Place | Rows | Positive gaps by prefix length | Local normalized product |
|---|---|---|---|
| Infinity | $X,D,Z,Z+E-X,Z+Y$ | $1:\log2,\ 2:h-\log2,\ 4:\eta$ | $2(1+A/H)/H^2$ |
| 2 | $Y,Y+E-X,X,Z,F$ | $2:a$ | $A^{-2}$ |
| 3 | $Z,F,X,Y,D$ | $2:h-\log5$ | $25/H^2$ |

Independence follows by subtraction. At 2, $X,Z,Y$ recover $E$ then $D$. At 3, $Z,X,Y,D$ recover $E$. At infinity recover $E,Y$ from the last two. The second planes $\langle X,D\rangle,\langle Y,E-X\rangle,\langle Z,D-E-X\rangle$ meet pairwise only at zero. The fourth prefix is $\langle X,D,Z,E\rangle$. The line $X$ earns incidence weight $h+\eta$. Every other line loses the first prefix and earns at most $\max(h-\log2,a,h-\log5)+\eta<h+\eta$. Therefore **$X$ is the unique minimizing line**, yet $Xx=1$. Direct substitution gives
$$
 \Delta=\log\frac{A^2}{50(H+A)}=-\log(H^5\mathrm{LHS})>h-\log400>h/2.
$$
Both entries pass and $N=1$ would fail the product. The height-zero row $X-E$ annihilates. Thus neither the literal normal conclusion nor the closed small-deficit test is refuted. The factor 5 is essential to break the tie with the 3-plane. At $b=10$ the independent rational replay gives $(H,A)=(295245,262144)$, $e^\Delta=34359738368/13934725$ with exactly the one-dimensional maximizing space $X$. This small plug-in tests incidences and weak entry only. Strict entry uses the preceding symbolic $b$.

**P3-011 · Reviewer large-order obstruction on the actual grid.** [counterexample | unchecked | class] PROVED-FULL · `exec: false`. This tests the proposed unraised rank shortcut. Equation (C) survives.

There are arbitrarily large primes $p$ with $\operatorname{ord}_p2>\sqrt p/4$. Indeed for even $X$, $X^{\pi(X)}\ge\binom X{X/2}\ge2^X/(X+1)$ by bounding each prime contribution by $X$. Among primes above $\sqrt X$, those of order $\le\sqrt X/4$ divide $\prod_{j\le\sqrt X/4}(2^j-1)$, whose log is $\le(\log2)(X/32+\sqrt X/8)$. Dividing by $(\log X)/2$ leaves fewer than the available primes for large $X$.

Fix $N=45$. For such a large $p$ set $K=p-1,\ R=\lceil2^{65}\sqrt K\rceil,\ a'=R+1,\ b'=1,\ P=2$. Choose odd $Q\in[p^2,5p^2]$ congruent to $2^{a'}$ mod $p^2$ but different mod $p^3$. There are at least two odd choices in the progression and at most one forbidden lift. Choose $g$ equal to $\lceil K^2/(a'\log2)\rceil$ or one more so $p\nmid g$. Put $A=Q^g,C=2^{a'g},B=C-A,T=\operatorname{supp}(AC)\cup\{p\}$. For all sufficiently large $p$, $a'\log2>\log Q$ and $K^2\le u=\log C<K^2+2a'\log2<(K+1)^2$. This is exactly the prescribed $K,R$, with $W=O(\log p)\le u^{1/32}$. The prime exceeds $u^{7/32}$, $e_p>B_N$, and $v_p(B)=2$ by lifting. Strict entry holds eventually since $S$ is fixed and $\Sigma=O(\log p)$. Weak entry fails since $B_0=B/p^2$ and $G=2\log p+o(1)$. Outside squarefreeness is not assumed.

On the full grid $t=i+(R+1)j$ runs through consecutive integers starting at zero, including $0,\ldots,128K-1$. For **every** integer $1\le e\le K\ell/(RW)$ the reduced rows on these columns are
$$
 t^k z_l^t,\qquad z_l=2^{el}\pmod p,\quad 0\le k<K,\ 0\le l<128 .
$$
Indeed $Q\equiv2^{R+1}$. The nodes are distinct since $127K\ell/(RW)<\sqrt p/4$ for large $p$, using $W\ge2\log p$ and $R\ge2^{65}\sqrt{p-1}$. The transpose evaluates a polynomial of degree $<128K$ by the operators $(z\partial_z)^k$ at the nodes. These are triangular in usual derivatives with nonzero leading factor $z_l^k$. Since $k!$ is invertible for $k<K<p$, a null polynomial would have 128 distinct zeros each of multiplicity $K$, impossible. Thus the rank is **$128K$ already modulo $p$**, precluding any uniform $65K$ bound at that price from mere divisibility by $p^2$. The same calculation permits replacing the upper price by any fixed small multiple fitting the displayed node inequality. This says nothing against a theorem needing the very deep hits in (C), or a different matrix.

A small geometric model at $p=131,\ K=130,\ R=129,\ Q=19389$ gives valuation 2 of $2^{130}-Q$ and full determinant 1 mod 131 for $e=1$. At $e=2$ the nodes collide and the determinant vanishes. This model deliberately scales $R$ down and does not claim the large-size hypotheses.

**P3-012 · Scalar and exponent-six barriers.** [counterexample | unchecked | class] PROVED-FULL · `exec: false` · L858–899. At $n=N-1\ge44$, the diagonal gap gives $S\le Z_n/2<k_n$. Take formal $C=e^{2S}$, $q=C^{-1/N}<1/4$, $B=qC$, $A=C-B$, $E=2\log B$, $\delta=0$, $\Sigma=R_T=\log6$. Then $\beta=-2\log(1-q)<2/3$, $h_c=4S-\beta>S(1+\Sigma)$ and the weak margin is $\beta/N$. For $m\le N-2$ the scalar coefficient of $\log C$ from the formal $\log B$ is at least one. Otherwise the shortfall is $\le2S/N<k_n\le k_m$. These are real scalar assignments with no realized radical. The failure is limited to scalar sufficiency.

For the exponent-six endpoint take $m=4\cdot5^{k-1}$ and $a=2^s,b=3^t$ with $s\equiv m/2,t\equiv0\bmod m$, $s\ge16,t>0$ and $|s-t\log_2 3|<1$. Such pairs exist arbitrarily far out by irrational rotation. Since $2^2=-1\bmod5$, lifting gives $2^{m/2}=-1\bmod5^k$ and $3^m=1\bmod5^k$. Thus $5^k\mid c$ and $\mathcal N_0\le30c/5^k$. Balanced size yields $\mathcal D/\mathcal N_0^6>5^{6k}/(5184\cdot30^6)$. Positive slack is untouched. The replay at $(s,t)=(26,16),(190,120),(950,600)$ has $v_5(c)=1,3,4$. At the first pair the reduced curve has conductor 660933510.

### 5. DO-NOT-REDO & KILL CRITERIA

* If the normal must minimize the original score, P3-010 kills that strategy. Permit another line. Preserve the closed small-deficit implication.
* If a grid proof gives a low rank mod $p$ solely from $p^2\mid D$ with inexpensive $e$, test P3-011. A changed proof must explain which hypothesis or matrix excludes its distinct nodes.
* If a conic is in either new height interval, apply the corresponding guard, with equality at the upper end. Above it, test the actual inside excess. If a candidate merely realizes the scalar numbers, it has not passed the integer test.
* If $B_T=1$ and the endpoints are common $g$-th powers with $N\ge2$, discard $g\ge N$. If $B_T>1$, charge its multiplicity. Do not infer $\Sigma$ from multiplicity alone.
* If a moving-prime example uses $x=(p,-q),T=\{p,q\}$, then $\Sigma\ge h$ prevents strict entry, even when $q-p=O(\log q)$ gives near-linear loss and normal height $h>144$. The fixed-prime R5c loss obstruction to a uniform constant also fails to give both entries.

## Disposition and blind review

1. **Highest scientific priority · P3-003, 004, 007, 008.** Independently derive the finite determinant after varying $K$ with $p$, including $p=2$, $s=1$, $64Ks=E$, the small reduced-exponent branch, $\sum p^2$ and both inclusive endpoints. Try to break (C) before using the $S/92$ average. These are the premises most likely to change the next arithmetic experiment.
2. **Priority for refutation · P3-010 and 011.** Reconstruct all positive-gap intersections from the eight rows without using the claimed winner. Then challenge the equality of the actual grid dimension, the order count and the confluent rank in characteristic $p$. Test the boundary between a shallow double hit and (C). The hunch about annihilating minimizers fails even with height-zero labels. No certified theorem has that conclusion.
3. **P2 · Focus on 004 and 008.** Referee the normalized weights, translated phase and iterated upper limits, then try to recover a genuine-coefficient localization theorem excluding the far-frequency construction. Keep the signed two-leg target active. Repeating the already certified Gauss rate, packing and virtual pole count is low priority.

Use a blind distinct lineage on the mathematical statements with prior dispositions stripped. No third lineage is requested on the strength of this first pass. Reassess the claim-specific triggers before promoting any repair or using one premise in several branches. The coordinator should record the scoped localization and rank/minimizer findings in the live errata if landing them. The instruction for this review forbids tracked edits, so no errata or register change was made.

**EE Feedback** · CP-W2-142 and the W22B-P4-019 $3S_5$ correction surfaced immediately and prevented a false novelty or height claim.
The mixed query omitted CP-W2-119 and 124–125 from the top results. Direct lookup recovered the sharper rate and unshifted small values.

## Replay appendix · kept separate from the proof standard

All calculations below ran on the designated existing AWS worker in a fresh private directory. These are the final portable sources, with one terminal LF each. Run Python 3.12.3 with `python3 -Bu` (assertions enabled), GP/PARI 2.15.4 with `gp -qf -s 128M`. Require no GP diagnostics and the end markers as well as successful exit. The manifest gives the source and captured stdout digests. The floating digits can vary by platform. The report's own digest is supplied separately to avoid a self-reference.

* P2-006/007 · `cyclo.gp` compares direct primitive character sums, Kloosterman inversion, the character eigenbasis and an independent mixed product for both parities at $3\le m\le35$. Nonunits are excluded at the original modulus. Even moduli use a coprime test $N$ when the actual one is inadmissible. The exact cyclotomic comparisons precede numerical embeddings.
* P2-002–005/008 · `waves.py` tests actual logarithmic modulation counts, all-character variances, signed congruence counts and the finite periodized Fourier identity. At $m=529$, $J=60816$, the mixed count is 2037759998928. It separately tests complex loss and Taylor factors. The finite sampled bump does not prove a continuous tail estimate. `edges.py` checks parity mass, packing inequalities, far modes at one time and endpoint prices. `spin.py` constructs the full matrix group, derives the two order-five classes and checks all restrictions and graph pairings over $\mathbb Z[\phi]$. The inner products times 120 are $-120,120,120$, the nonnested pairing values $0,2,4$. It also optimizes the integral cone for sample multipliers. The irrational equality case is proved on paper.
* P3-001–011 · `flags.py` obtains intersections by rational nullspaces, optimizing over all incidence subsets. `conic.py` enumerates primitive inputs, outside factors and actual products, checks sharp weak transitions through $N=45$ on selected families and integer scalar cutoffs. `minors.py` computes actual scaled determinants by fraction-free elimination. At $p=2,5,3,7$ it finds valuations $209,78,57,45$ against divisibility floors $78,39,15,15$. It checks the confluent formula directly at small sizes and uses that formula at $p=131$. `prices.py` tests the log envelope and exact ceiling transition, including where decrementing $s$ loses precision. These are smaller algebraic models and symbolic bounds. They are not large-height witnesses of simultaneous entry.
* `mellin.gp` checks both Mellin normalizations numerically and the arithmetic Frey examples exactly. An initial whole-interval quadrature missed its $10^{-30}$ tolerance at about $1.4\cdot10^{-15}$. Subdivision gave errors below $2\cdot10^{-39}$ without changing the tolerance. A preliminary larger cyclotomic run exhausted GP's default stack and used an invalid display helper. The complete rerun uses a 128 MB stack, the group exponent and direct sign comparison. A linear integer precision search was interrupted in favor of binary search. Earlier partial outputs remain outside this evidence set.

### SHA-256 manifest

```text
f88ffd3ba5fe8b8b7c2f21fb7babedf737c54b7f7e9584f2b36873a65bc45285  cyclo.gp
5b3ac1d7979f97ae97a61a9cc0c2d431adfff46e631c35a91c56f863f0b6c71c  cyclo.gp.out
0316cd33f81f869765ff27239f3473efdbb33f42335690de91c7406e02fce35f  waves.py
07f452fc869151366420fe2b02afead7ed461da93071bc2055bf32554815abca  waves.py.out
e2e1fb29a358a4f68ea41371723f8cdf30ae23367a6a3cd02494b89b6406c112  edges.py
7c8d5abe1b0afd84ba6f405a6bba6a5891eaee68f2c409d781d7cf31053f4c5f  edges.py.out
0d291d0a434365e65a79f76b06da9d76329e9c8887a3d16bba165e256d6ce1c3  spin.py
05599c96744cc60c9ee59c57ae13f6d6bf4c00c80d22f91547f04547a7823912  spin.py.out
7121d3c9f1307043c7f24d15e4364fb54eeac5366e4e006af4601b70b28c2ffb  flags.py
0b8a04e7513d39b2b0c1b7c773652413258e9799026d9e4ee45f4a28b351d1d1  flags.py.out
9064379bd4f28e6a74b3f30937f49b2f9af6da08b8583eea14640efb24ee3382  conic.py
0e970e3b949edfcc2242013dc53b4259781f6b198d508435eb0721876680b115  conic.py.out
d37a384cccc5798ba38ae3499d9069ff969ae5582eea1f2a208f4bd08e6a74a3  minors.py
b2e51411290369aa5c6bc6c106a1f3f0db3b53e09328236e4f69870d8a4a8f91  minors.py.out
b9f548a7028d439c029481bd4451c8b870b13c334e96e6d750314ea84e44a5fa  prices.py
e8196a9e7395b3507e7e37ce240f849181abb912ac7326947d2ef3682829bf3f  prices.py.out
b5607b2a9788d36779a1683c7761e7893455d817511dc57c3b5fcb6b88f36f6b  mellin.gp
655738406444a12805de585d4d698db4fc133fe2b216511230bea16876fd9edf  mellin.gp.out
```

### cyclo.gp

```gp
default(realprecision,65);
unitlist(m)=select(a->gcd(a,m)==1,[1..m]);
kl(d,t,D,z)=if(d==1,1,sum(a=1,d,if(gcd(a,d)==1,z^((D/d)*((a+t*lift(1/Mod(a,d)))%d)))));
{
for(m=3,35,
  G=znstar(m,1); U=unitlist(m); n=#U;
  D=lcm(m,G.cyc[1]); z=Mod(x,polcyclo(D)); N=if(m%2,1762^2,5);
  if(gcd(N,m)!=1,N=1);
  C=apply(a->znconreychar(G,a),U);
  W=matrix(n,n,i,j,z^(D*chareval(G,C[i],U[j])));
  Z=matrix(n,n,i,j,z^((-D*chareval(G,C[i],U[j]))%D));
  T=vector(n,i,sum(j=1,n,W[i,j]*z^(D/m*U[j])));
  for(k=0,1,
    S=select(i->zncharconductor(G,C[i])==m && chareval(G,C[i],-1)==k/2,[1..n]);
    v=vector(m); f=vector(m);
    for(j=1,n,
      r=U[j]; v[r]=sum(h=1,#S,T[S[h]]^2*Z[S[h],j])/m;
      fordiv(m,d,
        t=m/d;
        if(gcd(d,t)==1,
          rr=if(d==1,1,r*lift(1/Mod(t^2,d)));
          f[r]+=moebius(t)*eulerphi(d)*(kl(d,rr,D,z)+(-1)^k*kl(d,-rr,D,z))/(2*m)
        )
      );
      if(f[r]!=v[r],error("CRT",[m,k,r]))
    );
    for(i=1,n,
      lam=if(setsearch(Set(S),i),T[i]^2*z^(D*chareval(G,C[i],N))/m,0);
      for(j=1,n,if(sum(h=1,n,v[lift(Mod(U[j],m)/(N*U[h]))]*Z[i,h])/n!=lam*Z[i,j],error("eigenvector")));
      if(m==7 && k==0 && lam!=0,print("lambda ",subst(lift(lam),x,exp(2*Pi*I/D))))
    );
    xx=vector(m,j,j^2+z^D*j); yy=vector(m,j,j^3-7);
    lhs=sum(h=1,#S,T[S[h]]^2*z^(D*chareval(G,C[S[h]],N))/m*sum(i=1,n,W[S[h],i]*xx[U[i]])*sum(i=1,n,Z[S[h],i]*yy[U[i]]));
    rhs=sum(i=1,n,sum(j=1,n,xx[U[i]]*yy[U[j]]*v[lift(Mod(U[j],m)/(N*U[i]))]));
    if(lhs!=rhs,error("mixed"));
    if(m==7 && k==0,
      forstep(r=2,4,2,
        cnt=vector(7); for(a=1,6,forstep(s=-1,1,2,cnt[lift(Mod(a,7)+s*r/Mod(a,7))+1]++));
        print("K7 ",r," counts ",cnt," value ",real(subst(lift(v[r]),x,exp(2*Pi*I/D))))
      )
    );
    if(m==18,print("18 parity ",k," primitive ",#S));
    if(m==15 && k==0,print("15 r=1 correction ", lift(v[1]-n*(kl(m,1,D,z)+kl(m,-1,D,z))/(2*m))))
  )
);
print("kernel ok")
}

g=x^5-x^4-11*x^3+x^2+12*x-4;
{
forprime(p=5,13,
  a=Mod(x,Mod(1,p)*g);
  w=prod(i=0,3,prod(j=i+1,4,a^(p^i)-a^(p^j)))/7048;
  print("prime, orientation, twist ",p," ",if(w==1,1,-1)," ",kronecker(p,881));
  if(a^(p^5)!=a || a^p==a || w^2!=1,error("orientation"))
);
print("orientation ok")
}
```

### waves.py

```python
from math import pi,cos,sin,sqrt,exp,gcd,log,ceil
from cmath import exp as cexp
from collections import Counter
def e(t):return cexp(2j*pi*(t%1))
for p in (13,17,23,29):
    m=p*p; R=p; J=ceil(log(m)**6); f=p*(p-1)
    L=[n for n in range(1,p) if R<8*n<2*R and gcd(n,m)==1]
    amp={n:exp(-1/(1-(17*(n/R-3/16))**2)) if abs(17*(n/R-3/16))<1 else 0 for n in L}
    mass=sum(a*a for a in amp.values())/R
    assert mass>0
    gen=next(a for a in range(2,m) if len({pow(a,j,m) for j in range(f)})==f)
    idx={pow(gen,j,m):j for j in range(f)}
    def chi(q,n):return e(q*idx[n%m]/f) if n%m in idx else 0
    def av(j):return 1 if not j%R else e(j/R)*(1-e((j*J%R)/R))/(J*(1-e(j/R)))
    d={}; vals=[]
    for a in L:
        for b in L:
            if a==b:continue
            r=a*pow(b,-1,m)%m
            d[r]=d.get(r,0)+amp[a]*amp[b]*av(a-b)/R
    for q in range(f):
        x=sum(amp[a]*amp[b]*av(a-b)*chi(q,a)*chi(q,b).conjugate()/R for a in L for b in L)
        vals.append(x.real)
    var=sum((x-mass)**2 for x in vals)/f
    assert abs(sum(vals)/f-mass)<2e-14
    assert abs(var-sum(abs(v)**2 for v in d.values()))<2e-20
    # exact congruence collisions including signed k, computed by residue class.
    K=2*J*R
    def nres(t):return (2*K-t)//m-(-2*K-1-t)//m
    data=[nres(t) if t%p else 0 for t in range(m)]
    collisions=sum(data[t]*data[(t*a*pow(b,-1,m))%m] for a in L for b in L for t in idx)
    assert collisions==sum(sum(data[r*pow(a,-1,m)%m] for a in L)**2 for r in idx)
    # DFT of sampled bump is the exact periodized dual, not a continuum tail test.
    for q in (1,2,p):
        g=sum(chi(q,n)*e(n/m) for n in idx)/R
        if q==p:
            assert abs(g)<1e-10;continue
        assert abs(abs(g)-1)<1e-10
        for j in (1,3,J):
            U=sum(chi(q,n)*amp[n]*e(j*n/R) for n in L)/sqrt(R)
            V=sum(chi(q,k).conjugate()*sum(amp[n]*e((j*R-k)*n/m) for n in L) for k in idx)/(R*sqrt(R))
            assert abs(U-g*V)<1e-9
        assert abs(g*g-abs(g)**2)>0.001
    print(m,J,'variance %.4g'%var,'mixed',collisions,'cost ratio %.4g'%(collisions/(R*R+R*K*log(2*R)+K*K)))
# Complex mixed coefficient and normalized Laplace identity
for U,V in [(1+3j,2-1j),(0,1j),(-1,1),(0,0)]:
    P=0.4+1.7j; E=cexp(-P); w=e(1/7); A=E*U; B=(E*V).conjugate()
    T=abs(A)**2+abs(B)**2; H=2*w*E*(E*U*V).conjugate()
    if not T:
        assert H==0;continue
    assert abs(1-(H/T).real-abs(w.conjugate()*cexp(P-P.conjugate())*A-B)**2/T)<2e-14
    for k in range(6):
        z=0
        for a,c in enumerate(__import__('math').comb(k,i) for i in range(k+1)):
            X=E**(k+1)*U**a*V**(k-a); Y=X*U*V
            z+=2*c*w*X*Y.conjugate()
        assert abs(z-H*T**k)<1e-10*max(1,abs(z))
    for l,h in [(1.e-9,1.e-3),(.1,1),(1,10)]:
        assert abs(H/T*(1-exp(-l*T)+exp(-h*T)))<=1+1e-14
print('wave checks ok')
```

### edges.py

```python
from fractions import Fraction as F
from math import log, sqrt, pi, gcd, prod
from cmath import exp
from itertools import product
def mob(n):
    c=1;p=2
    while p*p<=n:
        if n%p==0:
            c=-c;n//=p
            if n%p==0:return 0
        p+=1
    return c if n==1 else -c
def div(n):return [a for a in range(1,n+1) if n%a==0]
def phi(n):return sum(gcd(k,n)==1 for k in range(n))
for m in range(1,361):
    count=sum(mob(m//d)*phi(d) for d in div(m))
    via=sum(m//d*sum(mob(s)*mob(d//s) for s in div(d)) for d in div(m))
    diff=sum(mob(m//d)*sum(1 for a in range(d) if gcd(a,d)==1 and (a*(-1)-a)%d==0) for d in div(m))
    assert count==via and diff==mob(m)+(mob(m//2) if m%2==0 else 0)
    assert count>=abs(diff) and (count-diff)%2==0
# Algebraic slack and discarded mass on the worst permitted signs.
for h,d in [(F(1,1000),F(1,10)),(F(1),F(1)),(F(1,6),F(1,6))]:
    assert d/3-d/10-h/12>=3*h/20
    assert d-d/3-h/12>=7*d/12
    for eta in (F(0),F(10),F(29999,1000)):
        q=eta/30; eps=(1-q)/8; B0=10**12
        r=1
        while r*(1-2*eps-q)<=B0+q:r*=6
        assert 30*((-1+2*eps)*r+B0)/(1+r)<-eta
# Conservative upper envelope for the near strip and exterior shells.
for R in (1,2,10,1000):
    per=1+log(R+4)
    upper=(2*R+4)*per*8/3+2*(R/2+1)*(4*per/3+2)
    assert upper<100*(R+4)**2*per
# Arbitrarily far one-point arithmetic synthesis (m=7).
m=7; N=1762**2; C=N*m*m
chars=[{pow(3,i,m):exp(2j*pi*i*k/6) for i in range(6)} for k in (2,4)]
w=[c[N%m]*sum(c[i]*exp(2j*pi*i/m) for i in range(1,m))**2/m for c in chars]
for gap in (10,100,1000):
    q=[i+m*C*3**gap for i in range(1,m)]
    assert min(map(log,q))-log(C)>gap
    a=[sum(z*c[t%m].conjugate() for z,c in zip(w,chars))/6 for t in q]
    Y=[sum(h*c[t%m] for h,t in zip(a,q)) for c in chars]
    assert max(abs(y-z) for y,z in zip(Y,w))<1.e-12
    assert abs(sum(z*y.conjugate() for y,z in zip(Y,w))-2)<1.e-12
print('mass, packing and far phase ok')
# Test the high-order price threshold at the smallest allowed log S.
for N in (1,2,45,72,251,10**9):
    z=(2**560)*N**6*(N.bit_length()+1)**7*log(2)
    for alpha,penalty in [(15/32,0),(3/4,log(2*N))]:
        left=alpha*(z-log(4))-penalty-0.5
        right=alpha*log(alpha*z/2)-penalty-1
        assert min(left,right)>0
print('strict endpoint ok')
```

### spin.py

```python
from itertools import product
from collections import Counter
from fractions import Fraction as F
elts=[t for t in product(range(5),repeat=4) if (t[0]*t[3]-t[1]*t[2])%5==1]
idx={x:i for i,x in enumerate(elts)}
def mat(u,v):
    a,b,c,d=u; x,y,z,w=v
    return idx[(a*x+b*z)%5,(a*y+b*w)%5,(c*x+d*z)%5,(c*y+d*w)%5]
G=range(len(elts)); one=idx[1,0,0,1]
mul=[[mat(u,v) for v in elts] for u in elts]
inv=[r.index(one) for r in mul]
def gen(H,B):
    S=set(H); q=list(H)
    for u in q:
        for x in B:
            v=mul[u][x]
            if v not in S:S.add(v); q.append(v)
    return frozenset(S)
base=frozenset([one]); subs={base:()}; seen=[base]
for H in seen:
    done=set(H)
    for a in G:
        if a in done:continue
        K=gen(H,subs[H]+(a,)); done.update(mul[h][a] for h in H)
        if K not in subs: subs[K]=subs[H]+(a,);seen.append(K)
assert len(gen(base,set(mul[mul[a][b]][mul[inv[a]][inv[b]]] for a in G for b in G)))==120
def conj(z):return {mul[mul[t][z]][inv[t]] for t in G}
u=idx[1,1,0,1]; z=idx[4,0,0,4]
cl=conj(u); cl2=conj(mul[u][u])
assert len(cl)==len(cl2)==12 and not cl&cl2
order=[len(gen(base,[i])) for i in G]
# express traces as x+y*phi with phi^2=phi+1
def times(v,w):
    a,b=v;c,d=w
    return a*c+b*d,a*d+b*c+b*d
def plus(*a):return tuple(map(sum,zip(*a)))
def scale(c,v):return tuple(c*t for t in v)
def A(i):
    if order[i]==10:return scale(-1,A(mul[z][i]))
    if i in cl:return (-1,1)
    if i in cl2:return (0,-1)
    return ({1:2,2:-2,3:-1,4:0,6:1}[order[i]],0)
a=[A(i) for i in G]; b=[(x+y,-y) for x,y in a]
c=[plus(times(times(v,v),v),scale(-2,v)) for v in a]
theta=[plus(scale(-1,x),y,w) for x,y,w in zip(a,b,c)]
def inn(v,w):return plus(*(times(x,y) for x,y in zip(v,w)))
print('subgroups',sorted(Counter(map(len,subs)).items()))
print('120*inner products', [inn(theta,v) for v in (a,b,c)])
assert [inn(theta,v) for v in (a,b,c)]==[(-120,0),(120,0),(120,0)]
d={}
for H in subs:
    if len(H)<120:
        assert all(theta[i]==(scale(2,b[i]) if len(H)%5==0 else c[i]) for i in H)
    s,t=plus(*(theta[i] for i in H))
    assert not t and s%len(H)==0
    d[H]=s//len(H)
    assert d[H]=={1:4,3:2}.get(len(H),0)
def typ(H):return len(H) if len(H)%2 else 6
table=Counter()
for H,J in product(subs,repeat=2):
    val=d[H&J]-d[H]-d[J]+d[gen(H,subs[H]+subs[J])]
    assert val>=0
    if H<=J or J<=H:
        assert val==0
    else:
        pair=tuple(sorted([typ(H),typ(J)]))
        assert val=={(3,3):0,(3,5):2,(3,6):2,(5,5):4,(5,6):4,(6,6):0}[pair]
        table[val]+=1
print('ordered nonnested graph pairings',sorted(table.items()))
def range_orders(T):
    for h in range(T//4+1):
        e=T//2-2*h
        for d0 in range(e+2*h+1):
            for a0 in range(-h,e-d0+h+1):
                yield a0,e-d0-a0,h-d0,d0
for T in range(0,82,2):
    poles=[p for p in range_orders(T) if min(p[:2])<0]
    if T<4:assert not poles;continue
    if T==4:print('negative doublets at four',poles)
    for r in (1,7,46,322):
        assert max(min(r*a+b,a+r*b) for a,b,c,d in poles)==T//2-1-r
print('ok')
```

### flags.py

```python
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
def rref(rows):
    rows = [list(map(F,r)) for r in rows]
    t=0
    for k in range(5):
        i=next((i for i in range(t,len(rows)) if rows[i][k]),None)
        if i is None: continue
        rows[t],rows[i]=rows[i],rows[t]
        rows[t]=[z/rows[t][k] for z in rows[t]]
        for l in range(len(rows)):
            if l!=t: rows[l]=[z-rows[l][k]*s for z,s in zip(rows[l],rows[t])]
        t+=1
    return rows[:t]
def null(rows):
    R=rref(rows)
    piv=[next(i for i,x in enumerate(v) if x) for v in R]
    return [tuple(-R[piv.index(i)][j] if i in piv else int(i==j)
            for i in range(5)) for j in range(5) if j not in piv]
X,Y,Z,D,E=[tuple(int(i==j) for i in range(5)) for j in range(5)]
def add(*vs):return tuple(map(sum,zip(*vs)))
def neg(v):return tuple(-e for e in v)
def dot(a,b):return sum(u*v for u,v in zip(a,b))
def av(v,p):
    assert v
    z=abs(v)
    if not p:return z
    w=1
    while z%p==0: z//=p; w*=p
    return F(1,w)
def test(b,changed):
    H=(5 if changed else 1)*3**b
    A=2**(H.bit_length()-1)
    point=(1,A,H,1+int(changed),1)
    T=add(Z,D,neg(E),neg(X)) if changed else add(Z,D,neg(E))
    frames=[[X,D,Z,add(Z,E,neg(X)),add(Z,Y)],
            [Y,add(Y,E,neg(X)),X,Z,T if changed else D],
            [Z,T,X,Y,D]]
    assert len(set(sum(frames,[])))==8
    lhs=1; gaps=[]
    for p,fr in zip((0,2,3),frames):
        assert len(rref(fr))==5
        t=[F(av(dot(row,point),p),max(av(v,p) for v in point)) for row in fr]
        assert sorted(t)==t
        lhs*=prod(t)
        gaps.extend((i,t[i]/t[i-1],null(fr[:i])) for i in range(1,5) if t[i]>t[i-1])
    # Optimize over all intersections. Extra incidences have positive weight.
    scores={}
    for bits in product([0,1],repeat=len(gaps)):
        space=null([r for b,(_,_,eq) in zip(bits,gaps) if b for r in eq])
        if not space:continue
        score=prod(g**(i-5*b) for b,(i,g,_) in zip(bits,gaps))
        scores.setdefault(score,[]).append(space)
    best=min(scores); spaces=scores[best]
    assert best*lhs*H**5==1 and best**2>H and best<H
    assert best==F(A**2,(H+A)*(50 if changed else 1))
    if changed:
        assert spaces==[ [X] ] and dot(X,point)!=0 and dot(add(X,neg(E)),point)==0
    else:
        assert any(all(dot(r,add(X,neg(D)))==0 for r in null(w)) for w in spaces)
    if b==10:print('changed',changed, 'point',point,'expDelta',best,'dims',[len(w) for w in spaces], 'maximizers',spaces if changed else '')
for b in (10,11,24,53,127):
    for changed in (False,True):test(b,changed)
print('unscaled flags checked')
```

### conic.py

```python
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd,prod
def factors(n):
    d={}
    p=2
    while p*p<=n:
        while n%p==0:
            n//=p
            d[p]=d.get(p,0)+1
        p+=1
    if n>1:d[n]=1
    return d
def cov(A,B,T):
    C=A+B; H=max(A*A,B*C)
    es=[A*A,A*B,B*C,C*C]; X=prod(sorted(es)[:3])
    inside=1
    for p in T:
        inside*=p**sum(sorted([factors(v).get(p,0) for v in es])[1:])
    def out(x):
        return prod(p**e for p,e in factors(x).items() if p not in T)
    a,b,c=map(out,[A,B,C]);P=a*b*c;Q=a*c*(P//prod(factors(P)))**2
    E=a**3*b**2*c**3
    assert F(X,inside)==F(E,C*C)
    assert E==a*c*P**2
    assert E*prod(p for p in T if A*B*C%p==0)**2==Q*prod(factors(A*B*C))**2
    assert (Q==1)==(a==c==1 and max(factors(b).values(),default=0)<=1)
    for N in (1,2,3,6,7,11,12,45):
        if H*E**N<=C**(2*N):assert max(A,B)*P**N<=C**N
    return H,Q,E
for A,B in product(range(1,24),repeat=2):
    if gcd(A,B)!=1:continue
    C=A+B;H=max(A,B)
    norms=[]
    for x,z in product(range(-H,H+1),repeat=2):
        if not (x or z):continue
        q,r=divmod(-x*A*A-z*B*C,A*B)
        if r==0:
            assert x%B==0 and z%A==0 and q==-A*(x//B)-C*(z//A)
            norms.append(max(abs(x),abs(q),abs(z)))
    assert min(norms)==H
    sup=list(factors(A*B*C))
    for k in range(len(sup)+1):
        for T in combinations(sup,k):cov(A,B,T)
for A,B,T in [(1,5,[2,5]),(1,6,[3,7]),(1,4,[5]),(64,17,[2,3])]:
    H,Q,E=cov(A,B,T)
    def gap(n):return H*E**n-(A+B)**(2*n)
    n=next(j for j in range(1,46) if gap(j)<=0)
    print((A,B,A+B),H,Q,E,'first',n,'gaps',gap(n-1),gap(n))
for N in (2,3,4,7,12,45):
    g=N-1; U=g**N; V=U+1
    def ok(j):
        A=U**j;C=V**j;B=C-A
        return B**(2*N)*max(A*A,B*C)<=C**(2*N)
    assert ok(g) and not ok(N)
print('weak no-B transitions ok')
def val(n,p):
    e=0
    while n%p==0:e+=1;n//=p
    return e
for U in range(1,14):
    for V in range(U+1,19):
        if gcd(U,V)>1:continue
        for g in range(1,25):
            for sign in (-1,1):
                D=V**g+sign*U**g
                assert D>=V**(g-1)
                for p in (2,3,5,7,11,13,17,19,31,41,59,101):
                    assert p**val(D,p)<=2*g*V**p
def cost(N):return N**6*(N.bit_length()+1)**7
def adm(N,m):return 0<=m<N and (2**(12*m+90)+2+(N*N-1).bit_length()<=2**560*cost(N))
for m in (43,44,45):
    N=next(x for x in range(m+1,300) if adm(x,m))
    print('first pass',m,N,cost(N-1),cost(N))
print('45 index',max(m for m in range(45) if adm(45,m)),cost(45))
assert all(adm(N,N-1)==(N<=44) for N in range(1,1025))
print('conic ok')
```

### minors.py

```python
from math import comb, gcd, factorial, prod
from itertools import product
from fractions import Fraction as F

def val(n,p):
    assert n
    q=0
    while n%p==0:q+=1; n//=p
    return q
def det(a):
    a=[r[:] for r in a]
    prev=sgn=1
    for i in range(len(a)-1):
        j=next((j for j in range(i,len(a)) if a[j][i]),None)
        if j is None:return 0
        if i!=j:
            a[i],a[j]=a[j],a[i];sgn=-sgn
        for k in range(i+1,len(a)):
            for l in range(i+1,len(a)):
                w=a[k][l]*a[i][i]-a[i][l]*a[k][i]
                assert w%prev==0
                a[k][l]=w//prev
        prev=a[i][i]
    return a[-1][-1]*sgn
def order(x,p):
    return next(j for j in range(1,p) if pow(x,j,p)==1)

# Integral error rows on small nontrivial minors. One input forces a swap.
for p,P,Q,a,b,s,sign in [(2,3,5,3,1,2,1),(5,2,3,7,1,1,-1),(3,5,2,1,3,1,1),(7,2,3,5,1,1,1)]:
    if b%p==0:P,Q,a,b=Q,P,b,a
    e=(p-1)*p**(s-1)
    U,V=P**e,Q**e
    E=val(U**a-V**b,p)
    assert E>=s and val(P**a+sign*Q**b,p)<=E
    for g in (1,p,2*p**2):
        assert val(U**(a*g)-V**(b*g),p)==E+val(g,p)
    c=pow(b,-1,p**E)
    taylor=(E+s-1)//s
    grid=sorted(((b*i+a*j,U**i*V**j) for i,j in product(range(6),repeat=2)))
    K=3; L=6; M=K*L; rank=K+taylor-1
    A=[]; B=[]
    for k,l in product(range(K),range(L)):
        row=[t**k*w**l for t,w in grid[:M]]
        q=[t**k*sum(comb(c*t,i)*(U**l-1)**i for i in range(taylor)) for t,w in grid[:M]]
        assert all((x-y)%p**E==0 for x,y in zip(row,q))
        A.append(row);B.append(q)
    assert rank<M and det(B)==0
    z=det(A)
    assert z and val(z,p)>=(M-rank)*E
    print('p,precision,valuation,floor',p,E,val(z,p),(M-rank)*E)

# Explicit high-order model. Consecutive t from a rectangular grid.
p=131
K=p-1; L=128; M=K*L; R=129
a=R+1; Q=pow(2,a,p*p)+p*p
while Q%2==0 or (2**a-Q)%p**3==0:Q+=p*p
assert val(2**a-Q,p)==2 and (R+1)**2>=M and order(2,p)>=L
assert [i+a*j for j in range(R+1) for i in range(R+1)][:M]==list(range(M))
assert all(pow(2,i,p)*pow(Q,j,p)%p==pow(2,i+a*j,p) for i,j in product(range(R+1),repeat=2))
def cv(K,L,e):
    nodes=[pow(2,l*e,p) for l in range(L)]
    z=1
    for j,x in enumerate(nodes):
        for k in range(K):z=z*factorial(k)*pow(x,k,p)%p
        for y in nodes[:j]:z=z*pow(x-y,K*K,p)%p
    return z
def direct(K,L,e):
    return det([[i**k*pow(2,l*e*i,p)%p for i in range(K*L)] for l in range(L) for k in range(K)])%p
for k in (1,2,3,4):
    for l in (2,3,5,7):
        for e in (1,2,5,130):assert cv(k,l,e)==direct(k,l,e)
print('rank model',p,K,L,R,Q,order(2,p),cv(K,L,1),cv(K,L,2),cv(K,L,p-1))
assert cv(K,L,1) and not cv(K,L,2) and not cv(K,L,p-1)
# Ensure a literal subset with distinct arguments and non-integral binomial
# coefficients evaluated at integral t. Model witnesses only.
K=3; R=6; a=7; b=1
tvals=[b*i+a*j for j in range(R+1) for i in range(R+1)]
assert len(set(tvals))==(R+1)**2
assert len({i+R*j for j in range(R+1) for i in range(R+1)})<(R+1)**2
def detsmall(e):
    return det([[t**k*(2**(t%a)*3**(t//a))**(e*l) for t in tvals[:4*K]]
                for k in range(K) for l in range(4)])
assert detsmall(1)!=0 and detsmall(4)!=0 and not detsmall(0)
print('minor and order tests ok')
```

### prices.py

```python
# Guard envelopes, support prices and floor cases
for N in (1,2,45,2**32+1,2**130):
    logS_lower=(2**560*N**6*(N.bit_length()+1)**7)//2
    U=logS_lower-2
    assert U>=2**565*N**6 and 2**74*4<U
    assert 2**166*256*N < U
    assert (32*8*N)**4 < U**3
    assert 2**4096*N**8 > (256*33*N)**6
def minpow(p,n):
    lo=0;hi=n.bit_length()
    while hi-lo>1:
        t=(hi+lo)//2
        if p**t>=n:hi=t
        else:lo=t
    return hi
for p in (2,3,5,7,13,97,131,65537):
    for K in (1,2,127,1024):
        for h in (-1,0,1):
            u=p**32+h
            s=minpow(p**32,u**3)
            E=minpow(p,u**(6*K))
            assert 64*K*s>=E
            if h==0: assert 64*K*s==E
            if h>0: assert 64*K*(s-1)<E
            u=p**32+h
            bp=p**7
            assert (bp**32<=u**7)==(h>=0)
print('precision equality, adjacent integer and size tests ok')
```

### mellin.gp

```gp
default(realprecision,65);
s=3+I/3;
{
for(k=0,1,
 a=sum(i=-31,3,intnum(u=i,i+1,4*exp((s+k)*u)*besselk(0,2*Pi*exp(u))));
 b=Pi^(-s-k)*gamma((s+k)/2)^2;
 print("Mellin ",k," error ",abs(a-b));if(abs(a-b)>10^-30,error("Mellin"))
);
print("Mellin ok")
}
{
for(i=1,3,
 m=4*5^(i-1); t=0;
 while(1,t+=m; a0=round((t*log(3)/log(2))/m-1/2); s0=m*a0+m/2;
 if(s0>=16 && abs(s0-t*log(3)/log(2))<1,break));
 a=2^s0;b=3^t;c=a+b;
 if(c%5^i||c^6>=5184*(a*b*c)^2/256,error("Frey"));
 print("balanced k,s,t,v5 ",[i,s0,t,valuation(c,5)]);
 if(i==1,
   E=ellinit([1,(b-a-1)/4,0,-a*b/16,0]);
   if(E.disc!=(a*b*c)^2/256||E.c4!=a^2+a*b+b^2||ellglobalred(E)[1]!=factorback(factor(a*b*c)[,1]),error("model"));
   print("minimal example ",[E.disc,ellglobalred(E)[1]])
 )
);
print("Frey ok")
}
```

## Claim cards · untracked review format

Each claim is anchored to this report by the matching P2 or P3 number. P3-013 covers the conditional transport in P3 bucket 2. The delivered metadata follows the review request literally, including `status: unchecked`, `verified_families: ["Astra"]` and an unchecked verification axis. These are provisional claims. The family field records lineage, with no independent referee.

The current `tools/claims.py` accepts `unchecked` on axis two but lacks that value in its register-level `STATUSES`. These raw review cards therefore require translation before ingestion. Validate the requested envelope and axes first, then pass a distinct in-memory copy with only `status` mapped to `qualified` through `validate_record` and `check_links` against the current register plus this batch. No family is added. The unpublished report cannot have a Git-pinned span. All paths refer to the report and no raw-source path is a card field.

```claim-json
{"id":"CLM-W23-P2-001","rev":1,"rows":[4,10],"bin":1,"wall":"W2","title":"Wave 23 P2-001 · Local Artin factors, reflection and incidence transport","three_axis":"[implication | unchecked | universal]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"Finite Galois extensions of number fields, finite-dimensional complex representations. For reflection take the even two-root wave with bounded roots and the stated conductor. For Dedekind assume Row 04.","statement_tex":"Local polynomials exist uniquely and products converge normally for $\\Re s>1$. Even reflection gives an entire continuation with the same factors. Universal Row 04 implies both Row 10 identities by augmentation and the incidence kernel.","open_gap_tex":"The reflection law and universal continuation remain open.","constants_exact":[],"scope_counterexample":"The graph module vanishes for nested subgroups. The even Mellin axis vanishes for odd parity.","next_target":"Test the remaining faithful constituent.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":["CLM-W22B-P2-007","CLM-W22B-P2-008"],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P2-002","rev":1,"rows":[4,10],"bin":1,"wall":"W2","title":"Wave 23 P2-002 · Mixed count for the short Gauss polynomial","three_axis":"[theorem | unchecked | universal]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"Either primitive parity, denominator $\\varphi(m)$, zero extension and the smooth auxiliary profile, $J=\\lceil(\\log m)^6\\rceil$ as in P2-002.","statement_tex":"The mean of $|S_m-g|^2$ is $O((\\log m)^{-3})$ and that of $|S_m^2-g^2|$ is $O((\\log m)^{-3/2})$.","open_gap_tex":"CP-W2-119 is stronger. No uncontrolled Taylor transfer.","constants_exact":[],"scope_counterexample":"There is no primitive normalization at 18. Low moduli may have zero auxiliary mass.","next_target":"Keep the conjugations and both congruence branches.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":[],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P2-003","rev":1,"rows":[4,10],"bin":1,"wall":"W2","title":"Wave 23 P2-003 · Normalized sublevel and loss transfer","three_axis":"[implication | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"P2-003 local roots, profiles, prime energy upper bound and fixed primitive row measure. For the forward direction add finite lower anchors and matching discrepancy tending to zero. For the reverse assume the stated failure event.","statement_tex":"Growth of exponent $5/8$ holds outside arbitrarily small mass. Forward gives $J_L\\to c_*$. Failure gives upper real limit at most $c_*-c_0d_0^2/(2M_0)$. Under the anchors both normalized Laplace tails have small mean with the Gauss-square weight.","open_gap_tex":"The all-twist strip and genuine saturation have not been supplied.","constants_exact":[],"scope_counterexample":"Zero log process defeats anchoring by growth alone. Raw scales need separate bounds.","next_target":"Use the quantitative small values where the prime mean holds.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":[],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P2-004","rev":1,"rows":[4,10],"bin":1,"wall":"W2","title":"Wave 23 P2-004 · Reviewer equivalence at saturation","three_axis":"[equivalence | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"Same profiles and phases as P2-003 with tight growth, CP-W2-124 (1) and CP-W2-125 (4).","statement_tex":"$\\limsup_L\\Re J_L=c_*$ iff $\\limsup_n\\limsup_L\\Re\\mathcal J_{n,L}=c_*$.","open_gap_tex":"No individual value away from extremality or arithmetic sign is identified.","constants_exact":[],"scope_counterexample":"The moving trace-zero continuation need not satisfy the prime mean. The cubic is a positive control.","next_target":"Challenge the lower bound on the zero-shift weight and the order of limits.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":["CLM-CP-W2-124","CLM-CP-W2-125"],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P2-005","rev":1,"rows":[4,10],"bin":1,"wall":"W2","title":"Wave 23 P2-005 · Packed net poles at fixed slack","three_axis":"[implication | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"Same-twist signed divisors, unit-interval variation, separated pole groups and $q$ admissible pairs as in P2-005.","statement_tex":"For each fixed $0\\le\\eta<30$ a fixed probe exponent and a member of the fixed test list give violation on length at least $ch_0/(12q)$ per packed row.","open_gap_tex":"Packing and the arithmetic small violation mass remain separate hypotheses.","constants_exact":[],"scope_counterexample":"A lone pole with no companion does not force strict violation at 30.","next_target":"Estimate genuine signed fixed-test violations.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":["CLM-COACH06-008"],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P2-006","rev":1,"rows":[4,10],"bin":1,"wall":"W2","title":"Wave 23 P2-006 · Primitive partial isometry and mixed normalization","three_axis":"[theorem | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"$(N,m)=1$, fixed parity and the primitive Gauss-square kernel on units. For the mixed identity assume absolutely convergent coefficient expansions at fixed cutoffs.","statement_tex":"On $\\bar\\psi$ the eigenvalue is $\\psi(N)g_\\psi^2$ on selected characters and zero otherwise. For $X=E,Y=EUV$, P2 (12) must be doubled for the constant Laplace coefficient. The exact equality $q=Nm^2n$ is empty for $m>1$.","open_gap_tex":"Uniform control of the mixed expansion remains open.","constants_exact":[],"scope_counterexample":"The top-only even kernel at 15 differs by 2/5 at argument 1.","next_target":"Control the full arithmetic sum without erasing the root.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":["CLM-CP-W2-120"],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P2-007","rev":1,"rows":[4,10],"bin":1,"wall":"W2","title":"Wave 23 P2-007 · Cyclotomic and orientation controls","three_axis":"[theorem | unchecked | finite_test]","status":"unchecked","verified_families":["Astra"],"exec":true,"hypotheses_tex":"Primitive parity on $3\\le m\\le35$, coprime test conductor as in the replay. For the lift use the given quintic and CP-W2-105 signs.","statement_tex":"The exact character kernel agrees with CRT, $K_7(2)>0>K_7(4)$, the even correction at $(15,1)$ is $-2/5$ and both lists at 18 are empty. Orientations at $5,7,11,13$ are $-,+,-,+$.","open_gap_tex":"No limiting sign follows from finite rows.","constants_exact":[],"scope_counterexample":"Modulus 18 has all characters induced from 9.","next_target":"Test any new formula on proper divisors and both parities.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":["CLM-CP-W2-105"],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P2-008","rev":1,"rows":[4,10],"bin":4,"wall":"W2","title":"Wave 23 P2-008 · Reviewer far-frequency construction","three_axis":"[counterexample | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"Allow finite Dirichlet coefficients chosen per modulus and block, with no uniform coefficient budget. Keep the primitive rows and true phase.","statement_tex":"For any $D>0$ one can achieve $w X\\bar Y=1+O(\\epsilon)$ uniformly using only $\\log(Cn/q)<-D$.","open_gap_tex":"No counterexample for fixed genuine coefficients.","constants_exact":[],"scope_counterexample":"Choose X constant and approximate the inverse character transform of w on each unit class.","next_target":"Prove a uniform far-sum bound for the true Euler coefficients.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":[],"kills":[{"target":"Localization from empty equality and pointwise transform decay","instance":"Far polynomials in every unit class","keeps":"Root, units, finite absolute convergence","drops":"Genuine Euler coefficient constraint and uniform cost"}],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P2-009","rev":1,"rows":[4,10],"bin":4,"wall":"W2","title":"Wave 23 P2-009 · Proper restrictions with one negative doublet","three_axis":"[counterexample | unchecked | instance]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"$G=\\mathrm{SL}_2(\\mathbb F_5)$ with the stated faithful doublets and symmetric cube.","statement_tex":"$\\Theta=-A+B+\\chi_{4g}$ has genuine proper restrictions and nonnegative induced-linear pairings even after external abelian character twist. Permutation and graph pairings are nonnegative on the base group.","open_gap_tex":"No actual Artin divisor is constructed.","constants_exact":[],"scope_counterexample":"The coefficient of A is negative but the sum of the two doublet coefficients is zero.","next_target":"Seek a comparison sensitive to the individual coefficients.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":["CLM-W21-E4R1-002"],"kills":[{"target":"Sign from all monomial tests","instance":"(-1,1,1,0)","keeps":"Proper restrictions, graph tests and linear induction","drops":"Realization as an arithmetic divisor"}],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P2-010","rev":1,"rows":[4,10],"bin":4,"wall":"W2","title":"Wave 23 P2-010 · Strict cone threshold","three_axis":"[equivalence | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"Integral cone P2-010, even $T\\ge4$, $J\\ge0$ integral and $0\\le C_0<30$.","statement_tex":"The two normalized bounds force both signs exactly when $\\phi^{4J}+1>15T/(30-C_0)$.","open_gap_tex":"The arithmetic comparison at fixed slack remains missing.","constants_exact":[],"scope_counterexample":"At T=4 and J=1 the boundary slack 10 times the square root of five permits a negative sign.","next_target":"Keep the twist and strict endpoint in both orientations.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":["CLM-W22B-P2-003"],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P3-001","rev":1,"rows":[18],"bin":1,"wall":"W1","title":"Wave 23 P3-001 · Closed flag bound and simultaneous basis","three_axis":"[implication | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"Original selected independent frames over a number field, $r\\ge2$, weak product entry. For the common-basis corollary assume strict height entry and a shared adapted basis for every positive-gap prefix.","statement_tex":"A zero selected evaluation gives a normal. Otherwise $\\Delta\\le dh/N-rdJ_f$ suffices, including equality. The common-basis case gives $\\Delta\\le0$ and fits the printed normal cap.","open_gap_tex":"No generic large-deficit dichotomy.","constants_exact":[],"scope_counterexample":"At x=(1,1,2^b) the two planes share X-Y at weak equality. P3-010 is outside the common-basis case.","next_target":"Allow a short normal on a different line.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":["CLM-W22B-P4-001","CLM-W22B-P4-002","CLM-W22B-P4-003"],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P3-002","rev":1,"rows":[18],"bin":1,"wall":"W1","title":"Wave 23 P3-002 · Primitive conic and same-place transfer","three_axis":"[equivalence | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"Positive coprime $A+B=C$, rational conic and circuit rows of P3-002.","statement_tex":"Minimum normal height is $\\log\\max(A,B)$. Existence of weak frames is equivalent to $G\\ge h_c/(2N)+\\frac12\\log(A_0 C_0)$. Both entries transfer to the binary circuit at the same places.","open_gap_tex":"The converse needs the extra margin and strict comparison.","constants_exact":[],"scope_counterexample":"A conic at strict entry would have no normal within 1024.","next_target":"Retain all outside multiplicities.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":[],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P3-003","rev":1,"rows":[18],"bin":1,"wall":"W1","title":"Wave 23 P3-003 · Finite interpolation at the larger prime threshold","three_axis":"[theorem | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"Coprime $P,Q\\ge2$, integers $a,b\\ge1$, $u=\\log\\max(P^a,Q^b)\\ge2^{4096}$, $\\ell=\\log u>2^{80}$, $W=\\log(PQ)\\le u^{1/32}$, $K=\\lfloor\\sqrt u\\rfloor$.","statement_tex":"For $D=|P^a\\pm Q^b|$, both $\\log^+(e^u/D)$ and $v_p(D)\\log p$ for primes $p\\le u^{7/32}$ are strictly below $16K\\ell$.","open_gap_tex":"No general estimate for large residue orders at this size of minor.","constants_exact":[],"scope_counterexample":"At p=2 lifting must start at least modulo 4. When the largest reduced exponent equals R the grid can collide.","next_target":"Independently rederive the integer-valued rank defect and the two determinant prices.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":[],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P3-004","rev":1,"rows":[18],"bin":1,"wall":"W1","title":"Wave 23 P3-004 · High-order excess at simultaneous conic entry","three_axis":"[implication | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"Two entries as in P3-003, both conic entries, $N\\ge1$, arbitrary $Q_T$. Use the primes in (C), with $B_N=\\lfloor\\sqrt u/(\\sqrt N R W)\\rfloor$.","statement_tex":"$\\mathcal J_{\\rm high}>63u/(64N)+\\frac12\\log(A_0 C_0)$. At 45 this exceeds $u/46$ and average excess exceeds $S/92$. The interval $h_c\\le(7/32)S\\log S$ is excluded.","open_gap_tex":"The forced depth is still a necessary condition.","constants_exact":[],"scope_counterexample":"If all high-order hits are simple the sum is zero. Outside squarefreeness alone gives no such control.","next_target":"Bound the actual high-order excess above the new interval.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":["CLM-W23-P3-002","CLM-W23-P3-003"],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P3-005","rev":1,"rows":[18],"bin":1,"wall":"W1","title":"Wave 23 P3-005 · Common-power valuation and support","three_axis":"[theorem | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"Two entries $U^g,V^g$ with coprime positive bases of maximum at least two, $w=\\log\\max(U,V)\\le u^{1/4}$, $u=gw$.","statement_tex":"For the third entry $D$, $v_p(D)\\log p\\le pw+\\log(2g)$. Both entries would force $\\mathcal J_{1/4}>u/(4N)$ and $h_c>S\\log S/4$.","open_gap_tex":"No arbitrary unrelated bases.","constants_exact":[],"scope_counterexample":"U=1 is allowed. Odd bases at 2 require the square step.","next_target":"Exploit support jointly.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":["CLM-W23-P3-002"],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P3-006","rev":1,"rows":[18],"bin":1,"wall":"W1","title":"Wave 23 P3-006 · Exact no-B exponent endpoint","three_axis":"[implication | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"Weak conic entry, $A=U^g,C=V^g$, coprime $1\\le U<V$, $T$ containing support of $AC$ and no prime of $B$, $N\\ge2$.","statement_tex":"$g\\le N-1$ sharply for weak entry without imposing squarefreeness. At $N=3$ even $Q_T=1$ is attained by $(64,17,81)$ at $g=2$.","open_gap_tex":"No assertion of outside squarefreeness for the sharp family in every rank index.","constants_exact":[],"scope_counterexample":"At N=1 the triple (1,1,2) passes weak entry.","next_target":"Price the selected part of B when present.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":["CLM-W23-P3-002"],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P3-007","rev":1,"rows":[18],"bin":1,"wall":"W1","title":"Wave 23 P3-007 · Reviewer variable minor for the support budget","three_axis":"[implication | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"The two-base guard and both conic entries of P3-004 for any $N\\ge1$. At each $p\\nmid PQ$ in $T$ use $K_p=\\lceil\\sqrt u+2^{160}e^2 W^2/\\ell^2\\rceil$ with the exponent of P3-003.","statement_tex":"$\\Sigma>(15/32)\\log u$. In particular $h_c\\le(15/32)S\\log S$ is excluded including equality.","open_gap_tex":"This does not cover arbitrarily large support budgets.","constants_exact":[],"scope_counterexample":"The large-reduced-exponent test must be repeated with the enlarged grid. The strict-only family 2^(b-1),3^b witnesses the guarded range.","next_target":"Attack the per-prime cost and the aggregate square budget.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":["CLM-W23-P3-002","CLM-W23-P3-003"],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P3-008","rev":1,"rows":[18],"bin":1,"wall":"W1","title":"Wave 23 P3-008 · Reviewer common-power interval","three_axis":"[implication | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"P3-005 common powers and both conic entries with $N\\ge1$, any $Q_T$.","statement_tex":"$\\Sigma>(3/4)\\log u-\\log(2N)$ and $h_c>(3/4)S\\log S$.","open_gap_tex":"This leaves large height and the many-base complement open.","constants_exact":[],"scope_counterexample":"Taking A=1 and C=2^b tests the unit-base case. Both endpoints use strict lower entry.","next_target":"Check the concavity argument at growing N.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":["CLM-W23-P3-002","CLM-W23-P3-005"],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P3-009","rev":1,"rows":[2,18],"bin":1,"wall":"W1","title":"Wave 23 P3-009 · Integer admissibility and weak boundaries","three_axis":"[theorem | unchecked | finite_test]","status":"unchecked","verified_families":["Astra"],"exec":true,"hypotheses_tex":"$0\\le m<N$ and the integer comparison in P3-009 with $\\lceil 2\\log_2 N\\rceil$.","statement_tex":"At $N=45$ the last admissible index is 43. The first admissions of indices 44 and 45 are at 72 and 251. The three small input triples first pass weak entry at 12, 2 and 7.","open_gap_tex":"Integer admissibility does not supply the corresponding abc inequality.","constants_exact":[],"scope_counterexample":"At N=1 the ceiling is zero. None of the small triples passes strict entry.","next_target":"Preserve the coefficient-zero case at index 43.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":[],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P3-010","rev":1,"rows":[18],"bin":4,"wall":"W1","title":"Wave 23 P3-010 · Reviewer unique minimizer misses the short normal","three_axis":"[counterexample | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"Rank five, eight height-zero forms and the three frames of P3-010, $N=2,T=\\{2,3\\}, b=3S_5,H=5\\cdot3^b$, $A$ the largest power of two below $H$, $x=(1,A,H,2,1)$.","statement_tex":"Both entries hold and $\\Delta=\\log(A^2/(50(H+A)))>h/2$. The unique minimizing line is $X$ with $Xx=1$. The normal $X-E$ has height zero.","open_gap_tex":"The literal short normal remains available.","constants_exact":[],"scope_counterexample":"Changing H to a pure power of three restores a tie with the third plane.","next_target":"Test a non-minimizing candidate line or a different score.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":[],"kills":[{"target":"Existence of an annihilating minimizing line","instance":"The unscaled eight-label construction of P3-010","keeps":"Both entries, fixed three places, no zero evaluation, height-zero normal","drops":"Requirement that a normal minimize the deficit"}],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P3-011","rev":1,"rows":[18],"bin":4,"wall":"W1","title":"Wave 23 P3-011 · Reviewer full rank at a high-order double hit","three_axis":"[counterexample | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"The genuine grid family of P3-011 at $N=45$, $K=p-1$, $R=\\lceil2^{65}\\sqrt K\\rceil$, $P=2$, $Q\\equiv2^{R+1}\\pmod{p^2}$ with exact valuation two, $\\operatorname{ord}_p2>\\sqrt p/4$.","statement_tex":"For arbitrarily large such primes, strict entry and the base guard hold, $v_p(D)=2$, and every integer $1\\le e\\le K\\ell/(RW)$ gives rank $128K$ modulo $p$.","open_gap_tex":"Weak entry fails. A much deeper hit or different auxiliary matrix can escape.","constants_exact":[],"scope_counterexample":"At the scaled 131 model the first exponent gives full rank and the second collides.","next_target":"Quantify a rank loss requiring depth beyond a double hit.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":[],"kills":[{"target":"Unraised rank reduction from a large-prime double hit alone","instance":"P3-011 consecutive grid and confluent nodes","keeps":"Small bases, strict entry, high order, exact double hit","drops":"Weak entry, deep valuations and alternative grids"}],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P3-012","rev":1,"rows":[2,18],"bin":4,"wall":"W1","title":"Wave 23 P3-012 · Scalar relaxation and exponent-six failure","three_axis":"[counterexample | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"Formal conic scalars with $n\\ge44$ as in P3-012, or separately genuine balanced $2^s,3^t$ with the stated congruences.","statement_tex":"The formal scalars satisfy all abc-index comparisons and both aggregate entries. The arithmetic family has unbounded $\\mathcal D/\\mathcal N_0^6$.","open_gap_tex":"The scalar example lacks integer support. The endpoint obstruction leaves positive slack open.","constants_exact":[],"scope_counterexample":"At s=26 and t=16 the sum is divisible by five.","next_target":"Use actual integral support and retain positive slack.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":[],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

```claim-json
{"id":"CLM-W23-P3-013","rev":1,"rows":[2,18],"bin":2,"wall":"W1","title":"Wave 23 P3-013 · Conditional scalar transport and radical cost","three_axis":"[implication | unchecked | class]","status":"unchecked","verified_families":["Astra"],"exec":false,"hypotheses_tex":"Use (A) and the single Row 02 instance $\\mathscr A_m$. For the point test also assume the simultaneous radical estimate on all primitive differences.","statement_tex":"At $N=45,m=43$ under $\\mathscr A_{43}$ one has $Q_T^{45}H_c\\le K_{43}^{88}\\exp(90R_T)C^2$. Separately at $M\\ge1024$ the radical estimate with $\\mathscr A_0$ gives $H_F<4k_0$.","open_gap_tex":"Neither arithmetic premise is established. The general integral slice remains open.","constants_exact":[],"scope_counterexample":"The constant coefficient leaves Q_T=1 possible. At b=1 the distinguished upper endpoint fails absent a tiny-height exclusion.","next_target":"Establish the simultaneous support inequality.","proof_path":"attacks/wave-23/astra63_w23_triage_p2_p3.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"requires":["CLM-W23-P3-002"],"kills":[],"aliases":[],"supersedes":[],"errata_ref":"","gate_c_delta":"0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files","gate_d_delta":"0/6 anchors, 0/41 files"}
```

## Completion

The verifier digest covers the UTF-8 SHA-256 manifest above including its final LF. For the internal report seal only, replace the final 64 hex digits of its own report field by 64 zeros before hashing. The handback supplies the SHA-256 of the complete unchanged bytes.

```yaml
completion_record:
  proved: "[implication | unchecked | class] For any N at both conic entries the guarded two-base high-order excess exceeds 63u/(64N) plus half log(A0 C0). Reviewer bounds force h_c above (15/32) S log S there and above (3/4) S log S for the common-power guard. [equivalence | unchecked | class] Under the stated growth, small-value and predictor transfer inputs the unshifted and iterated signed saturation boundaries agree."
  open_assumptions: "The genuine signed main term and all-twist analytic input, the deep inside-prime excess and the unguarded N=45 integer slice remain open. No universal conclusion for Rows 02, 04, 10 or 18."
  hunches: "Use actual depth beyond a double hit in a modified residue construction. For the signed problem estimate the actual Euler-weighted far tail and the entire normalized remainder."
  refuted: "Formal sign recovery from proper inductions, far-frequency localization from unit masks and transform decay alone, existence of an annihilating deficit minimizer under both entries, and a cheap uniform rank drop from p^2 divisibility alone. No certified target or persistent-lab result is refuted."
  do_not_redo: "If only the top conductor is used, reject it against the 15 correction. If the normal must minimize the given score, use P3-010. If the grid assumes low rank from a shallow hit, apply P3-011."
  gate_c_delta: "0/6 anchors, 0/41 kernel files, 0/41 inclusive paper files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "MEDIUM — wider rigorous guarded exclusions and scoped counterexamples, with both unrestricted arithmetic problems open."
  audit_needed: "Blind distinct-lineage review of P3-003, 004, 007, 008, 010 and 011 first, then P2-004 and 008. Every new card is single-lineage."
  next_attack: "Test a depth-sensitive rank estimate on actual high-order primes charged by (C), preserving the cost of residue blocks."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_triage_p2_p3.md 22298cad8f0c4635e0c6530e3b29881cb1c7b0cff183520a68700cafb9b91f7e"
    verifier: "embedded replay manifest 9ace94d1c2e980d50d0119b1c17e8ef3b5496a1336f0ac5e84a6dc081d75f014"
    inbox: "P2 36bb01cd198be9c7e71ddd94503187dab9bb0f90cb1c6a7d394b1833bd034d51, P3 1081f15d4e73030f29f132d8792468ba79a7d6c0910fdec889b0110c240a5fb3"
```
