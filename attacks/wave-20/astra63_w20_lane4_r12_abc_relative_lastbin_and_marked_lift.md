# Lane 4 · R12 · Printed abc, the last scalar bin and marked integral lifts

**Gate C: 0/6. Research leverage HIGH.** For the universal rational assertion one can stop the test at index $n$ at an explicit power of the **next SI multiplier**, without invoking an external cutoff. This is a reindexing of the full conjunction. A separate result bounds how many failures can share the same three excess factors. For fields, a single explicit intrinsic-height ceiling suffices for all six tests. Full irreducible fibers transfer the printed slope with no change of index. The three universal assertions remain open.

**Policy and proof status.** The [standalone checker](../checks/astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift_check.py) binds the unchanged tar, four members and *import manifest* *(pinned Tier-1 external import)*. The following names are assumed under *Rule 9* *(private archive)* with the indicated dependencies. No upstream proof re-audit or Lean kernel replay. New proofs are tagged unchecked pending independent review.

* **E** [trusted_external_import | openai/math@0a7d702b | ABC.Effective.log_radical_bound, primrec_maximizers] from *EffectiveABC* *(pinned Tier-1 external import)*.
* **Q** [trusted_external_import | openai/math@0a7d702b | Vojta.Unbounded.sharp_higher_abc] from *SharpHigherABC* *(pinned Tier-1 external import)*.
* **V** [trusted_external_import | openai/math@0a7d702b | EffectiveVojta.Solvers.prescribed_correct, Vojta.Unbounded.relative_truncated_height_inequality] from *EffectiveVojta* *(pinned Tier-1 external import)* and *UnboundedVojta* *(pinned Tier-1 external import)*.
* **S** [trusted_external_import | openai/math@0a7d702b | Transcendence.schanuel] from *Schanuel* *(pinned Tier-1 external import)*. This is used only to terminate certain sign tests. The finite reductions themselves do not need it.

## 1. LOAD-BEARING PROVED

### 1.1 Exact inputs

[theorem | independent_audit | universal] Put $u=n+1$, $N=u+1$, $\alpha=N/u$, $T_0(x)=x$, $T_{i+1}(x)=2^{T_i(x)}$. Write $X_n=12n+90$, $K_n=T_3(X_n)$ and $\ell_n=\ln K_n=(\ln2)T_2(X_n)$. For positive primitive $a+b=c$ let $H=\ln c$, $D=\operatorname{rad}(abc)$ and $R=\ln D$. The [rational target](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L47) says $H\le\alpha R+\ell_n$ for all $n\ge0$.

For $x\ne0,1$ put $h=h(x)$, $d_F=[F:\mathbb Q]$, $\delta_F=\ln|\operatorname{disc}F|/d_F$, $\lambda_F=1+\ln d_F$. Let $R_F$ be the [literal radical](../../statements_only/statements_only/AbcInequalityFields.lean#L17-L21). It counts each finite prime where $x$ or $x-1$ has nonzero order once, poles included, with weight $\ln\mathrm N v/d_F$. The inner proof index is a subsingleton. Discriminants lie outside the finite-support sum. Put
\[
 E_{d,n}=2^{((d+3)!)^{160}N^2},\quad C_{d,n}=2^{E_{d,n}},\quad
 B_n=2^{8192N},\quad I_n=T_2(65536N),\quad J_n=2^{(4096u)^{864}}.
\]
The exact [Fields](../../statements_only/statements_only/AbcInequalityFields.lean#L45-L85) and [Relative](../../statements_only/statements_only/AbcInequalityRelative.lean#L25-L68) right sides for $h$ are

| Clause | Right side |
|---|---|
| F1, sharp all degrees | $\alpha(R_F+\delta_F)+T_3(((d_F+3)!)^{80(d_F+1)}N^{d_F+1})$ |
| F2, sharp fixed degree | $\alpha(R_F+\delta_F)+C_{d_F,n}$ |
| F3, bounded-degree namespace | $\alpha R_F+I_n(\delta_F+\lambda_F^{B_n})$ |
| R, $r=[F:k]$ | $\alpha(R_F+\delta_F)+C_{r,n}(\delta_k+\lambda_k^{E_{r,n}})$ |
| S2 | $(1+\alpha)(R_F+\delta_F)+J_n\lambda_F^{2^{60}}$ |
| S1 | $\alpha R_F+B_n\delta_F+I_n\lambda_F^{B_n}$ |

All ambient fields occur. Degree zero is vacuous. R with $k=\mathbb Q$ gives F2, F2 gives F1 and S1 gives F3. For every clause the constant term is at least $J_n$, since $864(12+n)<65536N<24^{160}N^2$. A uniform test may use a smaller sufficient right side, but these are the values used for equivalences.

### 1.2 Height first — a simultaneous cutoff that bypasses the external solver

[equivalence | unchecked | universal] If $h\le(1+1/u)D_0+L_n$ is to hold at every index, maximize the required lower bound $(1-1/N)(h-L_n)$ on $D_0$. The next index requires strictly more exactly when
\[
 h>U_n(L):=N^2 L_{n+1}-(N^2-1)L_n. \tag{1}
\]
This follows by multiplication by $N(N+1)$. For an increasing sequence of positive intercepts with increasing differences, $U_n=L_n+N^2(L_{n+1}-L_n)$ increases to infinity. Ties go to the earlier index. Even without convexity, a failure above $N^2 L_{n+1}$ propagates to $n+1$, and propagation stops if $L_n\to\infty$.

**Rational consequence.** Put $U_{-1}=-\infty$, $U_n=U_n(\ell)$. The universal SI statement is equivalent to the collection of finite tests
\[
 U_{n-1}<H\le U_n,\qquad c^u\le K_n^uD^N .
 \tag{2}
\]
The first part selects the triples to test. For $n=0$ there is no lower cut. The ceiling is exactly $cK_n^{N^2-1}\le K_{n+1}^{N^2}$. It uses integer powers only and $U_n<T_2(X_n+13)$. This last comparison follows from $N^2<2^{X_n}$ and $T_2(X_n+13)=T_2(X_n+12)^2$. Convexity is immediate from $T_2(X_n+12)=T_2(X_n)^{4096}$.

[implication | independent_audit | class] **E** [trusted_external_import] gives the [Batch D1 test](astra63_w20_intake6_batch_d_p1_tensors_and_effectiveness.md#L120-L127) at a *fixed isolated index*. Its nonempty maximizing list for $(1,u)$ permits testing any one maximizer by the integer comparison in (2). In contrast, (2) may discard that maximizer when it falls in another band. It preserves the conjunction over all indices because the selected index is at least as restrictive on that triple. No claim of a smaller bound on the location of every D1 maximizer is made.

**Field consequence.** For each intrinsic degree $b\ge1$ and index $n$ it suffices to test the following **single common ceiling**:
\[
 h(x)\le W_{b,n}=N^2 C_{b,n+1},\qquad L=\mathbb Q(x),\quad [L:\mathbb Q]=b. \tag{3}
\]
Test F2, S1, S2 on $L$ and R over the subfields of $L$. At fixed relative degree $r$ only a subfield of minimum absolute discriminant is needed, since $d_k=b/r$ is fixed. For Fields alone keep F2 and F3, for Relative alone use R, S1, S2. A proof of every retained test is necessary and sufficient for the corresponding universal statement.

Here and below use [R11 §§1.6–1.7](astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_and_tower3.md#L126-L185) at fixed $n$. For clarity the descent used in (3) is as follows.

1. $h$ is invariant and $R+\delta$ increases in overfields. At $w\mid v$ of indices $e,f$ and different exponent $d_w$, a contact indicator $i=0,1$ gives numerator increment $f(d_w-e+1+(1-i)(e-1))\ln\mathrm N v\ge0$. Also $\delta$ increases. This handles both unequal discriminant slopes.
2. For arbitrary $k\subset F$, take the orbit of the set of roots of the minimal polynomial of $x$ over $k$ among the rational conjugates in a common normal closure. The stabilizer is transitive on the roots. Its fixed field $K$ is generated by the coefficients and lies in $k$. Group vertices with identical incidence into blocks of common size $c$. The field $B$ of the block of $x$ lies in $L$ with $[L:B]=c$. Each edge has $z=[k(x):k]/c$ blocks. Flag counting gives $d_B\le z d_K$.
3. Distinct blocks $v,w$ have different incidence. In the orbit of $w$ under the stabilizer of $v$, of size $q$, each edge through $v$ contains the same number $l\le\min(q-1,z-1)$ of orbit members by flag transitivity. Therefore at least $1/z$ of those edges omit $w$. Taking $w=gv$, normalized moved block count is at most $z$ times normalized moved edge count. Averaging over each lower ramification group gives the same inequality for normalized codimensions of invariants. The permutation conductor-discriminant formula, with weights $|G_i|/|G_0|$ including $i>0$, yields $\delta_B\le z\delta_K$.
4. Apply R on $L/B$ then ascend. If $c=r$, $z=1$ and $B=K\subseteq k$. If $c<r$, $\lambda_B\le z\lambda_k$ and $(2z)^{E_{c,n}}\le 2^{E_{r,n}}$ by the factorial step. Thus the printed base budget absorbs the transfer. No field-intersection or tameness hypothesis occurs.

We next justify (3) in order, without assuming any of the six conclusions.

* First establish F2 globally from the bounded tests by (1) with $L_n=C_{b,n}$. This also works when starting from bounded R with rational base.
* If S2 fails, comparison with F2 forces $R_L+\delta_L<C_{b,n}$, whence $h<3C_{b,n}<W_{b,n}$.
* A failure of S1 or F3 forces $\delta_L<C_{b,n}$ by subtracting F2, since $B_n-\alpha>1$ and $I_n-\alpha>1$. Move the discriminant term into $L_n$. At that point $L_{n+1}\le 2 C_{b,n}^2<C_{b,n+1}$. Indeed $I_{n+1},B_{n+1},\lambda_L^{B_{n+1}}\le C_{b,n}$, using $\log_2\lambda_L\le b$ and $65536(N+1)+b+1<((b+3)!)^{160}N^2$. If above (3), (1) propagates the failure, so eventually one appears below (3).
* For R only $r<b$ remains. A failure forces $\delta_k<C_{b,n}$ by F2. Again $L_{n+1}\le2C_{b,n}^2$ since $C_{r,n+1}\le C_{b,n}$ and $bE_{r,n+1}\le E_{b,n}$ by $(b+3)^{160}>9(b+1)$. The same propagation works. In each propagation the field and point stay fixed, and the intercept diverges.

For a concrete finite enumeration take primitive irreducible integer polynomials of degree $b$ with coefficient norm at most $2^{b(1+2W_{b,n})}$, by the elementary Mahler measure inequality. One may test the entire larger list, avoiding any boundary decision at (3). Each point field has finitely many subfields computable from its normal closure.

[implication | unchecked | class] **S** [trusted_external_import] makes every such field test decidable by interval refinement. The right side minus $h$ is a polynomial over $\mathbb Q$ in logs of positive algebraic numbers, with positive constant term. Passage to a rational basis of the logs preserves that term. Schanuel gives algebraic independence of the basis since its exponentials are algebraic, so equality cannot occur. This sign argument is the only import needed for this version of the field decision procedure. The coefficient ceiling and the list of subfields need no Vojta cut or Schanuel.

### 1.3 A new class with no change of slope — full fibers

[theorem | unchecked | class] Let $f=[F:G]$ be a rational map of degree $m\ge2$ over a number field $k$, represented by integral homogeneous forms with no common projective zero. Suppose it permutes $0,1,\infty$. Outside a finite set $S_0$ assume the three marked evaluations are primitive locally. Let $y=f(x)\in k\setminus\{0,1\}$ be finite and $[L:k]=m$ for $L=k(x)$. Write $A_f$ for the absolute affine logarithmic height of the concatenated coefficient list. Then
\[
 m h(x)\le h(y)+A_f+\ln(2\sqrt{m+1}),\qquad
 R_k(y)\le m R_L(x)+s_0,\quad
 s_0=d_k^{-1}\sum_{v\in S_0}\ln\mathrm N v .\tag{4}
\]
The map may have arbitrary other branch values.

Indeed $F-yG$ is the binary form of the entire orbit, up to a scalar, since the fiber degree is exhausted. Its coefficient height is at most $h(y)+A_f+\ln2$. At finite places the Gauss norm is multiplicative. At archimedean places the Mahler measure is bounded by the Euclidean coefficient norm by Jensen and Parseval. Summing gives the first assertion. For the second, use local primitive coordinates for $y$. Outside $S_0$ the fiber polynomial is primitive because at least one marked source maps to a different reduction from $y$. If $y$ meets a mark, its corresponding source mark is a root of the reduced fiber. Over a local splitting field normalize every linear factor separately. Gauss multiplicativity shows that some conjugate reduces to that mark, giving at least one place of $L$ with weight at least $\ln\mathrm N v/d_L$. This uses no separability of the reduction. For example the partial fiber $2^3=8$ misses 7 at the point 2. The full-degree hypothesis prevents that failure.

Consequently transfer from $h(y)\le\alpha(R_k(y)+\delta_k)+C'$ costs at most
\[
 h(x)\le \alpha(R_L+\delta_L)+(C'+M_f)/m,\qquad
 M_f=A_f+\ln(2\sqrt{m+1})+3s_0.
 \tag{5}
\]
Here $\delta_k/m\le\delta_L$ and $3$ covers both printed radical slopes. More generally all six right sides transfer from the corresponding smaller field if the intercept has slack $M_f/m$. For R over a fixed base $k_0\subseteq k$, compare relative degrees $[k:k_0]$ and $m[k:k_0]$. For S1 and F3 the same coefficient of $\delta$ works by monotonicity. All intercepts are nondecreasing on this tower. In particular if $M_f\le(m-1)J_0$, a minimum-degree failure of any one clause cannot arise through this full-fiber step, even with the index held fixed.

[implication | unchecked | class] **E** [trusted_external_import]. Over $k=\mathbb Q$ put
\[
 j=\max(128001,64000N),\qquad
 \mathcal U_j=2^{2^{3\cdot2^{50j}}}.
\]
Sort the three absolute coordinates of $y$, written as $a/b$, namely $|a|,b,|a-b|$ with $b>0$ and $\gcd(a,b)=1$. The sorted triple has the same radical and log maximum at least $h(y)$. Use $\eta=1/N$ when $N\ge3$ and $64000/128001<1/2$ otherwise. Then $C'=\mathcal U_j$ suffices in (5). This gives the following exact printed regions.

* **F1 for every index** provided $M_f\le(m-1)J_0$. Indeed $\mathcal U_j<T_3(50j+2)$ and even $24^{160}N^2>50j+4$. For F2 it suffices that $((m+3)!)^{160}N^2\ge3\cdot2^{50j}$. In particular $m\ge64000N$ works, since $(m+3)!\ge2^{m+2}$.
* **All six tests at index $n$** for every presentation if $\mathcal U_j+M_f\le m J_n$. Here (5) gives the sufficient common right side $\alpha(R_L+\delta_L)+J_n$, which ascends directly. For S2 alone one may always take $j=128001$ at slope 2.
* **If the printed rational assertion holds**, all six hold at every index on these fibers under the same $M_f\le(m-1)J_0$. For F1, F2, F3, S1 and R use $C'=\ell_n\le I_n$ and absorb with the minimum of their intercepts, $I_n$. For S2 use the rational case $n=0$ at slope 2 and $\ell_0<J_0$. This implication assumes the SI multiplier itself.

[theorem | unchecked | class] There are genuine new non-power examples. Take
\[
 f(X)=X^3+2X^2-2X,\qquad y=14(2i+1),\quad i\ge0.
\]
The polynomial $f-y$ is Eisenstein at 2. The marks are fixed with primitive marked evaluations. Its discriminant $48+104y-27y^2$ is negative and $6\bmod7$, while $-3$ is $4\bmod7$. Use the real root. Its nonnormal cubic field cannot contain a nonrational element with a rational positive power. Indeed the cube divided by the norm would be a real root of unity, giving a pure cubic generator and discriminant squareclass $-3$. Also the anharmonic invariant $q(x)=(x^2-x+1)^3/(x^2(x-1)^2)$ is nonrational. Otherwise all conjugates would belong to the six rational transforms of $x$, making the field normal. This excludes both R11 power tests, including scalar multiples of $q$. The heights are unbounded and **E** [trusted_external_import] gives F1 for all these points by (4)–(5).

### 1.4 Testing the quadratic torsion-ratio hunch exactly

[theorem | unchecked | class] Let $p$ be any odd prime, $d=p-1$, $\zeta$ primitive of order $p$, $L=\mathbb Q(\zeta)$, $k=\mathbb Q(s)$, $s=\zeta+\zeta^{-1}$. Put $x=(A/B)\zeta$ with positive coprime $A>B$, $H=\ln A$, $y=\mathrm N_{L/k}(1-x)$. The conjugate ratio has order $p$, while $[L:k]=2$. Define
\[
 \Phi=\frac{A^p-B^p}{A-B},\quad
 \Psi=\mathrm N_{k/\mathbb Q}(A-Bs),\quad
 P=\ln\operatorname{rad}(AB),\quad w=\ln\gcd(p,AB),\quad
 T=\ln\operatorname{rad}\Phi,\quad T'=\ln\operatorname{rad}|\Psi|.
\]
Then
\[
\begin{aligned}
 h(x)&=H,\quad 2H\le h(y)\le2H+2\ln2,\\
 R_L(x)&=P-(1-1/d)w+T/d,\quad &&\delta_L=(1-1/d)\ln p,\\
 R_k(y)&=P-(1-2/d)w+2(T+T')/d,\quad&&\delta_k=(1-2/d)\ln p.
\end{aligned}\tag{6}
\]
Indeed $y=(A^2-ABs+B^2)/B^2$ and $1-y=A(Bs-A)/B^2$. The norm of the first numerator is $\Phi\ge A^d$. This gives the height lower bound by the product formula since the denominator ideal is exactly $(B^2)$. Triangle bounds give the upper bound. The discriminants follow from the cyclotomic discriminant formula or total tame ramification of degrees $d,d/2$ at $p$.

Each prime dividing $\Phi$ determines a unique prime of degree one in $L$ meeting $B-A\zeta$, hence also a unique prime in $k$ meeting the norm numerator. One can see uniqueness in $k$ by reduction $s=(A^2+B^2)/(AB)$, using $\mathcal O_k=\mathbb Z[s]$. The same argument with $s=A/B$ applies to $\Psi$. The trace $s$ is a unit since $1+\zeta^2$ has norm 1. The ideals from the two evaluations cannot meet at one prime, as substitution leaves $B^2$. They can lie over the **same rational prime**. When $(p,A,B)=(5,3,1)$, $\Phi=121$ and $\Psi=11$ give two distinct primes of $k$ over 11. The corrections in $w$ come from the unique prime above $p$ when it divides $AB$. When $p\mid A-B$, it contributes once to $\Phi$, and $\gcd(A-B,\Phi)=\gcd(A-B,p)$. These cases account for all primes.

The extra $T'$ is genuine, with $2T'/d\le H+\ln3$ by the conjugate bound. In fact
\[
 R_k(y)+\delta_k=2(R_L+\delta_L)-(P-w+\ln p)+2T'/d.
\]
Thus a direct sharp-slope estimate on the norm with only this elementary estimate for $T'$ would leave a coefficient tending to 2 on $R_L+\delta_L$ after rearranging. This diagnoses a loss of the proposed norm shortcut. It is not a lower bound on the true size of $T'$ in general.

[implication | unchecked | class] **Q** [trusted_external_import] removes this extra support at the cost of the unspecified base term. Use four coordinates $(1,-s t,t^2,-y)$ over $k$ with $t=A/B$. Their radical is exactly $2R_L-(P-w)$, by (6) with the $A-Bs$ marks omitted. The height is at least $2H$. The exceptional polynomial $P_0$ evaluated on $(1,-s t,t^2)$ is not identically zero as a two-variable polynomial, since the two affine coordinates form a dominant map and $P_0$ is homogeneous. For all but finitely many $s$, a root in $t$ has bounded height uniformly by $h(s)\le\ln2$ and the polynomial root bound. The finitely many identically exceptional traces come from finitely many orders $p$. For those fixed $p$, **E** [trusted_external_import] or Vojta on a fixed divisor gives the needed free constant. Explicitly, the fixed divisor on the rational $t$ line consists of $0,\infty$ and all primitive $p$th roots, with degree $d+2$. **V** [trusted_external_import] gives $(d-\epsilon)H\le P+T+O(1)$ after including the finite cut in the constant. Since $P+T\le d(R_L-(P-w)/2)$ for $d\ge2$ (the difference is $(d/2-1)(P-w)$), the same slope follows. In the nonexceptional case use Q with ratio degree 1 over $k$ and zero charge. For each $v>0$ one obtains
\[
 H\le\alpha\left(R_L-\frac{P-w}{2}\right)+C(n,v)d_k^v(1+\delta_k).
 \tag{7}
\]
No explicit uniform $C(n,v)$ is claimed.

[implication | unchecked | class] **E** [trusted_external_import] gives a different, explicit route. With $j_p=64000N+\lceil64000N/d\rceil$ take $\eta=d/(pN)<1/2$ on $(A^p-B^p,B^p,A^p)$. Its radical logarithm is $P+\ln\operatorname{rad}(A-B)+T-\ln\gcd(p,A-B)$. Above threshold, use $\ln\operatorname{rad}(A-B)\le H$ to get
\[
 (1-1/N)H\le R_L+\delta_L
 -\frac{d-1}{d}(P-w+\ln p)-\frac{\ln\gcd(p,A-B)}d.
 \tag{8}
\]
Below threshold $H<\mathcal U_{j_p}/p$. Thus all six clauses hold for every presentation when $pJ_n\ge\mathcal U_{j_p}$. For fixed $n$ the uncovered primes are bounded explicitly, since $j_p=64000N+1$ once $p-1\ge64000N$. F2 alone needs only $pC_{d,n}\ge\mathcal U_{j_p}$, in particular it holds for $d\ge64000N$ by the same factorial bound as in §1.3. F1 holds throughout by R11. For S2 alone $\eta=1/3$ works uniformly at slope 2, since $(2p/3-1)/d\ge1/2$. If SI rational abc holds, use instead $N'=\lceil pN/d\rceil\le2N$ and the corresponding rational intercept divided by $d$, at most $\ell_{N'-2}/d<I_n$. For S2 use $N'=3$ giving $\ell_1/d<J_0$. This proves the printed rational-to-six implication on the entire family. The bounds in (8) depend on the rational scalar input $A/B$.

Also, for this quadratic extension $\delta_L-\delta_k=\ln p/d\le1$. Hence **S1 on $L$ implies R on $L/k$** by direct absorption. Indeed $\lambda_L\le2\lambda_k$, $B_n-\alpha<B_n$ and $2B_n+I_n2^{B_n}<C_{2,n}$, $B_n<E_{2,n}$. This last implication does not need $A/B$ rational.

### 1.5 The surviving rational bin and its sharp scalar ceiling

[theorem | unchecked | class] Let $\beta=1-R/H$. For a failure $\beta>1/N$. For $n\ge1$, put $M=64000N$. In the last bin of **E** [trusted_external_import], defined by $\lceil64000/\beta\rceil=M$, one has
\[
 1/N<\beta<64000/(M-1),\qquad
 0<H-\alpha R< H/((M-1)u).
\]
Consequently the part of this bin to test in the universal archive search satisfies
\[
 \boxed{(M-1)u\ell_n<H\le U_n,\qquad
 u(64000u-1)\ell_n<R\le uN(\ell_{n+1}-\ell_n).} \tag{9}
\]
The lower bound on $R$ uses the strict upper endpoint for $\beta$. The upper bound uses $R<(H-\ell_n)/\alpha$ at $H=U_n$. The previous height breakpoint is smaller than the displayed lower bound. The two bounds on $R$ place the point in the same index as the R11 radical minimizer. In fact for that minimizer one subtracts successive right sides to obtain $u(u-1)(\ell_n-\ell_{n-1})<R\le uN(\ell_{n+1}-\ell_n)$. For **that isolated radical-index band**, before the height reindexing, the sharp height supremum in the last bin is $uN(\ell_{n+1}-\ell_n)/(1-64000/(M-1))$. The tighter $U_n$ is sufficient for the conjunction by (1).

On the height band the exact real scalar supremum of the excess $H-\alpha R$ is $U_n/((M-1)u)$. Take $H=U_n$ and let $\beta$ approach the upper endpoint from below. The resulting pairs satisfy the radical-index bounds and every scalar threshold in E, because $U_n<T_2(X_n+13)<\mathcal U_M$. This supremum still exceeds $\ell_n$. For $n=0$ the last threshold is $\mathcal U_{128001}$ at $\beta>1/2$. The universal height assignment cuts it to $H\le4\ell_1-3\ell_0$. The scalar supremum is then $4\ell_1-3\ell_0$ as $\beta\to1$. This treatment also covers the strict tolerance endpoint at $1/2$.

### 1.6 What the three largest prime powers force

[theorem | unchecked | class] Take the **three largest exact prime powers** of $abc$, ordered by $p^{v_p}$, not by $p$. Keep their prime labels, leg assignments and the three cofactors. The following gives two finite exclusions. Either works independently of the imported threshold.

**First exclusion, multiplicative orders.** If the primes $p,q,r$ occur on three different legs, write
\[
 A p^i+Bq^j=C r^k
\]
after labeling the sum and fixing the cofactors. In an exponent box $i\in[I,I+U]$, $j\in[J,J+V]$, $k\in[K,K+W]$, define
\[
 d_p=\operatorname{lcm}(\operatorname{ord}_{p^I}q,\operatorname{ord}_{p^I}r)
\]
and cyclically. If $d_p>VW,\ d_q>UW,\ d_r>UV$, there are **at most two solutions in the box**. At $p^I$ the projected points obey $q^j\equiv (C/B)r^k$. Subtract exponents by taking quotients. For three points the determinant of their two difference vectors kills both bases, so is a multiple of $d_p$. The absolute determinant is at most $VW$ by the triangle area bound in a rectangle. The strict inequality forces collinearity. The other two projections give the same conclusion, including the fixed minus sign at the sum modulus which cancels on taking quotients. The checker also tests the weaker sufficient maximum-of-orders rule.

All projected minors zero means collinearity in three dimensions. On a line of integer points use a primitive integer direction. After division by one exponential, the equation is a sum of two positive exponentials equal to one, strictly convex unless both rates vanish. Equal rates before division would require equal powers of different primes, hence all direction entries zero. Thus there are at most two roots. The strict period test cannot be weakened to equality in the projection argument. Modulo 4, $3^j=5^k$ admits $(0,0),(2,0),(0,1)$ in a rectangle of area 2 and period 2.

There is a useful stronger homogeneous case. When $A=B=C=1$, if the periods at the two summand primes exceed respectively $(J+V)(K+W)$ and $(I+U)(K+W)$, each projected pair is proportional **through zero**. The congruence has coefficient one, so differences from the origin are allowed. Hence any two positive triples of exponents are proportional. Along this ray the two positive ratios to the sum are each strictly below one at a solution, so their powered sum is strictly decreasing. There is at most one solution.

If two top primes are on one leg, the third on a second leg, the third exponent is fixed whenever its period at either repeated-leg prime power exceeds its interval width. The other exponents follow by unique factorization since the remaining leg is fixed. Three on one leg give uniqueness immediately. Fewer than three supporting primes yield a unit leg and at most two varying powers. The same one-period argument applies when they are on different legs. A small period calls for subdivision or the next test, and is not an exclusion.

**Second exclusion, signed residue and continued fraction.** Keep products $A\mid a,B\mid b,C\mid c$ of marked powers, not necessarily the same $A,B,C$ as above. Write $a=Ax,b=By,c=Cz$. If $ABC>2ab$ then $C>2xy$ and
\[
 s=-AB^{-1}\bmod C,\quad 0<s<C,\qquad
 t=(s x-y)/C\in\mathbb Z,\qquad
 0<\frac{s}{C}-\frac{t}{x}=\frac{y}{Cx}<\frac1{2x^2}.
\]
Here $t\ge0$ since $y<C$, and $\gcd(t,x)=1$ since $\gcd(x,y)=1$. Legendre's criterion gives a **lower convergent** of the canonical regular continued fraction of $s/C$. For its next digit $l$,
\[
 l\le \frac{C}{xy}<l+2. \tag{10}
\]
Indeed the inverse normalized error equals the next complete quotient plus the previous-to-current denominator ratio. For a lower convergent the initial denominator-one case obeys the same inequalities. Conversely run the Euclidean algorithm once, recover $y=s x-C t$, then $z=(Ax+By)/C$, and check positivity, coprimality and exact valuations. The factor two is sharp for that canonical-convergent guarantee. For $C=2j+1,A=C-2,B=1,x=j+1,y=1,z=j$, $j\ge2$, the lower rational $1/(j+1)$ is absent from $[0;j,2]$ while $C/(xy)\to2$.

Use (10) on the three largest powers if their product exceeds $2ab$. If necessary append more powers. Regardless of this prefix test, **every SI failure** has a canonical choice
\[
 A=a/\operatorname{rad}(a),\quad B=b/\operatorname{rad}(b),\quad C=c/\operatorname{rad}(c),\quad
 Q=\frac{C}{xy}=\frac cD>K_nD^{1/u}.
 \tag{11}
\]
These are the three excess factors, including the unit value for a squarefree leg. Thus a next digit must exceed $K_nD^{1/u}-2$. In particular $l+2\le K_n\operatorname{rad}(ABC)^{1/u}$ kills a candidate before reconstructing all valuations. All comparisons can be done by integer powers. One can weaken arbitrary parts of the excess profile by a product $w$ of deleted factors. The new ratio is exactly $Q/w$, so the convergent remains compulsory whenever $2w\le K_n D^{1/u}$. A large digit alone is never sufficient.

### 1.7 Multiplicity bound per valuation profile

[theorem | unchecked | class] For a **fixed ordered** excess profile $(A,B,C)$ and a fixed $n$, there are fewer than
\[
 \frac{\ln2}{\ln(1+1/N)}
 \tag{12}
\]
failing primitive triples with $a\le b$. In particular at most one for $n=0$, at most two for $n=1$, and at most three for $n=2,3$.

Order a finite collection of $m$ failures by increasing $x_i$. Ties are impossible since $0<y_i<C$ is fixed by the residue. Since $y_i<C/(2x_i)$, if $x_j>x_i$ then $x_i y_j<C/2$. The nonzero determinant $x_j y_i-x_i y_j$ is a multiple of $C$, hence positive and at least $C$. It is nonzero by coprimality. Thus $x_j>Q_i x_i$ and $y_i>Q_j y_j$. Iteration gives $x_i\ge\prod_{j<i}Q_j$ and $y_i\ge\prod_{j>i}Q_j$. Since $b\le c\le2b$, also $z_i\ge\frac12\prod_{j>i}Q_j$ by comparing to the final triple.

Put $l_i=\ln Q_i$, $s_i=\sum_{j\le i}l_j$, $T=s_m$. From (11) and $D_i=x_i y_i z_i$,
\[
 u l_i>u\ell_n-\ln2+\sum_{j<i}l_j+2\sum_{j>i}l_j,\qquad
 (u+2)s_i>(u+1)s_{i-1}+2T+u\ell_n-\ln2 .
\]
Iterate with $\rho=N/(N+1)$ to obtain $T>(2T+u\ell_n-\ln2)(1-\rho^m)$. Thus $\rho^m>1/2$, proving (12). This controls multiplicity even without specifying which bin. It does not count the profiles.

### 1.8 A barrier to scalar and separated unit bounds, even with the marked powers

[counterexample | unchecked | class] There are explicit integer **non-solutions** for every $n$ which obey the sizes, support bounds and all radical thresholds of the last bin, even after the following strengthening. In [Győry, Theorem 2 (2.6)](https://arxiv.org/abs/1901.11289), move any subset of the full prime powers of $abc$ into the coefficients of the unit equation, using the remaining individual primes as generators of positive rank. None of those numerical upper bounds excludes the data. The residue test at the sum does exclude them. This separates valuation-size information from the exact additive law.

Write $M=64000N$ also for $n=0$. Take $m_0=8u(M-1)T_2(X_n)$ and let $m=m_0$ or $m_0+1$ so the largest power $b=3^v< c=2^m$ exceeds $c/2$. If initially $2^m/3^v\ge2$, increment both exponents once. With $H=m\ln2$ put
\[
 \gamma=\begin{cases}3/4&n=0,\\1/N+1/(2N(M-1))&n\ge1,\end{cases}
 \qquad w=\lfloor\gamma H/\ln5\rfloor .
\]
By Bertrand choose a prime $q$ strictly between $c/(2\cdot5^w)$ and $c/5^w$ (apply it to the floor of the lower endpoint). Take $a=5^w q$. Each summand lies strictly between $c/2$ and $c$, all legs are pairwise coprime, and $q>5$. The top three powers are $2^m,3^v$ and the larger of $q,5^w$. Their product exceeds $2ab$ since the smaller factor of $a$ is at most $\sqrt c$. We may sort the summands after the construction.

Here $D=30q$, $0<\gamma-\beta<\ln150/H$. For $n\ge1$ this error is smaller than $1/(4N(M-1))$. Hence $H-\alpha R>H/(4u(M-1))>\ell_n$. For $n=0$, $\beta$ is within $\ln150/H$ of $3/4$, also giving a failure of the scalar inequality. In both cases $H$ falls strictly between the adjacent breakpoints of (2) by $8u(M-1)+4<2^{X_n}$. The radical minimizer is also $n$ by (9) or its upper crossing at zero. Every threshold in **E** [trusted_external_import] is respected as a scalar condition. Nevertheless $(a+b)\bmod(c/2)\ne0$. The only candidate multiple is $3c/2$, impossible modulo 3 because $3\nmid a$. In particular the top-three test with the full sum power rejects the proposed $x,y$.

For the separate unit bounds let $S$ be any nonempty subset of the four generators $2,3,5,q$. In the normalized equation, the two variable fractions consist of the chosen pieces of $a/c,b/c$ and have heights at most $H$. Let $H_0$ be the maximum of 1 and the coefficient heights. If $q\notin S$, $H_0\ge\ln q$. Otherwise $\theta=\prod_{l\in S}\ln l\ge(\ln2)\ln q$. In both cases $\theta H_0\ge(\ln2)\ln q>(\ln2)H/5$. The upper bound in (2.6) is
\[
 16c_6(|S|+1)\frac{P'_S}{\ln^*P'_S}\theta H_0
 \max(\ln(c_6(|S|+1)P'_S),\ln^*\theta),
\]
with $c_6=2(|S|+1)\ln^*|S|(16e)^{3|S|+5}$, $\ln^*z=\max(1,\ln z)$ and $P'_S$ the third largest selected prime or 1. It exceeds $H$ even before the last maximum. This covers all 15 splits. No use is made of an unsigned or sign-ambiguous local logarithm estimate. This construction refutes sufficiency of these **necessary tests alone**. It supplies no counterexample to an abc or unit theorem.

### 1.9 Independent audit and sharpening of the marked integral lift

[theorem | independent_audit | universal] The *intake at c20a370* *(private archive)*, *paper p. 3* *(private archive)* and *lift routine* *(private archive)* have matching endpoint conventions. For $1\le a<b$, $\gcd(a,b)=1$, $k\ge2$, let $L_k$ be the least integer sup norm of a vector taking $(a,b)^{\otimes k}$ to 1. Put $D_k=\max(|a^{-k}|_b,|b^{-k}|_a)$ with least absolute residues, modulus one giving zero. The stated bound holds. In fact

[theorem | unchecked | universal]
\[
 \boxed{D_k\le L_k\le\max\left(D_k,
       \left\lceil\frac{\lfloor(a+b)/2\rfloor}{k}\right\rceil\right).} \tag{13}
\]

For $j$ letters $b$ group the $\binom{k}{j}$ coefficients into an integer sum $c_j$. Every integer with $|c_j|\le L\binom{k}{j}$ is attained, by distributing the quotient and remainder of its absolute value and restoring the sign. The equation is $\sum c_j a^{k-j}b^j=1$. Reduction modulo $b$ and $a$ fixes the two endpoint classes. Choose centered representatives $u,v$. Either sign at a tie is legitimate. After division by $ab$ the interior weights have gcd one (the sole weight at $k=2$ is one), so there is an integral interior solution for these endpoints.

The paper's real solution supported at $k-1$ has magnitude at most $a/2+b/2+1/(a b^{k-1})\le b+1/2$. The $k-2$ adjacent relations $b e_j-a e_{j+1}$ are independent and span the interior real kernel. Express the difference from the integral solution in this basis and round its coordinates. Subtracting the integral combination costs at most $(a+b)/2$ at any coefficient, proving the stated $2b$ bound. No assumption about the integral index is needed for this step.

For (13), start instead with the real pair
\[
 c_1^*=-au/b,\qquad c_{k-1}^*=-bv/a+1/(a b^{k-1}).
\]
If $k=2$ add the two entries. For $k\ge3$ the rounding errors at the two ends are at most $b/2$ and $a/2$ respectively, and at all interior coordinates at most $(a+b)/2$. Thus always $|c_j|\le (a+b)/2+1/(a b^{k-1})$. Integrality gives the floor in (13) unless $a=1,b=2,k=2$, where $L_k=D_k=1$ by the all-first word. In fact $a=1$ gives 1 for every $b,k$. This also handles centered residue ties. Since the least interior multiplicity is $k$, (13) follows.

**Sharp constant.** Replacing $2b$ by $b$ in the original shape is asymptotically optimal. For positive even $h\ge2$ put $d=h^2+1$, $a=-h+d(d-h-1)/2$, $b=a+d$, $t=(ab+1)/d^2$. Expansion gives $d^2\mid ab+1$, and $2t<a$ since $2b=d^2-d(h-1)-2h$ and $a\ge3$. Thus $\gcd(a,b)=1$ and $[t,-2t-1,t]$ evaluates to 1 at $k=2$. Both endpoints are uniquely centered. At norm $t$ they are forced, yet the middle requires $2t+1$ on two words. Hence $D_2=t,L_2=t+1$ and $2(L_2-1)/b\to1$. No coefficient strictly below one works uniformly in $\lceil cb/k\rceil$ in place of the paper's second term.

**Endpoint insufficiency even with small $D_k$.** At $(3,8,2)$ the compressed vector $[1,-3,1]$ gives $L=2>D=1$. More strongly $a=2,b=2^k+1$ gives $D_k=1$ and
\[
 L_k\ge(b^k-1)/((b+2)^k-b^k)\sim b/(2k)
\]
by isolating the last coefficient, which is odd. The ratio to the endpoint lower bound is unbounded.

### 1.10 Exact minimization and the moving witness

[theorem | unchecked | universal] A feasibility test uses $O(k)$ integer interval updates for any proposed $L$. Start from a particular compressed solution $C_j$, for example from $(a u+b v)^k=1$. Every integral solution has
\[
 c_j=C_j+b t_j-a t_{j-1},\qquad t_{-1}=t_k=0,\quad t_j\in\mathbb Z.
\]
For saturation, reduce the homogeneous difference modulo $b$, eliminate the first coordinate by $b e_0-a e_1$, divide the remaining equation by $b$ and continue. The divisibility uses $\gcd(a,b)=1$ at every step.

With $w_j=L\binom{k}{j}$, peel equal-width outer pairs as long as $2w_j+1<a$. From a fixed neighbor each admissible interval has at most one integer, since both step sizes are at least $a$. At an overlap check consistency, also for one middle index. On the remaining block, if the reachable $t_{j-1}$ form $[l,r]\cap\mathbb Z$, their intervals of possible $b t_j$ have no integer holes since $2w_j+1\ge a$. Thus the exact next interval is
\[
 [\,\lceil(a l-C_j-w_j)/b\rceil,\ \lfloor(a r-C_j+w_j)/b\rfloor\,].
\]
Intersect with the forced right boundary, then back-substitute. Empty intervals reject. Binary search up to (13) finds $L_k$ in $O(k\log b)$ integer updates, apart from constructing coefficients. This counts arithmetic operations, with potentially large operands. The [implementation](../checks/astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift_check.py#L92-L267) checks the final vector and infeasibility one unit below.

[theorem | independent_audit | class] With $m=10^k$, $a=3m+1,b=4m+3$, the comparison row $(1,5m+3)$ has lift 1. Both rows are primitive since $3b-4a=5$ and $5\nmid a$, are congruent modulo $m$, and have squared norm $1+(5m+3)^2$. They are equivalent under separate local integral basis changes and a real orthogonal change, which extend to each tensor power. This does not preserve a common marked integral coordinate system.

The inverse classes are represented by
\[
 u=(b-4(-8)^k)/3,\qquad v=-3\cdot6^k.
\]
Indeed $b-4(-8)^k$ is divisible by 3, $a\equiv-5/4\bmod b$, $b\equiv5/3\bmod a$, and $3(-4)^k+4(-8)^k5^k=(-4)^k b$, $3^k+3\cdot30^k=3^k a$. The denominators used here are units in the corresponding residue rings. For $k\ge8$ one has $|v|<b/4<u<b/2$ and $2b/k\le b/4$ directly from $(4/5)^8<1/4$, proving the paper's exact minimum by rounding up against an integer. Hence $L_k^{1/k}\to10$. With either fixed row the bound (13) is uniformly bounded in $k$ and the limit is 1.

[theorem | unchecked | class] The equality $L_k=u$ **extends to $k\ge4$**. For $k\ge5$,
$(1-(4/5)^5)/3<u/b<(1+(4/5)^5)/3$, so $1/5<u/b<1/2$, and $|v|/a<(3/5)^5$. Equation (13) applies. At the smaller indices explicit compressed vectors attain the lower bound:

| $k$ | $D_k=L_k$ | Vector |
|---:|---:|---|
| 2 | 108 | $(49,108,-108)$ |
| 3 | 1986 | $(-1986,-3378,4513,-648)$ |
| 4 | 7873 | $(7873,-26899,3649,14256,-3888)$ |

The uncentered formula gives 49 and 2017 at 2 and 3 respectively. The source routine constructs $k-1$ balanced digits, then solves the final two-term equation with the prescribed endpoint. Its exact vector tests are valid for its entire finite range. The general proof does not require that routine to attain the minimum on arbitrary rows.

### 1.11 How much of the marked lift reaches an archive statement?

[counterexample | unchecked | class] For $C\ge3$ the rows $(1,C)$ and $(C-1,C)$ have $D_k=L_k=1$ for every $k$, using $(C-(C-1))^k=1$. Yet with $B=1$ in §1.6 their signed residues are respectively $C-1$ and 1. In the first case $x+y\equiv0\bmod C$ implies $xy\ge C-1$ for positive integers. In the second $x=y=1$ gives $C/(xy)=C$. Even the entire sequence of absolute endpoint barriers and lift minima cannot recover the oriented test. The **signed** residue does help, by (10). The examples compare that test only, without imposing the subsequent exact factor checks.

For [EffectiveSubspace](../../statements_only/statements_only/EffectiveSubspace.lean#L20-L68) the list height is affine with a leading 1. Over $\mathbb Q$ a listed integral tensor row has form height $k\ln b$. A minimizing integral lift is primitive since it evaluates to 1 and has projective log height $\ln L_k\le\ln b$. It never meets the strict large-height hypothesis, even with empty finite support. Thus the marked bound is useful for rejecting lossless reconstruction claims but does not reduce `singleBound` or give a qualifying counterexample. Nor does an endpoint size alone bound rational abc quality.

### 1.12 Exact replay register

[theorem | unchecked | finite_test] The [resumable checker](../checks/astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift_check.py) ran on the designated worker with `--selftest --si-root SI --imports IMPORTS --intake-root INTAKE --gp --checkpoint receipts`, then the same invocation with `--resume`, Python with assertions enabled. INTAKE denotes the repository-shaped copy of the five pinned files. IMPORTS is the staged read-only manifest tree. The core also runs offline with just `--selftest`. The numerical tests use exact integer and rational arithmetic.

| Suite | Assertions | Rejections | Scope |
|---|---:|---:|---|
| [Source pins](../checks/astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift_check.py#L16-L89) | 18 | 0 | Tar and four member comparisons, census, five comparator files and five intake files |
| [Lifts](../checks/astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift_check.py#L92-L267) | 2155164 | 17 | 65989 coprime inputs, $b\le140,2\le k\le12$; 1662 direct checks, 3904 interior gaps, largest gap 23; 99 moving rows |
| [Cyclotomic](../checks/astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift_check.py#L290-L378) | 7300 | 16 | 388 cases, 119 ramified prime hits on $AB$, 63 on $A-B$, 19 rational norm collisions, 387 nontrivial extra supports |
| [PARI](../checks/astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift_check.py#L379-L405) | 368 | 0 | 89 cyclotomic cases with ideal factorizations and 10 nonnormal cubics, discriminants and norms |
| [Rational reconstruction](../checks/astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift_check.py#L406-L546) | 164302 | 12 | 19023 ordered primitive triples with $c\le250$, 5430 spacing pairs, misses just below 2 |
| [Exponent boxes](../checks/astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift_check.py#L547-L609) | 19470 | 6 | 208 rectangles, 150 strict period passes, 34 rank-two failures outside guard, 1188 strong boxes, 2 nonempty |
| [Scales](../checks/astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift_check.py#L610-L677) | 87336 | 14 | 2049 indices, 14343 tolerance comparisons, 216 crossing probes and factorial absorption |
| [Non-additive data](../checks/astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift_check.py#L678-L718) | 1762 | 4 | 96 small parameter tests, 1440 coefficient masks |
| [Frozen support](../checks/astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift_check.py#L440-L491) | 19889 | 0 | 2699 ordered rows, 174 with $c/D>2$, all 174 recovered from the excess and from at most three leading powers |
| **Total** | **2455609** | **69/69** | Every named altered input failed its predicate after the clean control passed. |

The prefix lengths for $ABC>2ab$ in the [frozen census](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L184-L195) were 1500 at two powers, 1182 at three and 16 at four. The $c=2$ row has equality even with all powers. The high-ratio coverage is a finite observation. The necessity of (10) for (11) is a theorem. The checker rejected wrong signs and moduli, merged primes, an incorrect wild weight, missing multiplicities, non-strict periods and incorrect exponent directions. The full rejection list is in the deterministic receipt.

Fresh and resumed stdout were byte-identical, SHA-256 `413ff386aba584a63aa95cddee922f9b5e7afcb4d6acb179ac41f5cd464e9e11`. The original intake `balanced` and `lift_check` functions were separately extracted without modification by syntax tree from the SHA-pinned source and executed with their integer dependencies, giving all 93 cases and stdout SHA-256 `fc8507d8608847a5b566fa494084f53f332034cefd7bee2ec2adf82ce8cdcc58`. The unrelated formal-order and divisor routines were outside this audit. Finite checks do not replace the proofs.

### 1.13 Verdict register

| Proposition, with its stated hypotheses | Verdict | Evidence |
|---|---|---|
| D1 maximizer test at an isolated exponent | VERIFIED | §1.2, E [trusted_external_import] |
| Whole rational conjunction admits the next-multiplier ceiling | VERIFIED | (1)–(2) |
| All six field tests admit a common intrinsic ceiling | VERIFIED | (3), F2 first |
| Full fibers preserving the marks transfer the same slope | VERIFIED | (4)–(5), new cubic class with E [trusted_external_import] |
| Arbitrary partial fibers obey the same contact inequality | REFUTED | $2^3=8$ misses 7 |
| Quadratic norm has only the original rational-prime support | REFUTED | §1.4, $p=3,A=2,B=1$ adds 3 |
| Torsion-ratio family meets the printed bounds in the given regions | VERIFIED | (6)–(8), E [trusted_external_import] |
| Scalar last-bin ceiling at the height-selected index | VERIFIED | (9), including the separate zero index |
| Large-order exponent boxes contain at most two points | VERIFIED | §1.6, strict period hypotheses |
| Signed recovery and excess-profile multiplicity | VERIFIED | (10)–(12) |
| Splitting all largest prime powers as coefficients suffices by numerical unit estimates | REFUTED | §1.8, 15 masks, non-additive witnesses |
| Intake lift theorem and moving pair | VERIFIED | §§1.9–1.10, all asserted indices |
| Sharpened lift, exact algorithm and moving extension to 4 | VERIFIED | (13), constructive recurrence |
| Absolute endpoints or lift minima recover signed quotient information | REFUTED | §1.11 |
| All three printed archive statements follow from the pinned imports | QUALIFIED | Uniform positivity in §2 still missing |

**10 VERIFIED, 1 QUALIFIED, 4 REFUTED.** These are scoped paper verdicts. No admission of a universal anchor follows.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**Precise remaining universal lemma.** For an intrinsic point field $L$ let $b=d_L$, $\mathcal R(L)=\{[L:k]:k\subseteq L\}$, and $\mu_r$ be the least $\delta_k$ at that index. Put
\[
 P_{L,n}=\min_{r\in\mathcal R(L)}
 C_{r,n}\{\mu_r+(1+\ln(b/r))^{E_{r,n}}\}.
\]
For each $(b,n)$ take the finite coefficient list of §1.2. One can optionally intersect it with the proper three-mark cut returned by **V** [trusted_external_import] at degree cap $b$, standard max heights, tolerance $1/N$ and prescribed zero. Outside that cut $h\le\alpha(R_L+\delta_L)$ pays all field tests. The exact missing estimate on the retained list is
\[
 R_L+\delta_L\ \ge\
 \max\left\{
 \frac{h-P_{L,n}}\alpha,\quad
 \frac{h-J_n\lambda_L^{2^{60}}}{1+\alpha},\quad
 \frac{h-I_n\lambda_L^{B_n}-(B_n-\alpha)\delta_L}{\alpha}
 \right\}. \tag{14}
\]
Include $(h-\ell_n)/\alpha$ in this maximum when $b=1$ and $0<x<1$ is rational. Indeed $x=a/c$ in lowest terms gives precisely the natural triple. Conversely the rational row is covered since (3) exceeds $U_n$. The tests include $k=\mathbb Q$, so F2 comes for free in (14), then F1 and F3 as in §1.1. Necessity is immediate on the listed fields. Sufficiency is §§1.1–1.2 and, if the cut is used, V. This is a finite maximum per $(b,n)$ with no remaining quantifier over ambient fields, choices of relative presentation, auxiliary degree power, height scale or exceptional coefficients. A uniform nonnegative sign across $(b,n)$ remains unproved.

The **Q, V** [trusted_external_import] varying-base interfaces leave $C(v)d_k^v(1+\delta_k)$ for arbitrary fixed $v>0$. The free-constant issue in [R11 §4](astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_and_tower3.md#L358-L369) persists. Formula (7) shows specifically what support can be saved without paying that issue off. The full-fiber proof addresses maps whose entire marked fibers are present. An estimate for the size of all missed contacts would be needed to apply it to general points.

**Rational residual.** Equivalently, on the height bands of (2) it remains to exclude the signed records (10)–(11) with the exact squarefree tails, their leg labels and primitive sum. In (9) the last digit test can use $l+2>\exp(H/N+(1-1/N)\ell_n)$ directly from the strict failure. A fixed profile has the bound (12), but the number of profiles is uncontrolled at these scales. The D1 list or the height-band enumeration gives finite tests, not a proof of their universal answers. Neither enumeration was attempted at the tower-sized archive limits.

## 3. HUNCHES & UNEXPLORED BRIDGES

[conjecture | unchecked | class] A possible next test is to keep the **same** convergent after dropping each of several small excess factors in turn. The recovered numerators and denominators change by exact divisibility rules. Check whether joint restrictions on the large next digits across those different moduli give a genuine gap estimate outside the fixed profile. Large digits considered separately are already explained by the exact additive relation, so a useful bound must control their joint occurrence for arithmetic reasons.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

Proposed [ACTIVE_ERRATA](ACTIVE_ERRATA.md) rows only. This report makes no tracked edit.

| Proposed ID | Tag | Exact scope |
|---|---|---|
| `L4-R12-BAND` | [counterexample | refuted | class] | The shorter bound (2) redistributes tests over **all** indices. It gives no proof of a height bound on an isolated D1 maximizer. As a scalar test take $H>U_n$, $R$ just below $(H-\ell_n)/\alpha$. That isolated failure is outside its band and propagates to the next index. |
| `L4-R12-FIBER` | [counterexample | refuted | instance] | A partial fiber need not carry the marked contacts. $x=2$ under cubing misses the prime 7 of its rational image. |
| `L4-R12-NORM` | [counterexample | refuted | class] | The norm introduces $\Psi$, and rational-prime deduplication can merge distinct ideal contacts. See $(3,2,1)$ and $(5,3,1)$ in §1.4. When $p\mid AB$ include the totally ramified weight. |
| `L4-R12-MASK` | [counterexample | refuted | class] | All 15 coefficient splits of the unit bound and the scalar exclusions allow the non-additive data of §1.8. The sum congruence kills them. |
| `L4-R12-ORD` | [counterexample | refuted | instance] | Equality of period and exponent-rectangle area need not force collinearity. Modulo 4 the three specified points have determinant 2. |
| `L4-R12-END` | [counterexample | refuted | class] | Endpoints alone can underestimate the lift by an unbounded factor. Even all lift minima cannot replace the signed congruence. The moving formula extends to 4 but fails at 2 and 3. |

## 5. DO-NOT-REDO & KILL CRITERIA

* If an isolated-index argument truncates at the next SI multiplier without proving a same-index cutoff, use the D1 predicate instead. For the conjunction use (2).
* If the fiber degree is not exhausted, verify the marked contacts individually. If two rational support factors meet the same prime, count their prime ideals before averaging.
* If $l+2\le K_n\operatorname{rad}(ABC)^{1/u}$ in (11), reject that lower convergent. If a proposed residue statistic cannot distinguish the opposite signs in §1.11, reject it as an encoding of the required orientation.
* If a prime-power period fails the strict area test, retain that box or subdivide. If a strengthened unit inequality still accepts every model of §1.8, it requires an additional arithmetic test.
* If a proposed EffectiveSubspace input is a minimizing lift of its own listed row, the strict height gate already fails. Do not infer a better `singleBound` from its sup norm.

**Next attack.** For nested excess profiles record the exact lower convergent after deleting one prime factor at a time. Separate the automatic rescaling identities from simultaneous large-digit restrictions and test for an exclusion on the remaining profiles of (9).

Both Markdown seals replace the two Markdown digest slots by 64 zeroes before hashing, leaving the literal verifier digest intact.

```yaml
completion_record:
  proved: "[equivalence | unchecked | universal] The whole rational conjunction has a next-multiplier height band. All six field tests admit the common intrinsic cap (3). [theorem | unchecked | class] Full fibers transfer slope, cyclotomic norms have (6), and fixed excess profiles obey (12). [theorem | independent_audit | universal] The marked lift bound holds. [theorem | unchecked | universal] Equation (13) sharpens it and interval propagation computes the minimum."
  open_assumptions: "Uniform (14) and the signed rational exclusion remain open. [trusted_external_import | openai/math@0a7d702b | ABC.Effective.log_radical_bound, primrec_maximizers, sharp_higher_abc, prescribed_correct, relative_truncated_height_inequality, schanuel] scoped in Sections 1-2. No kernel replay."
  hunches: "Test joint restrictions on the large continued-fraction digits after deleting excess factors one at a time."
  refuted: "No isolated-index truncation follows from reindexing. Partial fibers can lose marks, norm contacts can collide over one prime, all 15 unit coefficient splits allow non-additive data, the period equality case fails and absolute endpoints do not determine lift or orientation."
  do_not_redo: "Keep the isolated D1 test separate. If the next digit plus two misses the radical floor reject that convergent. If the period only equals the area, retain the box."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — explicit simultaneous height caps, non-power full fibers, valuation exclusions and a sharp constructive improvement to marked lifts."
  audit_needed: "Review the cap propagation, full-fiber reduction, cyclotomic weights, profile spacing and integral interval solver independently."
  next_attack: "Compare lower convergents for nested excess profiles and separate automatic rescaling from genuine large-digit exclusions."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift.md ee240bab010abfaad356b2e4941e920f192f1ec42d8d2ef3370fbe43a13fd61a"
    verifier: "attacks/checks/astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift_check.py e017fa8a95158e43cb5fd9b6a08f4ffa10530e394c56f936ec0671b569e10a1b"
    inbox: "wiki/inbox/20261213-050000_astra63-w20_lane4-r12-abc-lastbin-lift_b322.md 537bda48d8ecc7472568f6c91e2870af0be45797989d7ff4d061d13cd3e2fd98"
```
