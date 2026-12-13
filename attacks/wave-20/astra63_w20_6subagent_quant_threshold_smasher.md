# Wave 20 · Six quantitative thresholds in the fixed archive

**Result.** The six investigations add **zero whole files and zero anchors** under either convention. The brief's original **Gate C: 0/6** is the unconditional score. [Ledger at 4abe889](../../STRENGTH_LEDGER.md#L5-L16) renamed that Gate D during this run. Its separate trusted Gate C already had 1/6 paper anchors and 3/41 paper files through `b9a31e3`. None of those three is a file claimed here. The follow-up audit at `5691b9c` is incorporated in §§1.5, 1.8, 4.2 and 4.5. No new Lean certification. The score for this work alone is 0/6 under both conventions.

I worked backwards from the literal predicates in [the 41 files](../../statements_only/statements_only/) and their *frozen tar* *(private archive)*. Source baseline `b9a31e3cace8cdea99f9791e396b4ab05f3cb1f0`. The *manifest* *(pinned Tier-1 external import)* and *Rule 9* *(private archive)* determine the scope of **[trusted_external_import]**. The pins are `openai/math@0a7d702b`, `formal-papers@6fbdced1` and `symmetric-q-stability-lean@d891d0d7`. Only the first supplies premises used here. The comparator declarations identify interfaces. I did no upstream proof audit.

Six parallel research assignments completed. Each result record confirmed the executed model and the explicit `reasoningEffort` shown below. The two mathematical columns separate paper deductions from consequences requiring an import. New proofs tagged `unchecked` await independent scrutiny. Only independently audited premises may be reused as such.

| Seat | Executed model | Effort | Unconditional paper result | Trusted-import-conditional result and remaining cost |
|---|---|---|---|---|
| Q1 | gpt-6.3-astra | max | Exact joint abc windows, intrinsic field height ranges | Fixed-index decision, rational-power F1 and narrower OA-08 estimates. No uniform T3 multiplier |
| Q2 | gpt-6.3-astra | max | Sharp total determinant weight, fibre dimension budget | Row 18 finite test per integer tuple. Additive costs still unbounded numerically |
| Q3 | gpt-6.3-astra | max | Proposed rational floor 35 by mixed root counts. Finite elliptic moduli at 14 with four distinct bundles | Positive-defect route still needs the septic list and both Ackermann comparisons |
| Q4 | gpt-6.3-astra | max | Proposed simple positivity through order 9 and an all-order zero class | Quintic graph reduces to one edge of one cut. No uniform last-index bounds |
| Q5 | gpt-6.3-astra | max | Cubic slices, plane and component slices, low-rank counts | Moving incidence slopes and a pole-order test. Exceptional heights remain |
| Q6 | gpt-6.3-astra | max | Genus-two correction and exact implication from full HC | All four inequalities on a family in every genus. Universal comparison still missing |

Notation is local to each seat. $T_0(x)=x$, $T_{j+1}(x)=2^{T_j(x)}$. Logs are natural unless marked. EV denotes **[trusted_external_import | openai/math@0a7d702b | EffectiveVojta.Solvers.coverage, solve_correct, prescribed_correct]** at *383.02* *(pinned Tier-1 external import)*. We use its smooth proper bounded-degree formulation with presented heights and truncated support. A prescribed intercept fixes the inequality off a proper exceptional set. No numerical size for this set is implicit.

## 1. LOAD-BEARING PROVED

### 1.0 Exact finite certificates

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** The [resumable verifier](../checks/astra63_w20_6subagent_quant_threshold_smasher_check.py) compared all 41 members and their bytes against the 346624-byte archive, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. It checked seven cited interface or documentation files against the manifest, SHA-256 `723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92`. File integrity is the only claim about the imports tested that way.

| Function | Positive checks | One-error implementations rejected | Finite coverage |
|---|---:|---:|---|
| `q1` L125 | 6638 | 20/20 | Primitive radical inequality, index bins, switch identity, integer quotient and credits |
| `q2` L248 | 1980 | 16/16 | Printed exponent, Bézout recurrence, slack and sharpness examples |
| `q3, contact, elliptic` L300–590 | 2720 | 21/21 | Rational Wronskian, pole budgets, centred order table, nine exact level-seven ranks |
| `tangencies, q4` L591–705 | 3421 | 21/21 | Shifted witness, orders 6–9, eliminant, trace, dominant ties, tower samples |
| `q5` L715 | 1310 | 16/16 | Cubic exponent bounds, incidence slopes, local counts |
| `interval, q6` L778–875 | 19952 | 21/21 | Sextic, Siegel interval, norm exponents, HC substitutions, family degrees, reciprocal weights |
| **Total** | **36021** | **115/115** | **Zero survivors** |

Run `python3 -B attacks/checks/astra63_w20_6subagent_quant_threshold_smasher_check.py --root . --work CHECKPOINTS --through 3` on the allocated remote worker, then omit `--through 3`. The final run reloaded stages 1–3 and completed 4–6. Content-addressed JSON stores counts, first divergent inputs and both outputs per mutation. The receipt over the ordered six checksums is `f0003aded03483d8d08d020b9a0bd1b2e6e1ab96380b54f13b7d547be266484d`. The earlier 105 and 110 mutation versions preceded the disc orders and elliptic ranks, then the shifted-witness tests. The 115 are the final suite alone. Development caught a quotient misidentification, a zero at an interpolation node and an equivalent tie variant. These were corrected before the final run. Counts exclude source-corruption tests. These tests cannot certify the geometric reductions, logarithmic-form theorems, analytic metric comparisons, quantifier changes or unrestricted assertions below.

### 1.1 Q1 · An exact joint test at tower depth three

**PROVED-FULL [equivalence | unchecked | universal].** In [Rationals L15–40](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L40), put $N=n+2,\ x_n=12n+90,\ K_n=T_3(x_n),\ L_n=\log K_n$, and $H=\log c,\ R=\log\operatorname{rad}(abc)$ for primitive positive $a+b=c$. The lower bound on $R$ is $f_n=(N-1)(H-L_n)/N$. Define
\[
 W_n=N^2L_{n+1}-(N^2-1)L_n,\qquad
 A_n=e^{W_n}=K_{n+1}^{N^2}/K_n^{N^2-1},\quad A_{-1}=1.
\]
Then $f_{n+1}-f_n=(H-W_n)/(N(N+1))$. Since $L_{n+1}>2L_n$, $W_n>(N^2+1)L_n>W_{n-1}$ with $W_{-1}=0$. Each $A_n$ is an integral power of two. Maximizing over all slopes proves the exact universal reformulation
\[
 \forall n,\quad A_{n-1}<c\le A_n\ \Longrightarrow\
 c^{n+1}\le K_n^{n+1}\operatorname{rad}(abc)^{n+2}
\]
on the same triples. Adjacent ties are assigned once. Each individual search is primitive recursive and $A_n<T_3(x_n+13)$ since $N^2T_2(x_n+12)<T_2(x_n+13)$. This reorganizes the joint universal quantifier. A single window alone cannot certify the unrestricted assertion for its own index.

In the $1/100$ exponent case $n=99,\ N=101,\ x_n=1278$. The exact interval is
\[
 K_{99}^{10000}/K_{98}^{9999}<c\le K_{100}^{10201}/K_{99}^{10200}<T_3(1291).
\]
For the distinct quantity $\beta=1-R/H$, failure requires $\beta>1/N$. At $\beta=1/100$ the first positive coefficient is at 99 and permits $H\le10^4L_{99}$, while every later positive bound is at least $L_{100}$. Thus **all indices** hold if $\beta\le1/100$ and $c\le K_{99}^{10000}$. Equality of the deficit itself would contradict squarefreeness by $c^{99}=\operatorname{rad}(abc)^{100}$.

**Overlap with parallel work.** [Lane 4 R12 §§1.2–1.3](astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift.md#L35-L72) landed at `bf8bec8` during integration. It independently obtains the next-multiplier window and a common field ceiling. Count this once. The candidate-pair estimate below, narrower OA-08 allocations and rational-power map are separate contributions.

**Candidate bound [theorem | unchecked | class].** With $X=A_n,\ W=\log X,\ D=(K_{n+1}/K_n)^{N(N-1)}$, failure forces $\operatorname{rad}(abc)<D$ since $f_n(W)=\log D$. Two of the pairwise coprime entries have radical product below $D^{2/3}$. Enumerate ordered coprime $u,v\le X$ satisfying this and try sum and positive difference. Majorize their indicator by $D^{2/3}X^{2s}/(\operatorname{rad}(uv)(uv)^s)$. The Euler factor is $1+2/(p(p^s-1))$. The sum $\sum_p1/(p\log p)<6$ follows from bounding the product of primes in $(2^j,2^{j+1}]$ by $\binom{2^{j+1}}{2^j}$ and summing $2/(j^2\log2)$ plus the prime 2. Hence the count is at most $D^{2/3}\exp(2sW+12/s)$. Take $s=\sqrt{6/W}$. Since $\log D<(1-1/N)W$ and $\sqrt W>60N$, this is less than $X^{2/3-1/(2N)}$. Even this bound is enormous. Combining with [R11 §1.11](astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_and_tower3.md#L259-L276) leaves only
\[
 W_{n-1}<H\le W_n,\quad 3(1-2^{-15})2^{x_n}\log2<R<f_n(H).
\]

**Field height ranges [implication | unchecked | universal].** Use [Fields](../../statements_only/statements_only/AbcInequalityFields.lean#L45-L85), [Relative](../../statements_only/statements_only/AbcInequalityRelative.lean#L25-L68) and the intrinsic descent of [R11 §§1.6–1.7](astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_and_tower3.md#L126-L182). For $L=\mathbb Q(x), b=[L:\mathbb Q]$, set $Q=R_L+\delta_L$, with $\delta_L$ normalized log discriminant. Write $C_{b,n}=T_2(((b+3)!)^{160}N^2)$ and $J_n=2^{(4096(n+1))^{864}}$. The tightest intercept over intrinsic bases and S1 at slope $\alpha=N/(N-1)$ is nonnegative and at most $C_{b,n}$ by the rational base. S2 has slope $1+\alpha$ and intercept $J_n(1+\log b)^{2^{60}}$. In the joint problem it suffices to test these two envelopes at respective heights
\[
 h\le N^2 C_{b,n+1},\qquad
 h\le N(2N-1)J_{n+1}(1+\log b)^{2^{60}}.
\]
Indeed a failure above the corresponding radius forces failure at the next index since the slope ratios are $1-1/N^2$ and $1-1/[N(2N-1)]$. Fixed heights eventually enter the range. Enumerate degree-$b$ primitive polynomials of coefficient size at most $2^b3^{b\lceil M\rceil}$ for an upper radius $M$, by Mahler measure. These domains are finite. Exact signs of the nonlinear logarithmic comparisons still require separation. Keep the intrinsic subfields and wild different terms in R11.

### 1.2 Q2 · Sharp weight of the arithmetic determinant tests

**PROVED-FULL [implication | unchecked | universal].** Use the geometric setup of [R1 §§1.4–1.6](astra63_w20_effective_subspace_row18_allrank_descent.md#L78-L181). On the resolution of a linearly nondegenerate integral $Z\subset\mathbb P^{q-1}$ let $L$ be the coordinate line, $D_i$ the components supporting the permitted row bases, and $m_i$ the maximum order of a basis product. Write $d_i=\alpha(D_i)$ for movable $\alpha$, $0\le n_i\le d_i$, and $A_f$ for the saturated cotangent of a dominant rational quotient. Relax every eligible conormal test by the **same** $t\ge0$,
\[
 \alpha(\det A_f)+\sum_{i\in I}(d_i-n_i)\le t.
\]
Then
\[
 \sum m_i(d_i-n_i)\le q\alpha(L)+J_q t,\qquad J_q=q(q-1)/2.
\]

In fact if a subsheaf of $\Omega^1(\log D_I)$ has degree above $\sum_I n_i+t$, so does its nonnegative Harder–Narasimhan prefix. If this is the whole bundle use a generically finite quotient. Otherwise the dual of the negative quotient has positive minimum slope, still giving the algebraic foliation by the bracket and Campana–Păun argument of R1. Its first integrals recover the prefix by saturation. The determinant gains precisely the normal components $I'\subseteq I$ by the DVR calculation there, so has degree $\le\sum_{I'}n_i+t$, a contradiction. Applying this to the log saturation of an ordinary saturated subsheaf gives R1 (9) with a single $+t$.

On the fractional Galois cover with weights up to $1-n_i/d_i$ the maximal destabilizing term descends generically. Each normal degree gain is at most $d_i-n_i$ after pushforward. Its total degree is therefore at most $t$ and its slope at most $t$. The maximum slope of tensor degree $j$ is at most $jt$ by reflexive tensor additivity. R1's jet determinant has total tensor degree $\sum j c_j\le J_q$ by the strictly increasing jet ranks, and the lower determinant estimate is unchanged. Let rational weights approach the endpoints, taking zero at $d_i=0$.

Normalize $\alpha(L)+t=1$ in the compact box argument of R1. For $q\ge2$ add the opposing closed inequality with right side $(q+\tau/2)\alpha(L)+J_qt$, $\tau>0$. At $\alpha(L)=0$ the boxes vanish and $J_qt>0$. Else strict slack is automatic. A finite subsystem is infeasible. Homogenizing again and comparing the coefficient of $t$ in a rational conic certificate gives
\[
                  \sum_{f,I}\lambda_{f,I}\le J_q .
\]
Indeed one may test the target linear functional on the homogeneous cone including $-t\le0$. After orientation to $\le0$, only the relaxed rows and $-t$ have negative $t$ coefficient. This bounds rational weights before clearing denominators. For sharpness take the rational normal curve of degree $q-1$ with $s\ge3$ marked points and all binary monomial bases $\ell_i^j\ell_k^{q-1-j}$ from pairs. Here $m_i=J_q,\ d_i=1/(q-1), n_i=0$, and $t=(s-2)/(q-1)$ works for all quotients, giving equality. Letting $s$ grow also defeats a smaller universal coefficient with fixed positive tolerance.

**Terminal costs [theorem | unchecked | class].** In the [R2 recurrence](astra63_w20_effective_subspace_r2_formula15_and_4file_chain.md#L118-L158), first specialize the row tuple $a$. Follow an irreducible subvariety $W$ of the fibre containing the actual $x$, initially the entire $x$-chart. When the relevant global cut contains $W$, irreducibility places $W$ in one global child without any height increment. Otherwise use one defining equation nonzero on $W$, then a component through $x$ of its section. For multiple equations continue intersecting until a component is contained in the cut. Take closures after working on the admissible open. There are at most $r-1$ genuine intersections. If their $x$-degrees are $e_i$, parameter degrees $a_i$ and log coefficient sum heights $v_i$, then
\[
 h(x)\le\left(\prod e_i\right)
 \left(r^2+\sum_i(v_i+a_i R H)/e_i\right)
\]
at a zero-dimensional exit. Indeed the specialized height is at most $v_i+a_iRH$ for $H=\mathrm{listHeight}$, and arithmetic Bézout updates $(D,h)$ by $(e_iD,e_i h+D(v_i+a_iRH))$ as upper bounds. This saves vertical steps only in the fibre bound. The cost of constructing the global cuts remains.

### 1.3 Q3 · Mixed seventh powers in degrees 29 and 30

**PROVED-FULL [theorem | unchecked | class].** The proposed exclusion below concerns the rational **quotient** with two active ends and nonpositive defect in [FourTermEquation](../../statements_only/statements_only/FourTermEquation.lean#L22-L35). It is a new paper argument, with independent audit particularly needed for the disc accounting. It does not use the false partition exclusion in §4.1.

Use [the degree-28 proof and its mixed form](astra63_w20_polyval_conjugate_shift_fourterm_deg28_fueter.md#L144-L251). At $m=28+r,\ r=1,2$ the surviving homogeneous quartics obey
\[
 A^7-B^7=t^r(C^7-D^7),\quad
 W_\delta=c t^{2r+1}(ABCD)^5 S,\qquad \delta=t\,d/dt,\quad \deg S\le2-r. \tag{1}
\]
Here $W_\delta$ is the three-column Wronskian of any three signed terms, up to sign. A shared or repeated ordinary root costs at least two, above slack. At each endpoint the unmarked pair consists of units and the marked pair cannot both vanish. Both ratios $x=A/B,y=C/D$ have degree four. Keep possible endpoint slack at infinity. Pass from a complex solution to algebraic coefficients by constructibility and then to an algebraically closed 7-adic field. All residual arguments are over $\overline{\mathbb F}_7$.

For $I=A,B$ and $J=C,D$ put
\[
 K_{IJ}=t(J'I-JI')+(r/7)IJ.
\]
These four nonzero polynomials each have degree at most eight. At every centred Gauss radius their normalized reductions equal scalar multiples of the respective products since $r/7$ dominates the derivative. The same holds on $t=t_0(1+\beta T)$ if $1>|\beta|>|7|$. Absorb $t_0^{r/7}$ into the second pair there. For log differences $p,q$ of two terms against a third the divided Wronskian is
\[
                   pq'-p'q+pq(q-p). \tag{2}
\]
On proper off-centre discs in coordinate $T$ both norms are below one. After dividing by the two norms the cubic disappears, and the derivative determinant may vanish. On centred discs use $\delta$ and keep the cubic.

#### First changes on a proper disc

Shrink about each root of $A$ in a class where $x$ reduces to 1, stopping at the first nonconstant reduction of the ratio. Existence follows from no common zero. Extreme coefficients at a break give equal leading coefficients in the joint reductions $X,Y$, of common degree $n$ equal to the two root counts. The discs coincide or are disjoint by nesting and first change. Write $U=X-Y$ of degree $n-l,\ l\ge1$. The same construction works with the pairs exchanged, changing the sign of the twist. We show the following dichotomy.

* H has $n=1,\ |\beta|>|7|$, no roots of the opposite pair and the sole residual root. It costs one root of each $K$.
* X has $|\beta|<|7|$ and the four reductions are $P,Q,P,Q$ in a common scale up to signed interchange of the last two. Both ratios change and all counts equal $n$.

Normalize the first pair to norm one. For $F=A^7-B^7,v=C/D$,
\[
 \frac{F'}{7F}=\frac{r\beta}{7(1+\beta T)}+\frac{D'}D+
                         \frac{v^6v'}{v^7-1}. \tag{3}
\]
The left norm is at most one since $\bar F=U^7\ne0$. For large twist $|\beta|>|7|$, cancellation forces a larger common norm on $C,D$ and proportional reductions $Q_0,Q_0$ in their own scale. Subtract a best scalar from $v$, matching a maximal coefficient of the denominator. Its normalized derivative is $(E/Q_0)'$ up to scalar since the nonconstant ratio has degree at most four. Equation (3) gives $(E/Q_0)'=c(U/Q_0)^7$ after scaling. Finite orders of such a derivative lie in $[-5,3]$, hence $U\propto Q_0$. In (2) the mixed log reduces to a constant, so for $g=(\log(Y/X))'$ we have $g'=cS_0Q_0^3/(X^2Y^2)$, with $S_0$ the normalized residual on this disc. At infinity the left order is $l+2$. Thus $n+2l=2+\deg S_0$, forcing H.

If $|\beta|\le|7|$ and the second pair has larger norm, (3) bounds $\|v'\|\le\|v^7-1\|<1$. The distance to its best constant equals $\|v'\|$ by degree. Expanding the seventh power makes the normalized reduction of $v^7-1$ constant, so again $Q_0\propto U$. Put
\[
 H(z)=z^6+3z^4+5z^2,\quad f=(X+Y)/(2U).
\]
Since $H'(z)=(z+1/2)^6-(z-1/2)^6$, (3) after cancelling $U'/U$ gives $H'(f)f'=\gamma+c(E/Q_0)'$, allowing $c=0$. The left grows at infinity with degree $6l-1\ge5$, the right with degree at most three.

In the equal-norm case write $Z,W$ for the other reductions, $Z-W=U,\ g=(Z+W)/(2U)$. Differentiating the equality, dividing by seven and reducing gives
\[
              (H(f)-H(g))'=\gamma=\overline{r\beta/7}. \tag{4}
\]
This calculation also works when one reduction vanishes. The pole of $f$ at infinity then immediately excludes constant $g$. The poles of $f,g$ agree with multiplicity since $7\nmid 6e$ for orders $1\le e\le4$.

If $\gamma=0$, cancel the common divisor and homogenize to actual map degree $d\le4$. The columns $(V^7,V^6 V',(V^6 V')')$ satisfy the signed relation by (4). Their three-column determinant has degree $21d-6$ by change of frame and parameter. It pays at least $5$ times each zero multiplicity of all four forms by including the vanishing columns locally. Since $21d-6<20d$ it is zero. Dividing by $V^7$ gives logarithmic differences proportional over seventh powers. Their nonzero orders at finite points lie in $[-1,3]$ and at infinity in $[1,5]$, forcing constant ratios. At a zero, some difference has nonzero residue. Two nonvanishing forms have zero log-difference residue and hence are proportional. Three nonvanishing forms would force the whole map constant. Therefore two vanish, the other two cancel at the point and identically, and so does the remaining pair. Because $X,Y$ are nonproportional this is X.

#### The nonzero twist in (4)

At infinity the mixed log tends after scaling to $\gamma$, and the same-pair log has order $l+1$. Both pairs have reduction degree $n$ since $f,g$ have the same pole there. Comparing (2) to (1) gives $n=l+2+\deg S_0$, so $l\le2$. Write $H(f)-H(g)=\gamma T+h^7$ and $J(z)=z^2+1$. In characteristic seven $H=J^3+2J-3$. At a pole of order $e$, the leading ratio $\alpha=g/f$ in the residue field satisfies $\alpha^6=1$. The pole order of $h$ is at most $e-1$. Factoring the difference of cubes gives
\[
 \operatorname{ord}(J(g)-\alpha^2J(f))\ge4e-\max(2e,7(e-1),1).
\]
For $e=1,2,3$ these bounds are $2,1,-2$ and $\operatorname{ord}(g-\alpha f)\ge1,2,1$ respectively. An order-four pole is impossible because infinity already has order one or two.

If all poles are simple, $h$ is constant. At any pole with $\alpha=\pm1$, factoring $H(g)-H(f)$ gives order at least four for $g-\alpha f$ against remaining pole degree at most three, impossible. Otherwise $f^2-g^2$ has pole degree twice the common pole degree. Its zeros, with multiplicity, must fit the single simple zero of $\gamma T+h^7$.

At a double pole, the order-two zero of $g-\alpha f$ requires total degree four. Move that pole to infinity in coordinate $z$ and write $f=F/U_0,g=G/U_0$. Then $G=\alpha F+c$, $c\ne0$. For a second double pole take $U_0=z^2$. At zero the order bound gives $G-\eta F=O(z^4)$ with $\eta\ne\alpha$, so $F,G$ are affine in $z^4$. For two simple poles take $U_0=z^2-1$. At each $a=\pm1$ the bounds give $F'(a)=0$ and
\[
 G^2-\eta^2F^2+(1-\eta^2)U_0^2=O((z-a)^4).
\]
Thus $F=A(z^2-1)^2+B(z^3-3z)+C$. At 1 compare the quadratic and cubic coefficients. The nonzero common factor $2\eta F(1)(\alpha-\eta)$ gives $4A+3B=4A+B$, hence $B=0$.

For a triple pole put it at zero leaving a simple pole at infinity and take $U_0=T^3$. Then $G-\alpha F=cT^4$. At infinity $G-\eta F=O(T^2)$ removes the cubic coefficient. The degree-five term of $G^2-\eta^2 F^2+(1-\eta^2)T^6=O(T^4)$ removes the linear coefficient. Again $H(f)-H(g)$ is even. In all these even cases invariance of its differential forces $T(-z)-T(z)$ to be a seventh power of degree at most two, hence constant, then zero by involution. This contradicts the fractional linear change of coordinate. The dichotomy follows.

#### Counting roots of the four mixed polynomials

On X with matching $AC,BD$, the normalized $AC$ log is $z=L/P^2$ up to scalar for $L$ the normalized reduction of $K_{AC}$. Put $v=(\log(Q/P))'$. Either
\[
           vz'-v'z=c S_0Q^3/P^4
\]
or the left side vanishes. At unequal orders $a=\operatorname{ord}P,b=\operatorname{ord}Q$, $v$ has a simple pole. With $i=\operatorname{ord}L,\ s=\operatorname{ord} S_0$, this gives
\[
 i=3b-2a+2+s\quad\text{or}\quad i\equiv 2a-1\pmod7,\qquad i\ne2a-1. \tag{5}
\]
For the last exclusion, on the annulus just inside that residue disc the log residue is seven times the difference of the root counts of $C,A$, which is zero. The twist is regular there. After scaling, the Laurent expansion reduces termwise by expanding the normalized denominator with monomial reduction about the residue point, as in [the degree-28 residue argument](astra63_w20_polyval_conjugate_shift_fourterm_deg28_fueter.md#L211-L219). A genuine simple pole is impossible. At $b>a$ this costs at least five, and the matched $BD$ pays symmetrically at $a>b$.

**Budget lemma.** Disjoint X discs containing $N=1,2,3$ roots of each form cannot fit $2N$ roots of each mixed polynomial.

Each disc uses one of two matchings. Repeating a matching costs at least ten. A single disc under the budget six has just one point of each strict deficiency, so $P=R(T-a_0)^d,\ Q=R(T-b_0)^d$ after common scaling. If $d\ge2$, at $b_0$ formula (5) already costs at least six, leaving order zero at $a_0$. There $\operatorname{ord}_{a_0}R+s_{a_0}=2d-2$ is necessary. The opposite equation at $b_0$ contradicts $\deg R\le3-d,\deg S_0\le1$. For $d=1$, the two points cost at least $5+\operatorname{ord}_{a_0}R+\operatorname{ord}_{b_0}R$ in one matched polynomial. At any other root of $R$ of order $e$, $v$ is a unit and a pole of $z$ has order at most $2e<7$. Comparing derivatives forces $i\ge e+1$, also true if $z$ is regular. Thus the cost is at least $n+4$, excluding size three. The split $2+1$ with opposite matchings also fails. On the double disc the unmatched numerator reduces proportionally to $P'Q-PQ'$, of degree two, and the singleton costs five more. A total at most two already fails at five.

For a size-four X disc the matched log is $c+(E/P)'$ after normalization, $\deg E\le4$. Indeed subtract a best scalar from the matched ratio. The derivative of the bounded-at-infinity quotient cannot cancel a nonzero constant identically. At $a<b$, if regular, $z$ has order at most $4-a$ by the degree of the primitive $cT+E/P$ after cancellation. At a pole its order is in $[-a-1,-2]$. Neither admits the resonance $-1\bmod7$ or the required order $3b-4a+2+s\ge5-a$. This excludes size four.

#### Centred changes

If $x$ has nonconstant centred reduction $X/Y$, the distinct exponent classes in (1) force the other pair to have strictly larger common weighted norm and common reduction $Q$ in its own scale. The centred version of (3) yields $(E/Q)'=cT^{-r-1}((X-Y)/Q)^7$. Away from zero and infinity the ratio has no zero or pole by the derivative order range. At zero its possible Laurent exponent $k$ satisfies $-5\le7k-r-1\le3$, hence $k=0$. Thus $Q\propto X-Y$ and $h=\operatorname{ord}_0Q\ge r$ by integration. With the centred cubic included, (2) gives
\[
        (\delta-r)\delta\log(Y/X)=cT^{r+1}S_0 Q^3/(X^2Y^2). \tag{6}
\]
The left side has a double pole at any nonzero zero or pole of the ratio. For a nonconstant Laurent monomial it is a nonzero constant.

At a nonzero root of $Q$ write $a,a',b,s$ for the orders of $X,Y,Q,S_0$. Unequal $a,a'$ force $b=\min(a,a')$ and $2\max(a,a')=b+2+s$, hence $b=s=1$. Equal $a=a'=b$ require $b\le s$. For $a=a'<b$ the first discs of $y$ consume $b$ roots of each second form, with at most one H and every X consuming equally from both pairs. Thus $b=a+1$ and H is necessary. Subtract its one mixed root from each centred product budget $a+b$. The budget lemma applied to the remaining $a\le3$ forces $a=0$. In the first two cases even the full mixed budgets in this class are below five. In particular all nonzero roots of $Q$ are simple, number at most one, and require the residual root.

Write $M=\deg X,\ N=\deg Y,\ K=\deg Q,\ s_\infty=\deg S_0$. Exchange $X,Y$ to arrange $M\ge N$. The order possibilities in (6) at infinity are
\[
\begin{array}{c|l}
 M>N&2N=M+r+1+s_\infty,\quad (M,N,r,s_\infty)=(4,3,1,0)\\
 M=N>K&M+2(M-K)=r+1+s_\infty\quad\text{impossible}\\
 M=N=K&K\ge r+2+s_\infty .
\end{array}
\]
For the middle case the leading negative exponent $K-M$ cannot resonate with $r$. It follows that $h\ge3$, equal to four if $r=2$. At zero put $i=\operatorname{ord}_0X,\ j=\operatorname{ord}_0Y$. The right order is $r+1+s_0+3h-2i-2j$. Unequal orders require $h=\min(i,j)$ and left order zero. Equal orders $i=j=h$ require positive left order. Both fail by the preceding table and $K-h+s_0\le s_\infty$. For $i=j<h$ the left order is $h-i$ unless $h-i=r$, and the right order is strictly larger than $h-i$. The surviving $(r,i,h)$ are exactly $(1,2,3),(1,3,4),(2,2,4)$ at this order test. See `contact` for the exhaustive integer comparisons.

The direction of an $x$-change is therefore 1 towards smaller radii, different from 1 towards larger radii. Constant directions persist between changes by agreement of tied extreme coefficients. Hence there is at most one such change. Inverting $t$ and exchanging pairs gives the opposite orientation for $y$. If both changes occur the $y$-change is lower, because the larger pair at either change reduces to ratio 1.

In the open region where both reduce to 1, the two sets of first X discs coincide. Strict nesting would contradict first change for the other ratio. H consumes no opposite roots and one of each mixed budget. Within each nonzero centred residue class the remaining budget is consequently twice the number of X roots per form. If just $x$ changes, the region below it has $i$ roots of $A$, $h$ of $C$, with $2\le i\le3$. These counts exclude X by the lemma, and cannot be covered by H. There is no uncounted endpoint root there since $A,B$ are units at zero, and $y$ is unchanged from its unit direction at infinity. The lone $y$ case is symmetric. If both change, between them there are at least $i_x+h_y-4\ge1$ roots of $A$ and $h_x+i_y-4\ge1$ of $C$ by subtracting the complementary closed regions. At most three $A$ roots occur. Again no X fits, and two H discs would be needed.

So both ratios reduce to 1 throughout the centred chain, ruling out an endpoint block as well. There are four roots of each form. A lone H would unbalance these totals. The budget lemma now places all sixteen roots in a single nonzero residue class.

#### The last disc

Take the smallest disc containing the sixteen roots. It is proper off-centre, with degree-four reductions. Separation of either ratio would yield a forbidden size-four first disc. Write the paired reductions as $P,P,Q,Q$ after individual normalization. If $|\beta|>|7|$, (2) reduces to
\[
 u''=cS_0 Q^3/P^4,\qquad v''=c'S_0 P^3/Q^4
\]
for the two nonconstant best-scalar variations with denominators $P,Q$. These bounded rational functions have poles of orders at most four, so neither second derivative vanishes. Pole comparison forces $3|a-b|\le2+s$ at all roots. Equal total degrees and at most one residual root give $P\propto Q$. Each child of multiplicity $k\le3$ then has budget $2k$ per mixed polynomial, impossible.

If $|\beta|\le|7|$ and $P,Q$ differ, select a root with $a<b$. The mixed log reduces to $\gamma+(\log(Q/P))'$, with a simple pole. The internal one reduces to $u'=(E/P)'$. If regular its order is at most $3-a$ by cancellation. A pole has order between two and $a+1$. There is no resonance. The determinant would need $\operatorname{ord}u'=3b-4a+s+2\ge5-a$, impossible.

Finally all reductions coincide up to scale. Every child first disc is X. Each uses at least five roots of two mixed polynomials and each polynomial has degree at most eight. Hence there are exactly two child classes with opposite matchings. With multiplicities $e,f$, $e+f=4$, a mixed log assigned to the first has reduction $z=c+(E/P)'$ with order $\ge5-2e$ there. Pair it with a log assigned to the second sharing a column. Their determinant, when nonzero, must be a scalar times $S_0/P$.

* For $3+1$ the log assigned to the triple root is regular there, since a derivative has no simple pole. It has order at most one there because the only other pole is at the singleton. The opposite log vanishes to order at least three at the singleton, hence has a pole of order four at the triple root. The determinant has order at most $-4$, with no resonance, contradicting $-3+s$.
* For $2+2$ each log vanishes at its assigned root and has pole order $m+1$, $1\le m\le2$, at the other. At the first root let the opposite log have pole order $m_a+1$ and the assigned one zero order $j_a$, and reverse at the second. Then $j_a\le m_b,\ j_b\le m_a$ by differentiation of a polynomial in the inverse linear factor, strictly if the corresponding constant is zero. The determinant leading orders cannot resonate since $j_a+m_a+1\le5$, and give $j_a=m_a+s_a,\ j_b=m_b+s_b$. Thus both constants are nonzero. Apply this to all four logs. Since the constants come only from the twist, all can be scaled together to the same nonzero constant $\gamma$ at infinity, oriented from the first pair to the second. In $z_{AC}+z_{BD}=z_{AD}+z_{BC}$ the two sides can have poles only at opposite roots. Both must equal $2\gamma$, although the first vanishes at its assigned root.

This exhausts the last disc. Together with [the prior residue classification](astra63_w20_polyval_conjugate_shift_fourterm_deg28_fueter.md#L317-L325), $q\ge r+2$ for the mixed pattern already rules out 31–34. The proposed new rational two-active floor is **35**, with only the single-marked-row option there. This uses the mixed numerator budgets in addition to the leading Wronskians.

### 1.4 Q3 · Finitely many elliptic moduli at quotient degree 14

**PROVED-FULL [theorem | unchecked | class].** At nonpositive defect with elliptic normalization all four divisors are seventh multiples, so $7\mid m$ excludes 15 and 16. For 14 use the prior [two-pair exclusion](astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L212-L222) and [repeated-pair reduction and level-seven analysis](carbon_w20_ultrab_seat9_fourterm_m28_x7_and_polyval_ams.md#L43-L68) only for routing. The following four-distinct result is independent of that reduction.

Translate the origin and halve torsion differences in $E[7]$ so the root bundles are $\mathcal O(2P_i)$ with $P_0=O$ and the other three distinct nonzero seven-torsion points. On $y^2=F(x)$ let $\operatorname{div}(m_i)=7P_i-7O$. All columns have form
\[
 V_i=m_i^2(a_i+b_i x(Q-P_i))^7\in H^0(14O).
\]
Pole cancellation proves the formula by the two-dimensional basis of $H^0(2P_i)$. The anchor is even. Project the other columns to the six odd coordinates in $y,xy,\ldots,x^5 y$, writing $a_i(u_i)$ for the resulting binary-septic columns. A relation forces the three odd columns to be dependent. Form
\[
 \mathcal B(u,v)=
 \frac{\det[a_1(u_1),a_1(v_1),a_2(u_2),a_2(v_2),a_3(u_3),a_3(v_3)]}
 {\prod_i[u_i,v_i]} .
\]
Each bracket divides by alternation. The polynomial has degree six in each of six binary arguments, giving a $343\times343$ coefficient matrix. At a dependent triple its substitution is identically zero as a polynomial of $v$ because the product of brackets is nonzero as a polynomial. The degree-six Segre–Veronese vector is a nonzero left kernel vector, including parameter endpoints.

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** Over $\mathbb F_{211}$ take $E:y^2=x^3+x+189,\ P=(2,58),Q=(4,62)$. The [rank certificate](../checks/astra63_w20_6subagent_quant_threshold_smasher_check.py#L439-L589) checks all 49 torsion points, forms the six successive line quotients for $m_i$, and evaluates the odd part divided by $y$ at six distinct abscissas away from torsion. This is an invertible coordinate change by degree five. Three extra evaluations check interpolation. Exact bracket division in each exterior pair, contraction of the three bivectors and modular elimination give

| Shifts relative to $O$ | Fourth point | Rank |
|---|---|---:|
| $P,Q$ | $iP+jQ$ with $(i,j)=(0,2),(0,3),(1,1),(1,2),(2,2),(3,6)$ | 343 in each case |
| $P,2P$ | $3P$ or $4P$ | 343 in each case |
| $P,Q$ | $-P$ | 252 |

The six representatives cover the 46 noncollinear choices by reordering and renormalizing a noncollinear triple. For cyclic configurations the complement is a three-set on an affine seven-line. Normalize two points to $0,1$ and permute, giving the two classes of arithmetic progressions and nonprogressions, represented by the displayed complementary four-sets.

**Why this gives a finite characteristic-zero exceptional set.** Dependence is intrinsic under basis and nonzero function scalings. The good model, ordered level and the evaluation points lift over an unramified local extension by smoothness and étaleness of seven-torsion. All displayed denominators are units at the sample, so the full minors remain nonzero on a characteristic-zero lift. The primitive Weil-pairing components of the ordered level moduli are geometrically irreducible by the connected upper half-plane uniformization of $X(7)$ and are permuted transitively by cyclotomic conjugation. The construction uses only rational operations on the ordered points. A nonzero minor on one component therefore gives a generically nonzero determinant on each. Cyclic data also follow by forgetting the second basis point. On each modular curve its zero set plus the finitely many chart exceptions is finite. The antipodal control shows why an arbitrary ordering can be uninformative. This proves finiteness of possible moduli, with **no claim of emptiness**. Computing their common factors and checking the even component is still necessary.

### 1.5 Q4 · Explicit simple positivity through order nine

**PROVED-FULL [theorem | unchecked | class].** For the [literal definitions](../../statements_only/statements_only/SkolemProblem.lean#L47-L57) the claim is both [weak endpoint predicates](../../statements_only/statements_only/SkolemProblem.lean#L124-L130) for every $k\le9$ at [the sevenfold cutoff](../../statements_only/statements_only/SkolemProblem.lean#L166-L179). This extends [the order-five calculation and §3 question](carbon_w20_paid2_erh384_bridge_and_skolem_row32.md#L109-L171). The qualitative order-nine result is classical [Ouaknine–Worrell](https://arxiv.org/abs/1309.1550). The issue here is the explicit budget.

**A local one-variable inequality.** Write $F=k!$ or $N!$, $B=H+1$ or $M+1$ respectively, $h_2=h/\log2$, $P=((2F)^{F+1})!$, $G_d=2^{10(d+1)^2}$ and
\[
 W=2^{10^4(F+1)^4}(2B)^{10(F+1)},\qquad \ell_n=\log_2(2n).
\]
Take $L\ge W$, $[E:\mathbb Q]\le4F$, $W^{-1}\le h_2(\omega)\le W$, $|\omega|_v=1$ in the extension of the usual real or $p$-adic absolute value, and $\mathrm Nv\le W$ if finite. If $0\ne P_n\in E[X]$ has degree at most $2L$ and affine coefficient height at most $L^2\ell_n$, then
\[
 n\ge L^{1000}\Longrightarrow
                  |P_n(\omega^n)|_v\ge\exp(-L^{200}\ell_n^2)>0. \tag{7}
\]
The roots $\beta$ have degree over $\mathbb Q$ and joint field degree $[E(\beta):\mathbb Q]\le L^3$, with height at most $L^3\ell_n$ by the polynomial height bound. A hit forces $n\le L^4\ell_n$. The leading coefficient costs at most $L^3\ell_n$ in negative log. At infinity use [Matveev as stated by Bilu, Theorem 2.8, pp. 7–8](https://arxiv.org/pdf/2501.16290v2) on $n\log\omega-\log\beta-2m\log(-1)$ with $|2m|\le n+2$ for nearby nonzero roots. The three heights in the product may be taken $O(W+1),O(L^3\ell_n),O(1)$ before degree factors. The displayed degree and logarithmic factors give less than $L^{60}\ell_n^2$ per root. A multiplicative error below $1/2$ controls the chosen logarithm by twice its modulus, and $|\beta|\ge1/2$ for nearby targets.

At a finite place, if $\beta\notin E_v$, take a different local conjugate $\beta'$. Then $|\omega^n-\beta|_v\ge|\beta-\beta'|_v$ and Liouville in degree at most $L^6$ costs at most $L^{10}\ell_n$. Otherwise the completion of $E(\beta)$ at that place is exactly $E_v$. For a unit target apply [Yu as stated by Alvarado et al., Theorem 3.1, §§3.2–3.4](https://arxiv.org/pdf/1903.00977v5) to $\omega^n/\beta$. After the possible quadratic roots-of-unity extension the global degree is at most $2L^3$ and residue size at most $W^2$. In their notation $a^{(1)}\le32,\ c^{(1)}\le2190$, the two modified heights are at most $2L^3\ell_n$, $k_2<10^7$, $k_3\le W^2(4L^3)^4\log(2L^3)$ and $k_4\le 4L^3$. Inserting the conversion to $|\cdot|_v$ still costs less than $L^{80}\ell_n^2$. Nonunits or zero are immediate at finite places. Summing over at most $2L$ roots gives (7). Taking the full global degree in the exponent of the residue size would lose the required polynomial dependence on input height.

**Passage to phases.** Use the forward coefficients for positivity. After grouping torsion quotients on $n=Pm+r$, retain unraised roots. The [confluent determinant and gap estimates](astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L130-L142) bound coefficient heights by $W$. The log modulus gap to a strictly smaller term is at least $W^{-1}$ by the norm of the difference of squared moduli, or by value-group spacing at a finite place. At the chosen complex embedding write $\rho$ for the top modulus and $E=K(\rho)$ for the degree-$\le2F$ extension of the splitting field. All torsion in this field has order at most $8F^2$ by $\varphi(j)^2\ge j/2$, dividing $P$ for $k\ge2$. The torus of a residue is therefore the translate given by multiplicative relations modulo torsion of the unraised phases. The [elementary height gap and lattice packing](../wave-17/astra_w17_41file_deep_reduction_web.md#L19-L29) give $h_2(\eta)\ge1/G_{2F}$ for nontorsion elements. Since $h_2(\alpha_i/\rho)\le2\log_2 B$, a primitive relation of corank one has entries at most $(1+4tG_{2F}\log_2 B)^t<W$ by choosing independent columns of maximal volume and packing the index in their parallelepiped. A rank-one group has primitive generator exponents bounded by $2G_{2F}\log_2 B$.

On a nonempty residue, write the normalized real dominant expression as
\[
 f=c+\sum_{i=1}^t(c_i z_i+\bar c_i/z_i),\qquad z_i=\eta_i^n.
\]
Characters are distinct on the residue after grouping. A negative minimum is dealt with below. A nonnegative minimum with no tail needs no estimate. Otherwise Haar averaging gives $c>0$ since the function is nonzero. A tail leaves at most eight dominant roots, so $1+2t\le8$ and $t\le3$. Write $X_i=2\Re(c_i z_i)$, $Y_i=i(c_i z_i-\bar c_i/z_i)$, $A_i=2|c_i|$, $S=c+\sum A_i$.

* A constant dominant expression is immediate by Liouville. In rank one write $\eta_i=\zeta_i\omega^{a_i}$. On the residue this is a nonnegative circle polynomial, hence a Fejér–Riesz square. Clear its negative powers and apply (7) directly to the original Laurent coefficients. Distinct characters ensure nonvanishing as a polynomial, width $\le2W$, height $\le W^2$, without adjoining a spectral factor.
* If $z_j$ is free, minimizing it first gives $f\ge A_j+X_j$. Then $|c_jz_j^2-\bar c_j|^2=Y_j^2\le2A_j f$. Use (7) on this quadratic. This treats independent coordinates and relations omitting a coordinate.
* For three characters of rank two with full-support primitive relation $m$, choose $j$ of largest $|m_j|$, put $\lambda_i=m_i/m_j$ for $i=p,q$ the other indices. Along $e_i-\lambda_i e_j$ the second derivative has absolute value at most $S$. Taylor's inequality on the whole tangent line and $f\ge0$ give $|Y_i-\lambda_iY_j|\le\sqrt{2Sf}$. Define
\[
 D_i(X)=A_i^2-\lambda_i^2(A_j^2-X^2),\qquad
 R(X)=((c+X)^2-D_p(X)-D_q(X))^2-4D_p(X)D_q(X).
\]
At $X=X_j$, $|D_i-X_i^2|\le2S\sqrt{2Sf}$. Replacing the $D_i$ by $X_i^2$ yields four signed factors, one $f$, the others bounded by $2S$. Along the replacements the two partial derivatives are bounded by $10S^2$. Thus
\[
                 |R(X_j)|\le 2^{10}S^4\sqrt{f/S}.
\]
At infinity each of the four formal factors $c+X\pm\sqrt{D_p}\pm\sqrt{D_q}$ has constant term $c>0$ since $\sqrt{D_i}=|\lambda_i|X+O(X^{-1})$. The product is nonzero even at leading cancellation. Consequently $Z^4R(c_j Z+\bar c_j/Z)$ is a nonzero polynomial of degree at most eight, in $E$ since only $A_i^2$ occurs. The formula and the relation bounds give height below $W^2$. Apply (7).

In each case $S$ and $1/S$ are bounded by $\exp(W^2)$ by the single-embedding height bounds. For $n\ge W^{1000}$ the resulting $f/S$ is at least $\exp(-W^{210}\ell_n^2)>\exp(-\delta n/2)$ for the gap $\delta\ge W^{-1}$. The normalized tail costs at most $\exp(W^3-\delta n)$, strictly smaller even after division by $S$. Thus there are no late negative terms on these residues.

**Negative minima and literal inequalities.** Use only the unconditional return argument [Wave 17 §1.3 steps 1–3](../wave-17/astra_w17_41file_deep_reduction_web.md#L48-L56). For $b=k!+H+490$ the exact character lattice of $\eta^P$ has generators of degree cost at most $T_2(b^5)$ by packing. Full real sign projection starting with $T_2(b^6)$ bounds a negative margin and a box radius around a minimizer, as in step 2 there. The translated product of powers of $(1+\Re(z_i\bar z_{*i}))/2$ has coefficient mass one and positive constant average on the orbit closure. Geometric sums and Liouville for each nonkernel frequency give a visit in every block of $<T_4(b^{12})$ consecutive progression indices. Start beyond both that argument's tail threshold and $W^{1000}<2^{b^9}<T_3(b)$. Since $P\le T_2(b^3)$, a negative occurs below $T_7(b)$ and arbitrarily late. Such a residue precludes eventual nonnegativity and precludes a nonnegative test through the inclusive cutoff. All other residues have nonnegative tails from the cutoff onward. Zero input and orders zero or one are immediate by the recurrence and parity.

#### Height-dependent repair for every $k\le5$

**PROVED-FULL [theorem | unchecked | class].** *The discrete audit at 5691b9c* *(private archive)* is correct. Discard [the immediate $m=1$ inference](carbon_w20_paid2_erh384_bridge_and_skolem_row32.md#L132). Here is an independent repair with natural logarithms, including the equality case.

Let $d$ be the splitting degree, $D=(k+2)^6,\ B=H+1\ge2$. In the three-character case use the unraised representative $\alpha_0$ of the constant group and one other root $\alpha_1$, so $\gamma=\alpha_1/\alpha_0$ has modulus one, is nontorsion and belongs to the splitting field. In the ordinary simple Vandermonde system the $k$ roots have house at most $B$. The determinant and replacement minors are integral with house at most $k! B^{k(k-1)/2+1}$. Grouping multiplies terms only by torsion twists and costs a factor at most $k$. In the real normalized expression $a_0+2\Re(a_1\gamma^n)$ the common phase $\alpha_0^n/\rho^n$ is constant on the residue, has modulus one and cancels from the ratios of coefficients. Thus at tangency $a_0=2|a_1|>0$ the target $z_0=-2\bar a_1/a_0$ is in the splitting field, as it is minus twice the inverse-character coefficient divided by the constant coefficient. Its projective pair of integral numerators has house at most $2k k! B^{k(k-1)/2+1}\le B^{3D}$. Hence $h(z_0)\le3D\log B$, with no exponent $P$ in this cost.

For a nontorsion number $\gamma$ of degree at most $d$ one has $h(\gamma)>1/G_d$ even in natural logs. Otherwise its first $G_d$ powers are distinct of height at most one and degree at most $d$. By Mahler measure the primitive minimal polynomials have coefficients bounded by $(2e_{\rm Euler})^d<6^d$, and counting roots gives at most $d^2(2\cdot6^d+1)^{d+1}<G_d$. For **every** exact hit, therefore,
\[
       n=Pm+r,\quad \gamma^n=z_0
       \quad\Longrightarrow\quad n\le3D G_d\log(H+1).
\]
There is no lower bound on $P$ relative to arbitrary $\log B$ at fixed order. For a near hit after this height-dependent threshold the principal three-log form $n\log\gamma-\log z_0-2m'\log(-1)$ is nonzero. In [Batch C C6 L333–346](astra63_w20_intake5_batch_c_p1_analysis_and_sums.md#L333-L346) one can take $A=2^{100F^4}B^{100FD}$. Directly, the degree is $\le F$, the heights are bounded by $2\log B,3D\log B,0$, and the principal log moduli by $\pi$. With $4n$ as coefficient bound the three-log constant $18\cdot4!\,3^4 32^5F^2\log(6F)\log(4n)$ times $A^4,A^8\log(2n),4$ is below $A^{24}\log^2(2n)$. For distance $\le1/2$ convert back at cost two, otherwise use $1/2$. Thus for $n\ge A^{1000}$ the leading value $|a_1||\gamma^n-z_0|^2$ exceeds $\exp(-A^{30}\log^2(2n))$, using the determinant lower bound. The normalized tail is at most $\exp(A^2-n B^{-3F})$, smaller there by monotonicity of $n/\log^2(2n)$. The exact-hit bound and $A^{1000}$ fit $2^{(F+H+490)^9}$ for $2\le k\le5$ by taking binary logs.

For these orders a nonnegative top function with a tail has at most one nonconstant pair by the character count. The single positive constant and strict positive minimum cases also follow from (7), while negative minima use the return block. Thus no low-order case relies on immediate domination from $m=1$. For $6\le k\le9$ the proof above uses (7) and the tangent-direction determinant independently. The verifier also builds actual forward integer recurrences of each of these four orders with phases $\eta=(3+4i)/5,\xi=(5+12i)/13$. At 6 and 7 use $65^n(4+2\Re(\eta^n+\xi^n))-1$, at 8 and 9 use $65^n|1+\eta^n+\xi^n|^2-1$, subtracting $2^n$ for the odd orders. The extra pair is $65\eta\bar\xi=63-16i$. These checks exercise the separable and full-relation cases, and carry no universal force.

### 1.6 Q4 · A zero class in every order

**PROVED-FULL [theorem | unchecked | class].** For [the reverse evaluator and its zero predicates](../../statements_only/statements_only/SkolemProblem.lean#L20-L43) reverse the coefficients, shift $N$ to kill zero roots and group as above to obtain $\sum_i Q_i(n)\alpha_i^n$ up to a fixed determinant on each residue. Suppose every nonempty residue has some place at which the ratios among the maximal-modulus terms generate rank at most one modulo torsion. This includes every residue of total ratio rank at most two, since some place detects any nontorsion element and its kernel loses a rank. Finite separating places can be taken over primes dividing the nonzero trailing coefficient after removing zero roots, so $\mathrm Nv\le B^F$. At other primes all bases are units and a full rank-one tie can be handled at infinity.

Divide by a largest base and clear a common Laurent monomial in a generator $\omega^n$. The exponents have absolute value at most $W$ by the same height gap, and after grouping the coefficient polynomials have height at most $W^2\ell_n$ at $n$. At least one is nonzero for $n\ge W^{1000}$ by the coefficient root bound. Apply (7), or Liouville to the singleton. Smaller moduli decay exponentially and cannot cancel. For $N\ge5$, $10^4(F+1)^4\cdot1000+10^4(F+1)<T_3(2N+F+440)$ and $10^4(F+1)<P$. Hence
\[
 W^{1000}<T_4(2N+F+440)(M+1)^P .
\]
This fits [L94–114](../../statements_only/statements_only/SkolemProblem.lean#L94-L114) with the shift and one more period to spare. Empty residues recur identically. This yields a witness $\le$ the printed bound when needed and periodicity on both indices strictly above it. Lower orders use [the order-four proof](carbon_w20_paid2_erh384_bridge_and_skolem_row32.md#L109-L146).

For five terms at infinity, up to three maximal groups give rank at most one by conjugation. Four or five with no smaller term have a separating place with at most two maxima. Indeed the conjugate pairs have common product up to torsion, and a real group if present squares to it up to torsion. At an imbalance at most one from each pair can be maximal. Thus it remains to consider
\[
 a\alpha^n+\bar a\bar\alpha^n+b\beta^n+\bar b\bar\beta^n+c\gamma^n=0,
 \quad |\alpha|=|\beta|>|\gamma|.
\]
All five slots are simple. A permutation of $\alpha\bar\alpha=\beta\bar\beta$ involving the smaller root is impossible by modulus. A different pairing would force torsion. Galois symmetry therefore fixes $\gamma$ and the common product, both integers. Put $x=\beta/\bar\alpha,\ y=\bar\beta/\bar\alpha,\ z=\gamma/\bar\alpha$. The equation is
\[
 D(x^n,y^n)=-cz^n,\qquad D(X,Y)=aXY+bX+\bar bY+\bar a .
\]
For $|a|=|b|$ factor as $(aX+\bar b)(Y+b/a)$ and apply (7) twice. Otherwise, in the remaining case with at least three maxima everywhere, write the four centred log moduli as $u,-u,v,-v$. Necessarily $|u|=|v|$, so $x,y$ have disjoint finite valuation supports. Both are nontorsion and infinite-place units, hence both supports are nonempty and the two are independent. The unequal-amplitude case is priced in §2.4.

### 1.7 Q5 · Three literal height and count slices

**PROVED-FULL [theorem | unchecked | class].** In [EffectiveRoth L12–20](../../statements_only/statements_only/EffectiveRoth.lean#L12-L20) put $u=n+1$, $e=\deg f$, $L=\|f\|_1$, $\mu=2+1/u$, $J=\lfloor\log_2(eu)\rfloor+2$, $b=2^{64}u^6J^5$, $T=2^b(1+\log L)$. Quadratics follow from [R2 (25)](astra63_w20_effective_subspace_r2_formula15_and_4file_chain.md#L235-L247), forcing $\log y\le6u(1+\log L)$ on failure.

For $\beta=\sqrt[3]2$ apply [Voutier, Theorem 2.1, p.266](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.586.pdf) to $4\beta/5$ with $128,125,d=1$. The exponent
\[
 \nu=2+\frac{1.822}{\log((253+80\sqrt{10})/3)-0.911}<2.4321=v
\]
and denominator constant $128\cdot10^{40\nu}$ yield $|\beta-p/q|>10^{-102}|q|^{-v}$ after transfer. The verifier proves the strict exponent inequality by rational Taylor bounds. In the following table $b$ is exact.

| $n$ | $b$ at $X^3-2$ | $\mu-v$ | Sufficient $\log y$ from this measure |
|---:|---:|---:|---|
| 0 | 4482558809911421042688 | $5679/10000$ | $>414$ |
| 1 | 1208925819614629174706176 | $679/10000$ | $>3459$ |
| 2 | 42023988842919572275200000 | $-2963/30000$ | No coprime tail follows |

At $n=2$ apply the measure to the reduced denominator $y/\gcd(x,y)$. The full region
\[
 \log\gcd(x,y)\ \ge\ (2963/72963)\log y+(1020000/24321)\log10
\]
is closed, including equality.

In fact every real generator $\alpha$ of this cubic field is $(A\beta+B)/(C\beta+D)$ for an integral matrix of maximum norm $M\le12L$. The three embedding rows of $(1,\beta,\alpha,\alpha\beta)$ have rank three, since otherwise $\alpha,\alpha\beta$ would both lie in the span of $1,\beta$ and $\alpha$ would be rational. Signed minors give a rational projective kernel by permutation equivariance. The determinant height is at most $\log6+3h(\alpha)+3h(\beta)\le\log(12L)$ by Mahler measure, so use a primitive representative. Irrationality forces nonsingularity. For error at most one put $q=Ay-Cx,\ p=Dx-By$. Then $|q|\le M(L+3)y$ and $|q\beta-p|=y|C\beta+D||\alpha-x/y|$. If $q=0$, $|p|\ge1$. Else the measure gives an error $>10^{-107}L^{-4} y^{-v}$. Thus all such generators meet both first indices.

For every $u$, the irreducible $b_0X^3-(b_0+1)$ with integer $b_0\ge e_{\rm Euler}^{4u}$ gives another infinite family. Two consecutive positive integers cannot both be cubes. In Voutier's formula $d=0$, denominator $2\log(\sqrt{b_0+1}+\sqrt{b_0})-0.911>4u$, whence $\nu<2+1/(2u)$ and $c_1<10^{100}(b_0+1)$. The printed multiplier absorbs this cost at that index.

**Runge slice [theorem | unchecked | class].** For the general [plane](../../statements_only/statements_only/EffectiveMordell.lean#L47-L52) and [sharp plane and integral](../../statements_only/statements_only/EffectiveMordellSharp.lean#L73-L111) inequalities let the absolutely irreducible equation have actual degree $D\ge2$, individual coefficient heights $\le H$, and $r$ distinct irreducible ground factors at infinity. Let $T_0$ contain the infinite places and have cardinality $<r$. Set $h_*=\max(h(x),h(y))$ and $J_0=\sum_{v\notin T_0}n_v\log\max(1,|x|_v,|y|_v)$ with absolute weights. Then
\[
                 h_*\le D^{48}(1+H)+4D^4 J_0 .
\]
In particular $J_0\le h_* /(8D^4)$ implies $h_*\le D^{49}(1+H)$, inside the printed budgets. This includes integral inputs with $T_0=S\cup S_\infty$ meeting the factor condition. For the sharp general plane exponent the coefficient ratio is at most $D^{49-2^{420}}$.

Choose a shear $X=x+j y,\ Y=y$, $0\le j\le D$, making the equation monic in $Y$ after division. Put $q(T,Z)=T^DG(T^{-1},Z/T)$ in these coordinates and $N=(D-1)(D-2)/2+1$. Lift each primary factor and its complement $A_{i,0}B_{i,0}=q(0,Z)$ to monic coprime factors modulo $T^N$. Choose a nonzero scalar polynomial $V_i(T)$ of degree $<N$ so $W_i=B_iV_i\bmod T^N$ has total degree at most $N$. There are at most $\sum_{j=2}^{D-1}(j-1)=N-1$ forbidden coefficients. By the first nonzero coefficient of $V_i$ and monicity of the nonconstant complement, $U_i=X^NW_i(1/X,Y/X)$ is nonconstant with $Y$-degree $<D$. Since $A_iW_i-V_i q=T^NR_i$, one has $A_i U_i=R_i$ on the curve in the reciprocal chart.

Here are bounds for this construction. Write $B=D+2$. At each place use $\lambda_v\ge1$ the maximum of $B^{[v\mid\infty]}$, the coefficients of $q$, all primary and complementary factors at zero, and inverse Sylvester entries for the complementary and pairwise coprime tests. Then $\Lambda=\sum n_v\log\lambda_v\le B^9(1+H)$. Indeed the shear and common division cost at most $2B^2(1+H)$ in simultaneous affine height by expanding the binomials and using the product formula. Monic factor norms cost at most $2^D\sqrt{D+1}$ times the original sup norm at infinity and no extra factor elsewhere. Inverse entries use minors of size $\le D$ and one resultant denominator per pair, with at most $B^2$ pairs. The adjugate and determinant expansions give the displayed loose bound.

At positive order $j$ both lifts have coefficient bounds $\lambda_v^{6(2j-1)}$. Each convolution of earlier positive orders saves six powers for the sums and inverse Sylvester step since $j\le B^2$ and the degrees are $\le D$. Maximal minors of the constraint matrix use fewer than $B^2$ entries per product, giving exponents $13B^4,15B^4,18B^4$ for $V_i,W_i,R_i$ respectively. At $|X|_v>\lambda_v^{30B^4}$ the monic root bound gives $|Y/X|_v\le\lambda_v^4$. Pairwise Bézout identities at zero force at most one $A_{i,0}$ below $\lambda_v^{-6B}$ there, and positive $T$ orders change this by less than half the threshold at infinity or strictly less at finite places. Select an index missed at every large place of $T_0$. Use $R_i/A_i$ there. For smaller $X$, monicity bounds $|Y|_v\le\lambda_v^4\max(1,|X|_v)$ by total degree. Outside $T_0$ evaluate $U_i$ directly. Thus $h(U_i(P))\le50B^6\Lambda+NJ_0$. The resultant in $Y$ with $U_i-U_i(P)$ is nonzero by irreducibility. Its Sylvester matrix has size $\le2D$. The coordinate root bound, the monic equation for $Y$ and inverse shear cost at most $200B^8\Lambda+4D^4J_0$ in total, and $200B^{17}<D^{48}$. This proves the slice. The separate `PlaneGenus` equivalence in [L101–107](../../statements_only/statements_only/EffectiveMordell.lean#L101-L107) is not a height comparison.

**Low rank [theorem | unchecked | class].** For [UniformMordellCount L12–19,62–71](../../statements_only/statements_only/UniformMordellCount.lean#L62-L71) write $\mathcal J(G)(b)=G^{\circ G^{\circ99}(b)}(b),\ U=\mathcal J^{16}(b\mapsto\operatorname{ack}(4b+21,b+5))$. With a base point unless the count is zero, assume the Abel–Jacobi differences generate rank $\le g-3$. Apply [Katz–Rabinoff–Zureick-Brown, Theorem 5.1 and Definition 4.3](https://arxiv.org/pdf/1504.00694) over a completion above 3. One gets
\[
 \#C(F)\le(5qg+6g-2q-8)N_3(1/e_v,2g-1)
 \le4(g+d)^2(5\cdot3^d g+6g).
\]
Indeed $q\le3^d,\ e_v\le d$ and $n-(2g-1)>d\log_3 n$ for $n\ge4(g+d)^2$ by monotonicity. This fits the seed already. At $g=3,d=1$, the last failing integer is six, giving $49\cdot7=343$, exactly $7/10$ of 490.

### 1.8 Q6 · Independent audit and repair of the genus-two constant

**PROVED-FULL [implication | independent_audit | class].** The [Seat 8 theorem at 713ca43](carbon_w20_ultrab_seat8_kausz_bmy_es_bc_and_hodge_deductions.md#L37-L54) has the right stable divisor and absolute Thomae normalization. Its subsequent arithmetic identity inverts the constant. Here is a derivation in [the actual HC norm](../../statements_only/statements_only/HeightConjecture.lean#L196-L205).

Write $Y=2y+Q$, $\Delta_L=2^{-12}\mathrm{disc}_6(4P+Q^2)$ and $\Xi=\Delta_L(dx/Y\wedge x\,dx/Y)^{10}$. Under a fractional linear substitution with matrix $M$ and $Y=uY'/(cx'+d)^3$, the transformed discriminant multiplier is $(\det M)^{30}u^{-20}$ and the old wedge is $(\det M)^3u^{-2}$ times the new. For a generic double collision $(x^2-t)P_4$ the order is one and the basis extends. At a separating collision with three roots scaled by $t^2$, the discriminant has order 12. The stable basis $t\,dx/Y,x\,dx/Y$ subtracts 10 and the ramified double-cover node has thickness one. These give $\Delta_0+2\Delta_1$. There is no vertical component. Over 2 use $y^2+y=x^5$ with $\Delta_L=5^5$ and smooth infinity $v^2+u^3v=u$. At 3 and 5 use $y^2=x^6+x+2$. Its resultant gives $\Delta_L=-2^8(6^6\cdot2^5-5^5)=-381405952\equiv3\pmod5$ and is a unit at 3. For the remaining odd primes one can use $y^2=x^5-1$. Independently, $y^2=x^5-x$ works at every odd prime since its quintic discriminant is $-256$ and $\Delta_L=-2^{16}$. The differential bases are integral generators on these smooth fibres. Since the stable stack is regular with geometrically irreducible fibres these unit tests determine the vertical orders, including $e_2=e_3=0$. Pullback counts geometric nodes after strict henselization, multiplying by thickness.

For $P_0=\det\Pi_1,\ Y_\infty=\Im\Omega,\ \Theta=\prod_{\rm even}\theta[\varepsilon]^2$, Thomae with the full $a$-periods for $dx/Y,x\,dx/Y$ gives the factor $(2\pi)^{-20}$ times the binary discriminant. Each branch pair occurs together in four partitions into triples, yielding precisely the squared difference after taking the required powers. Thus
\[
 |\Theta|=2^{-8}\pi^{-20}|P_0|^{10}|\Delta_L|,\qquad
 \|\Xi\|=2^8\pi^{20}(\det Y_\infty)^5|\Theta|.
\]
The second equality follows immediately from the Euclidean squared determinant norm $|P_0|^2\det Y_\infty$. With $D=[F:\mathbb Q]$ and $h=h_{\rm SI}(J(C))$, the stable Picard differential lattice, product formula and [DegreeIsStable](../../statements_only/statements_only/HeightConjecture.lean#L284-L309) give, under the indicated HC identification,
\[
 \delta\le\frac{\sum_{\mathfrak P}(\delta_0+2\delta_1)_{\mathfrak P}\log N\mathfrak P}{[E:F]}
       =10Dh+\sum_\sigma\log\|\Xi_\sigma\|.
\]
Indeed the degree subtracts the log norm, so recovering the finite term adds it. The norm correction can be positive, as proved in §4.2.

For an upper bound use Siegel reduction $2|y_{12}|\le y_1\le y_2$, $y_1\ge\sqrt3/2$. Decouple with the diagonal half-form. In each coordinate the ten squared characteristics give twelve unshifted sums bounded by $1.6$ and eight half-shifted sums bounded by $2.2 e^{-\pi y/8}$. For example $z=e^{-\pi\sqrt3/4}<0.26$ gives bounds $1+2z/(1-z^3)$ and $2/(1-z^2)$ after factoring the first term. Maximizing $y^5e^{-\pi y}$ gives $(5/(\pi e))^5<0.6^5$. Hence
\[
 \log\|\Xi\|\le\log[2^8\pi^{20}(1.6^{12}2.2^8\,0.6^5)^2]<50 .
\]

**Exact repair [implication | unchecked | class].** Put $B_0=\Delta+\sum_{\nu_\ell\ne0}N_\ell$. Smooth reduction implies good reduction of the Jacobian. The [HC quantifiers](../../statements_only/statements_only/HeightConjecture.lean#L217-L230) at dimension two alone and $n'=10n+9$ now yield the desired slope with intercept $10d\,\operatorname{ack}(28,10n+d+16)+50d$. Instead apply full HC at dimension four to $J(C)^2$ with $n'=5n+4$. The height is $2h$ by product exterior differentials, Fubini and the product lattice. Use the same good support. Then
\[
 2h\le (2+1/[5(n+1)])B_0/D+\operatorname{ack}(28,5n+D+13),
\]
\[
 \delta\le (10+\varepsilon)B_0+
 5D\,\operatorname{ack}(28,5n+D+13)+50D
 \le (10+\varepsilon)B_0+10d\,\operatorname{ack}(28,10n+d+16).
\]
The last step uses monotonicity, $D\le d$ and the smaller Ackermann value already exceeding ten. This proves the **implication** from full HC at the requested $A_2$, including $n=0$. HC itself has not been assumed true unconditionally. Products $J^r$ give the second argument $2r+\lceil10(n+1)/r\rceil+D+4$.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.1 Q1 · Pricing 383.01, Fields and OA-08

**CONDITIONAL [implication | unchecked | class] [trusted_external_import | openai/math@0a7d702b | EffectiveABC.log_radical_bound, explicit_abc_bound, optimal_multiplier, primrec_optimum].** Use *L18–31,57–103* *(pinned Tier-1 external import)*. Put $U_j=T_3(50j+\log_2 3)$. Computing from the nested definitions gives multiplier $3^{U_{64000(n+3)}}$. Direct radical saving permits $j=\max(128001,64000N)$, taking $\eta=64000/j$ to respect $\eta<1/2$. At 99 the indices are $6528000,6464000$, respectively. For the $1/100$ deficit alone the corresponding index is $6400000$. At the requested exponent the **log-height** comparison is
\[
 \frac{U_{6464000}}{L_{99}}
 =\frac{T_3(323200000+\log_2 3)}{(\log2)T_2(1278)}.
\]
The direct cutoff exceeds even the upper end of §1.1 in log heights. With [Batch D D1 L120–126](astra63_w20_intake6_batch_d_p1_tensors_and_effectiveness.md#L120-L126), compute the maximizing triple for each fixed exponent and compare its powered ratio $v_1/v_2$ with $K_n^{n+1}$ by integer comparison. This is a different quantifier reduction from §1.1. Neither supplies a proof of every comparison. The promotion test is to eliminate the remaining arithmetic triples in §1.1.

**A field transfer.** Let $w=x$, the [R11 normalized anharmonic map](astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_and_tower3.md#L188-L202), or
\[
 w=\frac{d^d}{p^p q^q}x^p(1-x)^q,\qquad d=p+q\le6,\quad p,q\ge1
\]
with $d=1,6$ in the first two cases. Assume $w$ has a rational positive power. Then some $w^m\in\mathbb Q$ has $m\le4b\sqrt{1+2\log_2 b}$ for $b=[\mathbb Q(x):\mathbb Q]$. To see this for $w\ne0$, write $w=\rho\zeta$ with $\rho>0$ and take a cyclotomic $T$ containing $\zeta$ and the roots of unity of the given power. Then $T(\rho)/T$ is cyclic of degree $l$ with $\rho^l\in T$. Its conjugates are real by central complex conjugation and differ by roots of unity, giving $\rho^{2l}\in\mathbb Q$. Now $\xi=\zeta^{2l}\in T\cap\mathbb Q(w)$, so $l\varphi(f)\le b$ for $f=\operatorname{ord}\xi$. With $k$ distinct prime factors of $f>1$, $k\le1+\log_2 b$ and
$f/\varphi(f)\le2\prod_{i=1}^{k-1}(1+1/(2i))\le2\sqrt{2k-1}$ by squaring and telescoping. Use $m=2lf$, also valid when $f=1$.

For the monomial map the contact equation $d^d X^p(Y-X)^q-p^p q^qY^d$ has a double root at $p/d$. Remove one primitive linear factor. Its integral quotient of degree $d-1$ still detects every root, with sum norm at most $d$ times the original by division with slope $p/d<1$. Outside primes dividing the two constants all additional contacts are detected this way. With absolute heights this gives
\[
 |h(w)-dh(x)|\le d\log(2d),\quad
 R_F(w)\le R_F(x)+(d-1)h(x)+5d\log(2d).
\]
For the lower bound use $|1-x|=|x|$ above one at finite places and $|1-x|\ge|x|/2$ above two at infinity. Powering adds a geometric-sum contact of degree $m-1$. With $e=dm,\ j=\max(128001,64000eN)$ apply the rational bound at saving $64000/j$ to $w^m$, moving among the three marks for rational signs. The ascent of $R+\delta$ uses the different inequality $d_w\ge e_w-1$. The coefficient left over is at least $(1-1/(eN))e-(e-1)=1-1/N$. Combining the errors, including the cases $w^m=0,1$ by height alone, yields
\[
 h(x)\le \alpha(R_F+\delta_F)+2(U_j+20e\log(2e)).
\]
The F1 tower argument $((b+3)!)^{80(b+1)}N^{b+1}$ exceeds $50j+3$ using $e\le24b\sqrt{1+2\log_2 b}$. This covers F1 in this class for every index. Real roots of $x(1-x)^2=M$ for positive odd $M$ give an additional cubic family. An integer root would make $M$ even. The trace is 2, impossible for an irrational real cubic with rational positive power since its cube would be rational by taking norms. The normalized monomial is rational. F2 follows at ambient degree $a$, and Relative R at relative degree $a$, whenever
\[
           160\log_2((a+3)!)+2\log_2 N\ge50j+2.
\]
For rational $x,n=99$ this holds for $a\ge131072$ since $160\cdot2^{17}(17-1.5)=325058560>323200002$. The universal low-degree case remains.

**Reduced OA-08 objectives [implication | unchecked | class] [trusted_external_import] EV.** Use the *ATG note at c20a370* *(private archive)*, [R11 §§1.1–1.3](astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_and_tower3.md#L9-L87) and [the original allocation](astra63_w20_hostile_audit_openai_math_382_384_0a7d702.md#L98-L110). Retain $r\ge5$ odd, $t=r^4,\ U=(t^2-t+1)^3,\ V=t^2(t-1)^2,\ z=U/V$, and $P,S$ there. The full product still uses 17 marks, $\eta=1/384,C_0=-6$. For the split minimum the plus branch suffices, freeing the separate bonus $\Delta(t+2)$, where $\Delta(a)=\log|a|-\log\operatorname{rad}|a|$. Delete $t+2$ from $P$ and $36U-343V$ from $S$. This gives a 16-mark variant retaining both $D_j$, $G_j$ and cube bases. For 11 marks delete also $\prod_j D_j T_{j,2}T_{j,-4}$ upstairs and
\[
 (4U-125V)(16U^2-52504UV+389017V^2)(16U^2-23224UV-12167V^2)
\]
from $S_{16}$. This retains the split loss, both prime starts with the common $C$ charged once, the input repeat and both $G_j$ losses. The divisibilities and exact count $\log\operatorname{rad}|tS_i|$ follow by cancelling in the R11 pullback identities with all branch marks retained.

The four removed factors have 2-orders $2,2,4,4$ at odd fourth powers and are units at 5 and 17 by residue reduction. The omitted factors of $P$ are odd and do not remove those two primes from the support. Drop the credit at 3. Thus from $g_0=2^{29}3\cdot5\cdot17$ the credits remaining are at least $g_0/12,g_0/(12\cdot1024)$. Since $V/U<1/(625\cdot624)$ the removed factors exceed $35U,3U,15U^2,15U^2$. From $S<255g_0 U^{15}$ it follows that
\[
 \Delta(rP_i)<\log r+(i-2)h(z)-N^{(1)}+\log C_i,\quad
 C_{16}=255\cdot12/35<88,\quad C_{11}=255\cdot12\cdot1024/(35\cdot3\cdot15^2)<133.
\]
Both fit the EV prescribed constant $-5$ at $\eta=1/384$, giving $\Delta(rP_i)<17\log r/16$ off a computable finite cut since $h(z)\le24\log r$. For the full product from 16 marks require additionally $\log((t+2)/\prod_{\ell\mid t+2,\ \ell\nmid rP_{16}}\ell)\le\log r/100$ and use $\eta=7/3200$. This is exactly the incremental loss with overlaps. Pricing the exceptional rational points and transferring to unrestricted abc remain distinct steps.

### 2.2 Q2 · Effective finite decision at the actual Row 18 threshold

**CONDITIONAL [implication | unchecked | universal] [trusted_external_import] EV.** This uses the [R1 flat-graph support and arithmetic comparisons](astra63_w20_effective_subspace_row18_allrank_descent.md#L63-L115) and [R2 polynomial kernel](astra63_w20_effective_subspace_r2_formula15_and_4file_chain.md#L36-L117), pending independent audit. For [Row 18 L20–68](../../statements_only/statements_only/EffectiveSubspace.lean#L20-L68) put $u=n+1,\ \gamma=1/(ru),\ d=[K:\mathbb Q],\ H=\mathrm{listHeight},\ \Delta=\log|\operatorname{disc}K|,\ \Sigma=\sum_T\log Nv,\ E=1+H+\Delta+\Sigma$. The multiplier is
\[
 B=2^b,\qquad b=[16(r+R+1)]^{3r+70}(d+1)^7u^6(\lfloor\log_2((d+1)u)\rfloor+1)^7 .
\]
The fixed-image proximity $P(z)$ of R1 (3) is bounded by $\sum m_i(h_{D_i}-N_i)+O(1)$. Each of its determinant calls costs $\epsilon a_f h(z)+(\Delta+\Sigma)/d+A_f$. Indeed ascend to the compositum with the fixed diagram field. Its normalized discriminant increases by at most the normalized fixed-field cost, and the places above $T$ have total normalized weight at most $\Sigma/d$. Outside them the union count is bounded by the sum of individual counts, with the extra effective divisor in R1 (5) paying its own contacts. Fixed chart, denominator, bad-prime and intercept errors are additive. Apply §1.2, choosing $\epsilon$ after the finitely many multipliers so their linear errors sum to $\le\tau/2$. This yields
\[
               P(z)\le(q+\tau)h(z)+J_q(\Delta+\Sigma)/d+A_Z
\]
where $A_Z$ depends on the branch and integer parameters only.

More explicitly, R2 lifts the maximal slope arrangement of dimension $k$ using degree $N_0=16mckru$ in $m=rR$ parameters, $c=ra$ for the complementary-minor degree $a$. The two monomial dimensions $D,D'$ at $N_0,N_0+c$ and the polynomial kernel give $q=kD'-\dim\mathcal K$ and $\theta=k(D'-D)/q\le\gamma/8$. The weighted kernel intersections cost at most $\mu\dim\mathcal K$ by the evaluation grid and Grassmannian specialization of R2 (17). Consequently the greedy rows yield $q(1-\theta)(1+\gamma)h$ before the local height costs. With $\tau=\gamma q/4$, the denominator after absorption is $3\gamma/4-(1+\gamma)\theta\ge9\gamma/16$. In R2 (18) the two projection errors are at most $2B_0(1+H)$ and $h(z)\le h+B_0(1+H)$ by polynomial evaluation. Thus on every branch without the required normal,
\[
 h\le2ru[3B_0(1+H)+(q-1)(\Delta+\Sigma)/(2d)+A_Z/q].
\]
For $q=1$ use the heights of the scalar rows. At terminal tuple points include their actual heights. The normal on other branches remains over $K$ with height at most $4^r(r+1)^2(1+H)$. No normal over the diagram field is substituted.

Put $P_0=16(r+R+1), D_0=P_0^{r+12}u,\ Q=r(D_0+1)^{rR}$. Then $B_0\le D_0,\ q\le Q$. Take an effective upper rounding $A_*$ of all fixed costs in the finite recursion. We obtain
\[
 h\le8ru(D_0+Q)E+2ruA_*,\qquad
 \log_2(16ru(D_0+Q))\le 5+2\log_2r+\log_2u+rR(1+\log_2D_0)<P_0^5u<b.
\]
Consequently any printed failure satisfies
\[
                     h\le4ruA_*,\qquad E<4ruA_*/B . \tag{8}
\]
This is a computable test for each fixed $(r,R,d,n)$. Enumerate fields by Hermite–Minkowski, then coefficients, projective points and normals by Northcott. The prefixed 1 bounds the actual row coefficients. The support, infinite frames and selected finite frames have finite ranges. Ignore other frame values. Powering clears rational exponents in the weak product test. Equality in the strict size and bounded normal comparisons would equate a log algebraic number with a nonzero rational after rearrangement, impossible by transcendence. Keep the exact inequalities. In particular it suffices to show $4ruA_*\le B$ or to rule out the bounded failures. The former is a sufficient cost test only.

With **[trusted_external_import | openai/math@0a7d702b | relative_truncated_height_inequality]** at *L263–299* *(pinned Tier-1 external import)*, use both varying fields equal to the compositum, cap one, growth exponent one. Relative charge vanishes and the fixed tree can be chosen independent of $d$. Costs are then $O_{r,R,n}(d+\Delta+\Sigma+1+H)$. This proves eventual validity for large $d$ at fixed $r,R,n$ without a computable starting degree from that interface. For scale, $b(5,6,1,0)$ has 659 bits. [`threeFold(0,0)`](../../statements_only/statements_only/VojtaConjecture.lean#L262) equals $T_5(2\cdot10^{15})$. Treating the latter as a bound on $A_*$ would give no such comparison.

**Downstream tests.** The [completed implication 18 to 15](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1648-L1656) keeps [Ridout](../../statements_only/statements_only/EffectiveRidout.lean#L28-L46) conditional on the whole printed 18. For fixed degree and precision, (8) bounds the potential failures in this construction since the splitting degree is at most $e!$, the normal forces the rational height, and the printed premise bounds coefficients and support once the denominator is bounded. For Roth use [R2 (25)–(26)](astra63_w20_effective_subspace_r2_formula15_and_4file_chain.md#L235-L247) with $U=u+1$, $W_f=1+\log L$. The rank-two root rows have $a=1,c=2,N_0\le256eU$, hence $B_0\le260e^2U,\ q\le Q_e=2(300eU)^{2e}$. The normalized discriminant is $\le2e^2W_f$ after putting the bounded $2\log(e!)$ in the fixed cost. The same separation, including the small-normal and small-denominator branches, gives
\[
 \log y\le 2^{12}e^3 U^2 Q_e W_f+2eU A_* .
\]
The doubled variable coefficient has binary log below $16eJ$ with $J$ as in §1.7. Thus for $e\le2^{60}u^6J^4$ the printed Roth cutoff restricts every failure to $\log y\le4eU A_*$. This includes all cubics at each fixed index, with no verdict on every finite test. The [D4 quartic obstruction](astra63_w20_intake6_batch_d_p1_tensors_and_effectiveness.md#L273-L296) to a rational-normal shortcut remains.

### 2.3 Q2–Q3 · The two separate FourTerm coefficients

**CONDITIONAL [implication | unchecked | class] [trusted_external_import] EV.** Use [R2 L300–312](astra63_w20_effective_subspace_r2_formula15_and_4file_chain.md#L300-L312) with $w_i=c_ix_i^N$, $A=\operatorname{ack}(13,28)$ and $L=\operatorname{ack}(13,d+29)$. The one-zero case or $N\ge9$ yields $h_{\rm rel}(w)\le64(\Sigma_c+\Delta)+dC_9(d)$. A failure requires
\[
              (A-64)\Sigma_c+(L-64)\Delta+L<dC_9(d).
\]
At fixed $d$ this bounds the fields, support sets and projective $w$ effectively. The following handles the remaining coefficient freedom. Normalize one active $w_i,x_i$ to one, hence $c_i=1$ there. Enumerate support supersets $S$ and pay their full cost. Every violation occurs at its actual support. Outside $S$ the $x$ valuations are those of $w$ divided by $N$. A nonzero valuation bounds $N$, and the assigned outside divisors can be tested in the $S$-class group. If all are zero, $x=w,c_i=w_i^{1-N}$ on active coordinates realizes $Nh_{\rm rel}(x)-h_{\rm rel}(c^{-1})=h_{\rm rel}(w)$ at any permitted $N$. A zero coordinate can take coefficient one.

For fixed $N$, let $V=S\cup S_\infty$, and $a_{iv},z_{iv}$ be the weighted logs of $w_i,x_i$. For a maximizing index $j(v)$ of $z$ the local difference is at most $a_{j(v)v}$ on $V$, with fixed outside contributions. For nonconstant $j$ this is attainable. Multiply the initial coordinates by $S$-units whose logs approximate a large multiple of $\mathbf1_{j(v)=i}-\#j^{-1}(i)/|V|$, up to bounded errors by the full unit lattice. The assigned index then strictly maximizes both $Nz_i$ and $Nz_i-a_i$. Divide by the reference coordinate again. For constant $j$ the product formula and fixed outside valuations give $Nh_{\rm rel}(x)\le h_{\rm rel}(w)$, allowing Northcott enumeration. This gives a finite optimization, retaining coefficient exactly one on $h(c^{-1})$.

For four nonzero septics the direct plane estimate has off-cut margin $7/8-4/7=17/56$. With the additional minimal-exception hypothesis MF, the alternative [positive-defect transfer](astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L294-L308) has margin $1/7$ at radical multiplier $3/2$, with support cost $\le7m$ on positive-defect curves. Still needed are exclusion or treatment of every nonpositive-defect survivor, including the exceptional elliptic fibres of §1.4, and bounds by **both** $A$ and $L$. No conclusion for the expressly excluded exponent 8 is needed.

### 2.4 Q4 · One quintic cut and the general price

**CONDITIONAL [implication | unchecked | class] [trusted_external_import] EV.** In §1.6 the unequal-amplitude $D=0$ is a smooth Möbius graph avoiding the corners and transverse to the toric boundary $B_0$ on $\mathbb P^1\times\mathbb P^1$. Thus $K+B_0+D=\mathcal O(1,1)$. At a zero, $D=-cz^n\ne0$, a unit away from the fixed supports of bases and coefficients. Present the boundary by these equations, using the actual nonzero recurrence coefficients after division by the common determinant. The support sum is bounded by twice their summed heights, below $20W$ by the determinant estimates, and the normalized splitting discriminant is below $W$ by the root discriminant bound. Use degree cap one over that field, tolerance $1/2$, prescribed constant zero and the Segre height. Off the cut $n(h(x)+h(y))\le42W$, implying $n<W^3$.

Restrict a nonzero cut equation to the torus, clear Laurent powers and write $G=\sum_{i=0}^e X^i g_i(Y)$ with $g_0\ne0$. Pick a finite place with $|x|_v<1,|y|_v=1$, inverting the coordinate and equation if necessary. Normalize one coefficient of $g_0$ to one and put
\[
 A=\max(1,\deg g_0,h_2([1:\operatorname{coeff}g_0]),\max_{ij}\log_2^+|G_{ij}|_v).
\]
Use (7) with $L=WA$ on the constant face. All other terms together have modulus at most $2^A e^{-n\log2/F}$ by the ultrametric inequality. Thus every hit has $n<(WA)^{1000}$. It suffices to find a valid cut with
\[
                  A\le T_3(2N+F+440)(M+1)^{P/4000}.
\]
This allows arbitrary degree in the opposite direction. No recursive EV calls on that graph are needed.

For the general [escape and proximity construction](astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md#L26-L137), retain its Newton fan and let $a,b',C$ be the bigness multiplier, integer-coordinate exponent and complete additive height cost of a nonvertical escape node. The estimate $n\le 2G_{2F}((2a+|b'|)\log n+2aC)$ is defeated above $X\ge3$ if
\[
         2G_{2F}((2a+|b'|)\log X+2aC)<X.
\]
Use direct point heights at dimension zero and coefficient polynomial roots on vertical components of the original zero locus. For SK-Zero take $X=T_4(2N+F+440)(M+1)^P$. Even $a,|b'|,C\le T_3(2N+F+440)(M+1)^{P/4}$ suffices. A tower with $M$ in its top argument alone gives no such polynomial dependence for fixed $N$.

For SK-Sign take $X=T_3(k!+H+490)$ and a proven modulus gap $\delta$, for example $W^{-1}$. For Laurent factor multiplicities $e_i$, discrepancy multipliers $M_i$, height slopes $L_i$, normalized place weights $w_i$ and all local costs $C_i$, allocate tolerances with $\sum_i e_i(M_i+1)\epsilon_iL_i/w_i\le\delta/4$. A sufficient remaining condition in the notation of that proximity argument is
\[
 \log^+\!\left(\sum|c_j|/|a_0|\right)+\sum_i e_i C_i/w_i\le\delta X/4
\]
for scalar factor $a_0$, plus the escape test on the zero and excluded loci. This gives the relative lower bound $e^{-\delta n/2}$ for $n\ge X$. EV supplies computable costs. Verifying these displayed inequalities uniformly is open. The [earlier four computable conjuncts](astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md#L120-L137) stay separate from the three printed predicates.

### 2.5 Q5 · Moving coefficients and arithmetic sizes

**CONDITIONAL [implication | unchecked | class] [trusted_external_import] EV.** On the universal binary incidence divisor in $\mathbb P^e\times\mathbb P^1$ use classes $H,L_0$. It is smooth by varying coefficients. Here $K+D=-eH+(e-2)L_0$. Use $A=H+L_0$, cap one, $\epsilon=1/(2u)$ and $C=0$. For reduced $a/b_0=x/y,\ M=\max(|a|,b_0)$ a failing approximation gives
\[
 |F_t(a,b_0)|\le eL2^{e-1}M^e y^{-\mu},\quad M\le(L+2)y .
\]
Indeed the interval of evaluation has absolute values at most $2M/b_0$. The truncated count costs at most the log of this nonzero integer value on the primitive model. Thus off the proper cut
\[
 \log y\le2u[(e+\epsilon)\log L+\log(eL2^{e-1})+(2+\epsilon)\log(L+2)] .
\]

To remove vertical fibres, stratify the parameter space and resolve a stratum of dimension $s$ with generically separable polynomial. A generically finite linear projection gives a section of $K_B+(s+1)H$ on its smooth model. The resultant of the two binary partials, degree $2(e-1)$, belongs locally to $(F,F_z)$ by the resultant identity and Euler. Multiplying the relative log form by it gives a sum of regular terms and terms containing $dF/F$ after wedging with the base form. These pull back logarithmically to a resolution. Thus the parameter cost becomes at most $s+2e-2\le3e-2$. A section of $K+D+bH-kL_0$ gives a presented lower bound $k h_{L_0}-b h_H$ off its zeros by including its products with the negative-list generators in the positive list. Use a common sufficiently large twist. Count contacts only above the original incidence, excluding finitely many bad primes. Restrict over the open where the exceptional fibre is finite and recurse over the lower-dimensional complement. This leaves finitely many relative zero-dimensional families, and exterior slope at most $2u(4e+5)(1+\log L)$.

For a specialized nonzero binary exceptional equation of parameter degree $D_B$ and coefficient mass $M_B$, the rational-root test, stripping endpoint factors, bounds $\log M\le D_B\log L+\log M_B$. Hence it suffices that
\[
 \frac{e(D_B\log L+\log M_B)+\log(eL2^{e-1})}{\mu\,2^{2^{64}u^6J^5}(1+\log L)}<1.
\]
At $X^3-2$ directly take EV on the line with $K+D=A=\mathcal O(1)$, $\epsilon=1/u,C=-2$. For the large $y$ at issue, $|a^3-2b_0^3|<5b_0^3 y^{-\mu}$ and $\log5<2$ exclude exterior failures. At $n=2$ the exact sufficient bound on the primitive affine cut equation is
\[
 \log|\operatorname{lc}\Psi|\le(70000/72963)T-(1020000/24321)\log10 .
\]
Alternatively test the reduced denominators of its actual rational roots. The import itself gives neither numerical bound.

**Plane incidence.** For $r=\binom{N+2}2-1$, the universal plane incidence is a projective bundle over the point plane, with canonical class $-rH+(N-3)L$. Adding the line at infinity increases the last coefficient by one and costs at most $\Sigma_S/d$ on integral inputs, in projective coordinates for the actual affine equation. Generally for $K+D\ge kL-bH,\ k>0$ use $\epsilon=k/(b+k+1)$, $A=H+L$ and $C=0$. With $R_F=\log|\Delta_F|/d$, the off-cut estimate is
\[
 h(P)\le(b+1)h(t)/k+(b+k+1)(R_F+\mathrm{count})/[k(b+k)].
\]
At a smooth quartic this is $15h(t)+16R_F/15\le225H_{\rm coeff}+16R_F/15$. For arbitrary smooth subfamilies use the degree-$3(N-1)^2$ resultant of three homogeneous partials. On the affine incidence it belongs to $(G_x,G_y)$ by Euler. It clears $dx/G_y$ after wedging with base differentials since $G_x dx+G_y dy=0$ modulo the base. Resolution and base induction as above give $b=r+3(N-1)^2,\ k=N-3$. At a quartic this yields $42h(t)+43R_F/42$ off the finite families, with coefficient ratio $42/(60d)^{2\cdot10^8 d}$ against [SmoothPlane](../../statements_only/statements_only/EffectiveMordellSharp.lean#L80-L84).

**PARTIAL [implication | unchecked | class].** For $cs^N=f(t)$ on the compactified $\mathcal O(a)$ bundle use the relative differential $dt/(Ncs^{N-1})$ of base-coordinate weight $k=a(N-1)-2$. The binary discriminant of degree-$aN$ homogenization handles the finite chart via $(f,f')$, including a simple infinity root for $m=aN-1$. This suggests $b=m+2+2(aN-1)$ including one extra factor of $c$. At $s^2=f_5(t)$ the candidate ratio is $18/(90d)^{2\cdot10^8 d}$ and discriminant coefficient $19/18$. Check every exceptional divisor over $c=0$ on the compactification before promotion. On the finite exceptional families a coordinate relation of parameter degree $D_i$ and mass $M_i$ gives $h(P_i)\le D_i h(t)+\log(2M_i)$ by the scalar root bound. These costs, general singular normalization, and the sharp field term $(1+\log d)^{2^{55}}$ remain unresolved. The varying-field import has a cost $C(u)d^u(1+R_F)$ for each fixed $u>0$, which cannot just be substituted for that field term.

**Faltings components [implication | unchecked | class].** For [OffCosetsWith](../../statements_only/statements_only/EffectiveFaltings.lean#L95-L120) and the [coset variants](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L235-L283), write $B=g+2,\ R=B^{100B^2}$. Let $V_j=\mathcal J^j(V)$ with the literal [base and jumps](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L373-L429). Three iterations of the seed lower bound $(b+2)^{b+2}$ already exceed $R$ at $g$, so the budget ratios $R/V_j(g)$ are $<1$ for $j=4,5,6$.

The following component estimates use no EV. An isolated geometric point in $r$ variables of equations of degree $\le D$ is detected by $r$ generic combinations, homogenized to degree $D$ after passing to an affine chart, perturbed by $\epsilon X_i^D$. Generic combinations isolate the point successively by avoiding the finitely many positive-dimensional local components. Add $X_j-uX_0$. The Macaulay matrix at degree $r(D-1)+1$ has a maximal minor nonzero by setting the original combinations to zero and $\epsilon=u=1$. The size is $M=\binom{rD+1}{r}$. The isolated point persists on a component dominating $\epsilon$ by the dimension theorem, so after dividing by the largest common power of $\epsilon$ the specialization annihilates its coordinate. Select a nonzero coefficient in the generic parameters. The resulting degree is $\le M$, with log height at most $M(h_{\rm coeff}+\log M+\log(\binom{D+r}r+2))$ by expansion, equally over independent retained parameters with the polynomial sum norm. This gives $h_F(z)\le B^{12B}(C+d)$ for raw coefficient-height sum $C$ and raw projective height, $D,r\le g$. A positive-dimensional component translate supplies the infinite subgroup alternative directly. In the projective abelian case its degree is at most $g^r$ by Bézout, and its translation back by subtraction has degree at most $g^{2r}$ by the law on a dense chart. Standard separating projections give defining equations inside the printed weight.

**PARTIAL, sized list.** For a component translate $Y$ in a genuine group interior, slice by $\dim Y$ small integral hyperplanes avoiding boundary and other components at the final intersection. The proposed choice of $Q$ an isolated sliced point gives $H=Y-Q$ with $[F(Q):F]\le R,\ h_{F(Q)}(Q)\le dR$. Indeed $[k:\mathbb Q]\le g,\ h(\theta)\le g\log2$ by [DataOfSize](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L181-L188). Simultaneous specialized coefficients cost at most $g h(\theta)+g\log 2$. A basis of the polynomial span suffices for unrestricted $\iota'$. With slicing coefficients of size $B^{O(B)}$ the minors above give $[k(Q):k]\le B^{4B^2}, h(Q)\le B^{20B}$. Select valid law tuples for $Q-Q$ and then $-Q$. At the generic point of $H$ a tuple for subtraction of $-Q$ gives degree $\le g^2$ translated equations. Choose a transcendence basis from chart coordinates, retain it as parameters and apply the isolated minor bound to the other coordinates. Taking norms down to rational coefficients and clearing content is the proposed construction of `AlgOfSize`. The last promotion checks are the uniform grid bound avoiding every boundary, the coefficient mass after norm and the exact specialization biconditional for the literal group presentation. No whole list claim is made from the component height alone.

With EV, the independent homogeneous incidence spaces in $\mathbb P^r$ for equations of degrees $d_i$ give $K=kL-\sum r_i H_i$, $k=\sum d_i-r-1$, $r_i=\binom{r+d_i}r-1$, by adjunction on the projective-bundle product. For $k>0$, error $1/2$, constant zero, outside the cut
\[
 h_F(z)\le\sum_i\frac{2r_i+1}{2k-1}C_i+\frac{2}{2k-1}\log|\Delta_F|.
\]
Here $C_i$ are raw coefficient sums, so each coefficient is at most $2\cdot4^g+1$. The cut can contain the actual group family. These estimates do not supply `AdditionLawsExist` or the universal jump assertions.

**Uniform count [implication | unchecked | class] [trusted_external_import] EV.** If a point $P_0$ exists, take the patch $C-\{P_0\}$. Its algebra is generated by functions with sole pole orders $\le2g+1$. Every nongap $m\ge2g+2$ is a sum of two positive nongaps since at most $2g$ of $1,\ldots,m-1$ are ruled out. Cancel leading Laurent terms inductively. Present both heights by the same basepoint-free canonical generators with empty boundary, cap one, tolerance $1/2$ and intercept $-|\Delta_F|-1$. Nonnegativity forces every ground point onto the cut. A nonzero restricted polynomial of degree $L$ has pole order $w\le(2g+1)L$. In fact, writing $m=\#C(F)-1$, the least valid pole order satisfies
\[
                        m\le w_{\min}\le m+g .
\]
The lower bound counts zeros, and Riemann–Roch supplies a nonzero section with divisor allowance $(m+g)P_0-\sum_{Q\ne P_0}Q$. It vanishes on every eligible point of the patch and defines a valid cut there. Thus $w\le U(g+d)-1$ suffices, within additive genus for the intrinsic minimum. An arbitrary output can have much larger pole order.

### 2.6 Q6 · Every genus, all four inequalities on one family

**CONDITIONAL [implication | unchecked | class] [trusted_external_import] EV.** Here the requested constant is a computable function of $g,d,n$, as in [BoundsWith and ComputableBounds](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L280-L320). We propose this entire four-inequality slice for
\[
 k=g+1\ge3,\quad C_t:y^2=(x^k-1)(x^k-t^{2k}),\quad t\in F^\times,\quad t^{2k}\ne1.
\]
The independent checks most needed are the wild-place lattice comparison and the effective boundary constant below. The verifier checks the degree and weight algebra. It does not test a stable model at each prime.

Write $D=[F:\mathbb Q]\le d,\ L=2g-2,\ c_g=(2g+1)/(g-1), H=h(t)$. In [the local definitions](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L239-L251), stabilizing a nodal model removes rational tails and contracts two-valent chains, replacing thicknesses $m_i$ by their sum by multiplication of smoothing parameters. This decreases reciprocal sum. Thus if semistable, $\tau_\ell=\rho(g,\sum 1/m_q)$ on the stable model. Otherwise $\nu_\ell=\infty,\tau_\ell=L$. In particular $\tau_\ell\le\min(L,3\nu_\ell)$ and $c_g\tau_\ell\le4g+2$. The minimum on bad support is at least one, so (3),(4) imply (1),(2) at the same error and intercept.

At zero use $x=t^2X,y=t^kY$. The inner and outer components meet through the double cover of the cluster neck of thickness two. An odd $k$ branches at the joining point, giving thickness one, an even $k$ gives two unbranched nodes of thickness two. Inversion treats infinity. At each $t^{2k}=1$ two rational components meet in $k$ nodes with smoothing parameters units times $(1-t^{2k})^2$. The descriptions spread outside primes dividing $2k$. Thus the reciprocal sums are $1,1,k/2$ at the three types of marks. The geometric degrees satisfy
\[
 \lambda_*=\lfloor k^2/2\rfloor,\quad K_*=2k^2-8,\quad
 D_*=4k^2+\begin{cases}2& k\text{ odd}\\8&k\text{ even}\end{cases},
\]
\[
 -2L+2\rho(g,1)+2k\rho(g,k/2)
       =K_*+\tfrac23\max(k-5,0)^2,\qquad D_*\le c_g K_* . \tag{9}
\]
For $k=3,4,5,6$ the pairs $(K_*,D_*)$ are $(10,38),(24,72),(42,102),(64,152)$. The weighted geometric $\kappa$ budget is exact in the first three cases.

**Finite lattices.** In the literal [sections and frame norms](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L160-L205) use the hyperelliptic bases $x^{b-m}(dx)^m/y^a$, with $(m,a)=(1,1),1\le b\le k-1$ or $m=2,a=1,2,\ 2\le b\le ak-2$. They are regular by the branch and infinity orders and have the right ranks. For $v(t)\ge0$ scale entries by $t^{(ak-2b)_+}$ to get $\Lambda_m$. For negative valuation invert $t$ and rescale $x=t^2X,y=t^{2k}Y$. The transition degree per entry is $2\min(b,ak-b)$, summing to $\lambda_*$ and $\lambda_*+K_*$. Let $H_m$ denote the actual lattice over a stable extension. We use
\[
                    k^m\Lambda_m\subset H_m\subset 2^{-(2m+1)}\Lambda_m . \tag{10}
\]
At a component valuation put $j=v(x),l=v(t), A=v(x^k-1),B'=v(x^k-t^{2k})$. The base uniformizer has order one on the reduced fibre. Regular differentiation after removing its powers gives
\[
 v_\omega(dx)\ge\max(j,A-(k-1)j-v(k),B'-(k-1)j-v(k)).
\]
For $j<0$ use $A=B'=kj$ and $(b-ak)j\ge0$. At zero use $\max(A,B')\ge(A+B')/2$. For $0<j<2l$ use $(ak-2b)_+l+(b-ak/2)j\ge0$. At $j=2l$ the possible excess $B'-kj$ increases the derivative lower bound by that excess less $v(k)$. At $j>2l$ use $B'=2kl$. This proves the first inclusion by normality.

For the reverse inclusion work at both Gauss scales in coordinates $x$ and $x/t^2$. In either normalized chart the square root of the defining polynomial is a unit for the Gauss valuation. The derivation $X\partial_X$ preserves the Gauss valuation filtration on the rational field and on its completion. If the equation splits there, test both conjugate valuations separately. Otherwise the involution is isometric, projection to the two rational coefficients costs at most $v(2)$, and differentiating the square root costs at most one further $v(2)$. Thus $4X\partial_X$ preserves the filtration on the extension. Properness gives its centre on the stable model. It contracts a relative dualizing generator integrally, since at a node it preserves the valuation also of each branch parameter in $du/u$ after étale localization. For this last step one may pass to the strict henselian completion of the valuation ring, where the étale Jacobian is a unit and the extended derivation preserves the uniformizer filtration. Evaluating $m$ tensor slots loses $2m\,v(2)$. Separating the two sheet values costs at most another $v(2)$. The ordinary Gauss minimum and the inner-chart one with exponent $2b-ak$ yield the coefficient bounds in (10). In particular bad primes change determinant degrees by a bounded computable amount after absolute normalization.

**Archimedean and boundary estimates.** After inversion take $a_0=t^{2k},R=|a_0|\le1,\ \beta=2b/k$. The squared mass of a scaled one-form reduces by $z=x^k$ to an absolute factor times
\[
 \frac{R^{(1-\beta)_+}}k\int_{\mathbb C}
           \frac{|z|^{\beta-2}\,dA}{|z-1||z-a_0|}.
\]
For $R\le1/4$, inside $R/2$ integrate $r^{\beta-1}/R$ with the prefactor. On the next annulus rescale by $R$, using integrability of a simple pole. Between $2R$ and $1/2$ use $R^{(1-\beta)_+}r^{\beta-1}\le1$. On $|z|>2$ integrate $O(r^{\beta-3})$ with $2-\beta\ge2/k$. In the remaining bounded pole regions, including $R>1/4$ away from zero, use disjoint disks of radius $|1-a_0|/2$ and $1/(uv)\le(u^{-2}+v^{-2})/2$ outside them. These give a computable multiple of $1+\log^-R+\log^-|1-a_0|$. The product of basis norms bounds the determinant norm above.

For quadratic differentials integrate over $2\le|X|\le3$ in both coordinates. The two sheet values recover each polynomial sector by taking sum and difference. In the outer coordinate $|y|\le3^k+1$ and in the inner one $|Y|^2=|(t^{2k}X^k-1)(X^k-1)|\le(3^k+1)^2$. Integrating the Fourier coefficient formula radially bounds every numerator coefficient by a computable multiple of the mass. The two chart scales recover each scaled coefficient, since one exponent is zero. Hadamard applied to any determinant-one transformation now bounds the wedge norm below. These are the two directions needed for the difference of determinant degrees. The factor two in the literal integrals changes only the additive constant. Index and norm transformations cancel by the product formula, covering arbitrary frames. Jensen and the product formula on $t,1-t^{2k}$ give
\[
                    \kappa/D\le K_* H+O_k(\log(2+H)).
\]
For $\delta$ use the integral Mumford isomorphism $\lambda_1^{13}/\lambda_2=\mathcal O(\partial)$. In the scaled finite-chart frame the boundary section is a constant times $t^{d_0}(1-t^{2k})^{2k}$, $d_0=1$ or $4$ by parity, because these are the geometric orders and there are no other zeros. Inversion gives the other chart. To bound the fixed scalar effectively, evaluate at $t=2$ and enumerate a stable extension and model using polynomial presentations, the stable reduction theorem for termination and ideal computations for the node lengths. Formula (10) bounds the discrepancy between its frame and the chosen one. This bounds the sum of absolute finite logarithms of the scalar after normalization, including primes over $2k$. Hence $\delta/D\le D_*H+O_k(1)$. This method does not discard unbounded contact at a fixed prime.

**Arithmetic transfer.** Apply EV to the reduced marks $0,\infty,\mu_{2k}$ on the parameter line, log canonical degree $2k$, ample degree one and cap $d$. Bound the finite cut by the coordinate root bound. Ascend to $F$ using the relative different. At good primes a contact of order $e$ with reciprocal sum $s$ costs $\rho(g,s/e)$ on the stable fibre. Since
\[
 \rho(g,s)=\min_{0\le x\le1}\{L(1-x)+3s x^2\},
 \qquad L-e(L-\rho(g,s))\le\rho(g,s/e)
\]
by substituting $x/e$ in the complementary supremum, subtract the full marked heights with weights $L-\rho(g,s)$ from $L$ times EV. At fixed bad primes the subtracted contributions are nonpositive, and the original truncated contribution is bounded. At infinity the local heights are bounded below by constants. Equation (9) gives
\[
 K_*H\le (L\Delta+\sum_{\nu_\ell\ne0}\tau_\ell N_\ell)/D+L\eta H+O_{k,d,\eta}(1).
\]
Also $H\le (\Delta+\sum_{\nu_\ell\ne0}N_\ell)/D+O_{k,d}(1)$ by the same unweighted EV with tolerance one. Choose $\eta\le1/(4(n+1)c_g L)$ and use $\log(2+H)\le aH+C(a)$ with computable sufficiently small $a$. Multiplying by $D\le d$ and rounding the maximum intercept upward proves the stated family implication, subject to the comparison checks above. All four costs use the exact local weights.

**Broader base-curve reduction [implication | unchecked | class].** In [the previous fixed-family calculation](astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md#L425-L437) one can address rational parameter bases as well. For a nonisotrivial stable family on a smooth complete base $B$ with marks $D_i$ and reciprocal sums $s_i$, define $\rho_p(s)=\min_{0\le x\le1}(p(1-x)+3sx^2)$ and maximize
\[
            F(p)=p\deg K_B+\sum_i\rho_p(s_i)\deg D_i,\qquad 0\le p\le L.
\]
Hyperbolicity gives $F'(0)>0$. At the positive maximizer put $x_i=\min(1,p/(6s_i))$. Then $F'(p)=\deg(K_B+\sum(1-x_i)D_i)\ge0$, with equality for $p<L$. Relative nefness supplies pseudoeffectivity of the total log canonical class. The [Langer calculation](../wave-17/astra_w17_nonabelian_parshin_bmy_and_all_abelian_stabilization.md#L94-L104) gives $\deg\kappa\le LF'(p)+3\sum s_i x_i^2\deg D_i=F(p)$. Now $p-e(p-\rho_p(s))\le\rho_p(s/e)\le\rho_L(s/e)$, so the same subtraction works with smaller discriminant charge. A general effective determinant comparison on these presented families is still required.

**Universal (2) and H.1.** The [all-dimensional route](astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md#L384-L425) asks for $K_X+D-(2/g)\lambda$ and $(8g+4)\lambda/g-\mathcal D$ pseudoeffective on every nonconstant resolved stratum. The second follows numerically on strongly movable curves by stable base change, the Cornalba–Harris–Xiao slope bound and $12\lambda=\kappa+\mathcal D$, then BDPP. Combining would give the exact limiting ratio $(8g+4)/2=4g+2$. The first needs the extension of the Hodge determinant metric and uniform effective comparison on all strata. The [H.1 interface](astra63_w20_hodge_h1_and_3exports_audit.md#L56-L67) concerns lists of Hodge packets with rank and asymptotic hypotheses. *The frozen scope note* *(pinned Tier-1 external import)* explicitly distinguishes the comparator coverage. No direct estimate of smoothing orders, arithmetic $L^1$ determinant or relative Chern class follows from that import here. In particular a ramified level lift can spend more discriminant at a thick node than the allowed small reciprocal price.

## 3. HUNCHES & UNEXPLORED BRIDGES

* **Q1 HUNCH [conjecture | unchecked | universal].** Seek the scalar law $(1-R/H)(\log_2\log_2 H-66)\le12$ for $H>L_0$. It suffices since on the window the critical deficit is $b_H=(1+(N-1)L_n/H)/N$. For $H\ge T_2(x_n)$ we have $\log_2\log_2 H-12/b_H>66$. For smaller $H$ on that window, $\log_2\log_2 H>x_n-1$ and the correction $12N(N-1)L_n/(H+(N-1)L_n)$ exceeds one. The missing arithmetic step is a sieve using the third integer after §1.1.
* **Q2 and Q5 HUNCH [conjecture | unchecked | class].** Search for a cut minimizing the height of the relevant rational roots or the degrees in coefficient parameters. The fibre calculation and the pole-order gap suggest that complexity in all ambient coordinates overestimates both costs.
* **Q3 HALF-PROOF [implication | unchecked | class].** Over the Tate normal form $y^2+(1-c)xy-b y=x^3-bx^2,\ c=u(u-1), b=uc$, adjoin a second independent point via the seventh division polynomial, keeping all 42 choices. Intersect the four anchor determinants, record chart and cusp factors separately, recover possible rank-one Veronese vectors in their kernels and then test the even seventh power. A parallelogram can duplicate anchor conditions. The finite-modulus theorem gives termination of the geometric parameter search, subject to exact elimination on each chart.
* **Q4 HUNCH [conjecture | unchecked | class].** For one full-support relation among more than three characters the product over all signed square roots has the same nonzero constant at infinity after cancellation of linear terms. Several independent relations at order ten require a new argument.
* **Q6 HALF-PROOF [conjecture | unchecked | class].** On a resolved coarse stratum let $d_i$ be movable boundary degrees, $r_i$ stack indices, $s_i$ reciprocal thicknesses, $b$ the sum of positive adapted cotangent degrees. Try $\kappa_{\rm geom}\cdot\gamma\le Lb+3\sum_i a_i^2s_i d_i/r_i$ using the tautological Higgs sheaf on the total family. At $xy=w^m$ the smooth quotient chart $uv=w$ suggests local length $q^2/m$ from $(u^q,v^q)$. With a conormal estimate $b\le D_{\rm norm}+\sum_i(n_i-a_i d_i/r_i)_+$ as in [the conormal route](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L269-L314), the scalar minimum of $L(1-au)_++3sa^2u$ occurs at $\min(1,L/(6s),1/u)$ and equals $\rho(g,s/u)$ for $u\ge1$. Missing are the relative Higgs slope inequality, stack specialization at crossings, and effective determinant comparison on all strata.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

### 4.1 Q3 · A surviving harmonic reduction

**REFUTED [counterexample | independent_audit | instance].** The universal $(2,1,1)$ partition kill in [Seat 9 §1.3](carbon_w20_ultrab_seat9_fourterm_m28_x7_and_polyval_ams.md#L70-L78) fails even over the prime field. The [earlier fixture check](../checks/carbon_w20_ultrab_seat9_fourterm_m28_x7_and_polyval_ams_check.py#L1009-L1017) used simple roots 1 and 2 with double root 0. Instead take
\[
 P=x^2(x^2-1),\quad f=(x-1)^{-2}-(x+1)^{-2},\quad
 g=1+x^{-2}-8(x+1)^{-2}.
\]
These are $u'$ and $1+v'$ with $u=-2/(x^2-1),v=-1/x+8/(x+1)$. Clearing denominators gives $gf'-g'f=-12/P=2/P\bmod7$. Reversing order only changes the allowed scalar. This is a counterexample to the reduced-equation assertion, **not a septic solution**. Section 1.3 independently rules out this shape on the last actual disc by counting matched roots.

**Classification [theorem | unchecked | class].** Over the algebraic closure in characteristic seven, for $F=(g,f)$ of this derivative form with $F\wedge F'=S/P\ne0,\deg S\le1$, a constant term is necessary since two proper derivatives have determinant decaying at least as $x^{-6}$. Normalize the double root to zero and the others to $1,s$. Write
\[
 F=a+b_0/x^2+c/x^3+b_1/(x-1)^2+b_2/(x-s)^2.
\]
If $c\ne0$, order six gives $b_0=d c$. At zero $c$ wedges to zero with the regular value and derivative. The same tests apply to the simple-root vectors at their centres. With $B=c\wedge b_1,C=b_1\wedge b_2$ the derivative tests give $c\wedge b_2=-s^3 B$ and $(2d+3)B=2C/(1-s)^3=(2d+3/s)B$. Thus all vectors are parallel, impossible. If $c=0$ put $w_{ij}=(b_i\wedge b_j)/(z_i-z_j)^3$ for centres $0,1,s$. At the two simple roots the row sums vanish and at all three $b_i\wedge a=-\sum_j(z_i-z_j)w_{ij}$. Normalize $w_{12}=1$, as zero would give parallel vectors. Then $w_{01}=w_{02}=-1$. The four-vector Plücker relation becomes $1-s^4-(1+s)(1-s)^3=2s(1-s^2)=0$. Hence $s=-1$ is necessary, and the example realizes it.

The four-simple-root exclusion can be checked without finite-field exhaustion. Translate the centroid to zero and write the four roots as $(p+q+r,p-q-r,-p+q-r,-p-q+r)$, with $X=p^2,Y=q^2,Z=r^2$ distinct. Index from 1. The same value tests and all row sums zero give opposite weights $w_{12}=w_{34}=A,w_{13}=w_{24}=B,w_{14}=w_{23}=C$ and $A+B+C=0$. Take the four Hadamard sums $d_i$ of the vectors $b_j$ in sign order $++++,++--,+-+-,+--+$. Then $d_0\wedge a=0,\ d_1\wedge a=8Ap,\ d_0\wedge d_1=32p(AX-3BZ-3CY)$ and cyclic variants by expansion. If $pqr\ne0$, since $d_0$ is parallel to $a$, the matrix
\[
 M=\begin{pmatrix}A&-3C&-3B\\-3C&B&-3A\\-3B&-3A&C\end{pmatrix}
\]
maps $(X,Y,Z)$ to a multiple of $(A,B,C)$. But $M\mathbf1=4(A,B,C)$ and $\det M=-80ABC$. This forces equal squares, also directly from the zero-entry row if one weight vanishes. All weights zero would give parallel vectors.

For $p=0$ both $d_0,d_1$ are parallel to $a$. Expanding $d_1\wedge d_2$ and $d_1\wedge d_3$ gives $32r[(B-A)Z-3AY]$ and $32q[(C-A)Y-3AZ]$. Consistency gives
\[
 B(C+3A)Y=C(B+3A)Z,\quad
 CZ[(B-A)Z-3AY]=BY[(C-A)Y-3AZ].
\]
The first forces $ABC\ne0$ and both coefficients nonzero since $Y,Z$ are nonzero and distinct. Scale $A=1,C=-1-B$, then substitute $(Y,Z)=(C(B+3),B(C+3))$ up to common scale. The second reduces to $10 B^2(B+1)^2(2B+1)=0$, forcing $B=C$, again impossible. The verifier checks the coefficient identities and harmonic witness separately from the paper classification.

### 4.2 Q6 · A positive archimedean correction

**REFUTED [counterexample | independent_audit | instance].** On $y^2=x^5-x$ rotation by $i$ lifts to the curve and makes the differential Gram matrix diagonal by its distinct eigencharacters. On the unit disk $|x^5-x|\le2|x|$. Integrating the two sheets for $dx/(2y),x\,dx/(2y)$ gives $G_{11}\ge\pi/2,G_{22}\ge\pi/6$. Consequently $\|\Xi\|\ge2^{16}(\pi^2/12)^5>1$. The reported $-11.53287$ concerns a **quotient**, whereas the archive degree needs the product in §1.8. Moreover $y^2=x^5-1$ has $\Delta_L=2^8 5^5$ and cannot witness smooth reduction at 5. The counterexample affects the sign and one witness only. The stable divisor and full HC implication survive.

**Rounding audit [theorem | independent_audit | finite_test].** The *192-bit audit at 5691b9c* *(private archive)* also detects a separate rounding problem. For $z=e^{-\pi\sqrt3/4}, c_0=1+2z/(1-z^3), c_1=2/(1-z^2)$ the [specific elementary majorant](../checks/carbon_w20_ultrab_seat8_kausz_bmy_es_bc_and_hodge_deductions_check.py#L305-L313) is
\[
 B=\log\frac{(c_0^{12}c_1^8(5/(\pi e))^5)^2}{2^8\pi^{20}},
 \qquad -11.532869984<B<-11.532869983<-11.53 .
\]
The current verifier independently bounds the exponentiated majorant using 224-bit directed dyadics, Machin alternating remainders for $\pi$, integer square root and rational exponential tails. Its interval width is below $2^{-192}$ before the final exponentiated comparisons. Thus this calculation gives $C_2\le B<-11.53$ for the defined quotient. Rounding to $-11.53287$ as an upper bound is unjustified, and even an exact quotient bound would still require the normalization repair.

### 4.3 Q2 · Every valid zero-intercept cut can be expensive

**BARRIER [theorem | unchecked | class].** For the standard three-marked rational line with standard integral model, $K+D=A=\mathcal O(1)$, zero intercept and tolerance $1/(2u)$, let $p_1,\ldots,p_s=p$ be the first $s$ odd primes, $P_s=\prod p_i,\ u\ge8p\lceil\log_2 p\rceil$. Take the least power of two $M\ge2^{s+1}P_s$. The $(8p)^s$ odd products $\prod p_i^{e_i}$, $0\le e_i<8p$, occupy at most $M/2<2^{s+1}P_s$ classes. One class contains more than $2^{2s-1}$ products. Fix its least member and pair with each larger one. Divide by the odd gcd to get $A<C$, $B=C-A$. Then $M\mid B$ and
\[
 \operatorname{rad}(ABC)\le2P_s B/M<2^{-s}C,\qquad \log C\le us\log2 .
\]
All the distinct $A/C$ violate the inequality. Every valid affine cut polynomial has at least $2^{2s-1}$ roots and primitive leading coefficient divisible by the product of their reduced denominators, each $>M$. Taking $p$ of order $u/\log u$ gives degree $\exp(\Omega(u/\log^2 u))$. The first witness is $1+80=81$ with radical 30. This is a lower bound even without arbitrary padding. The relevant heights remain far below `singleBound`. Arbitrary extra factors can also increase the quintic edge cost or cubic leading coefficient without affecting EV correctness.

### 4.4 Additional scope guards

**BARRIER [implication | unchecked | class].** The [R10 full-grid calculation](astra63_w20_lane4_r10_abc_tower3_single_target_and_n_primitives_audit.md#L305-L310) requires $\epsilon\log s>3/20$. With $\epsilon\le\beta/100$ and the retained comparison $\log H\ge3s^{214}$ this implies $\log\log H>\log3+3210/\beta$. On the joint window $\log\log H<(12n+102)\log2$ since $H<N^2 L_{n+1}$. Thus for $n\le377$ even $\beta=1$ fails the two tests together. This only obstructs those estimates. For Roth the negative sign at $n=2$ in §1.7 means a larger cutoff cannot fix that particular exponent. For Skolem the torsion example $2^n-(-2)^n$ vanishes on every even index. Individual nontorsion cannot replace pairwise nontorsion after grouping.

### 4.5 Q4 · Exact fixed-period witness

**REFUTED [counterexample | independent_audit | instance].** Put $P=\mathrm{skolemPeriod}(4),z=3+4i,\eta=z/5$. The witness from *the discrete audit* *(private archive)* has
\[
 u_n=2\cdot5^{n+P}-2\Re(z^n\bar z^P)-1
     =5^{n+P}|\eta^n-\eta^P|^2-1.
\]
Its characteristic polynomial $(X-5)(X-1)(X^2-6X+25)$ has ascending coefficients $(125,-180,66,-12,1)$, with distinct nonzero roots. Since $\eta+\bar\eta=6/5$ is a nonintegral rational, $\eta$ is nontorsion. The first two terms together are a nonnegative even integer vanishing exactly at $n=P$. Hence $u_P=-1$ at $m=1,r=0$, and $u_n\ge1$ at every other nonnegative integer. Take $H$ at least the maximum absolute coefficient and initial magnitude. By the triangle inequality one of $|1-\eta^P|,|\eta-\eta^P|$ is at least $|1-\eta|/2=1/\sqrt5$, so $H+1\ge5^P/5$. This refutes the immediate cutoff, while the actual sevenfold bound accommodates it. The remote tests vary the shift symbolically by the displayed identity and check finite small shifts without constructing $P$.

## 5. DO-NOT-REDO & KILL CRITERIA

| Seat | Atomic stop or change of method |
|---|---|
| Q1 | IF the proof controls one joint window THEN do not infer the unrestricted fixed-index claim. IF deleting $t+2$ THEN charge its incremental overlap before claiming the full product. |
| Q2 | IF the estimate uses the archive's `threeFold` allowance for Row 18 THEN recompute with $B=2^b$. IF it only counts components THEN require a height or an actual failure test in (8). |
| Q3 | IF a local proof kills $(2,1,1)$ by testing one residue triple THEN test the harmonic witness. IF a determinant vanishes THEN recover actual Veronese vectors and the even equation. |
| Q4 | IF the local logarithmic-form estimate charges the full splitting degree in a residue exponent THEN use the two completion branches in (7). IF the sign minimum is negative THEN use the explicit return block. |
| Q5 | IF an exceptional polynomial is supplied THEN price the reduced denominators or its parameter degree and coefficient mass. IF the approximation is unreduced THEN keep $y$ in the required exponent. |
| Q6 | IF using the negative ratio from Seat 8 THEN multiply back the Thomae normalization and test $x^5-x$. IF using a level extension for weights THEN account for its different at each contact. |

**Proposed ACTIVE_ERRATA rows, pending coordinator insertion.** The tracked [register](ACTIVE_ERRATA.md#L109-L129) was left untouched as required.

| Key | Affected assertion | Correction and scope |
|---|---|---|
| `quant6_q3_211` | Seat 9 §1.3 partition kill | §4.1 gives $-12/P$ for the harmonic triple. Keep the four-simple exclusion separately. Audit the mixed-root proof before promoting floor 35. |
| `quant6_q6_norm` | Seat 8 §1.1 and register row 113 | Multiply by $2^8\pi^{20}$. The Gram example forces a positive correction. Use the sextic at 3 and 5. The quotient majorant gives only $<-11.53$ at the indicated rounding. Full HC applied to $J^2$ retains the exact intercept. |
| `quant6_q2_cut` | Cost inference from zero prescribed intercept | §4.3 forces exponentially many rational roots for every valid cut in this presentation. Separate relevant height from total cut complexity. |
| `quant6_q1_grid` | R10 simultaneous estimates | §4.4 excludes their conjunction throughout the first 378 joint windows. No global obstruction to abc follows. |
| `quant6_q4_L132` | Paid Seat 2 L132 $m=1$ tangency cutoff | The shifted order-four witness has its unique negative at $P$. Use $n\le3DG_d\log(H+1)$ for a hit, then the height-dependent Matveev tail in §1.5. |
| `quant6_q4_q5_scope` | Ungrouped SK-Zero and cubic tail | Merge torsion ratios. A $2.4321$ measure alone misses $7/3$ by $2963/30000$. |

**EE Feedback**

1. Live errata put the cubic overspend, D1 decision test, constrained normals and genus-two claim in view early.
2. Instant retrieval reported stale or degraded indexing and no selected pack. Prefer current exact-name reports and newly promoted rows over older audit entries.

The two Markdown digests use UTF-8 with both Markdown digest slots set to 64 zeros and the raw verifier digest retained.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] Rational two-active septic quotient degrees 29 and 30 excluded on paper, four-distinct elliptic degree 14 confined to finitely many moduli, both simple positivity tests through order nine. [equivalence | unchecked | universal] Joint abc windows. [theorem | independent_audit | finite_test] 36021 checks and 115 of 115 mutations killed."
  open_assumptions: "EV and 383.01 are trusted_external_import premises. Universal threshold comparisons, actual elliptic exceptional fibres, higher-order recurrences and the all-strata weighted BMY comparison remain open. Full HC is a separate hypothesis for the repaired genus-two implication."
  hunches: "Intersect translated odd determinants before testing the even seventh power. Seek a relative Higgs estimate with reciprocal node weights."
  refuted: "Paid Seat 2 immediate tangency cutoff, Seat 9 harmonic (2,1,1) partition exclusion and Seat 8 negative arithmetic norm correction, including the witness at five. Zero intercept alone cannot bound cut complexity."
  do_not_redo: "IF relying on the partition fixture THEN test the harmonic triple. IF using the Thomae ratio THEN check the determinant norm first. IF charging a Vojta cut THEN separate actual roots and total degree."
  gate_c_delta: "0/6 new anchors, 0/41 new files. Original strict Gate C and current Gate D remain 0/6. Current trusted Gate C baseline 1/6 and 3/41 unchanged by this work."
  research_leverage: "HIGH — mixed root budgets change the rational obstruction and exact modular ranks make the degree-14 elliptic parameter search finite."
  audit_needed: "Independent review of first-disc accounting, the Farkas slack, order-nine local estimates and the family determinant comparison at wild primes."
  next_attack: "Compute the common exceptional divisors of the four translated level-seven matrices, preserving all chart exceptions."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_6subagent_quant_threshold_smasher.md 4bae8a7719b3c64ff6249108b60f2451c747d95c832bde6c3df1db2655908561"
    verifier: "attacks/checks/astra63_w20_6subagent_quant_threshold_smasher_check.py db756667f5e2999128b4c7b8ae632b6df6c4a8386f1d1edc0dab2fe0f64c28da"
    inbox: "wiki/inbox/20261213-045500_astra63-w20_6subagent-quant-smasher_a604.md 29859605a2842c0e116c7098a53f80adf75ec5d065ca724baa9e26b27232c460"
```
