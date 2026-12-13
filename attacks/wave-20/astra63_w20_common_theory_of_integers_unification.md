# Common underlying theory of the integers · Marked tensor sums, prime products and signed orders

**Wave 20 · Research report · 13 December 2026 · task a4u1**

The pointwise quaternionic regulator formula proposed in the latest synthesis fails under a change by a unit. Section 1.16 proves a sharp substitute using the least orbit height. A second result is an exact sumset formula. It halves the worst asymptotic secondary term in a marked tensor lift for orders at least six. The same sets are frequency sets that recover the negative part of a signed spectral measure. Independently, two disjoint ideal-class collisions give an explicit zero bound for a class of order-five recurrences, including the designated example with no place of unique or double dominance. A matched pair of eight-prime cubes disproves a proposed compression of these data.

**Verdict.** These are bridges between parts of the archive. Section 1.18 links Rows 09, 19, 21 and 32 by a single mixed fourth moment, with an exact order-seventeen example. No single proved comparison yields all 41 statements. In particular, neither the finite tests nor the proposed prime estimate below proves a new universal anchor.

| Ledger at the evidence pin | Canonical anchors | Whole files |
|---|---|---|
| Gate C, paper with `[trusted_external_import]` | 1/6, ERH | 3/41, 20 ExtendedRiemannHypothesis, 27 PolynomialValues, 31 SkolemPositivity |
| Gate C, kernel compiled per ledger | 1/6, ERH | 1/41, Row 20 at `17f07df` from another lane. No builds here |
| Gate D, zero external imports | 0/6 | 0/41 |

The baseline is [STRENGTH_LEDGER, lines 16–30](../../STRENGTH_LEDGER.md#L16). ABC, AXD, ARTIN, DED and GEOM remain open. The dyadic modular-degree anchor AXD includes an odd-part problem even with the correct 2-adic valuation. The present lift estimates establish no modular-degree bound. No closure credit is assigned to a reparametrization or a conditional arrow. All new paper arguments carry `unchecked` pending independent review. The underlying classical results and the frozen interfaces are named where used.

**Source control.** Initial analysis at `0751d37`, checked against [the register](ACTIVE_ERRATA.md#L7) at `43d6a24e156b0d78e36b85775e8ba9731ff0f0c3`, lines 7–160. SHA-256 of its bytes is `db59a57a86f349d95bf485a6fa5a784aca48aec6c8dcf28cd74a5c501c1708b4`. The original `attacks/wave-15r/statements_only.tar` has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. The 41 members, 314,896 bytes of source, matched [the statement directory](../../statements_only/statements_only/) byte for byte. The frozen mathematical comparison pin is `0a7d702b` as indexed in *the manifest* *(pinned Tier-1 external import)*. No proof-stack replay or build was undertaken.

| Parallel research assignment | Executed model | reasoningEffort | Result integrated |
|---|---|---|---|
| U1 | `gpt-6.3-astra` | `max` | Dyadic shear, quotient slope, Higgs test |
| U2 | `gpt-6.3-astra` | `max` | Fourth derivative, binary Dedekind reduction |
| U3 | `gpt-6.3-astra` | `max` | Endpoint transfer, moving profiles, zero residues |
| U4 | `gpt-6.3-astra` | `max` | Split-prime construction, matched cubes, septic ratios |

Execution receipts recorded completion on all four assignments. The integration adds the saturation and lift theorems, the joint spectral measurement, projective change of coordinates and the equal-norm coefficient extension. The subsequent comparison with the independently developed [Closer 2 R2, lines 328–337](astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md#L328) shows that the printed Row 32 reduction in §1.13 overlaps that work. The stable-image argument also gives the smaller general threshold $k+P-1$. The independent [R16 calculation](astra63_w20_r16_universal_a5_primesum_central_residue_and_artin_bridge.md#L92) reached (8) and sharpened the degree-73 range. I count that overlap once. These contributions share one verifier. A worker return is not an independent audit.

## 1. LOAD-BEARING PROVED

### 1.1 Exact saturation of bounded tensor sums

**PROVED-FULL [theorem | unchecked | universal].** Let $1\le a<b$ be coprime, $r\ge1$, $g_j=a^{r-j}b^j$ for $0\le j\le r$ and $\Gamma=\sum_j\mathbb N g_j$. For integers $N_j\ge b-1$ when $j<r$ and $N_r\ge a-1$, put $T=\sum N_jg_j$. Then
\[
 \boxed{\ \Big\{\sum c_j g_j:0\le c_j\le N_j,\ c_j\in\mathbb Z\Big\}
      =[0,T]\cap\Gamma\cap(T-\Gamma).\ } \tag{1}
\]
This is an equality of sets of integers. The two semigroup tests use no upper bounds on coefficients.

**Proof.** Reduce an arbitrary integer $x$ modulo $b$ to choose $d_0\in[0,b-1]$ with $d_0a^r\equiv x$. Subtract and divide by $b$ and repeat. This gives the unique form $\sum_{j<r}d_jg_j+qb^r$ with $0\le d_j<b$ and $q\in\mathbb Z$. Carrying $b$ units at $j$ into $a$ at $j+1$ proves $x\in\Gamma$ precisely when $q\ge0$. Repeating the same modular elimination on differences gives all representations
\[
 c_j=d_j+bt_j-at_{j-1}\ (j<r),\qquad c_r=q-at_{r-1},\qquad t_{-1}=0.
\]
Reachable carries through position $j$ are the integers $[0,R_j]$ with
\[
 R_{-1}=0,\qquad R_j=\left\lfloor (N_j-d_j+aR_{j-1})/b\right\rfloor.
\]
Indeed the intervals for $bt_j$ from consecutive preceding carries start $a$ apart, have length $N_j\ge b-1$ and tile without integer holes. The first contains zero and starts above $-b$. At the last digit the possible $q$ therefore fill $[0,N_r+aR_{r-1}]$, since $N_r\ge a-1$. Reducing $T-x$ by the same algorithm carries exactly $R_j$ at each step and leaves last coefficient $N_r-q+aR_{r-1}$. This proves (1).

The largest gap is
\[
 F_r=(b-1)\sum_{j<r}g_j-b^r
\]
with $-1$ denoting no gaps. Indeed the lower digits run through a complete system modulo $b^r$ and give the least semigroup element in each class. Complementing every lower digit to $b-1$ sends $x$ to $F_r-x$ with final coefficient $-1-q$. Thus there are $(F_r+1)/2$ gaps in $\mathbb N$.

Let $A_r$ be all subset sums of the **labelled** $2^r$ entries of $(a,b)^{\otimes r}$, and $hA_r$ its $h$-fold sumset. For every integer $h\ge b-1$, $N_j=h\binom rj$ and $T=h(a+b)^r$. Then
\[
 \boxed{|hA_r|=T-F_r,\qquad [F_r+1,T-F_r-1]\cap\mathbb Z\subseteq hA_r.} \tag{2}
\]
Indeed $T-2F_r\ge(b-1)(b^r-a^r)+2b^r>0$ by the interior binomial coefficients. The two fringes are disjoint. When $h<b-1$ the first digit misses a residue modulo $b$. Moreover $F_r/T\le 2^{-r}+1/r$ since the first normalized weight is at most $2^{-r}$ and every interior binomial is at least $r$. This uniform bound permits moving $a,b,h$.

**Foundational leverage.** The same primitive congruence that fixes an integral source coefficient determines both fringes of an additive sumset, including their sizes. This gives more information than an unmarked real norm or the cardinality of the product set. The checker `saturation` compares independent bounded and unbounded bitsets on 432 rectangles including irregular capacities and $a=1$.

### 1.2 A sharp uniform marked lift for a whole interval of targets

**PROVED-FULL [theorem | unchecked | universal].** For $k\ge6$ and $t\in\mathbb Z$ with $2|t|\le ab^{k-1}$ let $L$ be the least sup norm of an integral linear functional on the labelled words of $(a,b)^{\otimes k}$ taking value $t$. Let $|x|_m$ denote the least absolute residue, zero for $m=1$. Then
\[
 D=\max(|t a^{-k}|_b,|t b^{-k}|_a),\qquad
 \boxed{ D\le L\le \max\{D,\lceil(b-1)/(2k)\rceil\}.} \tag{3}
\]
At $t=1$ compare [Lane 4 R12, (13) and the order-two obstruction](astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift.md#L252). That theorem covers all $k\ge2$ with secondary term $\lceil\lfloor(a+b)/2\rfloor/k\rceil$. Its worst coefficient in $b/k$ drops from one to one half here. Small orders remain outside (3).

**Proof.** Reduction modulo $b$ and $a$ fixes the endpoint classes and proves the lower bound. Choose centered representatives $u,v$ and let $L_0$ be the right side of (3). Write $r=k-2$,
\[
 z=(t-ua^k-vb^k)/(ab)\in\mathbb Z,\qquad
 W=\sum_{i=0}^{r}\binom{k}{i+1}a^{r-i}b^i.
\]
Compress words of each weight by adding coefficients. Every integer in the corresponding interval is attainable by distributing its absolute value by quotient and remainder. After translating the interior box by $L_0W$ its capacities are $2L_0\binom{k}{i+1}\ge b-1$, so (1) suffices if $|z|<L_0W-F_r$. We have
\[
 |z|\le |t|/(ab)+(a^{r+1}+b^{r+1})/2.
\]
Use $L_0\ge(b-1)/(2k)$. After subtracting the half-sum from $L_0W-F_r$ the last coefficient contributes $b^r/2$, the first at least $-(b-1+a)a^r/2$. Every interior coefficient is at least $(b-1)(\binom{k}{i+1}/(2k)-1)\ge0$. Replacing its weight by $a^r$ gives the lower bound
\[
 b^r/2+\left[(b-1)\left(\frac{2^k-2}{2k}-k+\frac32\right)-a/2\right]a^r.
\]
The inner parenthesis is $2/3$ at six and its forward difference is $((k-1)2^k+2)/(2k(k+1))-1>0$ thereafter. Thus the bracket is positive and $b^r/2\ge|t|/(ab)$, as required. Either choice at a residue tie works.

For $a=2,b=2^k+1,t=1$, $D=1$. The last coefficient is odd, so
\[
 L\ge\frac{b^k-1}{(b+2)^k-b^k}\sim\frac b{2k}.
\]
This proves optimality of the constant for growing orders. At $(3,8,2)$ the compressed vector $(1,-3,1)$ gives $L=2>D=1$ and norm one is impossible by reduction and substitution.

**Moving control [theorem | independent_audit | class]**, inherited from [R12, lines 294–316](astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift.md#L294). With $m=10^k$, the rows $(3m+1,4m+3)$ and $(1,5m+3)$ have equal squared lengths, equal reductions modulo $m$ and are separately primitive at every finite place. The first lift for $k\ge4$ is $(4m+3-4(-8)^k)/3$, the second is one. The shorthand $10^k$ describes the scale. The first two minima are 108 and 1986. The verifier `marks` checks actual integral preimages against the endpoint lower bound for $2\le k\le40$. It also checks 635 small lifts. `saturation` checks 567 signed targets independently by feasible carries.

### 1.3 A joint observable for the marked sums, prime cubes and signed spectra

**PROVED-FULL [theorem | unchecked | class].** For a finite nonempty $A\subset\mathbb Z$ put $C_A(n)=\#\{(a,b)\in A^2:a-b=n\}$ and $E_A=\sum C_A(n)^2$. On the circle with normalized Haar measure let
\[
 D_A(x)=\left|\sum_{a\in A}e^{iax}\right|^2,\qquad
 \rho_A(x)=E_A^{-1}\sum C_A(n)^2e^{inx}.
\]
Thus $\rho_A$ is the normalized autocorrelation of $D_A$ and $0\le\rho_A\le1$. For any finite real signed atomic measure $\mu=\sum_\theta m_\theta\delta_\theta$ with distinct atoms, put $F_A=D_A*\mu$ and $v^-=\max(-v,0)$. Along any sequence for which $\rho_A(x)\to0$ at every $x\ne0$ on the circle,
\[
 \boxed{\frac{\int (F_A^-)^2}{E_A}\longrightarrow\sum_{m_\theta<0}m_\theta^2.} \tag{4}
\]
Indeed split the convolution into nonnegative parts $P-N$. Each normalized scalar product of translates is $\rho_A$ of their difference. Dominated convergence on the absolutely summable double series gives $\int N^2/E_A\to\sum_{m<0}m^2$ and $\int PN/E_A\to0$. Use $0\le N^2-((P-N)^-)^2\le2PN$.

Here is a family satisfying the hypothesis with **arbitrary moving prime products**. Start with $A=hA_r$ of (2), $r\to\infty$. Removing $F_r+1=o(T)$ elements of $[0,T]$ changes each interval difference count by at most twice that number. Hence the squared counts change in $\ell^1$ by $o(T^3)$. For the interval the energy is asymptotic to $2T^3/3$ and its oscillatory squared-count sum is $O(T^2/|1-e^{ix}|)$ by summation by parts. Now take any nonempty finite integer set $P$, for example all squarefree products of a list of split primes, and an integer $M>2T$. The difference representation $n+Mm$ with $|n|\le T$ is unique, so
\[
 E_{A+MP}=E_A E_P,\qquad \rho_{A+MP}(x)=\rho_A(x)\rho_P(Mx).
\]
The conclusion survives without a size or dispersion hypothesis on $P$. The strict separation is for **differences**. Merely disjoint translates need not suffice.

**Arithmetic realization [implication | unchecked | class].** Assume the divisor of a completed meromorphic Artin product $\Lambda$, with trivial poles removed, lies on the line. Use the classical Brauer factorization into completed Hecke factors of order one. Put $u=(\rho+1)/(\rho-2)$ and $w=2-u-u^{-1}=-9/((\rho+1)(\rho-2))$. Then $|u|=1$, $w>0$, $w=O((1+|\rho|^2)^{-1})$. The signed masses $m_{\arg u}=w\,\operatorname{ord}_\rho\Lambda$ have finite total variation by the factor zero counts. The moments needed by (4) are computable from the convergent side in the following precise sense. With $D=\Lambda'/\Lambda$,
\[
 a_0=3(D(2)-D(-1)),\qquad
 a_j=\sum_\rho \operatorname{ord}_\rho\Lambda\,\frac{-9(\rho+1)^{j-1}}{(\rho-2)^{j+1}}\quad(j\ge1).
\]
In the second formula expand $\rho+1=(\rho-2)+3$. For $l\ge2$, $\sum_\rho \operatorname{ord}_\rho\Lambda/(\rho-2)^l=-D^{(l-1)}(2)/(l-1)!$ by Hadamard factorization. The functional equation gives $D(-1)$ from the dual at 2. Negative moments are conjugates. This uses finitely many derivatives for each finite filter, with convergent Euler sums, completion factors and any pole-removal factors retained. Equal ordinates are combined before assigning signs.

**Foundational leverage.** A single autocorrelation transports the additive energy of the labelled tensor and any product cube to a measurement of signed multiplicity. Formula (4) is a diagnostic. It receives no gap-reduction credit by itself. Section 1.6 gives a stronger sufficient input independent of the divisor and of continuation.


### 1.4 A finite arithmetic comparison linking A.1 to H.1

**PROVED-FULL [theorem | unchecked | universal].** For a rational $d$-plane $U$ in $\mathbb Q^n$, $1\le d\le n$, write $\Lambda_U=U\cap\mathbb Z^n$, $p$ for its primitive Plücker vector, $H=\|p\|_\infty$, $\Delta=\|p\|_2=\operatorname{covol}\Lambda_U$. Put $m=n-d$. Choose an odd pivot minor and permute coordinates to give a graph $B=C/D$, $D$ odd, $|D|,\|C\|_{\max}\le H$. Such a minor exists by saturation. Choose powers of two $Q\ge dH$, $M\ge(d+2)H$ and $N=MQ$. On a uniform $(y,x)\in(\mathbb Z/N)^{d+m}$ let $E$ read the upper digits, the quotients of the least nonnegative representatives by $Q$. Use a shear with transpose $(y,x)\mapsto(y,x+By)$ modulo $N$. Put $\mathcal E(U)=H_{\rm Shannon}(gE\mid E)$ in nats. Then
\[
 \boxed{\log H-d\log5\ \le\ \mathcal E(U)\
       \le\log H+d\log(6d)+m\log4.} \tag{5}
\]
In particular this measures $\log\Delta$ up to a dimension-only error.

**Proof.** Conditional upper inputs cause a known translation by multiples of $Q$. It suffices to use the lower digits $y\in[0,Q)^d,x\in[0,Q)^m$. If two outputs share upper digits, subtract their output representatives and then the difference of the $x$'s. The resulting integral $e$ has norm $<2Q$ and $De-C(y-y')$ is zero modulo $N$ and of norm $<(d+2)HQ\le N$. It vanishes. Relative to one sample the possible $y$'s in this cell inject into graph lattice vectors in $[-2Q,2Q]^n$.

Projection onto a **largest** minor, which need not be the odd one, gives an index-$H$ sublattice in $\mathbb Z^d$. It contains $H\mathbb Z^d$ with $H^{d-1}$ residue classes. Hence the preceding count is at most $H^{d-1}(4Q/H+1)^d\le5^dQ^d/H$. This bounds every output probability by $5^d/H$. For the opposite bound the inverse of the largest-minor projection has entries at most one in absolute value by Cramer. Projected points in $[0,Q/d)^d$ give at least $H^{d-1}\lfloor Q/(dH)\rfloor^d\ge (Q/(2d))^d/H$ lattice vectors of norm at most $Q$. Add their original graph inputs to one representative $y$ per occupied cell. The new $y'$ lies in $[-Q,2Q)^d$ and is distinct within each cell. At a fixed $y'$, the upper digits of $By'$ differ from the old cell by at most four possible offsets per output coordinate because the graph displacement has norm at most $Q$ and $x\in[0,Q)^m$. Thus the number of cells times $(Q/(2d))^d/H$ is at most $4^m(3Q)^d$. Apply the support bound for entropy and $H\le\Delta\le\sqrt{\binom nd}H$.

Let $C(U)$ be the least integer sup norm sufficient to span $U$ over $\mathbb Q$ by integral vectors. Put $\delta(U)=\min_{W\subset U,\,\dim W=d-1}\Delta(W)$ over rational hyperplanes, $\Delta(0)=1$. The minimum exists by discreteness of integral exterior coordinates. Then
\[
 \frac{\Delta(U)}{\sqrt n\,\delta(U)}
 \le C(U)\le\frac{2^d}{\operatorname{vol}(B^d_2)}\frac{\Delta(U)}{\delta(U)}. \tag{6}
\]
For a minimizing $W$, adjoining any vector outside to its saturated lattice gives covolume at least $\Delta(U)$. Divide by $\delta(U)$ and compare norms. Conversely, the span of the first $d-1$ successive-minimum vectors has saturated covolume at most the product of their Euclidean norms. Apply Minkowski's second theorem to all $d$ norms. Thus for a minimizing $W_*$,
$\log C(U)=\mathcal E(U)-\mathcal E(W_*)+O_n(1)$ at any common sufficiently wide band, with zero reading on the zero plane. This is a quotient Arakelov degree, with the height sign convention. It measures the generators in [Row 41, lines 240–248](../../statements_only/statements_only/ZilberPinkHeights.lean#L240), before minimizing over possible special presentations.

**Comparison interface [implication | unchecked | class] [trusted_external_import].** A.1 allows local two-error comparisons. The primitive one-point exterior tensor has finite log norms zero and archimedean log norm $\log\Delta$. In the scalar normalization $P_v=\lambda\log F_v$ the sum divided by $\lambda$ is exactly this value. Equivalently the product of the archimedean singular values of an integral saturated basis is $\Delta$ and its finite Smith factors are units. The terminal modular argument gives rank $\ge\lceil qr/(q+B)\rceil$ for $I_r=Z+G+L$, $r=2^e,e\ge1,q\ge4e$ with $q,B$ nonnegative integers, $2^BZ$ integral, $2^{-q}G$ integral and $|L_{ij}|\le2^{-q}$. Indeed $0<|\det(I-L)|<2$ while its row expansion lies in $2^{q(r-R)-BR}\mathbb Z$ for $R=\operatorname{rank}Z$. See [A.1 audit, lines 38–51](astra63_w20_lane4_r9_adelic_a1_and_abc_tower3.md#L38). This conclusion by itself supplies no common integral preimage.

H.1 already uses **integral reference markings**. Its entropy term retains the label action, in contrast with remembering only period dimensions or an algebraic monodromy group. Use the [H.1 interface, lines 56–87](astra63_w20_hodge_h1_and_3exports_audit.md#L56), frozen H lines 13800–13974, blob `c9f3e651efefe398c041b98ee0825b394d040f81`. On constant polarized weight-zero Tate summands use the standard generators, trivial inertia, bounded base and arc data, fixed positive packet masses, identity on unused wires and one active real copy. If $H(U_k)\le k^c$ at fixed rank, choose the least permitted dyadic $Q,M$, giving $O(\log k)$ bits. With $S=k$ the small-height condition is $O(1+\log k)=o(S)$ and the invertible shear commutes with inertia. In the H.1 normalization $r=\log k$, along admissible limits its common selected realizations satisfy
\[
 \lim d(y,gy)^2\ \ge\ 2\lim\log\Delta(U_k)/\log k .
\]
This is an application on these blocks, subject to the stated packet hypotheses. It does not assert equality or subtract two displacement lower bounds. The subtraction in (6) is on the **readings**. Its relevance to nonconstant variations still requires the orbit, inertia and transport hypotheses.

**Control [theorem | unchecked | class].** In [Batch E3, lines 176–198](astra63_w20_intake7_batch_e_p1_geometry.md#L176), $f=3^{2a}$, the two columns $(f,0,0,1),(0,1,-f,0)$ have a unit minor, polarized degree $2f$ and denominator $f$ after normalization by $f$, despite trace four. They are orthogonal, so $\Delta=1+f^2$, $\delta=\sqrt{1+f^2}$ and $C=f$. The modular Lie line generated by $-f^2E+F$ has $\Delta=\sqrt{1+f^4}$ and $C=f^2$. At $f=9$ the degree is 18, orbit size $2f/3=6$, graph covolume 82 and Lie complexity 81. The limiting determinant exponents agree and the generator exponents differ. The finite shear test uses 155 coprime charts and `geometry` checks this family through $f=3^{14}$.

### 1.5 A priced part of AnyModelBounds

**PROVED-FULL [implication | unchecked | class].** Fix the pure data of [Row 41, lines 251–323](../../statements_only/statements_only/ZilberPinkHeights.lean#L251), $U(t)=\operatorname{ack}(20,t+9)$. Suppose a source presentation has `ProjectiveModel` at size $s$ with parameter $\xi$, the printed `ModelBound` for that $\xi$, and `OptimalHeights` with the **stronger** cost $U^{\circ10}(b+s)$. For any given legal target presentation of size $s$ obtained by a rational projective linear change of coordinates whose matrix and projective inverse have integral representatives of maximum entry $\le s$, the full conclusion of `AnyModelBounds` for this target holds with the same $\xi$ and its printed twelve iterates.

**Proof.** Write $r\le s$ for the number of coordinates. The input and output cones are carried bijectively to one another, since every nonzero scalar is allowed. Linear substitution preserves the field and does not increase degree in `CutOutOverField`, in either direction. Hence all field-based `FewOptimal` conclusions transfer without changing $\delta,D,e$ or the Lie generators. The new model already satisfies its form, separation and nonvanishing requirements at size $s$. For the equations and open conditions use the original $\xi$ and substitute the integral projective inverse. This is legitimate even for nonhomogeneous equations because both cones are scalar invariant.

An integral equation of size $b\ge1$ in $r$ coordinates and one fixed parameter becomes one of size at most
\[
 J(b)=b\binom{b+r+1}{r+1}(rs)^b.
\]
Bound the number of monomials and multiply coefficient sums. Pull back the input and push forward the output with this estimate. The witness polynomial for the parameter stays unchanged. At size zero no nonzero polynomial for the parameter is possible. For a zero-dimensional output, normalize a nonzero source vector by one nonzero coordinate. Each resulting coordinate satisfies a polynomial of degree and coefficient size $\le B$. The joint field has degree $\le B^r$. Multiplying all coordinates by the product of the absolute leading coefficients, at most $B^r$, gives algebraic integers of house at most $B^r(B+1)$ by the root bound. For a target ratio take the field norm of $\beta X-\alpha$ for the two transformed integral coordinates. Its degree is at most $B^r$ and its coefficient sum is at most
\[
 (2B^r rs(B+1))^{B^r}.
\]
A zero denominator in the archive's total division gives zero and is covered by $X$.

For $x=b+s$, $s\ge3$, the logarithm to base two of $J(b)$ is at most $x^4$. For $y\ge\max(B,s,3)$ the last norm bound is $\le 2^{2^{y^4}}$ by taking two logarithms. Both fit one $U$ at the indicated argument, including $J(b)+s\le U(x)$ and $J(s)\le U(s)$, by $\operatorname{ack}(4,n)=2\uparrow\uparrow(n+3)-3$ and monotonicity. Thus the first conversion costs at most one iterate, the source ten more and the last conversion one. This proves the claim, including the exceptional equations and point ratios. The checker `coordinates` tests dense substitutions and the ratio of the image of $[\sqrt2:1]$. Arbitrary admissible models need not be linked by a matrix in this class.

### 1.6 One arithmetic sufficient condition for location and multiplicity

**PROVED-FULL [implication | unchecked | universal].** The theorem here is the sufficiency of (7). The estimate itself is open. For each finite Galois $E/\mathbb Q$ use the genuine local polynomials on inertia invariants for every nontrivial irreducible $\chi$. Define in the region of absolute convergence
\[
 L_\chi=\sum A_\chi(n)n^{-s},\quad L_\chi^{-1}=\sum B_\chi(n)n^{-s},\quad
 b_\chi(n)=\frac1{24}\sum_{de=n} A_\chi(d)B_\chi(e)\log^4 d .
\]
These are coefficients of $L_\chi^{(4)}/(24L_\chi)$. For an integer $t$ put $k_t(v)=e^{itv}(1-|v-1|)_+$ and
\[
 S_\chi(y,t)=\sum_n b_\chi(n)n^{-1/2}k_t(y-\log n).
\]
Only $e^{y-2}\le n\le e^y$ occurs. Append a top-field coordinate given by convolution against $k_t$ of the measure on $v\ge0$
\[
 \sum_{\mathfrak p,j\ge1}\log N\mathfrak p\,(N\mathfrak p)^{-j/2}
       \delta_{j\log N\mathfrak p}-e^{v/2}\,dv .
\]
For the resulting column $S$, the independent challenge is
\[
 \boxed{\forall t\in\mathbb Z,\quad
 \limsup_{Y\to\infty}\lambda_{\max}\left(\frac{252}{Y^7}
            \int_0^Y S(y,t)S(y,t)^*\,dy\right)\le19/20.} \tag{7}
\]
Then Rows 20, 04 and 10 follow on paper, with the further conclusion that each tested irreducible has order at most three in the open strip. No input zero lists or signs enter (7).

**Proof.** For each fixed $t$ the polynomial cumulative bound gives absolute convergence of the Laplace transforms for $\Re z>0$ by Cauchy–Schwarz on unit intervals. On the common initial half-plane they are
\[
 H_t(z)\frac{L_\chi^{(4)}}{24L_\chi}(1/2+z),\qquad
 H_t(z)\left[-\frac{\zeta_E'}{\zeta_E}(1/2+z)-\frac1{z-1/2}\right],
 \qquad H_t(z)=\left(\frac{1-e^{-(z-it)}}{z-it}\right)^2.
\]
The top expression continues without poles on $\Re z>0$ since the transforms are holomorphic there. The multiplier has no zeros there. The functional equation, the simple pole at one and the usual edge nonvanishing give the required zero location, also for every subfield by applying the top test to its normal closure and the Galois zeta quotient theorem (Aramata–Brauer). Alternatively include each number field's scalar coordinate in its own test.

Use classical Brauer meromorphy. At an order $n_\chi\in\mathbb Z$ the Laurent coefficient of order four in the first quotient is $\binom{n_\chi}{4}$. In the right half of the strip a pole of $L_\chi$ is therefore impossible. At an ordinate $\gamma$ on the line let $c$ be the vector with entries $H_t(i\gamma)\binom{n_\chi}{4}$ and zero top coordinate. Project onto a unit vector attaining $\|c\|$ and call the projected window $f(y)$. Three derivatives of the transform, multiplied by $\delta^7$ at $z=\delta+i\gamma$, tend in modulus to $120\|c\|$. With $B=19/20$, integration by parts in the cumulative square bound gives
\[
 \limsup_{\delta\downarrow0}\delta^7\int_0^\infty |f(y)|^2e^{-\delta y}\,dy
 \le (7!/252)B=20B.
\]
Cauchy–Schwarz against $y^3 e^{-i\gamma y}$ in this weight and $6!=720$ give $120^2\|c\|^2\le720\cdot20B$. For the nearest integer $t$, $|H_t(i\gamma)|^2\ge(95/96)^4>19/20$ by the elementary sinc bound. Integrality forces every order into $\{0,1,2,3\}$. No spacing assumption entered.

For a nontrivial irreducible the order at one is zero by Brauer induction and Hecke nonvanishing, with the trivial multiplicity cancelling the possible pole. The completed functional equation for the dual and the reciprocal gamma factors treat the left half and endpoints, including the trivial zeros of the raw function. The Euler product treats $\Re s>1$. The bound on positive orders in the strip follows off the line too by reflection. Over a general number field induce a nontrivial irreducible to a common normal closure over $\mathbb Q$. The induced character is genuine with zero trivial multiplicity by reciprocity. For each prime choose one above it by lying over and a lift of residue Frobenius in the decomposition group by surjectivity onto the residue Galois group. This lift preserves inertia invariants. Two lifts differ by inertia and a change of prime conjugates the action, hence every allowed Euler polynomial is identical. The finite-order eigenvalues give absolute product convergence on $\Re s>1$. Standard local Artin formalism, including ramified primes, identifies the entire products. For Dedekind the nested difference is genuine and the compositum multiplicity is
$\dim V^{H\cap K}+\dim V^{\langle H,K\rangle}-\dim V^H-\dim V^K\ge0$
by $V^H+V^K\subseteq V^{H\cap K}$. The trivial terms cancel. This covers both [Row 10 clauses](../../statements_only/statements_only/DedekindConjecture.lean#L10).

**Foundational leverage.** Polynomial growth of the top coordinate detects location. A quantitative threshold for the other coordinates detects signed orders using the same transform. The latter imposes a genuine extra restriction, since an order $+4$ also fails. Applying this test to arbitrary reducible products would be unjustified. The existing [ERH interface](../../STRENGTH_LEDGER.md#L22) supplies no such estimate. Static singular values lose orientation, while varying moduli can detect it since $\log|L(s_0+\epsilon)|/\log\epsilon\to\operatorname{ord}_{s_0}L$.

**Arithmetic controls.** For the ordinary four of discriminant parameter 41959, use the [local polynomials](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L148). The arrays of $24b(p^j)/\log^4p$ for $1\le j\le4$ at $2,3,41959$ are respectively $(-1,-1,-1,-1)$, $(1,15,146,349)$, $(2,44,230,680)$. At six one gets $24b(6)=\log^4 2+\log^4 3-\log^4 6$. The mixed coefficient and inertia factor matter. These finite checks exercise the definitions only.


### 1.7 The binary Dedekind obstruction has two remaining inequalities

**PROVED-FULL [equivalence | unchecked | class].** Work pointwise in the open strip of a Galois tower with group $2.A_5=\mathrm{SL}_2(\mathbb F_5)$. Write orders $(m,x,y,z,w)$ for the ordinary degrees $1,3,3',4,5$ and $(a,b,c,d)$ for spin degrees $2,2',4',6$. Set
\[
 p=x+y,\quad g=c+d,\quad h=d,\quad u=a+g,\quad v=b+g,\quad q=a+b+d.
\]
The Hecke and field factors give $m,m+z,p,p+z,w,x+z+w,y+z+w\ge0$. The [spin induction library, lines 193–204 and 233–235](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L193) gives $g,h,u,v,q\ge0$, $u+v+h=q+2g$. In particular $q$ uses the natural binary tetrahedral doublet over the quintic field, with restriction multiplicities $(1,1,0,1)$, and the classical solvable tetrahedral theorem. It cannot be inserted on monomial evidence alone.

Both Dedekind clauses on all subfields hold at the given point precisely when
\[
 \boxed{z\ge0,\qquad R_{73}=p+4z+3w+2(u+v-h)\ge0.} \tag{8}
\]
In particular entirety of the two degree-four factors suffices. Neither doublet needs an individual sign hypothesis.

**Proof.** The central involution is unique. A subgroup avoiding it has odd order and embeds in $A_5$, hence is $1,C_3$ or $C_5$ by the subgroup orders of $A_5$. Averaging the character table (or counting the zero symmetric-power weights modulo three and five) gives spin fixed-space dimensions $(2,2,4,6),(0,0,2,2),(0,0,0,2)$ respectively. A subgroup containing the center has none. The spin contributions to nested differences or join–meet pairs with a subgroup containing the involution are among
\[
 0,\quad 2g,\quad 2h,\quad 2u+2v+2h,\quad 2q+2g,\quad 2u+2v.
\]
They are nonnegative. Ordinary contributions are nonnegative under $z\ge0$ by the invariant-space inequality in §1.6, since rational permutation differences use the conjugate triplets equally and $p,w\ge0$.

The nonnested odd pairs have trivial intersection. Direct fixed-space subtraction gives the following list. For an ordinary triplet, four and five the $C_3$ fixed dimensions are $(1,2,1)$ and the $C_5$ dimensions $(1,0,1)$. The ordinary four has one fixed line on a tetrahedral subgroup and none on the full group.

| Degree | Ordered pairs | Order |
|---|---:|---|
| 41 | 30 | $R_{41}=p+3w+2q$ |
| 45 | 60 | $R_{41}+z$ |
| 57 | 120 | $p+2z+3w+2q+2c$ |
| 73 | 30 | $p+4z+3w+2q+4c$ |

There are ten order-three and six order-five subgroups. Among the 90 distinct ordered order-three pairs exactly $5\cdot4\cdot3=60$ generate a binary tetrahedral subgroup. The other counts are $2\cdot10\cdot6$ and $6\cdot5$. The first two rows are nonnegative by the displayed facets, even before imposing $z\ge0$. Now $2R_{57}=R_{41}+R_{73}$ and $q+2c=u+v-h$. Necessity of $z\ge0$ comes from the inflated quintic quotient, and necessity of $R_{73}\ge0$ from a distinct order-five pair. This proves (8).

At $h=1$ and $z\ge0$, failure forces $u=v=0$, $q+2g=1$, hence $(a,b,c,d)=(0,0,-1,1)$, $z=w=0$, $p=0$ or $1$. With $h=0$ failure is impossible. For $h=2$ the formal vector $(-1,-1,-1,2)$ still passes $q=0$ and, with ordinary orders zero, gives $(0,0,-2,-4)$. These are cone witnesses, with no claim of arithmetic occurrence. The identity and genuine nonnegative inductions in this proof supply the reduction beyond a change of coordinates.

**Instance [implication | unchecked | instance].** Using the [previous winding certificate for the 41959 degree-six factor](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L11), $h=1$ only at the center and the pairs centered at ordinates $.27981644,.40669760,.51884976,.87935736$, each radius $10^{-6}$, through height $.93$. At the center the degree-ten product is odd, hence $g\ge1$. The base Riemann zeta has no zero here. Indeed Euler summation gives $\zeta(s)=(s+1)/(2(s-1))-s\int_1^\infty(\{x\}-1/2)x^{-s-1}dx$ for $\sigma>0$. The integral has modulus $\le1/(2\sigma)$, which already excludes a zero when $|s(s-1)|<\sigma|s+1|$. More uniformly integrate by parts with primitive $(\{x\}^2-\{x\})/2$ of norm $\le1/8$. A zero would give $4(\sigma+1)\le|s(s-1)|$, impossible here. Thus $m=0$, $z\ge0$. All nested differences and all 5,776 ordered pairs are regular through $.279815$. Through $.93$ at least 5,746 pairs are regular, with the other 30 constrained as above. This export depends on the prior analytic census. The present computation only replays the finite group and order arithmetic.

### 1.8 Split-prime collisions generate recurrences with explicit zero bounds

**PROVED-FULL [theorem | unchecked | class].** Let $K$ be imaginary quadratic of discriminant $-D$, $\ell\ge1$, $H=\mathrm{Cl}(K)[\ell]$, $G=\mathrm{Cl}(K)/H$, $h_K=|\mathrm{Cl}(K)|$. For distinct split rational primes $B$ choose one prime ideal $\mathfrak p_p$ above each. For $S\subseteq B$ let $w(S)=\prod_{p\in S}p$ and $c(S)=\prod_{p\in S}[\mathfrak p_p]$ in $G$. The marked Fourier sum
\[
 \Phi_B(x,\chi)=\sum_{S\subseteq B} e^{ixw(S)}\chi(c(S))
\]
has two distinct observable moments. The integral of $|\Phi_B(x,1)|^4$ is the cube's additive energy. At $x=0$ character orthogonality gives
\[
 \begin{aligned}
 E_B&=|G|^{-1}\sum_\chi\prod_{p\in B}|1+\chi([\mathfrak p_p])|^2\\
 &=2^{|B|}+\sum_{\substack{0\ne e\in\{-1,0,1\}^B\\
                    \mathfrak a_e^\ell\ {\rm principal}}}
             2^{|B|-|\operatorname{supp}(e)|},\qquad
 |H|\le h_K E_B/4^{|B|}, \tag{9}\\
 \mathfrak a_e&=\prod_{e_p=1}\mathfrak p_p\prod_{e_p=-1}\bar{\mathfrak p}_p.
 \end{aligned}
\]
Indeed equal-label pairs have difference $e$ with two choices at every zero entry. Conjugation inverts the class. Cauchy–Schwarz on the fibers gives the inequality. Oriented principal norm representations give an independent way to count its right side.

Choose disjoint $B_1,B_2$ with $E_{B_i}>2^{|B_i|}$ and one nonzero collision in each. Write $(z_i)=\mathfrak a_i^\ell$, $a_i=N\mathfrak a_i$. For $C\in\mathbb Z\setminus\{0\}$ put $\alpha=z_1z_2,\ \beta=z_1\bar z_2$ and
\[
 u_n=\operatorname{Tr}(\alpha^n)+\operatorname{Tr}(\beta^n)-C
     =\operatorname{Tr}(z_1^n)\operatorname{Tr}(z_2^n)-C .
\]
The characteristic polynomial is $(X-1)(X^2-\operatorname{Tr}(\alpha)X+(a_1a_2)^\ell)(X^2-\operatorname{Tr}(\beta)X+(a_1a_2)^\ell)$. The two split supports give independent valuations of $z_i/\bar z_i$. All five roots are distinct. At infinity four dominate, at each supporting finite prime exactly two large roots and 1 are units, and elsewhere all five are units. Nevertheless
\[
 \boxed{u_n=0\quad\Longrightarrow\quad
 n\le\max(15,(1+\sqrt{|C|})/2).} \tag{10}
\]

**Proof.** Each $z_i,\bar z_i$ is a Lucas pair. Their principal ideals are relatively prime, so the trace and norm are coprime. Neither trace vanishes and the ratio is nontorsion by the valuations. Apply Bilu–Hanrot–Voutier, *Existence of primitive divisors of Lucas and Lehmer numbers*, Theorem 1.4, to $U_{2n}=(z_i^{2n}-\bar z_i^{2n})/(z_i-\bar z_i)$ for $n>15$. A primitive divisor $q$ divides $U_{2n}/U_n=\operatorname{Tr}(z_i^n)$ and avoids the discriminant and the norm. Reduction at a prime above it gives order exactly $2n$ for the ratio. In the split case this divides $q-1$, in the inert case $q+1$ by conjugation. Consequently both traces have absolute value at least $2n-1$, even if the two primitive primes coincide. This proves (10). For an archive height box $M$, $|C|\le M+4$ by $u_0$. The bound is below [`skolemExplicit(5,M)`, lines 94–103](../../statements_only/statements_only/SkolemProblem.lean#L94) and the tail is zero-free, giving both printed zero estimates for this class.

**Exact instances [theorem | unchecked | instance].**

* In $\mathbb Q(i)$ take $z_1=3+4i,z_2=12+5i$ of norms 25 and 169, $C=144$. They generate squares of primes above 5 and 13. Then $\alpha=16+63i,\beta=56+33i$ and the polynomial is $(X-1)(X^2-32X+4225)(X^2-112X+4225)$. Initial values are $(-140,0,-3476,-387648,503668)$. The exact zero set is $\{1\}$ by enumeration through 15 and (10).
* At $-23$ let $\omega^2-\omega+6=0$. The reduced forms $(1,1,6),(2,\pm1,3)$ give class number three. Take $1+\omega,1+2\omega$ of norms $8,27$ and traces 3,4, generating cubes over 2 and 3. With $C=12$ one obtains $(X-1)(X^2+17X+216)(X^2-29X+216)$ and $(-8,0,254,11688,1094)$. Again the exact zero set is $\{1\}$. On this two-prime list $E_B=6$ for $\ell=1$ and 16 for $\ell=3$. The prime 5 is inert.

**Foundational leverage.** An excess in the second moment of a class-labelled product cube supplies the two Lucas pairs and hence an explicit rank-two recurrence theorem. This links Rows 09, 19 and 32 while preserving ideal orientations and integer coefficients. No one-place dominance was used.

### 1.9 Equal-norm coefficients at fixed rank-two phases

**PROVED-FULL [theorem | unchecked | class].** Keep the Gaussian $\alpha,\beta$ just displayed. For
\[
 u_n=E+2\Re(A\alpha^n+B\beta^n),\quad
 E\in\mathbb Q,\quad A,B\in\mathbb Q(i)^\times,\quad |A|=|B|,
\]
assume the printed integer recurrence with initial and coefficient box $M$. The first-zero and eventual-zero-periodicity conclusions of Row 32 hold throughout this class. This includes coefficients for which the two factors are shifted away from the unshifted Lucas traces.

**Proof.** With $X=A\alpha^n$, $Y=B\beta^n$,
\[
 (X+Y)(X+\bar Y)-X(u_n-E)=(|B|^2-|A|^2)4225^n .
\]
The determinant condition makes the residual vanish. The two phase ratios $\beta/\alpha,\bar\beta/\alpha$ have a valuation minor of absolute value four at Gaussian primes over 5 and 13. Each individual linear factor, however, uses only one phase.

Here are explicit loose constants for the shifted case. Clear the five coefficient denominators by the squared norm in the sense $D=|\det V|^2$ of the Gaussian Vandermonde matrix on the five roots with rows of exponents 0 to 4. Cramer and the determinant expansion give Gaussian integral numerators of modulus $\le C_0(M+1)$ with $C_0=(120\cdot65^{20})^2$, and $1\le D\le C_0$. Conjugation is preserved. Denote the cleared coefficients by $A',B',E'$. Each cleared linear factor has modulus $|B'|65^n|\lambda^n-\xi|$ with $\lambda=\beta/\alpha$ or $\bar\beta/\alpha$, $\xi=-A'/B'$ or $-A'/\bar B'$. The absolute logarithmic height satisfies $h(\lambda)\ge(\log2)/2$ by a nonzero finite valuation, $h(\lambda)\le 2\log65$, $h(\xi)\le\log(2C_0(M+1))$. An exact hit implies $nh(\lambda)=h(\xi)$.

Otherwise use the classical Baker–Wüstholz explicit linear forms theorem (*Logarithmic forms and Diophantine geometry*, Ch. 7) on $n\log\lambda-\log\xi+2j\log(-1)$ of modulus $\le\pi$ with principal logs and $|2j|\le n+2$. Drop a zero logarithm if present. For clarity, the bound with constant $18(l+1)!\,l^{l+1}(32d)^{l+2}\log(2ld)$, $l\le3,d=2$, times the product of modified heights $\max(h,|\log|/d,1/d)$ and a log coefficient height gives, for $n\ge2$,
\[
 \log |\lambda^n-\xi|\ \ge\ -10^{30}(1+\log(M+1))\log(4n).
\]
Indeed the three heights are at most $10,\,200(1+\log(M+1)),\,2$, respectively, the coefficient height is at most $2\log(4n)$ and passing from the argument to the chord costs at most $\log(\pi/2)$. These estimates have substantial slack.

For $n\ge10^{70}(1+\log(M+1))^2$ neither exact hit is possible. Using $\log(4n)\le\sqrt n$ the product divided by $|A'|65^n$ has log modulus at least $n\log65-2\cdot10^{30}(1+\log(M+1))\sqrt n>\log(C_0(M+1))$. It cannot equal $|E'|$. This cutoff is below $(M+1)^{\mathrm{skolemPeriod}(5)}$ since $M\ge1$ and that period exceeds 1000. This proves the assertion. The checker `gaussian` verifies the residual in 441 cases. The logarithmic-forms input is a classical theorem, outside that finite computation.


### 1.10 A quantitative obstruction on the septic side

**PROVED-FULL [theorem | unchecked | class].** On the normalization of a nonlinear plane image $w_0+\cdots+w_3=0$ in characteristic zero, use nonzero coordinate sections of common degree $m$, no base points and no cancelling pair. At a mark $Q$ their orders sort as $\alpha_Q\ge\beta_Q\ge0=0$. A mark is active if some order is nonzero modulo seven. Let $g$ be the genus, $r$ the number of marks and $b$ the active count. For the three partitions into two pairs put $d_j=\deg(w_iw_k/(w_lw_m))$, where the indices describe the partition. Assume the geometric exceptional test $\Delta_7=2g-2+6b/7\le0$ of [the septic reduction](astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L146). Then
\[
 \boxed{d_j\ge 3m/2+c,\qquad \sum_jd_j\ge5m+2c,\qquad
 c=21,8,0\ \text{for }(g,b)=(0,0),(0,2),(1,0),\text{ respectively}.} \tag{11}
\]
Only those cases arise. A lone active mark contradicts the zero degree of the ratio divisors modulo seven.

**Proof.** Let $B=\sum\beta_Q=4m-\sum\alpha_Q$, and $u$ count unequal positive doubles. At each mark exactly two pairings lose $\beta_Q$ in common factors, with the third losing zero. Hence $d_j\ge2m-B$ and $\sum d_j=6m-2B$. The order-two Wronskian of three independent sections has degree $3m+6g-6$. At a single or equal double its order is at least $\alpha+\beta-2$ (subtract the leading multiple for equal orders), and at an unequal double it is at least $\alpha+\beta-3$. Thus $m\le2r+u+6g-6$. Each inactive mark costs $\alpha\ge7$, or at least 14 for an unequal double. If $b=0$ this gives $B\le m/2+21(g-1)$.

When $(g,b)=(0,2)$ let $u_a$ count active unequal doubles. The sum of the two active maxima is at least $1+7u_a/2$. If $\rho=m\bmod7>0$, all four columns need a positive residue at one end. Thus the two ends have complementary two-element supports with entries $\rho$, and an unequal double raises its maximum by at least seven. For $\rho=0$ any nonzero residue has its complement at the other end, so the sum is at least seven. Equality forces every active double to have equal orders, because the maximum at either end must then be the exact complement of the maximum at the other end. More explicitly the maxima are $<7$, so a positive order must appear at both ends with sum seven. Any unequal double therefore gives at least eight. Now $\sum\alpha_Q\ge7(r-2)+7(u-u_a)+1+7u_a/2\ge 7m/2+8$. This proves (11).

For comparison the determinant behind the rank-one factorization is $w_0w_3-w_1w_2=-(w_0+w_1)(w_0+w_2)$. It cannot vanish identically off the cancellation lines. Inequality (11) also excludes **every constant** product ratio in the stated class. The arithmetic [Row 21](../../statements_only/statements_only/FourTermEquation.lean#L22) allows zero coordinates and has separate height and field costs. Neither is disposed of by the geometric $7/4$ threshold.

### 1.11 Paying for a global exception before looking at the point

**PROVED-FULL [implication | unchecked | class].** A useful elementary bookkeeping lemma is the following. Fix the data and a family of constructible charts before testing point heights. At every component let an open estimate pay $h\le B E$ or produce an admissible normal, with $E\ge1$. Require its residual locus to be covered by hypersurfaces that do not contain the component. Suppose degree and nonnegative arithmetic height of every child obey
\[
 \Delta_{i+1}\le e_i\Delta_i,\qquad H_{i+1}\le e_i H_i+v_i\Delta_i,
 \qquad \Delta_0=1,\quad H_0\le(p+1)^2.
\]
Here $p$ bounds the initial dimension, $e_i\ge1$ and $v_i\ge0$ measure the **pulled-back** hypersurface. Assume terminal point height $\le H_t$. If
\[
 Z=2^{\lfloor\log_2 B/(p+2)\rfloor}\ge 2(p+1),\qquad e_i,v_i\le Z,
\]
then every branch fits the original threshold. Indeed $t\le p$ by dimension drop, and division by the partial degree products gives
\[
 H_t\le\prod_{i<t}e_i\left((p+1)^2+\sum_{i<t}v_i/e_i\right)
 \le Z^p((p+1)^2+pZ)\le Z^{p+2}\le B. \tag{12}
\]
A single point follows one branch. If a **list** or a union equation is required one must sum degrees and pay the branching separately. The hypotheses are checkable degree, metric and incidence conditions. A computable search for some cut does not imply them.

For [Row 18](../../statements_only/statements_only/EffectiveSubspace.lean#L50) take $p=rR+r-1$, $u=n+1$, $\gamma=1/(ru)$,
\[
 B=2^b,\quad b=(16(r+R+1))^{3r+70}(d+1)^7u^6
       (1+\lfloor\log_2((d+1)u)\rfloor)^7,
 \quad E=1+h_{\rm list}+\log|\operatorname{disc}K|+\sum_T\log Nv .
\]
Here $Z\ge2(p+1)$ follows already by bounding $p+2\le(r+R+1)^2$ in $b$. The [bounded polynomial kernel descent, (18)–(21)](astra63_w20_effective_subspace_r2_formula15_and_4file_chain.md#L105) supplies the recurrences by arithmetic Bézout. Its open estimate costs
$(C_Z/q+(2+\gamma/4)B_0)/\alpha$ with $\alpha\ge9\gamma/16$ and $(2+\gamma/4)B_0<\gamma B/4$. It is enough to construct one legal output per component with $C_Z/q\le\gamma B/4$ **including field costs**, and $e_i,v_i\le Z$. The normal retains its separate ground-field bound $4^r(r+1)^2(1+h_{\rm list})$ from the kernel step. The rank-five flag maximum is $\max_{1\le j<5}(5-j)(\binom5j-1)=27$. Formula (12) supplies no existence proof for these outputs. For the universal conjunction one may restrict $B_n<h/E\le B_{n+1}$ by taking the largest eligible $n$, since the weak product premise relaxes and the normal budget stays fixed. The factor $E$ remains unbounded.

**Vojta transfer [implication | unchecked | universal].** Retain the exact [Row 39 endpoint and modulus conventions](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L148) and [the subsequent coverage and field descent](astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps.md#L75). In absolute degree $d$ write $v=\log N$, $R_F=\log|\operatorname{disc}F|/d$, $W(t)=(8+t)v+2\log2$. Use only the globally feasible moduli with the printed radius $M=G(g)!$ and retain every active chart. Let $A$ be the normalized sum over places of the **maximum** of $-\log\|a_i(P)\|_w$ on active charts. The least admissible ample term is $Y=A-2v$, replaced by $\max(Y,-v)$ only in cell zero. Write $U_{K,w},U_{D,w}$ for the upper canonical and boundary endpoints, respectively. With the empty set of places, which maximizes the defect by the cited reduction, use $X=d^{-1}\sum_w(U_{K,w}+\max(0,U_{D,w}-w.\mathrm{logNorm}))$. Thus both defects have the form $X-tY-I$ with
\[
 \begin{array}{lll}
 B=T(g+d,j),&I=R_F+B+W(t)&\text{bounded},\\
 B=T(g,j),&I=(2\log(2d))^B(1+R_F)(B+W(t))&\text{unbounded}.
 \end{array}
\]
Here $G(g)=T_5(10^{16}(g+1)^5)$ and $T(b,j)=T_3((j+2)^{2^{2\cdot10^{15}(b+1)^5}})$, $T_l$ iterating $x\mapsto2^x$. For the bounded branch take the minimal allowed relative degree index, since enlarging it only enlarges the intercept and the cut. Both endpoints $1/(j+1),1/j$ use the same $j\ge1$, by a right limit at the open end. Cell zero uses 1 with its global floor.

From **either** branch at $t$ pass to the next bounded test $s=1/(j+2)$, $B'=T(g+d,j+1)$. Provided the next cut is avoided,
\[
 \boxed{\mathcal D'_{\rm bounded}-\mathcal D_{\rm current}
   \ge(t-s)(A-v)-(B'-B).} \tag{13}
\]
Indeed $I\ge R_F+B+W(t)$, the old floor can only lower the old defect, $W(t)-W(s)=(t-s)v$, and no new feasibility condition is introduced. The term $X$ is unchanged.

A failure therefore propagates or exits with $A<v+(j+1)(j+2)(B'-B)$, or hits a newly allowed integral relation in $\tau(P)$ of degree at most $E'=\max(G(g),B')$ and coefficient mass at most $2^{E'}$. The other components of the cut are unchanged. Propagation terminates for fixed $P,N$ because the successive bounded intercept differences diverge. This switches away from the uncontrolled discriminant multiplier without shrinking any legal cut.

There is a concrete price for the first exit. Choose $Q$ feasible in every cell and large enough that $\log\|\sigma_l a_i^m(P)\|_w\le|\log\|Q\|_w|$ on active charts, for every section. For example express these regular products and both directions of overlap equation ratios in affine chart or paired-chart coordinates. The paired chart is closed in the product by separatedness. With maximum degree $D_0$, common denominator $L$ into algebraic integers and maximum archimedean coefficient sum $C\ge1$, take $Q=M^{D_0}L\lceil C\rceil$. At finite places use the denominator and the chart radius, at infinity the mass bound. Ratios ensure compatible intervals. By the product formula on $\sigma_0$, the upper ample endpoints average at least $2(1-1/m)\log Q$ outside the cut, so the floor is feasible. Use the [square cutoff](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L165) to choose a failing $N\le Q^2$ if a failure exists. Taking the section maximum gives
\[
 h([\sigma_0:\ldots:\sigma_{\dim V}])\le mA+2\log Q
 < m(j+1)(j+2)(B'-B)+2(m+1)\log Q.
\]
On a curve, $\sigma_1/\sigma_0$ is nonconstant by [`IsBigBy`](../../statements_only/statements_only/VojtaConjecture.lean#L237). It gives a finite map to the line, as does $\tau$. The relation exit has $h(\tau(P))\le E'\log2$ by the integral Mahler bound. Northcott leaves finite point lists in both exits **for fixed data, degree and exit index**. This does not bound that index uniformly. In higher dimension a new relation can have a positive-dimensional fiber.

### 1.12 The rational next band and changing excess profiles

**PROVED-FULL [theorem | unchecked | class].** For a primitive positive triple $a+b=c$, $a\le b$, write $a=Ax,b=By,c=Cz$ with $x,y,z$ the radicals, $D=xyz$. For $u=n+1,N=u+1,K_n=T_3(12n+90)$, the largest required lower bound on $\log D$ over all indices is the maximum of $(1-1/N)(\log c-\log K_n)$. Comparing neighbors yields the [R12 next-multiplier band](astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift.md#L36)
\[
 U_{n-1}<\log c\le U_n,\quad U_n=N^2\log K_{n+1}-(N^2-1)\log K_n,
 \qquad c^u\le K_n^uD^N.
\]
Use $U_{-1}=-\infty$. The crossings increase by convexity of $\log K_n$. This is a reduction of the entire conjunction only.

A failure gives $Q=C/(xy)=c/D>K_nD^{1/u}$. For $s=-AB^{-1}\bmod C$ in $[1,C-1]$, $t=(sx-y)/C$ is integral, $\gcd(t,x)=1$ and $s/C-t/x=y/(Cx)<1/(2x^2)$. The reduced fraction is a lower convergent, with next digit $l$ satisfying $l\le Q<l+2$ by the complete quotient formula. If factors $d_a,d_b,d_c$ of the three excesses are deleted, let the new residue be $s'$ and $C'=C/d_c$. Then
\[
 k=(s'd_a-sd_b)/C'\in\mathbb Z,\quad t'=d_bd_ct+kx,\quad x'=d_ax,\quad Q'=Q/(d_ad_bd_c).
\]
This follows by multiplying the new residue congruence by $d_a B$ and substituting $y=sx-Ct$. When $Q'>2$ the lower-convergent condition follows again. The new digit test adds no independent obstruction once the exact relation is known.

**New varying-profile bound.** Order any nonempty finite list of distinct primitive triples by increasing $a_i/b_i$, with $a_i\le b_i$, and allow distinct $K_i\ge1,u_i>0$ such that $q_i=c_i/(K_iD_i)>D_i^{1/u_i}$. For adjacent $i,j=i+1$ write
$G_{ij}=\gcd(a_i,a_j)\gcd(b_i,b_j)\gcd(c_i,c_j)$. If
\[
 K_iG_{ij}\ge A_jB_iC_i,\qquad
 K_j^2G_{ij}^2\ge A_j^2 B_iB_jC_iC_j ,
\]
then
\[
 \boxed{\prod_i(1+1/(u_i+1))<2.} \tag{14}
\]
Indeed the three gcds are pairwise coprime divisors of the positive determinant $a_jb_i-a_ib_j<a_jb_i$. Substitution gives $x_j/x_i>q_i$ and
$y_i z_i/(y_j z_j)>q_j^2(c_i/b_i)/(c_j/b_j)$. The archimedean factors telescope and $y_{\rm last}z_{\rm last}\ge2$ absorbs the ratio loss. With $l_i=\log q_i$, $S_i=\sum_{r\le i}l_r$, $T=S_{\rm last}$ we get $u_i l_i>S_{i-1}+2(T-S_i)$. Thus
$2T-S_i<((u_i+1)/(u_i+2))(2T-S_{i-1})$, proving (14) by multiplication. A common core of all profiles is unnecessary.

For $(1,624,625),(49,576,625)$ the determinant equals $G=30000$. With toy multipliers one and $u_1=13,u_2=5$ the product is $5/4$. This control concerns the multiplicity theorem only. There is no proof that the surviving profiles are empty at the archive multipliers.

### 1.13 The first zero costs no additional period

**PROVED-FULL [implication | unchecked | universal].** For an integer recurrence of order $k$, if its zeros agree by residues modulo $P>0$ for indices strictly above $B$ and $B\ge k+P-1$, then any zero gives one at an index $\le B$. Let $T$ be the rational companion operator with the reversed coefficients of [`recStep`](../../statements_only/statements_only/SkolemProblem.lean#L20). Its restriction to $\operatorname{im}T^k$ is invertible by stabilization. For each $b=k,\ldots,k+P-1$ the progression $u_{b+jP}$ satisfies Cayley–Hamilton for the restriction of $T^P$, with nonzero constant term unless the space is zero. Thus an eventually zero progression vanishes back to $b$. A zero at $n>B$ gives that condition for $b=k+((n-k)\bmod P)$. A zero before the cutoff already qualifies. The zero-space and order-zero cases are immediate.

Consequently the [seven-clause Row 32](../../statements_only/statements_only/SkolemProblem.lean#L172) reduces to `skolemZerosPeriodic_explicit` and `positivity_explicit`. The displayed factorial and tower formulas are computable. For lists take the initial block padded by zeros and truncated to the coefficient length, and output the finite zeros through $B$ and the zero representatives in $[B+1,B+P]$ as progressions. The sign decision uses the non-reversed simple list convention and the finite sign cutoff. This removes the extra period in the [generic arbitrary-function reduction](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L1126) specifically for recurrences.

A further finite test description uses $B_H=\mathrm{skolemExplicit}(k,H)$ and $S_H=\mathrm{signsExplicit}(k,H)$, for every integer box of height $H$. Impose the following.

1. At $B_H<n\le B_{H+1}$ a zero forces the first $k$ terms of its progression starting at $b$ above to vanish.
2. For simple sequences at $S_H<n\le S_{H+1}$ a negative term forces one by $S_H$.
3. For simple sequences at $S_H\le n<S_{H+1}$ a negative term forces another in $[n+1,n+1+S_{J(n)}]$ with $J(n)=H\max(1,kH)^{n+1}$.

Necessity of the last statement follows because eventual nonnegativity would contradict the weak threshold. Apply finite positivity to the sequence shifted by $n+1$, whose block is bounded by $J(n)$ by the companion norm. For sufficiency move a late zero, first negative or last negative up in the height parameter to the unique relevant band. Forward Cayley–Hamilton gives the full zero progression. The other two tests rule out the indicated first or last negative. Hence these are finite predicates for each fixed box, with their universal validity still open. The verifier exercises both directions after the transient on 8,190 progressions. In particular the printed sign threshold is $T_7(k!+H+490)$, while the zero threshold is the separate formula at lines 94–103. A $T_3$ sufficient input to an adapter must not be substituted for either literal formula.


### 1.14 Why one unrestricted collision-energy bound fails even above the Row 19 cutoff

**PROVED-FULL [theorem | unchecked | class].** For $L\ge64$, $K=L^2$, $N=L^3$, put
\[
 A=\{2^j(2i+1):0\le j<L,\ 0\le i<K\}.
\]
All labels are distinct. Take the three input sets equal to $A$. For **every** nonempty $U\subseteq A$, with $E_\circ(U,A)$ counting ordered collisions of $u\circ a$,
\[
 \min(E_+(U,A),E_\times(U,A))\ge |U|^2 L/2. \tag{15}
\]
Indeed in layer $j$ retain only addition to the same layer. Its $|U_j|K$ edges use at most $2K$ sums. Summing the squared counts and using Cauchy gives $K|U|^2/(2L)$. Products use at most $2LK^2$ values by the two exponent and odd-part ranges. Their squared counts give the same lower bound.

Yet with $d=\lceil\log_2(2K)\rceil$ the sum map is injective on the ordered edges with second valuation at least $d$ larger than the first. Read off the lower valuation from the sum, then its odd part modulo $2^d$, then the entire other summand. Since $d\le L/4$ for $L\ge64$ (check 64 and differentiate the real upper bound $2+2\log_2 L$), these edges number
\[
 K^2(L-d)(L-d+1)/2\ \ge N^2/4.
\]
Hence the strict additive alternative holds whenever $N^{1/(n+1)}>4$, in particular at all eligible archive scales for these examples.

For $\epsilon=1/(n+1)<1/2$, the tempting assertion that some $|U|\ge N^{1-\epsilon/3}$ has one full rectangular energy $\le N^{\epsilon/3}|U|N$ fails at arbitrarily large eligible scales by (15). Removing high-collision **edges** succeeds where even choosing the vertices adaptively fails. This is an exact obstruction to the proposed universal energy comparison, and a positive class result for the original inequality. The verifier `layers` computes the two whole energies through $N=1000$ and tests the density bound on the large-layer side. It does not enumerate an archive-sized set.

### 1.15 Exact finite tests and what they certify

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [dependency-free verifier](../checks/astra63_w20_common_theory_of_integers_unification_check.py) binds the archive and register bytes to the script, and each checkpoint to those inputs and its stage name. It uses explicit rejection conditions even if Python assertions are disabled. All stages ran on the designated remote worker. Fresh and resumed receipts are recorded below. Checksums detect accidental corruption and input drift. They are not signatures against a malicious writer.


The run rejected **205 of 205** named arithmetic and control mutations, with zero survivors. It separately rejected **154 of 154 source reversions**, one per replacement entry of the pinned register. Each source test requires a distinctive literal in the correction and its absence from the original claim. This checks complete register coverage at the text level. It does not reprove 154 research items. The mathematical tests include changing hypotheses, signs, scalar constants, equality conventions and complete finite combinatorial data. Several paired tests concern the same theorem.

| Stage | Rejected | Scope of recomputation |
|---|---:|---|
| `marks` | 10 | 635 lift controls, moving orders 2–40, two-error prices |
| `geometry` | 19 | CM minors, compact surface sign, Bernoulli phases through 23 |
| `icosa` | 12 | Integer kernels, three-point minors, 125 ramified ranks and multiplicity-three collision |
| `binary` | 9 | All 15 and 76 subgroups, cyclic quotients, 42 and 669 character tests, all ordered joins |
| `prices` | 20 | 4,207 determinant comparisons, multiplier, normal and endpoint scales |
| `finite_coupling` | 17 | Progression, residues, norm representations and septic controls |
| `gaussian` | 11 | Actual valuation profiles, polynomial, initial terms, 441 coefficient identities |
| `saturation` | 6 | Independent semigroup bitsets and carry feasibility |
| `entropy` | 6 | Shear support and maximum mass, energy separation and alias |
| `spectral` | 12 | Euler convolutions, 101,655 spin-order cases and 1,275 degree-73 ranges |
| `descent` | 10 | 8,190 progressions, 8,748 endpoint tests, moving degree and index controls |
| `matched` | 6 | Recursive Lucas primality, forms, both entire cubes and coefficient boxes |
| `transfer` | 6 | Two trace products, 9,352 short ratios and 8,736 active end patterns |
| `corrections` | 12 | Pair cost, sextic discriminant, crossing, harmonic triple, gap sums |
| `coordinates` | 3 | 70 dense substitutions and algebraic point ratios |
| `layers` | 3 | Full additive and multiplicative energies versus decoded edges |
| `orb` | 10 | Exact quaternion arithmetic, 129 densities, 2,400 nonzero order vectors |
| `priced_obs` | 14 | 288 nilpotent inversions, 60 cofactor identities, Bézout rows, tower scales |
| `slopes` | 9 | 22,464 three-node comparisons, coarse branch, parity and torsion controls |
| `joint` | 10 | Four Gaussian cubes, 24 valuations, 63 rational realizations, 132 indices, split triple at 67121 and harmonic sign over the field of seven elements |

The standalone input directory contains `statements.tar` and `register.md` at the hashes above. With the script copied as `check.py`, invoke `python3 -B check.py --inputs ../pack07 --checkpoint checkpoints` in a fresh directory, then repeat with `--resume`. The retained run is `run07` under the assigned work directory. A repository replay can omit `--inputs`. The separate `--seals` mode checks both documents in the checkout. The script SHA-256 is literal. For each Markdown document replace both 64-hex report and inbox fields inside the terminal record by 64 zeros before hashing all UTF-8 bytes, including the final newline.

* Fresh run, 41 members, 20 stages completed and zero reused. Resume verified and reused all 20.
* Run identity `71d9a2233ef0d2912af4bd03100dd5eb554e6c9d68ef3902fc77d1298586f24e`.
* Shared SHA-256 of canonical stage records `b57fe6804997ecd59365b169871a0c0b6b0c241a3f56a5533424bc8a88a1814a`. A wrong input hash, a missing guard, a duplicate mutation identifier or a corrupted stage fails closed.

### 1.16 Correcting the quaternionic orbit regulator

**STEER-EPOCH 4H-C1-COMMON-THEORY-D4-AND-PRICED-OBS | APPLIED**

**REFUTATION and PROVED-FULL substitute [theorem | unchecked | class].** Take exactly the data of [the four-axis report, Theorem 1.4](carbon_w20_paid3_common_theory_duality_and_bridge_a.md#L90), with $i^2=-1$, $j^2=3$, $k=ij=-ji$, $\mu=3i+j$ and $x^*=\mu^{-1}\bar x\mu$ on the division quaternion algebra $B=(-1,3)_{\mathbb Q}$. Use the marked order $\mathcal O$ with basis
\[
 1,\quad i,\quad(1+i+j+k)/2,\quad(-1+i+j-k)/2.
\]
Assume the action on a polarized abelian variety induces this Rosati involution. Normalize $\langle P,P\rangle=2h(P)$ where $h=\widehat h_\Theta$. For nontorsion algebraic $P$, define $R(P)=\det(\langle e_aP,e_bP\rangle)$ and $m(P)=\min_{0\ne\alpha\in\mathcal O}h(\alpha P)$. Then
\[
 \boxed{9m(P)^4\le R(P)\le36m(P)^4,\qquad
 m(P)=\min_{\epsilon\in\mathcal O^\times}h(\epsilon P).} \tag{16}
\]
Both constants are optimal even as limits of the ratios on any one nontorsion point's integral quaternion orbit. Torsion gives zero. The hypothesis only concerns the given order action and polarization. Freeness of the nontorsion orbit follows because nonzero elements of $B$ are invertible in the rational endomorphism algebra.

**Immediate obstruction.** Take $u=2+j$ with inverse $2-j$. Both preserve the order lattice by right multiplication, hence $R(uP)=R(u^{-1}P)=R(P)$. But $uP+u^{-1}P=4P$. The triangle inequality for $\sqrt h$ gives $\max(h(uP),h(u^{-1}P))\ge4h(P)$. Thus the claimed $R(P)=36h(P)^4$ cannot hold for every point. Iteration gives an unbounded sequence of heights on a single orbit of fixed regulator. This counterexample uses actual endomorphism identities.

**Correct trace calculation.** Direct multiplication gives $i^*=-2i-j$, $j^*=3i+2j$, $k^*=k$. In particular the half-trace matrix is
\[
 G=\tfrac12\operatorname{Trd}(e_a^*e_b)=
 \begin{pmatrix}
 1&0&1/2&-1/2\\
 0&2&-1/2&-1/2\\
 1/2&-1/2&3/2&-1/2\\
 -1/2&-1/2&-1/2&3/2
 \end{pmatrix}.
\]
Its leading minors are $1,2,9/4,9/4$. The determinant $\det(2G)=36$ survives. The [prior code, lines 778–830](../checks/carbon_w20_paid3_common_theory_duality_and_bridge_a_check.py#L778) tests positivity and the final determinant, allowing the erroneous intermediate matrix and the unsupported replacement of a point pairing by a trace.

**Proof of (16).** On $B_{\mathbb R}$ the point defines the real functional
$\ell_P(x)=\langle P,xP\rangle/(2h(P))$ by linear extension. Adjointness gives $\ell_P(x^*)=\ell_P(x)$ and $\ell_P(a^*a)>0$ for $a\ne0$. Indeed over a fixed number field defining the action and the point, the four images are independent modulo torsion and the Néron–Tate form on their real span is positive definite. The reduced trace pairing is nondegenerate, hence there is a unique self-adjoint $S$ with $\ell_P(x)=\operatorname{Trd}(Sx)/2$. Since $\ell_P(1)=1$,
\[
 S=1+x(i+j)+yk,\qquad \operatorname{Nrd}(S)=1-2x^2-3y^2>0.
\]
For the positivity assertion, over $\mathbb R$ the algebra is $M_2(\mathbb R)$ and the positive involution is transpose in an orthonormal basis. Equivalently represent $i+j$ by $\operatorname{diag}(\sqrt2,-\sqrt2)$ and $k$ by the symmetric off-diagonal matrix with entries $\sqrt3$. Their squares, anticommutation and adjoints give the representation. Testing rank-one matrices shows $S$ positive definite. The height matrix divided by $2h(P)$ is $G$ times the matrix of right multiplication by $S$ by cyclicity of the trace. Right multiplication has determinant $\operatorname{Nrd}(S)^2$. Thus the exact pointwise formula is
\[
 \boxed{R(P)=36 h(P)^4(1-2x^2-3y^2)^2.} \tag{17}
\]
In particular the tracial identity holds precisely at $x=y=0$ for nontorsion points.

Choose $Q$ of least height in the **unit** orbit by discreteness, or Northcott over the fixed field. Its density coordinates satisfy
\[
 2|x|+3|y|\le1 . \tag{18}
\]
In fact the four elements $v=(1\pm(i+j)\pm k)/2$ lie in the order, have norm $-1$, are self-adjoint, and $h(vQ)/h(Q)=3/2\pm x\pm3y/2$ with independent signs. Minimality proves (18). On this diamond the convex function $2x^2+3y^2$ is at most $1/2$ by testing its four vertices. Formula (17) gives the bounds in (16) with the unit minimum. For any nonunit $\alpha\ne0$ one has
\[
 R(\alpha Q)=\operatorname{Nrd}(\alpha)^4 R(Q),\qquad
 h(\alpha Q)\ge|\operatorname{Nrd}(\alpha)|\,h(Q)/\sqrt2\ge\sqrt2\,h(Q)
\]
using (17) and integrality of the reduced norm. Thus the minimum over the whole nonzero order is the unit minimum.

In fact (18) alone suffices for minimality. At each vertex the matrix $(\operatorname{Trd}(S e_a^* e_b))$ is integral with even diagonal by substitution. For example at $(1/2,0)$ its rows are $(2,-1,2,0),(-1,4,0,-2),(2,0,4,-1),(0,-2,-1,2)$. It is positive definite, so every nonzero integral vector has half-value at least one. Convex combination gives the same inequality throughout the diamond. This proves the exact **four-unit test**. The upper endpoint of (16) is attained on the real tracial form and the lower on $(1/2,0)$. To see sharpness for algebraic orbits, the normalized density of $aP$ is $aS_Pa^*/\ell_P(a^*a)$. Invertible real matrices act transitively on positive trace-two densities this way. Rational quaternions are dense and clearing denominators changes no normalized density. The minimum of a positive definite lattice form is continuous locally, since on a compact positive neighborhood only finitely many vectors can attain it. Approximating the two endpoint forms proves optimality of both constants.

**Foundational leverage.** This turns an incorrect scalar calibration into an exact reduction procedure in a fixed marked endomorphism order. The missing axis is the point functional, or a balanced orbit representative. A regulator lower estimate still needs a genuine arithmetic input. In particular the identity alone cannot supply [Row 25](../../statements_only/statements_only/LangSilvermanConjecture.lean#L352).

### 1.17 The part of a priced obstruction that transfers independently

**PROVED-FULL [theorem | unchecked | class].** The following algebra survives the [two-call proof proposal, steps (b)–(d)](astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md#L163). It explains exactly why the moving gcd cannot be dropped or charged twice.

Let $a_j=g_j^{b_j}$ be positive integers, $d=\prod a_j$, $d_j=d/a_j$. At the target take $D_2=\gcd_j d_j=\sum q_j d_j$ and $D_1=v_1 Y^r+v_2a_*$ a positive gcd, or 1 when there is no extra multiplier. Then
\[
 \log D_2\le\sum_{j<k}\log\gcd(a_j,a_k).
\]
Indeed at each prime its valuation is the sum of all valuations except the largest, while the pair minima include all these terms. In **any commutative jet quotient** in which the two recorded equalities hold, if $a_j\mid f$ for ordinary marks and $a_*\mid Y^r f$ for the extra mark, then $d\mid D_1D_2 f$. The first identity gives $a_*\mid D_1 f$, and multiplying each divisibility by $q_j d_j$ and adding proves the assertion. There is no cancellation of a nonunit at any helper. Numerical gcd equality at helpers is unnecessary and generally false.

Set $D=D_1D_2$. For $t$ coprime to $D$, $z$ the monomial vector including the constant, the lattice $\mathbb Z Dz+t\mathbb Z^l$ is exactly $\mathbb Z z+t\mathbb Z^l$ by Bézout. Thus the dual short-vector exclusion has the same price. The row **identity** must still be $v_b=u'Dx^b+t w_b$. When multiplied by $d$ and paired with the elimination polynomial, it yields $dV-tdW'=d u'D B_{\rm el}$, with exactly the $D$ needed in the derivative ideal. Moving it onto the short row would consume height at the wrong scale.

For a separable binary form of degree $d'$ with nonzero leading coefficient and distinct reduced linear factors over a splitting field, write $v_i$ for the product of the other factors including the leading coefficient. At $Y=1$ invert $v_i^h$ modulo $(X-\lambda_i)^h$. Each inverse has degree below $h$. Summing inverse times cofactor power gives a polynomial of degree below $d'h$, equal to one modulo the product, thus equal to one identically. Homogenization to $d'h$ gives $\sum q_i v_i^h=Y^{d'h}$ with $q_i$ homogeneous of degree $h$. This explains why the second call must select one separable irreducible factor. For $V=[v]+N$ with $N^s=0$, the identity $V\sum_{j=0}^{s-1}[v]^{s-1-j}(-N)^j=[v]^s$ is polynomial after clearing denominators. A repeated factor that survives modulo every prime destroys the inverse step. These statements do not presuppose that all required jets have been constructed.


### 1.18 A four-row alternative and a zero set of order seventeen

**PROVED-FULL [theorem | unchecked | class].** One can put all four prime problems into a single test. Use the notation of (9). For each of $k\ge2$ disjoint nonempty split-prime blocks $B_i$, put $A_i=\{w(S):S\subseteq B_i\}$, $N_i=2^{|B_i|}$, $s_i=|A_i+A_i|$ and
\[
 R_*=\min_i\frac{N_i(N_i+1)}{2s_i}.
\]
Either $|\mathrm{Cl}(K)[\ell]|\le h_K/R_*$, or **every** block has a collision of two distinct unordered pairs with
\[
 a+b=c+d,\qquad \lambda(a)\lambda(b)=\lambda(c)\lambda(d)\text{ in }G.
\]
Here $\lambda(w(S))=c(S)$ is the label in (9). The second alternative has three consequences.

1. Each collision gives a signed product ratio $ab/(cd)$ of reduced numerator times denominator $W$ with $W^\ell\ge D/4$.
2. For all rational realizations $(c_j x_j^N)_j$ proportional to $(a,b,-c,-d)$, $N\ge 2$, put $S_c=\{p:\exists j,\ v_p(c_j)\ne0\}$. Then
\[
 \frac{\log(D/4)}{2\ell}\le \sum_{p\in S_c}\log p,\qquad
 Nh(x)\le h(c^{-1})+\sum_{p\in S_c}\log p . \tag{19}
\]
In particular this proves the printed Row 21 bound for these rational realizations in its exponent range, with coefficient one instead of $\operatorname{ack}(13,28)$ and no field term.
3. The $k$ collisions construct an integer recurrence of exact order $2^k+1$ for **each** $C\ne0$ in $\mathbb Z$. Every place has at least $2^{k-1}+1$ dominant roots. Its zeros satisfy
\[
 n\le \max(15,(1+|C|^{1/k})/2). \tag{20}
\]

**Proof.** The map from unordered pairs including repeats to $(a+b,\lambda(a)\lambda(b))$ uses at most $s_i |G|$ values. If $|G|<R_*$ the pigeonhole principle applies to every block. Equivalently the mean of the integral of $|\Phi_{B_i}|^4$ over the character group counts ordered additive collisions with matching product labels. Its excess over $2N_i^2-N_i$ detects exactly such a nontrivial pair. The strict inequality is essential for the pigeonhole argument.

Since $ab-cd=-(a-c)(a-d)\ne0$, the exponents $e_p=v_p(ab/cd)\in[-2,2]$ are not all zero. Take $\mathfrak a$ as in (9), now raising the selected prime ideals to $|e_p|$. The label equality gives $(z)=\mathfrak a^\ell$. Asymmetric valuations imply $z$ is nonreal, and the quadratic norm identity gives $4W^\ell=u^2+Dv^2$ for integers $u,v$ with $v\ne0$. This proves the first conclusion.

Divide the four entries by their common gcd. Every prime $p$ in the resulting support has valuation spread one. Some coefficient valuation must therefore be nonzero, since the valuations would otherwise all be congruent modulo $N$, even with a common projective scalar. This puts the support inside $S_c$. It follows that $W\le\prod_{p\in S_c}p^2$, and the primitive integral vector has maximum norm at most $\prod_{p\in S_c}p$. The projective height of a coordinatewise product is at most the sum of the two heights by the local max inequality. Apply this to the primitive vector and $c^{-1}$ to prove (19). In fact its upper bound holds for any four nonzero rational terms whose primitive integral representative has squarefree entries. For arbitrary entries the same proof gives the coefficient $J$ if the maximum valuation spread is $J<N$, hence still fits Row 21 when $J\le\operatorname{ack}(13,28)$. The support assertion fails at $J=N$ for $1+3\cdot 2^7-257-2^7=0$ with all four coefficients odd. This example has no cancelling pair. The verifier checks 63 rational realizations of cube collisions at $N=7,9,11$ and this separate boundary.

Choose one generator $z_i$ per block. Set $u_n=\prod_i\operatorname{Tr}(z_i^n)-C$. Expanding gives the $2^k$ products choosing one of $z_i,\bar z_i$ independently, together with the root 1. A differing choice changes at least one split valuation and their common archimedean modulus exceeds one. Conjugation permutes the roots, all coefficients are nonzero and the Vandermonde criterion gives the stated exact order. At a supporting finite prime half of these products and 1 are units. Elsewhere at finite places all are units. The Lucas proof of (10) applies to each generator since the conjugate supports are disjoint even at doubled exponents. Thus $|C|\ge(2n-1)^k$ at any zero with $n>15$. This proves (20).

**Exact instance [theorem | unchecked | instance].** In $\mathbb Q(i)$ with $\ell=1$ take the four blocks below. Each has $1+p=q+r$ and trivial class labels. The chosen Gaussian prime over a rational prime is the one in the first quadrant with smaller real part. Multiply the factor over $p$ by the conjugates over $q,r$.

| $(p,q,r)$ | $s_i$ out of 36 | $z_i$ | Trace |
|---|---:|---|---:|
| 17, 5, 13 | 35 | $24-23i$ | 48 |
| 89, 29, 61 | 35 | $196-345i$ | 392 |
| 109, 37, 73 | 32 | $125-528i$ | 250 |
| 137, 41, 97 | 35 | $500-543i$ | 1000 |

Here $R_*=36/35>1$. At $C=4704000000$ the bound leaves $0\le n\le131$ because $261^4\le C<263^4$. The two exact evaluations in `joint`, by powering all sixteen roots and by the four second-order trace recurrences, give precisely $\{1\}$. There are sixteen dominant roots at infinity and nine at each of the 24 supporting finite places. This example is independent of the archive thresholds.

**Foundational leverage.** This is a quantitative implication from a small sumset and a large class group torsion ratio to a cost at the primes of a four-term equation and a uniform zero bound. It uses the mixed fourth moment of a single independently defined sum. It does not force either input inequality, and the prime-cube assumption leaves general supports and phases open.

### 1.19 A quantitative separation bound for a finite test

**PROVED-FULL [implication | unchecked | class].** In (4) take $A=hA_r+MP$ as there. Write $L=T+1$, $e=F_r+1$, $\delta>0$. When $12e<L$, a negative atom of absolute mass $b$ at $\theta$ satisfies
\[
 \frac{\|F_A^-\|_2}{\sqrt{E_A}}\ \ge\
 b-\tau-\frac{3/\delta+12e}{L-12e}\,\mu^+(\mathbb T), \tag{21}
\]
where $\tau$ is the positive mass at chord distance $<\delta$ from that atom. This gives a finite separation test when a tail mass estimate is available.

Indeed the squared difference counts for an interval of length $L$ have total $(2L^3+L)/3$. Deleting $e$ points changes each count by at most $2e$ and the sum of absolute changes of the squares by at most $8eL^2$. The interval's squared counts, extended by zero, have total variation $2L^2$, so their Fourier sum at chord distance $\ge\delta$ is bounded by $2L^2/\delta$. Division and the product formula of §1.3 give $\rho_A\le(3/\delta+12e)/(L-12e)$ there. Test $-F_A$ against the nonnegative translate $D_A(\cdot-\theta)$, divide by $E_A$ and use Cauchy–Schwarz. Other negative atoms help. This proves (21) for arbitrary moving $P$. The checker tests the finite product identity and the failure of separation on an even dilate. The estimate needs no limit interchange.

### 1.20 The exact reach of the short-product exclusion

**PROVED-FULL [theorem | unchecked | class].** The norm argument of §1.18 gives $UV\ge T=(D/4)^{1/\ell}$ for every nonzero signed relation of prime labels, with coprime positive numerator $U$ and denominator $V$. Even given such exclusions for **all** primes and arbitrary exponents, the implied lower exponent for the quotient size cannot exceed $1/(2\ell)$ in the abstract marked-group model.

For $T\ge2$ take $L=\lceil\log_2 T\rceil$ and by Bertrand choose a prime $2\sqrt T<q<4\sqrt T$. Assign each prime $p$ the label
\[
 (p\bmod q,\lfloor L\log_2 p\rfloor)
 \in\mathbb F_q^\times\times\mathbb Z/(L^2+1),
\]
using 1 in the first slot for $q$. If $UV<T$ and the label cancels, the signed sum of the rounded log entries has absolute value below $L^2$ and hence is zero. Rounding gives $|\log_2(U/V)|\le\sum |e_p|/L<1$. Both numbers are below $\sqrt{2T}<q$, so reduction modulo $q$ forces equality. The group has size below $4\sqrt T(L^2+1)$. Conversely distinct primes below $\sqrt T$ must have distinct labels. Thus the exponent is exact up to logs when this many small labels are available.

For $\ell=3$ replace each cyclic factor of order $m$ by one of order $3m$ and append copies of the cyclic group of order three until the order is comparable to $\sqrt D$. The quotient by 3-torsion is unchanged. The torsion size can then be $\gg D^{1/3}/\log^2 D$, exceeding any constant times $D^{1/4}$. This is a method obstruction. There is no realization claim for these groups as ideal class groups. The checker uses integer bit lengths for the rounded logarithms and exhausts 9,352 coprime short ratios.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.1 Two priced calls versus a computable exceptional set

**CONDITIONAL [implication | unchecked | class].** I checked the exact signatures of [the second closer, §1.3](astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md#L92) against the two pinned manuscripts. V, *Vojta's conjecture and strong Bombieri–Lang*, has SHA-256 `b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a`. W, *The abc conjecture*, has SHA-256 `107a60261f60a2e39ff4b4d6e007b571ad4a49a0401e7a17bc237d619539a4a7`. The grants here are `[trusted_external_import]` at `0a7d702b`, V `thm:obs` 1345–1409, `lem:thresholds` 2795–2814, `aux:elimination` 3394–3415 and `probes:pairing` 4149–4162, W `interface:energy` 878–926 and `EffectiveABC.log_radical_bound` lines 59–64. The two manuscripts supply strictly more input to this route than the solver signatures alone.

The arithmetic tensor compression argument uses a diagonal choice after fixing accuracy and format. The gap between its two errors can beat a dimension loss while allowing the selected format and denominators to grow extremely quickly with accuracy. The obstruction theorem makes that ordering explicit. It prohibits four simultaneous conditions on **one target** — separated probes with adelic saving, small helpers, many distinct prime simulations, and Witt certificates for arbitrarily large primes after all integral data are fixed. A uniform program returning some exceptional equations only gives computability. For any computable tower budget one can inflate an allowed redundant equation by more than that budget. Even a solver returning efficient outputs on some inputs supplies no majorant until the actual choices are priced. In the rational specialization [the exact comparison](astra63_w20_lane4_r9_adelic_a1_and_abc_tower3.md#L274) produces $s=2^{64000(n+3)}$, $k=2^{s^{50}}$, log threshold $2^{k^3}$ and multiplier $3^{2^{k^3}}$. The separate manuscript choice permits six exponentials. Neither is the requested three-level multiplier.

**Why the two-call proposal is different.** For $m=2,3$ its missing reusable lemma has the following testable format. Set $s=8$, $u\ge2^{64}$ a power of two, $E=u^8$, $A=u^{12}$, $L=u^{2^{26}}$, $R\ge L$ dyadic, $B=R^{10^9}$, $K=2^{B^5}$, $X=BK^{20}$, $H>2^{X^3}$. At nonzero entries $a_i$ of log size at most $H$ require $g_i^E\mid a_i$ with loss $\log|a_i|-E\log g_i\le u^{-6}H$. Require a mark $g_*^E\mid F(a)\ne0$ with $H/(4u)\le E\log g_*\le H$ and all pairwise power-gcd logs at most $u^{-50}H$. For three variables $F$ is their sum. For two it is primitive separable homogeneous of degree $1$ to $u$, $F(1,0)\ne0$, log coefficient maximum $\le e^{-401X}H$, with $\log\gcd(a_2,g_*^E)\le u^{-50}H$. The desired output is a nonzero homogeneous integral relation of degree $\le L$, log coefficient maximum $\le4R^{-10}H$. Those hypotheses use values and contacts before any exceptional equation has been selected.

* **Cost check.** The advertised inverse transport constants give $L_0=256,W_0=120,U_s=393216$. The original V formulas give $\gamma^{-1}=40000C_*$, $a^{-1}=4/(\rho\gamma)$ and $C_{\rm dim}=(512/a)^{120}$ for $C_*=R^{100}+4,\rho=R^{-200}$. Consequently $M_{\rm thr}=R^{100000}$ fits. $B>M_{\rm thr}^{1000}$, $K>2^{B^4}$ and $Q^2\mid K^{20}$ for $Q=K^2$. The hypothesis $H>2^{X^3}$ is stronger than V's $2^{X^2}$. The label dimension must be $\le Q$ and the Taylor row/column ratio must be checked separately. The powers are dimensioned before reducing at the certificate prime.
* **Jet check.** §1.17 proves the Bézout and moving-factor algebra. Hensel factorization requires avoiding the leading coefficient and discriminant of the *single* selected factor. V 3957–3999 and 4213–4269 consume two different truncations. In an expansion of $Q_0(Z'+v)$ with $v=Z_0^{p^7}-Z'$, at most $J$ Witt factors and $J$ ordinary factors survive on the product jets. The high block retains $m_0(Z')^{T-2J}$. Keeping $T-J$ would miss one truncation. At helpers only polynomial equalities may be transported. W's energy bound is preserved under ring-polynomial substitution even though degree increases. The checker tests these local mechanisms only.
* **Endpoint check and spare room.** Conditional on exactly this small-relation lemma, the numerical argument even works at odd $n\ge T_6(155)$. For a nontrivial primitive collision of $x^n+3y^n$ clear denominators, then divide the four signed terms by their common gcd, which divides 3 by primitivity. The case of maximum coordinate $M_0\le1$ is injective on the nine inputs. A cancelling pair gives equality or a forbidden valuation at 3 modulo $n$. Otherwise $H\ge n\log M_0-\log3>T_6(154)$ and $R_{\rm rad}\le4\log M_0+\log3$. Take $(u_0,R_0)=(2^{64},T_4(120))$, $(u_1,R_1)=(T_2(32),T_2(58))$. Here $L(u_0)=u_1,L(u_1)=R_1$. The estimate $X^3<2^{B^6}$ and $6\cdot10^9<2^{33}$ give $2^{X_0^3}<T_6(153)$ and $2^{X_1^3}<T_4(91)$. Also $10\log R_0>1000X_1$. For $\eta=u_1^{-80}$ the radical threshold is below $T_5(50)$ since $2^{22}u_1^{80}<T_2(40)$. These estimates give $R_{\rm rad}+T_{\rm abc}+\log3<\eta H$, using $\log M_0\le(H+\log3)/n$. The comparison of constants in this conditional argument leaves 421 replaceable by 155.
* **Why the calls compose.** Effective abc excludes three nonzero terms. For each full-support partition into pairs let $G,G'$ be the pair gcds, $S$ the first pair sum and $h$ the log maximum of its entries. The two gcds are coprime with $GG'\mid S$. On the primitive triple for the first pair the radical costs at most $R_{\rm rad}+\log(|S|/(GG'))$. Hence $h+\log G'-\log |S|<2\eta H$. In particular each pair gcd has log $<3\eta H$. Sorting terms $a,b,c',d'$ by magnitude gives $\log|c'|\ge H-\log3$ and $\log|b|\ge H-2\eta H-\log2$, so $h(a:b)>H/2$. Removing all but the largest $E$-th power divisors loses at most $E R_{\rm rad}$ per contact. Call one on $a,b,c'$ with sum $-d'$ supplies a relation. Divide out the final variable's maximal monomial power and specialize that variable to zero. The resulting nonzero binary form $P_0$ satisfies $c'\mid P_0(a,b)\ne0$ by the rational-root bound. Factoring into content, monomials and primitive irreducibles costs at most $4R_0^{-10}H+u_1\log2+\log(u_1+1)<e^{-401X_1}H$ in log coefficient maximum per factor by Mahler measure. The content and monomial gcds cost at most $4R_0^{-10}H+3u_1\eta H$. Counting the other factors with multiplicity, one must contribute log gcd at least $H/(2u_1)$. Its power part still pays $H/(4u_1)$, and overlaps are bounded by the original pair gcds. Call two gives a binary relation with log coefficient maximum $<H/2$, impossible by the rational-root theorem. This implication handles the inclusive [Row 23](../../statements_only/statements_only/FueterPolyaExplicit.lean#L11) endpoint. The four other [Row 22 clauses](../../statements_only/statements_only/FueterPolyaConjecture.lean#L267) and its strict threshold still need the separate [transfer at lines 293–297](astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md#L293).

**Smallest promotion gate.** Independently certify the full small-relation construction, in particular the preserved directional order after derivative elimination, simultaneous degree and energy after digit substitution, and the ordinary target and helper heights for a single fixed set of probes. I found no failure in the checked algebra and endpoint arithmetic. Neither the local tests nor a signature check verifies the full construction. The two proposed closures remain outside the score. A route to Row 18 would also have to replace the strong near-perfect-power inputs by arbitrary independent forms while preserving (12). Row 39 would have to price all new relations in (13), retaining the global modulus. The two-call argument has neither of these quantifiers.

**CM torsion [implication | unchecked | class].** The [separate CM proposal, lines 38–91](astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md#L38) uses the trusted GRH input for a lower bound $L(1)>1/(1000\log q)$, then CM models, reciprocity and the commutator annihilator $R(u)-R(\bar u)$. It is independent of the high-power jet lemma. Its adjugate step is sound as a polynomial identity. In split coordinates the full mixed difference of the product of $s$ selected coordinates minus the complementary product, taken in the $s$ selected coordinate directions scaled by $b=\det B$, is $b^s$ with no factorial. At small primes the increments must be integral before scalar extension. The factor $2p^{1+v_p(h_p)}$ keeps the 2-adic logarithm on the correct domain. The proposed bound $U^{68g((2g)!)^3}$ with $U=(2d)^{2^{24}g^7}$ has exponent log below $64g^2$ after converting to base $2d$, hence fits the printed Ackermann allowance. Promotion requires the marked CM model and commutator descent on the actual compositum, including the conjugate-field index. Simple non-CM factors and the separate field properties of Row 35 are outside that claim.

### 2.2 Bridge A under the five hostile tests

**CONDITIONAL [implication | unchecked | class].** The [four-axis report, lines 57–84](carbon_w20_paid3_common_theory_duality_and_bridge_a.md#L57) identifies five obstacles. I separate coefficient failures from global impossibility assertions.

1. **Exceptional curves.** On the stack $\lambda_2=13\lambda_1-\delta$ and $\kappa=12\lambda_1-\delta=(12\lambda_2-\delta)/13$. The ambient deduction retains a node debit. On a curve the available log line is intrinsic. If $c_V=\deg\kappa/\deg(K_V+D_V)\ge12/13$, a flat truncated coefficient costs more than $3/m$ for one node of thickness $m\ge4$. The archive takes an infimum over models, so the exhibited model only gives $\tau\le3/m$ unless minimality is proved. This strengthens the obstruction to a termwise comparison. It does not prove that a particular exceptional curve is compulsory, or that every global argument fails. At $g=2$ the deficit $D(s)=2-\rho_2(s)$ on the two columns $(1,5),(5,1)$ gives $D(1/3)-2D(6/5)=4/9$. Even an additive crossing rule needs a price.
2. **Metric.** On $zw=t$ the integral of $|(dz/z)^2|$ on the collar grows as $\log(1/|t|)$. The logarithm of that norm has a log-log term. A continuous metric on a fixed nonvanishing extended frame has bounded logarithm there. [The determinant definition](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L162) takes an infimum over determinant-one bases and subtracts the one-form determinant. A single divergent section does not settle the resulting determinant comparison or its direction. A uniform estimate on the quotient metric and all crossing strata is the missing gate.
3. **Coarse ramification.** Subtracting the genus-three hyperelliptic ramification class $9\lambda_1-\delta_0-3\delta_1$ from the stack expression yields $4\lambda_1+2\delta_1$ on pullback. Direct use of the stack formula on the coarse space fails. A level cover still owes its different and boundary charges.
4. **Ampleness.** Toroidal $\lambda$ is trivial on positive-dimensional contracted fibers at rank-one boundary for $g\ge2$. The requirement `Ample H` in `TruncatedVojta.lean` line 386 therefore fails there. The same *frozen theorem* *(pinned Tier-1 external import)* allows a **singular projective ambient variety**, resolving each test separately at lines 303–329, 364–392. This suggests using an ample Hodge power on Satake and resolving its boundary, avoiding the need to assume a new semiample theorem merely to state the application.
5. **Effectivity.** An existential real intercept in `height_bound_on_open` or even a partial recursive solver on its legal codes supplies no comparison to the single computable BMY function, or to the fixed row 28 of Ackermann in [HeightConjecture](../../statements_only/statements_only/HeightConjecture.lean#L303).

**A conditional proof of the Satake threshold.** Fix a neat Siegel level and $H=\lambda^m$ ample on Satake. Assume the canonical unipotent logarithmic extension of the weight-one variation on the resolutions, the comparison of its determinant with the pulled-back Hodge power, degree-zero semistability of the logarithmic Higgs bundle on general test curves, and movable-curve duality. Then the geometric threshold in the comparator is $2/(gm)$. For $g>1$ this is strictly below the ambient $(g+1)/m$.

Indeed take a resolution $Y$ of any positive-dimensional tested locus, $D$ its reduced inverse boundary. On a general complete-intersection curve on any smooth modification use the restricted pullbacks of the Hodge bundle $E$ and $F=\Omega_Y^1(\log D)$. Every subbundle of $E^\vee$ is Higgs invariant, so $E$ is nef. Generic immersion and dual Kodaira–Spencer give a generically surjective $\operatorname{Sym}^2 E\to F$, so $F$ is nef on the curve too. Put $\ell=\mu_{\max}(F)\le\deg F$ and $\beta_1\ge\cdots\ge\beta_g\ge0$ the repeated slopes of $E$. If $\beta_i+\beta_{g-i+1}>\ell$ for $i\le(g+1)/2$, let $A=E_{\ge\beta_i}$ and $B=(E^\vee)_{\ge\beta_i-\ell}$. Their ranks satisfy $r\ge i>s$. By the slope inequality the Higgs map sends $A$ into $B\otimes F$ before contraction to curve differentials. Then $A\oplus B$ is invariant of degree at least $r\beta_i+s(\beta_i-\ell)>0$, a contradiction. Summing gives $2\deg E\le g\deg F$. Movable-curve duality gives pseudoeffectivity of $K_Y+D-(2/g)\lambda$. One may resolve the graph to a toroidal compactification first and push the inequality down, provided the extension agrees and no interior exceptional divisor is charged as boundary. Bigness of the pulled-back Hodge power gives log general type. The diagonal modular family of $g$ identical elliptic curves has numerator $2\deg\lambda_{\rm ell}$ and denominator $gm\deg\lambda_{\rm ell}$. Log Riemann–Hurwitz on the normalization of its image gives the reverse bound.

The smallest remaining geometric check is uniformity of these logarithmic bundle identifications and semistability on all allowed modifications, with exactly the printed reduced boundary. Then one still needs arithmetic descent, the top-form metric, the level-field different and the printed intercept. See also the [independent curvature route](astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md#L739). The diagonal tests sharpness only.

### 2.3 Remaining estimates in analytic and prime arithmetic

* **Signed spectral estimate [conjecture | unchecked | universal].** Prove (7), or its two degree-four coordinates for (8) when combined with location. The smallest analytic experiment with a chance of promotion is an upper bound on the integrated mixed prime-power convolutions uniform in window length at one fixed integer modulation. A finite list of zeros or a calculation of several local coefficients cannot imply the limsup.
* **Ideal classes [conjecture | unchecked | class].** An independent long oriented norm count giving $E_B/4^{|B|}\le C((d+1)\ell,g)D^{1/(g+1)}/h_K$ for selected prime sets would give the refined torsion bound by (9) in its range. Here $C(t,g)=T_5(2^{7(t+4)^4}(g+1)^6)$. With $h_K=D^{1/2+o(1)}$ and subpower torsion the target collision scale is $D^{-1/2+o(1)}$. The torsion order itself is an integer and never has that negative exponent. The other field-count clauses do not follow from (9).
* **Sum and product [implication | unchecked | class].** On either edge set $A\times B$ or $A\times C$ with operation $+$ or $\times$, a deterministic valuation filter retaining at least $N^{-\epsilon/3}$ of the edges and squared fiber count at most $N^{\epsilon/3}$ times the retained count gives the strict alternative by Cauchy for $N>1$. Section 1.14 proves this type of decoding for one class at sufficiently large $N$. A uniform selection law across arbitrary number fields and mismatched sets is open. The full-rectangle version fails. The septic degree obstruction and the rank-two zero bound both depend on keeping the individual paired coefficients.


### 2.4 Which parts of the four-axis proposal can be used

**CONDITIONAL [implication | unchecked | class].** The [proposed signed inequality, §2.1](carbon_w20_paid3_common_theory_duality_and_bridge_a.md#L120), calls its source embedding primitive but subtracts a possible saturation index. For a primitive integral submodule in the usual sense this index is one. To have a nontrivial index one must specify an unsaturated input and its saturation separately. More importantly the proposed numerical right side gives neither a vanishing error at a single signed pole nor a lower bound for a fixed positive regulator. The displayed expression has no explicit phase or regulator term. A primitive-recursive output format has no specified comparison with a particular tower. These are missing implications even if every diagnostic separates its assigned pair. For a simple countercheck to the proposed pricing convention, $T_4(12n+90)$ is primitive recursive and exceeds the Row 02 multiplier at every $n$.

A replacement on the compact quaternionic locus should first minimize by (18). The exact residual lower bound is now on the covolume of that lattice **in the point metric**. A lower bound $R(P)\ge c h_D^4$ for nonzero orbits would imply $h(P)\ge(c/36)^{1/4}h_D$. Conversely a uniform lower bound $h(\epsilon P)\ge a h_D$ over units would imply $R(P)\ge9a^4 h_D^4$ by (16). These two observations by themselves give no leverage toward proving either hypothesis. They specify which metric to estimate. For the normalized [Pazuki slope model](carbon_w20_ultrab_seat5_noncm_ls_diffuse_poles_and_surfaces.md) the $+h_D/2$ cost leaves $(n-h_D/2)/n^{19}$. The maximum over positive real $n$ occurs at $19h_D/36$ and scales as $h_D^{-18}$. At $h_D=36$ the integer optimizer is 19. This is a test of the proposed one-fiber deduction, with no claim about every use of the underlying height theorem. The [scope correction](opus55_s3_w20_audit_row18_seat5_seat4_hodge.md#L173) matters.

The compact case has no toric place to supply the missing term. A torsion multisection of degree $N^{4m}$ pulls the relative canonical height bundle back with degree zero. Subtracting a positive multiple of the base canonical bundle of degree 20 gives degree $-20\varepsilon N^{4m}$. This immediately rules out nefness. Inferring failure of pseudoeffectivity needs the extra covering or top-intersection argument in [the compact-family analysis](carbon_w20_paid1_qm_x6_arakelov_and_b5_goodplace.md), since a negative curve alone is insufficient. Similarly the real quadratic norm witness in `slopes` tests a single-coordinate parity deduction. A good-place estimate for two dependent multiples has not been established.

## 3. HUNCHES & UNEXPLORED BRIDGES

### 3.1 Candidate Master Theory Blueprint

**HALF-PROOF [conjecture | unchecked | class].** The smallest common object I can currently substantiate is an integral module with its maps, metrics and a specified finite observation. It is useful to record the following definition so that a proposed comparison can actually be falsified.

* Start with a labelled free integral module $L=\mathbb Z^\Omega$, a matrix $A:L\to M$ to a second marked lattice and the flag of rational subspaces specified by the data. Record the input and saturated images separately, the Gram forms at infinity and the elementary divisors at each finite place. For any positive integral capacities $t_\omega$ push counting measure on $0\le c_\omega\le t_\omega$ forward by $A$. Its generating function in the group algebra of $M$ is $\prod_\omega(1+[A e_\omega]+\cdots+[t_\omega A e_\omega])$. Translation makes the same definition work on centered boxes. The first dilation at which a mark occurs gives its integral lifting cost. This definition is independent of any comparison theorem.
* A second observation on the same finite set may use an integral polynomial $f(c)$ and an abelian-group label $\lambda(c)$. Send a basis vector to the corresponding delta function at $(f(c),\lambda(c))$. For weights $w_c$ the output Fourier polynomial is $\sum_c w_c e^{ix f(c)}\chi(\lambda(c))$. With unit weights its squared norm counts collisions, and the squared norm of the convolution counts colliding pairs. With complex weights use the corresponding Hermitian products. One can condition on a residue cell before applying the map. Keep complex coefficients until after applying the indicated linear map. For an Euler series truncate the input by $\log n\le Y$, multiply by the shifted triangle kernels of §1.6, and take the Gram form of the resulting columns in $L^2[0,Y]$. This is still a finite calculation aside from the explicit main term. Local inverse coefficients enter before squaring.
* Price a component by its degree $\Delta$ and arithmetic height $H$. A proper pulled-back cut acts by the triangular matrix $\left(\begin{smallmatrix}e&0\\v&e\end{smallmatrix}\right)$ on this column. Compare on a branch by matrix products as in (12), on a list by summing costs. Passing from the rational span to the integral image incurs the index and the least quotient slope in (6). An endomorphism orbit also carries its point Gram form. Without this additional input, changing a generator by a unit destroys the claimed scalar calibration.

There are actual common operations here. With $A e_\omega$ the tensor words the support gives (1)–(3), and its distinct outputs give (4) and (21). With the graph projection modulo a dyadic level, the same pushforward gives (5) and reads a quotient of exterior heights via (6). With $f(c)=\prod_p(1+(p-1)c_p)$ on a Boolean box, the class character gives (9) and the mixed moment proves §1.18. A sum of traces on the same box gives the product roots there. With the Euler weights the transform of the kernel computes a **falling factorial** of the signed order before taking its norm. These are verifiable changes of observation, with no input archive truth value.

**What this still lacks.** A.1 controls local errors and modular ranks. H.1 controls selected realizations for admissible entropy and transport data. No source result assigns a uniform upper bound for the shear of the least Lie hull from the supplied projective presentation. No source result supplies (7) or the long relation estimates for (9). The [structural audit](fable52_bedrock_w20_hostile_audit_openai_math_382_383.md#L18) also distinguishes the elementary matrix comparison from higher-order tensor and Witt arguments. One cannot infer a dependency of every period proof on the full H.1 theorem from the appearance of an entropy. The parallel between these two comparisons is demonstrated here on restricted blocks.

**Working hypothesis to attack.** On special loci presented by small equations, bound the upper conditional entropy of the graph of the least rational Lie hull by constructing a spanning set of small *annihilating covectors* from equations of the orbit before finding its integral generators. A falsifiable intermediate target for any such proposed construction is as follows. For codimension $m$, suppose its $m$ independent primitive rows have lengths $\le C$ and its index in the saturated annihilator is $I$. Then $\Delta(U)\le C^m/I$ by the exterior product and primitive duality. Equations (5)–(6) turn this into both a displacement reading and a bound on the last generator, sharpened by $\delta(U)$. The real missing step is to exhibit those rows at the supplied model price. Their existence cannot be inferred by assuming the desired optimal-subvariety conclusion.

### 3.2 Backwards map from every unmodified statement

**HUNCH [conjecture | unchecked | universal].** This is a dependency proposal, with 41 direct links to the exact declarations. Each right-hand cell gives the mathematical operation to be paid for or a specific outstanding test. An entry without a section reference is a research target. Only **C** denotes an existing trusted paper closure. Rows 22 and 23 remain proposals under review. The earlier [archive inventory](astra63_w20_41file_archive_closure_map_and_standalone.md#L273), [geometric residuals](astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps.md#L544) and [ledger](../../STRENGTH_LEDGER.md#L16) fix the signatures and scoring. The module letters distinguish four operations and avoid confusing the two historical numberings of the four axes.

| Letter | Independent operation | Decisive obstruction |
|---|---|---|
| Z | Integral image, quotient metric, endomorphism action | Endpoints, saturation or point density omitted |
| S | Signed character projection and Euler convolution | Sign lost before variation |
| P | Degree and height of cuts and certificates | No majorant after pullback |
| A | Labelled addition, products and phase variation | Ignoring repeated exponents or mixed moments |

| Row | Archive declaration | Operations | Existing route or remaining mathematical price |
|---|---|---|---|
| 01 | [AbcInequalityFields](../../statements_only/statements_only/AbcInequalityFields.lean#L82) | Z P | Preserve both sharp absolute-degree intercepts and the all-degree polylog term. A cut at fixed degree gives no uniform coefficient on the discriminant. |
| 02 | [AbcInequalityRationals](../../statements_only/statements_only/AbcInequalityRationals.lean#L46) | Z P A | Bound even one surviving excess profile in the next band of §1.12 at $T_3(12n+90)$. The multiplicity bound permits a singleton. |
| 03 | [AbcInequalityRelative](../../statements_only/statements_only/AbcInequalityRelative.lean#L67) | Z P | Carry relative degree, base discriminant and logarithmic degree separately. A positive power of base degree multiplied by its discriminant exceeds the budget. |
| 04 | [ArtinHolomorphy](../../statements_only/statements_only/ArtinHolomorphy.lean#L57) | S | Prove (7) on the nontrivial irreducible characters over the rationals with the true ramified factors, then induce as in §1.6. |
| 05 | [BogomolovMiyaokaYau](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L320) | Z P | Control all four determinant estimates, especially the node infimum and the quotient norm across every stratum in §2.2, with one computable function. |
| 06 | [BombieriLangConjecture](../../statements_only/statements_only/BombieriLangConjecture.lean#L223) | Z P | Pay for the given ordinary pluriforms, the row-17 exceptional equation and the absolute-height bound after descent. |
| 07 | [BombieriLangHeights](../../statements_only/statements_only/BombieriLangHeights.lean#L424) | Z P | Retain the original projective and logarithmic slopes, the hyperbolic clauses, and one partial recursive procedure on valid codes. |
| 08 | [BombieriLangHypersurface](../../statements_only/statements_only/BombieriLangHypersurface.lean#L190) | Z P | Compress the list of exceptions to a single hypersurface with degree and unnormalized height paid. The branch bound (12) alone does not pay for a list. |
| 09 | [ClassGroupsAndFields](../../statements_only/statements_only/ClassGroupsAndFields.lean#L137) | A S P | Control long oriented norm counts in §1.8. The five field and torsion estimates in both constant regimes still require the support, discriminant and index counts. |
| 10 | [DedekindConjecture](../../statements_only/statements_only/DedekindConjecture.lean#L22) | S | Use genuine difference characters. In the binary icosahedral tower only (8) remains after the stated inductions. Other groups need their own tests or (7). |
| 11 | [EffectiveFaltings](../../statements_only/statements_only/EffectiveFaltings.lean#L119) | Z P | Bound the coefficient contribution for off-coset points independently of the point field and construct the required addition laws. |
| 12 | [EffectiveFaltingsCosets](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L428) | Z P | Pay the separate off-coset, uniform and representative costs at jumps 5, 4 and 6, including the sized subgroup equations. |
| 13 | [EffectiveMordell](../../statements_only/statements_only/EffectiveMordell.lean#L106) | Z P | Bound both coordinates of every remaining plane point, including points on a finite cut, and retain the genus dictionary. |
| 14 | [EffectiveMordellSharp](../../statements_only/statements_only/EffectiveMordellSharp.lean#L121) | Z P A | Control the special homogeneous and superelliptic bounds, the full plane case and the integral Siegel case at their separate costs. |
| 15 | [EffectiveRidout](../../statements_only/statements_only/EffectiveRidout.lean#L50) | Z P | Keep the finite norm product and strict error at the inclusive denominator threshold. A weak limiting inequality can lose equality cases. |
| 16 | [EffectiveRoth](../../statements_only/statements_only/EffectiveRoth.lean#L24) | Z P | Control the denominator without assuming coprimality and match the smaller printed degree and accuracy factors. |
| 17 | [EffectiveShafarevich](../../statements_only/statements_only/EffectiveShafarevich.lean#L99) | Z P | Recover a plane model of degree at most $8g-8$ with the ground sum over bad primes and row-28 cost. |
| 18 | [EffectiveSubspace](../../statements_only/statements_only/EffectiveSubspace.lean#L72) | Z P | Construct the component outputs in §1.11 at the exact single bound with the unchanged ground-field normal. |
| 19 | [ErdosSzemeredi](../../statements_only/statements_only/ErdosSzemeredi.lean#L60) | A | Select edges at the strict asymmetric threshold and pay the separate many-fold constant. The filtered layers in §1.14 and the small-sum alternative in §1.18 are restricted cases. |
| 20 | [ExtendedRiemannHypothesis](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8) | S **C** | The trusted Dedekind comparison already yields zero location. The last coordinate of (7) is a separate sufficient input. |
| 21 | [FourTermEquation](../../statements_only/statements_only/FourTermEquation.lean#L34) | Z P A | Use the ratio prices (11) and (19). General prime spreads, zero coordinates, units of number fields and the raw coefficient slope remain. |
| 22 | [FueterPolyaConjecture](../../statements_only/statements_only/FueterPolyaConjecture.lean#L279) | P A | Combine the four pairing clauses with odd-power rigidity at the strict threshold. The conditional arithmetic composition is in §2.1. |
| 23 | [FueterPolyaExplicit](../../statements_only/statements_only/FueterPolyaExplicit.lean#L16) | P A | Prove the two small-relation calls at the inclusive six-level threshold. The moving gcd part is proved in §1.17. |
| 24 | [HeightConjecture](../../statements_only/statements_only/HeightConjecture.lean#L303) | Z P | Test the reciprocal of the intrinsic $2/g$ threshold in §2.2, then pay the top-form lattice, stable precision, model, occurrence and row-28 clauses. |
| 25 | [LangSilvermanConjecture](../../statements_only/statements_only/LangSilvermanConjecture.lean#L376) | Z P A | Obtain a genuine lower bound for the point metric on simple non-CM orbits after §1.16 and the good places in §4.3. Also retain regulator and counting clauses. |
| 26 | [MordellPlaneCurves](../../statements_only/statements_only/MordellPlaneCurves.lean#L67) | Z P | As in 13 retain the maximum coordinate in the valuation-genus presentation, with the stated field degree and individual coefficient bound. |
| 27 | [PolynomialValues](../../statements_only/statements_only/PolynomialValues.lean#L53) | P A **C** | The trusted effective or truncated Vojta route and the classical fiber count give all three leaves. The sector statements alone would miss the count. |
| 28 | [SerreUniformityQuestion](../../statements_only/statements_only/SerreUniformityQuestion.lean#L105) | Z S P | Bound exceptional image primes at both degree thresholds and the field-discriminant and rational thresholds. Retain determinant surjectivity for the full image. |
| 29 | [ShafarevichVarieties](../../statements_only/statements_only/ShafarevichVarieties.lean#L240) | Z P | Pay for change of coordinates, extension and descent, including the computable format exponent for polynomial degree dependence and both types of lists. |
| 30 | [SharpMordellConjecture](../../statements_only/statements_only/SharpMordellConjecture.lean#L782) | Z P | Preserve the pointed-curve discriminant and cotangent heights, chosen forms, infima, families and the two rings in the printed iterations. |
| 31 | [SkolemPositivity](../../statements_only/statements_only/SkolemPositivity.lean#L201) | P A **C** | The trusted effective Vojta route supplies the ten clauses with a computable sign cutoff. It supplies no listed formula for 32. |
| 32 | [SkolemProblem](../../statements_only/statements_only/SkolemProblem.lean#L172) | P A | Use §1.13 to retain only the periodic-zero and two sign tests. Equations (10) and (20) give the zero clauses on independent trace products. |
| 33 | [SzpiroConjecture](../../statements_only/statements_only/SzpiroConjecture.lean#L188) | Z P | Pay the minimal discriminant at slope $6+\epsilon$, including tame conductor, logarithmic error and the separate rational minimal equation test. |
| 34 | [SzpiroConjectureSharp](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L249) | Z P | Control the three simultaneous heights at the two-level budget. Include every Tamagawa exponent in the rational clause. |
| 35 | [TorsionConjecture](../../statements_only/statements_only/TorsionConjecture.lean#L85) | Z S P | The CM commutator method in §2.1 concerns a subclass. The field predicates and all simple non-CM factors still need the printed polynomial degree dependence. |
| 36 | [UniformBombieriLang](../../statements_only/statements_only/UniformBombieriLang.lean#L99) | Z P | Construct the separator and cover at Ackermann row 23, retaining the non-domination and generic-point predicates after specialization. |
| 37 | [UniformMordellCount](../../statements_only/statements_only/UniformMordellCount.lean#L70) | P | Price a uniform count at the exact sixteen iterates of the growth operator. Finiteness on each curve is insufficient. |
| 38 | [UniformMordellCountSharp](../../statements_only/statements_only/UniformMordellCountSharp.lean#L113) | Z P | Pay the sharper row-11 count and the row-18 small model when the strict point threshold is exceeded. |
| 39 | [VojtaConjecture](../../statements_only/statements_only/VojtaConjecture.lean#L384) | Z P | Control both exits of (13) uniformly after the next cut. Keep the global modulus, both endpoint limits and the independent all-degree discriminant factor. |
| 40 | [ZilberPinkConjecture](../../statements_only/statements_only/ZilberPinkConjecture.lean#L310) | Z P | Match pure and mixed special hulls, defects and weights at Ackermann rows 22 and 26 with bounds on both count and complexity. |
| 41 | [ZilberPinkHeights](../../statements_only/statements_only/ZilberPinkHeights.lean#L392) | Z P | Construct models and retain the actual supplied pure coordinates through all integer equations, optimal points and Lie generators. §§1.4–1.5 treat a restricted change of model. The mixed costs remain. |

## 4. FAILED / REFUTED / NEGATIVE REGISTER

### 4.1 A list of four necessary coordinates is not a theorem of logical necessity

**BARRIER [counterexample | unchecked | class].** Read $\mathfrak D_4$ as a collection of diagnostics for the specified projections. To prove a loss of information it suffices to display two inputs with the same retained data and distinct outputs. To deduce impossibility of *every* common theory one would need a factorization theorem for every allowed proof through the retained data. No such hypothesis is available. In particular §1.6 recovers signs from a positive square norm by changing the input before squaring.

The pairing on the four marked quaternion basis vectors gives the sharpest contradiction to the proposed scalar invariant. The determinant of the **trace** matrix really is 36. For a **point**, (17) gives the missing factor. Right multiplication by $2+j$ preserves the order, and on the model $S=1$ the height ratio is ten, the determinant ratio one. Even without realizing that specific model by a point, the two-unit contradiction in §1.16 works on any nontorsion algebraic orbit. A nonzero order orbit need not be saturated in the full Mordell–Weil lattice either. Replacing a point by twice that point scales its four-dimensional orbit by two and gives index 16 inside the previous orbit. The zero criterion for torsion survives.

In the integral source test the equal local descriptions in §1.2 conceal $1$ versus a growing lift. Conversely even retaining one arbitrary dyadic level is insufficient. For $M=Q=16$, the graph of 256 has identity shear modulo 256 and height $\log\sqrt{65537}$. For any fixed band, shear by $B$ and by $-B$ give the same entropy via reflection of the residual output digits. The height cap in (5) and a separate sign observation matter. The two CM examples give identical determinant exponents with differing generator exponents. Subtracting two displacement lower bounds to infer a quotient upper bound would be logically invalid.

### 4.2 Exact hostile sign packets

**REFUTED [counterexample | unchecked | finite_test].** For the $A_5$ convolution kernel, let $D=m+3p+4z+5w$ and $R=p+4z+3w$. The [ramified formula](astra63_w20_r14_41959_first_zero_4pt_and_folding_escape.md#L54) is $r_5=[m+z]+9[p+z]+25[w]$ where brackets indicate nonzero residue modulo five. The checker reduces the actual $60$ by $60$ matrix at all 125 triples.

| Formal packet | $D$ | $r_5$ | $R$ | $\binom z4^2$ |
|---|---:|---:|---:|---:|
| $(5,3,3,-3,1)$ | 16 | 35 | $-3$ | 225 |
| $(5,3,3,3,1)$ | 40 | 35 | 21 | 0 |
| $W_1=(1,1,1,-1,0)$ | 3 | 9 | $-2$ | 1 |
| $W_2=(2,1,1,-2,1)$ | 5 | 25 | $-3$ | 25 |
| $(3,0,0,1,0)$ | 7 | 10 | 4 | 0 |
| $(3,2,2,-2,0)$ | 7 | 10 | $-4$ | 25 |

The first pair has identical matrix squares. The negative member still has minimum three-point principal determinant 224. A shift of 45 distinguishes that pair but gives full rank for both $W_i$ and twice the negative member. For $m=1$ the rank-nine test for $R<0$ additionally needs $D=3$ or $6$. It is not a test for every $z<0$. At $m=3$ even the combined data $(D,r_5)$ can agree while $R$ changes sign. None of these packets is asserted to be a divisor of a genuine Euler product.

For $\mathrm{SL}_2(\mathbb F_3)$ the real virtual degree-two character $V(\chi+\chi^2-1)$, $\chi$ of order three, passes every induced-linear test and pairs negatively on 12 of the 225 ordered joins, the distinct order-three subgroup pairs. This refutes monomial generation there. The classical tetrahedral input rules out the negative character in the arithmetic setting. For $2.A_5$ the four raw spin rays are $(-1,0,1,0),(0,-1,1,0),(0,0,-1,1),(-1,-1,0,1)$. The first two conjugates are tested in the rational sum in `binary`. Their individual orders are evaluated in `spectral`. The raw negative masks involve 240 ordered pairs. Only the third ray passes $q\ge0$, and §1.7 shows why degree 57 can be removed from the independent conditions. For $B=2a+2b+4c+6d=2(u+v+h)$, the [R16 refinement](astra63_w20_r16_universal_a5_primesum_central_residue_and_artin_bridge.md#L109) gives $R_{73}=R+B-4h$. At fixed even $B$ the enlarged cone realizes every value from $R-B$ to $R+B$ in steps of four by $(B/2-h,0,-h,h)$ for $0\le h\le B/2$. At $B=2,R=0$ it gives both signs. This distinguishes a finite virtual cone from an actual pole. The finite-measurement barrier in [R16 §1.5](astra63_w20_r16_universal_a5_primesum_central_residue_and_artin_bridge.md#L126) does not apply to the whole unbounded sequence of actual Euler windows in (7) or the moving supports in (4).

### 4.3 The bad-place ceiling survives with its corrected constant

**BARRIER [implication | independent_audit | class].** Use the phase and height weights of [B5](carbon_w20_ultrab_seat5_noncm_ls_diffuse_poles_and_surfaces.md#L51) with the [pair correction](opus55_s3_w20_audit_row18_seat5_seat4_hodge.md#L193). In base-two logarithms let $p^2+i<w_i<p^2+i+1$ for $1\le i<p$, $p$ an odd prime. Write $b(x)=6x^2-6px+p^2$ on least residues modulo $p$. For $p\nmid l$ the sum of $b(il)$ is $-p(p-1)$. The contribution from the constant $p^2$ part of the weights is $-p^3(p-1)$, and the positive perturbation is strictly less than $p^3(p-1)$ since $b\le p^2$. For $p\mid l$ all phases reset. Thus the normalized bad term $B(l)$ is negative off period and equals $H/12$ on period. For arbitrary distinct multiples and nonnegative pair weights, comparison with the exact global cost $(l_r-l_s)^2 h(P)$ gives
\[
 \sup_{l\ne0} B(l)/l^2=H/(12p^2).
\]
The pair $p,2p$ attains this coefficient. Frequency attenuation of positive squared Fourier sums cannot increase the full discrepancy after the same diagonal subtraction. The obsolete $H/(24p^2)$ cap is false. It is the ratio to $H$ that tends to zero. This obstruction concerns only certificates using these bad terms and the indicated pair cost. It leaves the good and infinite places available.

### 4.4 Two distinct failures of generator statistics

**EXACT-COMPUTED [counterexample | unchecked | finite_test].** For $p_j=2236133941+223092870j$, $0\le j<16$, the 16 primes have energy 2736. Only 13 fit one dyadic interval. Nevertheless
\[
 p_0p_5+p_4p_{11}=p_1p_2+p_3p_{14},\qquad
 p_3p_4+p_6p_9=p_2p_5+p_7p_8 .
\]
The second identity lies inside a dyadic interval. Both are exact by comparing coefficients of the step and start. Reducing the middle layer on the first fourteen letters modulo either of the two remaining primes leaves only 980 of 3,432 possible labels. For the first twelve letters, each of the two disjoint two-prime blocks used in the verifier distinguishes all 924 labels. No general injectivity follows.

**Stronger matched control.** Put $m=420420$ and concatenate
\[
 (ms+t,mt-s,ms-t,mt+s)
\]
at $(s,t)=(135375241,156786631)$ and $(137447311,222402181)$. Denote the eight primes $a,b,c,d,e,f,g,h$. Replace only $a=56914615607851$ by $a+598=56914615608449$. All nine primalities are certified recursively using the primitive roots $17,2,2,2,38,2,19,7,3$ and the factorizations of their predecessors. Each eight-letter set lies in one dyadic shell above $2^{45}$. Each has 256 distinct subset sums, generator energy 120, and no nontrivial additive relation with coefficients in $[-7,7]$. The two signed half-sum lists each have $15^4$ distinct values and intersection $\{0\}$.

All primes split at discriminant $-23$. The two forms with leading coefficient $a,a+598$, respective middle coefficients $40916006301931,23000432069159$, and discriminant $-23$ reduce to the same form $(2,-1,3)$. Retain these orientations and identify the other primes. Every labelled class product then agrees, for every torsion quotient. Yet originally
\[
 ae+bf=cg+dh,\quad af+dg=be+ch,\quad ag+df=bh+ce,\quad ah+bg=cf+de .
\]
The ordered-sum histogram on the whole product cube has multiplicities $1,2,4$ with frequencies $256,32632,4$. After replacement only $1,2$ with frequencies $256,32640$ remain. The respective energies are 130848 and 130816, and on weight two they are 1572 and 1540. These exact data refute recovery of the cube energy from generator dissociation, generator energy and all the class labels. They do not violate Row 19. The unbounded-size obstruction to an unfiltered energy proof is (15).

The order-five control is equally specific. Replace $\operatorname{Tr}(\alpha^n)+\operatorname{Tr}(\beta^n)-144$ by $\operatorname{Tr}(\alpha^n)+2\operatorname{Tr}(\beta^n)-256$. Both vanish at one and have the same five root valuations. The new coefficient determinant is $1-4=-3$, so the product proof no longer applies. A separate moving-phase obstruction is
\[
 2\cdot5^{n+S}-2\cdot25^{\min(n,S)}\Re((3+4i)^{|n-S|})-1 .
\]
For fixed $S$ the second term is $2\Re((3-4i)^S(3+4i)^n)$. The value at $S$ is $-1$ and all other values are at least 1 by integrality and the nontorsion ratio. The order is four, with base roots independent of $S$. The initial height changes. A cutoff seeing the period alone fails.

### 4.5 Global cuts and endpoints

**REFUTED [counterexample | unchecked | class].** A newly admitted relation in (13) cannot by itself reduce a surface to a finite list. On $(\mathbb P^1)^2$ use the four standard charts, $g=5$, $\tau=(x,y)$, boundary zero, canonical form $dx\wedge dy$, ample divisor $(1,1)$ and sections $(1,x,y)$ with $m=1$. The two coordinates or their inverses give $q+s=5$, the local canonical factors are signed products of $x^2,y^2$ or 1 and the ample factors are products of inverse chart coordinates or 1. All have defining equations of total degree at most five and mass at most two. Work over $\mathbb Q$ at $x=2^e$, $y=2^L\sqrt[3]2$ with $e=T(8,1)>G(5)$ and $L>e^2+e$. These are degree-three points in every chart away from the fixed exceptional support. No current cut polynomial of degree $e$ and mass $\le2^e$ vanishes. Indeed no nonzero coefficient polynomial in $x$ can vanish at $2^e$ within the mass budget by the rational-root theorem. After substitution the mass in $y$ is at most $2^{e^2+e}$, bounding every root by that value. At the next bounded cut $x-2^e$ is allowed and excludes the entire family. The heights are unbounded. This is a counterexample to the finite-list inference, with no claim of a Vojta violation.

Nor can one retain a continued fraction literally under deletion. For $(3,125,128)$ take $C=64$, $s=23$, $t/x=1/3$. Dividing $C$ by two gives $C'=32$, $s'=23$ and $t'/x'=2/3$. Both meet the strict convergence criterion. Finally the [latest rational control](fable52_bedrock_w20_hostile_audit_openai_math_382_383.md#L511) has $r=67121$, $q=463297$, $q^2\Vert r^{16}+16$ and
$r^{32\cdot511}>(2r(r^{32}-256)/q)^{512}$. It refutes a multiplier of one at exponent $1+1/511$ on the split triple. It has no force against the printed multiplier.

### 4.6 Proposed rows for ACTIVE_ERRATA.md

These rows are proposed for the coordinator. The tracked register is untouched. Earlier corrections to B5, the sign at the last harmonic derivative and the height-dependent exact-hit cutoff are retained, including the [newest sign witness](astra63_w20_closer1_r3_mordell_audits_and_lean_bridges.md#L906) modulo seven. An independent audit of the new arguments is requested before promoting them.

| Source | Inference tested | Result | Replacement | Evidence |
|---|---|---|---|---|
| `a4u1-QM` | Pointwise trace pairing and $R=36h(P)^4$ in the four-axis theorem | REFUTED | $R=36h(P)^4\operatorname{Nrd}(S_P)^2$. Four units detect minimum height $m$ with $9m^4\le R\le36m^4$. Trace determinant and torsion vanishing survive. | §1.16, `orb` |
| `a4u1-MARK` | One residue level or determinant recovers a generator bound of the same exponent | REFUTED | Bound wraparound by height, then use a minimum hyperplane covolume. At $k\ge6$ the lift secondary cost is at most $\lceil(b-1)/(2k)\rceil$ on (3). | §§1.1–1.4 and 4.1 |
| `a4u1-SIGN` | Static squares or all modulus information have the same sign loss | REFUTED | Static squares lose the sign. Analytic variation retains it. At $2.A_5$ add the tetrahedral induction, then test $z$ and $R_{73}$ only. | §§1.6–1.7 and 4.2 |
| `a4u1-CUBE` | Oriented classes and bounded generator dissociation determine product-cube energy | REFUTED | Same labels and generator energy 120 give full energies 130848 and 130816. Use mixed moments. Short relations alone have the exponent ceiling of §1.20. | §§1.18, 4.4 and `matched` |
| `a4u1-EDGE` | A near-full vertex subset always has small additive or multiplicative energy against the entire second set | REFUTED | (15) defeats it at arbitrarily large admissible sizes. Filtering edges gives an injective quarter of the sums in this class. | §1.14 and `layers` |
| `a4u1-PRICE` | Each new bounded-degree relation makes the height search finite, and each contact deletion keeps the convergent | REFUTED | A surface relation leaves unbounded fibers. Preserve the pulled-back costs of (12), both exits in (13) and the transformed numerator in §1.12. | §4.5 |
| `a4u1-PER` | A full extra period is needed to turn zero periodicity into a first-zero bound for recurrences | QUALIFIED | The stable image gives the implication for $B\ge k+P-1$. The general arbitrary-function bound remains valid. | §1.13 and `descent` |
| `a4u1-D4` | Four diagnostic ablations prove a logically necessary universal axiom or price every new stratum | BARRIER | Specify the lost projection, a normalization and a quantitative inference for each use. Test the Satake threshold separately. Preserve the polynomial Bézout labels at helpers. | §§1.17, 2.1–2.4 and 4.1 |

## 5. DO-NOT-REDO & KILL CRITERIA

* **Integral lifts.** If a proposed invariant factors through unmarked local isometries or one uncapped level, reject it on the moving pair or the shear by 256. If it bounds the last generator by a determinant of the wrong exponent, test the two CM lattices.
* **Spectra.** If an input depends only on the static square, reject it on $\Theta_\pm$. If it uses ramified rank alone, test the base-order-three collision. If the fourth-derivative condition is imposed on all reducible products, test the fourth power of a function with a simple zero. Keep the estimate at irreducible level.
* **Quaternionic orbits.** If an alleged exact regulator scales with the height of an arbitrary unit translate, apply $2\pm j$. If a height proof uses only B5 bad terms, impose the exact pair ceiling. If it uses the moduli argument, test the diagonal family, collar, hyperelliptic ramification and the thick node before iterating.
* **Complexity.** If exceptional equations depend on the point, require an explicit elimination or a preassigned finite family and its full degree. If a probe uses the simulation prime to choose integer rows, reject that quantifier order. If a helper needs a numerical gcd certificate, test $2\cdot9-3\cdot4=6$ with gcd one. If a second mark keeps repeated factors, the inverse jet already fails.
* **Prime products.** If only generator statistics enter, require different predictions for the two matched cubes. If a zero bound depends only on phases and period, use the moving tangency. If it uses the rank-one factorization, mutate the coefficient determinant to $-3$ before extending it.
* **Next attack.** On the compact locus, write a lower bound for the determinant of the four actual point pairings after (18), using the good-place intersections of the four independent translates. An estimate uniform in the base height would move the Lang–Silverman problem. Replacing the pairing by its trace has already failed.

**EE Feedback**

1. The instant query surfaced the moving R12 lift and the signed-order guard, which prevented a wrong endpoint and a static positivity claim.
2. It reported stale indexing and elapsed-budget degradation. Current Row 39, kernel descent and tetrahedral induction references ranked behind tangential history.

The updates through 154 register entries and the additional coefficient-support checks changed the verifier identity. Fresh runs used separate directories. Prior runs remain intact. The two document digests below are the dual-zero seals defined in §1.15. The verifier digest is over its literal bytes.

```yaml
completion_record:
  proved: "[theorem | unchecked | universal] For coprime 1 <= a < b, k >= 6 and 2|t| <= ab^(k-1), the marked lift is at most max(D,ceil((b-1)/(2k))). [theorem | unchecked | class] For the stated quaternion order 9m^4 <= R <= 36m^4 at minimum orbit height m. Disjoint mixed collisions give order 2^k+1 and the zero bound (20). [implication | unchecked | universal] The Euler estimate (7) suffices for location and holomorphy."
  open_assumptions: "Estimate (7), least-hull displacement bounds, long norm counts, uniform cut prices and the full Witt-jet construction remain open here. Trusted comparisons are used only as identified. The 205 hostile controls and 154 register reversions do not verify the paper proofs."
  hunches: "Construct small annihilating covectors for the least Lie hull from its marked orbit. Measure the reduced quaternionic orbit at good places."
  refuted: "The universal tracial point regulator, uncapped single-level height recovery, static sign recovery, determination of product energy by class labels and generator dissociation, near-full rectangular energy and finite-list inference on a surface fail in the specified classes."
  do_not_redo: "Test 2 plus or minus j before using a scalar point formula. Reject squared static sign tests on the paired packets. Preserve the polynomial identities at helpers, the coefficient determinant and the two exits at a new cut."
  gate_c_delta: "0/6 anchors and 0/41 files. Gate C paper 1/6 and 3/41, prior trusted ERH kernel 1/6 and 1/41. Gate D 0/6 and 0/41."
  research_leverage: "HIGH — Sharp marked lift, a four-unit correction and a mixed collision theorem connecting Rows 09, 19, 21 and 32."
  audit_needed: "Independently audit sections 1.1–1.7, 1.9–1.12 and 1.16–1.20, including the trace density, binary induction, two-call bounds and the Satake hypotheses."
  next_attack: "Bound the determinant of the four actual point pairings from good-place intersections on the unit-minimized quaternion orbit."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_common_theory_of_integers_unification.md 264a8baecacd97748f1068fea2f9d781f3c3ceef4e58656b0cade32cf24cb9ef"
    verifier: "attacks/checks/astra63_w20_common_theory_of_integers_unification_check.py 3fefd8e0e92c3691cde6385b8a16c7d0bbb95b2a595c81a233b7f2666cece5fd"
    inbox: "wiki/inbox/20261213-053500_astra63-w20_common-theory-unification_a4f1.md 51271364c5d8956b8fadecdfcecc4f2ed93fe44b925c82b3474b155c27fc5414"
```
