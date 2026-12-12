# CM powers with varying discriminant, and a hostile audit of Carbon Round 2

**Decision.** The uniform coefficient exists: $(2D)^{1400g^5}$ works throughout the geometric isogeny classes of all powers of CM elliptic curves. For products even of distinct CM types with arbitrary isogeny glue, §1.6 gives $(2D)^{5600g^8}$. The discriminant can be bounded **before** choosing small maps. The full proof is in §1. This is a family theorem, not the universal conjecture. **Gate C: 0/6. Research leverage HIGH.**

The [Carbon report at `9f3fd2a`](../persistent/carbon_phase1_foundational_duality_lab/ROUND2_REPORT.md) survives on the rational sextic obstruction, six odd Adams outputs, global same-index congruence, squared-mark example, primal determinant, level-two torsion and rank-seven datum. It does **not** survive unchanged on rational torsion, several signs and normalizations, the universal credit formula, the geometric labeling of the complementary lattices or the orbit-independent Gauss upper bound. In particular qualify the [active summary](ACTIVE_ERRATA.md): neither necessity of divisibility by three nor global depth-two optimality follows. The [independent checker](../checks/astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_check.py) uses no imported lab code. This is a paper audit plus finite certificates, not a Lean build.

## 1. Uniform CM powers, without an exceptional discriminant

**Theorem.** For every number field $F$ of degree $D$, every $g\ge1$, every imaginary quadratic field $K$ of fundamental discriminant $-q$, and every $A/F$ geometrically isogenous to $E^g$ for an elliptic curve with geometric CM field $K$, **all three** [printed assertions](../../statements_only/statements_only/LangSilvermanConjecture.lean#L302-L377) hold on these data for every embedding, with

$$U=(2D)^{10g^4},\qquad B=U^{140g}=(2D)^{1400g^5}.$$

No field of definition of the original isogeny, polarization degree, conductor, class number, reduction type or rank is fixed. Even nonmaximal elliptic orders are allowed. This is one geometric **isotypic** class at a time, with the same constant for all classes. We do not silently assume bounded-degree splitting. There are two different field-of-definition arguments, and the first one is essential.

### 1.1 The class number is small before choosing a source

The geometric endomorphism lattice of $A$ has rank $2g^2$. Its finite Galois image acts faithfully modulo 3: for $1+3^aT$ with $a\ge1$ exact, raising to a prime $p$ leaves the exact level $a$ for $p\ne3$ and raises it to $a+1$ for $p=3$, by the binomial expansion. Thus a field defining all endomorphisms has absolute degree at most $D3^{4g^4}$. In $M_g(K)=\operatorname{End}^0 A$ clear the denominator of a primitive diagonal idempotent. The image of the resulting endomorphism is an **elliptic curve over that field**. Its order may be nonmaximal. By the main theorem of complex multiplication the degree of its $j$ over the rationals is the ring class number, at least $h=h_K$ by the surjection to the maximal class group. Thus $h\le D3^{4g^4}\le U$. A bound merely for the exponent of the class group is unnecessary. This field will not be used to pay for bad primes.

### 1.2 An explicit elementary discriminant budget

For reproducibility here is a proof of the only growth estimate required, **including constants**. The Frobenius graph and ordinary derivatives are adapted from Victor Zhenyu Guo, *An explicit elementary proof of no Landau--Siegel zeros*, arXiv:2610.30476, §3 (see there §1.3 on Kerr, Green and van Dijk; primary PDF SHA-256 `f3058ae2a77e5c8e277cf90ed0faf8f745b8b638442b3439dfbf230e93e47a7e`); the rectangular minor, parameters and direct positive-coefficient finish below suffice. We need no claimed zero-free region, ineffective threshold or verification of another paper's constants.

Let $\chi=\chi_{-q}$, $Y=q^{24}$, $X=q^{200}$. For real $t\ge2$ we use $\theta(t)=\sum_{p\le t}\log p\le3t$ and, for integral $t$,

$$\log t-5\le\sum_{p\le t}\frac{\log p}{p}\le\log t+3.$$

Indeed summing the central binomial bound on dyadic intervals gives $\theta(t)\le4t\log2$. Compare $\log(t!)$ to its prime sum: replacing floors in the first powers costs at most $\theta(t)$ and the higher powers cost at most $t\sum_{n\ge2}\log n/(n(n-1))<4t$ (integral comparison with $2\log x/x^2$). Use $t\log t-t\le\log(t!)\le t\log t$.

**Inert mass.** The sum of $\log p/p$ over inert $Y<p\le X$ is at most $120\log q$. If nonempty take $M$ the largest such prime, $S=\lfloor M/64\rfloor$, $m=\lceil\sqrt M\rceil$, $n=MS$. Write $K=\mathbf Q(\sqrt d)$ with $d$ squarefree. Make the integral matrix whose columns are $Z^r W^s$, $0\le r<M$, $0\le s<S$. Rows are the two integer coordinates in $(1,\sqrt d)$ of every **ordinary** $\partial_Z^j$, $0\le j<S$, evaluated at $(u+v\sqrt d,u-v\sqrt d)$, $0\le u<m$, $1\le v<m$.

It has full column rank modulo $M$. Otherwise $f(Z,Z^M)$ for a nonzero kernel polynomial over $\mathbf F_M$ is nonzero of degree $<n$ by base-$M$ uniqueness. In $\mathbf F_{M^2}$ it vanishes to order at least $S$ at the $2m(m-1)$ points $u\pm v\sqrt d$, distinct since $2m<M$. Indeed Frobenius acts by conjugation, derivatives through order $S-1$ ignore $Z^M$, and $j!$ is a unit. This is too many roots. Choose a nonzero integral $n$-minor $D_0$. Each entry in column $(r,s)$ is at most $M^S(2\sqrt{Mq})^{r+s}$ in absolute value (coordinate sizes are bounded by complex modulus). Hence

$$\frac{2\log|D_0|}{nM}\le\frac{2\log n}{M}+\frac{2S}{M}\log M+(1+S/M)\log(2\sqrt{Mq})<112\log q.$$

Here $M>3^{24}$, $\log M\le200\log q$. For each inert $p$ in the interval use the unitriangular column substitution

$$Z^{r-pk}W^s(Z^p-W)^k,\qquad k=\min(\lfloor r/p\rfloor,S-1-s).$$

Every resulting entry is divisible by $p^k$: each factor and **all its ordinary derivatives** are divisible by $p$ on this grid in $\mathbf Z[\sqrt d]$, and Leibniz introduces no denominators. The prime-dependent bases all bound the **same** minor. For $s<S-\lfloor M/Y\rfloor$ (at least $.99 S$ choices), $k=\lfloor r/p\rfloor$. Summing $k\ge r/p-1$ gives the lower bound

$$\frac{2\log|D_0|}{nM}\ge .99\left((1-1/M)\sum_{Y<p\le X,\ \chi(p)=-1}\frac{\log p}{p}-6\right).$$

Use the nonnegative exact floor sum before multiplying by $.99$. At $q\ge3$ a sum above $120\log q$ contradicts the upper bound. This argument uses neither the distribution of the **largest** inert prime nor primes of prescribed splitting in short intervals.

**Split mass gives a class number.** No prime of this interval ramifies. Split primes contribute at least $176\log q-8-120\log q\ge40\log q$ to the weighted sum. For $a=1*\chi\ge0$ this gives $\sum_{Y<n\le X}a(n)/n\ge .4$ since $a(p)=2$ there. With $L=L(1,\chi)$,

$$\left|\sum_{n\le t}a(n)-tL\right|\le5q\sqrt t\qquad(t\ge Y).$$

In the hyperbola split at $m'=\lfloor\sqrt t\rfloor$, small character indices cost at most $m'$ in floor errors; truncating the character series costs at most $tq/m'$ by summation by parts, and larger indices paired with each of at most $m'$ small complementary factors cost at most $q$ apiece by periodicity. Partial summation gives error at most $20q/\sqrt Y$ about $L\log(X/Y)$, so $L\ge1/(1000\log q)$. The imaginary quadratic class number formula $h=w_K\sqrt q L/(2\pi)$ and $\log q\le2q^{1/4}$ now give

$$q^{1/4}\le8000h,\qquad q\le U^{10}\quad(U\ge1024).$$

This weak explicit estimate is more than enough. The [checker](../checks/astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_check.py) separately builds a $33$-column minor over the Gaussian integers with $(M,S,m)=(11,3,4)$, checking rank mod 11 and the $3^{21}7^8$ divisibility column by column. That small rectangle tests the mechanism, not the asymptotic parameters.

### 1.3 A controlled source and two maps, not an isogeny-height loop

Write $O=O_K$, $j=j(\mathbf C/O)$, $H=K(j)$ the Hilbert class field. We use classical complex multiplication in the ring-class and maximal-order Weber forms (Cox, *Primes of the Form $x^2+ny^2$*, ring class field theorem; Silverman, *Advanced Topics*, II §5). Over $H$ take $E_*$ with this invariant, via

$$y^2=x^3+ax+b,\quad a=-3j(j-1728),\quad b=-2j(j-1728)^2,$$

using $(0,1)$ or $(-1,0)$ at $j=0,1728$, respectively. All endomorphisms are defined there: their action on the tangent line is faithful and valued in $K$. All coefficients are integral. Every conjugate of $j$ has a reduced period ratio with $\sqrt3/2\le y_0=\Im\tau\le\sqrt q/2$. Thus $h(j)\le\pi\sqrt q+20\le U^6$: write $j=E_4^3/\Delta(\tau)$, $r=e^{-2\pi y_0}<1/200$, use $|E_4|\le1+240\sum n^4r^n<4$ and $|\Delta(\tau)|\ge r\exp(-24r/(1-r)^2)$. Hence for $\Delta_*=-16(4a^3+27b^2)$,

$$h(a)+h(b)+h(\Delta_*)\le U^7,\qquad h_N(E_*/H)\le U^8.$$

For the second bound the equation differential has **nonpositive** finite orders relative to the minimal lattices. Its squared complex norm is $|\Omega|^2 y_0$, with $|\Omega|^{12}|\Delta_*|=(2\pi)^{12}|\Delta(\tau)|$ at each embedding, so the same estimates suffice. We use the product-area normalization of [R3 §§2–3](astra63_w20_lane4_r3_audit_big1_turn2_g30_units_hecke_and_models.md#L147-L230). This pays for the original as well as stable source height without estimating $L'/L$.

Put $X_*=E_*^g$. This time take $L/FH$ to be the field defining $\operatorname{Hom}(X_*,A)$; it is Galois over $FH$, with all reverse maps defined too by rational inversion. Again by reduction mod 3,

$$d_L=[L:\mathbf Q]\le2Dh3^{4g^4}\le U^2.$$

Choose any isogeny $X_*\to A$ with kernel $T$ of exponent $n$. Its scalar stabilizer is $\mathbf Z+cO$, $c\mid n$ (it contains $nO$). On $X_*[n]$ the Galois action over $L$ is by a common scalar, preserving $T$; every lift to $O$ stabilizes $T$. Thus its reduction mod $c$ lies in $(\mathbf Z/c)^\times$. Weber values on the **maximal-order source** generate the ray class field over $H$ for modulus $cO$; the image over $H$ in $(O/cO)^\times$ has index at most $w_K\le6$, including primes over 2 and 3. For $c>1$ this gives

$$\sqrt{c/2}\le\varphi(c)\le c\prod_{p\mid c}(1-\chi(p)/p)=\frac{|(O/cO)^\times|}{\varphi(c)}\le6[L:H],\qquad c\le U^5.$$

The totient lower bound is prime-by-prime, losing only at $2^1$. This conductor controls a kernel of arbitrary size, not the order chosen in §1.1.

Quotient first by $T_0=\{x\in T:Ox\subseteq T\}$, defined over $L$. Then $cT\subseteq T_0$ and the remaining quotient admits a reverse map with both composites $[c]$. The intermediate period lattice is an $O$-stable overlattice of $O^g$ in $K^g$; by Steinitz decomposition and the imaginary quadratic Minkowski bound it is isomorphic to $O^{g-1}\oplus I$ for an integral ideal of norm $a_0\le(2/\pi)\sqrt q\le U^5$. Since $a_0O\subset I\subset O$, this gives maps with both composites $[a_0]$ to and from $X_*$. These analytic maps are algebraic and defined over $L$: compose a map back with the original core quotient to get an endomorphism of $X_*$, hence descend by surjectivity; for the forward direction use rational inversion. Equivalently use invariance of Hom under algebraically closed extension before descent. We obtain

$$\phi:X_*\to A,\quad f:A\to X_*,\qquad \phi f=f\phi=[C],\qquad C=ca_0\le U^{10}.$$

Each degree is at most $C^{2g}$. No norm-Euclidean hypothesis remains.

### 1.4 Arbitrary polarizations and absolute point bounds

The [embedding conditions](../../statements_only/statements_only/LangSilvermanConjecture.lean#L302-L334) give a finite morphism to projective space: the field-valued transition identities hold at generic points and the fibres are geometrically injective; use properness. Thus `canon` is the absolute Néron–Tate quadratic form $h_A$ for an ample class (the degree division is already present; translation terms disappear). For the origin height on $E_*$ write $h_*$. We claim

$$\#E_*(L)_{\rm tors}\le U^{13},\qquad h_*(Q)\ge U^{-29}\ \text{off torsion},\qquad h(x(Q))\le2h_*(Q)+U^8.$$

Use Baker–Petsche, *Global discrepancy and small points on elliptic curves*, Thm. 8 and the Fourier formula as in [R3 §7.2](astra63_w20_lane4_r3_audit_big1_turn2_g30_units_hecke_and_models.md#L414-L431). For $N=U^{12}$ distinct points of height $\le1/(1024d_L)$ discrepancy is at most $4/(1024d_L)+(\tfrac12\log N+h(j)/12+16/5)/N<1/(64d_L)$. At one embedding take the character indexed by $\tau$ (dual index 1); in one sector of angle $\pi/3$ its mean has modulus at least $1/2$. Its contribution before weighting is at least $y_0 e^{-2\pi/(Ny_0)}/(8\pi)>1/64$, with total weight at least $1/d_L$ even over a semistable extension. Other contributions are nonnegative. Six sectors bound the number by $6N$; use $1,\ldots,6N$ multiples for the gap. For $x$ use the degree-four duplication pair $X^4-2aX^2Z^2-8bXZ^3+a^2 Z^4,4Z(X^3+aXZ^2+bZ^3)$. Multiply each by all cubic monomials. The $8\times8$ coefficient matrix is invertible; its adjugate expresses the extreme degree-seven powers times a common nonzero determinant. Locally the inverse loss after cancelling the determinant globally is bounded in sum by $\log(8!\,8^7)+14(h(a)+h(b))$ using the seven-entry products and integrality of constants. Telescope under doubling and divide by three.

Let $H_0$ be the positive integral Hermitian matrix of the pulled-back class under the principal product polarization. A row $b_0\in O^g$ gives the class $b_0^*b_0$. Hence

$$h_*(b_0 fP)\le (b_0H_0^{-1}b_0^*) C^2 h_A(P)$$

by Cauchy–Schwarz and approximation of the semipositive difference by positive classes. For the pairing $\Re(b_0 z^*)$, the dual lattice of $O^g$ is $(2/\sqrt{-q})O^g$ by the codifferent. The dual squared norm $zH_0z^*$ is at least $4/q$ off zero by integrality. In dimension $l=2g$, opposite primal/dual successive minima have product at least one by dimension and integral pairing. The product of all pairs is at most $l^l$ by Minkowski II on reciprocal lattices and the inscribed cube. Therefore $l$ independent rows exist with each inverse squared norm at most $ql^{2l}/4\le U^{11}$. They span over $K$ and their joint kernel is finite. Thus

$$h_*(b_0fP)\le U^{31}h_A(P),\qquad h_A(P)\ge U^{-60}\ \text{off torsion},\qquad \#A(F)_{\rm tors}\le U^{33g}.$$

Use the degree of $f$ for the torsion estimate. This is where the codifferent cost enters, separately from the ideal and conductor costs.

### 1.5 Generation pays the unaveraged bad sum; the remaining quantifiers

Let $S\subset A(F)$ generate in the exact [module sense](../../statements_only/statements_only/LangSilvermanConjecture.lean#L319-L329) with $h_A\le t$. By Mordell–Weil it contains a nontorsion point, so $t\ge U^{-60}$. For every nonidentity $\sigma\in G=\operatorname{Gal}(L/FH)$, $\sigma f-f\ne0$: fixing one isogeny would fix all Hom by composition with rational endomorphisms of the source. For $e\in\operatorname{End}_F A$, $fef^{-1}$ is fixed by $G$, hence

$$(\sigma f-f)e=(fef^{-1})(\sigma f-f)$$

in rational Hom. If all $S$ mapped to torsion under the difference, the entire module would map to torsion (clear denominators). Multiplication by the finite torsion exponent and the witness integer in `Generates` would make this map zero on a dense set, impossible. The closure of rational points descends, so density suffices geometrically. Some short row and $P_\sigma\in S$ therefore give $Q=b_0 fP_\sigma$ with $R_\sigma=\sigma Q-Q$ nontorsion. By the parallelogram law $h(x(R_\sigma))\le8U^{31}t+U^8$.

Let $W$ sum $\log Nv$ over places of $F$ under primes dividing $q\Delta_*$ in $L$ or ramified in $L/F$. The former cost at most $d_L(\log q+h(\Delta_*))$, since $\Delta_*$ is integral. Elsewhere $FH/F$ is unramified, so for a ramified continuation choose a nontrivial inertia element of $L/FH$ there. The corresponding **same** $R_\sigma$ reduces to zero on the good equation at every such place, so $x(R_\sigma)$ has pole order at least two. One upstairs residue norm dominates the downstairs one. Consequently

$$W\le d_L(\log q+h(\Delta_*))+|G|d_L(4U^{31}t+U^8)\le U^{36}(1+t).$$

Good reduction outside follows by the unramified Tate module criterion and the isogeny. No averaging of the archive's bad sum is allowed.

The different comparison [R3 §7.4](astra63_w20_lane4_r3_audit_big1_turn2_g30_units_hecke_and_models.md#L460-L480) applies unchanged: the extended downstairs Néron Lie lattice contains the upstairs one multiplied by the different (differentiate trace on restriction of scalars, testing all scalar multiples) and is contained in the upstairs one by base change. The local different exponent is at most $e-1+e v_{\rm base}(e)$ by an Eisenstein derivative, so the normalized height loss is at most $g(W/D+\log([L:F]!))$, also at wild primes. Pull back via $\phi$ using integrality and archimedean factor $\sqrt{\deg\phi}$ to get $h_N(A/L)\le gU^8+g\log C$. Therefore

$$M_A=\max(1,h_N(A/F),\sum_{\rm bad}\log Nv)\le U^{40}(1+t)\le U^{101}t.$$

For clarity on [the literal model quantifiers](../../statements_only/statements_only/LangSilvermanConjecture.lean#L335-L377), [R3 §3](astra63_w20_lane4_r3_audit_big1_turn2_g30_units_hecke_and_models.md#L171-L230) identifies `Over` with the original Néron test and `Below` with the stable and bad-place tests. Here all varieties have potential good reduction. After good reduction the vertical DVR and proper valuative criterion with $df=f\,d\log f$ give the stable local log lattice; it persists under further extension. `IsSemistable` models are quasicompact and admit the power maps, whence the open-immersion argument of R3 applies, and proper smooth models test the same original lattice. Stable height cannot exceed original. This handles both singleton clauses and the entire generating sublevel, not just a Zariski-dense cyclic subgroup.

For an independent generating list of length $r\ge1$ take the successive minima $\lambda_i$ in the lattice it spans for $\sqrt{h_A}$. Their realizing vectors still generate in the printed sense: multiply the old witness by the finite index. The last minimum therefore pays for $M_A$ and each earlier one pays the absolute gap. With the printed half-polarized Gram and the cube version of Minkowski II,

$$r^r\operatorname{reg}\ge\prod_i\lambda_i^2\ge U^{-60(r-1)-101} M_A.$$

An empty list cannot generate. For any subgroup of rank $s\le r$, packing on its free quotient and counting torsion lifts gives, at integer $T\ge1$,

$$U^{33g}(1+2\sqrt{U^{60}T})^s\le B(\lfloor\sqrt{BT}\rfloor+1)^r.$$

Indeed $\lfloor x\rfloor\ge x/2$ for $x\ge1$; at zero use only torsion. This proves the three clauses. Finally $\operatorname{ack}(4,1)=65533$ and subsequent values grow by more than $32$, whereas $(1+1/g)^5\le32$. By monotonicity $\operatorname{ack}(32,g)>1400g^5$. All three tests are monotone in the coefficient here. **There is no remaining discriminant exception for these powers.** ∎

### 1.6 Stronger corollary: mixed CM elliptic products, including arbitrary glue

There is a further issue if “all CM products” allows **different** imaginary quadratic fields. The scalar argument on individual projections does not by itself cut out a mixed kernel. Here is a way to separate the different factors, without assuming independent adelic images.

**Corollary.** If $A_{\overline{\mathbf Q}}\sim\prod_{i=1}^k E_i^{g_i}$ with distinct imaginary quadratic CM fields $K_i$, $\sum g_i=g\ge1$, then all three clauses hold with $B'=(2D)^{5600g^8}$, still below the printed coefficient.

For each $i$ the same endomorphism argument applies in the product of matrix algebras, so $h_i\le U$, $q_i\le U^{10}$. Take the product of the principal sources over the compositum of their Hilbert class fields and $F$; let $L$ again define all Hom from this product to $A$. The lattice rank is now $2\sum g_i^2\le2g^2$. Hence $d_L\le D(2U)^k3^{4g^4}\le U^{2g+1}$. Write $O=\prod O_i$ and $\mathcal R\subset O/nO$ for the subring of scalar tuples stabilizing the kernel $T$ of an isogeny over $L$, $n=\exp T$. It contains every Galois tuple $\lambda(\sigma)$ for $\sigma$ fixing $L$. Its projection to $i$ contains the reduction of $c_iO_i$, $c_i\le72d_L^2\le U^{4g+3}$ by §1.3, applied to the preimage of the projected subring. **A projection need not contain a separately supported element with that value.**

Fix $i\ne j$. Choose an absolute automorphism $\tau$ conjugating $K_i$ and fixing $K_j$ pointwise; this uses only the biquadratic pair. Over $L\tau L$ adjoin fields defining isogenies between each source elliptic curve and its $\tau$-conjugate for these **two** indices. They are isogenous since each field is preserved as a set. Each Hom has rank two, so the resulting field $L_{ij}$ has absolute degree $d_{ij}\le d_L^2 3^8\le U^{4g+4}$. This field is only used to bound a kernel, not for height descent.

For $\sigma$ fixing $L_{ij}$, both $\sigma$ and $\tau^{-1}\sigma\tau$ fix $L$. On index $j$ their scalars agree, and on $i$ they are conjugate in $K_i$. To check this even at primes dividing an auxiliary isogeny degree, work on each **rational** Tate module: transport by $\tau$ identifies the second scalar, acted on by $\tau$, with the action of $\sigma$ on the conjugate curve. An isogeny defined over $L_{ij}$ identifies the latter action with the first on the original curve. It intertwines the same CM scalars when the two endomorphism fields are identified by tangent multipliers (differentiate the isogeny in characteristic zero). This proves equality in $K_\ell$ for each CM algebra tensored with $\mathbf Q_\ell$ and hence on its integral scalars. Reducing mod $n$ is now legitimate, with no division by a possibly nonunit isogeny degree.

Thus the difference of the two tuples is in $\mathcal R$, zero at $j$, and of the form $b\sqrt{-q_i}$ at $i$, where $b$ is the coefficient of the second standard integral basis vector in $\lambda_i(\sigma)$. Put $b_{ij}=\gcd(n,\text{all such }b)$. The entire image over $L_{ij}$ is rational scalar modulo $b_{ij}$, giving $b_{ij}\le72d_{ij}^2\le U^{8g+9}$ by the same Weber estimate. Bézout gives a tuple in $\mathcal R$ vanishing at $j$ and equal to $b_{ij}\sqrt{-q_i}$ at $i$. Multiply these tuples over $j\ne i$ and then multiply by lifts from the projection containing $c_iO_i$, incorporating the conjugate of $(\sqrt{-q_i})^{k-1}$. This puts the separately supported ideal

$$e_i c_i q_i^{k-1}\left(\prod_{j\ne i} b_{ij}\right)O_i\pmod{nO}$$

inside $\mathcal R$, where $e_i$ is the coordinate idempotent. This argument also works at the ramified primes and for $n=1$ (then no kernel bound is needed).

Use the product of these integer coefficients as the common kernel multiplier. Its multiple of $T$ lies in the full $O$-core; the core quotient splits by the idempotents. Steinitz now costs at most $\prod_i\sqrt{q_i}$. Thus the final composite scalar satisfies

$$C\le U^{g(4g+3)+g(g-1)(8g+19)+5g}\le U^{40g^3}.$$

Put $U'=U^{4g^3}$. All budgets of §§1.3–1.5 hold with $U'$: $C\le(U')^{10}$, $d_L\le(U')^2$, and the Hermitian class is block diagonal since distinct fields imply zero cross Hom. Apply the short rows blockwise, the sector bound on each target curve, and the inertia argument with the block detecting the nontorsion difference. The initial bad-set cost is at most $d_L\sum_i(\log q_i+h(\Delta_{*,i}))$, still within the displayed allowance for $W$. The compositum before the Hom extension is unramified away from the $q_i$. No auxiliary $L_{ij}$ enters this cost. This gives $B'=(U')^{140g}$ as claimed; use growth by more than $256$ from $\operatorname{ack}(4,1)$ onward. ∎

## 2. The rational sextic: correct the torsion, prove saturation

[Carbon §4.1](../persistent/carbon_phase1_foundational_duality_lab/ROUND2_REPORT.md#L145-L169), [c08](../persistent/carbon_phase1_foundational_duality_lab/scripts/c08_four_term_sextic_resolution.py#L53-L166). Put $s=x_0^2-x_1^2$, $p=x_0x_1$. Then $(s+p)^3+(s-p)^3=2s(s^2+3p^2)=2(x_0^6-x_1^6)$. The intersection $5x_2^2=s+p$, $x_3^2=s-p$ lies on the asserted sextic, contains $[2:1:1:1]$, and has pencil determinant $-5ab(5a^2+6ab+5b^2)/4$. Four distinct roots imply smoothness: a singular base point would be in the kernel of a pencil member, making the adjugate derivative zero there (also for corank at least two). Connectedness of the complete intersection and adjunction give a geometrically integral quartic of genus one. Over $\mathbf Q(\sqrt5)$ scaling $x_2$ by $\sqrt5$ removes the 125.

**Maps.** On $x_1=1$ set $m=(x_3-1)/(x_0-2)$, $t=m-3/2$, $d=m^2-1$, $W=20dx_2$. Then $dx_0=2m^2-2m+1$, $dx_3=-m^2+3m-1$ (here $d$ denotes a scalar). Set $U=(W-25-40t)/t^2$, $Z=2(U^2-400)t+80U-1600$. The first quadric becomes

$$Z^2=-200U^3+10080U^2-176000U+1088000.$$

With $U=(3360-64X)/200$, $Z=512Y/200$ this is $Y^2=X^3+325X+4250$. All substitutions reverse on nonempty opens, hence extend to an isomorphism of smooth projective curves. The discriminant $-10^{10}$ is minimal at every prime by the valuation test $v<12$.

**Torsion is $C_2$, not trivial.** $(-10,0)$ has order two, and the other factor $X^2-10X+425$ has no rational roots. Good reduction at 3 has order four; its kernel is torsion-free by the formal logarithm on $3\mathbf Z_3$. Halving $(-10,0)$ forces $((X+10)^2-625)^2=0$ by duplication; neither $15$ nor $-35$ works. Thus $P=(-5,50)$ has infinite order. The actual `elltors` output in the suite is consistent with this correction, not with the text.

**Stronger: rank one and primitive generator.** Shift $x=X+10$. The standard two-isogeny descent pair is $y^2=x(x^2-30x+625)$ and $y^2=x(x^2+60x-1600)$. Under the square-class maps (special values $1$ at infinity and the constant quadratic coefficient at zero) the first image is $\{1,5\}$ by positivity, divisibility and $P$. The second contains $\{1,-1,5,-5\}$ by the three two-torsion points, with nonzero roots $20,-80$. Its only possible extra coset is represented by $2$. It would give coprime $u,v$ with $2u^4+60u^2v^2-800v^4$ square. For odd $u$ reduce mod 8; for even $u=2r$ divide by 16 and reduce $2r^4+15r^2v^2-50v^4$ mod 8 with $v$ odd. Neither is possible. The product-of-images formula gives $2^{\rm rank}=2\cdot4/4=2$ (compose the dual isogenies to $[2]$, accounting for the order-two kernels). Also $P$ is not twice a point modulo torsion since both torsion images are 1 in the first descent.

For odd divisibility a torsion translate can be absorbed, so suppose $P=mQ$, $m\ge3$. Then $Q$ is integral: the kernel of reduction to the origin is closed under multiples. On primitive $x=A/B$, $B>0$, the duplication pair is

$$(A^2-625B^2)^2,\qquad 4AB((A-15B)^2+400B^2).$$

Its gcd divides $2^7 5^8$: away from 2 and 5 substitute $A=\pm25B$; for odd $A,B$ the squared-plus-400 term has 2-order at most 5 (if $v_2(A-15B)=2$ the residual sum of odd squares has order one). At 5 use the numerator unless $v_5(A)=2$ with unit $B$, when the denominator has order five. Its maximum before cancellation lies between $\max(A,B)^4/80$ and $626^2\max(A,B)^4$ for $x\ge0$; for $1\le x\le50$ use the denominator $\ge1600x$ after scaling, otherwise the numerator. Thus $2\hat h(Q)$ lies between $h(x(Q))-\log(4\cdot10^9)/3$ and $h(x(Q))+\log(626^2)/3$ by telescoping. Four doublings give $\hat h(P)<1/2$, so $\hat h(Q)<1/18$ and $0<x(Q)<1800$. The exact integer sieve leaves only $5,36,125$; four doublings of each give $\hat h>0.45$. Hence $E(\mathbf Q)=\langle P\rangle\oplus C_2$. The GP value $0.9333935030\ldots$ is the full $x$-height limit, twice the origin height used in §1.

**Every rational point here is off every forbidden pair.** If the 0,1 or 2,3 pair vanishes, then $125x_2^6+x_3^6=0$ forces both zero, impossible by the quadrics. Any other pair has equal signs or requires a rational sixth power equal to $2$ or $2/125$; simultaneous zeros cannot satisfy the complementary pair and the quadrics. This strengthens the valid 144-point geometric Bézout bound. These are degree-six divisors, not single planes. Infinitely many distinct multiples thus yield unbounded primitive projective heights by Northcott. In [the printed formula](../../statements_only/statements_only/FourTermEquation.lean#L22-L28) the right side is a single finite constant: $\log H(c^{-1})=\log250$, support $\{2,5\}$ and discriminant 1. This refutes **adding** $N=6$; the actual guard $7\le N$, $N\ne8$ excludes it. Seven examples or `M10`'s test against 10 cannot refute an Ackermann threshold.

For a basepoint-free nondegenerate parametrization by cubics the rank-two three-distinct-column Wronskian forces $45\le34$, impossible; with only two proportionality classes one gets the excluded pairing or a constant. At rank three any three columns form a basis, and at most two coordinates vanish together. The common Wronskian thus contains all four fourth-power divisors, of total degree $48$ equal to the Wronskian degree. Factoring the three selected columns gives exactly the reduced determinant in §4.1 up to scalar. This is homogeneous; dehomogenizing at a zero can lower the degree. `c08` tests a sample factorization, **not** the specialized resultant eliminations advertised in its header.

## 3. Odd spin, all indices and both Fricke tests

### 3.1 What the six outputs do and do not prove

[Carbon §§2.1–2.2](../persistent/carbon_phase1_foundational_duality_lab/ROUND2_REPORT.md#L38-L91). For determinant-one doublet trace $x$ use $p_0=2$, $p_1=x$, $p_j=xp_{j-1}-p_{j-2}$. In class order $1,2,3,4,5_a,5_b,6,10_a,10_b$ the sizes are $1,1,20,30,12,12,20,12,12$ and traces

$$2,-2,-1,0,\varphi-1,-\varphi,1,1-\varphi,\varphi.$$

All rows follow from symmetric powers through five, Galois conjugation and $2_a\otimes2_b$; the weighted Gram is identity. The determinant claim follows from perfectness, exterior positivity from actual representations; the checker separately computes every Newton row. Odd $m$ has period 30 on traces: only order four could obstruct and its odd traces vanish. At representatives $1,7,3,9,5,15$ the spin coordinates in order $2_a,2_b,4_f,6_s$ are

$$(1,0,0,0),(0,1,0,0),(-1,0,1,0),(0,-1,1,0),(0,0,-1,1),(-1,-1,0,1).$$

The [induction library](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L170-L200) then gives Carbon's six presentations. $Q_s$ needs the solvable doublet input if asserting its entirety separately, not for the identity. Exhaustion is for **cyclic-positive, determinant-one, rank-two spin** virtual characters: the norm is at most four, so enumerate four coefficients in $[-2,2]$, retaining dimension two and the trace-of-powers condition on each class. Its two reciprocal roots have order dividing the element order, so the nine trace choices exhaust candidates; testing exponents through 60 suffices. Without cyclic positivity “all determinant-one virtual characters” is false: add arbitrary multiples of $2_a-2_b$. The symmetric-fourth defect is 6 on projective order three collapsed by $3\mid m$, 5 on projective order five collapsed by $5\mid m$, and zero otherwise. The telescoping identity and prime stabilization follow, but $p=5$ **collapses**, not permutes, the 5- and 10-classes. The fourth spin row does not vanish on orders 3 and 6.

**Exact congruence ideal.** Modulo $\sqrt5$, $\varphi=3$. Both order-five values are $2$; both order-ten values are $-2$. These agree with $\theta_5=p_5(x)$; the other five values agree integrally. Carbon's prose signs and modular equalities at lines 88–89 are wrong; [c06's code](../persistent/carbon_phase1_foundational_duality_lab/scripts/c06_adams_relabeling_and_decoy_energy.py#L283-L326) uses the right classes. At good primes all powers are produced by the determinant-one recurrence with initial data $1,x$. At $P=41959$, inertia is cyclic of order three and a Frobenius representative is central $-I$; the local decomposition group is cyclic of order six. The fifth-power operation on the doublet there just interchanges the two inverse characters, hence the local inverse polynomial is 1 for all three rows. Multiplicativity proves the congruence for **every positive integer**, not only 100,000. It is sharp already at 2: the norm of either doublet trace minus $-2$ is 5, and the two traces differ by a unit times $\sqrt5$. The mod-3 comparison of $\psi^3(2_a)$ with $2_b$ holds on character values and all good-index coefficients; at $P$ the former kills inertia and has inverse polynomial $(1+T)^2$, giving coefficient $-2\not\equiv0$ mod 3.

The same local argument at $P$ and at infinity gives the same $P^2$, gamma shifts and local constants for $\theta_5$ as for $2_a$. At a good prime a ramified character twist has the same epsilon factor for both: only the dimension and unramified determinant enter. Thus the equality of conductor and sign data persists for **each primitive twist**, using the twist-dependent shifts, conductor and root number; the untwisted sign is $-1$. Artin formalism gives **meromorphic** equations, not holomorphy or a genuine global two-dimensional representation. The [entire numerator and denominator result](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L9-L22) supplies a pole below .67; a pole in the right half or on its boundary defeats split energy by analyticity or Cauchy–Schwarz, respectively, and reflection reduces the other half to these. A real pole off-center is not ruled out by that height conclusion. Independently the next subsection proves non-entirety without relying on the quantitative pole localization. This obstruction concerns the **specified** congruences, not every possible local invariant: for example the doublet and the virtual character are distinguished by exact traces at 2.

**Relabeling.** A common change of local group label preserves all character identities. Keeping the Adams companions fixed while changing the central doublet trace gives residuals $10,34$ at exponents $3,5$. The sextet log-ratio for a coherent $-I\to I$ flip is $12\sum_{q\in S,j\ {\rm odd}}q^{-js}/j$. A divergent reciprocal sum at 1 forces blowup there, since the nontrivial induced Hecke function is nonzero at 1. Indeed the log-ratio has nonnegative coefficients, so even convergence at its abscissa 1 cannot give a regular logarithm there. At a smaller abscissa one must control companion zeros and possible cancellation; arbitrary divergence does not give a specified logarithmic rate. The sextet is not the doublet Mellin kernel. For positive Dirichlet density the doublet itself has the analogous divergence with coefficient four and is nonzero at 1 by Brauer induction; an open Fricke arc would extend to the right half-plane of the geometric variable, then imply an entire completion by cusp decay, impossible. Finite-prefix invisibility is immediate by moving the support. These are not a universal sparse-flip theorem.

### 3.2 Direct certified real-ray value for the actual counterfeit

The [new verifier](../checks/astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_check.py#L30-L74) takes the [pinned degree-24 permutation polynomial](../persistent/carbon_phase1_foundational_duality_lab/scripts/c04_cusp_laguerre_fricke_41959.py#L57-L91) as identification input. In the faithful action compute the Frobenius **order** by the lcm of cycle lengths, without choosing either icosahedral orientation. For all polynomial discriminant primes through 300,000 take maximal-order residue degrees instead. At $2,3,5,11,29,101,479,207709$ the orders are $10,3,10,5,5,2,5,2$; at $P$ use the omitted Euler factor. The order alone determines $\theta_5$. Across 25,997 primes build all 300,000 coefficients by multiplication on exact prime-power strata. The 160-bit ball sum for $2T(1/P)$, $T(y)=4y^{3/2}\sum n a_nK_0(2\pi n y)$, is $0.3842588952609727706592\pm4\cdot10^{-23}$ **before** truncation error. Since $|a_n|\le d(n)\le2\sqrt n$ and $K_0(x)\le e^{-x}\sqrt{\pi/(2x)}$ by the defining integral, the omitted tail is at most

$$\frac8P\sum_{n>300000} n e^{-2\pi n/P}<1.207\cdot10^{-14}.$$

This is **not** the earlier nodal value at angle with cosine $4/5$. If pole-free, the quotient of order-one entire functions has finite order by the characteristic inequality for quotients; the Dirichlet series on the right and reflection on the left then give polynomial strip bounds for the finite part by Phragmén–Lindelöf. Mellin inversion would give zero here. Thus the nonzero real defect suffices for the energy obstruction together with the [split-transform argument](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L180-L191). The raw $L(s(z))$ energy was never the correct test.

### 3.3 A repaired and uniform angular bound for the signed model

[Proposition 2.3](../persistent/carbon_phase1_foundational_duality_lab/ROUND2_REPORT.md#L94-L103) needs an actual repair. The [original construction](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L114-L134) is Gaussian meromorphic interpolation, **not** a Dirichlet coefficient packet. Its cutoff is sufficiently large, not 32: $(\log32)^4>32/4$. [c06](../persistent/carbon_phase1_foundational_duality_lab/scripts/c06_adams_relabeling_and_decoy_energy.py#L341-L393) uses integer samples through 44 and a $40/\tau$ envelope not supplied by that construction. The outer poles reproduce signed asymptotics, not exact vanishing of every moment.

Define $T_D$ by inverse Mellin on a right vertical line with integrand

$$\pi^{-s-1}\Gamma((s+1)/2)^2D(s) w^{1/2-s}.$$

Both exponents differ from the printed ones. The Gaussian interpolation gives rapid decay on vertical lines of the completion and selected horizontal edges for $|\arg w|<\pi/2$ (convolution of a Gaussian with exponentially decreasing completed residues). Shifting arbitrarily far right gives decay to every power at infinity and hence an entire upper bulk. With $\gamma=P^s\pi^{-s-1}\Gamma((s+1)/2)^2$, $s_t=1/2+it$, reflection and conjugation make $\gamma(s_t)c_t$ real. Shifting left and reflecting therefore gives

$$2\Re T_D(e^{i\psi}/P)=\pi^{-3/2}\Gamma(3/4)^2+2\sum_{t>0}\cosh(t\psi)P^{it}\pi^{-3/2-it}\Gamma(3/4+it/2)^2 c_t.$$

The missing $P^{it}$ cannot be dropped with the original residue convention. For any admissible starting dyadic $R_0\ge128$, $t\ge64$ and $|c_t|\le1$ by construction. In $[l,l+1)$ at most three dyadic grids occur, each of density $8\log_2 R$ with $R\le2(l+1)$, hence fewer than $100(l+1)$ positive ordinates. Rotate Euler's gamma integral by $4/3$ radians to bound the squared modulus by $\Gamma(3/4)^2\cos(4/3)^{-3/2}e^{-4t/3}$. Thus uniformly on **all** $|\psi|\le\pi/6$, the absolute tail is bounded by $4000\sum_{l\ge64}(l+1)e^{-4l/5}<2.8\cdot10^{-17}$. The central value is $0.2696763005941897\ldots$. This proves the intended detection for the actual large-cutoff models, without assuming an Euler expansion.

The split residue is $G=\Gamma(3/4)^2=1.50164609468\ldots$, not $1.4960336$. At $s=2+3z/(1-z)$ the radial blowup is $(4/3)G/(1-r)$ to first order at $z=-r$, contradicting the finite-energy log bound. The image of the closed disk under $2-12z/(5+3z)$ meets the pole line only at the central point; subtracting $G/(s-1/2)$ leaves a function holomorphic on a larger disk by compactness. Hence the directed coefficients tend to $(16/15)G=1.60175583433\ldots$, not $1.595769$. This proves a limit, not the value of every finite coefficient.

## 4. What depth actually buys: exact odd orders and a strict archimedean inequality

[Carbon §3.1](../persistent/carbon_phase1_foundational_duality_lab/ROUND2_REPORT.md#L109-L128), [c07](../persistent/carbon_phase1_foundational_duality_lab/scripts/c07_kodaira_spencer_tower_and_j0_faltings.py#L48-L180). Write $H=a+c$, $c=a+b$, $u_1=(b+2\sqrt{-ac})/H$, $z_i=1-u_i^4$, $d_i=1-2z_i$, $z_{i-1}=\phi(u_i)$, $\phi(u)=(1-u)^2/(2(1+u^2))$, $t_n^4=z_n$. Then $1-2\phi(u)=2u/(1+u^2)$ gives **$z_0=-a/b$** and $d_0=H/b$. The printed $(a-c)/(2a)$ gives $d_0=c/a$, not $H/a$ or $H/b$. With the correction, $\tilde t=d_0^{-2}$ and

$$\frac{dz_{i-1}}{z_{i-1}(1-z_{i-1})}=\frac{2u_i^2}{d_{i-1}}\frac{dz_i}{z_i(1-z_i)},\quad \frac{d\tilde t}{\tilde t(1-\tilde t)}=-d_0\frac{dz_0}{z_0(1-z_0)},\qquad \frac{du_n/t_n^3}{d\log(\tilde t/(1-\tilde t))}=2^{-n-2}D_n,$$

$$D_n=(t_n/u_n)\prod_{1\le j<n} d_j/u_j^2.$$

These are identities of differentials on the curve **before** evaluation, not differentials of algebraic numbers. The exact degree claim is true for these inputs, not just generic. The norm of $z_1$ to the rationals is $64acb^2/H^4$. If $ac$ is square use $\mathbf Q(i)$ and $z_1=-8b\sqrt{-ac}\,u_1^2/H^2$: either sign a square would force $b\sqrt{ac}$ square, hence $a,c$ fourth powers and $b$ square, impossible by Fermat's right-triangle theorem applied to legs $2\sqrt{ac},c-a$. If $ac$ is nonsquare use the norm directly. Now $u_{i+1}=(1\pm2u_i^2\sqrt{z_i})/d_i$ and $N(z_{i+1})=-64z_i(1-z_i)/d_i^4$ propagate nonsquareness of **both** signs and exclude stopping at a rational half-mark (a half-mark's norm is square). At the last quadratic step $N(\sqrt{z_n})=-z_n$ excludes collapse of the fourth root. Thus $[L_n:\mathbf Q]=2^{n+2}$; compare the [prior degree and mark argument](../persistent/astra63_phase2_unified_lab/ROUND2_REPORT.md#L106-L122).

### 4.1 Corrected price at every odd prime

Use normalized valuations $v(p)=1$ and *the weighted ideal* *(private archive)*. For $H^2D_n$ put $r=v(H^2D_n)+\min(0,v(u_n))$. All odd indices are tame, and $er$ is integral, so $\lfloor r+1-1/e\rfloor=\lceil r\rceil$. The allowed exponent of the rational denominator is the minimum over branches. These formulas are local for a **first** contact; if several branches meet marks, take the smallest allowance, not the product of penalties.

|First odd contact of order $k>0$|Allowed exponent on the restrictive branch|
|---|---:|
|$p^k\parallel ac$|$\lceil k/2^{n+2}\rceil$|
|$p^k\parallel b$|$\lceil k/2^{n+1}\rceil$|
|$p^k\parallel H$|$\lceil k/2^{n-1}\rceil$|
|$v(d_j)=k$, $1\le j<n$|$-k+\lceil k/2^{n-j-1}\rceil$|
|untouched|0|

Indeed a zero or one contact becomes a zero of half the order; a pole gives a zero of unchanged order. This follows directly from $\phi$, with $u$ near $1,-1,\pm i$ respectively. A half-mark has reciprocal successors of orders $\pm k$, **not** fourth power $1/2$. They hit one or infinity with order $4k$. At the final step both weighted mark contributions are zero. Otherwise the low branch gives $+k-2k=-k$ and the high branch $+k+2k-4k=-k$ before the terminal credit, respectively $k/2^{n-j-1}$ and twice that. At $H$ start with $2k$ instead of $k$. Before the first mark unit square roots cost only unramified extension, so $k$ is integral there. The same calculation explains the unramified **outside $2abc$** window through $K_3$ (quadratic steps alone): from $H$, successive post-mark orders $4k,2k,k$ or $4k,4k,2k$ need no ramification until the next step. It does not apply to the terminal fourth root.

For $[13,5,18]$, $N(H^4 d_1)=5H^8-4H^4(b^4-24b^2ac+16a^2c^2)$ has 7-order two. Only one first conjugate meets the mark: $u_1^4=1/2$ makes its reciprocal fourth power 2, distinct modulo 7. Hence the exact exponents are **$0,-1,-1$**. At depth four the restrictive rational order is $-3/2$, rounded to $-1$, not $-2$. The simple 13921 mark on $[2,3,5]$ remains neutral through depth four (no competing squared contact in the replay), and $3,5,7$ all give 1. At $3^9\parallel b$ the three credits are $2,1,1$; moving that power to $a$ gives $1,1,1$. Thus the printed product over all $abc$ with one denominator is **false**, though the corrected excess over the first radical bit decreases weakly to zero. At $H$ a ninth power gives $5,3,2$, not an invariant radical: the unit-exponent example cannot establish a uniform comparison by $H/R$ without additional charges. In particular no new odd rational denominator credit appears with depth.

### 4.2 A strict theorem in place of the informal optimality argument

The uniform $|D_n|_\sigma\asymp1$ is false even at fixed $n$: let $a=1,b\to\infty$ so all $u_i\to1$ and $t_n\to0$. But there is an **opposite-direction** strict comparison. Set $M(u)=\max(1,|u|)$. At a complex embedding put $u=u_n$, $z=1-u^4$, $d=1-2z$, $v=u_{n+1}$, $X=|u|^2$, $Z=|z|$. From $|1-v^4|=8|u|^2\sqrt Z\,|v/d|^2$ we get

$$\left(\frac{|D_{n+1}|M(v)}{|D_n|M(u)}\right)^4=\frac{8\max|1\pm2u^2\sqrt z|^2}{X\max(1,X)^2\sqrt Z}\ge\frac{8(1+4X^2 Z)}{X\max(1,X)^2\sqrt Z}>16.$$

The maximum appears because the roots are reciprocal. For $X^2<2$ use $1+4X^2Z\ge4X\sqrt Z$; for $X^2\ge2$ use $Z\ge X^2-1\ge X^2/2$. Thus **every** prolongation costs strictly more than a factor two, even before maximizing; embeddings can be matched via $K_n$ without assuming nested terminal fields. This proves strict worsening of the primitive rational-line norm whenever the dyadic allowance increases by at most one bit. In particular this holds for every $n\ge2$ on the entire odd-$v_2(ac)$ slice with $b$ odd: write $D=2^{n+2}$, $k=v_2(ac)$; the normalized raw order is $3/2+(k-6)/D$ by iteration and the normalized different $n+3-1/D$ by successive odd-order Eisenstein steps. The floor grows by at most one. It also holds at $a=16,b$ odd by the [three wild cases](../persistent/astra63_phase2_unified_lab/ROUND3_REPORT.md#L41-L63): adding $3/2-2/D$ to the displayed different gives floors $n+2,n+2,n+3$. Multiplying the starting differential by a rational constant does not change this primitive-line comparison.

These are one-dimensional **power-one** statements, not inequalities for unrestricted minima. In general one must still pay for the wild different. And the [Minkowski estimate](astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L67-L74) has a shrinking **coefficient** $2^{-n-2}$ multiplying $D_{L_n}$ plus $O_n(1)$; it does not say $E_m/m\to0$, let alone give a lower bound on $D_{L_n}$ or an independent absolute norm. Neither the alleged cancellation nor necessity of a multi-point construction follows.

## 5. The primal determinant and what the complementary lattices measure

[Carbon §3.2](../persistent/carbon_phase1_foundational_duality_lab/ROUND2_REPORT.md#L130-L139), [c07](../persistent/carbon_phase1_foundational_duality_lab/scripts/c07_kodaira_spencer_tower_and_j0_faltings.py#L183-L271). Take the full primal integral $q$-expansion lattice $S=S_\infty$ in the rational subspace, Petersson integral without index averaging. For a rational normalized newform let $m=m_f$ be the optimal modular degree. The [squarefree Agashe–Ribet–Stein comparison](astra63_w20_audit_w20_big4_turn1_and_b01_divisibility.md#L76-L90) identifies the full congruence denominator with $m$; orthogonal projection takes $S$ onto $\mathbf Z f/m$. The corresponding all-cusp identity uses the [extra integral tangent argument](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L153-L162); the two primal lattices need not coincide. Primitivity from $a_1=1$ gives pairing image $\mathbf Z$ on the Petersson dual. Its minimum **nonzero pairing** is 1; the printed minimum over nonzero dual vectors is 0 in rank at least two.

Since $S_-=S\cap f^\perp$ is the projection kernel, adjoining a lift of $f/m$ to a basis gives an integral basis. Orthogonalizing this last vector proves

$$\det G(S)=\|f\|^2 m^{-2}\det G(S_-)=\delta_f m^{-1}\det G(S_-).$$

Put $Q=\operatorname{pr}_{f^\perp}(S)\cong S/\mathbf Z f$ with quotient metric. The quotient $Q/S_-$ has order $m$, so $h(Q)=h(S_-)+\log m$ for $h(\Lambda)=-\tfrac12\log((4\pi^2)^{\mathrm{rk}\Lambda}\det G(\Lambda))$. By the semistable Manin constant theorem (Česnavičius, Thm. 1.2, [hypotheses](astra63_w20_audit_w20_big4_turn1_and_b01_divisibility.md#L60-L74)), the pullback of the minimal differential is $\pm2\pi i f\,dz$. Integrate $(i/2)\omega\wedge\bar\omega$ along the map of degree $m$: $m\,\mathrm{area}(E_{\rm opt})=4\pi^2\|f\|^2$. Thus $h_E=-\frac12\log(4\pi^2\delta_f)$ for the area convention, whereas **$h(\mathbf Zf)=h_E-\frac12\log m$**. Exactly

$$h(S)=h_E+h(S_-)+\tfrac12\log m=h_E+h(Q)-\tfrac12\log m.$$

The lattice equations are correct. But with $\pi:J\to E$, $i=\pi^\vee$, $A_-=\ker\pi$, $B_-=J/iE$, **pullback from $B_-$** is $\ker i^*=f^\perp$, whereas **restriction to $A_-$** gives the quotient by $\mathbf Q f$. These are the reverse of the asserted cotangent interpretations. Equating these integral lattices and metrics to actual Néron heights needs additional integral and metric comparisons. In particular $A_-\to B_-$ has kernel $iE[m]$ of order $m^2$ by $\pi i=[m]$, not degree $m$; the addition isogeny $A_-\times E\to J$ also has degree $m^2$. A geometric isogeny formula must include the differential index as well as the half-log-degree term. Defining names for the two modular lattices cannot remove that index. At squarefree composite levels $S_\infty$ need not even be integral at every cusp. The tautological cancellation after substituting the definition of $h_E$ proves neither a multi-block index asymptotic nor impossibility of other individual estimates.

**Exact replacement for floating projections.** From a rational basis take the column lattice of coefficients through $\max(40,\mathrm{Sturm})$ and its dual. This is the primal lattice by Sturm integrality (clear a minimal common denominator and reduce at each proposed denominator prime). For each rational newform intersect good-prime **left** eigenspaces until rank one; self-adjointness and normalization on $f$ give the exact projection row. If $m'$ is its denominator, the integer kernel basis adjoined to $f$ must have absolute determinant $m'$; the [verifier](../checks/astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_check.py#L75-L101) checks this without `bestappr`. Output by level:

```text
11:1 14:1 15:1 21:1 30:2 33:3 37:2,2 38:2,6 42:4
46:5 57:3,4,12 66:4,4,20 70:4 78:40 102:8,16,24
110:4,20,28 114:12,20,60
```

This is exact finite evidence for 29 forms, not a proof of the squarefree comparison theorem. The high-level $2534,53130$ degrees and area ratios $2,2,4$ are imported, **not** recomputed in `c07`; the [independent modular-symbol comparison](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L165-L177) is the source. The rough $0.0141\%$ comparison on 53130A is consistent with $g=13793$ and $m=1579253760$, not a deduction about the order of a complementary height.

## 6. Literal Zilber–Pink boundaries

### 6.1 Neatness and exact orbit complexity

[Carbon §4.2](../persistent/carbon_phase1_foundational_duality_lab/ROUND2_REPORT.md#L173-L189), [pure definitions](../../statements_only/statements_only/ZilberPinkHeights.lean#L15-L79), [bounds](../../statements_only/statements_only/ZilberPinkHeights.lean#L221-L256). Use the matrices $J'=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$, $H'=\mathrm{diag}(1,-1)$, $S'=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$; their span has index two in trace-zero integral matrices. The Killing matrix is $K=\mathrm{diag}(-8,8,8)$. At $J_0=J'/2$, the adjoint acts by the quarter-turn on the last two coordinates and zero on the first. Thus the cubic and positivity tests hold, and $B_0=(0,1,i)^t$ is a rank-one $+i$ frame. Conjugation by $J'$ has matrix $\gamma=\mathrm{diag}(1,-1,-1)$, preserves brackets, Killing form and the period set, and fixes $J_0$. Applying the map and its inverse to the connected component proves **equality of the domains**, not just membership of one point. Hence it lies in the generating set at level 2. Its order is two and it negates the frame, so odd weight forces vanishing there.

Conversely every positive $M\ge3$ suffices for neatness in this integral representation: choose an odd prime dividing $M$ or use $4\mid M$. All eigenvalues of $I+MA$ lie in $1+M\overline{\mathbf Z}_p$ by integrality of the eigenvalues of $A$, as do their multiplicative combinations. The binomial argument gives no nontrivial torsion there since $v_p(M)>1/(p-1)$. This proves actual eigenvalue neatness, stronger than matrix torsion-freeness. The same holds in the generated group since the principal congruence condition is a subgroup. The [archive](../../statements_only/statements_only/ZilberPinkHeights.lean#L251-L256) **assumes** $0<M$ and $3\mid M$; $M=2$ is a boundary witness for neatness, not evidence that three must divide a viable level or that the height assertion would fail there.

**Exact formula.** For a primitive positive-sheet vector $v$ of norm $D_*=v_0^2-v_1^2-v_2^2>0$, write $J_v=v/(2\sqrt{D_*})$. The period domain is precisely this sheet after normalization: for a trace-zero matrix the adjoint cubic fixes the norm, positivity excludes zero, and the normalized two-sheet hyperboloid has connected sheets. The rational line gives a `Special` orbit $S=\Gamma J_v$. Every nonempty closed subset of this orbit is the whole orbit by frame invariance, so the printed chain supremum is zero (also if no chains exist). A realizing Lie subspace cannot have dimension three, since the domain is uncountable and $\Gamma$ countable; nor two, since the adjoint of the timelike point would preserve a real line on the quotient by its axis, where it squares to $-1$. It must be a rational line. Integral automorphisms carry primitive vectors to primitive vectors and preserve the Killing form. A nonzero integer generator is a multiple of the primitive vector, and a primitive singleton suffices. Thus

$$\min\{\omega:\mathrm{ComplexityAtMost}(\omega,S)\}=\min_{\gamma\in\Gamma}|(\gamma v)_0|\ge\lceil\sqrt{D_*}\rceil.$$

For primitive positive forms $[A,B,C]$, $v=(A+C,C-A,B)/h$, $h=\gcd(A+C,C-A,B)\mid2$, giving $D_*=(4AC-B^2)/h^2$. When the **orbit contains** this reduced representative, $|B|\le A\le C$ implies $2(A+C)/h\le D_*+5$ for $h=1,2$ by substituting $B^2\le A^2$ and minimizing in $C$. The claimed orbit-independent upper bound is false. Take $[1,8,17]$, $v=(9,8,4)$, $D_*=1$ and the printed principal congruence group at $M=21$ (take $s\ge21$). Its first coordinates are $9\bmod21$, so the exact answer is 9, not at most 3. Replacing $8$ by $2t$, $17$ by $t^2+1$ for even $t$ and taking sufficiently large levels divisible by 3 gives unbounded failure at fixed discriminant four.

### 6.2 The seven-dimensional datum, field by field

Check [the full definition](../../statements_only/statements_only/ZilberPinkConjecture.lean#L164-L244), not just a signature. Put $L$ in coordinates $(I,J',H',S';e_1,e_2;z)$ with matrices from §6.1, standard columns and one central coordinate of the Heisenberg algebra. Define

$$[(A,v,r),(B,u,s)]=([A,B],Au-Bv,\operatorname{tr}(A)s-\operatorname{tr}(B)r+\det(v,u)).$$

* `LieLattice.alt`, `jac`: integral closure follows from the three brackets $-2S',2H',2J'$ in pair order, alternation is immediate and the determinant pairing transforms infinitesimally by trace. Hence the semidirect Jacobi identity, including the mixed triple. The verifier also checks each ordered matrix commutator. It is an index-four matrix sublattice of $\mathfrak{gl}_2(\mathbf Z)$, not the full integral conformal symplectic algebra.
* `Datum.w,u,deg,cen,low`: set $w=I$, explicitly **$u=\mathbf Qz$**. The adjoint has diagonal $0,0,0,0,1,1,2$, proving `deg` and the omitted `low`. The Killing diagonal is $6,-10,10,10,0,0,0$. For grade zero $x$, orthogonality gives $6x_0=0$, so it annihilates grade two; $w$ itself shows why this hypothesis is needed.
* `Pure`: $J=J'/2$ is grade zero. The adjoint cubic holds on grade zero including the weight axis. On the orthogonal part the required **negative** form is $-10 I_3$. On grade one $4\operatorname{ad}_J^2=-I_2$ and $\chi=-z^*$ evaluates $[v,Jv]$ to $(v_1^2+v_2^2)/2>0$ off zero. $J$ annihilates grade two.
* `periodPoints`, `hermitianDomain`, `complexDimension`, `IsFrame`: take translation and central parameters both zero, $\mu_0=-iJ-w/2$. The point lies in its component. The three blocks of $\operatorname{ad}_{\mu_0}$ have eigenvalues $(0,0,1,-1),(0,-1),(-1)$, diagonalizable. Thus rank after adding identity is 4. A basis of the kernel of the **transpose** after adding identity gives the required full-rank frame. The final natural-number subtraction is $3-1=2$.
* The remaining lines define predicates, **not more fields of `Datum`**. Integral matrices satisfying `IsAut` are a subgroup by composition and inverse (including pointwise grade-two fixing and equality of the component image). Taking all of them gives `Arithmetic` with witness $\{1\}$. For `IsForm` the constant 1 at weight and character zero meets holomorphy, right weight, transpose invariance, index and boundedness; the singleton packet produces the constant nonzero function in `forms`. In `OrbitEquivalent` the identity with zero shift witnesses reflexivity; the full rational subspace is bracket-closed, contains $u$ and gives a nonempty `domain`, whose specified hull is `Special`. This does **not** identify the quotient with a particular universal elliptic family, or verify the universal `ZilberPinkHolds` conclusion. `c09` computes a rank and subtracts 1, not an algebraic uniformization.

## 7. Claim-by-claim disposition and fresh receipts

Here `VERIFIED` includes paper deductions with standard named theorem inputs. `QUALIFIED` means a result survives on a restricted statement or with a necessary repair. `REFUTED` attaches to the specific false claim, not automatically to its conclusion. The numbered references below are to [the audited report](../persistent/carbon_phase1_foundational_duality_lab/ROUND2_REPORT.md); the explanations refer to this report.

|Claim|Verdict|Deciding reason|
|---|---|---|
|Archive pin, four suite digests, 16 reported controls, optimized-output equality|VERIFIED|Fresh byte comparison below; archive hash and declaration snippets, not formal proofs.|
|Controls as complete proof certification|REFUTED|Several compare stored constants; optimized mode removes child `assert`s.|
|§1 primal versus dual, all-cusp projection, signed Frey rows|VERIFIED|With **positive** minimum and optimal, not arbitrary isogenous, period; §5.|
|§1 repaired transform versus raw energy|VERIFIED|Half-plane area obstruction and the normalized split in §3.2.|
|§2.1 Newton, determinant, six outputs, telescope, stabilization, Sym-four defect|VERIFIED|§3.1, including the virtual rank-two exhaustion under cyclic positivity.|
|§2.1 permutation at 5 and trace signs in §2.2 proof|REFUTED|Fifth powers collapse; orders five and ten have residues 2 and 3 respectively.|
|§2.2 coherent local identities, incoherent failures, delayed flips|VERIFIED|Common or inconsistent labels, with the companions held fixed as specified.|
|§2.2 positive-density blowup|VERIFIED|Nonvanishing at 1; use the correct kernel for each degree.|
|§2.2 arbitrary abscissa and logarithmic singularity|QUALIFIED|No rate from divergence alone; possible zeros at smaller abscissae.|
|§2.2 conductor, sign, twist equations, Ramanujan traces|VERIFIED|Virtual and meromorphic, cyclic local argument at the bad prime.|
|§2.2 same-index mod $\sqrt5$|VERIFIED|All indices and exact ideal, §3.1.|
|Mod-3 analogue as an all-index statement|REFUTED|Good indices only; coefficient $-2$ at the bad prime versus zero.|
|§2.2 counterfeit infinite split energy, real value|VERIFIED|§3.2, independent certified real defect; numerical pole height separately imported.|
|§2.3 blowup and directed limit|VERIFIED|Symbolic constants only; both decimal gamma-derived values corrected.|
|§2.3 displayed inversion, residue phase, 32-cutoff proof|REFUTED|Missing phase, wrong powers, inadmissible cutoff, unsupported sampled tail.|
|§2.3 central angular detection|QUALIFIED|§3.3 proves a uniform interval for the actual large-cutoff interpolation.|
|§3.1 displayed base coordinate, uniform embedding lower bound|REFUTED|§4; $z_0=-a/b$ and a degenerating family.|
|§3.1 differential, degrees and unramified window|VERIFIED|After repairing the input; window concerns intermediate quadratic fields.|
|§3.1 three example rows, including both missing depth-four computations|VERIFIED|§4.1 and supplementary local runs below.|
|§3.1 common $abc$ credit formula and stated mark mechanism|REFUTED|Two denominators; reciprocal orders, not the asserted residue.|
|§3.1 dilution and optimal depth|QUALIFIED|Odd denominator monotonicity, strict weighted theorem with dyadic criterion, §4.2.|
|§3.1 deduction of zero surplus and discriminant cancellation|REFUTED|A decreasing slope does not give either inference.|
|§3.2 determinant and two named modular-lattice equalities|VERIFIED|§5 under their definitions as lattice heights.|
|§3.2 nonzero-vector dual minimum, complementary cotangent identification|REFUTED|Annihilator; pullback and quotient reversed.|
|§3.2 29 projections, 17 levels, floating residual|VERIFIED|Exact rational projection replay and separate numerical check.|
|§3.2 numerical $h_{\rm mod}(J_0(114))=-33.760422$|REFUTED|The report's own GP block prints **$-1.828310$**, all three rows.|
|§3.2 claimed global multi-factor asymptotic consequence|QUALIFIED|Two-block algebra alone gives no such estimate or impossibility theorem.|
|§4.1 identity, pencil, genus, minimal model, infinite primitive off-pair family|VERIFIED|§2; in fact every rational point avoids all pairs.|
|§4.1 trivial torsion|REFUTED|$(-10,0)$; the full torsion is $C_2$.|
|§4.1 rank-one generator and decimal height|QUALIFIED|Saturation proved here; the GP number uses the full $x$ convention.|
|§4.1 `OffLines(6)` as a literal archive refutation|REFUTED|Only a strengthening with a changed guard is refuted.|
|§4.1 cubic Wronskian, specialized eliminations|QUALIFIED|Wronskian verified; `c08` contains no advertised resultant audit.|
|§4.2 level-two obstruction, odd-weight vanishing, neatness at positive multiples of 3|VERIFIED|§6.1 proves the stronger neatness assertion.|
|§4.2 necessity of divisibility by 3|REFUTED|Level four already works for neatness.|
|§4.2 lower bound and reduced-representative calculation|VERIFIED|Exact minimum and primitive normalization in §6.1.|
|§4.2 unrestricted Gauss upper bound|REFUTED|Level 21, discriminant four, 9 versus 3.|
|§4.2 seven-dimensional datum and dimension subtraction|VERIFIED|With explicit $u$ and the integral sublattice, §6.2.|
|§4.2 identification as the universal elliptic quotient|QUALIFIED|A matching dimension is not an identification.|

**Replays.** All substantive runs on the designated remote worker at nice 10 with two-thread cap. Sources pinned at `9f3fd2a`, compared with the `cafe139` frontier and its synchronized copies. The [master](../persistent/carbon_phase1_foundational_duality_lab/scripts/carbon_phase1_r2_check.py#L60-L158) on fresh source copies including `c01,c04` reproduced the 346,624-byte archive SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` and 41 Lean members. `python3 -B` and `python3 -I -O -B`, both with `--selftest`, gave identical stdout SHA-256 `ff594fd9a98f06be4e275aad3b2b7aa2b2b82f48208c5b2edc310ae917526d82`, suite digests `b4f1acb9a3c4908b`, `c562bf7f20a17f5b`, `7511546424709ef0`, `916b36ecb7becdb2`, master `5fa78b6a05286dec`. The top digest hashes reported payloads, not the mathematical text. `expect_reject` accepts arbitrary exceptions; `M08` hardcodes 60, `M10` tests seven samples against 10, and `M16` hardcodes 2. These controls do not reject the erroneous torsion and height statements above.

**Extra checks.** The unmodified `c07` enables depth four only on $[2,3,5]$. Re-enable both other rows in its GP block: the squared-mark row completes with $m_7=-1$; the other overflows the 512 MB stack. Restrict the last integral basis to prime 3; after a second overflow at 768 MB, allowing stack growth to 3.2 GB gives $m_3=1$ at depth four (only prime 3 is used from that partial maximal order). The failed runs are not counted as passes. Extra logs SHA-256 `74329300f1eca5e7ed9f0b1053626045a0a25f1996fcff797783516bb8387f6d` (first, mixed outcome) and `01268f069cde3b9611f175abecc41f4226198a880285c90b4f57b9b137b547fa` (restricted). The original Petersson GP block separately returns max residual $2.454\cdot10^{-34}$, numerical only, and for 114 the pairs $(m,h_E)=(20,-.180691),(12,-.443804),(60,.408292)$. Do not turn the floating residual into an interval certificate.

**Independent verifier.** Run `python3 -B attacks/checks/astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_check.py --selftest` with GP, SymPy and python-flint. Exit 0, **38** specific negative rejections, stdout SHA-256 `7910a843e05b096c2438bba357de9a008c5ca23be2ab538ecb91c647b200f72c`. It rejects incorrect inputs at the named check rather than any incidental exception. Besides the tests above it evaluates the two Lie algebras, 192,235 reduced-form inequalities, all contact types through ten steps and order 79, weighted branches through depth four, and 387 finite CM unit counts. The direct spin sum takes the resolvent identification as input. The verifier does not prove the external CM, discrepancy, modularity or Néron theorems, or the general inequalities by sampling.

## 8. How much of the kernel argument passes to a cyclic quartic type?

Here is a first **integral** extension of the scalar step, not a height theorem in higher dimension. Let $K/\mathbf Q$ be cyclic quartic with generator $\sigma$, absolute discriminant $\Delta$, ring $O$ and $\rho(x)=x\sigma(x)$ (the adjacent pair, up to choice of generator). If $T\subset\widehat O^\times$ is open of index $H$, the closed additive $\widehat{\mathbf Z}$-span of $\rho(T)$ contains $C\widehat O$ for some

$$C\le14400\,\Delta^3 H^8.$$

In particular a finite kernel stable under these norm scalars becomes stable under the full ring after multiplying **into its core** by $C$, as in §1.3. The norm image need not have finite index in the ambient unit group.

**Proof.** The span is a ring by multiplicativity. Project to $O_\ell=O\otimes\mathbf Z_\ell$; the local indices $h_\ell=[O_\ell^\times:\mathrm{pr}_\ell T]$ have product dividing $H$, even with correlations. Put $t=2\ell^{1+v_\ell(h_\ell)}$. By the local logarithm on $1+2\ell O_\ell$, every $1\pm tx$ with $x\in O_\ell$ is an $h_\ell$-th power of a unit, hence in the projection. Subtract their norms to get $2t(1+\sigma)x$. Products therefore give $4t^2\Delta O_\ell$: indeed the products of pairs from $(1+\sigma)O_\ell$ span a module containing $\Delta O_\ell$. To see this, extend scalars faithfully flatly to the integers of a local splitting field. The four-embedding matrix of an integral basis has determinant $d$ with $d^2=\Delta$ up to sign. Its image contains each $d e_i$ by the adjugate. Applying $1+\sigma$ gives adjacent edges multiplied by $d$, and multiplying neighboring edges gives $d^2 e_i$. This proves the assertion also at ramified primes.

At $\ell\nmid\Delta$ with $\ell>2h_\ell+4$ the whole ring already occurs. Otherwise modulo $\ell$ a nonzero linear functional would kill $x\sigma(x)$ on more than $2\ell^3$ inputs, since the four-dimensional étale algebra has at least $\ell^4-4\ell^3$ units. This contradicts the degree-two zero bound: over a splitting field the four coordinate monomials are distinct neighboring products. Lift by Nakayama. The product $P$ of the exceptional primes divides $\operatorname{rad}(\Delta)$ times a product bounded by $30H^3$: beyond $2,3,5$, each remaining small prime has $h_\ell\ge2$ and $\ell\le4h_\ell$. Hence $C=16\Delta H^2 P^2$ works locally everywhere and thus globally by the idempotents and closure. ∎

## 9. Strict dual list

**List B — LOAD-BEARING PROVED / EXACT-COMPUTED.** On every degree-$D$ field the three literal Lang–Silverman clauses hold for geometric CM elliptic powers with $(2D)^{1400g^5}$ and mixed products up to geometric isogeny with $(2D)^{5600g^8}$. The explicit class-number budget has no exceptional field. The sextic has group $\mathbf Z\oplus C_2$, and the $N=6$ extension fails over the rationals. The same-index congruence is sharp globally. Odd contact prices, a strict archimedean comparison, the primal determinant, a level-sensitive orbit formula and the rank-seven datum are proved above. Section 8 bounds the integral span for a cyclic quartic norm. Section 7 lists the separate finite checks, imported inputs and 38 controls.

**List B — REFUTED / NEGATIVE REGISTER.** In particular, correct the summary for `9f3fd2a`: $M=2$ fails neatness but $M=4$ works; the depth comparison is proved here only under the stated dyadic criterion. The sextic torsion, common credit denominator, complementary cotangent labels and Gauss upper bound fail as specified in §7. These corrections are for the landing coordinator; the tracked errata file is not changed by this submission.

**List A — CONDITIONAL / PARTIAL / NUMERIC.** No universal Lang–Silverman statement, simple higher-dimensional CM height bound, unrestricted absolute small-section bound, all-input wild monotonicity theorem, height-one modular lift, genuine-doublet holomorphy, general cubic elimination or Zilber–Pink conclusion follows. Turn the floating level-114 comparison into a numerical certificate only after interval enclosure of the periods and Gram determinant. Turn §8 into a kernel budget in terms of $g,D$ only after controlling both $\Delta$ and the input subgroup index $H$ by field-of-definition estimates. **Gate C remains 0/6**; no graph count changes.

**List A — HUNCH.** For a primitive cyclic quartic type, try to recover a small source by bounding its polarizable ideal-class orbit over the endomorphism field. The next attack is to bound the discriminant and the index on the **source** side of reflex reciprocity; the integral span on the target side is no longer the first missing step.

**DO-NOT-REDO / KILL CRITERIA.** Do not seek an open image in all quartic units: $\rho(x)\overline{\rho(x)}$ is scalar over $\widehat{\mathbf Z}$. If a proposed source-degree argument controls only the exponent of a class group, not the orbit size, stop that inference. If a new depth comparison uses only the decreasing odd credits, reject it until the dyadic allowance is controlled.

Digest convention: verifier literal. In each Markdown file zero only the report and inbox 64-hex slots in the following record before hashing UTF-8 with LF. Literal final hashes are supplied separately at handback.

```yaml
completion_record:
  proved: "For every D and g>=1 all three printed LangSilverman clauses hold for geometric CM elliptic powers with (2D)^(1400g^5), and mixed CM elliptic products up to isogeny with (2D)^(5600g^8). The sextic group is Z plus C2; the global sqrt(5) congruence is sharp. A cyclic quartic norm span has multiplier at most 14400 Delta^3 H^8 for input index H."
  open_assumptions: "No exceptional discriminant for this family. Higher-dimensional simple factors, unrestricted small sections, general wild monotonicity and genuine-doublet holomorphy remain open here."
  refuted: "Trivial sextic torsion, the common abc credit denominator, the printed decoy inversion, the complementary cotangent labels, necessity of level divisible by three for neatness, and the orbit-independent Gauss upper bound."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — removes the fixed CM field and separates arbitrary isogeny glue between distinct elliptic CM types."
  audit_needed: "Independently check the Frobenius minor in 1.2, mixed scalar isolation in 1.6, sextic saturation in 2 and the weighted depth inequality in 4.2 and the cyclic quartic span lemma in 8."
  next_attack: "Bound the discriminant and source-side reciprocity index for primitive cyclic quartic CM via the polarizable ideal-class orbit."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_lang_silverman.md fef55b6ec13da14ee5a8f21e0710ba147784d63e8c1a872624283892ed044aa1"
    verifier: "attacks/checks/astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_check.py 38e498545d5deda5c2a4e38f8364bc56d4843ba8bf4b8f1514a742b77c0cd0fe"
    inbox: "wiki/inbox/20261212-211506_astra63-w20_lane4-r4-carbon-r2-audit-cm-ls_b610.md 1a5880f8dce266e3c74ea3eff4312e2957b36a96a357421d2e214d245c55c11b"
```
