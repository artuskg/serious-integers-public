# Row 25 · Ground-field quaternionic orbits and adaptive elliptic intersections

**Programm A, Round 5.** This is a paper report against `7366b2dce3e70eee69bb5c67e7e1b14ea404cf5f`. The *Round 4 report* *(private archive)* is called R4 and remains unchanged. Its literal SHA-256 is `4c6356d496365f5cce9544cd47a6d628e0cacb016eaf9bad92454d73e3caa55c`. The [source](../../statements_only/statements_only/LangSilvermanConjecture.lean#L322-L379) has SHA-256 `2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1`. No archive change, theorem-prover build or claim of closing the file. The baseline is Gate C 1/6 kernel and 3/41 paper, Gate D 0/6 and 0/41. Both deltas are zero. New results marked unchecked require an independent audit before downstream use.

## 1. LOAD-BEARING PROVED

### 1.1 The quantity to bound

The [three clauses](../../statements_only/statements_only/LangSilvermanConjecture.lean#L352-L379) share $B=(2D)^{\operatorname{ack}(32,g)}$, $D=[k:\mathbb Q]$. The first needs the whole unnormalized bad log sum and the differential tests of Below for each generating point. The second needs the original-field differential test also for generating sublevels and independent generating tuples with the half-pairing determinant. The third needs the absolute gap off torsion and a count in every subgroup, including torsion. I use *R4 §1.1* *(private archive)* for the interpretation of the embedding and form normalizations. Line 379 is still a placeholder.

For a geometrically simple positive-dimensional variety every nontorsion point is dense up to taking the algebraic group closure, and the torsion subgroup over a number field is finite. Indeed the identity component of an infinite closed subgroup has positive dimension. Fixed division of a finite group stays finite. Thus on this class a bound for every such point is also a bound for generating sublevels. For a surface with everywhere good reduction put $H=\max(1,h_{\rm st}(A))$ with the product-area metric of the source. For a fixed embedding with height $h$, a lower bound $\min_{P\text{ nontorsion}}h(P)\ge H/B_0$ gives $\operatorname{reg}_h(P_1,\ldots,P_r)\ge(H/(rB_0))^r$ on independent tuples by packing disjoint balls of half the shortest length in the real span and inscribing a cube. The same packing gives $\#\Gamma_{\le T}\le\#A(k)_{\rm tors}(1+2\sqrt{B_0 T})^r$ for rank at most $r$. For integer $T\ge1$ use $B\ge16B_0$, so that $\lfloor\sqrt{BT}\rfloor\ge 2\sqrt{B_0T}$, and $B\ge\#A(k)_{\rm tors}$. At $T=0$ the second condition alone suffices. An empty nontorsion set requires only the torsion check. These are reductions, subject also to the form comparison in R4 and control of arbitrary polarizations.

The alternative numerical target in *R4 (170)* *(private archive)* on the minimal field $K$ of a marked principally polarized Zarhin variety $B$ is
\[
 1+h_{\rm st}(B)^+\ \le\ C_g(2[K:\mathbb Q])^{1000}(1+\delta_K+s_K).
 \tag{1}
\]
Here $\delta_K=\log|\operatorname{disc} K|/[K:\mathbb Q]$ and $s_K$ is the normalized bad support. This is a sufficient input in R4. It does not mention a point. A lower bound on coincidences of one prescribed point would be a different route. Throughout the quaternionic part $\mathcal O$ is a maximal order of the indefinite quaternion division algebra $B_6/\mathbb Q$ of discriminant 6, acting with the compatible principal Rosati involution. For a symmetric rigidified principal theta line $L$ use $h=\widehat h_L$, $m(P)=\min_{0\ne\alpha\in\mathcal O}h(\alpha P)$ and $\mathcal R(P)$ for the determinant on an integral order basis with diagonal $h$. Write $F=5+h_{\rm st}(A)^++\log 2$. In particular $m(P)$ and $h(P)$ can differ.

### 1.2 The integral comparison, including primes dividing the level

**PROVED-FULL [theorem | unchecked | class].** Let $A/k$ be a principally polarized QM surface as above with everywhere good reduction. Let $n\ge4$, $N=n^2$ and $P_1,\ldots,P_N\in A(k)$ give independent evaluations of the symmetric rigidified line $nL$ over $k$. Use the actual abelian scheme and its normalized extension of $nL$. If $\ell_v$ is the integral cokernel length and $\bar h=N^{-1}\sum_i h(P_i)$, then
\[
 \boxed{\quad \frac1N\sum_{v\nmid\infty}\frac{\log Nv}{D}\ell_v
 \le n\bar h+\frac{h_{\rm st}(A)+\log n}{2}+\log(2\pi)
 \ \le\ n\bar h+\tfrac12(F+\log n).\quad}                         \tag{2}
\]
Only $nL$ need descend. An even power is available from the Poincaré line and the polarization. For $L$ defined only geometrically, different symmetric choices differ by 2-torsion, giving the same quadratic height. In particular one can use $t=\max h(P_i)$ and $C=1/2$ in the question. This is a square evaluation determinant. There is no assertion here about a chosen smaller minor of an arbitrary rectangular matrix.

**Integral structure.** The abelian scheme is regular. Extend a rational divisor for the line by closure and normalize by the pullback of its zero restriction. Any two extensions differ by a vertical divisor, pulled back from the base since every fibre is geometrically integral and reduced. The same argument on the cube shows that the normalized generic cube trivialization extends, since its vertical divisor is detected by the zero section. All cubical identities then hold by density. Use the cubical metrics at infinity. Points extend by properness. For this line the Mumford group of its square extends by the finite flat group $A[2n]$. Thus the hypotheses of [Pazuki, 0907.1458v2, Definition 3.1 and Theorem 3.4(ii),(v), pp. 11–13](https://arxiv.org/abs/0907.1458v2) hold on this very scheme. The split torsion sections in his Definition 3.2 are not a hypothesis of 3.4(ii),(v). In particular taking integral evaluations here loses no index, even at residue characteristic dividing $2n$. Direct image is locally free of rank $N$ by torsion-freeness and generic Riemann–Roch.

The normalized degree of the evaluation line at $P_i$ is $nh(P_i)$. With probability Haar $L^2$ metrics the source has slope
\[
 \mu=-\tfrac12(h_{\rm st}+\log\pi)+\tfrac14\log(N/(2\pi)^2)
     =-\tfrac12 h_{\rm st}+\tfrac12\log n-\log(\pi\sqrt2).
\]
Indeed Pazuki §2.2 divides the squared product-area norm by $\pi^2$ in dimension two. If $d_\sigma$ is the norm of the determinant at a complex embedding, the Arakelov degree formula for the determinant section reads
\[
 \frac{\sum_v\ell_v\log Nv}{DN}
   = n\bar h-\mu+\frac1{DN}\sum_{\sigma:k\hookrightarrow\mathbb C}\log d_\sigma .
 \tag{3}
\]
The plus sign on the last term follows by moving the negative archimedean log norm to the other side. No global integral basis is used.

**Period bound.** In the polarization metric the real period lattice $\Lambda$ has covolume 1 since its symplectic form is unimodular. For any nonzero period $x$, the map $B_6\to H_1(A,\mathbb Q)$ given by $\alpha\mapsto\alpha x$ is injective by division, hence an isomorphism. The metric is adjoint for Rosati. Put the positive involution in transpose form over $\mathbb R$. As in elementary trace duality, the Gram form on $\mathcal O x$ is $\tfrac12\operatorname{tr}(S\alpha^*\beta)$ for some real symmetric $S>0$ with $\operatorname{tr}S=2\|x\|^2$. In fact represent the functional $\beta\mapsto(x,\beta x)$ by trace, use adjointness for symmetry, then test rank-one real matrices for positivity. The trace discriminant of the maximal order has absolute value $6^2$. Composing with the involution of determinant of modulus one and dividing each entry by two gives determinant $9/4$. Right multiplication by $S$ has determinant $(\det S)^2$. Therefore
\[
 1\le [\Lambda:\mathcal O x]^2=\tfrac94(\det S)^2
                  \le\tfrac94\|x\|^8,\qquad \rho^2\ge\sqrt{2/3}>4/5. \tag{4}
\]
Here $\rho$ is the shortest period. The proof also works with extra endomorphisms.

**Evaluation norm.** The ball of squared radius $2/(\pi n)$ around any lift embeds since this is less than $\rho^2/4$ for $n\ge4$. In a holomorphic frame centered there the squared metric of $nL$ is $e^{-\pi n\|z\|^2}$, by the constant polarization curvature and a holomorphic change of frame. Haar measure is Euclidean volume. The radial mean inequality applied to the squared holomorphic coefficient bounds the squared norm of any section from below in $L^2$ by its squared point value times
\[
 \int_0^{\sqrt{2/(\pi n)}} 2\pi^2 r^3e^{-\pi nr^2}\,dr
      = n^{-2}(1-3e^{-2})>1/(2n^2).
\]
Thus $d_\sigma\le(\sqrt2\,n)^N$ by Hadamard. Substitute in (3) and use $\log(2\pi)<2$. This proves (2). The argument is independent of the Smith-depth inputs.

**Checks on scope.** A non-CM fibre and a nontorsion orbit giving such evaluations are constructed below. Already at $n=4$ the ball fits by $1/(2\pi)<1/5$. Sixteen copies of zero violate independence and give a generic cokernel of positive rank. At $n=1$ this particular ball argument fails. The source at $n=4$ has rank 16 even in characteristic two, where the auxiliary finite flat group has rank $8^4$ and need not be étale.

### 1.3 What the new constant buys

**PROVED-FULL [implication | unchecked | class].** Suppose in addition that $A$ is geometrically simple, the action is over $k$, and $P\in A(k)$ is nontorsion. For every finite place with uniformizer $\pi_v$ put
\[
 D_{v,j}=\#\{\alpha P\bmod\pi_v^j:\alpha\in\mathcal O\},\qquad
 w_v=\log Nv/D .
\]
For $Z>0$ put $J=F+Z+\log(2+1/Z)$ and $n=4\lceil J/Z\rceil$. If a selection of pairs $(v,j)$ has $D_{v,j}\le n^2/16$ and $\sum w_v/\sqrt{D_{v,j}}\ge Z$, then
\[
                \mathcal R(P)^{1/4}\ge\frac{Z^2}{48J},\qquad
                         m(P)\ge\frac{Z^2}{60J}.                         \tag{5}
\]
This includes the initial plateau mass $Z_0$ of [W3.5](progress_validation_wall3.md#L85-L125). No unramified or split assumption is needed for the selected-pair version.

Here are the details, adapting [the multilevel test, §1.1](../wave-20/astra63_w20_hindsight_archaeology_persistent_dreamers.md#L32-L81) to (2). The order orbit lattice has rank four by division and covolume $\sqrt{\mathcal R}$ in the canonical metric. A translated ball of squared radius $u>(2/\pi)n\mathcal R^{1/4}$ contains a set $\Gamma$ of more than $2n^2$ orbit points by volume averaging. Its differences support $N$ independent evaluations. Otherwise a divisor $D'\in|nL|$ contains all differences and each $D'+\gamma$ contains $\Gamma$. If there is no common curve, sum over components of one translate and intersect each with a translate omitting it. This gives at most $(D')^2=2n^2$ points. For a common curve $C$, all $x-D'$ with $x\in C$ contain $\Gamma$. Two such divisors have no common component for a general pair of points since the differences causing a common component form a finite union of cosets of finite stabilizers by simplicity. This again gives at most $2n^2$ points. The height cost is at most $4u$. Local finiteness permits passage to the endpoint.

At each depth and in each class of size $b$ the determinant length pays $S_2(b)$, the sum of the first $b$ monomial degrees in two variables, starting at zero. Indeed expand in a local frame about a representative, extract the uniformizer powers from the distinct Taylor monomials in each nonvanishing minor and repeat on the integral rescaled polynomials at the next level. This argument works at every finite truncation. The piecewise linear interpolation has values $j(j+1)(j-1)/3$ at $b=j(j+1)/2$, hence $S_2(b)\ge (2\sqrt2/3)b^{3/2}-b$ by convexity of the lower function. At most $D_{v,j}$ classes occur. Jensen and (2) now give for any admissible $n\ge4$
\[
 \frac8\pi n^2\mathcal R^{1/4}+\tfrac12(F+\log n)
 \ \ge\ \sum_{v,j} w_v\left[\frac{2\sqrt2}3\frac n{\sqrt{D_{v,j}}}-1\right]_+.
 \tag{6}
\]
Each positive summand requires $[D_{v,j}]P\equiv0\bmod\pi_v^j$ with $D_{v,j}< n^2$. The support is finite by separatedness applied to a finite list of nonzero multiples of $P$.

For the stated $n$ we have $4J/Z\le n\le8J/Z$, $J>6$ and $F+\log n\le J+\log(8J)\le2J$. Subtracting the last cost on the left leaves at least $(2\sqrt2/3-1/2)nZ$. Since $\pi(2\sqrt2/3-1/2)/64>1/48$ this proves the first bound in (5). The orbit analogue of the trace calculation in (4) gives $\mathcal R^{1/4}\le\sqrt{3/2}\,h(\alpha P)$ for every nonzero integral $\alpha$, because the suborder lattice $\mathcal O\alpha$ has index $|\operatorname{Nrd}\alpha|^2\ge1$. This proves the second bound. In particular if $Z=\eta F$ with $0<\eta\le1$ and $\log(2+1/Z)\le F$, the hypothesis at this one level implies $m(P)\ge\eta^2 F/180$. All uses here of a collision lower bound are explicit.

**Non-vacuity and edge.** Given any such $A,P$, choose a place $v$ above an unramified rational prime at least 5 and replace $P$ by the nonzero multiple $[\#A(\kappa_v)]P$. All orbit points now reduce to zero. Take $Z=w_v$. At $n=4$ a first image of 1 is admitted and 2 is excluded by the selected-pair test. Images larger than 1 actually occur for the original point almost everywhere. The constructed multiple need not have small height. For the W3.5 application $a_{v,1}$ is precisely the number of initial terms with $D_{v,j}=D_{v,1}$, as is also clear from the image filtration without invoking Smith form.

### 1.4 A prescribed ground-field point with no eligible unramified prime

Write $Z_0(n)$ for W3.5 over **all** unramified places above $p\ge5$ and
\[
 M(n)=\sum_{v\nmid\infty}\sum_{j\ge1,\ D_{v,j}\le n^2} w_v/\sqrt{D_{v,j}} .
 \tag{7}
\]
The latter includes ramification, residue characteristics 2 and 3, all depths and even the threshold for the last possible pair collision. It is finite for a nontorsion point. Use $t$ with the three orders $2,4,6$ at $0,1,\infty$ on $X^6/\langle w_2,w_3\rangle$. This is the parameter of R4 (51), unrelated to the height upper bound in §1.2.

**PROVED-FULL [counterexample | unchecked | class].** There are constants $d_*>0$ integral and $c_*>0$ rational with the following property. For every integer $u\ge1$ and every finite integer cutoff $T\ge4$ there is an infinite sequence of geometrically simple principally polarized QM surfaces $A/k$ with full level 15, compatible action, symmetric theta line and everywhere good reduction, and nontorsion points $P\in A(k)$. The degree is $D=d_*u^2(u^2+2)$, $k=\mathbb Q(t)$ is also the minimal marked field of the principally polarized Zarhin construction, $[k(P):k]=1$, and the branch sum in R4 (51) vanishes. Along the sequence $h_{\rm st}\to\infty$, $m(P)/H\to c_*/u^2$, and simultaneously for all $4\le n\le T$ one has $Z_0(n)=0$ and $M(n)=O_{u,T}(1)$.

The cutoff can thus be any prescribed function of the **actual** degree, with no effectiveness requirement. In particular take $Z=\eta(D)F$ for any prescribed $0<\eta(D)\le1$. Eventually $J/Z\le 1+2/\eta(D)$, so neither (5) nor the larger level in W3.7 has its required mass if $T$ is chosen to cover both. This disproves an automatic supply even for arbitrarily small constant ratios as the degree varies. It does not give a small ratio relative to an arbitrary negative power of $D$. It places no upper restriction on $\delta_k/H$. In particular it does not disprove (1).

### 1.5 Construction and proof of the field assertions

**Fixed family.** Take a connected smooth projective curve $Y$ over a fixed number field $B$, geometrically connected after choosing the field of constants, mapping finitely and dominantly to the QM curve, with universal abelian surface $X\to Y$ after pullback. Include the compatible principal polarization, full symplectic level 15, a symmetric rigidified theta line $L$, and functions
\[
                         b_6^6=t,\qquad b_4^4=t-1.                       \tag{8}
\]
For the moduli inputs see [Hill–Lawson, arXiv:0902.2603v2, Theorem 2.8, §§2–3](https://arxiv.org/abs/0902.2603v2) and [Chen, arXiv:2511.07814v1, §§2.1–2.3, table on p. 4](https://arxiv.org/abs/2511.07814v1). In characteristic zero the order moduli stack is proper, with complex uniformization by the upper half-plane, and the compatible polarized coarse image is the rational Atkin–Lehner quotient in the stated coordinate. Full level removes automorphisms. A symmetric principal representative can be chosen after finite extension of the function field, since such representatives form a torsor under the dual 2-torsion geometrically. On the normalization it extends by regularity and normalization at zero, as in §1.2. Adjoin the two radicals and take a smooth projective connected normalization. All of this is done once before $u,T$ are chosen.

Put $\omega=\det e^*\Omega^1_{X/Y}$, $d_\omega=\deg_Y\omega>0$, $W=\pi^*\omega$ for $\pi:X\to Y$. Positivity follows either from the ample Hodge power on the minimal compactification, or by pulling back the positive Hodge curvature along the nonconstant period map. Write line bundles additively. Choose fixed positive integers $a,b$ such that $E=aL+bW$ is very ample, using relative ampleness and then sufficient base twist. In numerical intersections,
\[
 L^3=0,\qquad W^2=0,\qquad L^2 W=2d_\omega,\qquad
 L^2(\alpha^*L)=0,\quad LW(\alpha^*L)=d_\omega\operatorname{Trd}(\alpha^*\alpha).
 \tag{9}
\]
In the last trace the star is Rosati. The zero products of three rigidified symmetric fibre lines follow by pullback by $[2]$, scaling them by $4^3$ while its degree is $2^4$. The mixed fibre intersection follows by taking the linear term of $(L+x\alpha^*L)^2/2$ on a fibre. It equals $\det(1+x\alpha^*\alpha)$ in the real split representation by Riemann–Roch and the square of the reduced norm for the degree of a QM endomorphism. Equality at zero fixes the sign. The remaining products follow from the base dimension and principal type.

**Avoidance in codimension two.** Let $q$ be a common multiple of $1,\ldots,T^2$, to which one may add any fixed finite list of positive integers. Take a general complete intersection $C$ of two members of $|E|$ over $B$. It is smooth and misses $X[q]$ completely. Indeed $X[q]$ has dimension one, so the first cut meets it in finitely many points and the second can avoid them all. This imposes no increase of degree as $q$ grows. Bertini and avoidance are open conditions over an infinite field. Let
\[
                         C_u=[u]^{-1}C\subset X .
\]
It is smooth since $[u]$ is étale here and geometrically connected as an intersection of two ample divisors on a smooth projective threefold. For instance apply the Koszul resolution and Kodaira vanishing by duality to $-[u]^*E,-2[u]^*E$ over an algebraic closure to obtain $H^0(\mathcal O_{C_u})=\overline B$. Thus it is geometrically integral. It misses $X[q]$ since multiplication preserves that subgroup. By (9) its degree over $Y$ is $2a^2u^4$. Its tautological point is denoted by $P$.

After spreading the proper family, curve, line and maps outside a finite set $S$ of rational primes, $[q]P$ does not meet zero in **any** residue fibre there. This follows by properness from the empty intersection in characteristic zero. Enlarge $S$ to include 2, 3, 5 and any primes excluded by the chosen models. Take a quadratic extension $B'/B$ ramified at every place over $S$, by adjoining a square root of an element of valuation one at each, using weak approximation. This is the sole extra constant field after choosing the curve. Regard $C_u/B'$ as an integral curve over $\mathbb Q$. The extension does not change its geometric degree. It forces ramification at all the exceptional rational primes in every residue field containing $B'$.

**Keeping the actual minimal field.** In the embedding by $E$ choose a base-point-free pencil on $C_u$ over $B'$ whose function $f$ generates $B'(C_u)$ over $\mathbb Q(t)$. Here and below the degree of a map from this curve to $\mathbb P^1_{\mathbb Q}$ counts the constants. To see existence, take a denominator linear form nonzero at every geometric generic point over $t$. Ratios of coordinate forms by this denominator generate over $B'$. Distinct embeddings over $\mathbb Q(t)$ are separated either by a coordinate ratio or by a constant, the latter obtained from a multiple of the denominator. For each pair the forms failing to separate lie in a proper $\mathbb Q$-linear subspace of the coefficient space over $B'$ viewed over $\mathbb Q$. Also avoid the finite set of geometric zeros of the denominator. A finite union of proper subspaces cannot exhaust this space. Thus $(t,f)$ is birational to its image over $\mathbb Q$. Outside a finite exceptional set, for every closed point $z$ above a rational $f$-value we have
\[
                  B'\subset\kappa(z)=\mathbb Q(t(z)).
\]
This uses the open isomorphism on the image curve, even when constants are recovered only as rational functions of the two coordinates. The degree of $f$ is
\[
 [B':\mathbb Q]\,E\cdot(au^2 L+bW)^2
   =4[B:\mathbb Q]a^2 b d_\omega\,u^2(u^2+2).                             \tag{10}
\]
This fixes $d_*$ independently of all exceptional sets, pencils and cutoffs.

**Simple specializations.** The geometric monodromy on integral homology over $C_u$ is nonabelian. Indeed a nonconstant finite map of compact curves surjects on a finite-index subgroup of the target fundamental group, by deleting branch values and then filling punctures. On the torsion-free level curve the uniformizing lattice acts faithfully on the rational quaternion lattice and is not virtually abelian. A finite-index subgroup still uniformizes a compact hyperbolic curve. Hence two monodromy matrices have a nonidentity commutator, visible modulo some prime $\ell$. Take the connected finite étale cover over $B'$ associated with the kernel of arithmetic monodromy on the $\ell$-torsion, with any needed constant extension included in this cover. This is the cover of one orbit of full frames. It is integral over $\mathbb Q$. Apply Hilbert irreducibility to its composite with $f$, a generically separable finite cover of the rational line. One may impose finitely many nonempty open conditions on the rational line over $\mathbb R$ and $\mathbb Q_p$ simultaneously, by Hilbert irreducibility with weak approximation. All specializations are outside finite exceptional sets. The resulting fibre on $C_u$ is a single closed point $z$ of degree (10), and irreducibility of the full cover gives the full nonabelian image over $k=\kappa(z)$, since the action on the selected frame orbit is regular. Equivalently, the image acts transitively on a torsor under the original finite image.

For clarity, full level 15 on an abelian variety makes every geometric endomorphism rational. Galois acts through a finite group on the endomorphism lattice, trivially modulo 3 since a difference killing the full 3-torsion factors through $[3]$. The level-3 congruence kernel on a free integer lattice has no torsion, by the binomial expansion at 3. A nonsimple QM surface must be geometrically isogenous to the square of an elliptic curve with CM. Distinct elliptic types would force the division algebra into a commutative field, and an elliptic square without CM would give $B_6\simeq M_2(\mathbb Q)$. For a CM square the geometric endomorphism algebra acts on the rational Tate space with commutative centralizer, the quadratic algebra at $\ell$. Its rationality would make the entire image abelian, contradicting the specialization. The same argument gives non-CM simple fibres in any of the allowed local neighborhoods after imposing Hilbert irreducibility.

**Minimal marked Zarhin field and reduction.** The surface has potentially good reduction at every finite place. After semistable extension a nonzero torus would give a unital action of $B_6$ on its rational character space of dimension at most two, impossible by division. Inertia thus has finite image, trivial by the level congruence test at 3 or 5 prime to the residue characteristic. Good reduction follows by the Néron–Ogg–Shafarevich criterion. This argument applies at 2, 3 and 5 as well.

Form any of the R4 principal Zarhin constructions on $A^4\times(A^\vee)^4$ defined over $k$, with a symplectic 15-marking over $k$. If $K\subset k$ is its minimal marked field, every geometric endomorphism of that marked abelian variety is defined over $K$ by the same level argument. In particular a projector onto one $A$ is defined there. So is its intrinsic principal polarization, since the corresponding homomorphism on the product obtained by projection and dual projection becomes an endomorphism using the product's given principal polarization. Restrict back to the factor. Thus the polarized coarse invariant $t$ belongs to $K$. We have $K=k=\mathbb Q(t)$. There is no padding of the marked field. By (8), the positive orders of $t$ are multiples of 6, those of $t-1$ multiples of 4, and pole orders multiples of 6 in this same field. Hence R4 (51) vanishes.

### 1.6 Specialization and exact height ratio

We give details concerning uniformity at the exceptional primes. They are also useful for the sharpness assertion below. For fixed $u,T$, at every $p\in S$ choose a rational $p$-adic value of $f$ outside the finite critical values and the images of any finite lists of forbidden geometric points. At infinity choose a real value similarly. All values can be taken finite. Include the zeros of the section $[q]P$ if there are any, and the branch values of the moduli coordinate in the forbidden list. Over a finite extension of $\mathbb Q_p$ splitting the chosen fibre, every point of that fibre continues analytically over a sufficiently small ball by étaleness. The degrees sum to the full degree, so this controls **all** embeddings of the specialized field. Use the analogous neighborhoods at the archimedean place. Shrink these neighborhoods as follows before using Hilbert irreducibility.

* At a central local point the polarized fibre has good reduction by the preceding level argument. Forget to full level 3 or 5 invertible at $p$. The local fine moduli map then takes the central point to an integral point on the smooth moduli scheme. In an affine chart at its reduction, the coordinates remain integral and have the same residues on sufficiently close points. Pulling back the universal abelian scheme therefore supplies integral models throughout the neighborhood, equal to the good models by uniqueness. The point section can be treated in the same way on the universal abelian scheme. In particular $[q]P$ stays distinct from zero modulo some fixed power of the uniformizer, since it is nonzero at each central point. One may use a common higher finite extension for these comparisons. Congruence through depth $j$ downstairs implies congruence through depth at least $j$ there, and finite lengths multiply by the ramification index.
* The norm comparison for the Hodge line between an arbitrary fixed model metric on the curve and the invariant lattice of the good model stays bounded on these neighborhoods. Indeed compare local frames of the two lines over the generic curve, one pulled back from the integral moduli chart. Their ratio is a nonzero regular unit in a neighborhood of the central point, after choosing the frames there. Off $S$ use the spread-out Hodge line itself, enlarging $S$ before choosing $B'$ if needed. At infinity the metric is smooth on a complete curve. Thus $h_{\rm st}(A_z)$ along our sequence is a Weil height for $W|_{C_u}$ up to $O(1)$. This argument needs no general height asymptotic at a toroidal boundary.
* For any fixed $\alpha\in\mathcal O$, $h(\alpha P_z)$ is the height of $\alpha^*L|_{C_u}$ up to $O(1)$, by applying the height machine to $[2]^*L=4L$ on the **complete** variety $X$ and summing the geometric error series. In particular the height comparison is uniform in the fibre for fixed $\alpha$.

There are infinitely many such Hilbert values, of unbounded rational height. The height of $W|_{C_u}$ tends to infinity along a subsequence by positivity and Northcott. For any fixed line on a projective curve its height divided by a height of positive degree tends to the ratio of the degrees. For example, after clearing denominators, bound a degree-zero line above and below using an arbitrarily small positive multiple of the ample line. Applying (9) gives
\[
 \lim\frac{h(\alpha P_z)}{h_{\rm st}(A_z)}
 =\frac{(au^2L+bW)^2\,\alpha^*L}{(au^2L+bW)^2 W}
 =\frac b{au^2}\operatorname{Trd}(\alpha^*\alpha).                      \tag{11}
\]
This also proves nontorsion after omitting finitely many terms. Convergence on a basis and pair sums is convergence of the four-dimensional Gram matrices. The limit is positive definite. Hence convergence of the forms is relatively uniform on all nonzero vectors and we may take the minimum. In the split representation $\operatorname{Trd}(\alpha^*\alpha)\ge2|\operatorname{Nrd}\alpha|\ge2$ with equality at 1. This proves $c_*=2b/a$.

At every place outside $S$, an image size at most $T^2$ would imply $[q]P=0$ in the residue group since its order divides that size. This is excluded by the spread. All remaining places are ramified over the rationals, so $Z_0(n)=0$. At such places the local continuity argument gives an upper bound for every eligible depth, since that depth forces $[q]P=0$ modulo the corresponding power. The total weight there is at most $\sum_{p\in S}\log p$ per depth. This proves the assertion for $M(n)$ as well and completes the proof of §1.4.

**Witnesses.** At $u=1,T=4$ one may start with $q=\operatorname{lcm}(1,\ldots,16)=720720$. The constructed irreducible fibres give actual degree $3d_*$ examples with positive height and no eligible unramified place. At $u=2$ the degree becomes $24d_*$ and the limiting ratio falls by four. These are existence witnesses by Bertini and Hilbert irreducibility. They do not require computing a Hilbert value. A point multiplied as in §1.3 is excluded, with $D_{v,1}=1$ exactly at the $n=4$ eligibility boundary. At $u=0$ the multiplication map is no longer finite and (10) cannot be used.

### 1.7 Large determinant length at primes with pairwise distinct reductions

**PROVED-FULL [theorem | unchecked | class].** The examples of §1.4 can be chosen so that for each $4\le n\le T$ there are $n^2$ independent evaluations on $\mathcal O P$ with maximum height $O(nH/u^2)$ and
\[
 \frac1N\sum_{\substack{v\nmid\infty\\D_{v,1}>T^2\\
                 \text{all rows pairwise distinct mod }v}}
             w_v\ell_v
       = n\bar h+\tfrac12h_{\rm st}(A)+O_{u,T}(1).                       \tag{12}
\]
The bounded terms can depend on the fixed construction. The constant in the maximum height bound is independent of $u,T$. In fact one can impose (12) on **all** independent ordered row sets of size $n^2$ from any prescribed bounded ball in the order, simultaneously for the indicated levels. In particular $1/2$ in (2) cannot be replaced by a smaller universal coefficient even with the maximum height, $n=4$ fixed and an added bounded error independent of the fibre at fixed degree.

**Proof.** Use the fixed order metric $\|\alpha\|^2=\operatorname{Trd}(\alpha^*\alpha)/2$ of covolume $3/2$. By the ball argument of §1.3 choose, for each $n$, more than $2n^2$ elements in a translate of the ball of squared radius $n$ since its volume divided by the covolume is $\pi^2n^2/3>2n^2$. Their differences belong to the ball $\|\alpha\|^2\le4n$. Use that ball or a larger prescribed one. Include in $q$ all absolute reduced norms of nonzero differences between any two allowed rows. A coincidence at a prime outside $S$ would give $[q]P=0$ there by multiplying the difference by its quaternionic conjugate. Thus even these individual rows cannot collide. Formula (11) gives the claimed uniform height bound for the smaller balls, for example $16(b/a)nH/u^2$ sufficiently far along each sequence.

On $C_u$ each square determinant is a section of a line, the determinant of the evaluation targets times the inverse determinant of the direct image. A section is either identically zero or has only finitely many zeros. Include the latter zeros among the points to avoid when choosing the local regular fibres in §1.6. At every complex embedding the determinant norm of each nonzero section is then bounded above and below away from zero by compactness after shrinking the neighborhoods. At every exceptional prime its length is bounded. To justify the latter assertion for the line and the rows, take a local moduli chart as in §1.6, also remembering the finite list of row points. A symmetric theta representative can, after an extension, be remembered on the finite flat scheme of symmetric representatives (a torsor under the dual 2-torsion), using rigidification along zero. Equivalently for even $n$ use the universal Poincaré construction directly. Properness of the finite scheme gives integral lifts. Local trivializations near the reductions on this scheme give the normalized theta extension by uniqueness. The direct image commutes with base change since ample lines on the abelian fibres have vanishing higher cohomology. Thus the determinant is an integral section in local frames, nonzero at the central generic points, and its valuations are locally constant in a sufficiently small neighborhood. This also treats residue characteristic two. All these restrictions are finite at fixed $u,T$. The simple specializations have independent subsets by §1.3 applied to the chosen translates in the order metric. Subtract the bounded lengths over $S$ in (3). This gives (12).

For fixed $n=4$ the loss $n(\max h-\bar h)/H$ is at most $256(b/a)/u^2$ eventually. For any proposed smaller coefficient first take $u$ large enough and then let $H$ grow. Any additive error bounded in $H$ at this degree disappears upon division by $H$. With $\bar h$ no second limit is needed. The distinction between the two height costs matters. A single repeated row would make the whole section vanish and is excluded. For the small case $n=4$ more than 32 order elements suffice, even though only 16 evaluation rows are retained.

### 1.8 Exact support of all maximal evaluation minors

Put $q(\alpha)=\operatorname{Trd}(\alpha^*\alpha)/2$ from now on. In §§1.4–1.7 the integer used for torsion avoidance was also denoted by $q$. For the following short row bound take the standard compatible marking
\[
 i^2=-1,\ j^2=3,\ k'=ij=-ji,\quad
 e=(1,i,(1+i+j+k')/2,(-1+i+j-k')/2),\quad
 \mu=3i+j,\quad x^*=\mu^{-1}\bar x\mu.
\]
This is the maximal order on the displayed basis. For instance the multiplication table is integral and the absolute trace discriminant is 36, the discriminant of a maximal order. For $4\mid n$, $n\ge4$, take the finite set $\Omega_n=\{\alpha\in\mathcal O:q(\alpha)\le48n\}$. Let $R_n(P)$ be the rank of evaluation of $H^0(A,nL)$ on these rows $\alpha P$, retaining each row once. Repetitions of point values do not affect rank.

**PROVED-FULL [theorem | unchecked | class].** Over an algebraically closed field of any characteristic let $A$ be a principally polarized abelian surface with the displayed compatible maximal order action, $L$ a symmetric principal representative and $P$ any point. Write $D_1=\#\mathcal O P$, allowing infinity. If finite it is a square. For $n\ge4$ divisible by four, evaluation on $\Omega_n P$ has the same rank as on the entire orbit. This rank is $n^2$ for $D_1>n^2$, is $D_1$ for $D_1<n^2$, and is at most $n^2-6$ for $D_1=n^2$.

In particular at every good place of a nontorsion ground-field orbit the ideal of all maximal minors is nonunit exactly when $D_{v,1}\le n^2$. This holds whether or not the geometric reduction is simple, including at primes dividing $n$. The order action and polarization are taken on the good model. At $D_{v,1}=n^2$ the crude partition by equal point values alone would miss the rank obstruction on the full set of distinct points.

### 1.9 Isotropic orbit and complementary multiplication

**Square order.** Suppose $T=\mathcal O P$ is finite. Regard it as the reduced constant subgroup of the surface. For each prime $\ell$ invertible in the field, the Tate lattice $\Lambda$ is free of rank one as a left $\mathcal O_\ell$-module. At split primes use the two matrix units and the rank-two summand for either diagonal idempotent. At a ramified prime the rational module has dimension one over the local division algebra, and a full stable lattice is principal by the discrete valuation. Identify $\Lambda$ with $\mathcal O_\ell$. The preimage $\Lambda'$ of $T_\ell$ (here the primary subgroup of $T$) in $\Lambda\otimes\mathbb Q_\ell$ is a left superlattice $\mathcal O_\ell x$. At split primes this follows by taking a basis for the common row lattice. At ramified primes take an element of minimum valuation. We have $x^{-1}\in\mathcal O_\ell$. Set $a=-v_\ell\operatorname{Nrd}x\ge0$. Right multiplication has determinant $\operatorname{Nrd}(x)^2$, so $|T_\ell|=\ell^{2a}$ and $\ell^a x$ is integral by conjugating $x^{-1}$. Thus $\ell^a T_\ell=0$.

The alternating pairing of the principal polarization, with a Tate generator fixed, is a scalar multiple of $(y,z)\mapsto\operatorname{Trd}(\mu y\bar z)$ on the rational module. Indeed this form has the required adjoints for left multiplication. Any other such pairing is obtained by a commuting right multiplication. Alternation forces that right multiplier to equal its quaternionic conjugate, hence to be scalar. Right multiplication by $x$ is then a similitude of multiplier $\operatorname{Nrd}x$. It follows that $\ell^a$ times the pairing is integral on $\Lambda'$, exactly the isotropy of $T_\ell$ for the level-$\ell^a$ Weil pairing. For example with lifts $y,z\in\Lambda'$ its additive value is $\ell^a E(y,z)\bmod\mathbb Z_\ell$, since the Tate-lattice representatives are $\ell^a y,\ell^a z$.

In positive characteristic $p$ the étale rational Tate module has dimension at most two. When $p\mid6$ the division algebra cannot act on a nonzero such space, so the $p$-primary group of geometric points vanishes. Otherwise a finite $p$-primary left module for the split matrix order has the form $U\oplus U$ by the matrix units. If $|U|=p^a$ its size is $p^{2a}$ and its exponent divides $p^a$. Pairing on those geometric points is trivial since $\mu_{p^a}$ has only the identity point. Combining primary parts gives
\[
              |T|=s^2,\qquad T\subset A[s],\qquad e_s(T,T)=1.             \tag{13}
\]

**Evaluation at the critical power.** The line $sL$ descends to a principal line $M$ on $A'=A/T$ under the quotient $\psi$. Indeed the theta group over $T$ has trivial commutator by (13). Choose commuting lifts of cyclic generators and adjust their orders by roots of scalars, giving a linearization even in positive characteristic since $T$ is constant. Descent is along a finite étale torsor. The descended line is ample and $\chi(M)=s^2/|T|=1$. For general $\xi\in\widehat A'$ the evaluation map of $\psi^*(M\otimes\xi)$ on $T$ is an isomorphism. Its kernel is stable under $T$. If nonzero, commuting linear maps over an algebraically closed field give a simultaneous eigenvector, without any semisimplicity assumption. Twisting the linearization by its inverse character descends that vector to a section on $A'$ of $M\otimes\xi$ twisted by a character line, vanishing at zero. Each character line is torsion. There are only finitely many, and for a general $\xi$ the unique section up to scalar of every one of these principal translates avoids zero. This follows by varying the translate via the polarization isomorphism. The two dimensions are $s^2$, proving the assertion.

For $n<s$, multiply a putative nonzero vanishing section of $nL$ by a nonzero section of $\psi^*(M\otimes\xi)-nL$, an ample line. The product contradicts the isomorphism. For $n>s$, choose a section of $nL-\psi^*(M\otimes\xi)$ nonzero at every point of $T$ for general $\xi$. This is possible since $\psi^*$ is an isogeny on dual varieties and a general translate of any ample divisor misses a fixed finite set. Multiplication then gives full surjectivity. This proves the two strict inequalities on the entire orbit.

**The critical value $s=n$ with $4\mid n$.** The characteristic cannot be 2. The maximal order at 2 is ramified. A left superlattice of index $2^{2a}$ with $a\ge2$ contains $\frac12\Lambda$ by the division-algebra valuation, so $T$ contains $A[2]$. Thus $\psi=\psi_0[2]$. Every symmetric principal representative $M'$ of the descended polarization has $\psi^*M'\simeq nL$. In fact $\psi_0^*M'$ is algebraically equivalent to $(n/4)L$ by torsion-freeness of the Néron–Severi group and the action of $[2]^*$. The difference is symmetric of degree zero, hence 2-torsion and killed by pullback under $[2]$.

At least six of those symmetric representatives have a section vanishing at zero. Here is a direct surface argument. A principal theta divisor on a surface either gives the product polarization of two elliptic curves or is a smooth curve of genus two. Indeed by adjunction and the absence of rational curves every component has nonnegative even self-intersection. In the reducible case ampleness and square two force two elliptic translates meeting once, giving the product. An irreducible divisor of arithmetic genus two cannot have elliptic normalization since the image would be an elliptic translate. On a product, seven of the 16 translates of the two coordinate axes by 2-torsion contain zero. In the smooth case choose a symmetric translate. Inversion acts as minus one on its Jacobian since the inclusion induces a surjection of the Jacobian onto the surface and hence an isogeny. The quotient curve has genus zero by pullback on its Jacobian. Thus inversion has six fixed points on the theta curve by Riemann–Hurwitz. Translating these points to zero gives six distinct symmetric representatives, since a principal divisor has trivial translation stabilizer. Pullbacks of the vanishing sections give linearly independent vectors in the kernel. They have distinct characters because two descent data on the same line differ by a character of $T$, and equal descent data give isomorphic descended lines. This argument uses distinct eigencharacters even if the entire action is not semisimple.

### 1.10 Keeping only short rows, including on nonsimple reductions

**Representatives.** Let $I=\{\alpha:\alpha P=0\}$ for a finite orbit of size $s^2$. Its covolume for $q$ is $3s^2/2$. If the shortest squared length is $b$, the function $(1-2q(x)/b)_+$ sums to at most one over any translate of the lattice. In fact for $l$ points in the support the sum of their squared lengths is at least $(l-1)b/2$ by summing pairwise squared distances. Integrating gives $\pi^2 b^2/24\le3s^2/2$. For a shortest nonzero $\alpha\in I$,
\[
              |\operatorname{Nrd}\alpha|\le q(\alpha)\le6s/\pi<2s.
\]
Since $\mathcal O\alpha\subset I$, the square of this nonzero integer is divisible by $s^2$, so it is $s$ in absolute value and $I=\mathcal O\alpha$. The basis $e_i\alpha$ has $q(e_i\alpha)\le\operatorname{Trd}(e_i^*e_i)q(\alpha)$ by the operator norm bound. These four traces are $2,4,3,3$, respectively. Round the coefficients of a representative in this real basis independently to neighboring integers with the correct means. The expected squared error is at most $\sum_i q(e_i\alpha)/4<6s$. Hence every class has a representative with $q\le6s$. This covers the whole orbit when $s\le4n$.

**Large orbits.** Suppose $D_1>16n^2$, including the infinite case. Choose a set $\Gamma$ of more than $2n^2$ elements of the order in a translate of the ball of squared radius $n$ as in §1.7, then subtract one element from all of them. All have $q\le4n$ and their images on $P$ are distinct. Indeed a nonzero difference $\xi$ killing $P$ would force $D_1\le|\operatorname{Nrd}\xi|^2\le16n^2$ using the bound on differences in the original translate. Put $\beta=e_2=(1+i+j+k')/2$ with the basis indexed from zero. Then $\beta^*=\beta$ and $\beta^2=\beta+1$. Put
\[
             G=\Gamma P\ \cup\ \beta\Gamma P .
\]
All differences of $G$ occur among $\Omega_nP$, since $q(\beta\gamma)\le3q(\gamma)\le12n$.

Suppose a divisor $D'\in|nL|$ contains $G-G$. As in §1.3 there is a common irreducible curve $C$ in $D'+g$ for all $g\in G$. If $C$ is not an elliptic translate, the difference map on $C\times C$ has two-dimensional image. Otherwise its image of dimension one would be a translate of $C$ stabilized by infinitely many differences. The component coincidences in $x-D'$ and $y-D'$ impose a finite union of cosets of proper stabilizers on $x-y$. Thus for a nonelliptic $C$ two such divisors again intersect properly and contain $G$, an impossibility.

Let $C$ be a translate of an elliptic subgroup $E$, and $d=L\cdot E$. Then $C-G\subset D'$ gives $G$ in at most $n/d$ cosets of $E$. In fact if there are $b$ translates, the divisor remaining after removing them is effective, hence nef by translation, so $(nL-bE)^2\ge0$. Now $\beta$ cannot stabilize $E$. Its restriction would be an elliptic endomorphism satisfying $x^2-x-1=0$, impossible since the rational endomorphism algebra is $\mathbb Q$, imaginary quadratic or definite quaternionic. Thus each pair of coset conditions on $g,\beta g$ permits at most $E\cdot\beta^*E$ choices of $g$, counting even the scheme length. Set $c=2\beta-1$, so $c^*c=5$ in Rosati notation. On restricting to $E$ and projecting to $A/E$, the $c$ map is twice the $\beta$ map. This gives $4E\cdot\beta^*E=E\cdot c^*E$ by degrees, including inseparable degrees. Also $L\cdot c^*E=5d$ by the projection formula, since $c^*L\equiv5L$ and $\deg c=25$. The Hodge index theorem applied to $E+c^*E/5$ gives $E\cdot c^*E\le5d^2$. Consequently
\[
                     |\Gamma P|\le(n/d)^2(5d^2/4)<2n^2,
\]
a contradiction. This finishes the proof of §1.8. In this proof superscripts on divisors denote pullback. Those on elements in products of quaternions denote Rosati.

**Sharp boundary plug-in.** Over $\mathbb C$ a QM period lattice is locally free of rank one over the order at every prime. Choose $P$ generating $A[2]$ over $\mathcal O/2$ and a simple fibre. For $n=4$, $D_1=16$ and the rank is exactly 10. Indeed $\psi=[2]$ and the 16 descended lines are the symmetric principal representatives, exactly six vanishing at zero on an indecomposable surface. Distinct characters decompose all 16 dimensions in characteristic zero. $P=0$ gives rank 1 and a generator of $A[3]$ gives $D_1=81$ and rank 16. The equality rule would fail for arbitrary powers, for instance at $n=1$ with $P=0$ and a theta representative avoiding zero. Without the order hypothesis the upper-side assertion fails for arbitrarily large finite subgroups of an elliptic factor of a product, using a divisor containing that factor.

**Consequence for §1.7 [implication | unchecked | class].** In the construction take the avoidance integer to include the norms of differences in all the sets $\Omega_n$. For every fixed allowed $n$, all maximal minors together generate the unit ideal outside $S$ in local integral frames. At $S$ any one generically nonzero minor has bounded length by the local choices. Each such minor individually still pays (12). Thus neither replacing a single minor by the common divisor nor selecting a fixed minor and counting its prime divisors makes (12) a lower bound for collision mass.

### 1.11 The common divisor and the whole depth filtration

Here is a converse to the local side of (6). It pays for the **ideal** of the minors, even when the determinant supplying the smallest valuation changes at every prime. For $4\mid n$ take
\[
 \Omega_n^+=\{\alpha:q(\alpha)\le1600n\},\quad N=n^2,\quad
 \lambda_v(n)=v(\text{ideal of all }N\text{-row minors on }\Omega_n^+P).
\]
The sections are an integral local basis of the direct image. Each evaluation target has a local integral frame. Equivalently $\lambda_v(n)$ is the sum of the elementary divisor exponents of the map. It equals the length of the **torsion** of the cokernel. Once there are more than $N$ rows, the cokernel itself has positive rank. The same estimates apply on any larger row set consisting of orbit points, using a sum of minors for infinite sets in the sense of the ideal they generate.

**PROVED-FULL [theorem | unchecked | class].** At any good place above $p\ge5$, including ramification, assume the marked action of §1.8 and a nontorsion ground-field point. Write $s_j=\sqrt{D_{v,j}}$. Each $s_j$ is an integer. For every positive $n$ divisible by four,
\[
 \boxed{\quad
 \sum_{j\ge1}\left[\frac{2\sqrt2\,n}{3s_j}-1\right]_+
 \le \frac{\lambda_v(n)}{n^2}
 \le 2n\sum_{j:\ s_j\le2n}\frac1{s_j} .\quad}                              \tag{14}
\]
The upper bound holds even for the **largest** elementary divisor exponent. Also $\lambda_v(n)=0$ exactly when $s_1>n$. For any set $V$ of such unramified places define $Z_0(n,V)=\sum_{v\in V,\ s_1\le n/4}w_v a_1/s_1$, where $a_1$ counts the first plateau at that place. Then
\[
 \boxed{\qquad \tfrac23 Z_0(n,V)\ \le\
 \frac1{n^3}\sum_{v\in V} w_v\lambda_v(n)
 \ \le\ \tfrac52 Z_0(4n,V).\qquad}                                      \tag{15}
\]
A finite set of rows of order norm squared at most $1600n$ suffices in both directions. The proof does not require the closed Smith-depth formula.

**Plateaus.** Suppress $v$ and let $R$ be its complete valuation ring with uniformizer $\pi$ and residue field $\kappa$. The kernel $I_j$ of reduction of the orbit through depth $j$ is a finite-index left ideal. Its index is a square. To see this directly localize the order at every rational prime, using a common row lattice at split primes and a power of the radical at ramified primes as in §1.9. A local principal left ideal has square index by the reduced norm. Thus §1.10 gives $I_j=\mathcal O\alpha_j$ with $q(\alpha_j)<2s_j$. The nondecreasing sizes tend to infinity, since bounded indices in this nested sequence would leave a nonzero integer killing $P$ in the field.

Use $s$ for a plateau size in square-root units, $a$ for the last index of this plateau and $\alpha$ for its generator. Then $Q=\alpha P$ has exact depth $a$ since the next ideal is strictly smaller. Its leading tangent vector $u\ne0$ in $\operatorname{Lie}(A_\kappa)$ identifies with a column in $\kappa^2$. The action is the standard $M_2(\mathbb F_p)$ action in a suitable basis. Indeed the two idempotents have rank one and the matrix units identify their images. In particular
\[
 U=\mathbb F_p u_1+\mathbb F_p u_2\subset\kappa,\quad b=|U|\in\{p,p^2\},
 \qquad \{\delta u:\delta\in\mathcal O\}=U^2,\qquad s_{\rm next}=sb .
 \tag{16}
\]
Here the next plateau begins at $a+1$. The quotient of the two kernels is exactly the indicated additive image, by the first infinitesimal layer at the identity. This is valid for ramified base rings as well.

**Short choices in a tangent layer.** A nonzero polynomial $g$ in two variables over $\kappa$ of total degree $m$ has a point in $U^2$ of multiplicity at most $m/b$, where multiplicity zero means the value is nonzero. Indeed at each first coordinate remove the whole corresponding vertical factor with its multiplicity. At the $b$ points on that vertical line these removed powers contribute $b$ times the multiplicity, and the remaining univariate restriction contributes at most its degree. Removing all such vertical powers at once gives a total at most $bm$. Representatives $\delta$ for any choice have $q(\delta)\le6b$ by §1.10 applied to the left ideal annihilating $u$.

When $m<b$ we need less. One can obtain $g(\delta u)\ne0$ with $q(\delta)\le64m$. For $m=0$ take zero and for $b\le4m$ use the preceding representatives. Otherwise take the anchored translate in §1.10 with $m$ in place of $n$, giving more than $m^2$ distinct images since differences have norm at most $4m<b$. Call their set $G_0$ and use $G=\bigcup_{i=0}^3 e_iG_0$. It contains $G_0$, and all differences are images of elements with $q\le64m$. If $g$ vanishes on all differences, the translates of its zero curve by $G$ have more than $m^2$ common points. The component argument by Bézout from §1.10 applies in the affine plane, giving a common curve $C$. Unless $C$ is a coset of a one-dimensional algebraic subgroup, its difference image is dense in the plane and two translates of the reflected zero curve through $C$ can be chosen without a common component, again impossible. Work over the algebraic closure and give the connected subgroup $H$ its reduced structure. A curve with a one-dimensional translation stabilizer is a coset, since the orbit of any of its points already has the full dimension.

If $h$ is the degree of $H$, then $G$ lies in at most $m/h$ cosets. The tangent line at zero is moved by some $e_i$ since these matrices span the full matrix algebra over $\overline\kappa$. Each $e_i$ is invertible, of norm $\pm1$. Thus $H$ and $e_i^{-1}H$ are distinct, and two coset conditions on $x,e_ix$ permit at most $h^2$ points by Bézout. This bounds $|G_0|$ by $m^2$, a contradiction. In particular no classification of additive curves as straight lines is being assumed in positive characteristic.

**A bound for the first multiplicity.** Take any primitive integral section of $nL$, whose reduction is nonzero by good base change. If $s=s_1>n$, §1.8 gives a unit value. Otherwise let $T=\mathcal O\bar P$ and $\psi:A_\kappa\to A_\kappa/T$ be as in §1.9, after extension of the residue field. Push the reduced section's divisor forward under this étale isogeny. Its class is numerically $nsM$ for the descended principal class $M$, since $\psi^*M\equiv sL$ and $\deg\psi=s^2$. Its multiplicity at zero is the sum of the multiplicities at $T$. An effective divisor of numerical class $rM$ on a principally polarized surface has multiplicity at most $2r$ anywhere. For irreducible theta intersect with a smooth theta translate through the point avoiding common components. For a product, remove the two coordinate fibres through the point with coefficients $i,j$ and intersect the rest with either fibre. The multiplicity is at most $i+j+\min(r-i,r-j)\le2r$. Thus some point of $T$ has order at most $2n/s$. It has a lift $x=\gamma P$ with $q(\gamma)\le6s$.

**Induction on residue layers.** Trivialize the line near that residue point. Use integral formal coordinates of the group at the identity, based at the current lift $x$ by translation. Write $f$ for the local section in this chart. At the end $a$ of the current plateau expand on the ball of depth $a$ and normalize
\[
                 f(\pi^a z)=\pi^k G(z),\qquad
                  0\ne g=G\bmod\pi,\quad m=\deg g .
\]
Here $G$ is a restricted integral series, since the original coefficients are integral and $a\ge1$. Initially $k\le a\lfloor2n/s\rfloor$ by the first unit coefficient of the reduction, and $m\le\lfloor2n/s\rfloor$ since a term of degree $r$ acquires valuation at least $ar$.

If $m<b$, use the short nonvanishing choice above. The point $x+\delta Q$ has value of valuation exactly $k$. If $m\ge b$, take the choice of multiplicity $l\le m/b$ with $q(\delta)\le6b$ and move the centre to $x'=x+\delta Q$. Stop if $l=0$. Otherwise pass to the end $a'$ of the next plateau. On the scaled ball the change between the centres reduces to translation by $\delta u$, since all terms of degree at least two in the formal group law gain a factor of $\pi$. Thus the normalized translated series has a unit coefficient of degree $l$. Replacing its variable by $\pi^{a'-a}z$ gives
\[
             k'\le k+(a'-a)l,\qquad m'\le l\le 2n/(sb).
\]
The degree bound follows since higher-degree coefficients now have strictly larger valuation than the displayed possible minimum. The reduction uses ordinary power series coefficients, so there are no factorial denominators. The process terminates by strict degree decrease at the positive steps. Accumulating the costs gives $k_{\rm final}\le2n\sum_{j:s_j\le2n}1/s_j$.

All points used have the required size bound. Namely $q(\delta\alpha)\le2q(\delta)q(\alpha)$, so a full step costs at most $24sb$ in squared length, with $sb\le2n$. The geometric ratios of successive plateau sizes are at least 5. A final short step costs at most $256ms\le512n$. Including the lift, the total length is at most
\[
          \sqrt n\left(\sqrt6+\frac{\sqrt{48}}{1-1/\sqrt5}+\sqrt{512}\right)
                      <40\sqrt n .
\]
Every primitive section therefore has a value with the stated valuation upper bound in the row set. Apply this to the primitive basis vector for the largest elementary divisor. The lower bound of (14) is the local Taylor argument of §1.3 applied to every square minor. This proves (14).

For (15), on the initial eligible layers each bracket in (14) is at least $(2\sqrt2/3-1/4)n/s_j>(2/3)n/s_j$. For the upper bound ignore $s_1>n$ by §1.8. At an unramified place, once a kernel generator has exact positive depth $a$, its $[p]$-multiple has depth exactly $a+1$. For instance the integral differential logarithm has degree-$r$ terms with denominators dividing $r$ by radial integration, and preserves depth on $pR$ since $r-1-v_p(r)>0$ for $r\ge2$. It linearizes $[p]$. Thus the next plateau has length one, and likewise every later plateau. By (16) the reciprocal sum is at most $(a_1+1/(p-1))/s_1\le5a_1/(4s_1)$. This proves (15). At a ramified place (14) remains available with the actual lengths.

### 1.12 Critical elementary divisors and the extra theta contact at four

**PROVED-FULL [theorem | unchecked | class].** Under the local hypotheses of (14), let $s_1=n$ and let $a$ be the last depth with this image size. At least six elementary divisor exponents are at least $a$ and all are at most $2a$. For $n=4$ one has the exact formula
\[
 \lambda_v(4)=
 \begin{cases}
    6a,&\text{geometrically indecomposable principally polarized reduction},\\
    6a+\min(2a,c_v),&\text{product reduction}.
 \end{cases}                                                               \tag{17}
\]
Here $c_v$ is the valuation at zero of a primitive section of the unique symmetric theta line whose reduced divisor crosses at zero. At an identically zero value use infinity. The formula uses integral lengths and does not assume the base is unramified. The same result holds for the smaller set $\Omega_n$.

**The six elementary divisors.** Modulo $\pi^a$ the whole orbit has the same group of values as in the residue field, hence exactly $n^2$ classes and 16 elements fixed by negation, by §1.9. Evaluation factors through one representative per class, with the target the direct sum of the fibres at these points. The normalized symmetry of $nL$ acts by $+1$ at every 2-torsion point since $n$ is even. The trace on sections is 4 by the fixed point formula in characteristic zero, namely $16/\det(1-(-1)\mid\operatorname{Lie} A)=16/4$ with no higher cohomology. One can apply the holomorphic Lefschetz formula after descending the generic polarized data to a finitely generated characteristic-zero field and embedding it in $\mathbb C$. As 2 is invertible the integral source and target split into signs. Their respective odd ranks are $n^2/2-2$ and $n^2/2-8$. Over the length-$a$ quotient ring the odd image needs at most the latter number of generators. The even image needs at most the even source rank. Thus at most $n^2-6$ elementary divisors have exponent less than $a$. For the upper bound the next square-root size in (16) is at least $5n$, so (14) gives $2a$ for $\Omega_n^+$.

**Quadratic jets suffice already on $\Omega_n$.** Keep the notation for the first plateau in §1.11. Take a representative $\gamma P$ with $q(\gamma)\le6n$ of each of the $n^2$ classes. The vectors $e_i u$ span the residue tangent plane over $\kappa$, so choose two independent ones. For the corresponding order elements $x=e_i\alpha,y=e_j\alpha$ one has $q(x),q(y)<8n$. In addition to $\gamma$ take $\gamma\pm x,\gamma\pm y$ and one of $\gamma\pm x\pm y$ of least norm. All have $q\le48n$ by the triangle inequality for the single steps and averaging the four squared norms for the last. In coordinates divided by $\pi^a$ about the representative these give zero, two independent vectors with both signs and a signed sum modulo $\pi$. This set is unisolvent for polynomials of degree at most two, by recovering successively the constant, pure linear and quadratic terms, then the mixed term. It remains unisolvent after translating the centre within the same depth-$a$ ball.

Take all Taylor coefficient rows up to degree two at the chosen centres, weighting degree $j$ by $\pi^{aj}$. Their span $J$ in the integral dual of the section lattice contains $\pi^{2a}$ times this dual. Indeed the unweighted jets are injective on sections modulo $\pi$ by the multiplicity bound $2n/s=2$ in §1.11, so span the dual integrally. Evaluation lies in $J$ by Taylor expansion, and modulo $\pi^{3a}$ the selected evaluation rows span the whole of $J$ by the unisolvent matrices. The error is in $\pi J$, so Nakayama gives exact equality. This proves the upper bound on the smaller set and permits changing centres as indicated.

At $n=4$ the group is exactly $A[2]$. Its points lift uniquely to 2-torsion sections, which are in the same depth-$a$ classes since 2 is invertible and these classes are killed by 2. Use them as centres. After an unramified extension if necessary, the translations by $A[2]$ split the calculation into its 16 characters. Indeed $[2]^*L=4L$ and the pushforward of the structure sheaf under $[2]$ is the sum of the character lines of order dividing two, using the projectors with denominator 16. On descent one obtains the 16 symmetric principal representatives. The zero jets and derivatives at the 16 points split the same way: use the étale coordinates pulled back from zero by $[2]$ and translate the frames. Applying the character matrix to each list of coefficients is an invertible integral operation. Equivalently one may restrict the direct-sum decomposition of the pushforward to the second infinitesimal neighborhood of zero, filtering by powers of its ideal and weighting those powers by $\pi^a$ per degree. Changes of parameter or unit frame preserve the weighted row span.

Each nonvanishing reduced theta value contributes zero length. Each of the six odd representatives has exactly zero value at the origin and a unit first derivative in some direction, hence contributes $a$. To detail parity, a symmetric representative carries the involution normalized to be the identity at zero. Its one-dimensional space of sections has sign $\pm1$, preserved in reduction. A simple zero at the origin has sign $-1$ by its nonzero linear term. At a crossing the sign is $+1$ by its quadratic leading term. In coordinates and frame symmetrized by averaging with inversion, a section of positive sign has no linear term. In the product case there is one such crossing, with a unit quadratic coefficient. The contribution is then exactly $\min(c_v,2a)$. The counts of simple zeros and of crossings are those proved in §1.9. This proves (17).

**Concrete local and algebraic examples for §§1.11–1.12.** Let $E:y^2=x^3-x$ with CM unit $\iota^2=-1$, acting by $(x,y)\mapsto(-x,\iota y)$, and endow $A=E^2$ with the product polarization. Use
\[
 S=\begin{pmatrix}0&1+\iota\\1-\iota&0\end{pmatrix},\quad
 K=\begin{pmatrix}1&-1+\iota\\-1-\iota&-1\end{pmatrix},\quad
 i=-(SK+S)/2,\quad j=S-i,\quad k'=K .
\]
Then $S^2=2$, $K^2=3$, $SK=-KS$ and $ij=K$. The four order matrices are integral over $\mathbb Z[\iota]$ and conjugate transpose induces the required star. Their first columns form a $\mathbb Z$-basis of $\mathbb Z[\iota]^2$. Over a number field embedded in $\mathbb Q_5$ choose $\iota\equiv2\bmod5$ and set, for $a\ge1$,
\[
 U=(5^{-2a},5^{-3a}\sqrt{1-5^{4a}}),\quad X=(1,0)+U,\quad P=(X,0_E)
\]
with the square root congruent to 1. The formal parameter of $U$ has exact depth $a$, so $U$ is nontorsion by the logarithm. The two reductions of $X,\iota X$ generate $E[2]$, giving $D_1=16$ and first plateau $a$, by the first columns and the unit 2. Here $c_v=\infty$ so $\lambda_v(4)=8a$. The $4\times4$ product grid from $0_E,X,\iota X,(1+\iota)X$ is checked below using the $4O_E$ basis $1,x,y,x^2$. Multiplying the point by 2 gives first image 1 and enters the $Z_0(4)$ test. A generator of the full 3-torsion lifted and perturbed by a sufficiently small nontorsion point instead gives first image 81 and zero length at 4. These are local rank and length examples, without a simplicity assumption.

For a simple example take a simple characteristic-zero marked fibre with algebraic coordinates as in §1.5 and use a prime outside the finitely many exceptions to good reduction, split order and smoothness of the theta curve. Over a finite unramified local extension choose a generator $T$ of $A[2]$ over $\mathcal O/2$ and perturb its lift by a point of depth $a>v(p)/(p-1)$. This has critical image and $\lambda_v(4)=6a$. One may choose perturbations with algebraic coordinates over the original number field, by an étale chart at zero and lifting sufficiently small algebraic parameters on the local branch. The depth hypothesis guarantees nontorsion. In the product example at $a=1$ the length is 8 although no collisions between the 16 **distinct** classes occur at depth one. Counting only identical point values there gives zero.

### 1.13 Signed dilations, with the good places chosen after the point

This section tests the first hunch in R4 §3. The freedom to subtract a multiple is important. A large negative common contribution as in R4 (242) could conceal a large positive dilation difference. We will make the **absolute** normalized error tend to zero on a local set that already includes all primes through a growing exponential cutoff.

Use the usual discriminant-normalized local functions $\lambda_v$ for the origin with logarithms normalized over $\mathbb Q$, so that $\sum_v b_v\lambda_v=\widehat h$ with $b_v=[k_v:\mathbb Q_v]/[k:\mathbb Q]$ at a finite place and real or complex multiplicity divided by the degree at infinity. At good places the function is the depth of intersection with zero in absolute log units. For a finitely supported real sequence $(c_j)_{j\ge1}$ call the following the divisibility condition:
\[
       L_d=\sum_{d\mid j}c_j\ge0\quad(d\ge1),\qquad c\ne0,\qquad
       C(c)=\sum_j c_j j^2 .
 \tag{18}
\]
It includes $c_{ab}=1,c_b=-1$ for $a>1$ and every positive combination of the usual off-diagonal pair tests. There is no restriction on how many multipliers are used or on their dependence on the point.

**PROVED-FULL [counterexample | unchecked | class].** There are quartic fields $k$, semistable non-CM elliptic curves $E/k$ with only split multiplicative bad reduction and $j(E)=1/A\in\mathbb Q$, and nontorsion $P\in E(k)$ with $H=\log A\to\infty$ and $\widehat h(P)\asymp H$, having the following properties. Put $\epsilon_0=1/10000$. For any finite set $S$ of good places, chosen after seeing the curve and the point, let $F_S(j)$ sum $b_v\lambda_v([j]P)$ over all bad and infinite places and $S$. Uniformly in $S$ and (18),
\[
 \boxed{\quad
 \frac{\sum_j c_j F_S(j)}{C(c)}
   \le o(1)+O\left(\sum_{\substack{v\in S\\\log p_v>H^{\epsilon_0}}}
                              \frac{\log Nv}{4}\right).\quad}             \tag{19}
\]
Here $p_v$ is the rational prime. The angular phases have a common order tending to infinity, the largest pole mass is $o(H)$, the order-square test of (A5) is $o(H)$, and the infinite $j$ mass is zero. All absolute conjugates of the pointed variety give $P$ or $-P$ after any geometric group identification. In particular all adaptive choices from the indicated small primes fail even to force a positive constant by these lower estimates. Using arbitrary good primes of total normalized log norm $o(H)$ still fails to force a fixed positive fraction of $H$. The examples have large global heights. There is no refutation of the height conjecture here.

**Why the signed bound has the exact cost.** At a good place each positive depth condition on $[j]P$ is an indicator of divisibility by the order of $P$ in a finite group. The good function is a positive sum of these indicators. Thus (18) permits uncharged good places to be omitted. It is the dual cone if the only information used about them is a nonnegative sum of arbitrary divisibility indicators. Also $C(c)=\sum_d J_2(d)L_d>0$ by inversion, where $J_2(d)=d^2\prod_{\ell\mid d}(1-\ell^{-2})\ge d^2/\zeta(2)$. For any function $F$ with $|F(j)|\le\eta j^2$ one gets
\[
 \left|\sum_j c_j F(j)\right|
   =\left|\sum_d L_d\sum_{e\mid d}\mu(d/e)F(e)\right|
   \le\zeta(2)^2\eta C(c).                                                 \tag{20}
\]
The same upper estimate applies upon omitting an arbitrary subset of the good places of $F$, by positivity of their signed contribution. The full Bernoulli matrix remains positive semidefinite on every progression by its cosine series, simultaneously with these tests. Any additional lower estimate dominated by the same raw sum and using the same denominator is covered. This last qualification matters for kernels in which the diagonal charge changes.

### 1.14 Midpoints and a small trigonometric correction

Let $m$ tend to infinity through integers, and put
\[
 M=2^{10m},\quad N=2^{9m},\quad r=2M,\quad L=M/N,\quad K=2^{3m},\qquad
 H_*=4MN M^{1/50}.
\]
Use $B_2(x)=\{x\}^2-\{x\}+1/6$. We construct phases $t_i=k_i/r$, $0<k_i<M$ odd, with weights $w_i\in[1/(2N),1/N]$ of sum one and
\[
            H_*\sup_{a\ge1}a^{-2}
              \left|\sum_i w_i B_2(a t_i)\right|=o(1).                  \tag{21}
\]
Before reflection into the first half, the quadrature of any Lipschitz function has error at most twice its Lipschitz constant divided by $N$.

Use the $M$ midpoints $(2i+1)/(2M)$ on the unit interval. Split the ordered list at every rational of denominator at most $K$, between the two neighboring midpoints. These cuts are separated by at least $1/K^2$ before rounding, so the resulting runs have at least $L$ points for large $m$. Partition each run into consecutive blocks of sizes $l$ between $L$ and $2L$, possible by adding any remainder to the last full block. In each independently take a uniform midpoint and its reflection about the block centre, allowing a repeated point. Assign each weight $l/(2M)$. The first moment of every block is exact and each block lies in an interval of length at most $2/N$, proving the Lipschitz assertion. Fold phases only for reflection-invariant functions.

For $B_2(at)$ the expectation is the full midpoint mean, of absolute value at most $\gcd(a,M)^2/(6M^2)$ by the Bernoulli distribution relation. Within a block not straddling a kink, the pair average varies by $O(a^2/N^2)$ by exact cancellation of the linear term. There are no straddling blocks if $a\le K$. Otherwise at most $a$ blocks have the weaker bound $O(a/N)$ by Lipschitz continuity. The sum of the squared weighted ranges is at most
\[
                    O(a^4/N^5+\mathbf1_{a>K}a^3/N^4).
\]
Hoeffding and a union bound up to $2M$ give a realization where the error is bounded by a constant times the square root of this expression times $\sqrt{\log M}$ for all these multipliers. Multiplication by $H_*/a^2$ leaves
\[
 O\!\left(H_*/M^2+ H_*\sqrt{\log M}\,(N^{-5/2}+N^{-2}K^{-1/2})\right)=o(1).
\]
The three powers of $M$ before logarithms are $-0.08,-0.33,-0.03$. For $a>2M$ use the bound $1/6$. This proves (21).

Let
\[
              Y=M^{13/1000},\quad X=\exp(M^{1/2000}),\quad
              B=\lfloor M^{3/100}\rfloor,\quad J=\lfloor M^{1/250}\rfloor .
\]
The symbol $X$ here is a prime cutoff. For any prescribed real $R(a)$ with $|R(a)|\ll Y+\log(2a)$, define
\[
      d_j=-4\pi^2\sum_{l\le B/j}\frac{\mu(l)}{l^2}R(jl),\qquad
      g(t)=\sum_{1\le j\le B} d_j\cos(2\pi j t).
\]
By the absolutely convergent Fourier series,
\[
  \tfrac12\int_0^1g(t) B_2(at)\,dt
       =\frac1{4\pi^2}\sum_{l\le B/a}\frac{d_{al}}{l^2}
       =-\mathbf1_{a\le B}R(a).
\]
Möbius inversion is over the multiples of $a$. We have $\|g\|_\infty\ll BY$ and $\operatorname{Lip}(g)\ll B^2Y$. Use the preceding block estimate for $g B_2(a\,\cdot)$, whose Lipschitz constant is $O((B^2+aB)Y)$. It follows that for $h_i=w_i(H_*+g(t_i))$,
\[
           \sup_{a\ge1}\frac1{a^2}
             \left|\tfrac12\sum_i h_i B_2(at_i)+R(a)\right|=o(1).         \tag{22}
\]
The omitted tail costs $O((Y+\log(2B))/B^2)$. The positivity of every $h_i$ has a margin of order $H_*/N$. In particular (22) holds if each $h_i$ changes by at most $rM^{-6}$. This small margin for rounding the actual logs is absolute.

### 1.15 Realization of the pole weights

We describe the elementary sieving estimate twice used below. Let an integer vary on an interval of length $W$ in a progression of invertible step at the primes in $(Y,X]$ (here $W$ counts terms). Specify forbidden residue sets modulo $p^e$, $e\le3$, of density $\rho_p\le 4/5$. Write $\sigma=\sum \rho_p$. Truncate inclusion-exclusion after $t$ and $t+1$ terms, using the two Bonferroni bounds. The probability of avoiding all forbidden sets differs from $\prod (1-\rho_p)$ by at most
\[
             2(e_{\rm nat}\sigma/t)^t + O(X^{4(t+2)}/W)                 \tag{23}
\]
when $t\ge 2e_{\rm nat}\sigma$, with $e_{\rm nat}=\exp(1)$. Indeed the symmetric sums are at most $\sigma^j/j!$ and the number of selected residue classes over each subset is at most the product of the $p^e$. The product of the allowed densities is at least $\exp(-5\sigma)$. One or two prescribed local events at the sieving primes are treated by removing those primes and using their joint residue classes, at a cost of at most $X^6$ on the interval error. An extra congruence at a prime outside the sieve can instead be imposed first, with the corresponding loss in interval length. These estimates hold regardless of where the interval starts.

Take $b=1727=11\cdot157$ and $B_0=\prod_{p\le Y}p^{1+v_p(b)}$. We realize each weight of (22) by $r\log Q_i$ to within $rM^{-6}$, using pairwise coprime $Q_i=x_i^2+1$ with $B_0\mid x_i$. The rational integer and auxiliary discriminant are
\[
                A=\prod_i Q_i^r,\qquad \Delta_0=1-1728A,\qquad H=\log A .
\]
Require all primes of $A$ to exceed $X$ and none in $(Y,X]$ to divide $\Delta_0$. The choices are made in succession. The $x_i$ interval has $\exp(\gg M^{1/50})$ admissible progression terms since $h_i/r$ is between $(1+o(1))M^{1/50}$ and $(2+o(1))M^{1/50}$, and $\log B_0=O(Y)=o(M^{1/50})$. First sieve out $p\mid Q_i$ and at the last choice also $p\mid\Delta_0$. For each $p$ there are at most $2+2\gcd(r,p-1)$ forbidden residues. If $\gcd(r,p-1)>(p-1)/3$, then $p-1$ is a power of two and each nonzero $r$-th power is $\pm1$. The product forming $A$ is then $\pm1$ modulo $p$, unable to give $\Delta_0=0$ as $p>Y>1729$ eventually. Otherwise the density is below $4/5$ for large $Y$. Moreover
\[
        \sum_{p\le X}\frac{\gcd(r,p-1)}p
          \le \sum_{d\mid r}\varphi(d)\frac{1+\log X}{d}
          \le \tau(r)(1+\log X) ,
\]
by summing the harmonic progression at $1\bmod d$ starting at $1+d$. Use (23) with $t=\lceil M^{3/1000}\rceil$. Here $\sigma\ll(\log M)(1+\log X)=o(t)$ and $t\log X=o(M^{1/50})$. To avoid earlier prime divisors $p>X$ costs at most $O(H_*/X+H_*/W)$ before conditioning. For this last comparison one should **condition on each extra residue first** when $p\le\sqrt W$: (23) then gives relative probability at most $2/p$ per residue, since its error is $o(\exp(-5\sigma))$ even on the shorter progression. For $p>\sqrt W$ the unconditional cost $O(H_*/\sqrt W)$ already suffices. This proves existence of the asserted coprimalities. No primality of $Q_i$ or squarefreeness is used.

Every prime dividing a $Q_i$ is $1\bmod4$, and $v_p(\Delta_0)=v_p(b)$ for $p\le Y$. We have $H\sim H_*$ by §1.14. The largest pole weight is at most $\max r\log Q_i=O(H/N)$ and every pole order is at least $r$. Thus the order-square sum is at most $H/r^2=o(1)$ before any further extension, and the same upper bound holds for the normalized sum using integral orders after extension.

### 1.16 Point, curve, and the choice of the correction function

Let $s^2=\Delta_0$ and take the model
\[
 E:\quad y^2+xy=x^3+(s-1)/864,\qquad
 x'=x+1/12=sw,\quad y'=y+x/2,\qquad
 (y')^2=(x')^3-x'/48+s/864 .                                             \tag{24}
\]
Here $w$ will be rational and $k=\mathbb Q(s,y')$. The invariants are $c_4=1,c_6=-s,\Delta=A$. Away from 2 and 3 it has good reduction outside $A$ and split multiplicative reduction at every pole, since $s$ reduces to either 1 or $-1$ there and both are squares. At $p=2,3$ the two roots of $\Delta_0$ are rational locally. On the branch with $v_p(s-1)=v_p(864)$ the equation is integral with unit discriminant. On the opposite branch $(x',y')\mapsto(-x',\sqrt{-1}\,y')$ gives the good model after adjoining $\sqrt{-1}$. The choices below supply this element where needed. The curve is non-CM since $j=1/A$ is nonintegral. Every conjugate transports the point to one of its two signs, by the same isomorphism if $s$ changes sign and by the only two geometric automorphisms otherwise.

**Formal prescriptions.** At $p\le Y$ and at every $p\mid\Delta_0$ impose $v_p(w)=-6-\lceil v_p(\Delta_0)/2\rceil$. For $p=2,3$ also require $p^6sw\equiv1\bmod p^4$ on the good branch. The equation for $p^9 y'$ now has square right side congruent to 1 modulo $p^4$ on that branch. Thus $y'$ is rational there and the opposite branch needs precisely the stated square root of $-1$. As $-1$ is nonsquare at 2 this gives degree exactly four. On the good equation the formal depth in units $v_p(p)=1$ is
\[
           d_p=3+\tfrac14\,\mathbf1_{\{v_p(\Delta_0)\ {\rm odd}\}}.
\]
This follows from the valuation of $x'$, unchanged on subtracting $1/12$ there. The depth is larger than $1/(p-1)$, so the formal logarithm gives $(d_p+v_p(a))\log p$ for the local height at $[a]P$. The depth at 2 proves nontorsion.

**The real period.** At the embedding $s=i\sqrt{1728A-1}$ set $x'=iA^{1/6}\xi$, $y'=e^{-i\pi/4}A^{1/4}\upsilon$. This gives the real equation
\[
       \upsilon^2=\xi^3+\frac{\xi}{48A^{1/3}}-\frac{\sqrt{1728-1/A}}{864}.
 \tag{25}
\]
Its real locus has one component, as does the smooth limiting equation. Fix $\theta=(\sqrt5-1)/2$ modulo 1 and take the point of real period parameter $\theta$ in units of the real period. The real abscissa stays bounded away from a ramification point on a chosen continuous sheet. Let $w_*$ give its abscissa under (25) and require $|w-w_*|< A^{-4}$. On the appropriate sheet the actual period parameter equals $\theta+O(A^{-3})$, by the bounded derivative of the local inverse parametrization after scaling $w$ by $O(A^{1/3})$. A sign change has no effect. The real periods are uniformly bounded above and below, and the period lattices stay in a compact family. The archimedean normalized Green function on this real circle is $-\log\|z\|_{\mathbb R/\mathbb Z}+O(1)$ uniformly, by the simple zero at the origin and smooth variation of the elliptic Green function (equivalently by the normally convergent theta product on this compact family). The values at each fixed nonzero period parameter converge to their limiting values. The quadratic irrationality gives $\|a\theta\|\gg1/a$ by taking the norm of $a\theta$ minus the nearest integer. Consequently the real local functions of the actual multiple are bounded in absolute value by $O(1+\log a)$ for $a\le A$. This holds at all embeddings by conjugation and sign invariance.

Let $\lambda_*(a)$ be the limiting value at $a\theta$. The function specified **before** the choice of the integers in §1.15 is
\[
        R(a)=\lambda_*(a)+
           \sum_{p\le Y}\big(3+\tfrac14\mathbf1_{\{p\mid b\}}+v_p(a)\big)\log p .
 \tag{26}
\]
It satisfies the required bound by Chebyshev's estimate and $\sum v_p(a)\log p=\log a$. It accounts exactly for the formal part at small primes. The archimedean difference divided by $a^2$ tends uniformly to zero for $1\le a\le A$, by splitting at any fixed sufficiently large $a$ and then using convergence on the finite initial set. We handle larger $a$ below. There is no dependence of (26) on the future prime factors of the $Q_i$.

**Pole prescriptions.** For $p^e\parallel Q_i$ the Tate parameter has valuation $er$. Prescribe the parameter of the point to have valuation $ek_i$ on the branch $s\equiv1$. The component order is $r$ since $k_i$ is odd. Write the two parameters $p^{er}c$ and $p^{ek_i}u$ with $c,u$ units. At $[r]P$ the unit is $\eta=u^r/c^{k_i}$. Choose its residue order $l_p>M^4$ and $v_p(\eta^{l_p}-1)=1$. Indeed the residue coset has size at least $(p-1)/r$, and at most $\sum_{j\le M^4}j$ elements have too small order. This leaves choices since $p>X$. The next digit is adjustable because $p\nmid rl_p$. The intersection term for $[a]P$ is therefore exactly
\[
                 \mathbf1_{r l_p\mid a}(1+v_p(a))\log p .                \tag{27}
\]
This follows by the unit lifting formula and the split Tate local height. The remaining term is $er B_2(ak_i/r)\log p/2$.

These conditions are attainable in one rational residue class of $w$ modulo $p^{er+3}$, by the Tate series. Indeed after dividing the Tate abscissa by $p^{ek_i}$ its first term is $u$ and the error is $p$ times an integral 1-Lipschitz function on the unit disc, because $er-ek_i>ek_i$. The map is an isometry there by contraction. Changing minimal equations changes the abscissa by unit-square scaling and an integral shift. The change to $w$ is also by a unit and shift. Thus the chosen precision preserves the needed two unit digits. At the opposite branch the displayed sign isomorphism is rational locally and preserves $w$ when $s$ changes sign. The two ordinates differ by negation. This verifies that local degree weights sum to the stated contribution over each rational prime. Formula (27) totals at most $H/r+\log a$ and is zero through $M^4$, hence contributes $o(1)$ uniformly after division by $a^2$. The Bernoulli terms sum to precisely the first term of (22) with the actual logarithms $r\log Q_i$.

### 1.17 Simultaneous good-prime control and completion of (19)

**The progression.** Let $C_0$ be the product of the prescribed formal denominator powers of §1.16. Take $R_*$ a product of distinct primes between $X^2$ and $X^4$, prime to $A\Delta_0$, with $100H\le\log R_*\le101H$. This follows from the prime number theorem and the size of the excluded product. We seek
\[
                       w=z/(C_0 R_*),\qquad z\in\mathbb Z .
\]
The pole prescriptions and the unit conditions at the formal primes put $z$ in one class of modulus of logarithm at most $4H$ for large $m$. Indeed the pole moduli cost at most $(1+3/r)H$, and the other primes require one unit digit each except for the bounded extra precision at 2 and 3. Their cost is at most $\log|\Delta_0|+O(Y)$. Also $\log C_0\le 7\log|\Delta_0|+O(Y)$. The real condition leaves a progression of length $W\ge\exp(90H)$, with numerator of log size $O(H)$. Require the numerator prime to $R_*$ as well. This will cost negligible probability. The use of many denominator primes keeps each individual prescribed denominator contribution small relative to $H$.

For $p\nmid 6A\Delta_0 C_0 R_*$ reducing the abscissa over $\mathbb Q_p$ is conveniently done on
\[
                E_0:\quad y_0^2=w^3-w/(48\Delta_0)+1/(864\Delta_0).
 \tag{28}
\]
Indeed $y_0=y'/s^{3/2}$ and the change is by a unit over a finite extension. The reduction has abscissa over $\mathbb F_p$, so is rational on the curve or its quadratic twist. The two signs have the same order $m_p\le 2p$ for $p\ge 7$ by Hasse. At primes considered here the abscissa is integral. All local values of the absolute formal depth agree over that rational prime, by the isomorphisms and the common rational abscissa. Write $h_p$ for the absolute depth of $[m_p]P$ in units $v_p(p)=1$.

**Intermediate primes $Y<p\le X$.** These satisfy the displayed exclusions. Forbid the residues giving $m_p\le J$ and also the lifts with $h_p\ge3$. The first forbidden proportion is at most $\sum_{j\le J}j^2/p$ by geometric torsion cardinalities. On a remaining residue disc the ordinate is a unit on the curve or its unramified twist, and $w$ is a smooth coordinate. Lifting through the disc measures the group difference by its integral formal parameter, isometrically. Multiplication by $m_p$ on that disc multiplies formal-log differences by $m_p$ with $v_p(m_p)\le1$. Consequently $h_p\ge3$ occupies at most a proportion $1/p$ of the lifts of a residue, including when $m_p=p$. The condition is determined modulo $p^3$. In particular the total forbidden proportion is $O(J^3/p)=o(1)$ uniformly since $J^3/Y\to0$.

Choose uniformly on the progression subject to just these avoidances for the moment. The sum of forbidden densities is $O(J^3(1+\log X))=O(M^{0.0125})$. Use (23) with $t=\lceil M^{0.015}\rceil$. Relative to the product measure conditioned separately at each prime, all one- and two-prime probabilities have additive error at most $X^{-20}$ for large $m$. In detail the truncation error after division by the product is at most
\[
        \exp\big(O(M^{0.0125})-\Omega(M^{0.015}\log M)\big),
\]
and even the interval error with the two extra moduli is $\exp(-90H+O(M^{0.0155}))$ before division. The same estimates give probability at most $2/p^j$ for a specified residue modulo $p^j$ outside the sieve whenever $j\log p\le 8H$, by first restricting the progression. These uniform estimates do not need independence of the actual integer residues.

Let $V_l=\sum_{Y<p\le X,\ m_p=l}\log p$. For the separately conditioned measure,
\[
 \Pr(m_p=l)\ \ll\ \frac{l\gcd(l,p-1)}p.
\]
In fact the rational group of an elliptic curve over $\mathbb F_p$ has two invariant factors, the smaller dividing $p-1$ by the Weil pairing and the fact that the geometric $p$-rank is at most one. The size of its $l$-torsion is at most $l\gcd(l,p-1)$. Use both twists, count abscissae and divide by the allowed density. As in §1.15 summing over progressions gives for the actual conditioned integer
\[
 \begin{split}
 \mathbb E V_l&\ll l\tau(l)(1+\log X)^2+X^{-10},\\
 \operatorname{Var}(V_l)&\ll l\tau(l)(1+\log X)^3+X^{-10}.
 \end{split}                                                              \tag{29}
\]
For the second line, diagonal terms gain at most one log and the covariance errors sum to $O(X^2(\log X)^2X^{-20})$. No larger joint distributions are used.

Since $\tau(l)\le2\sqrt l$, the supremum of the means divided by $l^2$ for $l>J$ is $O((1+\log X)^2/\sqrt J)=O(M^{-0.001})$. By Chebyshev and a union bound the probability of any deviation greater than $M^{-1/2000}l^2$ for $J<l\le2X$ is at most
\[
      O\big(M^{0.001}(1+\log X)^3 J^{-3/2}\big)+o(1)=o(1).
\]
Consequently $\sup_l V_l/l^2=o(1)$ with probability tending to one. At these primes $h_p$ is 1 or 2, and the whole local height at multiplier $a$ is
$\mathbf1_{m_p\mid a}(h_p+v_p(a/m_p))\log p$. The sum over all such primes divided by $a^2$ is therefore uniformly $o(1)$ by $\sum_{l\mid a}l^2\le\zeta(2)a^2$ and the extra term $\mathbf1_{a>J}\log a/a^2$. This proves control on a fixed integer $z$ for **all** multipliers once the high-probability event is imposed.

**The remaining adaptive primes.** Coprimality with $R_*$ fails with probability $O(H/X^2)=o(1)$ by the outside-progression estimate. At those denominator primes the point is formal of absolute depth $1/2$. At primes dividing $\Delta_0$ the prescribed depths are at most $13/4$. Now let $X<p\le\exp(H)$ be good and outside these two lists. If $h_p>8$, the point on (28) lies in an absolute ball of depth greater than 7 about an actual torsion point of order at most $2p$. Indeed in the formal group divide $[m_p]P$ by $m_p$ using the convergent logarithm and exponential, losing at most one in absolute depth. Subtract the resulting small point. The torsion point has the same affine reduction as $P$, so the abscissae agree through depth 7 by integrality, also for an ordinate reducing to zero. This argument is over the local field of the point on (28) and does not require an étale abscissa there. There are at most $\sum_{l\le2p} l^2=O(p^3)$ such geometric torsion centres. Each covers at most one class of the rational progression modulo $p^7$. By the outside-sieve estimate this costs $O(p^{-4})$ per prime, summably $o(1)$. Thus a single $z$ exists satisfying all the preceding tests. At these primes every positive formal depth is greater than $1/(p-1)$ since the field degree on (28) is at most two. Hence each multiple contributes at most $(8+v_p(a))\log p$. With the denominators and prescribed formal primes included, the same upper bound holds throughout this range at good places.

The height satisfies $\widehat h(P)\asymp H$. For the upper bound the coefficients in (24) and both point coordinates have height $O(H)$ by construction and the equation. Iterating the upper duplication height inequality for a degree-four rational function with coefficient height $O(H)$ gives the assertion. For the lower bound the primes of $R_*$ alone contribute $(\log R_*)/2$. The entire bad part is at least $-H/24$ by $B_2\ge-1/12$ and the infinite part is bounded below on the compact family. No lower bound is inferred from an auxiliary discriminant.

**Unbounded archimedean multipliers.** For $a>A$ apply [S. David, Mém. SMF 62 (1995), Theorem 2.1, printed pp. 9–10](https://www.numdam.org/item/MSMF_1995_2_62__1_0.pdf#page=11). The PDF SHA-256 is `bb0cd62482600fe471603881d9b4af9fc044104ed9a55c66058035a31cb1eb0b`. Use three copies of (25) in Weierstrass normalization with ordinate $2\upsilon$, one bounded logarithm and the two periods. Periods are expressly allowed as poles in the theorem. The field degree after adjoining $i,e^{i\pi/4}$ and $A^{1/12}$ is bounded absolutely. All curve and projective canonical point heights in the theorem are $O(1+H)$, the latter also by the degree-three embedding. Reduced period bases remain bounded with area bounded below. Take the linear form with zero constant coefficient and integer coefficients $a$ and the two signed nearest-period coefficients of size $O(a)$. It is nonzero at these logs by nontorsion. With David's notation take $E=e_{\rm nat}$, all $\log V_i=C_1(1+H)$ and $\log B_{\rm Dav}=C_2(1+H+\log a)$. The lower bounds for the $\log V_i$ and the upper bounds on $E$ follow for large absolute $C_1$ from the bounded normalized squared logarithms. The conditions on $\log B_{\rm Dav}$ then hold for large $C_2$. The contrapositive bounds the negative log distance by $O((1+H+\log a)^8)$, with powers $1,4,3$ for the three variable factors. After division by $a^2$ this is uniformly $o(1)$ for $a>A$. This supplies the needed control beyond the approximation range of the quadratic irrational.

Together (22), (26), (27) and (29) prove
\[
       \sup_{a\ge1}\frac{|F_{\{v\ {\rm good}:p_v\le X\}}(a)|}{a^2}=o(1).
 \tag{30}
\]
Add any good subset above $X$ through $\exp(H)$. Its absolute cost after division by $a^2$ is at most $9\sum\log p$, by the bound $8+v_p(a)$. If still larger primes occur, the entire good contribution at $[a]P$ is at most $a^2\widehat h(P)+H/24+O(1)$ by the same two lower bounds used for the height. This is covered by an absolute constant times $a^2$ times the log of any one such prime. The sum of rational prime logs costs at most four times the normalized sum on a selected set of places. Since $\log X=M^{0.0005}>H^{\epsilon_0}$ eventually, take the union of the selected places with the set of (30), apply (20), and discard the unused small good places by (18). This proves (19).

**Examples and boundary.** In (18) the coefficients $c_6=1,c_2=-1$ give $C=32$ and satisfy every constraint. The price is $J_2(3)+J_2(6)=8+24$. Replacing $-1$ by $-2$ violates the $d=2$ test and subtracts a possible good intersection. Taking all denominator places of $R_*$ gives actual mass $\ge50H$ at the first multiple and has total log cost comparable to $H$, outside the sublinear assertion. In the quadrature at $M=4$ the mean at $a=1$ is $-1/192$ and the mean at $a=8$ is $1/6$, showing why a growing denominator is essential. These small arithmetic checks are distinct from the asymptotic existence statement.

### 1.18 The real-square exception itself, with adaptive primes

Here we work with the actual *R4 (121)* *(private archive)* data. In this and the next section $p$ is the odd exponent parameter. To avoid conflict with the cutoff of §1.14, write $X_b$ for the signed real part in (121). Fix $b=1727$, $I^2=-b$. Thus
\[
 A=(\prod_{i=1}^{p-1}q_i)^p,\quad H=\log A,\quad
 X_b^2+bU^2=A^2,\quad X_b=bV-1,\quad
 \beta^2-1728U\beta+1728V-1=0,\quad a=-X_b+bU\beta .
\]
The $q_i$ are distinct primes represented by $x^2+b y^2$ in the windows $2^{p^2+i}<q_i<2^{p^2+i+1}$, prime to $6b$. Use all of (121), in particular the coprimality at $2+1728X_b$ and the two nonsquare tests. Write $K_0=\mathbb Q(\beta)$, $K_1=K_0(i,I)$ with $i^2=-1$. The letter $i$ in a summation denotes an index. The identities $1-1728a=-b\beta^2$ and $\operatorname{N}a=A^2$ follow from the displayed equations. At each $q_i$ the trace of $a$ is $-X_b(2+1728X_b)$ modulo $q_i$, a unit by the prime element condition of (121). Hence $q_i$ splits in $K_0$ with one place $\mathfrak q_i$ of order $2p$ on $a$, and zero order at the other place. Both real conjugates of $a$ are at least $1/1728$. The model is (24) with $s=I\beta$ and discriminant $a$ in place of $A$. The extension $K_1$ makes all bad places split, since $\sqrt{-1}$ is present, and gives good reduction elsewhere, using the branch changes of §1.16 at 2 and 3 as $a$ is a unit there.

**PROVED-FULL [counterexample | unchecked | class].** On every sufficiently large admissible instance there is a nontorsion point in the exact dihedral exception of R4 (167), of absolute field degree 16, satisfying the prescribed distances $\min(i,p-i)/p$ at every pole. Its height is comparable to $H$. For every signed filter (18) and any adaptive finite good set $S$,
\[
        \frac{\sum_j c_j F_S(j)}{C(c)}
           \ll H/p^2+\sum_{v\in S}\log Nv/16 .                            \tag{31}
\]
The power $p^{-2}$ cannot be improved uniformly for the no-good-place upper bound. In particular this applies to two coprime dilations together, even when selected after the point. It does not exclude a proof paying for a good set of log size comparable to $H$, or a separate argument eliminating all the constructed points by their large heights.

**Construction.** Take $u=12x+1=Iz$ with $z\in K_0$. Then
\[
                  1728(y')^2=I(2\beta-3z-bz^3).                          \tag{32}
\]
At $\mathfrak q_i$ choose the local square root $I$ giving $s\equiv1$. It is available in $\mathbb Q_{q_i}$ by the norm representation. As in (27) prescribe Tate order $2\min(i,p-i)$ with residual unit order greater than $p^4$ after multiplying by $p$, and first return depth one. This is a condition on the coordinate $z$ over $K_{0,\mathfrak q_i}$ modulo $\mathfrak q_i^{2p+3}$. The other sign of $I$ gives the same condition by the sign isomorphism. The ordinate choice does not matter. At the conjugate prime prescribe $z$ of valuation $-2$ so that the point is formal of depth one. At every rational prime $\le P_0$, for a sufficiently large fixed constant $P_0>1729$, impose absolute valuation $-12$ on $z$ at every place. In the good model the term $Iz/12$ dominates the shift and gives formal depth bounded between 5 and 8. These conditions also give nontorsion.

Choose both real values of $z$ to approximate, within $\exp(-4H)$, the abscissae obtained by fixing the real period parameter of §1.16 in the corresponding scaled equations. More precisely the scale for $\xi$ in (25) is now $Iz/(12i a_\sigma^{1/6})$ at embedding $\sigma$. The constant coefficient in (25) has the sign prescribed by $I\beta$ there. The possible normalized curves form a compact smooth family since $a_\sigma\ge1/1728$ and their normalized discriminants have constant modulus one. The real cubic has one component. The same period argument gives $O(1+\log j)$ for the absolute infinite contribution through $j\le\exp H$ and the David estimate beyond, as soon as $h(z)=O(H)$.

For explicit size control write $z=(z_0+z_1\beta)/(C R_*)$ with ordinary integer numerators and $C=(\prod_{\ell\le P_0}\ell^{12})\prod q_i^2$. Take $R_*$ squarefree prime to these factors and the discriminant of the quadratic equation, supported on primes with $\log\ell\in[H^{1/3},2H^{1/3}]$, of total log between $100H$ and $101H$. The prime number theorem suffices. At each $q_i$ the two roots of the quadratic equation for $\beta$ are distinct modulo $q_i$, since $a$ has distinct residues and $a=-X_b+bU\beta$. Thus the two integer numerators can realize the two local constraints independently by the Chinese remainder theorem. Choose one pair of classes modulo $q_i^{2p+5}$ at each $q_i$, and $z_0\equiv1,z_1\equiv0$ modulo the small primes. The combined modulus has log at most $4H$ eventually. The real matrix with rows $(1,\beta^\sigma)$ has entries $O(e^H)$ and determinant of modulus at least one by the discriminant. Solve for the two real targets, then round $z_1$ to the required progression and let $z_0$ vary over at least $\exp(85H)$ terms around its target in its own progression. Both errors meet the stated accuracy and the numerators have log size $O(H)$.

The numerator avoids zero at all primes over $R_*$ with probability tending to one by varying $z_0$. For the other unscripted good primes $P_0<\ell\le\exp H$ the abscissa $z$ gives a model over $K_0$ up to a constant twist, namely $Y^2=2\beta-3z-bz^3$ by (32). The leading coefficient and discriminant are units at these places, and the normalization from (24) is by units. On each residue field of $K_0$, of size at most $\ell^2$, the reduction is rational on this model or its twist. Its order is at most $2\ell^2$. An absolute depth greater than 12 on the first return implies proximity of depth greater than 10 to a torsion point, exactly as in §1.17, losing at most 2 in division. There are $O(\ell^6)$ possible abscissae per place. Each condition costs at most one residue class of $z_0$ modulo $\ell^{10}$ because its coefficient has absolute value one. The sum of probabilities is $O(\sum_{\ell>P_0}\ell^{-4})$, below $1/2$ for a suitable fixed $P_0$. The order estimate is used for each place, of which there are at most two over the rational prime before the constant twists. Formal logarithms apply to the increments at all these primes because the absolute degree is at most 16 and $P_0$ is large. At denominator primes the depth is $1/2$. This proves the required simultaneous bounded depths on the entire indicated range, including the previously specified good places.

The right side of (32) is nonzero by the pole phases. The extension $K_1/K_0$ is biquadratic by the nonsquare hypotheses. The element changing $I$ but fixing $i$ could not act on a nonzero $y'\in K_1$, since it would have to multiply it by $\pm i$ and would square to negation. Thus $K_1(y')/K_1$ is quadratic. The lift with $y'\mapsto i y'$ has order four, and the involution changing $i$ and fixing $I,y'$ conjugates it to its inverse. This gives the required dihedral extension of degree eight over $K_0$. The height upper bound follows from the same duplication estimate as before, and the lower bound from $R_*$.

**Signed price.** The sum of bad intersection terms is zero up to $p^4$ and always $O(H/p+\log j)$ by the analogue of (27). Let $W(j)$ be the Bernoulli term alone. The weights $\log_2 q_i=p^2+i+t_i$ with $0<t_i<1$ have the same pairwise symmetrization up to $O(1)$, while $B_2$ is symmetric. The distribution identity on the nonzero residues modulo $p$ therefore gives, uniformly in $j$,
\[
                 W(j)=-\frac{H}{12p}
                   +\frac H{12}(1+1/p)\mathbf1_{p\mid j}+O(H/p^2).
\]
The common negative contribution multiplied by $L_1$ is nonpositive and $L_p\le C(c)/(p^2-1)$. Also $\sum_j |c_j|\le\sum_d \tau(d)L_d\le 2C(c)$ by inversion and $J_2(d)\ge d^2/\zeta(2)$. Thus the signed Bernoulli cost is $O(H/p^2)$ after division. Apply (20) to the remaining terms, using the good-place bounds of §1.17 with 12 in place of 8, and the total good bound if any larger prime is included. This proves (31) since $H\asymp p^4$. For $c_p=1$ alone the bad Bernoulli term is $H/12$, and the infinite contribution is bounded below. Hence the order $H/p^2$ is sharp.

**Scope witnesses.** The construction works throughout any sequence supplied by the ray-class existence argument in R4 §1.36. To see non-vacuity directly, choose $p\equiv1\bmod360$ prime, generators in the fixed ray classes used there, and require their product angle to keep $X_b$ and $U$ away from zero. The latter restriction can also be omitted: nonzero $U$ and nonzero $X_b$ follow since the principal prime product cannot equal its conjugate up to sign. With the minus sign on the real part the ray classes give $X_b\equiv-1\bmod b$ and $D_\beta$ nonsquare modulo 19 where $b$ is a square. Positivity follows from $bD_\beta=(1728A)^2-(1728 X_b+2)^2$ and $|X_b|\le A-1$. For the coprimality test at $q_i$ vary a different prime generator: the condition cuts out at most $2p$ residues at its conjugate prime over $q_i$, with $O(1+T_j/q_i)$ choices each in the disk of squared radius $2T_j$ by minimum distance $\sqrt{q_i}$. The prime ideal theorem gives $\gg T_j/\log T_j$ choices in that fixed ray class, where $T_j=2^{p^2+j}$. The union loss is $o(1)$. This proves existence for large $p$ without a squarefree-value hypothesis. At $p=5$ use the four input pairs from R4 §1.36 as an arithmetic boundary example, not as a claim that all the large-parameter sieving constants apply there. At $p=3$ the prime windows fail the required simultaneous congruence. An abelian extension of $K_0$ is excluded by (32) and the order-four lift.

### 1.19 A positive test for a single elliptic point over any number field

Here is a different use of the local intersections. Their endpoint can be an explicitly computed polynomial whose roots have to be tested, instead of a sum of separately estimated prime contributions. The archimedean weights matter even in the construction of the lattice.

Fix algebraic $j\ne0,1728$, put $H=h(j)$, let $J$ be its absolute archimedean part, and set
\[
 s^2=1-1728/j,\quad K=\mathbb Q(s),\quad d=[K:\mathbb Q],\quad
 E_s:\quad 1728(y')^2=u^3-3u+2s .
\]
Thus $u=12x+1$ on (24). Any elliptic point of invariant $j$ can be transported to this equation; the two transports have the same $u$. Use the origin height $h_P=\widehat h(P)$. Let $e\ge1$ be the desired exact degree $[K(u(P)):K]$, and put $t=d e^2$, $B=96 e^2$. At a finite pole $v$ of $j$ write $n_v=-v(j)$ for the integral order. For each of the $e$ local conjugates of the abscissa record the distance $r_{v,i}\in[0,1/2]$ of the Tate phase to zero. This is independent of the ordinate and of the two choices of Tate sign. Sort the distances in increasing order and retain only
\[
                         b_{v,i}=\lfloor B r_{v,i}\rfloor/B .
\]
A profile is any such table of sorted bin values. No point or field of definition of its ordinate is required to construct the finite list of possible tables.

**PROVED-FULL [theorem | unchecked | class].** If $H\ge2^{32}t^2(1+J)$, every nonzero point of exact abscissa degree $e$ with $h_P\le 2^{-56}t^{-3}H$ is recovered, up to conjugation over $K$ and sign, by **one short vector per profile** in a lattice of rational rank $d(e+1)$. For each table the output is at most one irreducible polynomial of degree $e$, with no field discriminant in the height threshold. More generally under the same size guard two points of that degree and profile with heights at most $H/(136e^2)$ necessarily have the same monic minimal polynomial. The recovery theorem gives candidates. Their actual heights must still be tested.

Here is the explicit lattice. Use absolute values extending the usual rational ones with weights $w_v$ as before, and
\[
                        A_v=\max(1,|1/j|_v)^{1/6}.
\]
For $F(Z)=\sum_{i=0}^e c_i Z^i\in K[Z]$ impose:
* At every finite nonpole, $|c_i|_v\le A_v^{e-i}$.
* At a finite pole, $v([Z^{e-l}]F(Z+s))\ge\lceil n_v\sum_{i=1}^l b_{v,i}\rceil$ for $0\le l\le e$.

Use the Euclidean norm
\[
         \|F\|^2=\sum_{\sigma:K\hookrightarrow\mathbb C}\sum_{i=0}^e
                              |c_i^\sigma|^2/A_\sigma^{2(e-i)} .          \tag{33}
\]
Only finitely many places change the coefficient lattice of $\mathcal O_K^{e+1}$. The result is full rank by the fractional ideal bounds and congruences. Compute any nonzero vector within a factor $2^{d(e+1)}$ of the shortest length, using e.g. basis reduction or exact shortest-vector enumeration. These operations are finite using algebraic real Gram entries. One can use ordinary rational basis reduction after replacing the positive definite Gram matrix by a rational approximation between half and twice it in quadratic order. If the vector has degree $e$ and is irreducible, normalize it to monic and retain it. Otherwise retain nothing. Taking both ordinates at its roots recovers the candidate points. For any prescribed original elliptic curve and field, algebraic transport and field membership are separate finite tests.

### 1.20 Local prices for reconstruction

Use all places of an extension as needed, normalizing weights absolutely. Write
\[
 \begin{split}
 E(P)&=\sum_w w_w\log^+(|u(P)|_w/A_w),\\
 B(P)&=\sum_{w\ {\rm finite\ pole}} w_w \log|j|_w\, B_2(\theta_w(P)).
 \end{split}
\]
To avoid any ambiguity, $\log^+(x)=\max(0,\log x)$ with value zero at $x=0$. The following inequalities hold:
\[
 \begin{split}
 E(P)&\le 2h_P+16+6J-B(P),\\
 E(P)&\le L(L+1)h_P/3+40+8J+2\log L+\frac{H}{6(L-1)}
                                     \qquad (L\ge2,\ P\text{ nontorsion}). \tag{34}
 \end{split}
\]

For the first, $u^2=(12x+b_2)^2/c_4$ on any Weierstrass model. On a split semistable minimal model the finite excess is at most $2i_w(P)$ where $i_w$ is the nonnegative formal intersection in absolute log units. Indeed at good places $3v(c_4)=v(j)$ and at multiplicative places $c_4$ is a unit. The pole order of $x$ is twice the formal depth. At infinity use the adjugate estimate of *R4 §1.5* *(private archive)*, giving excess at most $2(\lambda_\infty(P)+8+3\log^+|j|)$ with nonnegative right side. For details, on a short model with $|\Delta|=1$ one has $|c_4|^3=|j|$, $|c_6|^2=|j-1728|$. For the two homogeneous duplication forms the resultant has modulus one, and the adjugate of their degree-seven Sylvester matrix bounds the loss in the logarithmic norm by $\log(8!\,8^7)+14\log^+|j|$. Iterating and taking half the escape rate gives loss at most a sixth of this. Using $u=12x/\sqrt{c_4}$ up to sign gives the stated looser constants. Summing and using $\lambda_w=i_w+(\log |j|_w) B_2(\theta_w)/2$ at finite poles proves the first inequality.

For the second, $i_w(P)\le i_w([a]P)$ at all finite places. At infinity write $\ell=-\log|q|\le\log^+|j|+7$ with $|q|\le1/200$ in the standard fundamental domain, as in *R4 §1.2* *(private archive)*. Choose sign so that the multiplicative parameter satisfies $|q|^{1/2}\le|z|\le1$. In the local theta product the tail after $-\log|1-z|+\ell B_2(\theta)/2$ has absolute value at most one by summing the two geometric series. If $|1-z|\ge1/(4a)$ the singular term is at most $\log(4a)$ and for the multiple it is at least $-\log2$. Otherwise $|z^a|\ge3/4$ and $|1-z^a|\le a|1-z|$. Thus in both cases
\[
         \lambda_\infty(P)\le\lambda_\infty([a]P)+6+\log a+\log^+|j|/8 .
\]
Use these bounds before summing, then average the resulting bound for $E(P)$ with $2(L-a)/(L(L-1))$, $1\le a<L$. The mean square is $L(L+1)/6$ and the mean of each $B_2(a\theta)$ is at least $-1/(6(L-1))$ by the nonnegative Fourier coefficients including the diagonal. This proves (34).

**Contact including small primes.** For a pole and a conjugate $u_i$, with $r_i=\|\theta_i\|_{\mathbb R/\mathbb Z}$, we have
\[
            -\log|u_i-s|_v\ \ge\ r_i\log|j|_v-\log^+|u_i|_v .             \tag{35}
\]
For nonzero phase the Tate abscissa $x_T$ has order at least $r_i$ times the Tate parameter order by its series. The exact change of invariants gives
\[
                u_i/s=(12x_T+1)c_{4,T}/(-c_{6,T}).
\]
Indeed in (24) $c_4=1$ and $c_6=-s$, with the numerator $12x+b_2$ of weight two. Both $c_{4,T}$ and $-c_{6,T}$ equal 1 plus integral series of order at least the parameter order. This proves (35) also over 2 and 3. For zero phase use the ultrametric inequality and $|s|_v=1$.

### 1.21 The resultant gap and the short vector

For one pole use a fixed embedding of a splitting field into the completed algebraic closure. Write $u_i$ for the roots of the minimal polynomial $G$, in sorted phase order at that pole. Values $E(P), B(P)$ in (34) are the weighted averages over these local conjugates. In particular the ordinate fields carry no additional price.

**The margin.** For distances $x,y\in[0,1/2]$,
\[
 \min(x,y)=\tfrac16-B_2(x)-B_2(y)
                      +\tfrac12\big(B_2(x+y)+B_2(x-y)\big).               \tag{36}
\]
The sum of the last term over the $e^2$ ordered pairs from one list is **at least $1/24$**. It is a quarter of the full Bernoulli sum on the signed list of $2e$ points, retaining repetitions. To check the bound for $m$ points on the circle in cyclic order, the $m$ distances to the $j$-th next point measured in the positive direction, with one turn allowed at a coincident point, have mean $j/m$. Apply convexity on $[0,1]$ for $j=0,\ldots,m-1$ and sum $m B_2(j/m)$, obtaining $1/6$. This includes $m=1$. For two lists agreeing to bin accuracy, the corresponding sum of last terms is at least $1/24-e^2/B$ by the Lipschitz constant one. Likewise replacing the second list in the left side by the lower bin endpoints loses at most $e^2/B$. The resulting margin is $1/32$.

**The product formula.** If $F$ is in the lattice and is not a multiple of $G$, then $\prod_i F(u_i)$ is a nonzero element of $K$. At a pole, put $b_l=b_{v,l}$. In evaluating $F(Z+s)$ at $Z=u_i-s$, the negative logarithm of each term is at least
\[
      \log |j|_v\left(\sum_{l=1}^k b_l+(e-k)r_i\right)-e\log^+|u_i|_v
   \ \ge\ \log |j|_v\sum_l\min(b_l,r_i)-e\log^+|u_i|_v ,
\]
where the term has degree $e-k$. Elsewhere the upper log cost for $F(u_i)$ is $e\log A_v+e\log^+(|u_i|_v/A_v)$ plus $\log((e+1)\|F\|)$ at infinity. The scale cost over all conjugates and places is $e^2 H/6$. Use (36) and (34). This gives
\[
 \begin{split}
 0&\le e\log((e+1)\|F\|)+e^2\{J/6+E(P)+2B(P)\}-(H-J)/32\\
  &\le e\log((e+1)\|F\|)+e^2\{4h_P+32+13J-E(P)\}-(H-J)/32 .
 \end{split}                                                              \tag{37}
\]
In particular the excess enters with a favorable sign in the second line. No assumption of Haar distribution of the conjugates occurred.

For the stronger uniqueness assertion take another actual polynomial $G'$ with roots $u'_l$. Use the product of all $u_i-u'_l$ directly. Away from the poles each difference costs at most $\log A_v$ plus the two excesses, and $\log2$ at infinity. At the poles it gains the minimum of the two contacts by (35), less the two excesses. The cross-list form of (36) gives
\[
        0\le e^2(2h_P+2h_{P'}+32+13J+\log2)-(H-J)/32
\]
if the polynomials differ. This contradicts the stronger threshold of §1.19.

**Obtaining a short comparison polynomial.** Take $L=2^{14} t$ in (34). Under the recovery hypotheses,
\[
                       E(P)\le 2^{-15}H/t .                               \tag{38}
\]
Indeed the three bounds after division by $H/t$ are $2^{-28}$ for the height term, $100/2^{32}$ for $40+8J+2\log L$ and $2^{-16}$ for the last term. This proof also works for torsion of order at least $L$ because none of the multiples used is zero. For order $2\le m<L$ the formal depth of a torsion point above $p$ is at most $1/(p-1)$ by the logarithm and is zero unless $p\mid m$, since the formal kernel is pro-$p$. This costs at most $2\log m$ in the finite excess. At infinity in the same parameter as §1.20, $z$ has modulus $|q|^{a/m}$ for an integer $0\le a\le m/2$. For $a>0$, $|1-z|\ge1-e^{-\ell/m}\ge1/(2m)$, and for $a=0$ a nontrivial $m$-th root has the same lower bound. Hence the infinite excess is at most $4\log(2m)+32+8J$, also giving (38).

To put $G$ in the lattice, at each finite place put $\Delta_v=\sum_i\log^+(|u_i|_v/A_v)$. By the nonarchimedean Gauss norm this equals the maximum over the coefficients $g_i$ of $\log(|g_i|_v/A_v^{e-i})$. Consequently a positive value is at least $(\log p_v)/(6e_v)$ with $e_v$ the ramification degree. Multiply $G$ by the positive rational integer
\[
          M_G=\operatorname{Norm}\left(\prod_v\mathfrak p_v^{
                        \lceil e_v\Delta_v/\log p_v\rceil}\right) .
\]
The ideal norm as an integer belongs to the ideal. Here $\log M_G\le6de E(P)$, using $\sum_{v\ {\rm fin}} w_v\Delta_v\le e E(P)$. At nonpoles this clears precisely the needed excess or more. At poles the elementary symmetric polynomials in $u_i-s$ meet the required valuations after the same clearing by (35). No rounding is needed on individual conjugates. The final integral coefficient orders implement the ceilings. At an embedding the corresponding sum of excesses is at most $de E(P)$, so
\[
                   \|M_G G\|\le\sqrt{d(e+1)}\,2^e\exp(7de E(P)).
\]
The vector selected in §1.19 therefore satisfies $e\log((e+1)\|F\|)\le H/256$, by (38) and the size guard, even including the approximation factor. The remaining positive terms of (37) cost at most $H/1024$, a contradiction. Thus $F$ is proportional to $G$. This proves the theorem.

**Size and edge checks.** For $e=1$ the retained contact at a pole is one of 49 bins and the signed energy is minimized at phase $1/4$. Indeed $(B_2(0)+B_2(1/2))/2=1/24$. The complementary equality case with the full two-point energy is a test against dropping the diagonal. At $e=2$ distances $1/8,3/8$ give equally spaced signed points and the same $1/24$. The argument would give no guaranteed positive margin at $B=24e^2$. A size-guard example is $j=1/2^m$ for sufficiently large $m$ with $e=1,d\le2$. Such data admit nontorsion points of abscissa degree one by varying $u\in K$ and using Northcott for bounded-degree torsion. A small-point witness without assuming a violation of the desired height inequality is given below. An integral $j$ of large height fails the size guard because $J=H$. Nothing claims the existence of nontorsion points violating the proposed ratio.

### 1.22 A practical threshold, witnesses and the real-square reduction to one abscissa

**PROVED-FULL [implication | unchecked | class].** For fixed input as in §1.19 let $E_0,h_0$ be proposed upper bounds on $E(P),h_P$. The same extraction works with no size guard if
\[
 e\log\!\left((e+1)2^{d(e+1)+e}\sqrt{d(e+1)}\right)
        +7de^2 E_0 + e^2(4h_0+32+13J)<(H-J)/32.                          \tag{39}
\]
Indeed substitute the norm estimate of §1.21 into (37). Alternatively the first two costs can be replaced by $e\log((e+1)\|F\|)$ for **any** supplied nonzero lattice vector and no $E_0$ assumption. If using a directly supplied vector replace the strict test by the same strict inequality with those substituted costs. Both versions include the case of an independently chosen congruence certificate that is not shortest.

**Nonzero torsion and a nontorsion witness.** For positive integers $T$ divisible by 6 let $u=T$ and first put $s=(3T-T^3)/2$. Then $u$ is the abscissa of nonzero 2-torsion and has $e=d=1$. Here $H=6\log T+O(1)$ and $J=0$ for large $T$. This actually enters the small-height conclusion in §1.19 once its size guard holds.

Now take instead
\[
 s=1+(T-1)^3/4,\qquad u=T,\qquad
 (y')^2=(T-1)^2(T+1)/1152 .
\]
Here $1-s^2=-(T-1)^3(T+1)(T^2-4T+7)/16$. Away from 2 and 3 the three integer factors are pairwise coprime. Their primes have distances $1/3,1/2,0$, respectively. For the first factor $v(u-s)=v(T-1)$ and the pole order is three times this value. At the second $v(u-s)\ge v(T+1)$, the full pole order. In both cases the Tate expansion in (35) gives the exact conclusions, since for $0<r<1/2$ the leading term is unique and has valuation $nr$, and at $r=1/2$ the order is at least $n/2$. For zero phase the reduced point lies in the smooth locus or reduces to zero. It cannot have integral abscissa at the node. At the third factor $u-s$ is a unit. All three factors are units at 2 and 3. The height $H$ is $6\log T+O(1)$ and $J=0$ eventually. The finite good intersections vanish outside 2 and 3. There they are bounded because $u$ is integral and $12x+b_2=u\sqrt{c_4}$ on a good model. The normalized infinite coordinate is bounded on a compact family, away from zero in the group. Thus $E(P)=O(1)$ and
\[
                 \frac{h_P}{H}\ \longrightarrow\
        \frac{3B_2(1/3)+B_2(1/2)+2 B_2(0)}{12}=\frac1{144}.
\]
This gives actual nontorsion examples of (39) for all sufficiently large $T$, even with $h_0=H/136$. The absolute guard $2^{-56}$ from §1.19 is far smaller than this limiting ratio. The directly supplied polynomial $Z-T$ has bounded norm (33) and satisfies all the pole conditions. A wrong indicator at the second group of primes would change that check. Replacing $u=T$ by the point at infinity is excluded because the abscissa is undefined.

**One possible exceptional orbit for (121).** On the actual prescribed phase pattern in §1.18 take $p\ge512$. Then all points of height at most $H/8192$ have $u=Iz$ with $z\in K_0$. Here is a direct justification using the differentials and phases already in use. Each such $u$ obeys
\[
 E(P)\le2h_P+16+6J_j+H/(6p)+H/(3p^2),
 \qquad J_j=\text{archimedean part of }h(1/a)\le4 .                       \tag{40}
\]
This is (34), since the weighted Bernoulli mean is $-1/(6p)$ up to at most $1/(3p^2)$ by the window symmetrization. In this paragraph $H$ denotes $\log A$ of (121), so $h(1/a)=H+J_j$. For any automorphism $\sigma$ over $K_0$, put $\epsilon=\sigma(I)/I$. If $u-\epsilon\sigma u$ is nonzero its zeros over the poles cost at least $H/4$ by (35): every distance is positive and the exact node congruences have these depths. The lower bound is $\sum_i\min(i,p-i)\log q_i\ge H/4$ using the windows. Its poles and positive logs cost at most $(H+J_j)/6+2E(P)+\log2$ since the scales coincide. This contradicts (40), proving the assertion. Thus $K=\mathbb Q(s)\subset K_1$ contains $K_0=\mathbb Q(a)$ and $I$ since $s=I\beta$, so $d=4$ and $e=1$. The unique sorted-bin table is known without the point. Formula (39) with (40) and $h_0=H/8192$ now holds. For instance $28(2/8192+1/(6\cdot512)+1/(3\cdot512^2))+4/8192<1/50$ and $H\ge p^3(p-1)\log2$ absorbs all constants. This gives one rank-eight integral lattice calculation for the entire exceptional family **on each input**, independent of the field discriminant and of the eventual point field. Its lone candidate, if any, must pass the exact phases and the dihedral test (32). Failure of either proves the lower bound. A candidate passing those tests still needs its height checked.

### 1.23 Price in the three literal clauses for a single elliptic curve

**PROVED-FULL [implication | unchecked | class].** Let $E/F$ be elliptic with $D=[F:\mathbb Q]$, $j\ne0,1728$, and $H,J$ as in §1.19. If $H\ge 2^{40}D^6(1+J)$ perform §1.19 for every $1\le e\le D$ and all profiles, transport the list to $E$, retain all $F$-rational points, remove repetitions and include zero. It suffices that the retained torsion count be at most $(2D)^{400}$ and every retained nontorsion point satisfy
\[
                             h_P\ge (1+H)/(2D)^{400}.                    \tag{41}
\]
Then all three clauses hold for this curve with $B=(2D)^{420}$. Below this size threshold no list test is needed for the same conclusion. This is a sufficient finite test, not an assertion that every list passes.

For the large case the transported abscissa lies in $F(s)$, since $u/s=-(12x+b_2)c_4/c_6$ on a model over $F$. Hence $d\le2D$, $e\le D$, $t\le2D^3$. The size hypothesis and recovery threshold of §1.19 apply throughout, and $2^{-56}t^{-3}H>(1+H)/(2D)^{400}$. Thus every torsion point and every possible failure of (41) has been accounted for. One need not determine the Mordell–Weil rank to use the list. For effective testing one may use a stricter interior threshold for accepting a numerical comparison. Torsion is decidable by reduction at two different good primes, and after a point is known nontorsion the standard duplication height estimates give arbitrary precision. For a rational comparison one may equivalently test a slightly smaller lower bound if necessary and keep its extra factor in the printed slack. For a fixed $D$, the number of short-vector problems grows at most as $\exp(O_D(H/\log(2+H)))$ for large $H$. Indeed the number of rational primes below the pole support is $O_d(H/\log H)$ by the product of distinct primes, and each has at most $d$ places with at most $(48e^2+1)^e$ possible tables per place. This count concerns the number of tables, with finite auxiliary ideal computations understood. No bit-complexity estimate for factoring is presumed.

For the smaller case put $N=(2D)^{128}$ and use the Baker–Petsche estimate and sector argument of *R4 §1.2* *(private archive)*, specifically [Baker–Petsche, math/0507228v1, Theorem 8 and (8)](https://arxiv.org/abs/math/0507228v1). After adjoining full 15-torsion the degree is at most $15^4D$. Of $6N$ distinct points of height at most $(1+H)/N$ choose $N$ in one sixth-sector of the character at an embedding with largest $\log^+|j|$. Their discrepancy would be at least $(1+J)/(10^4\cdot15^4D)$ and at most
\[
               \frac{4(1+H)+(\log N)/2+H/12+16/5}{N},
\]
strictly less by this size hypothesis. This bounds torsion and proves (41) by taking the first $6N$ multiples of any putative exception.

Finally use the original-field comparison in *R4 (262)* *(private archive)*. For every nontorsion $P$ the original additive and nonsplit minimal discriminant mass is at most $1728h_P+H+29$, by applying the local inequalities to $12P$. The full bad log sum is at most $D$ times this mass plus $DH$, and $h_N$ at most twice one plus twice $H$ and twice this mass. Thus the threshold in §1.1 including the unnormalized support and $h_N$ is at most $2^{14}D(1+H+h_P)$. The embedding height multiplies the origin height by a positive integer, so (41), the torsion bound and §1.1 give the stated $B$, including sublevels, regulator and arbitrary subgroups with the floor in the printed counting inequality. It is smaller than the archived power. This invokes the model comparison in R4 §1.1. The calculation leaves the list condition open in general.

**Witness and exclusion.** The smaller case includes $j=1753$ and $2017$ over the rationals with all twists. The tuple of §1.22 with $s=(3T-T^3)/2$ for $T$ large has to retain the rational nonzero 2-torsion point, so it would fail a rule discarding degree-one torsion before counting. The non-torsion sequence in §1.22 passes (41) for its exhibited point. None of these statements by itself asserts the list test for every other candidate of every curve. A large-case class passing the test is obtained by taking the same $s=(3T-T^3)/2$ with $T$ a sufficiently large positive multiple of 6 and $T-1$ divisible by $5^m$ for $T\asymp5^m$. At 5 the pole order is $2m+O(1)$ when the cofactor of $5^m$ is prime to 5. Indeed $1-s^2=-(T^2-1)^2(T^2-4)/4$. One may take $T=5^m+1$ with $m$ odd. Its pole has a fixed positive fraction of $H$. The same discrepancy argument at this pole instead of infinity gives the stated torsion and point tests by the first circle mode. The restriction (41) would exclude any actual smaller nontorsion value; the construction of such a violation is not presumed.


### 1.24 A uniform obstruction as the cutoff grows

We can dispense with both the fixed cutoff and the exceptional primes in the mass estimate. Here and in §§1.25–1.28 the fixed family is as in §1.5. Use the standard marking of §1.8. It is available, for example, by using the integral alternating trace pairing with $\mu^{-1}$ on the order lattice and the corresponding component of the fine moduli curve. In the displayed basis the two alternating blocks have elementary divisors one, and right multiplication by one of $\pm\mu/\sqrt6$ is a compatible complex structure. This also follows by evaluating the pairing on that basis and choosing the sign giving positive metric. The involution is the one already used. The data can be carried to $Y$ by the fixed finite base change of §1.5. In this section $q(\alpha)$ is always the positive quadratic form of §1.8. Take $E=aL+bW$ sufficiently very ample that the ideal of the zero section in $X$ is generated after twisting by $E$. This is possible by taking a fixed further power.

**PROVED-FULL [theorem | unchecked | class].** There is one smooth complete intersection $C\subset X$ of two members of $|E|$ over the fixed number field, horizontal and geometrically integral, missing **all** torsion points on **all** geometric fibres in characteristic zero. There is a constant $C_X$ such that, for every algebraic fibre, every $Q$ on $C$ in that fibre, every $P$ with $[u]P=Q$ for any positive integer $u$, over every finite field of definition containing the family data, and every real $T\ge1$,
\[
 \boxed{\ \sum_{v\nmid\infty}\sum_{\substack{j\ge1\\D_{v,j}(P)\le T^2}}
      \frac{\log Nv}{[k:\mathbb Q]\sqrt{D_{v,j}(P)}}\ \le\ C_X T^3 .\ }       \tag{42}
\]
All residue characteristics, ramification indices and depths are included. One can add to the left side, with a change of constant, the quantity
\[
 \frac1{[k:\mathbb Q]}\sum_{\sigma:k\hookrightarrow\mathbb C}
 \sum_{0<q(\alpha)\le 2T}
     \frac{\log^+\!\big(1/\operatorname{dist}_\sigma(\alpha Q,0)\big)}
          {q(\alpha)} .                                                     \tag{43}
\]
The distance uses the flat principal polarization metric. In (43) one uses $Q$, or one may use $P$ at an extra cost $O_X(T\log u)$. The constant in (42) is independent of $u$, the field, the fibre, its height and the cutoff. This is a bound on actual arithmetic points, without any supposition about a global Smith-depth formula or the size of a theta determinant. Its proof is below.

**Consequence for a height test [implication | unchecked | class].** Use this $C$ in §§1.5–1.6. With a single choice of the quadratic constant field and of the projection there are sequences satisfying the degree, minimality, good reduction, branch and height-ratio conclusions there. Along each one, even with a cutoff chosen after seeing the fibre, the mass in (42) is $o(H)$ whenever $T=o(H^{1/3})$. In particular (5) can certify at most $O_X(\sqrt F)$ on these sequences. To see this, use its $n=4\lceil J/Z\rceil$. Any successful choice needs $Z\le C_X n^3$. If $Z\ge F$ then $n$ is bounded, impossible for large $F$. For $1\le Z<F$, $J\le 3F$ and $n\le24F/Z$, so $Z^4\le24^3 C_X F^3$, giving the assertion. A smaller $Z$ gives less than one. The same reasoning applies to W3.7 with its fixed larger multiplier. This prices the loss in this sufficient mechanism only. The actual $m(P)$ is asymptotic to a positive multiple of $F$ at each fixed degree in these sequences.

To keep exact zero of $Z_0$ for a prescribed finite initial range one can still choose the quadratic field as in §1.5. In particular, one may make that range grow along a sequence even at the same degree (10), varying the constant extension of degree two and choosing the Hilbert values afterwards. The constant of (42) does not change. The stronger uniform bound on mass in no way requires ramifying primes. It also does not put the examples on the low-different side of (1).

### 1.25 Heights on a surface and simultaneous avoidance of all torsion

The following explicit slope is useful independently of (42). Degrees, ampleness, and intersections here are geometric in characteristic zero. Let $d=d_\omega$.

**PROVED-FULL [theorem | unchecked | class].** Let $D'\in|aL+bW|$ be a smooth geometrically integral surface, $a,b\ge1$. For all algebraic nontorsion points of its fibres one has
\[
                    h(Q)\ \ge\ \frac{h_{\rm st}(A_y)}{10a^2d}-O_{D',X}(1).
                                                                            \tag{44}
\]
If $D'$ contains no horizontal torsion curve then $10a^2dL-W$ is ample on $D'$ and (44) holds for every point on it. A horizontal torsion curve means one killed by a fixed positive integer in the group scheme. In particular it suffices that $D'$ meet just one geometric fibre in no torsion point. The bound is for a fixed surface and does not bound the additive constant in terms of $a$ alone.

**Null curves.** A complete horizontal curve $B'\subset X$ has $L\cdot B'\ge0$, with equality precisely for a torsion curve. Here are details of the geometric input. On each simply connected open of the complex base take real Betti coordinates $(x_1,x_2,y_1,y_2)$ modulo the period lattice in a symplectic basis, with holomorphic fibre coordinate $z=x+\tau y$. The closed real form $\nu=\sum_i dx_i\wedge dy_i$ glues, has fibre class $c_1(L)$ and is semipositive. Indeed the form in the fibre variables $dz-d\tau\,y=dx+\tau dy$ and their conjugates is the positive polarization form with matrix $(\operatorname{Im}\tau)^{-1}$ and factor $i/2$. These are forms of type $(1,0)$ and $(0,1)$ on the total space, and its null directions are constant Betti directions. To justify equality of classes, $[2]^*$ acts by 4 on both classes, and a class in the kernel of restriction to the fibres in degree two has a filtration with eigenvalues among 1 and 2. This follows immediately from the Leray spectral sequence of the smooth proper map, where the terms of positive base degree have fibre degree zero or one. Thus $[\nu]=c_1(L)$. Integrating on the normalization of $B'$ proves nonnegativity. At zero integral the Betti coordinates are locally constant. The monodromy over this normalization maps to a finite-index subgroup of the uniformizing group as in §1.5. A nonidentity monodromy operator has no eigenvalue 1 on the rational homology representation, since its difference from the identity acts by a nonzero quaternion in the division algebra. A constant Betti vector fixed modulo the lattice by this operator is rational. This proves the claim by continuity, including on the ramification locus of the curve. Vertical curves have positive degree by fibre ampleness.

**No exceptional nontorsion curves of arbitrarily small slope.** On $D'$ the two classes $L,W$ have intersection numbers $(2bd,2ad,0)$ in the order $L^2,LW,W^2$. For a horizontal integral curve $B'$ write $l=L\cdot B'$ and $r=W\cdot B'$. Projection to the span of these two classes in the Hodge index theorem gives
\[
 \frac{lr}{ad}-\frac{br^2}{2a^2d}
                \ \ge\ (B')^2\ \ge\ -al-(b+1)r .                          \tag{45}
\]
Indeed $K_X=\pi^*(K_Y+\omega)$ by invariant differentials. In adjunction on $D'$ the $\deg(B'/Y)\deg K_Y$ term is paid for by Riemann–Hurwitz on the normalization of $B'$ and the genus inequality. This proves the lower bound even for singular $B'$. If $l/r\le b/(4a)$ then $r\le (5+4/b)a^2d\le9a^2d$. Thus either $l=0$ or $l/r>1/(10a^2d)$. The class $L-W/(10a^2d)$ has positive square and positive intersection with an ample class. If there are no torsion curves it is ample by Nakai–Moishezon. In general it is big by surface Riemann–Roch (large negative multiples cannot be effective), so a multiple has a nonzero section. Away from its zero divisor its height is bounded below. On each of the finitely many components which is not a torsion curve its height is bounded below as well by the strictly positive degree just proved, including for vertical components. This proves the geometric height inequality without a remaining unknown exceptional curve.

**Heights over all degrees.** The height of $L$ on $X$ is the fibrewise canonical height up to a bounded function by $[2]$-telescoping. The height of $W$ is $h_{\rm st}$ up to a bounded function, uniformly here even over variable extensions. We justify the integral comparison also needed for (42). At all but finitely many primes use a spread of the entire proper family as an abelian scheme. At an exceptional prime choose the level 3 or 5 invertible at that prime. Over the local integer ring take the closure of the graph of $Y$ in a projective model of $Y$ times a projective compactification of the fine Siegel moduli scheme of this level. Use the quasi-projective fine scheme with polarization, marking and universal family, as in §1.6. The level chosen is prime to the residue characteristic. A root of unity fixed in the level data is already available after the fixed base choice.

This integral closure of the graph (with the reduced structure on the schematic closure, no normalization required) has no point mapping to the boundary. Indeed every closed special point of this integral surface lifts to characteristic zero over a finite local extension. In its two-dimensional local ring choose an element of the maximal ideal outside the finitely many height-one primes over the uniformizer. A height-one component of its zero locus is horizontal. Its closure is proper and quasi-finite over the valuation ring by dimension, hence finite. Normalize to get the desired lift. The lifted generic abelian variety has potentially good reduction by the division-algebra argument of §1.5 and good reduction by its prime-to-residue full level. Its polarization and prime-to-residue level extend to the good model. Thus its image specializes inside the fine scheme, contradicting a boundary value by separatedness. A nonempty closed intersection with the boundary would have a closed point, as required.

We now have over the proper base model the pullback of the universal abelian scheme, which is the good model along every such local point. The Hodge line on it extends the given one. Two model metrics for a fixed line differ by a bounded factor independent of the extension. On a common dominating model this follows by clearing powers of the ground uniformizer in both directions between the lattices. At infinity all metrics in question are smooth over a compact base. This proves the asserted comparison, hence (44).

**The two pencils.** For an ample projective embedding of a variety over a number field, let $\mathscr T$ be a set of algebraic points of bounded absolute height. On an integral surface in the embedding, one can choose a hyperplane section missing $\mathscr T$ on that surface. In fact take two hyperplanes whose common intersection on the surface is finite, of degree bounded by its projective degree. The intersection can avoid the finitely many points of $\mathscr T$ of bounded degree in question, by Northcott and generic choice. Thus its base locus misses $\mathscr T$. On the remaining points the ratio of the two forms has bounded height by the elementary upper inequality for a linear projection. Any parameter of larger height in the pencil works. If the hyperplanes are restrictions from a larger ambient variety, choose the pair generally at the start to ensure the additional nonempty open Bertini conditions on a general member. The construction uses only that the ground number field is infinite and contains parameters of unbounded height.

First do this on one fixed algebraic fibre of $X$, where torsion has bounded height. One may use a fibre over the ground field after a fixed finite extension. Choose the resulting smooth geometrically integral surface $D'$ as above. A horizontal torsion curve would meet that fibre in torsion by properness, which is impossible. Thus $L|_{D'}$ itself is ample and all torsion points on $D'$ have bounded $E$-height by the canonical height comparison and ampleness. Apply the same pencil argument on $D'$ to obtain a second hyperplane cutting out the required smooth geometrically integral $C$. It is horizontal by (9). This proves simultaneous avoidance, retaining all degrees from §1.5.

**Witnesses and small parameters.** The first pencil gives surfaces on which (44) applies to all points, and the resulting $C$ carries nontorsion points on every fibre. A surface containing the zero section cannot have the ampleness conclusion, since the proposed integral line then has degree $-d$ there. Such surfaces exist in sufficiently high powers of $E$: impose the zero section, use generation of its ideal and general smoothness outside it, and use generation of its rank-two conormal bundle with the twist to avoid simultaneous derivative zeros along that one-dimensional section. Connectedness follows by ampleness. At the numerical edge $a=b=d=1$, (45) bounds $r$ by 9 in the small-slope case, so $l=1$ still gives $l/r\ge1/9>1/10$. This checks the numerical inequality without presupposing a fine curve of Hodge degree one.

### 1.26 One endomorphism at a time, with no point-field price

For a point $R$ on a good fibre over $k$ put
\[
  I(R)=\sum_{v\nmid\infty}\frac{\log Nv}{[k:\mathbb Q]}
                  \max\{j:R\equiv0\bmod\pi_v^j\}
       +\frac1{[k:\mathbb Q]}\sum_\sigma
                        \log^+\!\big(1/\operatorname{dist}_\sigma(R,0)\big).
\]
The maximum includes zero. Use the actual good model and take $R\ne0$. This quantity is invariant under extending $k$, since depths scale by ramification. We claim that for $Q\in C$ as in §1.24,
\[
                      I(\alpha Q)\ll_X q(\alpha)^2\qquad(0\ne\alpha\in\mathcal O).
                                                                             \tag{46}
\]
The notation $\ll_X$ includes the fixed choices of $E,C$ and the family. Here the ratio to the height of the base point matters. A bound using that height in the right side would lose the application.

**Integral distance to the zero section.** Use the embedding by $E$ and fixed linear forms $l_i$ generating the twisted ideal of the zero section. For a projective coordinate vector $z$ of any algebraic point $R\in X$, let $\rho_v(R)=\max_i|l_i(z)|_v/\max_j|z_j|_v$ with absolute values extending the rational ones. Write $b_v=[k_v:\mathbb Q_v]/[k:\mathbb Q]$ as in §1.13. Then
\[
                         I(R)\ \le\ \sum_v b_v\log^+(1/\rho_v(R))+O_X(1).
                                                                             \tag{47}
\]
At infinity the fixed sections vanish at zero and have bounded derivatives along fibres on a compact manifold, in unit local frames. At finite places of the spread the same vanishing gives $\rho_v\le |\pi_v|_v^j$ for congruence through depth $j$, using primitive coordinates. For an exceptional prime $p$ use the abelian scheme on the graph model of §1.25. On each of finitely many affine charts, the coordinate map on the generic fibre can be represented by finitely many tuples of regular functions after clearing powers of $p$. Indeed trivialize the line on principal opens of the generic affine and multiply the coordinate tuple on each by a sufficient power of the corresponding denominator. These tuples have no simultaneous base point on the generic chart, so the ideal of all entries contains $p^c$ for a fixed $c$. They satisfy the projective cross-relations, and every $l_i$ on every tuple vanishes along the zero section by flatness, after also clearing the fixed denominators of the forms. On the chart of a reduction use a tuple of maximum entry size at least $p^{-c}$. This gives $\rho_v\le p^{c'}|\pi_v|_v^j$ with $c'$ fixed, including when reduction lands on an exceptional divisor of the base. Taking logs proves (47). No pointwise choice of local coordinates contributes to the constant.

**An interpolation determinant.** On $C$ let $H_0=E|_C$, $M=\alpha^*E|_C$ and $d'=\deg M=O_X(q(\alpha))$ by (9) and $q(\alpha)\ge1$. The sections $l_i(\alpha Q)$ of $M$ have no common zero, since $\ker\alpha$ consists of torsion. Two general linear combinations have no common zero either, by avoiding the zeros of the first one. Take $m=O_X(q(\alpha))$ positive so that $m\deg H_0-d'>2g_C-2$ and the restrictions of degree-$m$ homogeneous polynomials span $H^0(C,mH_0)$. The latter holds for $m$ beyond a fixed threshold by Serre vanishing on the ideal of the fixed curve. Tensoring the base-point-free pencil sequence by $mH_0$ gives the surjection onto $H^0(C,M+mH_0)$ since $H^1(C,mH_0-M)=0$.

Thus a basis of the latter space, of size $r=O_X(q(\alpha))$, may be chosen among
\[
                  l_i(\alpha Q)\,z(Q)^\nu,\qquad |\nu|=m .               \tag{48}
\]
Here $z(Q)$ are the fixed embedding coordinates. Choose $r$ algebraic points $Q_j$ giving a nonsingular evaluation matrix $A$ of this basis, all with $h_E(Q_j)=O_X(1)$. Indeed a fixed nonconstant function on $C$ has infinitely many preimages of roots of unity in total, of bounded height by ampleness of its pullback line. They are Zariski dense on the curve. Successively choose outside the zeros of a surviving nonzero section. The image heights satisfy
\[
                          h_E(\alpha Q_j)=O_X(q(\alpha)).
\]
For this, the base height is bounded, and the height for $L$ is canonical up to $O_X(1)$. The four fixed basis endomorphisms applied to $Q_j$ have bounded heights by functorial upper bounds on the complete variety. Cauchy–Schwarz in the canonical pairing then gives the stated quadratic dependence. No rationality degrees of the $Q_j$ are used.

Over a common number field choose homogeneous lifts $z(Q_j),z(\alpha Q_j)$ to write $A$. At each place divide the $j$-th row by local scalars of absolute values $\|z(Q_j)\|_v^m\|z(\alpha Q_j)\|_v$, with maximum norms. Denote the resulting matrix by $A_v$. For the target $Q$ use the same normalization. Pick a column $z_i(\alpha Q)z(Q)^\nu$ of unit absolute value at the target, using **all** coordinate sections in this choice. This column is a global linear combination of (48). Evaluate that relation at the $Q_j$ and apply Cramer's rule. The same coefficients still work at $Q$ because (48) is a basis of sections. This gives
\[
                 |\det A_v|_v\ \le\ c_v^r\, (r!)^{\mathbf1_{v\mid\infty}}
                                     \rho_v(\alpha Q).
\]
Here $c_v\ge1$ bounds the fixed forms on unit coordinate vectors, equals 1 almost everywhere, and $\sum b_v\log c_v=O_X(1)$. The inequality follows by summing the $r$ cofactor expansions for the chosen column, or expanding by that column along the target row after elimination. At an infinite place the direct sum of $r$ replacement determinants allows the extra factor $r$, which can be absorbed in $c_v^r$ by doubling $c_v$. The same bound with $\rho_v$ replaced by 1 follows from the original determinant. The product formula now gives
\[
 \begin{split}
 \sum_v b_v \log^+(1/\rho_v(\alpha Q))
 &\le \sum_j \big(mh_E(Q_j)+h_E(\alpha Q_j)\big)+O_X(r\log(2r))\\
 &\ll_X q(\alpha)^2 .
 \end{split}
\]
Indeed the height sum is exactly $-\sum b_v\log|\det A_v|_v$ with the fixed projective heights. This proves (46). In particular no height bound on the coefficients of polynomial representatives for the endomorphisms, or arithmetic Bézout estimate for a moving curve, is required.

### 1.27 Summing over the actual annihilators

First take $u=1$. For any place and depth in (42), §1.11 gives the left ideal of that congruence, of index $s^2=D_{v,j}$. The index argument and the short-generator argument in §1.10 hold for the integral order without a splitting requirement at the residue prime. There is a generator $\alpha$ with
\[
                    1\le |\operatorname{Nrd}\alpha|=s\le q(\alpha)<2s .
\]
Assign that depth to one such generator. Summing over the (possibly quite different) choices, then using (46), gives
\[
  M(T)\ \le\ \sum_{0<q(\alpha)\le2T}2I(\alpha Q)/q(\alpha)
          \ \ll_X\ \sum_{0<q(\alpha)\le2T}q(\alpha)\ \ll_X\ T^3 .           \tag{49}
\]
The last estimate uses fixed dimension four and positive definiteness. In fact the finite depths and (43) fit into this same sum. For $[u]P=Q$, the reduction image for $P$ maps onto that of $Q$ at each depth. This can only decrease the summand for $P$, including its cutoff. At infinity $\operatorname{dist}(\alpha Q,0)\le u\operatorname{dist}(\alpha P,0)$; the sum of $1/q(\alpha)$ over the indicated ball is $O_X(T)$ by dyadic summation. This proves (42)–(43).

For example, at $T=1$ the only possible finite contribution is exact formal intersection with zero, and the generator 1 works. A nonzero 2-torsion point would give infinite mass already at $T=4$ since the whole orbit has at most 16 values at every depth. This explains the need for simultaneous avoidance. The irreducible specializations of §1.5 give actual nontorsion examples of (42) for every $u$, and the case $u=2$ already gives fourfold height dilution on the same fixed curve. If the hypothesis on $C$ is dropped, even the $T=1$ uniform bound fails among nontorsion points. On a fixed simple fibre with good reduction at an unramified place, take an algebraic nontorsion point of positive formal depth as in §1.12 and multiply by successive powers of the residue characteristic. The depth grows without bound.

At places of residue characteristic at least 5, (14) gives the following additional consequence on the same examples, with $4\mid n$:
\[
 \frac1{n^2}\sum_{v:\ p_v\ge5}w_v\lambda_v(n)\ \le\ 2n M(2n)
                                                             \ \ll_X n^4. \tag{50}
\]
Thus even ideal lengths from **all** short rows remain $o(H)$ for $n=o(H^{1/4})$. In contrast for fixed $n$ one can realize the positive main term (12) in individual square minors. In particular a large contribution at pairwise distinct reductions is an actual obstruction to interpreting a single global determinant as a common local one.

### 1.28 Pricing the parameter and the minimal marked field in (1)

Here the fixed radicals of (8) are **not** adjoined. Start with a geometrically simple surface in the maximal-order compatible principally polarized family of discriminant six. Let $t$ be the algebraic coordinate of *R4 (51)–(53)* *(private archive)*, $k_0=\mathbb Q(t)$, $d_0=[k_0:\mathbb Q]$, $h_t=h(t)$. In particular $t=1+27j_6/16$ in the algebraic Igusa convention, $t\ne0,1,\infty$. Let $K$ be the minimal field of the full level-15 principally polarized Zarhin variety $B$ on $A^4\times(A^\vee)^4$. Put $M_0=4\cdot15^{16}$. At $v\mid p>5$ of $k_0$, use $(m_v,c_v)=(2,v(t))$ at a zero of $t$, $(4,v(t-1))$ at a zero of $t-1$, $(6,-v(t))$ at a pole of $t$, and $(1,0)$ elsewhere. Define
\[
          R_\triangle(t)=\frac1{d_0}\sum_{v\mid p>5}
                     \left(1-\frac{\gcd(m_v,c_v)}{m_v}\right)\log Nv .
                                                                             \tag{51}
\]
The weighted support vanishes exactly when all the indicated contact orders are divisible by their branch orders. In particular it may be zero for arbitrarily large $h_t$, including at actual minimal marked fields by §1.5.

**PROVED-FULL [theorem | unchecked | class].** The following prices hold with the product-area convention and for every choice of the indicated marking:
\[
 \begin{split}
 &k_0\subset K,\quad [K:k_0]\le M_0,\quad s_K=0,\quad
       0\le\delta_K-\delta_{k_0}-R_\triangle(t)<140,\\
 & h_t\le24h_{\rm st}(A)+150,\qquad
   h_{\rm st}(A)\le h_t/2+12,\qquad h_{\rm st}(B)=8h_{\rm st}(A).
 \end{split}                                                                \tag{52}
\]
Consequently (1) on these sources implies
\[
          1+h_t\ \le\ 2^{70000} C_g(2d_0)^{1000}
                          (1+\delta_{k_0}+R_\triangle(t)) .               \tag{53}
\]
Conversely (53) with the coefficient $2^{70000}C_g$ replaced by any $C\ge1$ gives (1) on those sources with coefficient $100 C$. Both reductions are pointwise. In particular on the subfamily with a prescribed $P\in A(K)$ they apply without enlarging $K$ by a point field. There is no assertion that the Mordell–Weil group over the minimal field has positive rank for every parameter.

The preceding comparison is an exact way of stating the remaining arithmetic obstacle. In all degrees (1) would imply a weak ABC height estimate, with exponent 1000 on degree, on every simple parameter: the unweighted radical of $(t,1-t,1)$ already dominates (51). Even restricted to rational parameters it gives $h_t\ll 1+\log\operatorname{rad}(a b(a-b))$ for $t=a/b$ in lowest terms. Only finitely many rational parameters fail simplicity, by the CM argument of R4 §1.17 or the rational CM list of Baba–Granath. Extending that last implication over the finite exceptions changes the implicit constant. Conversely the **unweighted** weak ABC statement by itself does not give the saving from divisibility in (51) by this comparison. In particular the test where (51) vanishes asks just for a priced height against the different of $\mathbb Q(t)$, even though the unweighted radical may be large.

### 1.29 Recovering branch cross-ratios at level two

We supply details for the less immediate height direction in (52). The principal theta curve is smooth of genus two by simplicity. Choose a symmetric representative $\Theta$ and mark its six fixed points $W_i$ for inversion, which are Weierstrass points by §1.9. Use the line $L=\mathcal O(\Theta)$ rigidified. Work over a finite extension giving good reduction, these data and all 2-torsion, permissible for a stable height bound. Restriction gives a surjection
\[
                 H^0(A,2L)\longrightarrow H^0(\Theta,2K_\Theta)
\]
by the sequence with kernel $H^0(A,L)$, vanishing of $H^1(A,L)$ and adjunction. The kernel is generated in $H^0(A,2L)$ by the square of the theta section. The right space has dimension three and consists of the pullbacks of the quadratics on the hyperelliptic line, since the double cover is canonical. For any distinct triple of $W_i$, append any fixed $U\in A[2]\setminus\Theta$ as fourth evaluation. This determinant $D_{ijk}$ is nonzero. In local scalar bases it is a common factor times three row factors times the Vandermonde determinant of the three branch parameters. This follows by taking lifts of a basis on the right and the kernel generator and expanding in the latter column. Homogeneous brackets $[ij]$ on the projective line give the same formula at infinity.

For distinct $i,j,k,l$ and a fifth index $o$, the ratio of $D_{ijo}D_{klo}$ to $D_{iko}D_{jlo}$ gives $[ij][kl]/([ik][jl])$ up to sign. The two products are sections of exactly the same adelic line, since every row occurs with the same multiplicity. All permutations are allowed. At finite places both sections are integral on the actual good model, even above 2. At infinity repeat §1.2 with $n=2$, on the ball of squared radius $1/(2\pi)$, still embedded by (4). The radial integral is now $(1-2/e_{\rm nat})/n^2>1/(4n^2)$, so every row norm is at most 4. With probability Haar norm the slope for this $n$ is $-h_{\rm st}(A)/2-\log\pi$. All the row heights vanish by torsion. Thus the height of each branch cross-ratio $z$ satisfies
\[
                       h(z)\le 4h_{\rm st}(A)+8\log(4\pi).               \tag{54}
\]
Indeed the normalized Arakelov degree of the common line is minus eight times the slope. Add the logs of the maximum of the two local section norms, nonpositive at every finite place and at most $8\log4$ at every embedding. This identity follows by choosing any rational frame of the common line and applying the product formula. No inverse bound at a bad residue characteristic for a particular determinant is being assumed.

**An elementary invariant.** For a binary sextic $f$ with coefficients $c_i$ of $X^{6-i}Z^i$, put
\[
                I(f)=\sum_{i=0}^6(-1)^i c_i c_{6-i}/\binom6i .
\]
The quantity $I(f)^5/\operatorname{disc} f$ is invariant under scaling and projective coordinate changes. Indeed $I$ pairs the two symmetric tensors by six alternating brackets, of weight $\det^6$, whereas the discriminant has weight $\det^{30}$ by its product of squared root brackets. Use [Baba–Granath, Proposition 3.6 and Theorem 3.14](https://doi.org/10.4153/CJM-2008-033-7) in the scaled family of R4 (53):
\[
 \begin{split}
  f(x)&=-4(x^6-21x^4-21x^2+1)+3s(x^6+9x^4-9x^2-1)
                                    +2u x(3x^4-2x^2+3),\\
  s^2&=-6j_6=-32(t-1)/9,\quad u^2=9s^2-32=-32t,\\
  I(f)&=(1152/5)(6-s^2),\qquad \operatorname{disc}f=2^{39}3^{12}s^6 .
 \end{split}                                                               \tag{55}
\]
The last identities follow by substitution and the Sylvester determinant. With the binary discriminant convention differing by sign the only change in the next expression is a sign. We get $I(f)^5/\operatorname{disc} f=-(1+j_6)^5/(12500j_6^3)$.

Now take the same branch set in coordinates $\infty,0,1,z_1,z_2,z_3$, using cross-ratios in (54), and form $f_0=XZ(X-Z)\prod (X-z_i Z)$. Its projective height is at most $12h_{\rm st}+24\log(4\pi)+4\log2<12h_{\rm st}+64$. The invariant has height at most $10h(f_0)+52$. To see this use the homogeneous pair $((60 I)^5,60^5\operatorname{disc})$, integral of degree ten. The coefficient sums are bounded by $420^5$ and $60^5\cdot 11!\cdot 6^6$, respectively, using the discriminant determinant before dividing out the leading coefficient. These estimates also hold after specializing the leading coefficient to zero in the resulting polynomial. At every finite place the pair $((1+j_6)^5,j_6^3)$ has maximum norm $\max(1,|j_6|)^5$. At infinity it is at least $2^{-5}$ times this value by separating $|1+j_6|\ge\max(1,|j_6|)/2$ and its complement. Thus
\[
               5h(j_6)\le 10h(f_0)+52+\log12500+5\log2 .
\]
Use $h(t)\le h(j_6)+\log54$ to conclude the first height inequality in (52).

For the opposite direction the projective height of (55) is at most $(h_t+\log288)/2+\log111$. The elementary Jacobian estimate *R4 (41)* *(private archive)* adds at most 4. Briefly, at a finite place take two distinct integral residue values where $f$ attains the minimum coefficient valuation $a_v$ over an unramified extension. The charts $x=c+4t'$, $y=\sqrt{f(c)}(1+2z')$ have smooth parameter $t'$ at zero using $z'^2+z'=(f(c+4t')/f(c)-1)/4$. The Néron mapping property and the unit Vandermonde give valuation at least $a_v/2-v(2)$ on each coefficient of any integral differential in the basis $dx/(2y),x\,dx/(2y)$. At infinity restrict the area integral to the two sheets over the unit disk, with $|y|^2\le7\max|c_i|$. For that basis the squared top norm is at least $(\pi/(14\max|c_i|))^2/2$ by orthogonality of $1,x$ on the disk. These two estimates give $h_{\rm st}\le h(f)+2\log2+\log(14/\pi)+(\log2)/2<h(f)+4$ by the projective height formula. This yields $h_t/2+12$. The product and dual height rules give the last equality of (52), here also by the intrinsic principal polarization of $A$.

### 1.30 The degree and every ramification index outside 30

**The field.** Let $y$ mark the compatible principally polarized surface, the given order action and a full level 15. The field $k(y)$ of this fine point is exactly $K$. One direction follows from the projector argument in §1.5. The projector gives $A$, with its compatible polarization, all geometric endomorphisms and all 15-torsion points defined over $K$. Conversely over $k(y)$ form the specified product. Its geometric principal polarization, even if different from the product one, is defined there because it is the product polarization composed with an endomorphism and all endomorphisms descend by the level argument. All its 15-torsion is rational, so the marking descends too. This proves equality. The order-marked coarse cover has degree four by [Chen §2.1](https://arxiv.org/abs/2511.07814v1) and the Atkin–Lehner description, and the number of choices of level is at most $15^{16}$ by specifying four images. The marked surface and the product have good reduction everywhere by §1.5.

**Inertia on the level, including the sign.** At a place of $k_0$ above $p>5$ we prove that $y$ is unramified precisely when $m_v\mid c_v$. The same statement holds with orders in any local extension. The geometric polarized automorphisms of this simple source are just $\{\pm1\}$. Indeed its endomorphism algebra is the division algebra by the four-dimensional rational representation, and a polarized unit has reduced norm $\pm1$. In norm one it commutes with $\mu$, so is a root of unity in $\mathbb Q(\sqrt{-6})$. In norm minus one it anticommutes with $\mu$, hence has trace zero and square one, impossible for a nonscalar in a division algebra. We use this assertion for the source polarization only.

An odd order at any branch moves the order-marked coarse point by inertia. The conic in [Baba–Granath, Theorem 3.10 and Corollary 3.11](https://doi.org/10.4153/CJM-2008-033-7) has lifted coordinates $[4:3\sqrt{j_6}:\sqrt{-(27j_6+16)}]$ in the indicated coordinate convention. The reciprocal ambiguity in the analytic parameter does not change the two square classes generated over a maximal unramified extension, as explained at *R4 L 1063-1067* *(private archive)*. In particular in all even cases the coarse order mark is fixed, and (55) is defined over the maximal unramified extension. The two square roots used to write (55) need not generate the order-mark field globally.

Use this equation locally, transported by any polarized identification with the source. The inertia action then commutes with the order on the Jacobian since the coarse marked point is fixed and the polarized automorphisms are central. Its image on the 2-adic Tate space is finite by potential good reduction, and lies in the centralizer, the opposite division algebra at 2. Trivial action on 2-torsion therefore forces action by signs: the square of any element in $1+2M_4(\mathbb Z_2)$ belongs to the torsion-free subgroup $1+4M_4(\mathbb Z_2)$, and a division algebra has no nontrivial solutions of $x^2=1$ other than the two scalars. These same signs act on 15-torsion. Indeed after a finite normal extension giving good reduction the inertia actions on the prime-to-$p$ Tate modules are induced by the same special-fibre automorphism by functoriality of the good model, detected faithfully on the 2-adic module. A sign acts trivially on the **isomorphism class** with level. Conversely if the level point is inertia-invariant, the actions on 15-torsion are signs up to the two polarized automorphisms. After dividing by the corresponding sign, finite inertia acts through the level-3 congruence kernel, hence trivially on the 3-adic representation and therefore trivially on 2-torsion. This proves the required equivalence. It avoids charging a possibly ramified quadratic twist.

**The roots.** The action on 2-torsion is faithful on the permutation of the six roots in the hyperelliptic line, by the description of nonzero 2-torsion by pairs of branch points. A unit $s$ in (55) gives six distinct reductions on the projective line by the discriminant, including when the leading coefficient vanishes. If $a'=v(s)>0$, use $r^2=-2$ and $u_0=4r$ with $v(u-u_0)=2a'$. Write $f=-4A_0+3sB_0+2uC_0$ using the three polynomials in (55). Then
\[
       -4A_0+2u_0C_0=-4d(x)^3,\qquad
       B_0=(x^2-1)d(x)d(-x),\qquad d(x)=x^2-2rx+1 .
\]
The roots of $d$ are distinct units, with the other two factors of $B_0$ units there since $p>5$. In the Taylor expansion at either root the orders at degrees $0,1,2,3$ are at least $2a'$, exactly $a'$, at least $a'$ and zero. For odd $a'$ the Newton slope $-a'/2$ of length two forces ramification. For even $a'$ rescale by a uniformizer to order $a'/2$ in the translated variable and divide out order $3a'/2$. The residual cubic has a unit linear coefficient and no quadratic or constant coefficient, so splits simply over the algebraically closed residue field. This accounts for all six roots over the maximal unramified extension. This case uses $c_v=2a'$ at the branch 1.

For $a'=v(1/s)>0$, write $u/s=3\epsilon+O(1/s^2)$, $\epsilon=\pm1$. Then $f/s=3(x^2+2\epsilon x-1)^3-4A_0/s+O(1/s^2)$. At either root of the quadratic, $A_0=-16x^2(x^2+1)$ is a unit, and the quadratic has unit discriminant. The slope of length three is $-a'/3$, which gives ramification when $3\nmid a'$. Otherwise rescaling by order $a'/3$ gives a residual cubic consisting of its cubic term and a nonzero constant, again with simple roots. Here $c_v=2a'$ at infinity. These calculations recover both directions of the test, beyond the one-sided uses in R4.

**The local price.** For each place of $K$ over $v$ put $e_0=m_v/\gcd(m_v,c_v)$. This divides the ramification index since the test applied over the field of $y$ must give divisibility. On the other hand over the maximal unramified base adjoin an $e_0$-th root of a uniformizer. All resulting orders now pass the test. The extension is tame of degree $e_0$, so the index of the inertia stabilizer of $y$ is at most $e_0$. This proves equality. The normalized contribution of $v$ to the relative different is exactly $(1-1/e_0)\log Nv/d_0$, by summing the tame different exponents $e_0-1$ over all prolongations. This argument does not need global normality.

At $p=2,3,5$ use the different bound $e-1+v_w(e)$ in integral units of the upper field, obtained from the derivative of an Eisenstein uniformizer polynomial over the unramified part. The top derivative term has order $e-1+v_w(e)$ and the other nonzero derivative terms have distinct orders modulo $e$. Thus after absolute normalization the total extra contribution is at most $\log30+3\log M_0<140$. This proves (52). To deduce (53), use $1+h_t\le151(1+h_{\rm st}(B)^+)$, $[K:\mathbb Q]\le M_0d_0$, and $151\cdot141M_0^{1000}<2^{70000}$. In the other direction $1+h_{\rm st}(B)^+\le97(1+h_t)$ suffices. These comparisons are of numerical conditions, independently of a transfer from (1) to the three clauses of Row 25.

**Witnesses.** At $t=2$ the weighted support is zero. For $t=7$ it is $(\log7)/2$. Both are simple. At $t=2$ the reductions of (55) at 73 and 97 have Frobenius polynomials $(X^2-cX+p)^2$ with $|c|=3,9$, respectively. At $t=7$ use 79 and 127 with $|c|=11,21$. Over each indicated residue field the square roots in (55) exist, and the discriminant is a unit. The two respective pairs of ordinary Frobenius field square classes are $(-283,-307)$ and $(-195,-67)$. By the finite-field isogeny theorem each special fibre is geometrically isogenous to the square of the ordinary elliptic curve of that trace, so its geometric endomorphism algebra is a matrix algebra with the indicated center. A nonsimple source would have geometric endomorphism algebra $M_2$ of a single imaginary quadratic field by §1.5, mapping injectively into both algebras of the same dimension. This is impossible. These examples need no assumption about rank over the marked field. The $r=1$ sequences of §1.24 supply simultaneous rank and zero-support witnesses. At a branch of order six the indices for input orders $1,2,3,6$ are respectively $6,3,2,1$. Order two there is excluded by the unramified test despite its evenness. A CM branch point itself is outside the stated simple class.

### 1.31 Even the restricted ground-field price implies a weak Szpiro inequality

The absence of a point from (1) raises an issue with simply applying §1.28 backwards. An arbitrary parameter need not give positive rank over the marked field. We can force a nontorsion point, minimality, no branch support, and (42) all at once in the reverse implication. There is **no degree-exponent loss**. One fixed branched map suffices.

Write $R_F^{3,2}(x)$ for the following weighted radical of $x\in F\setminus\{0,1\}$, in the normalization of (51). Give each pole weight 1, a zero of order prime to 3 weight $2/3$, and a zero of $1-x$ of odd order weight $1/2$. Other places have weight zero. Sum the weights times $\log Nv/[F:\mathbb Q]$ at all finite places, using integer orders in $F$. Let $\epsilon>0$ and a finite cutoff $T_0\ge4$ be fixed arbitrarily.

**PROVED-FULL [implication | unchecked | class].** There is a fixed horizontal curve of pointed discriminant-six QM surfaces with the following property. Restrict (1) just to its geometrically simple fibres satisfying
\[
 \begin{gathered}
 k=K=\mathbb Q(t),\qquad A/k\text{ everywhere good with full action and level }15,
 \qquad P\in A(k),\quad 0<m(P)\le h(P)<\epsilon H,\\
 R_\triangle(t)=0,\qquad Z_0(n)=0\ (4\le n\le T_0),\qquad
                            M(T)\le C_X T^3\ (T\ge1).
 \end{gathered}                                                              \tag{56}
\]
Here $P$ is the tautological point on that curve. The whole sum R4 (51) vanishes as well. If (1) holds on just these inputs with some $C_g\ge1$, then for every number field $F$ of degree $D$ and every $x\in F\setminus\{0,1\}$,
\[
       \boxed{\quad 1+h(x)\ \ll_{\epsilon,T_0,X}\ C_g(2D)^{1000}
                               \big(1+\delta_F+R_F^{3,2}(x)\big).\quad}    \tag{57}
\]
One may restrict to sufficiently large heights in (56), with the cutoff included in the implicit constant. The constant is not numerically evaluated. The implication does not use UV, TV or an ABC estimate. It is an obstruction to this proposed route to Row 25. It does not establish (1) or an implication from Row 25 itself to ABC.

**Choice of curve.** Choose $C$ from §1.24. Take $u$ so large that $2b/(au^2)<\epsilon/2$, then $C_u=[u]^{-1}C$ as in §1.5. Take the single fixed quadratic constant extension there for $T_0$. Denote the resulting smooth complete curve, regarded over $\mathbb Q$ with its full field of constants, by $Z$. It is integral over $\mathbb Q$, though it need not be geometrically integral over $\mathbb Q$. The finite coordinate $t:Z\to\mathbb P^1$ is unchanged. All geometric fibres of the family above $Z$ have the good reduction assertion over the field of the point, by full level. The tautological section is everywhere nontorsion. In (11) the limit holds over all algebraic points on this fixed curve as $h(t)$ tends to infinity, with no restriction on degrees, by the height comparison of §1.25 and the ratio of degrees on a complete curve. Thus the height condition holds for all sufficiently large $h(t)$. Whenever $\kappa(z)=\mathbb Q(t(z))$, minimality is as in §1.5. The same field equality puts the radicals in (8) and the fixed ramified constant field in $K$, proving both assertions on zero support as in §§1.5–1.6. This uses neither additional ramification in the point field nor a different curve for each input degree.

### 1.32 A Belyi map forcing equality of residue fields

**PROVED-FULL [theorem | unchecked | class].** Let $Z/\mathbb Q$ be a smooth integral projective curve, possibly with nontrivial constants, and $t:Z\to\mathbb P^1$ a finite map of degree greater than one. There is a fixed finite map $f:Z\to\mathbb P^1$ over $\mathbb Q$, branched only over $0,1,\infty$, all indices over $0$ equal to 3 and all indices over $1$ equal to 2, such that for every algebraic $x$ of sufficiently large absolute logarithmic height some point $z$ over $x$ satisfies
\[
                       \kappa(z)=\mathbb Q(t(z)).                          \tag{58}
\]
We use the residue fields inside an algebraic closure after choosing an embedding of the point. In particular $\mathbb Q(x)\subseteq\kappa(z)$ and $[\kappa(z):\mathbb Q(x)]\le\deg f$. The word “some” is important. The claim does not require irreducibility of the whole fibre of $f$ over the input field.

**Choose unequal pole orders.** There is a closed point $z_*$ over a finite closed value $t_*$ of $t$, with $\kappa(z_*)=\mathbb Q(t_*)$ and the whole fibre unramified. Take a primitive element of $\mathbb Q(Z)$ over $\mathbb Q(t)$ that is nonconstant, adding a rational multiple of $t$ if necessary. It gives a second finite map birational together with $t$. Outside finitely many exceptions on the image this pair is an isomorphism onto its image. Take a point above a rational value of the second map avoiding the exceptions, the branch fibres of $t$ and its poles. This proves the assertion without a Hilbert irreducibility estimate.

Call the reduced complement of $z_*$ in $t^{-1}(t_*)$ the divisor $D_*$. Geometrically over any one conjugate of $t_*$ there is just one distinguished point and all other points lie in $D_*$. By Riemann–Roch choose a function with polar divisor $a z_*+2aD_*$ for a sufficiently large fixed integer $a$. Indeed this divisor has large degree on every geometric component. Avoid the finitely many proper linear subspaces where one leading term vanishes. Equivalently work over the field of constants.

Postcompose the function with a rational polynomial to obtain a Belyi map $g$. Here is the polynomial construction. Take the Galois-stable finite set of finite branch values. If it has $n>0$ nonrational values, apply the monic rational polynomial with just those $n$ roots. Add its finite critical values to the new set. There are now at most $n-1$ nonrational entries. Once the set is rational, move it affinely into $[0,1]$, including the endpoints in the target set. For an interior member $r=a'/(a'+b')$ use the polynomial
\[
              U\longmapsto U^{a'}(1-U)^{b'}\big/
                                      \big(r^{a'}(1-r)^{b'}\big)
\]
with positive integral $a',b'$. The image stays in that interval, the two endpoints coincide, the interior member goes to 1 and the critical values are among 0 and 1. This decreases the size until just the endpoints remain. All maps used are polynomials, so the ratio of pole orders has been preserved.

Finally take
\[
  f=J(g),\qquad J(u)=\frac{4(1-u+u^2)^3}{27u^2(1-u)^2},\qquad
          J(u)-1=\frac{(u+1)^2(u-2)^2(2u-1)^2}{27u^2(1-u)^2}.             \tag{59}
\]
The first map $g$ is unramified over the zeros of $J$ and $J-1$ since $0,1,\infty$ all go to infinity. The three displayed fibres of $J$ account for the full ramification by Riemann–Hurwitz. Thus $f$ has the asserted indices. For some $b>0$ it has a pole of order $b$ at the distinguished point and of order $2b$ at every other point over $t_*$. Extra poles away from that fibre will cause no trouble.

**Use a largest local absolute value.** At each place of $\mathbb Q$ choose one geometric value of $t_*$ and a local coordinate $T=t-t_*$ on each sheet there. These sheets are disjoint by étaleness. At the distinguished point $f$ is a unit times $T^{-b}$ and at every other sheet it is a unit times $T^{-2b}$. For all but a fixed finite set of places these statements hold on open residue disks with absolute value one for the units, by spreading over a fixed field splitting the fibre, inverting the finitely many primes of collisions, bad models and nonunit leading terms, and including those dividing $2b$. At other places they hold on sufficiently small neighborhoods with bounded logarithmic errors. The charts and bounds are independent of the degree of $x$.

Every sufficiently large local target for $f$ has a preimage in the distinguished neighborhood. At an ordinary finite place the condition is just absolute value $>1$. Indeed in the étale coordinate the unit has a $b$-th root on the disk by Hensel's lemma after choosing the corresponding residue root. The resulting change of coordinate has unit linear term and takes the disk onto itself. At any fixed exceptional place use the convergent root and inverse series on sufficiently small neighborhoods in characteristic zero. All points obtained over local algebraic closures are algebraic over the input number field since the fibres are finite. Over a sufficiently small neighborhood of $t_*$ these are all the sheets of $t$ by étaleness and degree.

At one place let $X_v=\max_\sigma\log^+|\sigma x|_v$. If large enough (just positive at ordinary places), use a conjugate realizing it and lift by $f$ in the distinguished sheet. Failure of (58) produces a distinct conjugate of this point fixing $t$, hence on one of the other sheets with the same $T$. Its $f$-value is a conjugate $x'$ of $x$, so
\[
                    X_v\ \ge\ \log|x'|_v=2X_v+O_v(1).                   \tag{60}
\]
Outside the fixed exceptional set the error is zero. Thus failure for every lift bounds every $X_v$ by a fixed constant, zero almost everywhere. Since $h(x)\le\sum_v X_v$ with rational places in this last sum, this proves (58). Conjugating a successful lift gives one over the original $x$.

**Small case and exclusion.** On $\mathbb P^1_z$ take $t=z+1/z$, with distinguished point $0$ over infinity (equivalently invert the target coordinate to move this value to zero). The function $z^2+1/z$ has pole orders 1 and 2 on the two sheets. Over a place where the leading terms have unit norm, if $|z|<1$ then $|z^2+1/z|=|z|^{-1}$ and the other sheet gives $|z|^{-2}$, exactly the factor in (60) before the postcomposition. With equal pole orders the conclusion can fail: take $g=t$ and $f=J(t)$ in (59). For negative rational primes $x=-p$, no preimage under $J$ is real. To see a failure of (58) unconditionally on infinitely many inputs, instead take $f=J(t)$ with $x$ rational in an irreducible degree-12 fibre of this composite, by Hilbert irreducibility. Then the residue degree upstairs is 12 and that of $t$ is only 6. The same example retains the indices 3 and 2. Thus unequal pole orders have a concrete use beyond the ramification requirements.

### 1.33 The different of the selected lift and the CM alternative

Apply §1.32 to the fixed $Z$ of §1.31 and put $k=\kappa(z)$. Even when $F$ is larger than $\mathbb Q(x)$, for $c$ depending only on the fixed map and curve we have
\[
 [k:\mathbb Q]\le cD,\qquad
 \delta_k\le\delta_{Fk}\le\delta_F+R_F^{3,2}(x)+O_Z(1),\qquad
 h(x)\le c(1+h_t).                                                         \tag{61}
\]
Indeed outside a fixed finite set of rational primes the map is finite étale over the complement of $0,1,\infty$, and the fibres over $0,1$ retain their ramification indices and have étale reduced supports. Include all rational primes at most $\deg f$. For $x$ reducing to 0 or 1, over the maximal unramified extension the coordinate near each preimage is then a unit times the third or second power of a parameter. Taking the root of the unit as above gives ramification index $m/\gcd(m,v(x))$ at 0 with $m=3$, or $m/\gcd(m,v(1-x))$ at 1 with $m=2$. This proves the two fractional weights by the tame different formula. At poles use just the upper bound 1. At the exceptional primes use the bound $e-1+v_w(e)$ from §1.30 with uniformly bounded $e$. The inequality under extension of $k$ follows from the different tower. The last inequality in (61) follows from comparison of positive-degree lines on the fixed curve over its field of constants. All constants are independent of $D$.

For a simple fibre the desired result follows immediately from (56), the assumed (1), (52) and (61) once $h(x)$ is sufficiently large. For clarity here is why nonsimple lifts can be handled without an assumption on them. A nonsimple lift is geometrically a CM elliptic square up to isogeny by §1.5. All endomorphisms are defined over $k$, so denominators of geometric projectors can be cleared to exhibit two actual elliptic subvarieties over $k$ whose sum maps onto the surface by an isogeny. For each such elliptic curve the class number of its imaginary quadratic order of discriminant $\Delta$ is at most $[k:\mathbb Q]$ by the main theorem of complex multiplication for $j$. The consequence $|\Delta|\ll [k:\mathbb Q]^4$ suffices. Indeed use Siegel's class number lower bound with exponent $1/4$ for the fundamental part, and for conductor $f'$ use the ring class number formula whose extra factor is at least $\varphi(f')/3\gg\sqrt{f'}$. This argument allows ineffective constants. It does not need an explicit zero-free estimate.

The reduced complex parameters give $h(j)\ll1+\sqrt{|\Delta|}$ by the Fourier expansion and integrality. The elliptic stable heights are $O(1+[k:\mathbb Q]^2)$ by the degree-one Jacobian estimate of R4 (41) on a standard $j$-model (the two exceptional $j$ are fixed). Apply the Gaudron–Rémond isogeny bound *R4 (3)* *(private archive)* over $k$ **from the elliptic product**. Its logarithm is $O(1+\log[k:\mathbb Q])$. The Faltings isogeny inequality thus gives $h_{\rm st}(A)\ll1+[k:\mathbb Q]^2$. By §1.25 the Hodge height on the fixed base differs from $h_{\rm st}$ by a bounded term. Hence $h_t\ll1+[k:\mathbb Q]^2$ by positive degree, also at product polarizations. These lifts already satisfy (57). This proves the implication in full.

In particular there are simple lifts of unbounded height in (56) for any $\epsilon,T_0$: apply the construction to rational integers tending to infinity, for which the nonsimple alternative is bounded. A torsion lift or an extension obtained merely by adding a point to the level field would not give this conclusion. For $D=1$ the degree of $k$ is bounded by the degree of the single fixed map and the input different is zero. The values $x=0,1$ themselves are excluded because the radical convention would no longer count a finite set of places.

**Elliptic consequence [implication | unchecked | class].** Apply (57) to $x=j(E)/1728$ for any elliptic curve $E/F$ outside the two exceptional invariants. Away from 2 and 3 an integral good model has $v(j)=3v(c_4)$ and $v(j-1728)=2v(c_6)$. Thus $R_F^{3,2}(x)$ is bounded by the normalized bad support plus $\log6$. This gives $1+h(j)\ll C_g(2D)^{1000}(1+\delta_F+s_F)$, also trivially at the two exceptional invariants. In particular it gives the price (1) for elliptic sources with a new fixed multiplier: on the minimal marked product field use the elliptic projector, its intrinsic principal polarization, the degree-one height upper bound just used, and good reduction of a direct factor wherever the product is good. This is a reduction with an unpriced multiplier, not a bound for the archive's printed constant.

For (121) take $F=K_0$, $x=1/(1728a)$. The poles outside 6 have mass $H/p$ in §1.18's notation, there are no zeros there, and $1-x=b\beta^2/(1728a)$ at the remaining places has even order outside $6b$. Hence (57) implies $H\ll C_g(1+\delta_{K_0}+H/p)$ for the **whole** real-square family. For sufficiently large $p$ it implies $\delta_{K_0}\gg_{C_g} H$ with the fixed construction understood. This deduction uses no assumption about component phases or point fields on the elliptic curves. It explains why even the restricted ground-field price on the compact family would address the other wall. Unconditionally this deduction still lacks (1).

### 1.34 Both height directions with the exact leading coefficient

One can remove the slope slack of (52). The purpose of this calculation is to keep the constants explicit on the entire compact curve, including near the two product fibres. It uses an identity for theta values which we derive algebraically.

**PROVED-FULL [theorem | unchecked | class].** In (52) one has
\[
             \boxed{\quad h_t/12-8\ \le\ h_{\rm st}(A)\
                                         \le\ h_t/12+13 .\quad}           \tag{62}
\]
In particular the slope on the eight-copy variety is $2/3$. The upper bound also follows with additive 40 from *R4 (134)* *(private archive)* by using two shrinking disks. Here we obtain both bounds with the same finite set of sections.

**Fourth powers and six branch points.** Retain the symmetric theta curve and $W_i$ of §1.29. Write $f=c\prod_{i=1}^6 l_i$ as a product of binary linear forms, and $[ij]$ for their coefficient determinants in a fixed order. For the ten unordered partitions $\pi$ into two triples put
\[
      D_\pi=c^2\!\!\prod_{\substack{i<j\\i,j\text{ in the same part of }\pi}}\![ij].
\]
Every root occurs twice, so the entries are independent of the scalings in the factorization. Denote their projective height by $h(D)$. In the Jacobian the six $W_i$ have sum zero, by the hyperelliptic ramification divisor $\sum w_i\sim3K_\Theta$ with $K_\Theta\sim2w_i$, and translating all six by a point of order two has no effect. The 15 pairwise sums for distinct $i,j$ are distinct and exhaust the nonzero 2-torsion, by the same double-cover description. The sum $T_\pi$ of the three $W_i$ in a part is independent of the choice of part. These sums are distinct and avoid all six $W_i$, since an equality would give equality of different pair sums or identify distinct $W_i$.

Take a nonzero section $\theta$ of the rigidified $L$ and write $d_\pi=\theta(T_\pi)^4$ in the trivialization $L^4\simeq[2]^*L$ at these points. The ten values agree projectively with $D_\pi$ up to individual signs. To prove it, orient any two distinct partitions as $pjk\,|\,qlm$ and $plm\,|\,qjk$ with the six indices distinct. The translates of $\theta$ by $W_j+W_k$ and $W_l+W_m$ cut out $W_j+W_k$ and $W_l+W_m$ as **divisors** on $\Theta$: the two indicated points belong in each case and the intersection degree is two. A nonzero translation cannot stabilize a principal divisor. The two squared translated lines are isomorphic. Normalize this isomorphism over the algebraic closure so its square agrees with the canonical identification of the fourth powers furnished by $[2]$, possible by a scalar adjustment. The ratio $R$ of the two squared translated sections restricted to the curve now has divisor $2W_j+2W_k-2W_l-2W_m$. Thus $R$ is up to scalar the pullback of the corresponding ratio of products of two linear forms on the hyperelliptic line. At the remaining pair one obtains
\[
  \left(\frac{d_{pjk}}{d_{plm}}\right)^2
       =\left(\frac{R(W_p)}{R(W_q)}\right)^2
       =\left(\frac{[pj][pk][ql][qm]}{[pl][pm][qj][qk]}\right)^2
       =\left(\frac{D_{pjk}}{D_{plm}}\right)^2 .
\]
Here $R(W_p)^2=d_{pjk}/d_{plm}$ and the complementary triples invert this ratio at $W_q$. In particular $h(D)=h((d_\pi)_\pi)$. No transcendental period scalar or level structure over the original field is needed.

### 1.35 An integral bound at two and a positive Fourier average

For these ten coordinates,
\[
             2h_{\rm st}(A)-6\ \le\ h(D)\ \le\ 2h_{\rm st}(A)+12 .         \tag{63}
\]
Indeed the fourth-power evaluations belong to the inverse fourth power of the rank-one direct image, with normalized degree $2h_{\rm st}+4\log(\pi\sqrt2)$ by the formula in §1.2 at $n=1$. Their finite maximum norm in a primitive frame is at most one. The upper archimedean row estimate uses again the ball of squared radius $1/(2\pi)$, this time with integral $1-(3/2)e^{-1/2}>1/16$. The maximum evaluation on a unit section is at most 4 and its fourth power at most $4^4$. The upper bound follows.

Away from 2 some evaluation is a unit because a principal theta divisor misses at least nine of the 16 points by §1.9. For the lower bound above 2 work over a local extension splitting the generic 2-torsion. The restriction of a primitive theta section to the finite flat $A[2]$ is nonzero on the special **scheme**. Indeed at zero either the value is a unit on the special fibre, the linear term is nonzero, or there is an ordinary transversal crossing with a quadratic term the product of two independent linear forms. The last two cases cannot lie in the ideal of $A[2]$ in the special completed local ring. That ideal is contained in the ideal of the two coordinate squares by factorization of $[2]$ through Frobenius in characteristic two. In particular its degree-two terms have no mixed coefficient. This uses smoothness or the product description of principal theta on surfaces, also valid at 2.

Trivialize the restricted line on this finite semilocal scheme over the complete ring. In the split generic algebra each point idempotent multiplied by 16 belongs to the finite flat integral algebra: express it as a signed character sum, with all characters extending by the Weil pairing against the integral torsion sections. If all 16 values had valuation strictly greater than $v(16)$, the restricted section would be divisible by the uniformizer. This contradicts the nonzero reduction. Six generic values are identically zero, so the maximum among the remaining ten costs at most $4\log16$ globally after taking fourth powers. This argument does not confuse splitting the generic points with étaleness of the integral subgroup.

At infinity the maximum squared norm at 2-torsion is at least the Haar mean. To check this explicitly use the period matrix $\tau=X_0+iY_0$ and $z=x+\tau y$ in real coordinates modulo one. Up to normalization and translation by 2-torsion the squared norm is
\[
 e^{-2\pi y^tY_0 y}\left|
      \sum_{n\in\mathbb Z^2}\exp\{\pi i n^t\tau n+2\pi i n^t z\}\right|^2 .
\]
This is the standard theta series for a principal line, with the invariant curvature metric. Two metrics of this curvature differ only by a constant. Normalize to mean one. The Fourier coefficient at $(m,l)$ is
\[
 (-1)^{m^tl}\exp\left\{-\tfrac\pi2
       \left(m^tY_0m+(l-X_0m)^tY_0^{-1}(l-X_0m)\right)\right\}.
\]
Indeed integration in $x$ fixes the difference of indices to be $m$; completing the square and unfolding the translates of $y$ gives the real Gaussian transform with shift $m/2$. Absolute Gaussian convergence justifies the operations. Averaging on the 2-torsion retains only even frequencies with positive coefficients, including the constant one. Translation by 2-torsion preserves that average. This proves the lower assertion in (63) since $4\log(\pi\sqrt2)-4\log16>-6$.

### 1.36 Two polynomials of degree six in the ten values

Write $S=\sum_\pi D_\pi^2$. For a perfect matching $M$ on the six indices let $\mathcal P(M)$ consist of the six partitions keeping two of the three matched pairs together. Put $U=\sum_M\prod_{\pi\in\mathcal P(M)}D_\pi$. This expression uses the fixed bracket orientations, not arbitrary signs of theta values. We have
\[
 \begin{split}
 U&=-120\operatorname{disc}(f)I(f),\\
 S&=-2^{17}3^7s^2\quad\text{on (55)},\\
                 t&=\frac{13122U-11S^3}{16S^3}\quad\text{on (55)} .
 \end{split}                                                               \tag{64}
\]
For the first line, each matched edge occurs four times and each other edge twice in the six partitions. Indeed choose which of the three pairs to split and which single member joins each intact pair. Thus the product is $\operatorname{disc}(f)c^2$ times the product of the three squared matching brackets, in the discriminant convention $\operatorname{disc}(f)=c^{10}\prod_{i<j}[ij]^2$. The sum of these latter products times $c^2$ is $-120I(f)$. It is a quadratic invariant: it is symmetric of individual root degree at most two, hence a quadratic polynomial in the coefficients, and has determinant weight six. Uniqueness up to scalar also follows by polarizing, using diagonal matrices to keep only opposite indices and an elementary shear to force adjacent coefficients in ratio $-(i+1)/(6-i)$ in the bilinear expression. On $X^3Z^3$ the matching sum is 6 and $I=-1/20$.

Here are details controlling both the identity for $S$ and the sizes of all ten coordinates. For $1\le k\le10$ let $P_k$ be the elementary symmetric polynomial of order $k$ in the $D_\pi^2$. It is an integral homogeneous polynomial of degree $4k$ in the coefficients of $f$. Indeed for finite affine roots, after removing the leading coefficient to power $4k$ the expression is symmetric integral of individual root degree at most $4k$. In the usual leading-monomial elimination by elementary symmetric functions, the number of elementary factors is at most this bound, because it equals the leading exponent of the first root. Substitution of the coefficients therefore introduces no denominators. The polynomial identity extends to a root at infinity. On (55) replacing $u$ by $-u$ reflects $x$, preserving $P_k$, so substitution gives a polynomial in $s$ with integer coefficients.

For $s$ near zero in the complex plane use the two clusters of three roots in §1.30. Their diameters are $O(|s|^{1/2})$. For $s$ near infinity the diameters are $O(|s|^{-1/3})$ and the leading coefficient is $O(|s|)$. These assertions follow by the same rescalings as there, with the limiting cubics having simple roots. Each partition has at least two internal edges within clusters, so
\[
              \operatorname{ord}_0 P_k\ge 2k,\qquad \deg P_k\le 8k/3 .
\]
In particular $P_1=S$ is a constant times $s^2$. At zero let $b_1,b_2$ be the roots of $d(x)=x^2-2rx+1$ with $r^2=-2$ and $u$ near $4r$. In the coordinate $(x-b_i)/\sqrt{s}$ the three limiting roots are $0,\pm w_i$ with
\[
                   w_i^2=3r b_i^2/(b_i-b_{3-i}),\qquad
                                  w_1^2 w_2^2=-3/2 .
\]
This follows by keeping the cubic and linear terms of §1.30. Each of the nine mixed partitions chooses one of three internal pairs in each cluster. The squared differences in a cluster sum to $6w_i^2$. The constant $S/s^2$ is therefore $4^4\cdot12^4\cdot36(-3/2)$, proving the second line. Substitution of (55) into the first line gives $U/S^3=(6-s^2)/(4\cdot3^6)$ and hence (64). This gives
\[
                    h_t\le6h(D)+\log(13122\cdot15+11\cdot1000)
                         <6h(D)+13 .
\]

For the reverse estimate bound $P_k$ on the complex unit circle of $s$. There $|u|\le\sqrt{41}$, and every coefficient of $f$ has modulus at most 111. The Mahler measure is at most the Euclidean coefficient norm by Jensen, hence at most 300. A root bracket is bounded by twice the product of the maximum norms of its two factors. It follows that $|D_\pi|\le2^6\cdot300^2<2^{23}$. By Cauchy's estimate the coefficient sum of $P_k$ is at most $(4k+1)\binom{10}k 2^{46k}\le2^{53k}$. Its finite coefficients are integral. Use its order and degree bounds in the monic polynomial with roots $D_\pi^2$. The ordinary and ultrametric root bounds give
\[
               |D_\pi|_v\le 2^{27\mathbf1_{v\mid\infty}}
                                      \max(|s|_v,|s|_v^{4/3}).
\]
All quantities here can be evaluated after a common splitting extension. The product formula applied to $s$ gives
\[
                   h(D)\le h(s)/3+27\log2\le h_t/6+20 .
\]
Together with (63) this proves (62).

**Sharpness and boundary.** The simple sequences of §1.31 show the coefficient is attained in the limit, with a prescribed ground-field point. The two simple inputs of §1.30 already give nonempty height comparisons. At $s=0$ both coordinates of (64) vanish and the sextic is singular; one must cancel before taking a moduli limit. At the fourth-power step, replacing the fourth powers by the unpowered sections would incorrectly identify values from different fibres of a line. In the finite calculation of (64), the split input $(p,s,u)=(79,13,64)$ gives $(S,U,t)=(23,12,30)$. The control $s=6,u=0$ modulo 73 yields $t=0$ in reduction, showing why the finite polynomial calculation alone cannot certify generic simplicity.


### 1.37 The same price on a fixed curve, a fixed CM elliptic curve, and all hyperelliptic curves

The scope here is **all** geometrically simple parameters of §1.28, without the rank restriction of (56). We obtain a quantitative equivalence. It helps distinguish a difficulty of the numerical route from a difficulty of the conjecture itself. In particular, a proof of the printed lower bound for points would not automatically give any of the upper bounds below.

Use absolute logarithmic heights. Throughout this equivalence $F$ ranges over all number fields, $D=[F:\mathbb Q]$, $D_*=(2D)^{1000}$, and $s_F(V)$ denotes the sum of $\log Nv/D$ over the primes of bad reduction of $V/F$. For a curve use bad reduction of the **curve**. For $Q\ne O$ on an elliptic curve put
\[
 \begin{split}
 d_v(Q)&=\max\{j\ge0: Q\equiv O\bmod\mathfrak p_v^j\},\\
 \eta_F(Q)&=\frac1{2D}\sum_{\substack{v\mid p>3,\ E\ {\rm good}\\
                                             d_v(Q)\ {\rm odd}}}\log Nv .
 \end{split}                                                               \tag{65}
\]
Use the good group scheme in this definition. Set $\eta_F(O)=0$. For a nonzero field element $a$, put $r_F(a)=(2D)^{-1}\sum_{v\mid p>3,\ v(a)\ {\rm odd}}\log Nv$, and set $r_F(0)=0$. Negative odd valuations count. Let $C\ge1$ be a real constant common to all inputs in one row.

**PROVED-FULL [equivalence | unchecked | class].** The following six estimates are equivalent up to changing $C$. From any one row with $C$ one gets every other row with $2^{120000}C$, using the audited imaginary quadratic input specified in §1.38. With an unspecified absolute multiplier the equivalence also follows using ordinary ineffective Siegel in place of that input.
\[
\begin{array}{lll}
 \mathsf Q &\text{(1) for all simple sources of §1.28, with } C_g=C;&\\[2pt]
 \mathsf C & y^2=x^6-1,\quad x,y\in F: &
                          1+h(x)\le C D_*(1+\delta_F);\\[2pt]
 \mathsf S & x\in F: &
             1+h(x)\le C D_*(1+\delta_F+r_F(x^6-1));\\[2pt]
 \mathsf O & E_0:Y^2=X^3-1,\quad Q\in E_0(F): &
             1+\widehat h(Q)\le C D_*(1+\delta_F+\eta_F(Q));\\[2pt]
 \mathsf E & E/F\text{ elliptic},\quad Q\in E(F): &
   1+h(j(E))+\widehat h(Q)\le C D_*(1+\delta_F+s_F(E)+\eta_F(Q));\\[2pt]
 \mathsf H & W/F\text{ hyperelliptic of genus }g\ge2,\quad P\in W(F): &
   1+h(z(P))\le C D_* (2g+2)^{5010}(1+\delta_F+s_F(W)).
\end{array}                                                               \tag{66}
\]
In $\mathsf H$ take the smooth complete curve and **any** hyperelliptic coordinate $z$ sending a chosen triple of geometric branch values to $0,1,\infty$. Neither that coordinate nor the branch values have to descend. Use $h(\infty)=0$. In $\mathsf E$ the elliptic height is for the origin, and $Q=O$ is included. The contact cost counts **one half of the support of odd formal depths only**, including for non-CM curves and for $Q$ of any order. The exponent 1000 on the field degree is unchanged in every direction. None of the six estimates is asserted unconditionally.

One can recognize the geometry of the construction of [Bogomolov–Tschinkel, *Unramified correspondences*, §§2, 4](https://arxiv.org/abs/math/0202223v1) here. In particular they proved domination of one fixed genus-two curve by étale covers of every hyperelliptic curve of genus at least two. We need the different, the moving pointed model, control at bad primes, and **uniform** height constants. The next sections give the arithmetic maps and proofs directly. They do not require a universality theorem about étale correspondences.

### 1.38 The discriminant-six map and the CM exceptions

We first record a useful rule for the cost of a degree at most $N$ extension $F'/F$. At a given finite $v$ the normalized contribution to $\delta_{F'}-\delta_F$ equals $\log Nv/D$ times the local-degree-weighted average of $d(w/v)/e(w/v)$, with $d(w/v)$ the integral different exponent. Thus unramified places cost zero. A set of places of weight $s$ costs at most
\[
            s+\log(N!),\quad\text{or}\quad s+\#\mathcal P\log N
                       \text{ if it lies over }\mathcal P\subset\mathbb P
                       \text{ finite}.                                    \tag{67}
\]
Indeed the extra local amount is bounded by $v(e(w/v))$ by §1.30, and one can majorize simultaneously by $v(N!)$ or use $e(w/v)\le N$ at a fixed rational prime. We use $\mathbb P$ here only for rational primes. In a tame quadratic extension from adjoining a square root the cost at odd order is exactly $\log Nv/(2D)$. These rules concern absolute root discriminants in logarithmic notation.

On the smooth completion of $y^2=x^6-1$ put
\[
             t=\frac{(x^6+1)^2}{4x^6},\qquad
             t-1=\frac{(x^6-1)^2}{4x^6}.                                  \tag{68}
\]
The degree is 24. The indices over $0,1,\infty$ are exactly $2,4,6$ respectively at **every** point of each fibre. Indeed the hyperelliptic map contributes the additional factor 2 precisely over $x^6=1$, and both $x=0,\infty$ have two distinct points. This accounts for all ramification, also away from 2 and 3 in the smooth integral model by the formulas. For example the chart at infinity uses $y/x^3$ and the six roots remain distinct. The rational height formula gives
\[
                       |h(t)-12h(x)|\le\log16 .                           \tag{69}
\]
For the lower estimate the two homogeneous forms have no common projective zero in reduction away from 2. At 2 they lose at most $|4|_2$ in the maximum norm, by the cases $|x|=1$ and $|x|\ne1$. At infinity use the numerator if $|x|^6$ is outside $[1/2,2]$ and the denominator otherwise. The upper estimate follows from the coefficient sums.

For $\mathsf C\Rightarrow\mathsf Q$, lift $t$ over $k_0$ of §1.28. The residue field of a lift has degree at most $24d_0$ over the rationals. Outside 30 the relative price over $k_0$ equals $R_\triangle(t)$ by the same unit and local-parameter calculation as in (61), now with the three exact orders. The other primes cost less than 14 by (67). Equations (53) and (69) therefore give $\mathsf Q$ with multiplier at most $2^{5000}$, including the factor 100 of §1.28. No assumption of global normality of the field of the lift is used.

For the reverse direction, at a simple parameter obtained from an $F$-point in (68) every contact order in $F$ at $p>5$ passes the divisibility test. The order in $k_0$ times each corresponding ramification index must therefore be divisible by $m_v$. The contribution to $\delta_F-\delta_{k_0}$ is at least (51) by $d(w/v)\ge e(w/v)-1$. Hence (53) and (69) prove $\mathsf C$ here with multiplier at most $2^{70002}$. At $0,1,\infty$ the assertion for the finite $x$ in question is immediate.

**Numerical treatment of nonsimple points.** For any nonbranch $t$ in (68), use the smooth sextic (55) after an extension of degree at most four. Its Jacobian carries the indicated geometric action also at any special values of the formulas where extra endomorphisms occur. Indeed the generic action over a finite cover extends across a smooth abelian fibre by the Néron property and the identities extend by density. The height proof of (62) uses only the smooth genus-two theta curve, the compatible order and the sextic identities. It works on these fibres as well. Pass to the full 15-torsion field, of absolute degree $d\le M_0D$. For a nonsimple fibre take the two elliptic subvarieties over that field as in §1.33.

For a negative order discriminant $-\Delta=-d_f f^2$ with $-d_f$ fundamental the class number is at least
\[
     \frac{\sqrt{d_f}}{1000\pi\log d_f}\,\frac{\varphi(f)}3
                              \ \ge\ 2^{-16}\Delta^{1/4}.
\]
The first bound uses the imaginary quadratic $L(1)$ estimate imported at [all-CM §1.1](../wave-20/astra63_w20_sextic_and_abelian_cm_lang_silverman.md#L29), the analytic class number formula, and the ring class formula with unit index at most three. The second uses $\varphi(f)\ge\sqrt{f/2}$ by the prime factors and $\log d_f\le2d_f^{1/4}$. Thus $\sqrt\Delta\le2^{32}d^2$ for each elliptic curve. Since the reduced parameter has imaginary part at most $\sqrt\Delta/2$ and $j$ is integral, $h(j)\le\pi\sqrt\Delta+10$. For instance at $|q|\le1/200$ the Eisenstein series $E_4$ has modulus at most 4 and the reciprocal product $\prod|1-q^n|^{-24}$ at most 2 by geometric summation. For the stable height of the two factors together use $2^{40}d^2$ by the degree-one estimate in §1.33. The logarithm of the *Gaudron–Rémond bound (3)* *(private archive)* from that product is at most
\[
        8192(256\log28+\log d+2\log(2^{40}d^2))<2^{25}d^2 .
\]
Faltings' isogeny inequality, (62), $M_0<2^{65}$ and (69) now give $1+h(x)\le 2^{180}D^2$. The noneffective alternative is precisely the use of the ordinary class number bound in §1.33. This completes $\mathsf Q\Rightarrow\mathsf C$. The explicit imaginary quadratic input is used at this one step.

Finally $\mathsf S$ implies $\mathsf C$ with no change of constant. Conversely adjoin the square root of $x^6-1$ if nonzero, use (67) at 2 and 3 and the exact odd-order price elsewhere. The new degree is at most $2D$. This gives $\mathsf S$ with multiplier $2^{1010}$. In particular a square factor of arbitrarily high order at an unramified large prime is free when its full order is even.

### 1.39 From the fixed genus-two curve to one formal group

On $E_0$ we have
\[
                 |h(X(Q))-2\widehat h(Q)|\le3 .                           \tag{70}
\]
Indeed the duplication pair is $X^4+8X,\ 4(X^3-1)$, homogenized to degree four. At finite places the loss in the maximum is at most the factor $|36|$, by considering $|X|<1,\ |X|>1$ and then the difference of $X^3+8$ and $X^3-1$ when $|X|=1$. At infinity the loss is at most a factor 32. Use the numerator for $|X|^3>16$, the denominator for $|X|^3<1/2$, and in between distinguish $|X^3-1|\ge1/2$ and its complement. The upper factor at infinity is at most 9. Sum the geometric duplication series, including points that double to infinity. This gives (70) since $\log(36\cdot32)/3<3$.

To get $\mathsf O$ from $\mathsf C$, take $Q\ne O$ and $[3]T=Q$. The points $U_\pm=(0,\pm\sqrt{-1})$ are killed by three by the horizontal tangent, so $X(T)\ne0$. Adjoin $T$ and $x=\sqrt{X(T)}$, obtaining $F'$ of degree at most $18D$ and a point $(x,Y(T))$ of $\mathsf C$. At $p>3$ the first extension is unramified by the good group scheme and étaleness of $[3]$. Poles of $X(T)$ have even order. At a zero, $T$ approaches one of $U_\pm$ and $X$ is a local parameter. Its order is exactly $d_v(Q)$, since $[3]$ is étale there. In particular the last quadratic extension only costs at most $\eta_F(Q)$ outside 6, **even if only some** prolongations to the first field are zeros. We obtain
\[
             \delta_{F'}\le\delta_F+\eta_F(Q)+8
\]
by (67). Since $\widehat h(Q)=9\widehat h(T)\le9(h(x)+2)$, the multiplier $2^{4200}$ suffices.

Conversely, for $(x,y)$ of $\mathsf C$, put $T=(x^2,y)$ and work over $F(\sqrt{-1})$. At any $p>3$ where $T-U_+$ reduces to zero it has even depth by the local parameter $X$. If $T=U_+$ then $x=0$. Thus $\mathsf O$ bounds $\widehat h(T-U_+)=\widehat h(T)$, recovering $\mathsf C$ from (70) with multiplier $2^{1010}$. The exceptional primes cost at most 4 by (67). This equivalence already reduces the entire numerical question to an arithmetic return condition on a fixed group.

### 1.40 From one CM curve to an arbitrary elliptic curve and point

We prove $\mathsf O\Rightarrow\mathsf E$. The lift for the elliptic modulus is also used for the point. This avoids any second application of a degree factor to the resulting bound for $h(j)$.

**Four abscissae.** Over $F_3=F(E[3])$, $[F_3:F]\le48$, project by the quotient by signs. In a short chart $Y^2=X^3+A X+B$ the four abscissae of nonzero 3-torsion are the roots of
\[
                     X^4+2A X^2+4B X-A^2/3.                               \tag{71}
\]
This is the tangent condition for a flex. The binary quartic has vanishing quadratic invariant $12ae-3bd+c^2$ in ordinary coefficient notation $(a,b,c,d,e)$. It is therefore projectively equivalent to the four points $\{\infty\}\cup\mu_3$. Indeed after sending three roots to $\infty,0,1$ the condition becomes $\gamma^2-\gamma+1=0$ on the fourth, and interchanging two roots exchanges the two possibilities. Invariance up to determinant weight follows by substitution in a translation, diagonal matrix and inversion. The target binary quartic $Z(X^3-Z^3)$ has the same invariant zero. The cube roots of unity are available by the Weil pairing.

Fix such a transformation $\phi$, write $\lambda=\phi(\infty)$, and set $d'=\lambda^3-1$. Here $\lambda$ is finite and $d'\ne0$. At every good $v$ above $p>3$ one can use a short good chart locally. The five source points, including the origin image, have distinct reductions by the prime-to-$p$ level and the quotient by signs. Since three sections with distinct reductions can be taken to $\infty,0,1$ by an integral projective change with determinant a unit, the composed transformation on this local chart is integral and invertible. In particular $\lambda$ and $d'$ are integral there with $d'$ a unit. This argument permits the original global short equation to have nonunit discriminant at that place.

By scaling the short coordinate, with an ordinate adjustment over the algebraic closure if necessary, take
\[
 \begin{split}
       \phi(X)&=\lambda+d'/(X-z_0),\qquad z_0=3\lambda^2/4,\\
       A&=-3\lambda(\lambda^3+8)/16,\qquad
       B=-(\lambda^6-20\lambda^3-8)/32,\\
       \Delta&=27(\lambda^3-1)^3,\qquad
       j=27\lambda^3(\lambda^3+8)^3/(\lambda^3-1)^3 .
 \end{split}                                                               \tag{72}
\]
To verify this, normalize the nonzero partial-fraction numerator to $d'$ and write the monic quartic as $(X-z_0)((\lambda(X-z_0)+d')^3-(X-z_0)^3)/d'$. Vanishing of the cubic term gives $z_0$. The other coefficients give (72) with (71). This normalization is used for heights only. It has no field cost in the discriminant calculation.

**Two lifts.** First take $V=(\lambda,\sqrt{d'})$ on $E_0$, unramified and never reducing to the origin above the good primes just considered. For $Q\ne O$ take any $[3]R=Q$, put $z=\phi(X(R))$ and take $S=(z,\sqrt{z^3-1})$ on $E_0$. As $R$ is not a 3-torsion point, all coordinates are defined and $S\ne V$. Take $F'$ generated over $F_3$ by $R$ and these two lifts, omitting $R,S$ for $Q=O$. Then
\[
 [F':F]\le1728,\qquad
  \delta_{F'}\le\delta_F+s_F(E)+\eta_F(Q)+2^{15}.                           \tag{73}
\]
Indeed at the good places above $p>3$, $F_3$, the division of $Q$ and the lift of $V$ are unramified. The last square root can ramify only when $R$ reduces to a nonzero point of order 3. In the quotient by signs at such a point the abscissa is étale. The order of the corresponding contact of $z$ with $\{\infty\}\cup\mu_3$ is exactly $d_v(Q)$ since $[3]$ is étale, and its parity is the parity controlling the square root, also at a pole. This proves the good part. Charge the remaining places once by (67), using $\log(1728!)+\log6<2^{15}$.

Crucially, $S-V$ has **even** depth whenever it reduces to zero at these good places. Equality of the reduced abscissae forces $R$ to reduce to the origin, and there the quotient by signs has order two. Thus $\operatorname{ord}(z-\lambda)$ is twice the formal depth of $R$. The target quotient is étale at $V$ because $d'$ is a unit. The equality of depths follows, and evenness persists upon field extension. At primes over bad reduction of $E$ the total cost for either $S-V$ or $V$ is at most $s_F(E)$ by normalization. Hence by $\mathsf O$ both heights are at most
\[
                    U=2^{17}C(3456D)^{1000}
                                   (1+\delta_F+s_F(E)+\eta_F(Q)).
\]
Use just $V$ for $Q=O$.

**Heights.** Now $h(\lambda)\le2U+3$ by (70), $h(j)\le12h(\lambda)+11$ by (72), $\widehat h(S)\le4U$ by the height pairing and $h(z)\le8U+3$. The normalized abscissa in (72) has $h(X(R))\le8h(\lambda)+h(z)+8$. The two coefficients have heights at most $4h(\lambda)+6,6h(\lambda)+6$ respectively. The duplication pair $(X^2-A)^2-8BX,\ 4(X^3+AX+B)$ gives
\[
            \widehat h_E(R)\le h(X(R))/2+(h(A)+h(B))/3+1
\]
by the coefficient upper bound and the geometric series. This is valid on all twists after transporting the point. Multiply by 9 for $Q$. Thus the multiplier from $\mathsf O$ to $\mathsf E$ is at most $2^{11000}$. The reverse holds with multiplier 4 since $E_0$ has good reduction outside 6.

### 1.41 Five branch values suffice in every genus

For $\mathsf E\Rightarrow\mathsf H$ let $G=2g+2$, and add two more branch values to the specified three. Over a field $F_1$ of degree at most $G^5$ over $F$ let the five values in that ordering be $0,1,\infty,\lambda,r$. In this paragraph $\lambda$ is the fourth branch value. It is unrelated to (72). This extension may use the five ordered Weierstrass points themselves. The quotient conic with three distinct rational points is a line with the stated coordinate.

Here are the reduction details. At an odd place of good reduction of $W$, the hyperelliptic involution extends to the smooth proper model. One can use uniqueness of the stable model since the genus is at least two. Its action on the special fibre is nontrivial since the automorphism scheme of the stable curve is unramified and separated, so two sections agreeing on the special fibre agree over the local ring. The quotient has smooth fibres and genus zero. Indeed away from fixed points this is an étale quotient, and at a special fixed point the derivative is $-1$ by tameness and nontriviality. The antisymmetrization of a parameter is a parameter, and in the completed ring the invariant coordinate is its square. This also shows that the fixed locus is finite étale, so $F_1/F$ is unramified there and the branch values have distinct reductions. After the indicated extension the quotient coordinate is integral and invertible on the projective line model, since the three marked sections stay disjoint. A point of $W$ meeting a branch section without equaling it has **even** contact with its branch value downstairs, by the same square parameter.

Write $w=z(P)$. The values $0,1,\infty$ need no estimate. For all other values use
\[
            E_\lambda:\quad Y^2=X(X-1)(X-\lambda)
\]
and lift $w,r$ to points $S,V$ by adjoining at most two square roots. These extensions over $F_1$ are unramified at all places just considered. Indeed every zero or pole order relevant to the square roots is even by the branch computation, and a zero field element needs no extension. At those places $E_\lambda$ has good reduction and $V$ is never formal. If $S-V$ is nonzero and reduces to zero, then $w$ meets $r$ and the contact has even order. This is the formal depth of $S-V$ since the elliptic projection is étale at $V$. When $w=r$ take the same lift and use zero for the difference.

For the resulting field $F'$ we have $[F':F]\le N=4G^5$. Its different costs at most $s_F(W)+\log 6+\log(N!)$ in addition to $\delta_F$ by (67). Both $s_{F'}(E_\lambda)$ and each contact cost in $\mathsf E$ are at most $s_F(W)+\log6$. Thus with
\[
                U=2^{20}C(2DN)^{1000}G^{10}(1+\delta_F+s_F(W))
\]
we have $h(j(E_\lambda)),\widehat h(V),\widehat h(S-V)\le U$, using $\log(N!)\le N^2$. In particular $\widehat h(S)\le4U$.

For completeness the Legendre normalization satisfies
\[
           6h(\lambda)\le h(j(E_\lambda))+28\log2,\qquad
           h(w)\le2\widehat h(S)+5h(\lambda)+13 .
\]
For the first use $j=256(1-\lambda+\lambda^2)^3/(\lambda^2(1-\lambda)^2)$. The two forms lose at most $|256|_v$ at finite places. At infinity use the numerator when $|\lambda|\ge4$, $|\lambda|\le1/4$ or $|1-\lambda|\le1/4$, and otherwise the denominator loses at most $2^{-20}$ against $\max(1,|\lambda|)^6$. For the second use the duplication pair $(X^2-\lambda)^2,\ 4X(X-1)(X-\lambda)$ homogenized to degree four. Its Sylvester determinant is nonzero. The adjugate expresses both extreme degree-seven monomials times the determinant by the two forms with cubic multipliers. Bounding the cofactors, the local ratio of the output maximum to the fourth power of the input maximum is at least the absolute determinant divided by
\[
               (8!\,8^7)^{\mathbf1_{v\mid\infty}}
                                        \max(1,|\lambda|_v)^{14}.
\]
The determinant disappears by the product formula. Divide the loss by three in the duplication series to obtain the displayed bound. The multiplier $2^{2100}$ thus suffices for $\mathsf H$ with the indicated power $5010$.

For $\mathsf H\Rightarrow\mathsf C$ use the genus-two curve of (68), good outside 6. A normalization by three sixth roots of unity has inverse of coefficient height at most $4\log2$ by the cross-ratio formula, so changes the height by at most $5\log2$. This gives multiplier $2^{13000}$. The cycle
\[
        \mathsf Q\to\mathsf C\to\mathsf O\to\mathsf E\to\mathsf H
                   \to\mathsf C\to\mathsf Q
\]
with the side connection $\mathsf C\leftrightarrow\mathsf S$ costs less than the claimed uniform multiplier even when all displayed exponents on 2 are added. This proves (66).

### 1.42 Non-vacuity, the first failure on removing a hypothesis, and the three clauses

**Tests of (66).** The two simple fibres of §1.30 test $\mathsf Q$. For $\mathsf S$ use $x=2$ over $\mathbb Q$. The odd cost outside 6 is $(\log7)/2$, since $2^6-1=63$. The lift to $\mathsf C$ lives over $F=\mathbb Q(\sqrt7)$ with discriminant 28. Its image in (68) is $4225/256$. For $\mathsf H$ one may use this same point and send $1,-1$ and a primitive cube root to $0,1,\infty$. For $\mathsf O$ use $Q=(4,\sqrt{63})$ on $E_0$ over $F$. We have $X(2Q)=8/7$ of valuation $-2$ above 7, so $2Q$ has depth one. The logarithm converges isometrically there since the absolute ramification index is two. This proves nontorsion and shows that odd depth is actually charged. At the next numerical boundary, the point with $X=5^{-4}$ and $Y=5^{-6}\sqrt{1-5^{12}}$ has depth two at the indicated split 5-adic place and incurs no charge there. For a non-CM example in $\mathsf E$ take the Legendre curve with $\lambda=3$ and $X=1/25$, adjoining the ordinate. The invariant is $21952/9$, the curve has good reduction at 5, and this point has depth one at 5. At $Q=O$ only the modulus estimate is requested. At $x=1$ in $\mathsf S$ the zero convention is harmless and the lift is a Weierstrass point.

Omitting the contact term in $\mathsf O$ fails on the multiples of the displayed $Q$ in the one fixed field $F$. Allowing genus one in $\mathsf H$ fails by exactly these points in the fixed normalized double cover, by (70) and a constant change of coordinate. A moving coordinate without normalization in $\mathsf H$ fails by scaling a nonzero finite coordinate at a fixed point. These are obstructions to the proposed strengthenings, independent of whether any row of (66) holds.

**PROVED-FULL [implication | unchecked | class], using the R4 determinant and transfer implications with their stated hypotheses.** Let $A/F$ have dimension $g\ge1$. Suppose every geometric simple isogeny type is CM, elliptic or a simple quaternionic surface with rational geometric endomorphism algebra $B_6$. There is no restriction on kernels, orders, multiplicities or polarizations. Any estimate in (66) with constant $C$ gives all three clauses of Row 25 on this class with
\[
               B_*=(2D C_g)^{2^{94}g^{20}},\qquad
                    C_g=\left\lceil2^{122000(g+1)^2}C\right\rceil .        \tag{74}
\]
In particular it gives the printed assertion if $C_g\le F_{20}(x_g)(2D)^{1000}$ in *R4 §1.25* *(private archive)*. Without a numerical bound on $C$ this comparison to the printed assertion does not follow at all degrees. All uses of the quantitative R4 transfer are as an explicit dependency, still pending audit.

Here are the details of the substitution into *R4 §1.57* *(private archive)*. On the marked variety of a single type let $K$ be the minimal field and $d=[K:\mathbb Q]$. The maximal-order source $Y$, all its endomorphisms and any geometric polarization on it descend there by §1.5. For CM sources use [the all-CM estimate (15)](../wave-20/astra63_w20_sextic_and_abelian_cm_lang_silverman.md#L232-L252) at $D_*=d$ there, giving $h_{\rm st}(Y)\le2^{150g^2}(\log_2(2d))^3$. The maximal-order period lattice may be an ideal, which does not affect the maximal-order height of the type. For the elliptic case take $Q=O$ in $\mathsf E$. The bad support on $Y$ is at most the support on the product by good reduction of a direct factor. The degree-one estimate used in §1.38 gives $h_{\rm st}(Y)\le 2(1+h(j))$ with the same metric.

For the remaining type we justify membership of the maximal-order source in the family of $\mathsf Q$. Every integral left ideal of the order in §1.8 is principal by the index square and shortest element argument of §§1.10–1.11, also for fractional ideals after clearing denominators. Any other maximal order $\mathcal O'$ is conjugate to this one: the span of $\mathcal O\mathcal O'$ is a fractional left ideal whose right order contains $\mathcal O'$, hence equals it. The period lattice of $Y$ is a left fractional ideal in the rational regular representation, so can be identified with $\mathcal O$. In this description a compatible principal polarization is supplied by one sign of
\[
                     (x,y)\longmapsto\operatorname{Trd}(\mu^{-1}x\bar y).
\]
Indeed this alternating form is integral by the displayed basis of §1.8 and has determinant $36/6^2=1$. The complex structure is right multiplication by a real quaternion $J$ with $J^2=-1$. Its norm is 1. Thus it preserves the form. For $J=\mu/\sqrt6$ the form evaluated on $x,xJ$ is definite up to sign by positivity of the Rosati trace on $x^*x$. Every such $J$ is conjugate to this one in $M_2(\mathbb R)$, and a right change of basis scales the form by its nonzero reduced norm. This proves the polarization assertion by the Riemann relations. It is geometric over the algebraic closure of the number field by invariance of Hom under algebraically closed field extension, and descends as just explained. Thus $\mathsf Q$ applies with precisely the same $K$, regardless of the chosen principal polarization on the eight-copy product.

In each case $h_{\rm st}(B)=8h_{\rm st}(Y)$. The displayed $C_g$ therefore supplies (170) at every needed single-type source. R4 (172) and the good-diagonal transfer give its (43) simultaneously, and the generator, minimum, torsion, regulator and counting steps of R4 §§1.1 and 1.15 give (74). In particular the support is the original unnormalized one and the regulator is for the half-pairing. The degree $D$ is that of the original $F$, even when a source has no nontorsion point over its minimal field. This argument is not a deduction from the narrower hypothesis (56).

An instance mixing all three kinds is the product of the simple $t=2$ surface of §1.30, the Legendre curve with parameter 3 and $E_0$, after taking a common field of definition. A quotient by any cyclic subgroup of order two projecting nontrivially to every factor, over the field of its generator, gives a glued instance. The case $g=1$ needs no quaternionic representative. A geometrically simple surface of endomorphism ring $\mathbb Z$ is outside this implication. No unbounded-height restriction of that type is being checked by (66).

### 1.43 The same obstruction with positive rank on the actual minimal field

We now close the quantifier gap left in §§1.28 and 1.37. We will keep the exponent 1000 but **not** the numerical multiplier of (66). Write $\mathsf Q_1$ for (1) required only on the following subfamily of $\mathsf Q$:

* The field $K$ is the minimal marked field of §1.30. There is a prescribed nontorsion point $P\in A(K)$ on the actual surface supplied by the marked product.
* The raw sum R4 (51) vanishes, including the places over 5. The test is over $k_0=\mathbb Q(t)$ itself. The marked variety has everywhere good reduction.
* One may even require a model with the compatible polarization, order, $P$ and a nonzero point of order three over $k_0$, whose base change to $K$ gives this surface. In particular there is no extra field for $P$.

**PROVED-FULL [equivalence | unchecked | class].** With an unspecified absolute change of multiplier, $\mathsf Q_1$ is equivalent to every estimate in (66). In fact a single fixed curve of pointed models over a fixed field of constants suffices for the implication from $\mathsf Q_1$. On it $h(P)/h_{\rm st}(A)$ tends to a fixed positive real constant as $h(t)$ tends to infinity. No upper bound on the size of that constant relative to a target gap is asserted.

Here is the strategy. We construct a point and a vector of order three on a curve above the rational moduli parameter. The vector will kill the possible quadratic twist. We give a map to the line with controlled ramification that separates even the different embeddings of the constants. A finite correspondence from $y^2=x^6-1$ will yield a Galois-stable multiset of lifts. We arrange that near one complex value of $t$ one sheet has more mass than all the others together. Some lift then has residue field **equal** to the field of its $t$-value. The mass comparison is for all sufficiently large inputs, with no exceptional thin set.

This proof addresses the strength of the numerical price. It does not deduce an upper bound on $h_{\rm st}$ from a lower bound on a point height. Nor does it give (66) from the much narrower hypothesis (56), where the point is also required to have arbitrarily small ratio and to avoid specified reduction orbits.

### 1.44 A point, its sign and a curve of genus two

Put $k_*=\mathbb Q(\zeta_{24})$, $r=\sqrt{-2}$ and use $a$ as variable. In (55) write
\[
 3s=2r(a-a^{-1}),\qquad u=2r(a+a^{-1}),\qquad
 t=(a+a^{-1})^2/4,\qquad R_\pm=B_0\pm2C_0=(X^2\pm2X-1)^3 .
\]
Here $A_0,B_0,C_0$ are the three polynomials of §1.30. Thus
$f=-4A_0+2raR_+-2ra^{-1}R_-$. Take
\[
 x_0=2+\sqrt3,\quad c_0=2rR_+(x_0),\quad
 a_0=2A_0(x_0)/c_0,\qquad f(x_0)=c_0(a-a_0)^2/a .                      \tag{75}
\]
Indeed $A_0(x_0)/x_0^3=-32$, $R_\pm(x_0)/x_0^3=(2\sqrt3\pm2)^3$, so $A_0(x_0)^2=2R_+(x_0)R_-(x_0)$ and $a_0^2=-R_-(x_0)/R_+(x_0)$. The constant $c_0$ is a unit away from 6. Use the **twisted** curve
\[
                         Y^2=c_0 a f(X)
\]
and its Jacobian. The difference $P$ of the points $(x_0,\pm c_0(a-a_0))$ specializes to zero at $a_0$ where $t=-25/2$ and the fibre is smooth. Elsewhere on the smooth open at finite nonzero $a$ these are distinct and hence have nonzero difference, since a function with just one simple pole would give genus zero. A torsion section could not have that specialization by finite étaleness in characteristic zero. Thus $P$ is generically nontorsion.

**The order-three vector.** The action is defined over $k_*(a)$. In fact the coarse order mark is rational by the two square classes of §1.30, and transport to the given generic model is independent of the polarized identification since the automorphisms are central. The same argument applies to the twist. Equivalently work over the dense open of the moduli curve with just the central automorphisms and then extend endomorphisms over smooth fibres. At 3 the Tate lattice is free of rank one over the maximal order of the local division algebra. It is a full left lattice in the regular module, and a left fractional ideal is generated by an element of least valuation. The Galois action is therefore by right units. Its reduced norm is the cyclotomic character by the alternating polarization form of §1.42, since the form scales by the reduced norm under right multiplication. One can also see the scaling intrinsically by writing the form as a trace functional of $\bar y\mu x$ up to scalar with the given adjoint involution.

Reduction modulo the order radical on the right gives a character in $\mathbb F_9^\times$ of norm one, hence in a cyclic group of order four, since $k_*$ contains $\mu_3$. Indeed the residue algebra is the unramified quadratic residue field, with the involution inducing Frobenius and the radical square equal to $3\mathcal O_3$. The quotient by that radical gives the same right character as the subspace $\operatorname{rad}(\mathcal O_3)/3\mathcal O_3$ in the 3-torsion, using left multiplication by a uniformizer. Thus killing this character makes a nonzero vector of order three rational.

We detail its geometric inertia. This also determines exactly which fourth root is needed. Over the complex line one can compute using the integral first homology of the curves, reduced modulo three. For a smoothing with two disjoint clusters of three branch points each, rescale at each cluster until the limiting equation is a separable cubic on the affine chart. The inverse image of a sufficiently large closed disk about each rescaled cluster is a torus with one boundary circle, by the double cover and its three simple branch points. Its two homology generators vary trivially on the rescaled parameter disk, since the three roots stay distinct and off the boundary. The two pairs give a basis over the rationals by their disjoint symplectic intersection blocks. In fact the intersection determinant is one. This computes the whole monodromy, including the central sign.

* At $a=\pm1$, $s$ is a local coordinate. Set $s=\tau^4$, translate to each of the two roots of $d$ of §1.30 and divide the translated $X$ by $\tau^2$ and $Y$ by $\tau^3$. The limiting cubic has a nonzero linear coefficient, zero constant and quadratic coefficients, and nonzero leading coefficient. The twist factor is a unit. The generator $\tau\mapsto i\tau$ acts in the limiting chart by $(Z,V)\mapsto(-Z,iV)$ up to reversing the generator. Its square is the hyperelliptic involution, acting by $-1$ on each handle. Thus the character has order four, since its square is $-1$ even modulo the radical.
* At $a=0,\infty$ first use the untwisted equation. Write the local parameter $a$ or $1/a$ as $\tau^3$ and translate to the two roots of the relevant $X^2\pm2X-1$ in $R_\pm$. Divide the translated coordinate by $\tau$, **leaving the ordinate unchanged**. The limiting cubic is a nonzero multiple of $Z^3$ plus the nonzero constant $-4A_0$ at that root, by §1.30. Hence the untwisted monodromy has order dividing three and has trivial character. The factor $c_0a$ introduces exactly the sign.
* The other fibres at finite nonzero $a$ with $s\ne0$ are smooth by (55), so give trivial inertia. The homology calculation computes algebraic inertia on the finite torsion cover by comparison of finite étale covers with topological covers over the complex numbers.

Consequently the Kummer extension for the character has equation
\[
                    Z^4=c\,a^2(a-1)/(a+1),\qquad c\in k_*^\times .       \tag{76}
\]
Indeed at zero and infinity the exponents are two modulo four. At the other two places the odd exponents must be opposite by degree, and one can invert the character. After these orders have been accounted for, a divisor divisible by four gives just a fourth power times a constant on the rational line. Outside 6 all valuations of $c$ are divisible by four. To check this use the Gauss valuation on $k_*(a)$ at each prime in question. The twisted binary sextic has unit discriminant by (55), (75) and the choice of valuation. Its good Jacobian has unramified 3-torsion. The nonconstant factor of (76) is a unit, which proves the assertion.

After adjoining a fourth root of $c$ put
\[
 b^2=(a-1)/(a+1),\qquad y^2=b-b^5,\qquad
 a=\frac{1+b^2}{1-b^2},\quad Z=c^{1/4}\frac{y}{1-b^2},\quad
 t=\frac{(1+b^4)^2}{(1-b^4)^2}.                                           \tag{77}
\]
These formulas give (76) with $b=(Z/c^{1/4})^2/a$. The smooth completion is the Bolza curve. The vector, the order and the point exist over this curve's function field. All rational formulas and sections used for specialization hold on a nonempty open subset after removing finitely many points.

**The specialization in height.** After a fixed finite cover there is a complete base carrying the abelian scheme and a symmetric rigidified principal line, as in §1.5. The sections extend by properness. The degree of the rigidified line pulled back by $P$ is positive. Here is a direct analytic justification. In local symplectic period coordinates $z=x+\tau y$ with $x,y$ real vectors, the form $\sum dx_i\wedge dy_i$ is globally defined and closed. It is semipositive, as is seen by writing it as
\[
 \frac{i}{2}(dz-d\tau\,y)^{\mathsf T}(\Im\tau)^{-1}
                           \wedge\overline{(dz-d\tau\,y)} .
\]
It represents the first Chern class of the rigidified line. The two classes agree on fibres, have eigenvalue four under $[2]^*$ and the kernel of restriction in degree two has only eigenvalues two and one by the Leray filtration, using fibre degrees one and zero. On a holomorphic section the form vanishes identically only if the Betti coordinates are locally constant, by positivity and $dz-d\tau\,y=dx+\tau dy$. A locally constant section passing through zero is zero identically. The smooth zero specialization at $a_0$ therefore proves strict positivity. The height machine of §§1.6 and 1.25 and (62) now give the asserted positive limiting ratio along **all** points of unbounded $h(t)$. In particular all sufficiently high specializations are nontorsion. This auxiliary finite cover for degrees is never charged to the marked field.


### 1.45 Constants and the extra factor of three

We will need a finite map on the curve that distinguishes different choices of **constants**, even when the variable coordinates coincide. First we bound the constants needed. Call an integer smooth in §§1.45–1.49 if all its prime factors belong to $\{2,3,5\}$, and call a map to the line a smooth-index Belyi map if it is branched over a subset of $\{0,1,\infty\}$ with smooth indices. All curve maps here use smooth completions and normalizations.

**Constant field.** The field $k_*$ has discriminant $2^{16}3^4$ by the cyclotomic formula. Its Minkowski bound is $(4/\pi)^4\,8!\,2304/8^8<15$. Outside 6 there is no prime ideal of norm below 15, since an odd prime different from 3 splits completely only at $1\bmod24$ and otherwise has residue degree two. The one prime over 2 has norm four and is generated by $1-\zeta_8$. The two over 3 have norm nine and are generated by $\zeta_3\pm\sqrt{-2}$. Indeed the relative products with $\zeta_3^{-1}\pm\sqrt{-2}$ are $-1\mp\sqrt{-2}$ of norm three in the quadratic subfield, and the two elements cannot vanish at the same prime over three. Thus the class number is one.

The ordinary units modulo squares have basis
\[
              \zeta_{24},\quad 1-\zeta_{24},\quad
                       1+\sqrt2,\quad \sqrt2+\sqrt3 .
\]
They are units by taking norms, using $\Phi_{24}(1)=1$. The dimension is four by the unit theorem. For independence take the quotient by complex conjugation in a proposed square relation. For a unit this quotient is a root of unity by Kronecker's theorem, and the roots of unity of $k_*$ are $\mu_{24}$ by cyclotomic degrees. Since $(1-\zeta_{24})/(1-\bar\zeta_{24})=-\zeta_{24}$, the second exponent must be even. For a relation $z^2=\zeta_{24}^a(1+\sqrt2)^b(\sqrt2+\sqrt3)^c$, the quotient $z/\bar z$ is $\pm\zeta_{24}^a$. Thus the last two factors together have constant sign on the real subfield. The independent sign changes on $\sqrt2$ and $\sqrt3$ force $b,c$ even. Finally $\zeta_{24}$ is not a square.

By (76), principal ideals and these generators suffice modulo fourth powers. Indeed the prime factors outside 6 can first be removed by a fourth power, and for units one uses the basis modulo squares twice. Take the field $L$ generated over $\mathbb Q$ by the following ordered list of constants $\alpha$:
\[
 \zeta_{96},\quad 3^{1/8},\quad
 (1-\zeta_{24})^{1/4},\quad (1-\zeta_8)^{1/4},\quad
 (1+\sqrt2)^{1/4},\quad (1+\sqrt{2/3})^{1/4},\quad
 (1\pm\sqrt{-2}/\zeta_3)^{1/4}.                                            \tag{78}
\]
Use compatible choices in the real expressions. This contains $c^{1/4}$ because $\sqrt3+\sqrt2=\sqrt3(1+\sqrt{2/3})$, and contains $v_*=2\zeta_{16}/3^{3/8}$ with $v_*^8=-256/27$. There is no need to take a Galois closure of $L$.

**A Belyi map with a specified pole.** On (77) over $L$ put
\[
 z=\frac{y}{v_*b},\quad w=\frac{2z}{1+z^2},\qquad
 V=\big(((w-1)^2-3)^2-4\big)^2,\qquad
 F=\prod_{s\in S}(V-s)^{n_s},                                              \tag{79}
\]
where
\[
             S=(0,9,16,25,18,21),\qquad n=(-2,25,-270,27,400,-180).
\]
The map $z$ has degree four since $v_*^2z^2=b^{-1}-b^3$. Its poles over $b=0,\infty$ have orders one and three. Its four zeros over $b^4=1$ are simple. The remaining ramification is simple over $\mu_8$ by $b^4=-1/3$ at a critical point, with $(y/b)^8=-256/27$ there. This accounts for the full ramification. The images of $0,\infty,\mu_8$ under $w$, together with its own branch values, lie in $\{0,\infty,\pm1,\pm\sqrt2\}$. The next three squares take this set, including all intervening branch values, into $\{0,9,16,25,\infty\}$. The integers $n_s$ have sum zero and $n_s\prod_{s'\ne s}(s-s')$ is a nonzero constant independent of $s$. Thus the logarithmic derivative in $V$ has constant numerator over $\prod_{s\in S}(V-s)$. At infinity the value is 1 with index five. All the other ramification indices of the last map are the absolute values of the displayed exponents. This proves the assertion on Belyi values and smooth indices for $F$.

Let $\mathcal Z/L$ be the curve obtained by adjoining $h^3=F$. It is geometrically connected since $F$ has pole order **four** at each of the four simple zeros of $z$. The map $h$ is branched only over $0,\infty,\mu_3$ with smooth indices by base change. Now put
\[
              T=h+1/h,\qquad B=\frac{(2-T)^3(T+2)}{27}.                   \tag{80}
\]
The intermediate set is contained in $\{\pm2,-1,\infty\}$ and the derivative of the cubic-times-linear has roots $2,-1$ only. Thus $B$ is again a smooth-index Belyi map.

**Arithmetic reason for the cubic.** For any specialized values in a field containing the coordinates of $\mathcal Z$, with $t\ne0,1,\infty$ and the formulas finite and nonzero where required, orders at the first two branches satisfy the conditions of R4 (51) outside 6 by (77) and $t-1=4b^4/(1-b^4)^2$. At a pole of $t$ over a prime greater than three, $b$ is a unit with $b^4\equiv1$. Use the integral order $\nu$ at this place. We have
\[
  2\nu(z)=\nu(1-b^4),\qquad \nu(V)=2\nu(z),\qquad
              0\equiv \nu(F)\equiv-4\nu(z)\pmod3 .                       \tag{81}
\]
Here $V=256z^2+O(z^4)$ with integral expansion at these primes. The only other exponents not divisible by three are at 9 and 18, both units, even at 5 and 7. Thus the pole order $4\nu(z)$ is a multiple of twelve. Omitting the cubic would allow order four at these poles in the generic cover. This computation will be used over $k_0$ itself, not just over an extension of it.

### 1.46 Distinguishing the embeddings of the constants

For each $\alpha$ in (78) choose $d=96,8,4,\ldots,4$, respectively. Use a fixed rational polynomial $P_\alpha$ taking $0,1,\alpha^d,\infty$ into $\{0,1,\infty\}$ and itself a smooth-index Belyi map. Here are explicit choices that are the same for every conjugate of that entry.

* For $\alpha^d=1$ use the identity. For $\alpha^d=3$ use $27x(1-x)^2/4$ with $x=X/3$.
* For $1-\zeta_{24}$ and $1-\zeta_8$ use $(1-X)^{24}$ and $(1-X)^8$ respectively.
* For $1+\sqrt2$ first take $x=(1-X)^2$ and use $x(2-x)$. For $1+\sqrt{2/3}$ take the same $x$ and use $27x^2(1-x)/4$.
* For the two remaining entries set $u=(1-X)^6$, taking the distinguished value to $-8$. Use $x=(u+8)/9$ and $x^8(1-x)/((8/9)^8/9)$.

In each case the list of finite critical values follows by differentiation, including the intervening powers. Postcompose $B$ successively in the stated order by
\[
                      D_\alpha(X)=P_\alpha((1-(1+\alpha)X)^d)
\]
and write the result as $f=\mathcal P(B)$. These are polynomials, $d$ is even, $1+\alpha\ne0$, and each $D_\alpha$ is a smooth-index Belyi map preserving the three-element set in the forward direction. Hence so is $f$ on $\mathcal Z$. We regard $\mathcal Z$ as a smooth integral curve over $\mathbb Q$, counting all embeddings of $L$.

Here is a useful rigidity property of the polynomial $\mathcal P$. If two embeddings give polynomials differing by an affine transformation of the **output**, the embeddings are equal. To see this, polynomial right factors of the same degree in two such decompositions agree up to an affine transformation of their outputs. Indeed expand at infinity. If $A(U)=A'(U')$ with outer polynomials of the same degree and $U,U'$ poles, the expansion in $1/U$ gives $U'=aU+b+O(1/U)$, $a\ne0$, by extracting the leading root and using the implicit function theorem. When $U,U'$ are polynomials of a variable this forces exact affine dependence. Apply this first to the innermost $D_\alpha$. Its ratio of the second-leading coefficient to the leading one in degree $m$ is $-m/(1+\alpha)$, since $d\ge2$. This ratio is unchanged by output affine transformations, so the first constants agree. Cancel this common surjective polynomial and repeat. The list generates $L$, as required.

**Why this matters.** A map through $z^8$ alone would always identify the two signs of $y$. Even an asymmetric map through $z$ alone can fail to distinguish a simultaneous sign change of $y$ and $v_*$. The polynomial decorations prevent precisely this loss of constants. Neither a choice of a single complex embedding nor extending the ground field by the desired constants for free would prove descent.


### 1.47 Separating the local sheets by a multiplication map

Use the quotient $\pi:E_0\to\mathbb P^1$, $\pi(X,Y)=X^3$ from (66). It is the quotient by the six units, with indices $3,2,6$ at $0,1,\infty$. Let $R_l$ be the rational map induced by $[l]$, for a positive integer $l$. It has rational coefficients by descent, carries these three values into the same set, and has all local indices dividing six since multiplication is étale. Its branch values are in this set. The degree $l^2$ will be allowed to grow for a **choice of one fixed map**. The bound six on its local indices will be independent of that choice.

Fix a small simply connected complex disk of regular $t$-values, avoiding also the three special values of $f$ on every sheet. On each of the finitely many sheets of $\mathcal Z$ over this disk, lift $f$ through $\pi$ and take an elliptic logarithm. These logs are local coordinates after further shrinking. We claim that **no two distinct sheets have affinely related logarithms**, even with different embeddings of $L$.

Work on the connected normalization of the correspondence of the pair of sheets over $t$, and over a further finite cover for the two elliptic lifts. An affine relation gives proportional pullbacks of the invariant differential and hence continues analytically, with the same derivative ratio. At $b=0$ on the first sheet, the second has $b'=\xi b$ or $\xi/b$ with $\xi^4=1$ by (77). In both cases the two $f$-values have poles. Local logs centered at the lifted origin satisfy
\[
             \pi(\lambda)=c'\lambda^{-6}(1+O(\lambda^6)),\qquad c'\ne0,
\]
by invariance under the six units in the uniformizing coordinate. Thus their zero orders are the same and $f'=a'f+O(1)$ with $a'\ne0$ near this point. The inversion case is impossible since the pole orders of $z$ over $b=\infty,0$ are in ratio three, giving different pole orders of $f$ even after passing to the correspondence. In the case $b'=\xi b$ write $z'=\gamma z$ with constant $\gamma\ne0$ by (77) and (79).

Use $q=1/z$ near this pole. The equality $w(1/q)=w(q)$ gives
\[
 V=256q^2(1-6q^2+2q^3+O(q^4)),\qquad
 F=c''q^{-4}\left(1-\frac{26284}{175}q^2-4q^3+O(q^4)\right).             \tag{82}
\]
The quadratic coefficient is $-6n_0-256\sum_{s\ne0}n_s/s$. Thus $h$ has order $-4/3$ in $q$, and $B=-h^4(1-4/h+O(h^{-2}))/27$. Expansions can be read in a common Puiseux parameter. Since $f,f'$ are polynomials of the same degree in $B,B'$ and $f'=a'f+O(1)$, the leading-root expansion of §1.46 gives $B'=a''B+O(1)$. In particular the ratio has no nonconstant term below order $16/3$ in $q$. Write $h'/h=\lambda_0(1+O(q^2))$. The term of order $4/3$ in $B'/B$ forces $\lambda_0=1$, by the nonzero coefficient of $1/h$. Now the quadratic and cubic terms of $h'/h$ must vanish as well. Indeed in $B'/B$ the correction beyond $(h'/h)^4$ starts at order at least $2+4/3$ once $\lambda_0=1$. By (82), $\gamma^2=\gamma^3=1$. Therefore $z'=z$, which forces $b'=b$ by $v_*^2 z^2=b^{-1}-b^3$ **once the scaling constants agree**. More explicitly, at this point $h'^3=h^3$ and $\lambda_0=1$, hence $h'=h$ and $B'=B$. The polynomial relation $f'=a'f+O(1)$ is now an exact affine relation in $B$. The rigidity in §1.46 gives equality on $L$, including $v_*$. Then $b'=\xi b$ and $z'=z$ force $\xi=1$ and $y'=y$. All coordinates agree, contrary to distinctness.

**An elementary grid lemma.** Given any finite set $J\subset\mathbb P^1(\mathbb C)$, there is an $l$ and a regular value $t_*$ of $t$ at which one sheet has $R_l(f)=1$, of local degree two, and every other sheet has $R_l(f)\notin J$. One can include the values $0,1,\infty$ in $J$.

To prove this, use the first log $u$ as coordinate on a smaller disk with compact closure in its chart and write the other logs as nonaffine functions $g_j(u)$. Let $\Lambda$ be the period lattice. Fix a lift $u_1$ above 1. The grid $(u_1+\Lambda)/l$ has $\gg l^2$ points in the disk. For a given $j$ only $o(l^2)$ of them can have $l g_j(u)$ in a fixed finite union of cosets of $\Lambda$, which covers the forbidden conditions. In fact if a positive proportion did, subdivision into boxes of side $M/l$ for a sufficiently large fixed $M$ would give $\gg l^2$ disjoint pairs of such points at distance $O(M/l)$. One may pair within each box, losing at most one per box. The scaled differences $l(u'-u)$ are in a finite set of nonzero periods. The scaled differences $l(g_j(u')-g_j(u))$ are also in a finite set, by bounded derivative and discreteness of the differences of the cosets. Thus $g_j'(u)$ is within $O_M(1/l)$ of one of finitely many fixed numbers on $\gg l^2$ grid points. A nonconstant analytic derivative takes those values at only finitely many points of the compact disk. Cover these points by disks of arbitrarily small total area and use the lattice count there, giving a contradiction. The union over $j$ is still negligible. A surviving grid point gives $t_*$, with index two since the starting log chart is unramified and the target is over 1.

### 1.48 Supplying the auxiliary cover with controlled indices

For clarity we spell out the precise consequence of [Bogomolov–Qian, *On Contraction of Algebraic Points*, arXiv:1607.01832v2, Propositions 6–10 and Corollary 11](https://arxiv.org/abs/1607.01832v2). Over the algebraic closure, for each smooth $M\ge6$ divisible by 6 there is a connected finite étale cover $U\to C_6$ and a finite map $U\to C_M$, where $C_m$ denotes the smooth model of $y^2=x^m-1$. In using such a statement it is essential to check the direction of the étale arrow. We give the construction. No assertion on the absence of extra branch values of the map **out of** $U$ is needed.

Write $C\succ C'$ for this relation, which is transitive by normalized fibre product. If $C$ maps to the line with indices at every point over $j$ divisible by all the indices over $j$ of $C'\to\mathbb P^1$, for every branch value of the latter, then $C\succ C'$. In a compositum the indices of the two maps **to the base** become their least common multiple, by taking roots of the local units. This proves the claim and computes remaining indices on the other projection. One may repeat using any connected component, which is still surjective.

* Start with four of the six branch values of $C_6$ and the elliptic double cover $E$ branched there. Write $x_E$ for that projection with origin over a branch value. Let $Q$ lift a fifth branch value. Pull back $C_6$ by $x_E(2R+Q)$. This is étale over $C_6$ since the four branch values of this map have index two there. Over $E[2]$ the projection to $E$ has index two since $x_E(2R+Q)$ is unramified there and lands at the fifth value. Using $x_E(R)$ with three branch values moved to $0,1,\infty$ now gives indices four above those three. The map on $C_{2m}$ given by $((x^m-1)/(x^m+1))^2$ has just indices $(4,m,4)$ above these values for $m\ge2$ **when the pole at infinity is unbranched for the double cover**, as it is here. Thus $C_6\succ C_8$.
* On $C_{8n}$ the ordinate gives three fibres with indices $4n,8n,8n$, which we order over $0,1,\infty$ respectively. Take $E:Y^2=X^3-X$, $Q=(1,0)$ and pull back by $X(kR+Q)^2$, with $k=2$ or 3. Its indices over $0,1,\infty$ are $4,2,4$. The resulting cover is étale over $C_{8n}$ and has index $4n$ over each member of $E[k]$ on the $E$ side. For $k=2$ the new projection by $X(R)$ has indices $8n$ at all four branch values $0,\pm1,\infty$. Hence $C_{8n}\succ C_{16n}$ by the preceding $(4,m,4)$ map.
* For $k=3$ the images of the nonzero 3-torsion under $X(R)$ are the four distinct equianharmonic points of (71). Normalize them to $\{\infty\}\cup\mu_3$, with indices $4n$ in the composite. Pull back by the abscissa of $[3]S$ on $E_0=C_3$, branched with index two at those four values. We have an étale cover of the preceding curve, with indices $2n$ above every $S\in E_0[3]$. Project by the ordinate on $E_0$. Its three branch points upstairs, $O,(0,\pm i)$, lie in $E_0[3]$ and have index three. The composite therefore has indices $6n$ above the three chosen values after normalization. For even $n$ this gives $C_{8n}\succ C_{12n}$. Repeated doubling and then replacement of a factor two by three, starting with enough powers of two, followed by the obvious power maps, give every required $2,3$-index.
* To introduce five, start with the abscissa on $C_5$ and apply successively the rational maps
\[
 u+1/u,\quad -1/u,\quad u^2+u-1,\quad -4u,\quad
 4(u-5/2)^2,\quad (u+225/u+30)/4,\quad u/(u-15),\quad
                 \frac{(u-1)^{32}(u-16)^3}{(u-10)^8u^{27}} .
\]
The first pair takes the branch set and intervening critical values into $\{0,\pm1/2\}$ and the two roots of $u^2+u-1$. The next pair gives $0,1,4,5,\infty$, then the three single maps give successively $\{0,9,25,\infty\}$, $\{0,15,16,\infty\}$ and $\{0,1,16,\infty\}$. The last logarithmic derivative is $4320/(u(u-1)(u-10)(u-16))$. This is a Belyi map with all indices dividing $2^{10}3^3$, carrying the points over $x=0,\infty$ to the three-value set. Pull back against the ordinate of $C_{2^{11}3^3n}$, whose indices there are all divisible by $2^{10}3^3 n$ after normalization. The projection to $C_5$ therefore has every index over $x=0,\infty$ divisible by $n$. The map $C_{5n}\to C_5$ by $x\mapsto x^n$ is branched only there with indices dividing $n$. This proves $C_{2^{11}3^3n}\succ C_{5n}$. Iteration gives the stated result.

All choices can be made over a fixed number field for a fixed $M$. The ordinate of $C_M$ followed by a projective change gives a map $p:U\to\mathbb P^1$ whose indices above $0,1,\infty$ are **multiples of** $M/2$. Other branch values are allowed.


### 1.49 A positive density of lifts with the required residue field

Take $M$ smooth with $M/2$ divisible by six times every index of $f$ and with $M>100$. Choose $p$ as in §1.48 and take $J$ to include $0,1,\infty$ and all branch values of every conjugate of $p$. Choose $l$ by §1.47 with this $J$ and let $\Phi=R_l\circ f$. Thus
\[
                U\times_{p,\mathbb P^1,\Phi}\mathcal Z
                        \longrightarrow U                               \tag{83}
\]
is étale after normalization, on all components and for all embeddings of the fields of constants. Indeed $\Phi$ is branched only over $0,1,\infty$ with all indices dividing $M/2$. Its degree and the auxiliary degree $M$ are now fixed.

**Producing the multiset.** Start with any algebraic input $A=(x,y)\in C_6$ with $x$ finite. Use $Q=(x^2,y)-U_+$ on $E_0$ with $U_+=(0,i)$. Take every solution $R$ of $[n]R=Q$ for a fixed $n$ divisible by three, to be chosen below, then every lift of $R+U_+$ to $C_6$ under $(x',y')\mapsto((x')^2,y')$. This last map is branched over $U_\pm=(0,\pm i)$ only. The composite correspondence is étale over the input after normalization. In fact the two branch values correspond to $[n]R=O$ since $3\mid n$, and the map from the input to $Q$ has index two at the preimage of $O$. The same holds with either sign of $i$. Next take every lift to $U$, and finally the points of (83). All these steps are finite. Use the full multiset with multiplicities, taking all conjugates of the input and all embeddings of the auxiliary constants, **independently**. One may simply use the disjoint union of the conjugates of each fixed map over its field of definition in the relevant step. This is defined over $\mathbb Q$ by construction. It is important that $\Phi$ be used on the full curve over $\mathbb Q$, including each embedding of $L$ once. The resulting multiset of points on $\mathcal Z$ is Galois-stable. For all inputs of sufficiently large height there are no exceptional fibres of any of these fixed maps, since the maps in both directions are finite.

**Weights at infinity.** Give every choice at a step the same weight, equivalently use pullback with local multiplicities divided by the degree and pushforward of probability measures. The number of choices at each step is constant, including the degrees of the maps for the different embeddings. As $n\to\infty$ through multiples of three, the measures on $R$ converge weakly to Haar, uniformly for **every** starting point. This is just subdivision of the period parallelogram into translates of the $n$-division grid and uniform continuity. Pullback of measures through a finite complex curve map with the stated convention preserves weak convergence: the fibre average of any continuous test function is continuous, by the power-map normal form at ramification. Hence the resulting measures on $\mathcal Z$ converge, for fixed continuous tests, uniformly in the input. The limiting measure is obtained by pulling Haar back first to $C_6$, then to $U$, pushing to the line by $p$ and pulling back by $\Phi$. All fixed finite averages over embeddings are understood. On $U$ the measure has smooth density bounded above, and bounded below near each point by a positive constant times the squared absolute value of a local parameter. Indeed the first pullback is by a map of index at most two and the next is étale.

At a complex point of $U$ over 1 with index $e\ge M/2$, that lower bound gives mass $\gg \rho^{4/e}$ over a disk of radius $\rho$ at 1. On the distinguished sheet at $t_*$, $\Phi$ has index two and value 1. Thus the mass on this sheet over a disk of small radius $r$ at $t_*$ is $\gg r^{8/e}$. On the other sheets the total mass there is $O(r^2)$, because all maps $p$ are unramified over the finitely many other images and pullback by a holomorphic function preserves boundedness of a smooth density on a compact subdisk. All degree factors are fixed positive constants. As $8/e<2$, take a sufficiently small disk and a continuous nonnegative weight depending just on $t$, supported inside it and equal to one on the concentric half disk. The weighted mass on the distinguished sheet exceeds the sum on **all** other sheets by a fixed positive amount. This argument also covers the possibility that the density on $U$ vanishes precisely at the chosen point above 1.

By uniform convergence choose one fixed $n$, divisible by three, preserving a positive excess for every input. For a fixed algebraic $t$ in the disk, if a point on the distinguished sheet has residue degree greater than one over $\mathbb Q(t)$, there is another point with the identical $t$ on a different sheet and the same multiplicity by Galois invariance. This is valid even for a conjugate changing the constants, and the matching uses disjoint sets of points at distinct $t$. The weights are the same for both. If every lift on the distinguished sheet were of this kind there could be no excess. In fact a fixed positive proportion of the full multiset consists of points $z_*$ with
\[
                           \kappa(z_*)=\mathbb Q(t(z_*)) .                 \tag{84}
\]
Here $z_*$ denotes a point of the full curve, not just its $z$-coordinate. Conjugating any successful lift back to the original input preserves (84). The argument has not demanded irreducibility of any entire fibre.

### 1.50 Descent to the marked surface and the price

For any number field $F$ containing the input of $\mathsf C$ let $D=[F:\mathbb Q]$. All the now fixed correspondences to the right of the input in §1.49 are finite étale over the input upon normalization. After spreading over a fixed number field they remain so outside a fixed finite set of rational primes. More explicitly, spread the smooth projective curves, the finite maps, and the étale projection of the final normalization to $C_6$, inverting finitely many primes by properness and finite presentation. The input extends to an integral point locally by properness. Pullback of a finite étale map is étale. The fixed field of constants and the finitely many exceptional primes together cost $O(1)$ by (67), since the extension degree over the input field is bounded. Taking the appropriate subfield gives for a successful lift, with $k_0=\mathbb Q(t)$,
\[
        [k_0:\mathbb Q]\ll D,\qquad \delta_{k_0}\le\delta_F+O(1),\qquad
     1+h(x)\ll 1+h(t)\ll 1+h(x).                                           \tag{85}
\]
For the different one can take the compositum with $F$ and then use the different tower. The height comparison is on each component of a single fixed complete curve with nonconstant finite projections in both directions. All constants here are independent of degree. Remove a fixed bounded height interval of inputs to ensure the nonexceptional specializations above.

By (84) all the data (75)–(81) specialize over $k_0$, including a nonzero 3-torsion vector. Thus the **raw** R4 branch sum vanishes there. In the simple case let $A/K$ be the actual polarized surface of the fully marked object. Over the algebraic closure the model of (75) is isomorphic to it. Any Galois conjugate of a chosen polarized isomorphism over $K$ differs by a sign by §1.30. But the nonzero 3-vector of (76) is rational on the first surface, and the full 3-torsion is rational on the second. The sign must be positive. The isomorphism therefore descends to $K$ and carries $P$ to a nontorsion point of $A(K)$. This argument is necessary even with the coarse parameter in hand. Projective level alone cannot distinguish opposite quadratic twists of the source equation.

We have $[K:\mathbb Q]\le M_0[k_0:\mathbb Q]$, $\delta_K\le\delta_{k_0}+140$ by (52), and $s_K=0$. Apply $\mathsf Q_1$, (52) and (85) to get $\mathsf C$ with the same exponent 1000. Nonsimple successes give $h(t)\ll 1+D^2$ by the CM argument of §1.38 applied with (85), which is more than sufficient. The omitted bounded interval is covered by changing the absolute multiplier. This proves the nontrivial direction of §1.43. The converse follows by restriction from $\mathsf Q$ and (66). In particular the implication to the mixed class of (74) now requires just the one pointed family, at the price of an **unspecified** absolute multiplier. The current argument does not bound this multiplier by the archive's printed scale.

**Non-vacuity and boundaries.** For an explicit sequence of inputs take integers $x\ge2$ and $y=\sqrt{x^6-1}$ of field degree at most two. For every sufficiently large integer the construction therefore has a simple success, since (85) forces unbounded output height at bounded degree, whereas nonsimple heights at bounded degree are bounded. It has positive rank already on the model over $k_0$, with no unmarked point-field charge to (1). This is an existence witness, without an evaluated starting integer. The parameters $a_0$ in (75) would give just zero for this section and are excluded. On (77) the four zeros of $z$ are simple. Before the cubic the pole order of $t$ there is four, afterward it is twelve. A quadratic or trivial replacement for the cubic could not supply the missing factor of three. With $l=1$ the grid above 1 is itself in the branch set of the initial elliptic quotient, so the regular-chart argument cannot start there. At $n=3$ the two branch values already have the required common image, whereas $n=1$ sends the second difference to a nonzero point. No assertion of the density excess at $n=3$ is made. Numerically the good and bad exponents in the final disk comparison are $8/e$ and 2, with equality at $e=4$ and strict separation at $e=5$. The actual choice is larger. Omitting the nonzero 3-vector would leave a genuine descent issue: on a simple marked model with level, twisting by a nonsquare changes the level action by the nontrivial sign while keeping the same geometric parameter. A nonzero point on that twist need not be a rational point on the marked model.

### 1.51 An obstruction for a polynomial chosen after the phases

There is also a test that allows every degree, all the arithmetic data in (121), and a choice of polynomial *after* seeing the point. It prices only the divisibility automatic from the branch orders. I give the precise functional, since a polynomial with an extra accidental congruence, even at one adaptive prime, need not obey the same bound on its **actual** divisibility.

Let $G\in\overline{\mathbb Q}[s,u]$ be nonconstant in $u$, primitive over $\overline{\mathbb Q}[s]$. Put
\[
 n=\deg_u G,\qquad d=\max\{i+3j:[u^i s^j]G\ne0\},\qquad
 T_\epsilon(G,r)=\min\{ir+j:[X^i Y^j]G(\epsilon+Y,\epsilon+X)\ne0\},
 \quad \epsilon=\pm1 .
\]
Here $r$ is the distance of a phase to zero. A bar on $T$ denotes the mean over the two signs. Use $B(\nu)=\int B_2(x)d\nu(x)$ on the circle. For an even probability measure $\nu$ define
\[
 {\cal M}_G(\nu)=\frac1n\int\overline T(G,\|x\|)\,d\nu(x)
                             -\frac d{6n}+B(\nu).                        \tag{86}
\]
In particular $\nu_p$ is uniform on the $p-1$ nonzero classes divided by $p$. The two signs of the node are equally weighted at each $q_i$ of §1.18 because both signs of $I$ occur over the same quadratic-field prime.

**PROVED-FULL [obstruction | unchecked | class].** For every odd integer $p\ge3$, even with $n,d,G$ chosen separately at each $p$,
\[
 \boxed{\quad
 \frac1{6p(p-1)}
 \ \le\ \sup_G {\cal M}_G(\nu_p)\ \le\ \frac1{3p(p-1)} .
 \quad}                                                                  \tag{87}
\]
The supremum is the left endpoint if $d=n$. The same smaller upper bound holds whenever another coprime polynomial of the same degrees and the same two contact functions exists. For Haar measure the supremum is zero. For the actual even weights of (121), replace the upper bound by $1/(3p(p-1))+1/p^2$. These conclusions include single irreducible polynomials whose contact conditions leave no second independent vector. The main device for that case is to compare a polynomial with the images of its roots under **all three isogenies of degree two**, using the weights of the *new* poles.

**Arithmetic interpretation.** At a pole of (121) choose $\epsilon$ with $s\equiv\epsilon$. Then $s-\epsilon$ has the full order of $a$ and $u-\epsilon$ has at least the phase order by (35), up to the excess of $u$. At each finite place use the maximum absolute value of the coefficients of $G$, and at infinity the sum of their absolute values. Denote the global log cost of these norms by $h_1(G)\ge0$. With $H=\log A$, and $\nu$ the even probability giving weights proportional to $\log q_i$ at $\pm i/p$, the product formula on a **nonzero** $G(s,u)$ gives
\[
 H\frac1n \int\overline T\,d\nu
   \ \le\ \frac d6(H+J_j)+E(P)+h_1(G)/n+\frac d{3n}\log 42 .               \tag{88}
\]
Indeed the node expansion has integral binomial coefficients, and elsewhere the scale of $s$ is at most $A_v^3$ at finite places and $42 A_v^3$ at infinity by $s^2=1-1728/j$. The power of the excess is at most $n$. After (34), the term left to bound $2h_P$ from below is $H{\cal M}_G(\nu)$ minus nonnegative costs. Thus even giving away all those costs cannot produce a fixed positive proportion by this rule. This covers arbitrary integral polynomials in $z,\beta$ after the linear changes of (32) and removal of pure base factors. A pure base factor of degree $j$ has sum of its two orders at most $j$, so its automatic contribution in (88) is at most its scale cost $jH/2$. No restriction on coefficient fields or number of monomials was used. The tests of §§1.19–1.22 instead force a **zero**, a possibility outside (88).

### 1.52 Geometric computation of the price

Work now over $k(s)$ with $k=\overline{\mathbb Q}$, so $s$ is an indeterminate. For a root $u_i$ use either lift $P_i$ to $E_s$ of §1.19. Use geometric canonical heights for the divisor of the origin, with $h(s)=1$ and hence $h(j)=2$. Let $h_G$ be the mean of these heights with multiplicities. At each of the two places $s=\epsilon$, take all $n$ roots locally with equal weight and symmetrize each phase under sign, obtaining a probability $\mu_{G,\epsilon}$. Let $\mu_G$ be their mean. For even probabilities write
\[
 \langle\mu,\nu\rangle=\iint B_2(x-y)\,d\mu(x)d\nu(y),\qquad
 \|\mu\|_B^2=\langle\mu,\mu\rangle .
\]
The Haar probability is the zero vector for this pairing. We have the exact equalities
\[
 \begin{split}
 T_\epsilon(G,r)/n&=\int\min(r,\|x\|)\,d\mu_{G,\epsilon}(x),\\
 I_G&=(d-n)/(6n),\qquad h_G=I_G+B(\mu_G),\\
 {\cal M}_G(\nu)&=\langle\mu_G,\nu\rangle-h_G .                            \tag{89}
 \end{split}
\]
Here $I_G$ is the mean of all formal intersections with zero on semistable models.

For the first identity the Tate series gives $\|x_i\|=\max(0,\min(1/2,v(u_i-\epsilon)))$ for $v(s-\epsilon)=1$. The leading term is unique for $0<\|x_i\|<1/2$ and the two possible leading terms at $1/2$ can only raise the order. At phase zero a smooth nonzero reduction is away from the node, and a formal point has a pole in $u$. Taking the Gauss valuation at radius of order $r$ in $u-\epsilon$ gives the minimum in the definition of $T_\epsilon$. By multiplicativity its change from radius of order zero is the sum over roots of the truncated orders. The starting value is zero by primitivity.

For the second identity, use [Silverman, §4, in particular Theorem 10 and Lemma 13](https://arxiv.org/pdf/2402.14771#page=7) for the local decomposition including the factor $1/2$ on the Bernoulli term. At every finite place of $k(s)$ the displayed model is minimal and semistable up to constant unit changes. Only $\pm1$ give multiplicative reduction, each with pole order one. The sum of the negative parts of the root orders over all finite places is $\deg_s \operatorname{lc}_u G$, by primitivity and Gauss valuations. At infinity write $s=t^{-6}$ and use coordinates $t^2 u,t^3 y'$ for good reduction. Hence twice the extra formal cost per root there is $\max(0,-v_\infty u_i-1/3)$ in base units. On the other hand
\[
 d/3=\deg_s\operatorname{lc}_u G+\sum_{i=1}^n\max(1/3,-v_\infty u_i)
\]
by the same multiplicativity at infinity. This proves the formula for $I_G$ and then for $h_G$. The last line of (89) follows by (36). In particular the Haar assertion follows by nonnegativity, with equality for any nonzero torsion orbit.

For $\nu_p$, distribution gives the useful check
\[
 {\cal M}_G(\nu_p)
    =\frac{I_G-p h_G}{p-1}+\frac{B([p]_*\mu_G)}{p(p-1)} .                 \tag{90}
\]
If $d=n$ this is at most $1/(6p(p-1))$. The division polynomial for all nonzero $p$-torsion has $h_G=I_G=0$, since in residue characteristic zero no nonzero torsion lies in the formal group. Take the primitive polynomial of its abscissae, one copy per pair. Its degree is $(p^2-1)/2$ and all its phases are killed by $p$. This proves the lower bound, including for composite odd $p$.

### 1.53 The isogeny calculation for a single polynomial

It suffices to treat an irreducible factor of $G$. Indeed $n,d,T$ add under multiplication by Gauss multiplicativity, and (86) takes the resulting $n$-weighted mean. In case $h_G=0$ one already has $I_G=0$. For torsion this was just seen. Otherwise $I_G$ cannot decrease on multiplying each point by an integer $a\ge1$, whereas $0=a^2h_G\ge I_G+B([a]_*\mu_G)$. Use the triangular average of §1.20 and let its length grow. Thus (90) applies with $I_G=0$.

Suppose now $h_G>0$. We use $k(j)$ as the ground function field, normalizing heights so that $h(j)=2$, consistent with §1.52. On a fixed curve of invariant $j$ over $k(j)$ take both signs, all conjugates of the root, and both choices of $s$. Isomorphisms of models cause no ambiguity since changing one changes at most a sign. At the only cusp of $k(j)$ the resulting law is $\mu=\mu_G$. Each point has the same height $h_G$, including after replacing $s$ by $-s$ in the field embedding. For a full symmetric conjugate list $P$ and another such list $Q$ of distinct heights on that curve, write $\mu_P,\mu_Q$ for their cusp laws. Averaging over the Cartesian product gives
\[
                       \langle\mu_P,\mu_Q\rangle\le h_P+h_Q .              \tag{91}
\]
Indeed $P-Q$ never vanishes, its formal terms are nonnegative, the total pole weight is two, and the height pairing term cancels between the two signs. This works also for lists with bounded multiplicities, including unions of orbits taken with their full conjugates. One can compute the average over the places of a common splitting field, or at any one prolongation of the cusp, since the lists are Galois invariant.

Map each point by all three cyclic isogenies of degree two. View the images as a conjugate list over the **target** $k(j')$, identified with $k(j)$ by renaming the generator. Their height is exactly $2h_G$. Indeed on each component the degrees of $j,j'$ are equal. To see this without a modular-degree convention, translate a chosen kernel point to zero on $Y^2=X^3+aX^2+bX$. The quotient has coefficients $-2a,a^2-4b$ by the elementary 2-isogeny formula. In terms of $t=a^2/b$ the two invariants are $256(t-3)^3/(t-4)$ and $16(t+12)^3/(t-4)^2$, both of degree three. These equalities persist on further finite covers. The canonical height scales by the isogeny degree. Take the complete normalization of the input cover with the choice of kernel, counting components with their degrees over the base. This prescription over the target gives the same component weights. Any missing choices of model on the target can be included by taking both signs again.

At a Tate cusp, quotient by $\mu_2$ sends $q$ to $q^2$ and $z$ to $z^2$, preserving the phase. Each other kernel gives a period $\pm q^{1/2}$ with $z$ unchanged, doubling the phase. These descriptions follow by taking the quotient of the multiplicative uniformization by the indicated subgroup. The three weights for the target cusp are therefore $2,1/2,1/2$ in units of the source pole. One must use these ratios even when the last two kernels are locally conjugate. Consequently the law and the inequality from (91) are
\[
             \mu'=(2\mu+[2]_*\mu)/3,\qquad
               2\|\mu\|_B^2+\langle\mu,[2]_*\mu\rangle\le 9 h_G .          \tag{92}
\]
The comparison does not assert that two different isogenies with the same source give independent points over one target parameter.

Use the sequence $a_m=\int\cos(2\pi m x)d\mu(x)/m$ for $m\ge1$, and write $c$ for the corresponding sequence of an even doubling-invariant probability $\nu$. Give sequences scalar product $\pi^{-2}\sum a_m c_m$, denoted by parentheses. This is the pairing of (89) by the absolutely convergent Fourier series of $B_2$. Write $a'=(a_{2m})_m$ and $a_o$ for the odd indices. Then
\[
 \begin{split}
 \|a+a'\|^2+\|a_o\|^2&=2\|a\|^2+2(a,a')\le9 h_G,\\
 3(a,c)&=(a+a',c)+2(a_o,c_o),\\
 \|c\|^2+4\|c_o\|^2&=4\|c\|^2 .                                          \tag{93}
 \end{split}
\]
For the last two equations use $c_{2m}=c_m/2$. Cauchy gives
\[
                 |\langle\mu_G,\nu\rangle|
                       \le2\sqrt{h_G}\,\|\nu\|_B .                         \tag{*}
\]
Here (*) is restricted to an irreducible orbit of positive height. For the $p$-division polynomial it would imply zero pairing even at $\nu_p$, contradicting (90). The zero-height argument above is essential.

For odd $p$ the test $\nu_p$ is doubling invariant. Its Fourier coefficients before division by $m$ are $1$ when $p\mid m$ and $-1/(p-1)$ otherwise, hence $\|\nu_p\|_B^2=1/(3p(p-1))$. Completing the square in (89) and (*) proves the remaining upper bound in (87). For the windows of §1.18 the symmetrized weights before normalization are $p^2+p/2+(t_i+t_{p-i})/2$ in base two. Their normalized $\ell^1$ distance from uniform is at most $1/p^2$. Either (89) or $\overline T/n\le1/2$ now gives the asserted variation bound.

### 1.54 Coprime tests, a small rigid example, and extension to one elliptic point

If two primitive polynomials $G,G'$ are coprime over $k(s)$, apply (91) over the **source** $k(s)$ keeping the two cusps separate. The resultant in $u$ is nonzero and the two sets of points cannot agree up to sign. Thus we can drop the different-heights condition and get
\[
 \tfrac12\sum_\epsilon
    \langle\mu_{G,\epsilon},\mu_{G',\epsilon}\rangle\le h_G+h_{G'} .
\]
There is a direct proof by the polynomial resultant. Its degree in $s$ is at most $(n'd+nd'-nn')/3$ by the degree and weight homogeneities, or by scaling $s$ by $Z^3$ and $u$ by $Z$. At each cusp the order of the resultant is at least the sum of $\min(r_i,r'_j)$ over the pairs. For poles in either root list use
$v(u_i-u'_j)\ge \min(r_i,r'_j)-\max(0,-v(u_i))-\max(0,-v(u'_j))$.
The last two losses cancel against the two leading coefficients by Gauss valuations. Summing and applying (36) gives the displayed bound. This proof shows why one cannot just discard **cross terms** or average the two cusp laws independently before taking the resultant.

If the degrees and $T_\epsilon$ agree, the individual laws agree by the first line of (89), since the slopes give the tails. Also $h_G=h_{G'}$. Hence $\|\mu_G\|_B^2\le 2h_G$ by convexity and
\[
                 {\cal M}_G(\nu)\le\tfrac12\|\nu\|_B^2                      \tag{94}
\]
for every even test. This gives the improvement in §1.51. In particular if two univariate polynomials with the same degrees and contact functions give a strictly larger margin they have a common factor. This version can test adaptive choices of polynomials before arithmetic evaluation. The single-polynomial estimate in §1.53 is needed when there is no such pair.

**Positive and negative controls.** Take $G=u-2$, $G'=u-3$ for a coprime pair with identical zero contact functions, $I_G=0$, $h_G=1/6$. In contrast take $G=u^4-6u^2+8su-3$, the primitive 3-division polynomial. Here $T_\epsilon=\min(3r,1)$ at both cusps. At $p=3$ the three numerical values for (86), the lower endpoint and the upper endpoint in (87) are $1/36,1/36,1/18$. The even boundary $p=2$ does not give $[2]_*\nu_2=\nu_2$. For a test with $d>n$, at $(n,d)=(6,9)$ the following polynomial has $T_\epsilon=\min(6r,2)$:
\[
 -8s^3-20s^2u^3+12s^2u+su^6+15su^4+15su^2+9s-6u^5-18u .
\]
Its leading coefficient $s$ and the term $-18u$ show primitivity by inspection of the coefficients. The phase law is $\nu_3$. Thus $I_G=1/12$, $h_G=1/36$ and the margin at $\nu_3$ is again $1/36$. At these degree bounds, imposing both contact minima reduces the 19-dimensional space to exactly one dimension by rational row reduction. The example has no independent companion. These are statements about the test functional, with no assumption that a small arithmetic point attaining it exists.

**General one-point version.** For any elliptic input of §1.19 with the same even phase law at each cusp and equal total cusp weights, (86) still bounds the coefficient of the total finite pole mass available from the same substitution at poles of residue characteristic greater than three. To include 2 and 3, discard their nonnegative automatic contact terms and retain their Bernoulli terms. This can only decrease the functional. In fact at these primes $s$ need not be closer to the selected sign than (35) makes $u$ to $s$. Equal weights and laws are unnecessary for an upper estimate using the actual root laws. For a finite pole in residue characteristic greater than three let $\nu_\epsilon$ be the normalized phase law at each sign, assuming for the moment equal total weights for the signs. If it differs from a given common even $\nu$ then the difference from (86) is at most
\[
 \tfrac12\sum_{\epsilon=\pm1} \sup_{0\le r\le 1/2}
   \left|\int\big(\min(r,\|x\|)+B_2(x)\big)\,
                        d(\nu_\epsilon-\nu)(x)\right| .                   \tag{95}
\]
Use (89) before averaging. An unbalanced mass is handled by using twice the actual fractions as the total masses of the two $\nu_\epsilon$ in (95). At 2 and 3 one may allocate the mass arbitrarily between signs for this upper bound, since the removed contact would have been nonnegative. Thus the method also obstructs a fixed linear ratio when these two signed laws approach Haar in this metric, without a restriction on the degree of the chosen test. It gives no such obstruction at a concentrated profile. For instance at the common profile $\delta_0$ the polynomial $u-2$ has margin zero while at $\nu_3$ the cubic-torsion test above has strictly positive margin. The precise remaining arithmetic question is how to extract additional orders when (88) has used up all the automatic ones.

### 1.55 A height consequence over function fields from the same three isogenies

Here is a way to use (92) even without a doubling-invariant test. It gives a geometric bound for a single elliptic point. I separate the argument over function fields, because at a number-field place one cannot simply change the ground field by renaming $j$.

**PROVED-FULL [theorem | unchecked | class].** Let $C$ be a smooth projective connected curve over an algebraically closed field $k$ of characteristic zero. Take $E/k(C)$ nonisotrivial with $D=\deg_C(j)>0$, and $P\in E(k(C))$ nontorsion. At each pole use the Tate phase after splitting, with both signs of the phase and weights summing to the pole order divided by $D$. Let $\mu$ be the total probability on the circle so obtained. With $h=2\widehat h_C(P)/D$, where $\widehat h_C$ uses ordinary degrees for the origin divisor, one has
\[
          \boxed{\quad \|\mu\|_B^2\le (27/2)h,\qquad
                      h\ge \frac{1}{648 D^{4/3}} .\quad}                  \tag{96}
\]
In particular for a finite extension of degree $b$ of a fixed function field of invariant degree $d>0$, the normalized height over the original field is at least $1/(1296 d^{1/3} b^{4/3})$. This particular proof does not use reduction of the constants. For comparison with inverse-square estimates see [Silverman, arXiv:2402.14771](https://arxiv.org/abs/2402.14771) and the [published corrigendum](https://www.sciencedirect.com/science/article/abs/pii/S0022314X25001969). Only the local height decomposition is used here.

**Positive height without a uniform lower bound.** First $h>0$. If $h=0$, choose a positive multiple killing all the finitely many phases. The multiple remains nonzero and the global formula gives at least $1/6$ in our normalization, a contradiction. The same reasoning works over any algebraically closed constants in characteristic greater than three.

**Cyclic degree four.** Take the full symmetric conjugate list over $k(j)$ as in §1.53, transporting to a fixed model over that field. Its height is $h$ and its cusp distribution is exactly $\mu$. Indeed the multiplicity of a pole in the map to the $j$-line counts the local embeddings at it, and adjoining isomorphisms only repeats a pair of signs. Section 1.53 therefore applies unchanged. Compose the degree-two operation twice **on lists with multiplicities**. The two possible height multipliers in (91) are now 1 and 4. Of the nine kernels obtained by two steps, three give the dual backtrack $[2]$, whose phase law is $[2]_*\mu$. The remaining six give precisely the cyclic subgroups of order four, once each. They retain their weights by equality of source and target degrees at each step. Their total cusp probability is
\[
  \frac{(2+[2]_*)^2\mu-3[2]_*\mu}{6}
        =\frac{4\mu+[2]_*\mu+[4]_*\mu}{6}.
\]
In particular it would be incorrect simply to keep the two-step average and call all nine kernels cyclic. Apply (91) to the six. With $a''=(a_{4m})_m$,
\[
       4\|a\|^2+2(a,a')+4(a,a'')\le30h .
\]
Use three copies of this and thirteen of (92), obtaining
\[
             38\|a\|^2+32(a,a')+12(a,a'')\le207h .
\]
On each chain $m=2^i r$ for $r$ odd, the left side is the quadratic form of the trigonometric polynomial
\[
              38+32\cos\theta+12\cos(2\theta)
                  =46/3+24(\cos\theta+2/3)^2 .
\]
Indeed integrate against the squared absolute value of the Fourier polynomial of the chain and then pass to the limit in $\ell^2$. The lower bound $46/3$ gives $207\cdot3/46=27/2$ as claimed.

**Cost of the atoms.** For any atomic probability of finite support with masses $b_i$ we have
\[
                           \|\mu\|_B^2\ge\tfrac16\sum_i b_i^3 .             \tag{97}
\]
For a direct verification take $F(x)=\mu([0,x))-x$, periodically continued and centered by its mean. Its slope away from atoms is $-1$ and the jumps are $b_i$. Parseval gives $\|\mu\|_B^2=2\int F^2$. Integrate the derivative of $F^3$ on the complementary intervals. The increase over a jump of size $b$ from any value $y$ is $3b(y+b/2)^2+b^3/4$. Summing proves (97).

At a pole of order $e$ the phase denominator divides $e$ except possibly for a half phase. Indeed the Tate parameter is in the ground completion, and after identifying $E$ with the Tate curve any local conjugate changes the point by at most a sign. If the point itself does not descend, its abscissa still does. For distance strictly between 0 and $1/2$ the Tate abscissa has exact valuation $e$ times that distance by the unique leading term. At $1/2$ and for odd $e$ the sign may matter. To avoid this issue altogether, use the following slightly stronger counting observation. For a rational phase of denominator $m>2$ the atom at either sign has mass at least $m/(2D)$ by the preceding argument. For denominator two the two signs coincide, giving mass at least $1/D=2/(2D)$ even if $e$ is odd. For denominator one the same bound is immediate.

There are at most $M^2$ rational classes of denominator $\le M=D^{1/3}$ by summing the integer denominators. If they have mass at least $1/2$, Jensen gives $\sum b_i^3\ge1/(8M^4)$. Otherwise the remaining atoms give $\sum b_i^3\ge M^2/(8D^2)$. With (97) and the first half of (96) this proves the second half.

**Boundary checks.** On $E_s$ take the point with $u=0$ over $k(\sqrt s)$. Then $D=4$, $\mu=\delta_0$, $h=1/6$, by (89), and $P$ is nontorsion. For a point on the 3-division curve $h=0$ while $\|\mu\|_B>0$, so nontorsion is essential. For a single atom, and more generally for a uniform cyclic grid, (97) is exact. At degree one there is at most one pole and a rational point on a quadratic twist can still have an exceptional half phase. The lower bound at $D=1$ is $1/648$. If $j$ is constant, nonzero constant points on a constant elliptic curve can have height zero in these units and the comparison does not apply.

### 1.56 A stronger geometric bound by reduction at seven

**PROVED-FULL [theorem | unchecked | class].** Set
\[
                 L(X)=1+\log(3+2\log(4X))\qquad(X\ge1).
\]
In the notation of (96) one has
\[
    \boxed{\quad h\ge \frac{2^{-26}}{D L(D)^2}.\quad}                    \tag{98}
\]
Thus in a finite extension of degree $b$ with original invariant degree $d$ one has $\widehat h_{\rm original}(P)\ge 2^{-27}/(b L(db)^2)$. The loss is a squared iterated logarithm, with no constant depending on the coefficients or the genus. The restriction to *geometric* heights is essential to this proof.

The argument has three steps. Use (96) and the scalar Frobenius at one good place in characteristic seven. Reduce a polynomial at seven and keep **all** parts of its degree, including any loss of horizontal degree. Finally detect the torsion distribution of this reduction in characteristic zero. I use the idea of comparing a conjugate list with its scalar Frobenius image from [*Elliptic Lehmer bounds over global fields*, research draft, §§4–6](https://hexagonmath.org/pdf/2611.00887v1#page=8). The quantitative argument here uses the isogeny energy of §1.55 for the diagonal loss, giving a two-list proof for this model. The draft's theorems are not assumed.

Let $G$ be the primitive irreducible polynomial for the normalized abscissa on $E_s$ over $k(s)$. Its degree $n$ in $u$ is at most $D$. Indeed after adjoining $s$ the isomorphism to the normalized model is unique up to sign, so the abscissa is rational over $k(C)(s)$ and $[k(C)(s):k(s)]\le D$. Its geometric height as in (89) is $h$. We prove (98) with $n$ replacing $D$.

**A characteristic-seven lemma.** Over any algebraically closed field of characteristic seven, if $G_0$ is primitive irreducible with $u$-degree $n_0\ge1$ and represents nontorsion, then
\[
                         n_0 h_{G_0}\ge 1/580 .                           \tag{99}
\]
Here the normalized base is again $E_s$ with $h(j)=2$. All local computations in §§1.52–1.53, (91), and the energy upper bound of §1.55 remain valid in this characteristic. To see explicitly the possible inseparability issue, take a list of the geometric conjugates with each point repeated by the inseparable degree. For any place, the points above it, counted on the source curve with their local degrees, give exactly this list in an algebraic closure of the completion. This follows first for the maximal separable subextension and then from the unique extensions of the embeddings and of the places through the purely inseparable part, with residue field already algebraically closed. The average over conjugate lists of two distinct heights is unchanged by those repetitions. The isogenies in (92) have degree prime to seven, and the degree ratios of the two cubic $j$-functions are still one on every component. The local formulas used to prove (89) are unchanged in characteristic seven. Hence both the height computation and (96)'s first inequality apply. Nonzero nontorsion points have positive height by the argument of §1.55.

Take all $n_0$ roots with both signs of the ordinate, and include also the list from $s\mapsto-s$ transported by $(u,y')\mapsto(-u,i y')$, $i^2=-1$. The resulting list $S$ of size $N=4n_0$ is taken with multiplicities. Over $k(s)$ it is a union of complete orbits, and its phase law at **each** cusp is the common mean $\mu$ over the two. At the good place $s=0$ the curve is defined over $\mathbb F_7$, of trace zero by pairing $u$ with $-u$ in the point count. The square of arithmetic Frobenius on points is therefore $[-7]$. Let $\sigma$ act by the inverse of the 49th power map on constants and fix $s$. Compare $S$ with $S'=[-7]\sigma S$. Their heights are $h_{G_0}$ and $49h_{G_0}$ and their cusp laws are $\mu$ and $[7]_*\mu$. This last assertion uses the fact that $\sigma$ fixes both cusp parameters and preserves orders.

At $s=0$, group the entries of $S$ according to each point on the normalizations over this parameter, retaining separate blocks for repeated copies. In a block of local degree $e$, there are $e$ entries including repetitions. Each of the $e$ entries in the corresponding transformed block of $S'$ has the same reduction as every entry in the initial block by the Frobenius equation. The two blocks can be compared over a common algebraic closure of the completion, extending $\sigma$ by its action on the coefficient field of the local Laurent series. All $e^2$ differences have formal depth at least $1/e$ in base units. Indeed lift the common reduction to the base power series ring by smoothness. The difference of any entry from this lift is formal over its own local extension of ramification at most $e$, so has depth at least $1/e$ or is zero. Subtract and use the integral formal law. The cross differences themselves are nonzero by the two different heights.

Thus the average of the formal terms in (91) is at least $1/N$. The whole Bernoulli term is bounded below by $-(27/2)\cdot 7h_{G_0}$ by Cauchy and (96) on the two lists. The global average of the differences is $50h_{G_0}$. This gives $1/(4n_0)\le(50+189/2)h_{G_0}$ and proves (99). This argument includes curves with wild covers above $s=0$. Simply dividing a lower bound on a single pair by the number of embeddings would have lost the local factor $e$.

**Controls.** The same model with $u=0$ has $n_0=1$, $h_{G_0}=1/6$ in characteristic seven. The curve at the comparison place has eight points over $\mathbb F_7$ and the numerical coefficient above is $144.5<145$. The block $e=2$ contributes at least $4/2=2$ to the unnormalized sum. In the supersingular step the single Frobenius is not the integer $[-7]$, even by degrees. Taking a torsion list of order eight would allow actual coincidences under the scalar and destroys the distinct-heights argument.

### 1.57 Accounting for disappearing roots

Return to characteristic zero and set $H_*=n h_G$. If $H_*\ge 1/600$ we are done, so assume the reverse strict inequality. Use any extension to $k$ of the 7-adic valuation, for example by taking a Gauss valuation on a transcendence basis and extending to its algebraic closure. Scale $G$ to have integral coefficients with at least one unit coefficient. Let $\bar G$ be its nonzero reduction, now working over algebraically closed residue constants. Write
\[
   \bar G=V(s)G_1,\quad G_1\ \text{primitive},\quad
   n_1=\deg_u G_1,\quad d_1=\deg_{\rm wt}\bar G,\quad
   l=\deg_s V,\quad l_\pm=\operatorname{ord}_{\pm1}V .
\]
The weighted degree uses weights $(3,1)$ as in §1.51. Factors below are counted with multiplicity.

The Haar integral of $T$ is especially convenient here. Denote normalized Haar measure by $dx$. By (89) we have
\[
   d/6-\int\overline T(G,\|x\|)\,dx=n h_G .
\]
Under reduction each of the two $T$ can only increase since its Taylor coefficients were integral. The weighted degree can only decrease. The formula on the reduction, applied factor by factor, therefore gives the exact splitting
\[
 H_*=\frac{d-d_1}6+\frac{l-l_+-l_-}2+
      \sum_{U\mid G_1}(\deg_u U)h_U
        +\int\big(\overline T(\bar G,\|x\|)-\overline T(G,\|x\|)\big)\,dx . \tag{100}
\]
In this sum $U$ runs over irreducible factors. All four terms are nonnegative, the first two are zero by size, and all the horizontal factors represent torsion by (99). The base factor $V$ is supported at the two nodes. This does **not** prove that $n_1=n$.

Fill the missing $n-n_1$ abscissae with formal symbols of phase zero. More precisely set
\[
   n\mu_*=(n-n_1)\delta_0+\sum_{U\mid G_1}(\deg_u U)\mu_U,\qquad
   \mu=\mu_G .
\]
Write $\widehat\mu(m)=\int\cos(2\pi m x)d\mu(x)$, and use the same convention for $\mu_*$. By (89) and (36) the nonnegative difference of $T$ in (100) is the following function of $x$:
\[
           H_*+ n\int B_2(x-y)d(\mu_*-\mu)(y).
\]
Indeed the added atoms have zero contact, and the base factors add just a constant. Subtract the Haar mean to obtain the convolution identity. Taking Fourier coefficients and using positivity **before** subtraction yields
\[
    \left|\frac{4n}{m^2}
                 (\widehat\mu_*(m)-\widehat\mu(m))\right|
                 \le 8\pi^2 H_* \qquad (m\ge1).                          \tag{101}
\]
An arbitrary change of Newton polygons without the integral sign in (100) would not have this stability.

**Torsion integrality.** There are integers $c_a$ supported on $1\le a\le 4n$ such that
\[
                  4n\widehat\mu_*(m)=\sum_{a\mid m}a^2 c_a
                   \quad (m\ge0),\qquad \sum_a a^2 c_a=4n .             \tag{102}
\]
Here every positive integer divides zero. The $c_a$ may have either sign.

To verify (102), the $4(n-n_1)$ missing symbols are dealt with by $a=1$. For a horizontal factor take the actual list over the $j$-line of §1.56 with the two signs of the ordinate and the two $s$-embeddings. Its length is four times the abscissa degree, including inseparable multiplicities. Write the exact torsion order as $q b$ with $q=7^e$, $(7,b)=1$. On the geometric generic elliptic curve over the $j$-line the full set of points of order $q b$ is transitive up to simultaneous sign. We use the standard connected modular cover with an oriented basis of $E[b]$ and a generator of the kernel of degree-$q$ Verschiebung, as in [Poonen, *Gonality of modular curves in characteristic p*, §1.2, pp. 1–2](https://math.mit.edu/~poonen/papers/gonality.pdf#page=2). Its group is $(\mathrm{SL}_2(\mathbb Z/b)\times(\mathbb Z/q)^\times)/\{\pm1\}$, with the trivial-factor conventions. The ordinary generic fibre suffices. Frobenius to the $q$-twist identifies the geometric $q$-torsion points with the Verschiebung kernel as Galois sets. The special linear group acts transitively on primitive vectors, by completion to a determinant-one basis. Extending algebraically closed constants preserves geometric connectedness. The extra signs in the list remove the ambiguity of a common sign, including order two. Consequently each point occurs with equal integral multiplicity in the list.

This multiplicity is divisible by $q$. At a cusp, after a separable extension splitting the curve, a point of order $qb$ has a Tate representative of phase of exact 7-part $q$. In characteristic seven there is no geometric 7-torsion in the roots of unity. The period has order one in base units over the $j$-line. To see the precise inseparability, work inside a separable closure of the completed base. For a Tate point defined over a finite separable extension one may take its representative in that same extension by Tate uniformization. A point of order 7 cannot occur over any such extension. Otherwise the representative raised to the seventh power is a period power with exponent prime to 7, forcing a seventh root of the period into the separable closure, although the period has order one in the original base. More generally, if the point is defined over an extension of inseparable degree $7^i$, applying the relative $7^i$-power Frobenius gives coordinates in the separable closure. Applying Verschiebung back makes $[7^i]P$ separably defined there. This requires $i\ge e$. The argument also applies when passing from an abscissa to the point, since the ordinate extension is separable, and the normalized models and the $s$-map require only separable changes. Thus counting the complete conjugate list supplies the claimed multiple of $q$.

For the prime-to-seven part, include each primitive pair modulo $b$ once and take the phase coordinate. Its Fourier sum at $m$ is $\sum_{d\mid b,\ d\mid m}\mu_{\rm Mob}(b/d)d^2$, by removing the common divisors from the full square. For the $q$ part include the primitive phase residues with multiplicity $q$. Their Fourier sum is 1 for $q=1$ and otherwise
\[
                  q^2{\bf1}_{q\mid m}-7(q/7)^2{\bf1}_{q/7\mid m}.
\]
The two parts are independent on the full set, so the product has the shape of (102). All indices used are at most $qb$. The total length contributed is at least $q\varphi(q)J_2(b)$, with $\varphi(1)=J_2(1)=1$, and this is at least $qb$ since $J_2(b)\ge b$. This proves the support assertion.

**Checks at the boundary.** A primitive pair of order two has Fourier sum $4{\bf1}_{2\mid m}-1$. At order seven the list including inseparability gives $49{\bf1}_{7\mid m}-7$, of length 42. Without that multiplicity the leading coefficient would be 7, violating integer divisibility by 49. The polynomial $7u+s-1$ genuinely loses a horizontal root on reduction. Its remaining factor has $l=l_+=1$ and the missing symbol has law $\delta_0$. This tests the bookkeeping of (100), without satisfying the small-height assumption. A vertical factor $s-2$ would cost $1/2$ in (100) and is excluded.

### 1.58 Recovering the integer coefficients

Let $M=4n$, $Y=3+2\log M$, and for $a\le M$ set
\[
                z_a=\frac{4n}{a^2}\sum_{m\mid a}
                              \mu_{\rm Mob}(a/m)\widehat\mu(m).
\]
By (101)–(102) one has $|z_a-c_a|\le 8\pi^2\zeta(2)H_*<1/2$. This uses **absolute** error for every index, including those where the reduced spectrum has cancellations. Therefore
\[
             4n\le\sum_{a\le M}a^2 c_a^2
                         \le4\sum_{a\le M}a^2|z_a|^2 .                    \tag{103}
\]
Indeed $c_a^2\ge c_a$ for integers of either sign, and $|c_a|\le 2|z_a|$ when nonzero.

We record the norm estimate for clarity. On sequences indexed by $1,\ldots,M$, with the ordinary Euclidean norm, put $(U_q v)_a={\bf1}_{q\mid a}v_{a/q}$. These are contractions and $U_j U_q=U_{jq}$. Then
\[
 \left\|\sum_{q\le M}\frac{\mu_{\rm Mob}(q)}{q}U_q\right\|
                  =\left\|\prod_{\ell\le M\ {\rm prime}}(1-U_\ell/\ell)\right\|
                  \ \le\ 64(1+\log Y).                                    \tag{104}
\]
For primes up to $Y$ take the product of $1+1/\ell$. With $t=1/\log Y$ its logarithm is at most
\[
                   \log\zeta(1+t)+t\sum_{\ell\le Y}\log\ell/\ell
                    \le\log(1+1/t)+2 .
\]
For the last inequality take $j=\lfloor Y\rfloor$, use $\lfloor j/\ell\rfloor\ge j/(2\ell)$ for $\ell\le j$ and $\log(j!)\le j\log j$. For larger primes let $S=\sum_{Y<\ell\le M}U_\ell/\ell$. Each output index is divisible by at most $\log M/\log Y$ such primes, so Cauchy followed by summation gives
\[
                 \|S\|^2\le\frac{\log M}{\log Y}
                              \sum_{a>Y}a^{-2}\le
                            \frac{\log M}{(\log Y)(Y-1)}<1 .
\]
Entrywise in absolute value the product for the larger primes is dominated by $\exp S$ by expansion, since all operators commute and have nonnegative entries. Thus it costs at most $\exp(1)$ and (104) holds, even with $e^3$ in place of 64.

Apply (104) to $v_m=4n\widehat\mu(m)/m$. Its output is $a z_a$. By (96) and (103),
\[
       4n\le 4\cdot64^2 L(n)^2(4n)^2\pi^2(27/2) h_G .
\]
The constant $64^2\cdot16\pi^2(27/2)$ is less than $2^{24}$. This proves (98), with slack also for the alternative $H_*\ge1/600$. For a fixed curve the exponent of the extension degree is optimal up to the iterated logarithms, since $[m]Q=P$ gives height $h(P)/m^2$ in extension degree at most $m^2$.

**Scope and witnesses.** The example $u=0$ in §1.55 and its division points test positive height. The points of nonzero 3-torsion have the same kind of stable integral spectrum on reduction but (96)'s upper energy estimate fails for them. The use of $c_a^2\ge c_a$ already fails at $c_a=1/2$. At $n=1$ the truncation size in (104) is four, $Y>5$ and the large-prime part is the identity. For the input $v_1=1$ with all others zero the output is $(1,-1/2,-1/3,0)$. These calculations test the Möbius factor and the direction of the index shift. Neither (96) nor (98) asserts an arithmetic number-field height lower bound. In particular the geometric phase laws used in (102) come from reduction of a whole horizontal polynomial over the parameter line.

### 1.59 A mixed determinant with the actual two integral lattices

The next calculation addresses R4's determinant question. Let a polarized abelian variety over $k$ be $k$-isogenous to $E^m\times C$, where $E$ is non-CM and the action on the rational Tate space of $C$ is commutative. This holds for a CM complement with all the CM actions defined. Allow $C=0$. Fix a prime $\ell$, and use a representative of the $k$-isogeny class of $E$ minimizing the index of the two-column ambient lattice as in *R4 §1.12* *(private archive)*. In rational product coordinates let $\Lambda$ be the Tate lattice, $L$ its projection to the elliptic block, $L_0$ its intersection with that block, $M$ the sum of the two column projections of $L$, and $Z=M\oplus M$. Write $P$ for the symmetric matrix on the multiplicities in a basis of $M$. The alternating form on this block is $P$ times the standard determinant on the two period coordinates. The two blocks are orthogonal because there is no common simple factor. In particular the form pairs $L$ integrally with $L_0$, even if it fails to pair $L$ integrally with itself.

Let $\mathscr O$ be the projected $\mathbb Z_\ell$-span of Galois on the elliptic representative. Let $\mathscr D$ be the projection of the part of the **joint** span acting as zero on $C$. Use the lengths
\[
 I=\operatorname{len}(M_2(\mathbb Z_\ell)/\mathscr O),\quad
 J=\operatorname{len}(M_2(\mathbb Z_\ell)/\mathscr D),\quad
 l=\operatorname{len}(Z/L),\quad l_0=\operatorname{len}(Z/L_0).
\]
The spans are closed orders or ideals by finite generation and compactness. The first index is finite by [Serre's open image theorem, also Lombardo, Thm 1.1](https://msp.org/ant/2015/9-10/ant-v9-n10-p06-p.pdf). The second is controlled in the proof.

**PROVED-FULL [theorem | unchecked | class].** Including non-étale reductions, one has
\[
 \boxed{\quad -v_\ell(\det P)\le (l+l_0)/2
                   \le m(I+J)/4\le mI .\quad}                            \tag{105}
\]
In particular there is a half-index bound $mI/2$ when $\mathscr D=\mathscr O$. For a general CM complement this last half-index bound can fail by the full factor two even in either étale Cartan case.

Here is a proof at all primes. Complete the identity to a basis $1,A,B,C'$ of $\mathscr O$. The images of the last three in matrices modulo scalars have determinant of valuation $I$. On the ambient rank-three quotient the bracket identifies its exterior square integrally with the trace-zero matrices. In the basis $e_{11},e_{12},e_{21}$ it gives $e_{12},-e_{21},e_{11}-e_{22}$. Thus the brackets of our basis span a lattice of index valuation $2I$ in the trace-zero matrices. They lie in $\mathscr D$ because the other action commutes. The element $A[B,C']$ belongs to $\mathscr D$ as well and has trace of valuation $I$, by alternation and the value one on this ambient basis. Trace maps matrices onto $\mathbb Z_\ell$, including at 2. This proves $J\le3I$.

Minimization can use the index $[Z:L]$ alone, because target changes do not change the projected abstract lattice $L$. For any row modulo $\ell$ other than zero its image on $\bar L=(L+\ell Z)/\ell Z$ has dimension at least $m/2$. Otherwise make the row the second coordinate. If some Galois matrix has a unit lower left entry, stability forces the entire first projected space into the second, contrary to spanning. Hence shrinking the second period basis vector by $\ell$ gives a stable adjacent period lattice. The new $M$ is enlarged by the second projection divided by $\ell$. With $u$ the deficient dimension this cuts the index by $\ell^{m-2u}$, impossible. Every such change is a cyclic quotient up to a homothety, defined over $k$.

By first projecting a matrix subspace to row one and then taking the kernel there, its products with $\bar L$ span at least $m/2$ times its dimension. A two-dimensional row image gives all $m$ output directions and a one-dimensional one gives at least $m/2$. Now $\mathscr O L\subset L$ and $\mathscr D L\subset L_0$. Apply this dimension estimate to the reductions of $\ell^{-j}\mathscr O\cap M_2(\mathbb Z_\ell)$ and similarly for $\mathscr D$, and sum codimensions over $j\ge0$. Smith form gives $l\le mI/2$ and $l_0\le mJ/2$. The determinant of the pairing from $L\times L_0$ has valuation $2v_\ell(\det P)+l+l_0\ge0$, proving (105). In the one-copy case minimization makes $L=Z$ directly by taking its own period lattice.

### 1.60 The two diagonal depths in a Cartan

Suppose $\mathscr O$ contains an element whose reduction has two distinct geometric eigenvalues. Split these by the unramified extension of degree at most two, with integers $R$. The integral spectral projectors belong to $\mathscr O_R$ by Hensel lifting the roots of the characteristic polynomial and dividing by their unit difference. In a basis of the two eigenlines this gives
\[
 \mathscr O_R=\begin{pmatrix}R&\ell^a R\\ \ell^b R&R\end{pmatrix},
 \qquad
 \mathscr D_R=\begin{pmatrix}\ell^rR&\ell^a R\\ \ell^b R&\ell^sR\end{pmatrix},
 \quad r,s\le a+b=I.                                                        \tag{106}
\]
Indeed the projectors isolate all four entries. Taking brackets with the projectors puts the off-diagonal entries in the ideal. Their products give both diagonal entries at depth $I$. These formulas for lengths are unchanged by unramified scalar extension.

**PROVED-FULL [theorem | unchecked | class].** Put $t=\min(r,s)$. Then
\[
 -v_\ell(\det P)\le
      \lfloor m/2\rfloor\max(I,2t)+(m\bmod2)\min(a,b).
                                                                            \tag{107}
\]
One may replace $t$ by any smaller nonnegative exponent making the pairing integral on $L\times L$ after scaling by that power of $\ell$.

In fact $L_R=U\oplus W$, $U+W=M_R$, by the projectors. In the split case both projected images modulo $\ell$ have dimension at least $m/2$ by minimization. In the nonsplit case the two dimensions agree by conjugation and the sum spans. Pairing with $\mathscr D_R L_R$ gives
\[
        P(U,U)\subset\ell^{-b}R,\quad P(W,W)\subset\ell^{-a}R,\quad
        P(U,W)\subset\ell^{-t}R .
\]
For the last estimate use either diagonal entry against the other summand. Choose a simultaneous elementary-divisor basis for the two lattices, scaled to be a basis of their sum. Each basis vector then belongs to at least one of $U,W$. Order the lines so $a\ge b$. Put the $u$ vectors outside $U$ in the first part, and the remaining $m-u$ in the second. We have $u\le m/2$. In a determinant term with $j$ crossings in each direction the denominator exponent is at most
\[
                       (u-j)a+(m-u-j)b+2jt.
\]
Maximizing for $0\le j\le u\le\lfloor m/2\rfloor$ proves (107). In particular, when the projected form is integral across the two summands, one recovers the half-index bound even in the presence of other common subquotients.

**Boundary.** For $m=1,a=b=1$, (107) costs at most one even if $r=s=2$. For $m=2$ the depths $r=s=1$ still give two, and $r=s=2$ allow four. The scalar-plus-$\ell M_2$ order has no eligible simple spectrum modulo $\ell$ and uses (105). Taking the full matrix order gives $I=J=0$, consistent with an integral product polarization.


### 1.61 Sharpness with an actual principal polarization

**PROVED-FULL [counterexample | unchecked | class].** For $m=2$ both (105) and (107) are sharp on polarized threefolds with one CM elliptic complement. One can have $I=2a$, $J=6a$, $-v_\ell(\det P)=4a$, and minimum elliptic row cost $\ell^{2a}$ even when allowing **any** isogenous elliptic target of the non-CM type. This concerns transfer through morphisms. The ground degree varies, and it gives no counterexample to a height lower bound polynomial in that degree.

Use $C:y^2=x^3-x$ and a fixed non-CM $E/\mathbb Q$, for example the Legendre parameter 3 (nonintegral $j$). Work first over $\mathbb Q(i)$. For every sufficiently large prime $\ell$, the two individual images on the Tate modules are $\operatorname{GL}_2(\mathbb Z_\ell)$ and $\mathbb Z_\ell[i]^\times$, respectively, by Serre and [Lombardo, Theorem 1.5](https://arxiv.org/abs/1506.04734). The joint image is their full common-determinant product. Indeed the derived subgroup on the first factor contains $\operatorname{SL}_2$ by the elementary unipotents and diagonal conjugation, and the derived subgroup on the other is trivial. The determinant constraint follows from the Weil pairings.

Choose symplectic bases in which the CM action of $i$ on $C$ is the standard quarter turn, also used to choose a Cartan on $E$. For $C$ start with an order generator and its image by $i$ and adjust the unit determinant by the surjective norm in the unramified or split ring. Write $R$ for the unramified splitting ring as in (106). Use the vectors $t_\pm=(1,\pm i)$ on $E$, $c_\pm$ in the identical frame on $C$, and $v_\pm=(1,\pm i)$ on the multiplicity space. Here $i$ denotes a chosen square root in $R$. These are bases in pairs. Put $h=\ell^a$, $q=h^2$ with $a\ge1$. Pass to the finite field extension given by the preimage of the following open subgroup. In the eigenbases take
\[
            g=\begin{pmatrix} u & h b_1\\ h b_2 & w\end{pmatrix},
          \qquad c=\operatorname{diag}(u',w'),\qquad
                    u\equiv u',\ w\equiv w'\pmod q
\]
with the common determinant condition. The equations descend in the nonsplit case by interchanging the signs. Closure follows from $h^2=q$. It is enough to use the stabilizing condition modulo $q$.

The simultaneous diagonal pairs generate the full diagonal order on extending scalars. In particular a unit with distinct residual eigenvalues gives the two projectors. Off-diagonal entries of ideal exactly $hR$ occur. For instance take $u=w=\sqrt{1+h^2}$ in $\mathbb Z_\ell$, both $b_j=1$, and $c=1$. Isolate the two off-diagonal entries with the projectors, giving them purely on $E$. Multiplication gives both pure diagonal entries at depth $2a$, and the congruences forbid shallower ones. This proves the claimed ideals, also when the Cartan is nonsplit.

In the product $X=E^2\times C$ keep the original lattice at all other primes. At $\ell$ take the following sublattice after extending to $R$:
\[
 \begin{split}
 x v_+\otimes t_++h y v_-\otimes t_+
         +h z v_+\otimes t_-+w v_-\otimes t_- ,
 \qquad
 (\gamma_+ x+q u_0)c_+ +(\gamma_- w+q v_0)c_- ,
 \end{split}                                                                \tag{108}
\]
where the six coordinates run independently through $R$ and $\gamma_+\gamma_-=-2$. Choose the $\gamma$'s to be conjugates in the nonsplit case by norm surjectivity. Thus (108) descends. It is stable because off-diagonal entries move the unrestricted coordinates into the $h$ entries and the $h$ entries back at depth $q$. It contains $qT_\ell X$ and has index $h^2 q^2=q^3$. The resulting abelian variety exists over the indicated field by quotienting $X$ by the stable subgroup represented by the lattice divided by $q$, modulo the old lattice, and rescaling the rational identification.

Use the product polarization divided by $q$ in the indicated rational identification. Its pairing is integral on (108) because $v_\pm^t v_\pm=0$, $v_+^t v_-=2$, and the only possible nonintegral cross term cancels by $2+\gamma_+\gamma_-=0$. The index makes the form unimodular. At every other prime division by $q$ is a unit. Thus we obtain a principal polarization over the field by positivity, geometric integrality and Galois invariance of its homomorphism. If a very ample line over that field is wanted, pull back the Poincaré bundle along the graph and take its cube. This multiplies the height by six.

Here $M$ is the standard lattice, $l=2a$, $l_0=6a$, $P=q^{-1}I_2$. The choice is minimizing. Every primitive period row on $L$ has an image containing a primitive vector, as is seen on (108) after extending scalars. A change to another period lattice is, up to homothety and integral bases, shrinking the second basis vector by $\ell^b$. The new $M$ grows by index at least $\ell^b$, offsetting both changes of volume. This works at all primes.

A geometric map to an elliptic target of the specified type factors through a primitive multiplicity row $(x_1,x_2)\in\mathbb Z^2$ with its connected quotient followed by an isogeny. This follows by identifying the target rationally with $E$ and using $\operatorname{End}_{\overline{\mathbb Q}} E=\mathbb Z$. The connected quotient uses **exactly** the lattice image of that row. Its index in the lattice of $E$ is one away from $\ell$, and at $\ell$ it is
\[
 \ell^{\min(a,v_\ell(x_1+i x_2))+\min(a,v_\ell(x_1-i x_2))}
                                    \ \mid\ (x_1^2+x_2^2).
\]
Indeed at least one of the two entries is a unit, and both are units for an inert prime. The cost is $q(x_1^2+x_2^2)$ divided by that index, by composing with the quotient-to-$E$ isogeny. This is at least $q$ and equality holds at $(1,0)$. Thus even the minimum row cannot generally be bounded by a constant times $\ell^{I/2}$ in a mixed product. At the purely local smallest split test $\ell=5,a=1$, the row $(1,2)$ has index 5 and cost 25. Omitting the CM coordinates in (108) while leaving the factor $1/q$ yields a nonintegral pairing already on the two unrestricted vectors.


### 1.62 Absolute height and torsion through all B5 kernels

Here is a positive arithmetic result for the curves of §1.18. Retain (121) in R4, requiring $p\ge5$ prime, and write $E$ for (24) over $K_1$ with $s=I\beta$. The support means the set of **geometric valuations** where $j$ has a pole, or equivalently the union of all places above the chosen poles in any common field. Thus the two conjugates are disjoint, despite using exactly the same rational primes.

**PROVED-FULL [theorem | unchecked | class].** Let $A/F$ be any positive-dimensional abelian variety geometrically isogenous to a product of powers of such curves with pairwise disjoint supports, and an arbitrary CM part. Allow independent $p_i$ and arbitrary multiplicities, twists, isogeny kernels and embeddings. Use the all-CM input as in R4 §1.3. The full literal [HeightGap](../../statements_only/statements_only/LangSilvermanConjecture.lean#L357-L359) holds with
\[
 M=2^{24}g^7,\quad U=(2D)^M,\quad V=U^M,\quad
 \vartheta=2^{12}g^5,\quad B_{\rm abs}=V^{10\vartheta},
 \qquad D=[F:\mathbb Q],\quad g=\dim A .
                                                                            \tag{109}
\]
If the projection of a point to a type with parameter $p_i$ is nontorsion in the rational isogeny category, then $h_A(P)\ge p_i/V^3$. On the elliptic models themselves the estimate before row transfer is quadratic in $p_i$. The height scale for the invariant is quartic. Consequently this result does not give the linear generating-point estimate for the exceptional family.

Use a field $k$ containing $F$, each of the indicated fields $K_1$, the fields in R4 §1.3 for the CM part, the full Hom field for the chosen models and $A$, and if necessary $F(A[15])$. Write $d=[k:\mathbb Q]$. One may take
\[
              d\le U^{g+6}\le V^{1/16}.
\]
Indeed the elliptic fields cost at most $8^g$, the level $15^{4g^2}$, the initial endomorphism field at most $3^{16g^4}$, and the further CM and Hom factors at most $3^{4g^4}2^g15^{4g^2}3^{16g^4}$ as in *R4 §1.62* *(private archive)*. All complementary CM reductions are good there by potential good reduction and semistability. For the proof on one model use any $k\supset K_1$, with $d$ denoting its actual degree.

In the notation of §1.18, set $X=1+h(j(E))$. The prime windows give
\[
       p^4/3\le H\le p^4,\qquad H+1\le X\le H+5,\qquad
       n_w=2p e_w,\quad 1\le e_w\le d
                                                                            \tag{110}
\]
at the poles in $k$, with $e_w$ the ramification above the original pole of $K_0$. In fact $H=p\sum_{i=1}^{p-1}\log q_i$, and $J\le(\log1728)/2<4$. The normalized finite weights $n_w\log Nw/d$ sum to $H$.

### 1.63 The elliptic lower bound and the stable cyclic orders

**PROVED-FULL [theorem | unchecked | class].** Uniformly with this $d$, one has
\[
 \widehat h_E(P)\ \ge\ p^2/(2d)^{60000}
           \quad(P\in E(k)\text{ nontorsion}).
                                                                            \tag{111}
\]
Here and through §1.66, elliptic heights use the origin. For $Q=[2p]P$ the order of the phase at $w$ divides $e_w$. For any phase of order $m\le d$ and $L=2d^2$,
\[
 \sum_{j=1}^{L-1}\frac{2(L-j)}{L(L-1)} B_2(jx)
 \ \ge\ \frac{L/m^2-1}{6(L-1)}
 \ \ge\ \frac1{12d^2}.
                                                                            \tag{112}
\]
To see this, include the diagonal on the $L$ consecutive multiples and retain just frequencies divisible by $m$ in the Fourier series. The diagonal then costs $L/6$. At finite good places intersections are nonnegative, and §1.20 gives the infinite lower bound $-8-3J\ge-20$ on summing with weights. Thus
\[
                4p^2 L^2\widehat h_E(P)\ge H/(24d^2)-20.
\]
For $H\ge960d^2$ this gives $p^2/(2304d^6)$, using (110).

Otherwise $p^4<2880d^2$ and $X\le 965d^2$. Here is an explicit small-height fallback. Put $N=(2d)^{2000}$. If $\widehat h(P)<N^{-5}$ then among $6N$ positive multiples take $N$ in a sixth-circle sector at one embedding, of heights $\le36 N^{-3}$. The archimedean discrepancy alone is at least $1/(10^4d)$ by *R4 §1.2* *(private archive)*, while [Baker–Petsche, Thm 8](https://arxiv.org/abs/math/0507228v1) gives at most $144 N^{-3}+(\tfrac12\log N+X/12+16/5)/N$, strictly smaller. The curve is already split semistable. This proves (111).

**Cyclic orders.** For a cyclic $k$-isogeny out of $E$ of degree $b$, put $B_0=\prod_{\ell\mid b}\ell^{\lceil v_\ell(b)/2\rceil}$. If the toric intersection of its kernel has order $a_w$ at $w$, the target pole order is $n_w a_w^2/b$. This follows from first dividing by the toric roots and then the period subgroup in the Tate uniformization. Integrality gives
\[
      B_0/\gcd(B_0,a_w)\mid n_w
\]
by taking valuations. The intermediate quotient of order $B_0$ exists over $k$ since the subgroup is characteristic. Its pole mass at $w$ is the original times $\gcd(B_0,a_w)^2/B_0$. Therefore, with $\epsilon=0$ when $p\nmid b$ and $\epsilon=1$ otherwise,
\[
 \frac{B_0 H}{(2p^\epsilon d)^2}
       \le h(j_{\rm mid})\le 48 X+12\log B_0+100,\qquad
                 b\le 2^{44}(p^\epsilon d)^8 .                            \tag{113}
\]
The upper height comparison is *R4 (3)–(4)* *(private archive)* and the stable isogeny inequality. For the last estimate use $H\ge200$, $X\le H+5$, $\log B_0\le\sqrt{B_0}$, and $b\le B_0^2$. Applying the same argument to the prime-to-$p$ subgroup controls that part even when $p\mid b$. One cannot simply use $b/a_w\mid n_w$ for a subgroup without a rational generator.

**Small test.** For $L=8,m=2$, (112) gives $1/42$ exactly. A phase of order three at $d=2$ is excluded and gives zero. For $b=\ell^2,a_w=\ell,n_w=1$ the final order is one and the intermediate order is $\ell$. This is local Tate data, realized by a cyclic generator with period projection of order $\ell$ and a primitive $\ell^2$ root of unity factor over the algebraic closure. The stronger direct divisibility would wrongly discard it.


### 1.64 Torsion on all elliptic representatives

**PROVED-FULL [theorem | unchecked | class].** Let an elliptic curve $E_*/k_*$ be semistable, good above 2 and $p$ with $p$ odd, and let $[k_*:\mathbb Q]\le8$. If $k\supset k_*$ has degree $d$ and
\[
                             p>2^{1300}+d^2 ,
                                                                            \tag{114}
\]
then no elliptic curve $k$-isogenous to $E_*$ has a nonzero $k$-point of order $p$.

Suppose one does. The semisimplified $p$-torsion representations of $k$-isogenous curves agree. For an elementary verification first remove the full multiplication subgroup in the isogeny kernel and factor the remaining cyclic kernel into steps of prime order, all defined over $k$. A step of order $p$ retains the line quotient and replaces the original line by an isomorphic quotient via the dual. Other steps are isomorphisms on $p$-torsion. Thus either a vector or a covector of $E_*[p]$ is fixed by $G_k$ and nonzero. Its direction is stable under $G_{k_*}$. Otherwise for some $\sigma\in G_{k_*}$ two independent vectors, or two independent covectors, are fixed over $k\,\sigma k$. By the Weil pairing this field contains $\mu_p$, impossible by $p-1>d^2$. In the covector case divide $E_*$ by the kernel line over $k_*$, so the quotient line embeds in the new $p$-torsion. In either case we have a $k_*$-stable line with a generator $T$ rational over $k$. Write $\lambda$ for its character. Semistability and the good places are preserved by this isogeny.

The line is unramified away from $p$, by good reduction or the unipotent Tate representation on inertia. It is also unramified above $p$. At any such place a nonzero formal $p$-torsion coordinate over $k$ is impossible. In the series for $[p]$ all coefficients of degrees $1$ through $p-1$ are divisible by $p$ because the pullback of an invariant differential is $p$ times itself. In valuation units $v(p)=1$ the linear term is strictly minimal at depth $>1/(p-1)$, while every positive depth over $k$ is at least $1/d$. Therefore $T$ has nonzero reduction, and inertia fixes it since it preserves the line. This uses good reduction at $p$ only on the small model, and no uniform classification of projective images.

Apply global Artin reciprocity to the positive rational number 2. All finite unit factors and all infinite factors are trivial, so
\[
                \prod_{v\mid 2}\lambda(\operatorname{Frob}_v)^{e_v}=1
                                               \quad\text{in }\mathbb F_p .
\]
Here $e_v=v(2)$ on $k_*$. This is the everywhere unramified instance of the isogeny character calculation, compare [Freitas–Siksek, §2](https://www.numdam.org/item/10.5802/jtnb.894.pdf). For each $v$ lift the character value to a root of the Weil polynomial at $v$ using a common reduction above $p$ and arithmetic Frobenius. Their product with exponents $e_v$ is an algebraic integer $\alpha$ of degree at most $2^8$. At every complex embedding it has modulus $2^{[k_*:\mathbb Q]/2}$, strictly between 1 and 17. Thus
\[
                 0<|\operatorname{N}(\alpha-1)|\le 17^{256}<2^{1300},
                    \qquad p\mid \operatorname{N}(\alpha-1),
\]
a contradiction.

For §1.62 take $k_*=K_1$. All $q_i>p$ and the good places include 2 and $p$. For **any** $k$-isogenous representative $E'$ take a cyclic isogeny $E\to E'$ and the dual. A point of prime-to-$p$ order $n$ has image under the dual of order at least $n$ divided by the prime-to-$p$ degree. This image generates a cyclic subgroup on $E$. Apply (113) twice. The same works for the full order when (114) fails. The cardinality of a torsion group of exponent $e$ is at most $e^2$. Thus
\[
                \#E'(k)_{\rm tors}\le (2d)^{50000}.
                                                                            \tag{115}
\]
Indeed we need at most $(2^{44}d^8)^4$ under (114) and $(2^{44}(pd)^8)^4$ otherwise, where $p\le 2^{1301}d^2$.

The small field in (114) matters to this example. Its degree controls the norm bound, whereas the enlarged field only enters the formal-coordinate and independence tests. At degree one a good curve of trace $-1$ at 2 gives $\operatorname N(\alpha-1)=4$ exactly, and the positive root modulus still excludes one. A multiplicative model at 2 need not give any such inequality because the local eigenvalue one is possible. For instance the semistable curve $y^2+y=x^3-x$ of conductor 37 has trace $-2$ at 2, is good at 3, and satisfies the good-place hypotheses for every odd $p\ne37$. The small prime 5 does not meet (114).

### 1.65 A pure integral operator on the actual product

For the representative $E$ define $c$ as in *R4 §1.4* *(private archive)*, the least positive integer making every matrix unit on its two period coordinates, repeated on the multiplicity and zero on other types, preserve the actual lattice after multiplication by $c$. We claim
\[
                             c\le p(2d)^{30000}.
                                                                            \tag{116}
\]
First suppose (114) holds. The action of $G_k$ on $E[p]$ is nonscalar. Here is a direct check. If scalar, the orbit of any nonzero formal point under inertia above $p$ has size at most $p-1$. Its positive parameter valuation in units $v(k_w^\times)=\mathbb Z$ is therefore at least $1/(p-1)$ by passing to the maximal unramified extension. If every $p$-torsion point were formal, the sum of these valuations would be at least $p+1$, contradicting $v(p)\le d$. That sum is $v(p)$ by Weierstrass preparation on $[p](T)/T$ since multiplication is nonconstant on the special elliptic curve. If some point has nonzero reduction instead, scalar inertia is trivial, impossible since its determinant is cyclotomic and $p-1>d$. The same argument excludes a scalar action already for $p-1>d$.

There are now at most two globally stable lines in $E[p]$. At each pole $w$ consider the toric line for one prolongation. If all of them were stable, one of the two lines would account for at least $H/2$ in pole mass. Its quotient multiplies that mass by $p$, contradicting $pH/2\le48X+12\log p+100$ by (110),(114). Thus choose a pole where the toric line is not stable.

At a pole let $b_w$ be the largest order of a cyclic $k$-stable subgroup consisting there of Tate roots of unity. It exists by (113) and primary assembly. At the chosen place $p\nmid b_w$, so $b_w\le2^{44}d^8$. When (114) fails choose any pole and use $b_w\le2^{44}(pd)^8$ instead. Since the other types are good at the chosen pole, *R4 (193)–(195)* *(private archive)* gives
\[
                              c\mid n_w b_w^2 .
\]
For clarity, the integral operation on the actual Tate lattice takes a lift in the Raynaud uniformization to its period coordinate, applies the valuation map to the torus cocharacters, and includes the torus Tate module after trivializing the twist. This works even in the residue characteristic by lifting torsion in characteristic zero. It is functorial under isogenies. In rational product coordinates the only nonzero block is $n_w e_{12}$ repeated on this type. Independent left and right Galois translates span multiples of all four matrix units at depth at most $v_\ell(n_w)+2v_\ell(b_w)$, since the toric vector orbit and its determinant-dual span contain the full lattice multiplied by the $\ell$-part of $b_w$. This proves the stated divisibility integrally through the glue. It gives (116) using $n_w\le2pd$ and the small-$p$ bound in §1.64. In particular for large $p$ the cost at $p$ is at most one power of $p$.

### 1.66 The gap and subgroup counts

In the period coordinates of R4 §1.4, pairing the projected column lattice with its pure copies multiplied by $c$ gives $P(x,x)\ge1/c$ for each nonzero projected multiplicity vector $x$. Dual transference, *R4 (7)* *(private archive)*, gives a full rational set of elliptic rows over $k$, each of cost at most $g^{2g}c$. Thus if a type projection of $P$ is nontorsion, one row is nontorsion and
\[
                      h_A(P)\ge\frac{p}{g^{2g}(2d)^{90000}}
                                           \ge p/V^3.                     \tag{117}
\]
Here $d\le U^{g+6}$, rather than just the coarser $V^{1/16}$.

Use a flag by actual simple quotients over $k$. Such flags exist for all $k$-subquotients since the rational simple factors and all Hom are defined. The product of their torsion bounds bounds the torsion of the original group, by the kernel-image sequence on rational points. On each elliptic step (115) applies. On each CM step use $(2d)^{2684354560g^{10}}$ for the torsion bound and for the inverse gap, by *R4 §1.3* *(private archive)* and its all-CM input. Thus $V^\vartheta$ bounds the whole product, since
\[
    g(g+7)2684354560g^{10}/M=160(g+7)g^4\le\vartheta .
\]
In particular the same bound works for any quotient. When all elliptic projections are torsion, quotient by the actual CM subvariety. The image is torsion since the rational elliptic rows are jointly injective up to finite kernel there. An integer $1\le n\le V^\vartheta$ then takes the point into the CM subvariety. If it was nontorsion it remains so, and the restricted embedding gives the CM gap. This gives $h_A(P)\ge V^{-3\vartheta}$ in this case. The torsion bound and the packing argument of §1.1 now prove (109), including $T=0$, $r=0$ and the integer square root. The exponent $10\vartheta M^2$ fits under $\operatorname{ack}(32,g)$ by R4 §1.25. This is the third clause only.

**Witnesses.** Take $p=5$ and the four pairs in R4 (121), namely $(8232,1),(11589,2),(16419,2),(23235,8)$. They give four pole places with order ten over $K_0$, disjoint from the four on the conjugate. Take a product of these two curves with $y^2=x^3-x$, or their powers, and divide by any finite graph subgroup after passing to a field of definition. For a concrete nontorsion row take $x=7^{-4}$ in (24) and adjoin an ordinate. At 7 this has good reduction and formal depth two, hence infinite order by the formal logarithm. One may add this point to any torsion choice in the other factors. Quotienting by a graph of nonzero 2-torsion points preserves nontorsion. A repeated copy has to be counted in the multiplicity, since otherwise disjointness fails. A separate type at a shared pole is outside the hypothesis. At $r=T=0$ the subgroup bound reduces to $B_{\rm abs}$ and includes the origin.


### 1.67 The prime windows exclude the entire residual isogeny

There is a further gain of at least a factor $p$ in (117). We give the stronger result separately. This will use actual point information, in addition to the lattice operator (193).

**PROVED-FULL [theorem | unchecked | class].** For any $k\supset K_1$ of degree $d$, if
\[
                                p>2^{16}d,                                \tag{118}
\]
the $G_k$-module $E[p]$ is irreducible over $\mathbb F_p$. This does not assume a nonzero rational point, nor any classification of modular curves. More generally the assertion applies to any elliptic curve over such a $k$ whose invariant, in the real quadratic field $K_0$, has one pole of order $2p$ at a split prime in each window and no others, with absolute value at most 1728 at both embeddings. The curve need not descend to $K_0$.

Suppose a line is stable, let $E'$ be its quotient and set $H'=h(j(E'))$. We first check a bound for its **finite** pole mass $H'_{\rm f}$:
\[
                         |H'_{\rm f}-H|\le 2^{10} p .                      \tag{119}
\]
The upper bound from (4) in R4 is $H'\le48X+12\log p+100\le 100p^4$. At each embedding a reduced lattice of $E$ with parameter $x+iy$ has $2\pi y\le\log1728+7$ by the modular product estimates. Normalize the shortest vector to have length one. The superlattice of index $p$ has covolume $y/p$ and its shortest length is at least $1/p$, so $y'\le py$ in reduced coordinates. Thus $\log^+|j'|\le 2\pi p y+10\le 18p$. To use a leading coefficient one compare *R4 (300) and the calculation immediately after it* *(private archive)*. For either curve with invariant height $h$ one has
\[
      h-6\log(h+7)-40\le12h_{\rm st}\le h+10 .
\]
Together with $|12h'_{\rm st}-12h_{\rm st}|\le6\log p$, this proves (119) even with ample slack.

Write $m=d/2$, $z_i=\log_2 q_i$, $Z=\sum_i z_i$. Let $h_i\in\{0,\ldots,m\}$ be the sum of the relative local degrees above $\mathfrak q_i$ where the chosen line is toric. At those places the finite weight is multiplied by $p$ and at all others it is divided by $p$. This rule persists under any further splitting extension. Hence
\[
 \frac{H'_{\rm f}}{\log 2}= Z+(p^2-1)\frac{\sum_i h_i z_i}{m},\qquad
 \left|\frac{\sum_i h_i z_i}{m}-\frac{Z}{p+1}\right|
                 \le\frac{2^{10}p}{(p^2-1)\log2}\le 2^{12}/p.            \tag{120}
\]
But for $p\ge5$ the windows imply
\[
         p^2-2p<\frac Z{p+1}<p^2-p ,
\]
by summing $p^2+i<z_i<p^2+i+1$. If $\sum h_i\ge m$ the first term of the difference in (120) exceeds $p^2+1$. Otherwise it is below $(1-1/m)(p^2+p)$, smaller than $p^2-2p-1$ by (118). Either way (120) is impossible. In particular this argument also excludes $p$-torsion on every $k$-isogenous curve, by the semisimplification argument of §1.64. The proof of (115) with (118) instead of (114) needs no reciprocity input.

The open interval is already visible at $p=5$, where $110<Z<114$ and $18<Z/6<19$ (the lower endpoint can be tightened). This does not assert (118) at 5. Allowing $m=p+1$ would permit $h_i=1$ for every $i$, satisfying the numerical equality exactly. In fact any line becomes stable in degree at most $p+1$ over the model field. Thus a conclusion for degrees of smaller order than $p$ has the correct growth scale.

### 1.68 Kummer classes restrict the phase directions

For a fixed type with (118) and a $k$-subvariety $B$ of $A$ containing it, use $m$ now for its multiplicity in $B$. Define $M_E,N_E,c$ as in §1.65, on $B$ itself. In other words, $M_E$ is the sum of the two projected column lattices, $N_E$ is the lattice of vectors that can occur **purely in either slot**, and $c$ is the exponent of $M_E/N_E$. Work in a rational basis of the multiplicity space giving $M_E=\mathbb Z^m$. By (113),(118) and (195) in R4, now using **any** pole, we have
\[
    c\le 2^{89}p d^{17},\qquad v_p(c)\le1,\qquad
          [M_E:N_E]_p=p^s,\qquad 0\le s\le m .                            \tag{121}
\]
The subscript denotes the $p$-part of the index. No assertion of absolute irreducibility is used.

**PROVED-FULL [theorem | unchecked | class].** Take any $P\in B(k)$, and write $P_j\in E(k)$ for its images under the $m$ coordinate rows of $M_E^\vee$. At **every** pole $w$ above the selected type let $u_j$ be integer valuations of Tate representatives for these points, with orders in $k_w$ as in (110). Then
\[
        (u_1,\ldots,u_m)\in N_E\otimes\mathbb Z_p .
                                                                            \tag{122}
\]
Consequently for every integral row of the sublattice $cN_E^\vee\subset M_E^\vee$ all its phases have order dividing $2e_w$ when $p\mid c$. For $p\nmid c$ the assertion in (122) is automatic and we will use $pM_E^\vee$ instead.

Here is the Kummer argument. Since $q_i\ne p$, choose a tame inertia element at $w$ taking a compatible system of $p^r$-th roots of a local uniformizer to itself times a fixed compatible primitive system of $p^r$-th roots of unity. The roots of unity and all required roots of units can be taken in the unramified field. Choose compatible divisions of $P$ by $p^r$ on $B$. Subtracting each division point from its translate by that element gives a single vector of the **actual** lattice $T_p B$. Its components on all other rational blocks are zero. Indeed take a $k$-map projecting to the good complement up to isogeny. Every division of its image is unramified by étaleness over the good model. On each elliptic coordinate $P_j$, taking the roots of the Tate representative gives exactly $u_j$ times the toric vector $e$. A different choice of divisions adds an element of $(\sigma-1)T_p E$, the lattice $n_w\mathbb Z_p e$ by the same calculation on the Tate period. Thus the pure part of the actual lattice contains
\[
                       (u+n_w z)\otimes e,\qquad z\in\mathbb Z_p^m .
\]
Apply the entire **global** Galois group to this lattice element. Its multiplicity coordinates remain unchanged as all Hom are defined. The orbit of $e$ spans the full integral Tate lattice by (118) and reduction modulo $p$. Hence $u+n_w z\in N_E\otimes\mathbb Z_p$. Since $p\mid n_w$ and $v_p(c)\le1$, (122) follows. For $p\mid c$, pairing with $cN_E^\vee$ makes the integer phase numerator divisible by $p$ as claimed. This proof did not divide an integral Kummer class by the degree of the isogeny.

### 1.69 A stronger lower bound on the cyclic closure

**PROVED-FULL [theorem | unchecked | class].** Under §1.62, if a point $P\in A(F)$ has nontorsion projection in type $i$, then
\[
                   h_A(P)\ge p_i^2/V^{4\vartheta}.                        \tag{123}
\]
For (118) one can replace the numerator by $p_i^{2+s/m}$, with (121) computed on the connected cyclic closure of $P$. In particular if every projected multiplicity vector is obstructed in the sense $s=m$, the numerator is cubic. This stronger conclusion works within the same $B_{\rm abs}$.

Take $B$ to be that connected cyclic closure, over $k$. By the flag estimate in §1.66 applied to $A/B$, some integer $1\le r\le V^\vartheta$ takes $P$ to a point of $B$ with dense multiples. This follows since the image in $A/B$ is torsion and the image of the connected component under multiplication by $r$ is still the same component. A nonzero elliptic row on $B$ is therefore nontorsion on $rP$. For $p_i\le 2^{16}d$ use (117) directly. Otherwise omit $i$ as before.

If $p\nmid c$ we use the original rows with $c\le2^{89}d^{17}$ by the divisibility proof of (121), and (111). This gives (123) with $s=0$. Suppose $p\mid c$. On the elliptic block let $P_0$ be the rational symmetric matrix in the chosen basis of $M_E$. Integrality of the pairing with pure vectors gives $P_0 M_E\subseteq N_E^\vee$. Hence
\[
    \det P_0^{-1}\le [M_E:N_E],\qquad
    \det\big(P_0^{-1}|_{cN_E^\vee}\big)
            \le c^{2m}/[M_E:N_E]\le c^{2m}/p^s .                          \tag{124}
\]
The determinant on the left in the second inequality is taken in an integral basis of the indicated row lattice. By Minkowski's first theorem with the inscribed cube there is a nonzero such row of cost $\le m c^2/p^{s/m}$. It is an actual $k$-map by the column description of §1.66. For its image $Q$ of $rP$, all phases of $[2]Q$ have orders at most $d$ by (122). The proof of (112) with $[2]$ in place of $[2p]$ now gives $\widehat h_E(Q)\ge p^4/(2304d^6)$ since (118) ensures $H\ge960d^2$. Thus
\[
                 h_A(P)\ge \frac{p^{2+s/m}}
                         {2304d^6\, m (2^{89}d^{17})^2 r^2}.
\]
All constants fit (123) by $d\le U^{g+6}$. The gain over the inverse determinant is from the phase condition on the selected row. A pure estimate on homomorphism cost cannot give (122).

**Small tests.** In rank two with $N_E=p\mathbb Z\oplus\mathbb Z$ the admissible rows for $c=p$ are $\mathbb Z\oplus p\mathbb Z$. A valuation vector $(p,1)$ satisfies (122) and gives numerator divisible by $p$ on each such row. Replacing it by $(1,p)$ violates the first test. The form $P_0=\operatorname{diag}(1/p,1)$ gives determinants $p$ and $p^3$ in (124), attaining equality. These are local lattice tests. Actual examples of the hypothesis in (123) include §1.66. In the large range (118) take the single models of the infinite family in R4 (121) and specialize the point with abscissa $7^{-4}$ as there. Its field has degree at most 16 and $p$ can be arbitrarily large. To get genuine $s=m=1$ data over a larger field one can glue a full elliptic $p$-torsion graph to another factor as in R4 §1.4. That example alone does not ensure (118).


### 1.70 A regulator consequence starting at rank two

**PROVED-FULL [theorem | unchecked | class].** In §1.62 with at least one non-CM type, let $p_*$ be the largest parameter. Suppose the independent generating tuple of rank $r$ in [the last regulator test](../../statements_only/statements_only/LangSilvermanConjecture.lean#L371-L375) has image of rank at least **two** in the sum of all rational type projections with $p_i=p_*$. Use $k$ as in that section, tensor point groups with $\mathbb Q$, and count rank over $\mathbb Q$. The regulator conclusion holds with $B=V^{20\vartheta}$. This includes every $r\ge2$ if $A$ is $F$-simple, or if it has just one non-CM type and no CM factor. The condition concerns the tuple itself before applying the endomorphism ring.

Indeed let $\lambda_j$ be the successive minima of its lattice for $\sqrt{h_A}$. At least two of the independent vectors realizing them have nontorsion image in the indicated sum, since they generate a finite-index subgroup. Thus (123) gives $\lambda_{r-1}^2\lambda_r^2\ge p_*^4/V^{8\vartheta}$. All other squared minima are at least $V^{-3\vartheta}$. When $A$ is $F$-simple the connected cyclic closure of each nontorsion point is $A$ itself since it is defined over $F$. Therefore already the kernel on the rational lattice is zero in that case.

For completeness, over $k$ take the source $X$ of the elliptic models and the CM representatives of §1.3 in R4. We have $h_{\rm st}(X)\le g(U+2p_*^4+10)$ by (110). Apply (3) in R4 with that source, and compare stable heights using half the log of the degree. Even
\[
 h_{\rm st}(A)^+\le g(U+2p_*^4+10)
 +512g^3\big(64g^2\log(14g)+\log d+
           2\log(1+\log d+g(U+2p_*^4+10))\big)\le V^2 p_*^4
\]
suffices. The minima still generate in the sense of the source by multiplying the fixed witness by the finite index. Therefore *R4 (18)* *(private archive)* gives $M_A\le V^2(1+V^2p_*^4+\lambda_r^2)$. The product of squared minima pays for the first two terms, and also for the last using the gap on the other $r-1$ directions. By Minkowski II and the half-pairing in R4 §1.1, $r^r\mathrm{reg}$ dominates this product. This proves the claimed threshold. The exponent again fits by R4 §1.25.

On a single $E$ one gets an example with two independent points by first adjoining the point above $7^{-4}$ and then choosing a good odd prime outside the ramification and the denominators of the model. Prescribe a simple root of the short cubic modulo a prime above it after an unramified extension locally, obtained globally by adjoining the roots first. Choose an abscissa congruent to that root to order exactly one and adjoin the square root of the resulting cubic value. The quadratic involution negates the new point and fixes the first. Ensure nontorsion of the new point also by prescribing abscissa order $-4$ at a different good prime above a rational prime greater than three in the original unramified locus, in absolute units. Weak approximation realizes both prescriptions. Independence follows by subtraction. On this elliptic curve a singleton nontorsion point generates, but has projection rank one and is outside the result. This illustrates why the extra tuple condition cannot just be read out of generation.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**Scope [implication | unchecked | class].** This is one proof lineage. All new claims in §1 await independent review, including the bound on the functional (86) in §1.51. Gate C and Gate D each gain zero anchors and zero files. The following distinctions matter for using the results.

* **Quaternionic surfaces.** The integral estimate (2) and the local criteria (14), (17) do not supply the mass in (5). To apply (5) uniformly one needs a lower bound on eligible mass in the small-height regime, or a separate argument for points missing that mass. The equivalences (66) and §1.43 preserve exponent 1000 but prove none of the height upper bounds unconditionally. The factor $2^{120000}$ between the six estimates uses the input specified in §1.38. For the pointed family the multiplier is unspecified. Promotion to the printed mixed result requires a priced estimate satisfying the comparison after (74), plus the R4 transfer hypotheses. Under the stronger restrictions (56) the reverse implication established here is (57).
* **Elliptic points.** For one curve the list test in §1.23 still requires the torsion count and (41). On the prescribed B5 pattern with $p\ge512$, §1.22 reduces $h_P\le H/8192$ to at most one abscissa per input. A surviving candidate still needs an actual height bound. The lower bound (98) concerns geometric heights over function fields. Its reduction at seven does not give a number-field comparison.
* **Products.** With the R4 CM input, (109) gives HeightGap including subgroup counts for §1.62. Distinct B5 types must have disjoint geometric pole supports. The numerator in (123) is $p_i^2$, or $p_i^{2+s/m}$ under (118) with (121) on the connected cyclic closure. Even the latter reaches at most a cubic against the quartic scale (110). The regulator argument needs projection rank at least two on the largest types. A uniform linear point estimate, generating sublevels and the remaining regulator cases are open here.

**Finite evidence [theorem | unchecked | finite_test].** The [companion](../checks/astra63_w21_programm_a_persistent_r5_check.py) ran once on AWS with `python3 -B astra63_w21_programm_a_persistent_r5_check.py --selftest`, Python 3.12.3, SymPy 1.14.0 and PARI/GP 2.15.4. It exited 0 with every suite executed fresh. It compared direct point counts with PARI traces, evaluated finite orbit ranks and elementary divisors, checked model and branch identities, and tested mixed integral lattices and B5 pole orders. The suite-result digest was `9509a935a214be551f7c3387d3131a72d4d46e36f46a696a7760c6a5fc86e5e7`. SHA-256 of the exact stdout including its newline was `1295df02cd73c4bb45e1749dc6161ed68e1319bd8bdab27470837f65701b1301`.

**Anti-Goodhart check.** Removed repeated scale cancellations, partition identities and literal-only perturbations. The local degree now uses a least-multiple search. The mixed sign and index tests use the constructed lattice data. The run rejected all 113 planted input or threshold changes after accepting their controls. Boundary checks include `period_unit`, `upper_sign` and `norm_ceiling`. The latter repeats the norm budget with a changed cutoff. Likewise `tame_price` rewrites the same gcd formula, `degree` in `window_kummer` checks a prescribed diagonal, and `phase_collapse` starts with the required divisibility built in. Treat these as arithmetic controls only. Related loop samples and receipts are correlated. The run did not mutate source code or certify the descent, global inequalities or Lean statements.

## 3. HUNCHES & UNEXPLORED BRIDGES

* **HUNCH [conjecture | unchecked | class].** For the lone abscissa of §1.22, compare actual valuations of a nonzero auxiliary value with the automatic orders in (88). Extra contact could matter only after paying the coefficient and denominator costs. No uniform surplus is known.
* **HUNCH [conjecture | unchecked | class].** For the small-ratio family (56), seek a lower bound on the different of the actual marked field that uses the point and its division data. The zero raw branch sum leaves the field different undetermined. The pointed descent of §1.50 alone supplies no such lower bound.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

These are proposed entries for independent review. Each concerns a specific mechanism.

* **[counterexample | unchecked | class]** Automatic quaternionic mass fails. In §1.4 even a prescribed degree-dependent finite cutoff can have $Z_0=0$ at unbounded height. Separately (42) gives $M(T)\le C_XT^3$ at all depths on a fixed curve. Neither construction violates an inverse-degree height gap or (1). At $D_{v,1}=n^2$ distinct reduced points alone also miss the rank defect of §1.8.
* **[counterexample | unchecked | class]** On the high-height examples (19), (31), signed filters in (18) with adaptive good support of normalized log size $o(H)$ cannot force a linear lower bound by this sum. For arbitrary polynomials the automatic branch contribution on the prescribed law is only $O(p^{-2})$ by (87). Neither restriction excludes extra arithmetic contact or a preliminary small-height test.
* **[counterexample | unchecked | class]** Dropping odd contact from $\mathsf O$ or admitting genus one in $\mathsf H$ fails on the multiples in §1.42. Unnormalized moving coordinates also fail there. Omitting the nonzero 3-vector from the sign argument in §1.50 leaves quadratic twists indistinguishable by the coarse parameter.
* **[counterexample | unchecked | class]** With a CM complement, $mI/2$ need not bound the determinant loss. Section 1.61 realizes $m=2$, $I=2a$, $J=6a$ and loss $4a$ on a principally polarized threefold. The ground degree varies. This obstructs the stronger determinant and row estimates while leaving a degree-dependent global height gap possible.

## 5. DO-NOT-REDO & KILL CRITERIA

* If a mass argument uses only a degree cutoff and raw branch support, test §1.4 first. If the argument counts equal rows only, reject it at the critical orbit of §1.12.
* If a pointed lift enlarges the residue field or leaves a sign ambiguity, stop the descent claim until (84) and the nonzero 3-vector are accounted for. Keep (56) separate from §1.43.
* If a B5 test uses only automatic contact, apply (87) before increasing degree. If it recovers a candidate, require its exact phase, field and height tests. If the top projection has rank one, stop before applying §1.70.
* If a mixed argument replaces the joint ideal by the projected order, require equality or charge $J$ as in (105). If a multiplier is unspecified, withhold the printed comparison in (74).

The record uses the R4 self-hash convention. Replace only the report digest below by 64 ASCII zeros and hash all UTF-8 bytes including the final newline. The verifier digest is literal.

```yaml
completion_record:
  proved: "[equivalence | unchecked | class] The numerical price (1) on the fixed pointed family of §1.43 is equivalent to (66) up to an absolute multiplier. [theorem | unchecked | class] For every product in §1.62 with the R4 CM input, arbitrary kernels and embeddings, HeightGap (109) and the regulator under the projection rank hypothesis of §1.70 hold."
  open_assumptions: "One lineage, unchecked. No proof of (1), priced multiplier for §1.43, or linear height estimate on the surviving B5 abscissa. Rank-one top projection and generating sublevels remain open in general."
  hunches: "Measure extra valuation beyond (88) on the reconstructed candidate or use division data in (56) to bound the marked-field different."
  refuted: "Automatic orbit mass at fixed degree cutoffs, linear recovery by (18) at sublinear good-place cost or by automatic polynomial contact, and the mixed half-index bound fail within the scopes of §4."
  do_not_redo: "Reject descent with an unresolved sign, automatic-contact-only amplification, and rank-two regulator transfer from a rank-one top projection."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "HIGH — one fixed pointed family detects the six numerical estimates, and disjoint B5 products admit an absolute gap through arbitrary kernels."
  audit_needed: "Independent second-family review of (2), (14), (17), (42), (66), the twist, cubic and residue-field steps (75)–(85), (87), (98), (105) and (109)–(123) through §1.70, including R4 dependencies."
  next_attack: "After review, determine whether the lone candidate of §1.22 admits a uniform extra-contact estimate after all costs in (88)."
  deliverables_sha256:
    report: "attacks/wave-21/astra63_w21_programm_a_persistent_r5_qm_r1_and_b5.md a48b6c78d394c92bc5b2674566543196f1c0216732102786436736e8c2336077"
    verifier: "attacks/checks/astra63_w21_programm_a_persistent_r5_check.py 6dc88d33ab1c681ab8375f13b72cc82614ee47b11c1abd817b708d6e7d4dc2c6"
```
