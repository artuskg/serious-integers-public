# Counting polynomial values by congruence and excluding rational septic quotients through degree 28

**Wave 20 · 13 December 2026 Bangkok · Gate C 0/6 · paper arguments pending independent review**

**Row 27.** The rational-point part of truncated Vojta on smooth projective log pairs implies the full `FewIfBelow`. The key use is on a modification of a high Cartesian power. One prime separates the levels into short progressions. On each progression the witnesses lie on a bounded-degree curve, possibly different for every progression. A determinant argument counts levels there. The two-puncture norm case retains the sharp logarithm. With the existing sector argument this gives **39 ⇒ 27** on paper.

**Row 21.** In characteristic zero the rational two-active case with two different nonzero residues at the same end is impossible through degree 35 and obeys a new collision condition in every degree. A 7-adic Wronskian argument excludes the remaining possibility at 28. The next rational quotient degree is at least **29**. A reduced contact test at 29 and 30 still admits a fourfold collision. Elliptic quotients can still start at 14. There is no all-degree septic or numerical height conclusion here.

**Row 22.** With the rational-point Vojta hypothesis the sole residual is the exact odd-power injectivity clause. Row 23 suffices for it. This gives **39 ∧ 23 ⇒ 22**, hence also **39 ∧ 18 ⇒ 22**. No external manuscript is being certified.

## 1. LOAD-BEARING PROVED

### 1.1 Sources and hypotheses

**EXACT-COMPUTED [theorem | unchecked | instance].** At SI `c45426fbf2d5d5f80dfe501994aff3e163f5d455` all 41 regular *archive* *(private archive)* members matched Git and the checkout. The tar has 346,624 bytes and SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Its 314,896 source bytes reconstruct tree `8c3d5478ea29beb686fda26c93088e09b2f1e045`. Read the [predecessor](astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L144-L257) with [errata 98](ACTIVE_ERRATA.md#L98) and the later [Intake 2 at 89ae650](astra63_w20_intake2_oai_backcatalog_f3_f15_f16_f20_f182_f153.md#L134-L164). The [verifier](../checks/astra63_w20_polyval_fourterm_fueter_check.py) checks the finite assertions specified below. No kernel replay, change of a theorem or claim about the truth of an assumed conjecture is involved.

Write **V** for the following instance of [VojtaConjecture 322–325, 347–354, 384–386](../../statements_only/statements_only/VojtaConjecture.lean#L347). For each fixed smooth projective geometrically integral variety over $\mathbb Q$, reduced SNC boundary $D$, big error line $H$, fixed sufficiently large set of excluded places and positive rational $\epsilon$, off a proper closed set,
$$
 h_{K+D}(P)\le N^{(1)}(D,P)+\epsilon h_H(P)+O(1)
 \qquad(P\in X(\mathbb Q)).
$$
Only points with zero count are needed. All log heights are absolute. The base and point fields here are both $\mathbb Q$. This follows also from the bounded-degree inequality of TV or [paper V:A 253–287](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L253-L287) if granted. I checked that source at SHA-256 `b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a`. The [V:B geometric-open estimate](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L404-L414) alone does not directly supply this application on the product. No effective cut, field variation or rate of computation is used.

### 1.2 Exact large-prime obstruction, including all powers

**PROVED-FULL [theorem | unchecked | universal].** For a nonconstant $f$ clear coefficients by a fixed positive integer to get $F\in\mathbb Z[x,y]$. This rescales the whole window. For a polynomial composite $F=h(G)$ over the algebraic closure with $\deg h=n>1$, use the rational descent and Hilbert argument in [the predecessor 243–249](astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L243-L249). Briefly normalize $G$ monic in a graded order with zero constant. Recover its highest part from the top power, then its positive parts successively by division by $n\,\mathrm{lc}(h)G_{\rm top}^{n-1}$. Coefficient comparison recovers $h$. Thus $G$ has a fixed grid of values and there are $O_F(1+X^{1/n})$ levels. Infinitely many separable transitive specializations of $h-a$ give derangements of proportion at least $1/n!$ each. Distinct such rational levels give arbitrarily large finite sieve exponents.

Otherwise let $E$ be the finite set of geometrically reducible or nonreduced finite fibres. Take a finite Galois group splitting $E$ and all absolute factors there. Write
$$
 g(\sigma)=\#\{a\in E^\sigma:\ \sigma\text{ fixes no multiplicity-one absolute component of } F-a\},
 \quad \kappa=\mathbb E_\sigma g(\sigma)
 =\sum_{[a]\in E/G}\frac{\#\{\sigma\in G_a:\text{ no simple fixed component}\}}{|G_a|}.
$$
Orbit–stabilizer gives the last equality even for completely correlated prime events. For every sufficiently large prime put $g_p=g(\mathrm{Frob}_p)$. If $\mu_p$ is probability Haar measure on $\mathbb Z_p$, then
$$
 g_p(1/p-1/p^2)\le 1-\mu_p(F(\mathbb Z_p^2))\le g_p/p. \tag{1}
$$
The same bounds hold for missing proportions modulo *every* $p^j$, $j\ge2$, uniformly in $j$.

Here is the specialization detail needed for the converse. Homogenize $F-a$ at fixed degree. Over $\mathbb Z[1/M]$ for all proper positive degree splits the projective multiplication maps are proper, so the inverse images of their closed images cut out a closed subset of the affine parameter line with exactly the bad geometric fibres set-theoretically. The top form stays nonzero, excluding a spurious factor at infinity. The characteristic-zero generic fibre is geometrically integral by the polynomial composition criterion [proved here in the earlier audit](astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L245-L247). Thus a nonzero squarefree polynomial cutting out $E$ over $\mathbb Q$ has some power in the bad-locus ideal after clearing finitely many denominators. Conversely spread the finitely many actual factorizations, removing primes of collision, degree loss or failure of absolute irreducibility of a factor by the same projective test. This proves exact specialization for *all* residues outside a fixed finite set of primes. The fixed levels are precisely the rational roots after reduction and lift in $\mathbb Z_p$ by unramified descent.

For any good residue with a fixed simple component, that component has a smooth rational point off all others for sufficiently large $p$, uniformly by the plane curve Weil bound on the normalization, the degree genus bound and Bézout for singularities, other factors and infinity. Hensel lifts every target in this residue class. On the other residues the valuation of a nonzero $F(x,y)-a$ is a sum of multiplicities times Frobenius cycle lengths times nonnegative orders. It cannot equal one. This proves (1). In particular even allowing the whole local image at every good prime power changes the Euler product from first-order exclusion by only a bounded factor. If $E$ is empty the polynomial is surjective over $\mathbb Z_p$ for *every* sufficiently large $p$. Individual singular but integral fibres cause no loss.

The [Selberg proof at 226–241](astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L226-L241) applies with $w(p)=g_p(p-1)/p^2$. Fixed-field Chebotarev gives dimension $\kappa$. The squarefree Selberg denominator is $\gg(\log z)^\kappa$ by restricting to primes up to $z^{1/(4+4\kappa)}$ and applying Markov to the log of the random product. CRT on the squared moduli gives error $O(z^{4+o(1)})$ for weights bounded by one. Take $z=X^{1/10}$. Thus $\kappa\ge1/2$ suffices, and (1) settles the large-prime local dimension even for $\kappa<1/2$. This is a converse for the dimension of these local tests only. It gives no lower bound on actual represented levels.

In the [conjugate example 251–257](astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L251-L257), $g=x^2+2$, $t=y^2+1$, $f=gt^2+xt+(1-2g)/4$. The quartic discriminant $2(g^2+2ag-1)$ in $x$ is square only at $a^2=-1$. Otherwise the norm of $t-1$ in the quadratic root field has a simple pole at a root of $g$, excluding a further splitting. At $\pm i$ each root minus one has a simple pole and the two components interchange over $\mathbb Q(i,\sqrt2)/\mathbb Q(i)$. Two bad residues at $p\equiv5\bmod8$ give $2/4$. For $y^2+x^6+x+1$ any reducible geometric fibre would require a monic cubic square with its next three coefficients forced zero, contradicting the linear term. Even the singular levels of this example have a simple geometric component. The next argument needs no singular-fibre hypothesis.

### 1.3 A uniform lemma on curves in a short progression

**PROVED-FULL [theorem | unchecked | universal].** Let $F$ be fixed as above. Assume that no polynomial pair over $\mathbb Q$ satisfying $F(P(t))=t$ is integral at even one integer. A lower bound on the lattice ensures this, since integrality at $t_0$ gives integrality on $t_0+M\mathbb Z$ by taking a common denominator. Consider points on a possibly moving nonzero plane equation of bounded degree and integer coefficient size $\le X^B$, $X\ge2$. Count only distinct $t=F(x,y)$ of the shape $b+pm$ with $|b|,p\le 3X$, $p$ a positive integer and $|m|\le L$, $X^\eta\ll L\ll X$, fixed $\eta>0$. The number is
$$
 O_{F,B,\eta,\deg,\epsilon}(L^{1/2+\epsilon}). \tag{2}
$$
Input coordinates may be unrestricted in size. In particular this applies on each *fixed* exceptional curve with $p=1$.

Factor over $\mathbb Q$. Primitive factors have polynomial height in $X$ by the fixed-degree coefficient bound (also by Kronecker substitution with base greater than the total degree and the univariate factor bound). Constant-output components cost at most one each. On any remaining irreducible component $C$ the function-field extension over $\mathbb Q(t)$ is finite. For $w=x,y$ the primitive equation $R(t,w)$ of the projection has bounded degree and polynomial height by eliminating the other variable from $C$ and $t-F$, then taking a factor. A coordinate-only equation of $C$ is used directly for that coordinate. These equations hold also at affine singularities by polynomial identity. Substitute $b+pm$ for $t$, preserving irreducibility over $\mathbb Q$ and polynomial height.

* If both coordinates are rational functions of $t$, use their coprime numerators and denominators. A nonconstant denominator at an integral pair divides a nonzero integer resultant of size $X^{O(1)}$. Each signed divisor gives boundedly many parameters. The divisor bound gives $O_\epsilon(L^\epsilon)$, including the bounded exceptional set. Two polynomial coordinates are excluded by the hypothesis. This is the same degree-one obstruction used in [Intake 2, 144–150](astra63_w20_intake2_oai_backcatalog_f3_f15_f16_f20_f182_f153.md#L144-L150).
* Otherwise some projected polynomial $R(m,w)$ has $d=\deg_w R\ge2$. Outside boundedly many roots of the leading coefficient, ordinary root bounds give $|w|\le L^J$ for a uniform $J$. A component splitting geometrically has rational points only on conjugate intersections, bounded by Bézout. Assume absolute irreducibility. Discard the boundedly many singular points. Use the $s=dh$ monomials $m^i w^j$, $0\le i<h,0\le j<d$, for large fixed $h$. Their evaluation determinant is bounded by
$$
 s!\,L^{dh(h-1)/2+Jh d(d-1)/2}.
$$
Choose an auxiliary prime $\ell\asymp L^{1/d+\epsilon/2}$. In a single smooth residue class the determinant is divisible by $\ell^{s(s-1)/2}$. Indeed solve for one variable by the integral implicit function theorem in the other, expand at one point, and use distinct nonnegative powers in the alternating determinant. The parameter differences are in $\ell\mathbb Z_\ell$. The exponent ratio in the real bound tends to $1/d$, so all such determinants vanish for $h$ fixed sufficiently large and $L$ large. There is a nonzero relation of $w$-degree $<d$, hence Bézout bounds the number of points in that class by a constant. There are $O(\ell)$ classes since the primitive equation reduces to a nonzero polynomial. Use a fixed sufficiently large number of distinct comparable primes, available by the prime number theorem. Each nonsingular point has a nonzero integer partial derivative of size $L^{O(1)}$, so at least one prime in this list preserves its smoothness. This proves (2) without uniform Chebotarev for moving fields.

### 1.4 A product argument when the log canonical class is big

**PROVED-FULL [implication | unchecked | universal].** Assume V. Resolve $F:S\to\mathbb P^1$ from the plane, by modifications at infinity only, with $D=S\setminus\mathbb A^2$ reduced SNC. Let $J=F^*\mathcal O(1)$ and $B=K_S+D$. Suppose $B+J$ is big and the polynomial-section obstruction of §1.3 holds. Then for some $\nu_F>0$,
$$
 \#\{F(\mathbb Z^2)\cap[-X,X]\}\ll_F X^{1-\nu_F}. \tag{3}
$$
This counts occupied levels even if some fibres contain infinitely many lattice points.

Choose a very ample $H$ with $H-J$ globally generated, use a nonnegative projective height for $H$, and choose $0<c<1/2$ rational so $B+J-cH$ is $\mathbb Q$-linearly equivalent to an effective divisor. Outside its support,
$$
 h_B(P)\ge c h_H(P)-h(F(P))-O(1),\qquad h_H(P)\ge h(F(P))-O(1).
$$
The inverse images of the standard integral plane points have zero boundary count outside fixed primes by spreading out the open immersion. V on $(S,D)$ at $c/2$ gives $h_H(P)\le (2/c)\log X+O(1)$ off a further fixed proper set for $|F(P)|\le X$. Remove these fixed curves and points first by (2), or by one nonzero rational polynomial containing them. Thus every remaining witness has polynomial coordinate size in $X$.

Take an integer $k>8/c$ and $\eta=c/4$. On the product $S^k$ with boundary $D_k=\sum\pi_i^*D$ let $U$ be the product of the affine smooth-map loci over the same open target $\mathbb A^1\setminus\Sigma$, removing finitely many critical values. Inside $U$ blow up
$$
 Z=\{F(P_1)=\cdots=F(P_k)\}.
$$
The target diagonal pulls back smoothly, so $Z$ has codimension $k-1$. Extend this blowup to a projective modification $\rho:Y\to S^k$ by using the closure of the centre and resolving, unchanged over the smooth open blowup. Arrange $D_Y=(\rho^{-1}D_k)_{\rm red}$ SNC. The exceptional divisor over the interior diagonal is **unmarked**. With compatible canonical divisors,
$$
 R=K_Y+D_Y-\rho^*(K_{S^k}+D_k)\ge0,\qquad R|_{\rho^{-1}U}=(k-2)E.
$$
For a valuation over the boundary, pulling back a local wedge of logarithmic and ordinary parameters gives at worst one simple pole, since two copies of the uniformizer differential wedge to zero. This proves effectivity there. Over the interior use the ordinary Jacobian. On the displayed open use the smooth blowup formula. All three assertions allow additional divisors in the resolution.

Apply V on $Y$ with big line $\rho^*\sum\pi_i^*H$ and tolerance $c/2$. Its count is zero on the lifts of integral tuples outside fixed primes. Indeed properness extends each lift locally, and every marked component maps into the old boundary after spreading out. Project the proper cut, the support of $R$ and the non-isomorphism loci to the product and include the complement of $U$ and the diagonal. Their union is proper, using birationality and dimensions. Denote a fixed nonzero polynomial vanishing on this union in the affine chart by $\Psi$.

Choose by Bertrand one prime $X^{1-\eta}<p\le 2X^{1-\eta}$ for large $X$. Exclude the bounded number of residue classes on the target belonging to $\Sigma$ modulo $p$. They cost $O(1+X/p)$ levels altogether. For any remaining tuple with outputs equal modulo $p$ and $\Psi\ne0$, its reduction is on the smooth centre. On the open blowup the ideal of differences pulls back to $\mathcal O(-E)$, so the $p$-part of $h_R$ is at least $(k-2)\log p$. This uses fixed models, with all finitely many exceptional primes already below $p$. All other local terms together are bounded below by a fixed constant by effectivity. The inequalities give
$$
 (k-2)\log p
 \le \sum_i \big(h(F(P_i))-(c/2)h_H(P_i)\big)+O(1)
 \le k(1-c/2)\log X+O(1).
$$
But $(k-2)(1-\eta)-k(1-c/2)=kc/4-2+c/2>0$. Thus **all tuples** in each remaining residue class lie in $\Psi=0$. The exceptional polynomial is independent of $X,p$ and the residue. The prime is used for a lower bound on a global exceptional height, with no moving place in the hypothesis V.

Choose one remaining witness per level in a class and call the finite set $W$. If evaluation on $W$ were injective on the space of bivariate polynomials of degree $\le\deg\Psi$, its $k$-fold tensor would be injective on the tensor product. This contradicts $\Psi|_{W^k}=0$, also accounting for repeats. Hence $W$ lies on a nonzero curve of bounded degree. Signed minors of a maximal independent set of evaluation rows supply such an equation with integer coefficients of size $X^{O(1)}$ because of the initial height bound. Empty classes cost nothing. This step does not claim that all the witnesses lie on one fixed curve.

Apply (2) with $L=\lceil 2X/p\rceil+2$ and $\epsilon=1/4$. The total cost is
$$
 O(X^{3/4}+X^\eta+pL^{3/4})=O(X^{1-\eta/4}).
$$
This proves (3). No height estimate for the initially removed witnesses and no point bound on a varying surface are required.

### 1.5 From (3) to the literal row 27

**PROVED-FULL [implication | unchecked | universal].** Constants and polynomial composites were accounted for in §1.2. For a primitive $F$ let $(g,r)$ denote the genus and number of geometric punctures on its smooth generic fibre, $r\ge1$. The following reductions specify where the lattice hypothesis enters.

1. For $2g-2+r>0$, the [surface lemma, lines 15–23](../wave-18/astra_w18_fueter_nointpairing_polyval_and_serre.md#L15-L23), [audit NIP-04 to 07](../wave-18/opus_audit_w18_6p3_fueter_and_r11.md#L179-L182), gives bigness of $B+J$ or a ruling by polynomial sections through a dense open. Recall why. Remove a smooth general rational fibre $F_a$ transverse to $D$. Kawamata's relative-dimension-one log addition gives log dimension at least one over $\mathbb G_m$. In dimension one, a general member of the resolved Iitaka pencil has nonpositive log degree, since positive restriction plus the moving base divisor gives bigness by curve Riemann–Roch. It cannot be an $F$-fibre. The unit $F-a$ has a zero and pole there, so the member is rational with exactly those two punctures. The chosen $F_a$ is horizontal. For $g>0$ this follows because vertical components of a rational ruling are rational. For $g=0$ use $r\ge3$ and two independent log residues on $F_a$, lifted by $H^1(S,K_S+D)=0$ from rationality and connected boundary. The ratio is nonconstant on $F_a$. Thus a general member meets $F_a$ simply in the affine part, giving degree one over $F$ and polynomial coordinates. The ruling descends by the log linear system and Stein factorization. A lattice point in its good open gives a rational member and a polynomial section integral there, impossible by §1.3. The big alternative gives (3).
2. At $(0,1)$ a good geometric fibre is a closed embedded affine line, so Abhyankar–Moh–Suzuki makes $F$ a coordinate. A polynomial companion descends by normalizing Jacobian to one and averaging conjugates, which differ by polynomials in $F$. A rational polynomial automorphism sends the lattice onto a set containing a full translated grid around the image of any integral point, by applying its polynomial inverse on a sufficiently divisible progression in both coordinates. This contradicts boundedness below.
3. At $(0,2)$ work first over $k=\overline{\mathbb Q}$. The generic completion over $k(t)$ is rational by Tsen, and the affine ring is a factorial localization of $k[x,y]$. A single closed puncture of degree two would give Picard group $\mathbb Z/2$, hence the punctures split. Use the [two-puncture classification and descent](../wave-18/astra_w18_fueter_nointpairing_polyval_and_serre.md#L41-L49) from [Neumann–Norbury, Theorem 1.1](https://doi.org/10.2140/pjm.2002.204.177). Up to target scaling and translation the form is $U^m (U^j V+h(U))^n$ for plane coordinates over $k$, $m,n>0$ coprime, $j\ge0$ and $h(0)\ne0$ if $j>0$. There is a unique reducible level, hence rational. Exchanged components have equal multiplicities and give a quadratic norm, so §1.2 pays $1/2$. Otherwise normalize both factors over $\mathbb Q$. The line coordinate $U$ descends with a rational companion as in step 2. The second factor is $A(U)V+C(U)$ in those rational coordinates, $A\ne0$. On a full translated grid an odd $n$ gives negative escape on a fixed nonexceptional row. If $n$ is even, $m$ is odd. Choose a row with the sign making the outer coefficient times $U^m$ negative, again avoiding the zeros of $A$. This also gives negative escape. Only the norm case can remain.

Consequently V proves the [exact Landau predicate 13–22](../../statements_only/statements_only/PolynomialValues.lean#L13-L22). The bound passes to any finite subset of the signed window, and clearing a fixed denominator and adjusting the constant on bounded real $N\ge2$ gives one $C_f$. There is **no degree restriction**. This is conditional even for real-coercive examples outside known unconditional classes. [Intake 2, 152–156](astra63_w20_intake2_oai_backcatalog_f3_f15_f16_f20_f182_f153.md#L152-L156) already gives the unconditional non-pure coercive bound for $d>2$ in its cited weighted graph setting. At its $r=d,2q=d$ Puiseux endpoint, (3) uses log bigness instead of balanced coordinates. In [the sharp shear example, 360](astra63_w20_intake2_oai_backcatalog_f3_f15_f16_f20_f182_f153.md#L360), $(x-y^k)^2+y^2$ is in step 3, with sum-of-two-squares image. Neither a uniform power saving on pure leading powers nor balanced representatives below weight $d/4$ follow.

For [lines 29–54](../../statements_only/statements_only/PolynomialValues.lean#L29-L54) use the separate [arbitrary angular sector deduction, 176–220](../wave-18/astra_w18_geometric_core_collapse_and_polyval.md#L176-L220). Its needed input is integral nondensity on fixed log-general-type surfaces, supplied by V by absorbing a small ample height into the big log canonical height. The proof obtains rationality by finite differences on an interior translated grid, handles coordinate and punctured-line pencils separately, and descends sections from two coprime cyclic covers using injectivity in the log-big case. It treats the log-dimension-one case by the ruling and the simple-type classification. The angle condition is $s<t$, with no rationality requirement. Specialize to $[0,\arctan\alpha]$ for $\alpha>0$ and use the quadratic irrational-slope exclusion for the second clause. This inherited sector result and the new value estimate give **V ⇒ PolynomialValues.Statement**. The lower-bound hypothesis of (3) was never silently imposed on a sector packing.

### 1.6 Septic setup and a collision test for two different residues

**PROVED-FULL [theorem | unchecked | class].** Use [FourTermEquation 14–35](../../statements_only/statements_only/FourTermEquation.lean#L14-L35) and the [normalization conventions at 144–166](astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L144-L166). On the sum-zero plane let $m$ be the degree of the image, $g$ the genus of its normalization, $b$ the number of branches with primitive order vector nonzero modulo seven. On a connected Kummer lift of degree $h$ one has $2g'-2=h\Delta_7$, $\Delta_7=2g-2+6b/7$ and lift degree $hm/7$. A single active branch is impossible by summing orders of ratios. At $\Delta_7\le0$ the cases are rational with zero or two active branches and elliptic with zero. Lines without pair cancellation have at least three active marks. We consider nonlinear images in the torus, so any three of the four sections are independent. A curve in a coordinate hyperplane of the septic itself lies on a smooth plane septic of genus 15.

On a rational normalization the ordinary three-column Wronskian has degree $3m-6$. Orders $u$ alone and $u,v>0$ jointly cost at least $(u-2)_+$ and $u+v-3+\mathbf1_{u=v}$ respectively by adapting the vanishing sequence. The Wronskians omitting different columns agree up to sign. Move the active points to $0,\infty$ of an affine parameter $t$. For $m=7q+r$, $0\le r<7$, each row is a seventh power times endpoint factors with residues $a_i,b_i\in[0,6]$, $a_i+b_i\equiv r$. At most two are positive at either end. For $r=0$ the same one or two indices carry opposite residues. For $r>0$ the two complementary pairs carry residue $r$. Each further block of seven costs at least five, including collisions. The [signature bounds](../wave-18/astra_w18_allrank_vojta_subspace_and_septic_exhaustion.md#L113-L134) give the following starting points.

| Case | Required $q$ before the new arguments |
|---|---|
| $r=0$, one active index | $5$ at residues $1,6$, otherwise $4$ |
| $r=0$, two active indices | $4$ if different, $6$ if equal |
| $r>0$ | $r+2$ |

Work over an algebraic closure of $\mathbb Q_7$ with $|7|=1/7$ and residue characteristic seven. A complex coefficient solution would give one over algebraic numbers by finite polynomial identities and inequations, or one can embed its finitely generated coefficient field. All reductions use Gauss norms after a specified change of variable, with division by a scalar of the indicated norm. A polynomial norm is the maximum coefficient norm, multiplicative by reduction. A nonzero normalized polynomial of reduced degree $n$ has $n$ roots with multiplicity in the closed unit disc, by factoring into linear factors. A rational function has the quotient norm. Differentiating in a unit Gauss variable has norm at most one as an operator by the quotient rule.

**Distinct residues.** After scalar absorption the equation is
$$
 A^7-B^7=t^a C^7+t^b D^7,\qquad 1\le a<b\le6. \tag{4}
$$
At $0,\infty$ the unmarked rows $A,B$ are units in their degree-$q$ frames. Choose $A(0)=B(0)$. At every radius about zero set $t=\lambda T$. The terms on the right have distinct exponent classes modulo seven after reducing at their maximum norm. Thus $A,B$ must have equal norms, and equal reductions in a common scale, since a larger pure seventh-power term could not cancel. Normalize their norm to one. Put $E=A-B$ and $\rho=|7|^{1/6}$. If $\|E\|>\rho$, its seventh power strictly dominates the mixed terms, again impossible. For $0<\|E\|\le\rho$ the normalized equality reduces to
$$
 H P^6+cH^7=T^a U^7+T^b V^7,\qquad
 P=\bar B,\quad H=\overline{E/e},\quad |e|=\|E\|, \tag{5}
$$
with constants absorbed into $U,V$ and $c=0$ for strict inequality. Here and below norm division means choosing a field scalar of that norm. At equality of scales the two terms on the left might cancel identically. In this event set $U=V=0$ in (5), which still holds after division by the mixed scale.

At any nonzero root $z$ of $P$, the derivative of the left has order at least five. The derivative on the right is $aT^{a-1}U^7+bT^{b-1}V^7$. Its value and first derivative give an invertible two-by-two system at $z$ with determinant a unit times $ab(b-a)$. Hence $U,V$ vanish there. Then $H$ vanishes if $c\ne0$. For $c=0$ at a simple root the order $\ge7$ on the right versus six also forces vanishing. For a repeated root in the latter argument one must use the full order. If $\operatorname{ord}_z P=j$ and $c=0$, the right side has order $7l$ or $7l+1$ for $l=\min(\operatorname{ord}_z U,\operatorname{ord}_z V)$, so the simple-root inference alone would be insufficient for large $j$.

To separate the two cases use the **first critical radius** if one exists, and a separate argument below the critical radius. At $\|E\|=\rho$ the preceding vanishing of all three $H,U,V$ allows division by $(T-z)^7$ and iteration, regardless of multiplicity. Thus $H/P,U/P,V/P$ are Laurent polynomials. In (5) divided by $P^7$ the class-zero part of $H/P$ must cancel $c(H/P)^7$. A nonconstant Laurent polynomial has an extreme nonzero exponent whose sevenfold multiple is outside its range. This is impossible. Hence $H/P$ is constant. At the first critical radius the normalized ratio has a zero at $T=0$ after reduction, because its norm rises to that value from smaller radii. More explicitly, the left slope of the log norm ratio is the difference of the smallest maximizing indices, and is positive at first attainment. This contradicts constancy. The norm ratio starts at zero and is piecewise monomial with finitely many bends, including a constant or decaying tail. Hence it stays strictly below $\rho$.

**Strict-scale qualification and exact range.** For $c=0$ and $j$ arbitrary, differentiating (5) is insufficient to force divisibility to order $j$. At the maximum of $\|E\|/\|B\|$ we have $\operatorname{ord}_0(H/P)\ge0$ and $\operatorname{ord}_\infty(H/P)\ge0$. For $j\le5$ the order bound $7l+1\ge6j$ forces $l\ge j$ and then $H$ has order at least $j$. For $j=6$ equality $7l+1=36$ is possible. Thus through $q=5$ the ratio $H/P$ has no poles anywhere and must be constant, impossible at the first maximum by the same left-slope test. In every degree a nonzero root of $P$ of multiplicity at least six at that radius is necessary. In the strict case $A/B$ is close to one at both ends, hence equal to one at both by the separation of seventh roots of unity. At a finite root of $B$ the strict-scale identity after reduction alone still allows a pole in $H/P$ of order six or seven. The precise extension beyond this obstruction is discussed in §2.

### 1.7 The single marked row at 28

**PROVED-FULL [theorem | unchecked | class].** Write the only remaining single-row possibility as
$$
 A^7+B^7+C^7=t^a D^7,\qquad 2\le a\le5,\quad
 \deg A=\deg B=\deg C=4,\quad\deg D=3. \tag{6}
$$
The Wronskian budget $78=15\cdot5+3$ is saturated. Ordinary roots are simple, disjoint and off both ends, since repetition, sharing or adding a block at either endpoint costs extra. In particular all constant terms are nonzero. With $W$ using derivatives of order zero through two,
$$
 W(A^7,B^7,C^7)=c_0 t^{a-2}(ABCD)^5,\qquad c_0\ne0. \tag{7}
$$
The same formula up to sign holds for every triple, including those using the marked row.

**Disc reductions.** On a disc $t=t_0+\lambda T$ use the common maximum norm of $A,B,C$ to scale them to integral coefficients of joint norm one. The fourth term has norm at most one. On centred discs $t=\lambda T$ it has norm strictly less than one by disjoint exponent classes. On a disc $0<|\lambda|<|t_0|$ absorb $t_0^{a/7}$ and the common scale into $D$ so the right side is $(1+\beta T)^a D^7$, $\beta=\lambda/t_0$. Call the reduced projective triple nonconstant if the three reduced polynomials, after cancelling their common factor, define a nonconstant map. We first prove that this requires a noncentred disc with fourth term of norm one.

Indeed if that term is strictly small then the reductions $X,Y,Z$ satisfy $X+Y+Z=0$. For a nonconstant triple $u=X/Y$ is nonconstant of degree $d\le4$. Differentiate (6) in $T$, divide by seven and reduce. The left gives
$$
 X^6dX+Y^6dY+Z^6dZ=Y^7[u^6-(u+1)^6]\,du.
$$
Here $d$ in a differential denotes exterior differentiation. This is nonzero since $d<7$. The right gives a scalar times a seventh power times $T^{a-1}dT$ on a centred disc, or a seventh power times $dT$ off centre. Indeed the differentiated $D$ contribution has norm strictly less than one, and the remaining coefficient is bounded by the integral left side. After dividing by $Y^7$, all orders off $0,\infty$ must therefore be multiples of seven. The bracket has five distinct finite roots by the sixth roots of unity other than one. Over those roots the orders are $2e-1$ for ramification index $e$, so outside $0,\infty$ one needs $e=4$. The five fibres contain at least $5d-(2d-2)=3d+2$ distinct points, but at most $2+(2d-2)/3$ are allowed by Riemann–Hurwitz. This is impossible.

In particular on the entire centred chain the reduced projective direction is constant, the same point $p_0$ with coordinate sum zero. At a change of maximizing indices the direction is shared by the extreme coefficients of the tied reduction. This proves persistence across the finitely many breaks. The same observation applies on shrinking discs with a fixed centre until the first nonconstant reduction.

**First nonconstant disc.** Choose a linear combination of $A,B,C$ whose integral coefficient vector reduces to a linear form nonzero at $p_0$. Its degree is four and its constant term is nonzero. For any root $t_0$ shrink the disc about that root starting at radius $|t_0|$. A first nonconstant reduction must occur, since the limiting triple has no common zero and is killed by that linear form. This can also be seen by taking the upper envelope of the finitely many coefficient norms times powers of the radius. At the first break changing the direction the top coefficient vector points to $p_0$, which is the value at infinity of the reduced map. The fourth term now has norm one. Write $X,Y,Z,W_0$ for the reductions of $A,B,C,D$ on this disc, removing a common polynomial factor throughout and homogenizing to the actual map degree $1\le d\le4$. We have
$$
 X+Y+Z=W_0,\qquad W_0(\infty)=0,\qquad
 X^6dX+Y^6dY+Z^6dZ=W_0^6dW_0+\gamma W_0^7dT. \tag{8}
$$
Indeed $\|\beta\|\le |7|$ by the differentiated equality since $D$ has norm one, and $\gamma$ is the reduction of $a\beta/7$. Removal of a common factor respects (8) by the seventh-power identity. $W_0$ is nonzero.

**The line forced by (8).** Form the matrix with columns
$$
 J(U)=(U^7,\ U^6U',\ (U^6U')')^{\rm tr}
$$
for $X,Y,Z$. By (8) their sum is $J(W_0)+(0,\gamma W_0^7,0)^{\rm tr}$. The determinant is a section of degree $21d-6$ by triangular change of frame and parameter (the derivative rows have weights one and two). In another parameter the extra terms in the last two rows are $\gamma W_0^7 T'$ and $\gamma W_0^7 T''$. If any of $X,Y,Z$ vanishes identically then the other two sum to $W_0$. Dividing (8) by $W_0^7$ gives $[v^6-(1-v)^6]\,dv=\gamma dT$ for their ratio $v=U/W_0$. This is impossible for nonconstant $v$ of degree at most four, since at least one of the five finite critical values has a preimage away from infinity. Two identically zero terms give a constant map.

Otherwise a nonzero determinant must pay at least five times the total zero degree of the four forms. Locally include every vanishing column, replacing one by the sum when necessary. There are at most two such columns and a zero of order $j$ costs at least $7j-2\ge5j$. At infinity only the $W_0$ column suffers the extra pole of $T''$, so the total loss is at most one. Thus $21d-6\ge20d-1$, impossible. This forces determinant zero.

For clarity, dividing columns by $U^7$ leaves $1,\ell_U,\ell'_U$, $\ell_U=U'/U$, in characteristic seven. Thus the two logarithmic differences relative to any of $X,Y,Z$ are dependent over the seventh powers. Pick a nonzero one $v$, which exists since all ratio degrees are at most four. Equation (8) implies $\gamma+\ell_{W_0}-\ell_Z$ is also a seventh-power multiple of $v$ (use an appropriate reference). At infinity any nonzero logarithmic derivative of a ratio of degree $\le4$ has order between 1 and 5 as a function in the $T$ derivative, by local expansion. A nonzero $\gamma$ would give order zero, impossible. With $\gamma=0$ all nonzero logarithmic differences are constant multiples of $v$. Indeed the order difference of any two is divisible by seven but has magnitude at most four at finite points (orders $-1$ through 3) and at infinity. By residues the constants are in $\mathbb F_7$. At a zero of one form, some ratio has nonzero residue since $d<7$. At least two forms are nonvanishing and their log difference has zero residue, so they are proportional. If only one form vanished the other three would be proportional and the linear relation would force constancy. Thus two vanish. The two nonvanishing forms must cancel in the signed sum, and then the vanishing pair cancels too.

Relabel so that **before common-factor removal** the reductions are $P,-P,Q,Q$ with $P,Q$ nonproportional. The index paired with the marked row is uniquely determined by $p_0$, hence the same on every first disc. Write $n=\deg P\le4$ and $\deg Q=n-l$ with $l\ge1$ by the direction at infinity.

**Restoring the common factor.** Write $\ell_f=f'/f$ in characteristic zero in the disc coordinate. Dividing a Wronskian by the product of its columns' functions gives the determinant of columns $(1,\ell_f,\ell_f'+\ell_f^2)^{\rm tr}$. For the triple $A^7,B^7,C^7$ subtract the first column from the other two. The logarithmic differences are $7\,d\log(B/A)/dT$ and $7\,d\log(C/A)/dT$. Subtract a constant multiple of $A$ from $B$ to minimize the difference norm, by matching any coefficient of $A$ of maximum size. After scaling that difference to norm one it reduces to $E$ with $E/P$ nonconstant, of degree at most four. Consequently the normalized first logarithmic difference reduces up to scalar to $u'$ for $u=E/P$. The other reduces up to scalar to $v=(Q/P)'/(Q/P)$. Both are nonzero. Quadratic log terms drop out after column normalization because all original logarithmic derivatives of seventh powers have norm $\le |7|$. At infinity $v$ has a nonzero simple logarithmic residue as a differential, while $u$ has nonzero first varying exponent of absolute value at most four. Hence $u'v'-u''v\ne0$. Equation (7) after dividing and normalizing gives
$$
 u'v'-u''v=c_1 Q^3/P^4,\qquad c_1\ne0. \tag{9}
$$
After norm scaling, $t^{a-2}$ has constant nonzero reduction on this disc. The normalization is justified by the nonzero left reduction.

At infinity use $z=1/T$. The determinant of derivatives in $z$ gains $(dT/dz)^3$. If the first varying term of $u$ has signed exponent $j$ (negative for a pole), the left order is $j-3$ since the leading coefficient is a nonzero multiple of $lj^2$. On the right it is $n+3l-6$. Thus $j=n+3l-3$. Since $E/P$ regular at infinity can vary there to order at most $n$, we have $l=1$, $u=\mathrm{const}+c_2/P$, $c_2\ne0$. No root of $Q$ can miss $P$, since a zero there of multiplicity $b$ would require first variation order $3b+3>4$. More generally at a common root with multiplicities $a',b'$ different, the orders give $-a'-3=3b'-4a'$, so $a'=b'+1$. This also holds at any root of $P$ alone. It follows that $Q\mid P$ and $P/Q$ is linear. At a shared equal multiplicity $e>0$ away from the root of that linear function, $v$ is regular nonzero. Then the left has order $-e-2$ by $u''$, against $-e$ on the right. After translating the residue coordinate and absorbing scalars the **whole** reduction is therefore
$$
 P=T^n,\qquad Q=T^{n-1},\qquad 1\le n\le4. \tag{10}
$$

**Root budget.** Form the nonzero polynomial in the original variable
$$
 K(t)=t(C'D-CD')-(a/7)CD,\qquad \deg K\le7.
$$
It cannot vanish identically because $t^a$ is not a seventh power. In the same translated disc coordinate let $L$ be the nonzero reduction of $K$ after norm scaling. In the triple $C^7,t^aD^7,A^7$ the two log differences from the first column reduce after individual scaling to
$$
 V=L/T^{2n-2},\qquad R=1/T
$$
up to nonzero constants. Indeed the first is a scalar times $K/(tCD)$ and the second uses $P/Q$. All three unscaled logs have norm $\le |7|$, including the twist since $|\beta|\le|7|$. Thus the reduced determinant is either zero or a scalar times $P^3/Q^4=T^{4-n}$ by (7). In either case every exponent $i$ of $L$ must satisfy
$$
 i=n+4\quad\text{or}\quad i\equiv 2n-3\pmod7. \tag{11}
$$
This follows by applying $VR'-V'R$ to each monomial. If the normalized left side reduces to zero we use just the homogeneous alternative.

The coefficient at $i=2n-3$ itself is zero. On an annulus just inside radius one, the Laurent residue of the characteristic-zero log difference is seven times the difference of the numbers of roots of $D,C$ in the open disc about the translated origin. These counts are both $n-1$ by (10), and the twist has no zero there. Scalar normalization preserves zero residue. To see directly that this passes to $V$, expand the rational expression after making the denominator integral with monomial reduction. Its inverse is a monomial times a convergent geometric series on an annulus containing radius one. Coefficient reduction gives exactly the Laurent coefficients of the reduced monomial quotient. The residue calculation also follows by expanding each linear logarithmic factor separately. For $1\le n\le4$ the least remaining nonnegative homogeneous option is $2n-3+7=2n+4$ or higher. Hence the closed disc contains at least $n+4$ roots of $K$, counted with multiplicity.

Two first discs from the selected linear combination coincide or are disjoint, by nesting of intersecting nonarchimedean discs and the first-change definition. Each contains exactly $n$ roots of that combination since its reduction has degree $n$ by the choice at $p_0$. They account for all four roots, so the **same** $K$ has at least $4+4=8$ roots. This contradicts $\deg K\le7$, finishing (6). No assumption of distinct roots after reduction was made.

### 1.8 A necessary contact condition at 29 and 30 and why it stops

**PROVED-FULL [implication | unchecked | class].** For $q=4$, $r=1,2$ let
$$
 A^7-B^7=t^r(C^7-D^7),\qquad \deg A,B,C,D\le4 .
$$
Use $\delta=T\,d/dT$ after any centred scaling $t=\lambda T$. The ordinary Wronskian contains $(ABCD)^5$ and the additional endpoint factors of order $2r-2$ at each end, even if blocks meet there. Its residual homogeneous degree is $4-r-2=2-r$. The $\delta$-Wronskian therefore has the affine form
$$
 c\,t^{2r+1}(ABCD)^5 S(t),\qquad \deg S\le2-r, \tag{12}
$$
by the factor $t^3$. At $r=1$ adding a block to a marked row at its end raises the two-order price from zero to six, at least five. The unmarked rows at that end cannot vanish there because both marked rows already do.

At any radius normalize the four forms individually. Consider the stratum where both pairs have proportional reductions, denoted $P,P,Q,Q$ up to scalars. At least one pair is proportional at every radius, since the exponent classes $0,r$ cannot cancel each other after simultaneous normalization. For the first pair subtract a multiple of $A$ from $B$ matching a maximal coefficient as in §1.7. The log difference $7\delta\log(B/A)$ after norm scaling reduces up to scalar to $\delta u$ for a nonconstant $u=E/P$ of degrees at most four. Analogously let $v=G/Q$ for the second pair. The mixed log difference reduces to $\pm r$. For log differences $x,y$ with reference the first column, the divided determinant is
$$
 x\,\delta y-y\,\delta x+xy(y-x).
$$
Thus the normalized leading tests, **if both left sides are nonzero**, are
$$
 (\delta-r)\delta u=c_3 T^{r+1} S_0\,Q^3/P^4,\qquad
 (\delta+r)\delta v=c_4 T S_0\,P^3/Q^4,\qquad c_3c_4\ne0, \tag{13}
$$
where $S_0$ is norm-scaled reduction of $S(\lambda T)$. This follows from (12) with the two choices of repeated pair. In case of proportional reductions, if the first left side vanishes, $u$ is a constant plus a multiple of $T^r$. Indeed a nonzero finite pole persists with two extra orders, and on Laurent exponents $-4,\ldots,4$ only $0,r$ are killed. Likewise for $v$ use $-r$. In such a case a higher-order test is necessary.

At a nonzero root let $a,b,s$ be the multiplicities of $P,Q,S_0$. The poles on the left have orders at most $a+2,b+2$. Consequently $3|a-b|\le2+s$. In particular for $r=2$ the nonzero roots coincide with multiplicity. Any such common root has multiplicity at least three, since an actual pole on the left has order at least three. For $r=1$ multiplicities coincide except possibly at one simple root of $S_0$. If the two forms have the same number of nonzero roots counted with multiplicity, they coincide there as well. Any common multiplicity is at least $3+s$ or at most $s$. Thus, for example, with four nonzero roots counted with multiplicity on each side the only possible partitions are $(4)$ and $(3,1)$, the latter requiring the residual at the singleton. This is a restriction at a radius, subject to the two stated tests.

**REFUTED [counterexample | unchecked | instance].** These necessary equations do not exclude a size-four collision. In characteristic seven take
$$
 P=Q=(T-1)^4,\qquad v=(T-1)^{-2},\qquad u=T^r v,\qquad
 S_0=(4-2r)T+2(r+1).
$$
Both numerators have degrees at most four. The first left side equals $T^r$ times the second, which equals $T S_0/(T-1)^4$. At $r=2$ the residual is constant, at $r=1$ linear. Dropping $xy(y-x)$ would give a false pair of ordinary second logarithmic derivatives and spurious moment obstructions. In §1.7 both log differences before scaling have norm at most $|7|$, so the quadratic terms there really disappear. This control is a solution only to the reduced contact tests. Neither degree 29 nor 30 is decided here.

### 1.9 Independent frontier checks and an unconditional extension

**PROVED-FULL [theorem | unchecked | class].** [Seat 6, lines 55–59](carbon_w20_ultrab_seat6_fourterm_n7_deg37_artin_polyval.md#L55-L59) confirms the $78=78$ constraint used in (7) and the distinct-residue case. Its [cyclic Miller calculation](carbon_w20_ultrab_seat6_fourterm_n7_deg37_artin_polyval.md#L49-L54) is complementary to the [prior elliptic degree-seven exclusion](../wave-18/astra_w18_allrank_vojta_subspace_and_septic_exhaustion.md#L136-L185). For the [ceiling at 84–88](carbon_w20_ultrab_seat6_fourterm_n7_deg37_artin_polyval.md#L84-L88) use units on the **affine** generic fibre, with divisors supported at the punctures of the proper completion. A relation constant on that fibre lies in $k(F)$ by geometric integrality, so unique factorization gives only the multiplicity relations. Thus $\kappa_{\rm rat}\le\kappa_{\rm alg}\le\sum_a(r_a-1)\le r_\infty-1\le d-1$ for primitive $F$, with $r_a$ distinct factors and $r_\infty$ geometric punctures. At $r_\infty\le2$ skip the conjugate search. Equation (1) extends the conclusion to the dimension of the full large-prime local tests.

**Higher divided differences.** Extend [the three-point estimate, 93–95](carbon_w20_ultrab_seat6_fourterm_n7_deg37_artin_polyval.md#L93-L95) to
$$
 F=(P(x)-Q(y))^2+x+B
$$
for rational polynomials with positive leading coefficients, $q=\deg P>p=\deg Q\ge2$, $q$ odd, $p$ even, with arbitrary fixed $B$. There is no $q<2p$ or coprimality requirement. For any integer $q/p<k\le q-1$ put $\sigma=2(k-q/p)/(k(k+1))>0$. Then $\#\{z\in\mathbb Z^2:F(z)\le N\}\ll N^{1-\sigma}$. It also bounds distinct values after arbitrary integral polynomial substitution. Here $x$ is bounded above by $N+O(1)$, and $x<0$ costs $O((1+N)^{1/(2q)+1/(2p)})$ **pairs** by the opposite signs at infinity. Up to $x\le\sqrt N$ on the positive side, $x\ll N^{1/(2q)}$ costs the same box bound. Beyond a sufficiently large multiple of $N^{1/(2q)}$ the number of $y$ per $x$ is $O(1+\sqrt N x^{-q+q/p})$ by the two monotone tails of $Q$. Summation gives $O(\sqrt N)$.

For $\sqrt N<X\le N+O(1)$ on $[X,2X]$ each tail lies within $\Delta\ll\sqrt N X^{-q+q/p}$ of a real branch $f=Q^{-1}(P(x))$. Its convergent Puiseux expansion starts with $c x^{q/p}$, hence $|f^{(k)}|\asymp X^{q/p-k}$ with constant sign since $q/p$ is nonintegral. We have $\Delta\ll X^{q/p-k}$ because $k\le q-1$. On intervals of length $H=c_0 X^\sigma$, any $k+1$ points give an integer determinant with columns $1,x,\ldots,x^{k-1},y$. By divided differences for the main term and Vandermonde cofactors for the errors, its absolute value is
$$
 \ll H^{k(k+1)/2} X^{q/p-k}+H^{k(k-1)/2}\Delta<1
$$
for sufficiently small fixed $c_0$. Thus the points lie on a polynomial of degree $<k$ if there are at least $k$ points, since each abscissa has at most one point per thin strip. If $k+1$ abscissas have successive gaps at least $M$, the error in the divided difference of order $k$ is $O_k(\Delta/M^k)$, smaller than the main term for fixed large $M$. Hence there are $O(1)$ points per interval by selecting separated integers greedily. Sum $O(X^{1-\sigma})$ over dyadic blocks. Taking $p=2,q=3,k=2$ recovers $5/6$.

**A genuinely noncoercive adelically surjective example.** Set
$$
 G(x,y)=F_5(x,xy)=(x^3-x^2y^2)^2+x+2 .
$$
It is constant on $x=0$ and has the same $O(N^{5/6})$ upper bound for distinct levels by containment. At $x\ne0$ the substitution is invertible over a residue field. For odd characteristic every fibre of $F_5$ is geometrically integral by the substitution $z=x^3-y^2$, $x=a-2-z^2$, giving $y^2=(a-2-z^2)^3-z$. A square of a cubic with no fifth or third degree term and nonzero sixth coefficient would have zero linear term. The plane genus bound and the normalization argument [at line 92](carbon_w20_ultrab_seat6_fourterm_n7_deg37_artin_polyval.md#L92) leave at least $p+1-20\sqrt p-6-4$ smooth affine points with $x\ne0$, positive for $p\ge479$. Indeed singular branches cost at most twice the affine genus deficit, infinity at most six and the removed line at most four. The verifier checks every prime through 479 with this extra restriction. Hensel and CRT now give **every residue modulo every positive integer** for $G$. The positive prime tests use actual smooth points. Neither bad reduction of an individual singular level nor a missing real lower bound is being used to explain this barrier.

### 1.10 Row 22 with its actual cutoff

**PROVED-FULL [equivalence | unchecked | universal].** The [five clauses, 15–40 and 267–280](../../statements_only/statements_only/FueterPolyaConjecture.lean#L267-L280) have the following dependencies. The title of the [W12 module](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L505-L535) does not discharge the pencil hypothesis in its type.

| Clause | What suffices |
|---|---|
| `PairingUnique` | Specialize `DegreeTwo` to the quadrant, then use the quadratic Fueter–Pólya theorem. The output is the exact disjunction with coefficients $(3,1)$ or $(1,3)$ in $2f$. |
| `NotOntoNat` | An image equal to $\mathbb N$ is bounded below. Apply §1.5 to the first $n+1$ levels and let $n$ tend to infinity. No injectivity is assumed. |
| `NoIntPairing` | [Integral Lang–Vojta over $\mathbb Q$, 7–58](../wave-18/astra_w18_fueter_nointpairing_polyval_and_serre.md#L7-L58) suffices. Alternatively (3) excludes a bijection in the big case, since a polynomial section integral at one integer forces a whole lattice coset into its image by injectivity. The same section argument excludes the ruling, the line case has collisions, and the two-puncture argument uses unit collisions or the two explicit equal-value curves in the cited proof. |
| `NoRatPairing` | [Weak surface Bombieri–Lang and Bresciani's bounded-fibre alternative](../wave-18/astra_w18_granville_stark_fueter_polyval_and_moduli.md#L62-L73) imply the needed [pencil assertion](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L283-L286). A generic section would agree with the unique rational input on two different infinite rows, forcing its first coordinate to be identically zero and one. V supplies surface nondensity by empty boundary and big canonical class. |
| $\forall A,\ A=\mathrm{termsConst}\Rightarrow$ `RatInjective` $(24+2A)$ | The exact assertion $I$ says that for every odd natural $n>24+2\,\mathrm{termsConst}$, $(x,y)\mapsto x^n+3y^n$ is injective on $\mathbb Q^2$. The forward specialization uses reflexivity, the converse equality substitution. |

For the signed alternative, if $P(t_0)=z_0$ is integral, $P$ is integral on $t_0+M\mathbb Z$. On the coset $z_0+M D_f\mathbb Z^2$ with $D_f$ clearing $f$, $f(z)$ lies in that progression. Injectivity forces $P(f(z))=z$, impossible on a Zariski dense set. For (3) after clearing $f$ apply this argument to the rescaled section $P(D_ft)$ at the value $t_0=f(z_0)$, an integer for a signed bijection.

Thus **under V, row 22 is equivalent to $I$**, with no additional unresolved conjunct. The [printed composition at 159–181](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L159-L181) gives $\mathrm{termsConst}\ge T_8(99082)>T_6(421)$ for iterated base-two exponentiation. [Row 23, 11–17](../../statements_only/statements_only/FueterPolyaExplicit.lean#L11-L17) uses the weak endpoint, and [W11, 1913–1916](../lean_direct/DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean#L1913-L1916) supplies it from row 18. The prior **27 ∧ 18 ∧ 06 ⇒ 22** uses the paper pencil and signed deductions with the direct arrows. The new route needs neither the printed bounds of 06 nor all ranks of 18 if 23 is supplied. With V and 18 there is no remaining paper conjunct. [The all-rank free cutoff](astra63_w20_effective_subspace_row18_allrank_descent.md#L1-L13) does not itself grant 18. An unpriced eventual exponent or a height constant at seven would likewise miss $I$. For the [early comparison lead](../wave-04/webui_audit_w4_08_carbon.md#L168-L181) I obtained the five exponents $99082,313356,668174,3974414,3974414$ from the nested calls at lines 115–123 and 221–263 of row 22. I use only the direct theorem's weaker sufficient lower bound.

### 1.11 Finite evidence and reproduction

**EXACT-COMPUTED [theorem | unchecked | finite_test].** On the designated existing AWS worker I created the requested fresh directory, supplied a copy of the tar, the 41 unmodified source files and the W11 and W12 arrow files, and ran the standalone standard-library [checker](../checks/astra63_w20_polyval_fourterm_fueter_check.py) from that layout.

~~~sh
python3 -B attacks/checks/astra63_w20_polyval_fourterm_fueter_check.py --root . --work work --selftest
~~~

The final fresh run computed eight stages. A second invocation resumed eight, rechecking immutable inputs and redoing the mutation suite. Both returned vector SHA-256 `d413d4d0b7d5b97dfd4f813506586990a0fa2343d7bdc73ab8a5b3fdbcac883b`, also matched locally. The append-only stage records use script and source identities and a digest of each result. A fresh work path independently recomputes all stages. The hashes detect accidental drift, with no adversarial trust in a writable cache implied.

| Finite work | Exact output |
|---|---|
| [Galois and sieve, 111–168](../checks/astra63_w20_polyval_fourterm_fueter_check.py#L111-L168) | $1/2,2/3$, 31,016 residue pairs, 17 hits at the bad shifts, 20 Selberg indices with exact quadratic form |
| [Cusp and product, 170–256](../checks/astra63_w20_polyval_fourterm_fueter_check.py#L170-L256) | 92 primes, 20,059 smooth target classes with $x\ne0$, 12,291 curvature exponents, 500 product margins, 252 monomial budgets and 60 nonzero determinant identities |
| [Endpoints and collisions, 258–355](../checks/astra63_w20_polyval_fourterm_fueter_check.py#L258-L355) | 276 labelled residue signatures. At 28, 16 single and 180 distinct cases with zero slack. 2,640 endpoint additions and 15,240 matrices testing both ends and an ordinary shared or repeated block. First failed naive divisibility at $j=6,l=5$. |
| [Disc and paired checks, 357–473](../checks/astra63_w20_polyval_fourterm_fueter_check.py#L357-L473) | 3,401 five-fibre partition profiles, 36 finite order comparisons. Possible reduced $K$ indices for $n=1,2,3,4$ are $\{5,6\},\{6\},\{7\},\varnothing$. The five multiplicity partitions of four need at least $20,16,12,12,8$ roots. 686 mixed jets and 36 exact collision evaluations check §1.8. |
| [Binders and mutations, 76–106](../checks/astra63_w20_polyval_fourterm_fueter_check.py#L76-L106) and [475–571](../checks/astra63_w20_polyval_fourterm_fueter_check.py#L475-L571) | **101 rejected, zero survived**. 68 fragment changes after bypassing the byte seals, 33 changed implementations rejected at their specified tests. Trace SHA-256 `fd6ab32a12308c9ccf1a1e775f648a3def146995399d4bde6adfa2d550e5a260`. |

The first implementation tested an unused singular primitive coefficient in a discarded argument and did not require the four non-power consequences of V *before* adjoining $I$. I corrected both. The first AWS version then rejected 100 changes but missed the mixed quadratic contribution at 29 and 30. The corrected version checks the full determinant and the opposing example. The earlier script and run outputs are retained separately on the worker. These counts cover finite identities, inequalities and specified matrices. They do not verify the global Vojta argument, generic-fibre classification, nonarchimedean lifting and first-disc argument, external papers or a Lean proof. In particular the contact tests at 28 complement the paper argument over arbitrary coefficients. They are not an enumeration of every polynomial or of all seventh-root grids.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**[implication | unchecked | universal]** The hypothesis V in §§1.4–1.5 is the only conjectural input of the new value argument. Its required dimension $2k$ depends on the polynomial. The one-fixed-surface nondensity consequence used in the older sector proof would not by itself give the product height estimate. No unconditional bound is claimed on all primitive pencils with $2g-2+r>0$ and $\kappa<1/2$. In particular geometric irreducibility of all fibres eliminates the good-prime dimension yet does not decide the Diophantine image. On paper [the printed dependency register](astra63_w20_41file_archive_closure_map_and_standalone.md#L19-L32) can dispense with 27 as an extra input if 39 is available and the new arrow survives audit. This is a proposed implication, with no change here to the accepted graph or Gate C.

**[theorem | unchecked | class]** The [earlier grid and elliptic results, 168–223](astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L168-L223), [classification through degree seven, 95–111](../wave-18/astra_w18_allrank_vojta_subspace_and_septic_exhaustion.md#L95-L111) and §§1.6–1.8 give the following necessary conditions on a surviving nonlinear obstruction. The Row 21 paper exclusion of 28 itself is unconditional.

| Normalization | $b$ | Connected lift $h$ | Quotient degrees left |
|---|---:|---:|---|
| Rational | 0 | 1 | $7q$, $q\ge8$ |
| Rational | 2 | 7 | First 29 or 30. Then at 35 only one marked index can survive. Equal nonzero residues at a common end need $q\ge6$, and distinct ones need $q\ge6$ with a collision of multiplicity at least six in §1.6. |
| Elliptic | 0 | 1 | $7q$, $q\ge8$ |
| Elliptic | 0 | 7 or 49 | $7q$, $q\ge2$. At 14 only $2+1+1$ and four distinct root bundles survive. |

No non-cancellation example is constructed. The inclusive Box condition $4m\ge7(r_{\rm marks}+2g-2)$ does not imply $\Delta_7\le0$. The previously recorded conic with $m=2,b=r_{\rm marks}=3$ has positive defect $4/7$. A genuine defect-nonpositive survivor gives unbounded off-line heights over a fixed number field via rational parametrization or a nontorsion point on an elliptic lift. The reverse arithmetic route still needs the exceptional list or its substitute, height estimates and **both** printed comparisons in [lines 22–27](../../statements_only/statements_only/FourTermEquation.lean#L22-L27), including the coefficient-support multiplier `ack 13 28` and `ack 13 (finrank ℚ F + 29)`. [Arithmetic scope, 294–308](astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L294-L308) also handles a zero coordinate separately and keeps $N=8$ excluded. No whole-file height theorem follows from the new geometric bounds.

## 3. HUNCHES & UNEXPLORED BRIDGES

**[conjecture | unchecked | class]** At 29 and 30 first resolve the fourfold collision of (13) in a disc about $T=1$, retaining both the homogeneous common factor and the variation of the twist. The new equation to test is the first nonzero coefficient beyond the two leading contact equations, including the correction when $(\delta-r)\delta u=0$. On the other branch at 42, the forced multiplicity-six reduction below has $U,V$ sharing five factors. A bound on the number of roots of a relative log derivative in the corresponding smaller disc might rule it out. Neither calculation has been completed.

**[conjecture | unchecked | class]** For row 27 an unconditional substitute for V need only force a bounded-degree relation on the Cartesian power of the witnesses in each sufficiently long progression, with polynomial heights on the surviving witnesses or on the resulting equation. The curve estimate is uniform after that point. A theorem controlling points on one fixed fibre gives no such relation.

## 4. FAILED / REFUTED / NEGATIVE REGISTER — proposed errata only

| Source | Status | Proposed wording and boundary |
|---|---|---|
| [Seat 6, 90–95](carbon_w20_ultrab_seat6_fourterm_n7_deg37_artin_polyval.md#L90-L95) | CORRECTION | $F_5$ and the displayed one-sided cusp family there are **coercive** in Intake 2's sense $F\to+\infty$ on the real plane. Slow growth along the cusp still tends to infinity. Their pure leading power is the reason the non-pure criterion misses them. The negative-$x$ bound $O(N^{1/(2q)})$ counts abscissas. For pairs use $O(N^{1/(2q)+1/(2p)})$, which preserves the conclusion. For a genuinely noncoercive locally surjective control take $F_5(x,xy)$ in §1.9. |
| [Seat 6, 86–88](carbon_w20_ultrab_seat6_fourterm_n7_deg37_artin_polyval.md#L86-L88) | NOTATION | Use units on the punctured generic fibre. The complete proper curve has only constant units. The rank ceiling is unchanged. |
| New §§1.6–1.8 | GUARD | The two different residues are excluded through 35. At all degrees the first norm maximum requires a sixfold collision or worse. At 28 the single marked row is separately excluded. Keep 29 and 30 open even though the reduced contact partition is highly restricted. |
| New §§1.4–1.5 and 1.10 | PROPOSED ARROWS | V on fixed smooth projective log pairs over $\mathbb Q$ in unbounded dimensions gives 27. Under V, 22 is equivalent to its exact odd-power clause. In particular consider 39 ⇒ 27 and 39 ∧ 23 ⇒ 22 after independent review. |

**[counterexample | unchecked | instance]** Over characteristic seven take $P=(T-1)^6$, $U=(T-1)^5$, $V=-U$, $H=-T$. Then $TU^7+T^2V^7=H P^6$, yet $P\nmid H$. This invalidates induction by a single root in the strict-scale part of (5). In (13) the explicit double-pole pair defeats the two-moment exclusion at a simultaneous fourfold collision. Neither example is a characteristic-zero septic curve.

For the first erratum, $x\to+\infty$ alone forces the value to infinity. On $x\to-\infty$ the leading signs are opposite and the square beats $|x|$. For bounded $x$ and unbounded $|y|$ the square diverges. For the abscissa error, already a small box $-c N^{1/(2q)}\le x<-1$, $|y|\le c N^{1/(2p)}$ lies in the sublevel for sufficiently small fixed $c$ and large $N$. No tracked register was edited.

## 5. DO-NOT-REDO & KILL CRITERIA

* At $r_\infty\le2$ skip nonrational level searches. When $\kappa<1/2$ a method using only the product of the good-prime local image measures cannot supply the missing dimension. Test it on $F_5(x,xy)$.
* In the product proof insist on the unmarked interior blowup, fixed Vojta data, discrepancy $k-2$, and a curve bound uniform on the shortened progression. A fixed fibre count or a diagonal on the input points does not certify this step.
* At 28 prune repeated and shared ordinary roots in characteristic zero, but keep common factors after reduction. At a centred mixed pair retain $xy(y-x)$ in the log determinant. At an off-centre disc check the twist derivative before discarding that term.
* For 22 specialize the universal equality binder and compare the printed towers in the correct direction. For 21 separate the geometric search from both Ackermann prices. No Gate C change.

**Digest convention.** Hash each complete Markdown file with the 64 hexadecimal digits in its report and inbox slots simultaneously replaced by zeroes. The verifier slot is its literal SHA-256. The handback gives the literal hashes of all three files.

```yaml
completion_record:
  proved: "[implication | unchecked | universal] The rational-point Vojta hypothesis implies PolynomialValues and reduces FueterPolyaConjecture to its exact power clause. [theorem | unchecked | class] Rational septic quotient degree 28 excluded. The first rational possibility is 29. A noncoercive cusp hits every residue with O(N^(5/6)) levels. AWS rejected 101/101 mutations."
  open_assumptions: "Vojta on fixed smooth log pairs in arbitrary dimensions for the universal value theorem. No full septic classification, Ackermann comparison, independent paper audit or Lean replay."
  hunches: "Resolve the fourfold paired collision in a smaller disc. Seek an unconditional product relation on witnesses in long progressions."
  refuted: "The two-moment argument at 29 and 30 drops a mixed quadratic term. Strict-scale induction fails at multiplicity six. Seat 6 F5 is coercive. Proposed errata are in section 4."
  do_not_redo: "Keep the interior exceptional divisor unmarked, the curve estimate uniform, the disc common factor and the exact odd-power threshold."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — Conditional full row 27 and a smaller premise for row 22. Eliminates every surviving rational degree-28 signature in row 21."
  audit_needed: "Review the product blowup and curve bound, two-puncture classification, first-disc coverage and normalized Wronskians, and the inherited sector and pencil deductions."
  next_attack: "At degree 29 retain the mixed twist in the first nonconstant disc above the paired collision."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_polyval_conjugate_shift_fourterm_deg28_fueter.md 1973348352fc39cb460ae9c9e43a8c12be7d996c5dbde1120f94f34533c11c8e"
    verifier: "attacks/checks/astra63_w20_polyval_fourterm_fueter_check.py 5e33d47f1f68b256a8e0d07977da8e3429c944b40d8c771ea8fcc7774bc79ec5"
    inbox: "wiki/inbox/20261213-032707_astra63-w20_polyval-fourterm-fueter_bc2a.md 6d026fd232c675b8134aa9473593f21c8c3349c0cec701e17329b8e8d1686107"
```
