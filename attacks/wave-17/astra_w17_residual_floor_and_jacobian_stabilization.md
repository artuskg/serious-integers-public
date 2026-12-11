# Residual floors on curves and stabilization on potentially good abelian varieties

Wave 17, frontier 4, lane 2. The mathematical baseline is `29a4dc855d6e941766c6539e1080afb67f686c35`. The checkout inspected also contained the expressly requested Frontier 3 result at `66f2c1c299a37bb3b19c8ad934dcf4d3f6e9caed`. The archive source tree at both commits is `8c3d5478ea29beb686fda26c93088e09b2f1e045`. The independent TAR has 346,624 bytes, 41 regular members, and SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

**Both specified Jacobians lose their entire defect in finite dimension.** The ternary sequence is exact in every power. For Bolza the stable determinant costs \(3/2\), and the one-copy cost is in \([7/4,15/8]\). The proof of eventual equality uses a moving collection of rational functions on a good abelian model and works in every dimension of the abelian variety. Two distinct wild elliptic tails on a new genus-two curve yield a residual floor \(1/18\). A change of the second cubic gives the same component orders and floor zero. On the dyadic Fermat quartic the three individual thresholds are all \(-1/8\) and all three slopes are \(-1/2\). Over the original field \(dx/y^3\) has floor zero and its two coordinate multiples have strictly positive floors.

| Field and variety | Form | One copy | Stable slope \(s\) | Total defect in high powers |
|---|---|---:|---:|---|
| \(\mathbb Q_3,\ C_3\) | \((x+3)dx/(2y)\) | \(1/6\) | 0 | \(1/6\), all \(d\), prior result |
| \(\mathbb Q_3,\ \operatorname{Jac}(C_3)\) | stated determinant | \(7/6\) | 1 | 0 for \(d\ge4\), least possible |
| \(\mathbb Q_2,\ C_{\rm Bolza}\) | either stated curve form | \(11/8\) | 1 | \(1/8\) for \(d\ge6\), prior result |
| \(\mathbb Q_2,\ \operatorname{Jac}(C_{\rm Bolza})\) | stated determinant | \([7/4,15/8]\) | \(3/2\) | 0 for \(d\ge4\), sufficient bound |
| \(\mathbb Q_3(i),\ C_i\) | \(dx/(2y)\) | \(7/6\) | 1 | \(1/18\) for \(d\ge5\) |
| \(\mathbb Q_3(i),\ C_1\) | \(dx/(2y)\) | \(7/6\) | 1 | 0 for \(d\ge4\) |
| \(\mathbb Q_2,\ F_4\) | \(dx/y^3\) | \(-1/8\) | \(-1/2\) | 0 for \(d\ge23\) |
| \(\mathbb Q_2,\ F_4\) | \(x\,dx/y^3,\ y\,dx/y^3\) | \(-1/8\) | \(-1/2\) | equal, strictly positive limits \(\le5/4\), exact value open here |

## Gate C Strength Ledger

\(U\) denotes the unconditional arrow \(\mathrm{ZFC}\Rightarrow T\) for the precise row. \(N\) denotes a proved obstruction in its indicated class. The five arithmetic columns use the universal anchors and their corresponding benchmark targets from the canonical ledger. A dash gives no implication. [Gate C definitions](../../STRENGTH_LEDGER.md#L3-L23)

| Scope | Statement | ABC | Axiom D | ERH | Artin | Dedekind | GEOM |
|---|---|---|---|---|---|---|---|
| Universal | Eventual zero for every potentially good abelian variety with invariant volume | — | — | — | — | — | U, local determinant |
| Universal | Existence and boundedness of the curve floor, finite plateau in the presence of a ground neutral component | — | — | — | — | — | U, pooled descent and propagation |
| Class obstruction | Geometric semistable components and their normalized orders alone determine the fixed-field floor | — | — | — | — | — | N, two explicit wild pairs |
| Benchmarks | Ternary Jacobian sequence, Bolza stable slope and eventual equality, two genus-two floors, Fermat orders and transposition quotient | — | — | — | — | — | U, specified local conclusions |

**Foundational Leverage.** The determinant of the valuation-ring span of rational logarithmic differentials measures both descent of stable invariant volumes and the residual cost of independent points on distinct curve components.

## 1. Threshold, archive and the general curve bound

Normalize \(w(p)=1\). At higher rank, inequalities with a rational number mean comparison to that multiple of \(w(p)\) in the divisible ordered hull. A witness for an upper bound \(b\) at a valuation of a function field \(F/K\) is a rational log wedge \(\ell\) of full degree with \(w(\ell/\Omega)\le b\). Take the infimum of uniform rational upper bounds, denoted by \(\alpha_K\). The valuation-ring span of such wedges gives the same test by the ultrametric inequality. Scalar multiplication by \(c\) changes the threshold by \(-v(c)\). A lower divisor must bound **every** rational log wedge from below. We use arbitrary extending valuations for upper bounds and cofinal vertical divisors for our geometric lower bounds.

In `LangSilvermanConjecture.lean` the actual equation is \(\omega=c\sum a_j\ell_j\), \(a_j\in O\). Thus if the minimum witness cost is \(\beta\), the allowable constant valuations satisfy \(v(c)\le-\beta\), with endpoint attainment checked separately. The fixed constant value group imposes rounding. At a rational prime the archived `normalizedLogAbs` is \(-v(c)\log p\). The archive subsequently optimizes over composita and cofinal valuations. In `HeightConjecture.lean`, `bounds` uses eventual degree inequalities for smooth multipliers, `stableHeight` is their infimum, and `StableHeightWith` asserts both the greatest-lower-bound property and a global upper bound. Our Néron calculation determines the stable local determinant entering this comparison. The separate period-domain predicate `OptimalHeights` requires bounds for equations and coordinate ratios. None of those global inequalities follows from a single local exponent. [Log lattice and finite place](../../statements_only/statements_only/LangSilvermanConjecture.lean#L46-L84) · [Smooth bounds and Néron comparison](../../statements_only/statements_only/HeightConjecture.lean#L279-L292) · [Period receiver](../../statements_only/statements_only/ZilberPinkHeights.lean#L304-L312)

For every smooth projective geometrically connected curve of positive genus and nonzero regular \(\eta\), let \(L/K\) give split semistable reduction, and \(s=-\min_V\operatorname{ord}_V(\eta)v(\pi_L)\) in the relative dualizing line. This is independent of further extension. The normalized form extends on the model and generates at a minimum component. Properness and the node and smooth charts give the upper cover over \(L\). Restricting the product of generic minimum components gives \(\alpha_K(C^d)\ge ds\). A ground-field single-copy upper bound is finite by coherence. For \(q=[L:K]\), \(n=\max(1,q-1)\), pooled descent gives
\[
 0\le\delta_{d+1}\le\delta_d\quad(d\ge n),\qquad
 0\le\delta_d\le \min(d,n)(\alpha_K(C)-s),\qquad
 c_\infty=\inf_{d\ge n}\delta_d.
\]
For \(d<n\) use separate witnesses on each factor. Thus **unbounded total growth is impossible**, and the limit exists as an ordinary real number. If a reduced, geometrically integral, generically smooth component over \(K\) or an unramified extension carries \(c\eta\) as a generator with \(v(c)=s\), adjoining its generic point gives the reverse inequality \(\delta_{d+1}\ge\delta_d\) at every \(d\). In this case \(c_\infty=\delta_n\) and there is a finite plateau. The proof appends a separating residue parameter by Gauss and then an étale chart. Exactly one new differential can occur in a full wedge. These results do not require maximizing valuations to exist. [Semistable component proof](astra_w17_universal_cartesian_stable_slope.md#L242-L255) · [Pooled elimination](astra_w17_eventual_zero_cofactor_and_adelic.md#L134-L151) · [Neutral component propagation](astra_w17_m0d3_coupled_diagonal_budget_and_bolza_square.md#L222-L237)

## 2. Quadratic descent and the two Jacobians

For a generically separable quadratic function-field extension \(E/F\) with involution \(\sigma\), an extending valuation either has two prolongations or is invariant. In the split henselian case each local extension has degree one. Henselizations preserve the integral log span after scalar extension because local étale extensions give integral ordinary differentials by base change, and an element of the same value as an old element differs from it by a unit. The same argument handles unramified constants in all dimensions.

In the invariant case let \(\gamma(h)=w(h-\sigma h)-w(h)\ge0\), allowing infinity for invariant \(h\). Among all the functions in a candidate wedge and any specified noninvariant comparison function, choose \(u\) minimizing \(\gamma\). Write \(h=a+bu\), \(a,b\in F\). Then \(w(bu/h)=\gamma(h)-\gamma(u)\ge0\) if \(b\ne0\), and \(a/h\) is integral. Thus all the selected \(d\log h\) lie in the old log span plus the one row \(d\log u\), with integral coefficients. The identity
\[
 (\sigma u-u)\,du=dN(u)-u\,d\operatorname{Tr}(u)
\]
expresses this extra log row in the old span with loss at most \(\gamma(u)\). It occurs at most once in a top wedge. For odd residue characteristic take a trace-zero comparison element, for which \(\gamma=w(2)=0\). This proves equality of the log spans needed in top degree, also for **geometric** quadratic extensions. A product of independent swaps is handled one swap at a time.

Put \(\eta=dx/(2y)\) and \(\Delta=x_2-x_1\). The Abel map from two ordered copies pulls back the chosen invariant volume to \(\Delta\eta_1\wedge\eta_2\). The determinant of \((x_1+x_2,x_1x_2)\) is \(-\Delta\), and the unordered function field is that of the Jacobian. The two-point description applies at the generic field even when a valuation specializes to the diagonal.

**Ternary Jacobian.** The curve is \(y^2=(1+x^2)(x^3+81x+243)\). In each pair take the point of smaller \(w(x)\) in the \(x\eta\) frame. Then \(w(\Delta)\ge w(x_{\rm chosen})\). The pinned \(x\eta\) cover has cost \(\le0\) and the remaining \(d\) points can be covered jointly in the \(\eta\) frame. Tame descent under every swap yields
\[
 \alpha_K(A^d)\le\max\bigl(d,\ 7/6+(d-1)17/18\bigr).
\]
For the second-branch lower divisor take the \(d\) inner points of the sharp pinned raw construction and append \(d\) independent outer generic points. Their abscissas are ordinary Gauss units. The new quadratic residue equations are geometrically integral over the preceding residue fields, since \(x^3(1+x^2)\) has odd order at zero. The old rows retain their derivative bounds, the extra rows have gain zero, and every \(\Delta\) is a unit. Restriction to the smaller unordered field preserves the lower bound. For the first branch take \(d\) inner and \(d\) outer generic points over a semistable field. The same unit determinant gives \(d\).

The stable fibre has two elliptic components meeting at a separating node. The Jacobian has good reduction over the stable field and its invariant cotangent lattice identifies with the sections of the curve's relative dualizing sheaf, via the identity component of the relative Picard scheme. In this compact-type case the reduction of that lattice is the direct sum of the two elliptic differential lines. The forms \(3\eta,x\eta\) reduce independently since each survives on one tail and vanishes on the other. Nakayama gives a basis. The stable Néron determinant slope is therefore **1**. The successive thresholds are \(7/6,19/9,55/18,4\), then \(d\) for all \(d\ge4\). [Ternary charts, covers and lower divisor](astra_w17_valuegroup_genus2_d0_and_cover_archimedean.md#L173-L205)

**Bolza Jacobian.** In the pinned stable charts the abscissas \(a_1,a_2=ia_1\) of the two elliptic tails have \(v(a_2-a_1)=1/2\), and \(v(x-a_j)\ge1\) at the generic point of tail \(j\). The forms \(2\eta\) and \(2(x-a_1)\eta/(a_2-a_1)\) extend. Their restrictions are independent since the second vanishes on tail 1 and is a unit multiple of the first on tail 2. Equivalently check the two stable components in the dualizing line on the normal stable surface and use the preceding compact-type identification. Their change-of-basis determinant has value \(2-1/2=3/2\). Thus \(s(A,\Omega)=3/2\).

At the opposite-tail divisor of radii \(7/8\), every ordered log determinant in the raw frame costs at least \(9/4\) and \(w(\Delta)=1/2\). This gives \(7/4\) downstairs. For an upper bound set \(a_j=w(x_j-1)\), \(a=\min(a_1,a_2)\) in this paragraph only. In the split case subtract \(w(\Delta)\ge a\) from any ordered raw upper bound. In the invariant case \(a_1=a_2\) and comparison with \(u=x_1-1\) in the quadratic lemma allows loss at most \(w(\Delta)-a\). In either case the unordered cost is bounded by the ordered cost minus \(a\). For \(a\ge1/2\) the uniform ordered bound \(19/8\) suffices. For \(0<a<1/2\) the point of smaller \(a_j\) has raw cost at most \(2a\) and the other costs at most \(11/8\). At \(a=0\) the first costs at most zero, and at \(a<0\) at most \(3a/2\). Consequently
\[
 \boxed{\ 7/4\le\alpha_{\mathbb Q_2}(A,\Omega)\le15/8,\qquad s=3/2.\ }
\]
All powers satisfy \(3d/2\le\alpha(A^d)\le15d/8\) and the equality at the lower endpoint holds from power four by the following calculation. In particular this one-copy interval rules out immediate stabilization. [Stable charts and inertia](astra_w17_valuegroup_genus2_d0_and_cover_archimedean.md#L95-L116) · [Ordered square and opposite-tail divisor](astra_w17_valuegroup_genus2_d0_and_cover_archimedean.md#L120-L168) · [Scalar outer cover](astra_w17_valuegroup_genus2_d0_and_cover_archimedean.md#L80-L93)

**Four Bolza Jacobian factors suffice.** Work first over a sufficiently enlarged unramified ground field \(K'\) and \(I=K'(i)\), using the actual tail witnesses of Frontier 3. A point in tube \(j\) has \(t=w(x-a_j)>1/2,\ \tau=(1-t)_+\in[0,1/2]\). Give each such point baseline raw cost \(1-\tau/2\). The witness \(u_i-u_h\) against the deepest anchor in that tube attains this bound, using \(x_i-a_j\) instead when \(\tau=0\). For the two anchors, let \(s_0\le S_0\) be their \(\tau\)'s. Their *extra cost above the baselines* is at most
\[
 H=A(s_0)+s_0/2+B(S_0)+S_0/2,\quad
 A(v)=\min(v,\max(3/4-2v,-v/2)),\quad B(v)=\min(v,\max(3/8-2v,-v/2)).
\]
Omit the last anchor if only one tube is occupied. For two tubes \(H\le\min(3/8,3(s_0+S_0)/2)\). Indeed for \(S_0\ge1/4\) the second surcharge is zero. For \(S_0\le1/4\) it is at most \(3/8-3S_0/2\) and the first is at most \(3s_0/2\). A single surcharge is at most \(3/8\) as well. For any outside point put \(b=\min(w(x-1),1/2)\). The outside cost is at most \(3b/2\). On \(0<w(x-1)<1/2\) the pinned witness \(y-((x-1)^2+(i-1)(x-1))\) has gain at most \(3w(x-1)/2\). The outer intervals and \(w(x-1)=0\) follow from the same cover. [Tail and outside estimates, including anchor frames](astra_w17_m0d3_coupled_diagonal_budget_and_bolza_square.md#L145-L178)

Descend the \(d\) geometric swaps first, one pair at a time over \(I\). For a pair and any constant \(c\in I\), the quadratic lemma with comparison \(x_1-c\), followed by division by \(\Delta\), saves at least \(\min(w(x_1-c),w(x_2-c))\). In the split case this follows from \(w(\Delta)\) alone. The ordered determinant can use arbitrary other points. The lemma takes a whole top wedge at each step, so these savings add. For two points from the same tube choose \(c=a_j\), and use \(c=1\) for all other pairs. Subtracting from the target \(3/2\) per pair gives the following minimum savings before paying the anchor surcharge.

| Pair | Saving |
|---|---:|
| Opposite tubes, depths \(\tau_1,\tau_2\) | \((\tau_1+\tau_2)/2\) |
| Same tube | \(1/2-|\tau_1-\tau_2|/2\ge1/4\) |
| One tube point and one outside point | \(\ge1/4+\tau/2\) |
| Both outside | \(\ge1/2\) |

For instance the mixed cost is at most \(1-\tau/2+3b/2-b\). For two outside points with \(b_1\le b_2\le1/2\) the cost is at most \(b_1/2+3b_2/2\le1\).

Descending \(I/K'\) once on the unordered product costs at most \(1/2\) by comparison with \(i-1\). With at least one opposite pair there is a sharper bound. On that pair the two residues of \((x_j-1)^2/2\) are the distinct primitive cube roots, already in the ground residue field. Its unordered quadratic polynomial has simple split reduction, so the henselization of the *ground unordered field* contains both labelled points of this pair because either value of the rational function generates its quadratic ordered subfield. Write \(a_j=A_j+B_j(i-1)\) with \(A_j,B_j\in K'\), \(v(B_j)=0\), as in the pinned charts. Then \((x_j-A_j)/B_j\) approximates \(i-1\) to value \(t_j\). The constant quadratic lemma in this henselization costs at most \(\min(\tau_1,\tau_2)\), and henselian log descent in §2 returns the ground witnesses. Thus **one opposite pair can pay the entire constant descent** out of its own saving.

Let \(m\) count opposite pairs and \(h=d-m\). If \(m=0\), the total excess is at most \(3/8+1/2-h/4\). If \(m\ge1\), reserve one opposite pair for constant descent and write \(v=s_0+S_0\). Each other opposite pair saves at least \(v/2\). Hence
\[
 \delta_{\rm local}\le \min(3/8,3v/2)-(m-1)v/2-h/4 .
\]
For \(h\ge2\) this is nonpositive. For \(h=1,m\ge2\), use \(\min(3/8,3v/2)\le1/4+v/2\). For \(h=0,m\ge4\), use \(3v/2\). With \(m=0\) four pairs suffice as well. All comparisons are valid in any ordered value group. The stable lower divisor therefore proves
\[
                    \boxed{\alpha_{\mathbb Q_2}(A^d)=3d/2\quad(d\ge4).}
\]
The same inequalities give \(\alpha(A^2)\in[3,27/8]\) and \(\alpha(A^3)\in[9/2,37/8]\). No assumption on the simplicity of this Jacobian enters the calculation.

## 3. A moving-frame theorem for potentially good abelian varieties

**Theorem.** Let \(A/K\) be any positive-dimensional abelian variety with potential good reduction over a finite extension of a \(p\)-adic local field, and let \(\Omega\) be a nonzero invariant volume. For all sufficiently large \(d\),
\[
                   \alpha_K(A^d,\Omega^{\boxtimes d})=d\,s(A,\Omega).
\]
Here \(s=v(c)\) where \(c\Omega\) generates invariant volume on a good model. It is also the finite-extension minimum. The proof gives a dimension bound, generally larger than six. It makes no simplicity assumption.

**Good model and losses on the special fibre.** Enlarge the unramified ground field by a finite amount as necessary. The threshold is preserved by étale descent. Use a finite totally ramified Galois good field \(L/K\), of degree \(q\), whose group \(G\) acts faithfully on the special abelian variety \(B\). To obtain it, take the fixed field of the kernel of the finite inertia image on a prime-to-\(p\) Tate module over the strict unramified base. The Néron–Ogg–Shafarevich criterion gives good reduction there and smooth proper base change identifies the inertia action with the action on \(B\). All these finite extension and good-model data descend after a finite unramified enlargement. Equivalently start with a finite Galois good field, kill its residue extension, and quotient the inertia kernel by the same criterion. Increase the residue field beyond \(|G|\). For \(q=1\) the smooth model supplies both bounds in every power. Write \(r=\dim A\), \(\epsilon=v(\pi_L)\).

Use a finite cover of the good model near its special fibre by \(G\)-stable affine opens. Such opens exist around each finite orbit on this projective model by taking the nonvanishing locus of the product of the conjugates of an ample section missing the orbit. The complement is affine, and quasicompactness gives a finite cover. Fix integral algebra generators \(f_j\) on each open. For a point of a prolonged valuation in that chart, put
\[
 b_i=\min\left(\epsilon,\ \max_{\sigma\ne1}\min_j
                         w(f_j(P_i)-(\sigma f_j)(P_i))\right).
\]
Here and below \(w(0)=+\infty\). The special action of \(\sigma\) is a group automorphism. Its fixed scheme is the kernel of \(\sigma-1\). Its reduction over the perfect residue field is a smooth proper subgroup scheme of positive codimension, possibly disconnected. At a point of this reduced locus choose a local parameter \(z\) in its ideal which is part of a smooth coordinate system on \(B\). Lift the coordinates étale-locally in the sense of ordinary rational functions on a Zariski open with independent differentials. For some common finite integer \(N\), the \(N\)-th power of \(z\) belongs locally to the ideal of \(\pi_L\) and the differences \(f_j-\sigma f_j\). Indeed modulo \(\pi_L\) those differences define the fixed scheme, and its radical is nilpotent modulo that ideal. Finitely many charts and elements \(\sigma\) give a uniform exponent. For \(b_i>0\) use an element attaining the maximum. Its fixed locus contains the centre, giving \(w(z)\ge b_i/N\). The good normalized volume is a unit times the coordinate wedge. Replacing each coordinate differential by its rational logarithm gives a relative log determinant of cost \(\le s-b_i/N\). When \(b_i=0\), ordinary smooth coordinates give \(\le s\). There is a finite menu. This step uses the absence of zeros of the invariant volume on the good fibre.

**An anchor for rational functions over the good field.** Put \(b=\min_i b_i\). Suppose \(b<\epsilon\) and choose a point attaining it. Some integral linear combination \(u=\sum a_j f_j(P_i)\) with ground constant coefficients satisfies \(w(u-\sigma u)\le b\) for *every* \(\sigma\ne1\). For each \(\sigma\), cancellation of all terms of its smallest value excludes a proper linear subspace of residue coefficients. There are fewer subspaces than residue field elements. This argument also works when the valuation has a larger residue field. Every conjugate of \(u\) is integral on the chosen stable affine. On any retained product field containing this point write
\[
 P(T)=\prod_{\sigma\in G}(T-\sigma u),\qquad
 R_z(T)=\sum_{\sigma\in G}(\sigma z)\prod_{\tau\ne\sigma}(T-\tau u).
\]
Take \(z\) to be any integral function with integral conjugates. Both polynomials have integral coefficients at the valuation in the ground product function field. They satisfy \(P(u)=0,\ R_z(u)=zP'(u)\) and \(w(P'(u))\le(q-1)b\). Integral coefficient differentials belong to the *ground* log span because \(da=a\,d\log a\). Differentiate the first identity to see that \(P'(u)du\) belongs to that span after extending valuation-ring scalars. Differentiate the second to get
\[
 P'(u)dz=(d_{\rm coeff} R_z)(u)-z(d_{\rm coeff} P')(u)
                            +(R_z'(u)-zP''(u))du .
\]
It follows that \(P'(u)^2 dz\) belongs to the extended ground log span. At each retained point some \(r\) differentials of its stable affine algebra generators form a basis at the centre by smoothness. Their conjugates are integral. On \(n\) retained points, expanding the exterior product now gives a rational ground determinant of cost at most \(ns+2rn(q-1)b\). This estimate uses differences against the identity conjugate only. It applies even when the prolonged valuation has several conjugates.

**Completion.** Set \(n=q\). Reserve the anchor, and apply pooled coefficient elimination to the \(L\)-witnesses on the other \(d-1\) points. It retains at most \(q-1\) additional points. Pad to \(n\). Every complementary point keeps its *individual* bound \(s-b_i/N\), since all its relative logarithms are integral combinations of ground relative logarithms by the coefficient-elimination identity. Their Jacobian has block-triangular determinant with the retained block first. Therefore for \(b<\epsilon\) the excess is at most
\[
                   \bigl(2rn(q-1)-(d-n)/N\bigr)b .
\]
For \(b=\epsilon\) cover the \(n\) retained points separately over \(K\) with a finite single-copy excess bound \(B_0\). On a proper flat ground model a fixed scalar multiple of the volume belongs to the coherent image of its top Kähler sheaf, providing such a bound. The total excess is \(\le nB_0-(d-n)\epsilon/N\). The product of \(d\) generic points on the good special fibre gives the lower bound \(ds\) by restriction. Together these prove the theorem, for instance whenever
\[
 d\ \ge\ n+\left\lceil N\max\{2rn(q-1),\,nB_0/\epsilon\}\right\rceil .
\]
[Pooled multilinear identity and triangular determinant](astra_w17_eventual_zero_cofactor_and_adelic.md#L139-L151)

For Bolza take \(q=8,\ r=2,\ \epsilon=1/8,\ B_0=3/8\). Its two elliptic components are individually fixed as vertices by inertia. Indeed, over the unramified field the two centres have distinct leading coefficients against \(i-1\), and moving \(i\) changes each centre by value at least one. Thus an inertia element acts on the good special Jacobian by two pointed elliptic automorphisms. It acts nontrivially on at least one factor. On a supersingular elliptic in characteristic two a nonidentity automorphism of 2-power order has order two or four. To see this, the prime-to-two Tate module has rank two and determinant one, and an endomorphism of an elliptic curve satisfies an integral quadratic characteristic polynomial. An order-eight root has degree four. For order two \(\deg(1-\sigma)=4\), and for order four the degree is 2 by the trace-zero characteristic polynomial. At a geometric fixed point the kernel ideal in that elliptic DVR contains the fourth power of a parameter. Choose \(z\) from the nontrivial factor in the fixed-locus argument. Thus \(N=4\) works, giving the independent, coarser bound \(d\ge904\). A finite unramified enlargement also defines the elliptic factors and any parameters used here. A component group of a Néron model of an abelian variety is commutative, being a quotient of a commutative group. The nonabelian group which can act on components or on their differential fields is the Galois inertia group.

**A uniform bound would have to be at least six in each dimension.** Over \(\mathbb Q_2\) let \(E:y^2=x^3-x\) and let \(B\) be any power of the good elliptic curve \(Y^2+Y=X^3\), using its integral invariant volume. For \(A=E\times B\), separate witnesses give \(\alpha(A^d)\le\alpha(E^d)\). Conversely append generic points of the smooth geometrically integral good fibre of \(B^d\) to the pinned lower divisor on \(E^5\), or to the stable lower divisor for \(d\ge6\). Separating residue parameters followed by an étale chart give the original full determinant block and a unit complementary volume, exactly as in the neutral-component proof. Hence the fifth-power defect is \(41/16-5/2=1/16\), and all powers from six have zero defect. This supplies the lower bound six in arbitrary abelian dimension. [Pinned fifth-power divisor](astra_w17_eventual_zero_cofactor_and_adelic.md#L87-L99)

## 4. Two wild elliptic components with different residual floors

Let \(K=\mathbb Q_3(i)\), \(i^2=-1\), an unramified quadratic field. For \(\lambda=i\) or \(1\) put
\[
 F_c(u)=u^3+81u+243c,\qquad
 C_\lambda:\ y^2=F_1(x)F_{\lambda^3}(x-1),\qquad \eta=dx/(2y).
\]
The sextics have nonzero discriminants, so both completions have genus two. The roots of the first and second cubics occupy the separate residue discs \(x=0,1\). In either disc write \(u=x\) or \(x-1\) respectively. The other factor is a unit with square residue in \(K\). Over the henselization it has a unit square root. A root \(r_j\) of the disc's cubic has value \(5/3\). In \(u=r_j+9X,\ y=27Y\), the reduction is a nonzero square constant times \(X^3+X\), smooth elliptic after completion. Both charts survive in any stable model. The genus formula exhausts the genus, and stability leaves two elliptics joined at a separating node. Their normalized orders for \(\eta\) are both \(-1\), since \(\eta=3^{-1}dX/(2Y)\). The wildness of both tails over \(K\) follows because a reduced component giving either of these valuations over a semistable field requires \(5/3\) in its constant value group. Ramification divisible by three is necessary.

At a point in either open disc let \(k=w(y)>0,\ a=w(u)>0\). The functions \(u,F_c(u)\) have raw costs \(k-a,\ w(F_c')-k\), as the factor from the other cubic is a unit. If \(a<5/3\) then \(k=3a/2\). If \(a>5/3\) then \(k=5/2\). In these two cases \(u\) costs at most \(5/6\). At \(a=5/3\) the cost is at most \(\min(k-5/3,4-k)\le7/6\). Outside the discs, a unit abscissa with both cubics units has cost zero, and at \(w(x)<0\) the cost of \(x\) is \(2w(x)<0\). At Gauss \(w(Y)=17/6\) for \(Y^2=F_c(u)\), the initial cubic of \(u\) is \(U^3=-\bar c P^5\), \(P=\operatorname{in}(3)\). This is irreducible in the rational graded fraction field by its \(P\)-order. The derivation \(Du=2Y,\ DY=F_c'(u)\) gains \(7/6\) on both generators, hence on every function by Gauss, the orthogonal basis and the quotient rule. The unit square root of the other factor exists in the rank-one completion. Bounded derivations extend there, and changing the differential by this unit preserves the bound. Thus **both one-copy thresholds are \(7/6\)**.

For \(\lambda=i\), choosing either root \(r_1\) gives
\[
 F_{\lambda^3}(\lambda r_1)=81(\lambda-\lambda^3)r_1,\quad
 w(r_2-\lambda r_1)=17/9 .
\]
Indeed the constant in the translated cubic has value \(17/3\). The quadratic coefficient has value \(8/3\) and the linear coefficient has value 4, so the single Newton slope gives \(17/9\). The inverse comparison uses \(\lambda^{-1}\) with the same orders. In each tube put \(\tau=\max(1-k/3,0)\). The expansion at its root shows \(w(u-r_j)\ge2-2\tau\), with equality for \(k<3\), because below radius two the cubic term uniquely leads, and at or above two all terms have value at least six. Each first anchor costs at most \(1+3\tau\) by the preceding scalar cover. A point with \(k\ge3\) uses \(F_c\) at cost \(\le1\).

Choose an anchor of least \(\tau\) in each occupied tube and start with the smaller of the two, of depth \(\tau_*\). Subsequent points in the same tube, for \(k<3\), can use the difference from their own anchor, of relative cost \(\le k/3=1-\tau\). In the second tube compare its anchor abscissa with \(\lambda\) times the first (or with \(\lambda^{-1}\) in the reverse order). Its difference, for \(k<3\), costs at most \(\max(k/3,k-17/9)\). At \(a=5/3\) one can also use \(F_c\) at cost \(4-k\). If \(a\ne5/3\), the scalar bound \(5/6\) suffices. The maximum of \(\min(4-k,\max(k/3,k-17/9))\) on \(5/2\le k\le3\) is \(19/18\), at \(k=53/18\). For \(k<5/2\) the difference already costs less than one. Outside points have cost at most zero and save at least \(\tau_*\le1\). The triangular determinant for two occupied tubes has excess at most \(1/18+(3-(d-2))\tau_*\). With one occupied tube it has excess at most \((3-(d-1))\tau_*\). Thus \(\alpha(C_i^d)\le d+1/18\) for \(d\ge5\).

For the matching divisor pass to \(M=K(r_1)\), totally ramified of degree three. In the second tube take \(Y^2=F_{\lambda^3}(u)\) with Gauss \(w(Y)=53/18\). The initial cube of \(u-\lambda r_1\) equals the initial of \(-81(\lambda-\lambda^3)r_1\), of **integer order 17** in \(M\). The independent Gauss symbol leaves it a noncube in the graded fraction field. The two nonconstant lower coefficients have strictly higher weighted value, as does \(Y^2\). The orthogonal cubic basis now gives derivative gain
\[
                  \min(53/18-17/9,\ 4-53/18)=19/18
\]
on every function. Transfer by the same unit square root and append \(d-1\) generic points of the first elliptic chart, reduced and smooth over \(M\) and carrying \(3\eta\). These points each contribute 1. Restrict to \(K\). This proves \(\alpha(C_i^d)=d+1/18\) for \(d\ge5\).

For \(\lambda=1\) the two cubics have exactly the same root in their respective local abscissas. A *single* deepest anchor works across both tubes. Every other tube point costs at most \(1-\tau\) (or 1 when \(\tau=0\)). The excess is at most \((4-d)\tau_*\). The stable divisor gives equality \(d\) for \(d\ge4\). Thus the same two geometric elliptics, both with order \(-1\), and even the same two isolated single-disc maxima \(1/6\) above stability, give floors **zero and \(1/18\)**. Neither the maximum \(1/6\) nor the sum \(1/3\) of those raw componentwise excesses recovers either floor. The relative distance of the two wild centres changes the answer. Even the identical geometric stable model with the identical differential cannot determine a fixed-ground-field floor without descent information. The positive example has floor zero after base change to its split semistable field. This leaves room for formulas using a full arithmetic model and ramification data.

## 5. The dyadic Fermat quartic

The smooth plane quartic \(F_4:x^4+y^4=1\) has genus three. Its canonical forms are \(\eta=dx/y^3,\ x\eta,\ y\eta\), with the normalization in the question.

**One-copy calculation over the original field.** Scale homogeneous coordinates by one of largest absolute value. On that affine chart choose integral \(z,t\) with \(t\) a unit, possible because at least two homogeneous coordinates have minimal valuation by the equation. The equation has the form \(\pm z^4\pm t^4=\pm1\). Each requested differential is a signed \(m\,dz/t^3\) with \(m\in\{1,z,t\}\), an integral factor. Write \(Dz=t^3,\ Dt=\pm z^3\) in the basic frame. For \(h=z+t-1\) the integral quartic equation and binomial coefficients give \(w(h)\ge1/4\). Modulo terms of value at least \(1/4\),
\[
                 Dh\equiv 1+z+z^2 .
\]
Indeed substitute \(t=1-z+h\) in \(t^3\pm z^3\) and reduce integer coefficients modulo two. If \(w(Dh)\le1/8\), then \(h\) costs at most \(-1/8\). Otherwise \(z^2+z+1\) has value greater than \(1/8\) and its derivative \((2z+1)t^3\) is a unit. Division by the integral factor \(m\) can only improve the bound.

For the lower bound work over an unramified extension containing a primitive cube root \(\zeta\). Take \(x-\zeta\) Gauss of value \(1/8\), and \(h=x+y-1\). In its monic quartic the constant \(2x(x-1)(x^2-x+2)\) has value one and the interior terms have higher weight at \(w(h)=1/4\). The initial fourth power is a nonzero residue constant times \(P=\operatorname{in}(2)\). Over the rational graded fraction field with the free Gauss symbol, the order at \(P=0\) proves irreducibility. Thus \(1,h,h^2,h^3\) form an orthogonal basis. Here \(w(Dh)=1/8\), since the residue polynomial has a simple root at \(\bar\zeta\) and the error is of value at least \(1/4\). The gains on \(x-\zeta,h\) are both \(-1/8\). The polynomial and quotient rules bound all logarithms. At this divisor both \(x\) and \(y\) are units. Restriction gives \(\alpha_1=-1/8\) for all three forms.

**Three positive-genus components and their differential orders.** Treat each would-be small homogeneous coordinate in turn. On the associated patch the equation is \(z^4=1+b t^4\) with \(b=-1,-1,+1\) for \((z,t)=(x,y),(y,x),(1/y,x/y)\), respectively. Set \(u=z^2\). The elliptic quotient \(u^2=1+bt^4\) has Weierstrass functions
\[
 X=2(u+1)/t^2,\quad Y=2X/t,\quad Y^2=X^3-4bX,\quad
 dX/Y=-dt/u,\quad u=(X^2+4b)/(X^2-4b).
\]
Here \(dt/u\) has stable slope zero. To see this directly choose a nonzero flex abscissa \(r\) with \(3r^4-24br^2-16b^2=0\), an ordinate \(B^2=r^3-4br\), and tangent \(m=(3r^2-4b)/(2B)\). Then \(v(r)=1,\ v(r^2-4b)=3,\ v(B)=2,\ m^2=3r\). In \(X=r+4T,\ Y=B+4mT+8S\) one obtains
\[
                   S^2+(B/4+mT)S=T^3 .
\]
This is good supersingular reduction and \(dX/Y\) is its invariant generator by the identity \(dX/Y=dT/(B/4+mT+2S)\). On its generic component \(u_*=u(r)=1\pm\sqrt3\) has value \(1/2\). Indeed \(v(\sqrt3-1)=v(\sqrt3+1)=1/2\), by their product and their difference. Pick \(z_*^2=u_*\), so \(v(z_*)=1/4\) and \(z_*^4-2z_*^2-2=0\).

At the Gauss component of this good curve one has the identity
\[
 u-u_*=(1-u_*)\,\frac{8rT+16T^2}{r^2-4b+8rT+16T^2}.
\]
Consequently the residue of \((u-u_*)/2\) is \(aT+b'T^2\) with \(a,b'\ne0\). Adjoin \(Z=(z-z_*)/\sqrt2\). Its monic quadratic reduces to \(Z^2=aT+b'T^2\), since \(2z_*/\sqrt2\) has positive value. The right side is a nonsquare as \(T\) is separating on the good elliptic. The residue extension is the full degree-two inverse Frobenius field over algebraically closed constants, of genus one. Here \(Z\) is separating because \(Z=\sqrt a\sqrt T+\sqrt{b'}T\) there, and \(\sqrt T\) is separating. After extending constants as above the generic valuation gives a reduced smooth component. The irreducible residual quadratic exhausts the generic degree, so the localized monic algebra over the generic DVR is a DVR with uniformizer from the constants. Its residue field is separably generated over the perfect residue constants, giving generic smoothness. Thus \(dZ\) is a local relative generator. Here \(\,v(z)=1/4,\ v(t)=0\) and \(dz=\sqrt2\,dZ\). The two plane canonical forms whose linear factors are units have order \(1/2\), while the one with linear factor \(z\) has order \(3/4\). These are normalized valuations in ground units.

The three valuations have distinct projective residue points, given by the three choices of small coordinate. All three elliptic valuations remain on the geometric stable model. They exhaust genus three. Every remaining component is rational and the dual graph is a tree. The least normalized vertical order of a holomorphic form is attained on some elliptic component here. Indeed normalize by the least order on all components. The resulting nonzero special dualizing differential has zero residues at every separating node, by the residue theorem on either subtree. Its restrictions are holomorphic, hence vanish on all rational components. This proves **\(s=-1/2\)** for each of the given differentials.

**Original-field vanishing for \(\eta=dx/y^3\).** The transposition of \(x,y\) gives an elliptic quotient
\[
 U=x+y,\quad V=2(xy-U^2),\quad V^2=2(1+U^4),\qquad
 W=2\,dU/V=(x-y)\eta .
\]
It has a rational point \((U,V)=(1,-2)\), so is elliptic over \(\mathbb Q_2\). Over the field of \(\sqrt2\), its form is \(\sqrt2\) times the preceding elliptic generator \(dU/(V/\sqrt2)\). Hence its stable slope is \(-1/2\). The six-factor elliptic theorem applies to this invariant form by scalar covariance and to its pullbacks by dominance. [Elliptic moving frame](astra_w17_eventual_zero_cofactor_and_adelic.md#L87-L132)

Write \(e=w(x-y)\). Each point with \(e\le0\) can use the elliptic block with extra cost \(e\) in the requested frame. If \(e>0\), \(x,y\) cannot both be integral, as equal residues would give \(\bar x^4+\bar y^4=0\). Thus \(z=1/y\) has positive value, \(t=x/y\) is a unit, and \(w(t-1)=w(z)+e\). Since \(z^4=1+t^4\), expansion at \(t=1\) forces \(w(z)=1/4\). Indeed if \(w(z)<1/4\), all terms of \(2+4(t-1)+6(t-1)^2+4(t-1)^3+(t-1)^4\) have value strictly greater than \(4w(z)\). If \(w(z)>1/4\), the constant 2 leads. In this chart \(\eta=z\,dz/t^3\) up to sign. The base function \(z\) costs exactly \(s=-1/2\).

Over the degree-four Eisenstein field of \(z_*^4-2z_*^2-2=0\), the better witness \(z-z_*\) costs at most \(s-\min(e,1/8)\). Indeed \(w(z^4-z_*^4)\ge\min(1+4e,3/2)\) by the same expansion and \(v(z_*^4-2)=3/2\). If \(w(z-z_*)<3/8\), the fourth power of the difference uniquely leads in expanding \(z^4-z_*^4\). This gives \(w(z-z_*)\ge1/4+\min(e,1/8)\), also when the difference already has value at least \(3/8\). Put \(n=\#\{e\le0\}\). If \(n\ge6\), use the elliptic block on those \(n\) and the scalar \(z\) elsewhere. If \(n<6\), put \(k=6-n\) and sort the positive \(e\)'s in increasing order. Assume \(d\ge23\).

* If \(e_{(k)}\le1/8\), pad the elliptic block with the first \(k\), paying at most \(k e_{(k)}\). Pool the remaining \(z-z_*\) witnesses, using \(z\) on at most three retained points. At least \(d-9\ge k\) other points each save \(e_{(k)}\).
* If \(e_{(k)}>1/8\), use the one-copy bound on all \(n\le5\) original elliptic candidates, paying at most \(5(3/8)\). Use \(z\) or the pooled improved witnesses on the positive points. At least \(d-8\ge15\) unretained points save \(1/8\) each.

The retained functions and elliptic block can be placed first, giving a triangular determinant. The generic stable divisor gives equality. Thus \(\alpha_{\mathbb Q_2}(F_4^d,\eta^{\boxtimes d})=-d/2\) for \(d\ge23\).

The swap \(x\leftrightarrow y\) makes the other two sequences equal over \(\mathbb Q_2\). Over \(\mathbb Q_2(\zeta_8)\), rescaling one projective coordinate by a unit makes the three quartic coefficients identical, so permutations carry all three canonical coordinate forms into one another up to units. Consequently all three have floor zero over that extension. For example, the transposition proof works there with the same bound. Descend the constant tower first from \(\zeta_8\) to \(i=\zeta_8^2\), then to the ground field. In each quadratic step use the single-extra-row proof of §2 with \(u=\zeta_8-1\) or \(i-1\), respectively. Their differences from their conjugates have value one, their own values are \(1/4,1/2\), and noninvariant prolongations cost zero. The total dimension-independent penalty is therefore at most \(3/4+1/2=5/4\). This proves \(0\le c_\infty\le5/4\) for the other two ground-field forms. The argument for exact ground-field vanishing above uses the ground-field transposition with the specified differential.

**A strictly positive floor for the two coordinate multiples.** We construct an extension \(M\) which has a neutral component for \(x\eta\) and a second divisor whose cost strictly exceeds \(-1/2\). The numerical size of the gap below is existential. The same construction applies to \(y\eta\) by the rational swap.

Start over a finite unramified extension of \(\mathbb Q_2\) containing \(\sqrt{-3}\), and put \(I=K(i)\), \(w(2)=1\). Choose \(h^2=3\) in \(I\). Put \(D=1+2/h\), take \(R^2=-D,\ T_0^2=-R/h\), and put \(J=I(T_0)\). Then \(T_0^4=-D/3\) and \(J/I\) is cyclic quartic. Indeed \(-1/3\) is a square, and \(D-i^2=2(1+1/h)\) has value \(3/2\). An \(I\)-square this close to \(i^2\) would require a difference from \(i\) of value \(3/4\), absent from \(\frac12\mathbb Z\). The unique quadratic class of \(J/I\) is \(D\). It differs from \(i\), since \(D/i\) differs from 1 by value \(1/2\), whereas a square unit with residue 1 differs from 1 by value at least 1. These assertions persist under every unramified extension.

Take \(M=J(\sqrt{1+h})\) and \(L=M(\xi)\) with \(\xi^2=i\). The class of \(1+h\) has odd integer order in \(I\). Thus the maximal multiquadratic subfield of \(M/I\) has classes generated by \(D,1+h\), with the class of \(i\) outside their span. Consequently \(L/M\) is still quadratic even over the maximal unramified ground extension, hence is wildly ramified. In the \(b=-1\) elliptic quotient above, \(r=2R,\ B=4T_0\) are flex coordinates, so this elliptic has good reduction over \(M\). The transposition elliptic also has good reduction there. Indeed after scaling \(V\) by \(\sqrt2\) its quartic is the \(b=+1\) quotient. The quadratic twist on the Jacobian is by 2 since the sign of the quartic ordinate acts by \([-1]\) on its Picard variety. The twist of \(Y^2=X^3-4X\) has coefficient \(-16\) and is isomorphic over \(I\) to \(Y^2=X^3+4X\) because \((1+i)^4=-4\).

At the generic good point of the transposition quotient the degree-two covering splits henselianly into the \(x\)-small and \(y\)-small branches. On the good \(x\)-small component constructed above, \(x+y\) is a unit, \(xy\) has positive value, and the image is the generic good elliptic component. For the last assertion, the normalized pullback of \(W\) has nonzero reduction there. If the map to the proper good model were constant on that component, its integral invariant differential would pull back to zero on the residue field. Properness extends the map at its generic DVR. Now \(x,y\) solve \(Z^2-UZ+xy=0\) with distinct residual roots \(0,\bar U\), giving the splitting already over the henselian generic DVR on the good model over \(M\). Thus the \(y\)-small branch is a geometrically integral reduced smooth generic component over \(M\). Both \(x\) and \(x-y\) are units there, so it is neutral for \(x\eta\).

Consider instead the component with \(z=1/y\) small. For its \(b=+1\) elliptic quotient we can use flex \(r_+=i r,\ B_+=\xi^3 B,\ m_+=\xi m\), where the unadorned quantities are for \(b=-1\). The nontrivial \(\sigma\) of \(L/M\) fixes the good coordinate \(T=(X-r_+)/4\), and sends \(S\) to \(S+B_+/4+m_+T\). The constant \(z_*=\sqrt{1+h}\) belongs to \(M\) (take the displayed positive branch of the flex). One can normalize \(z-z_*\) by \(i-1\) in place of \(\sqrt2\) because their squares differ by a unit. As above the geometric special field is the inverse Frobenius of the good elliptic field. In coordinates \(U_0=\sqrt{\bar T},V_0=\sqrt{\bar S}\) it has equation \(V_0^2+A V_0=U_0^3\) with \(A\ne0\). This notation is in the residue field. The action fixes \(U_0\), sends \(V_0\) to \(V_0+A\), and has quotient field \(k(U_0)\). The elliptic point \(Q\) at infinity is fixed and \(U_0\) has a double pole there. The normalized form \(c\,x\eta\), \(c=(i-1)^{-1}\), reduces to a nonzero constant times \(dU_0\), from the formula for the separating residue \(Z\). This is a nowhere-vanishing elliptic differential.

At the generic vertical DVR upstairs, the residue extension over the restricted valuation has degree two, as \(\sigma\) acts nontrivially and the field extension has degree two. Both valued function fields have the same value group. For any downstairs \(f\ne0\), remove its vertical value using a scalar in \(L\). Its leading residue then lies in \(k(U_0)\) because the ratio of any scalar and its conjugate has residue 1 in a totally wildly ramified quadratic extension (on each graded constant line the order-two character is trivial in characteristic two). At the vertical DVR the ratio \(d\log f/(c\,x\eta)\) is integral, and its residue is the log derivative of this leading residue divided by the reduced volume. For any rational \(\phi(U_0)\), the logarithmic derivative \(\phi'/\phi\) is \(O(1/U_0)\) at infinity, by its Laurent expansion. Thus any nonzero such ratio with vertical value zero has positive order at \(Q\), at least two upstairs. A ratio with zero differential needs no lower test.

Here is why this rank-two calculation gives a **strict rational gap** at one fixed rank-one divisor. Realize the restricted component and the image of \(Q\) as a flag on a regular surface by resolution of arithmetic surfaces and embedded resolution of the component. After a finite unramified extension its closed point is rational. Choose regular parameters \(a,b\) there, \(a\) cutting out the component and \(\bar b\) a parameter on it. The monomial divisors \(w_N(a)=N,w_N(b)=1\) exist by successive point blowups. For each *fixed* rational function positive in the lexicographic flag valuation, \(w_N\) is positive for all sufficiently large \(N\), as one sees by factoring out the vertical powers and taking the first nonzero terms on the component in numerator and denominator. Apply this to the two nonzero ratios for \(f=a,b\). They have strictly positive \(w_N\) simultaneously. At this divisor every \(d\log f\) has cost at least the smaller log cost on \(a,b\). For clarity, expand elements of the two-dimensional regular local ring modulo successive maximal-ideal powers in monomials in \(a,b\), with coefficients lifted from unramified ground constants. The two initial symbols are algebraically independent over the residue constants for the weighted monomial filtration (the final exceptional divisor has free residue ratio \(a/b^N\)). The product rule therefore propagates the two bounds to the expansion. A fixed denominator clears the derivation on this essentially finite type local ring, so the derivative of the remainder in \(\mathfrak m^j\) has \(w_N\) tending to infinity with \(j\). Fractions follow by the quotient rule. This argument also proves that any zero derivative among the two parameters imposes no constraint. Normalizing by the finite positive integer \(w_N(2)\) gives \(\alpha_M(F_4,x\eta)>-1/2\).

Appending arbitrary independent points of the neutral \(y\)-small component preserves this strict gap, and restricting to \(\mathbb Q_2\) preserves the lower bound. In particular
\[
  \boxed{\quad 0<c_\infty(F_4,x\eta)=c_\infty(F_4,y\eta)\le5/4 .\quad}
\]
This proves persistence on the original field even though the unmultiplied form has finite exact vanishing. It does not assign a numerical value to the positive floor.

## List B — High-impact load-bearing claims

1. **Proved.** Every potentially good abelian variety with invariant volume has eventual zero total defect. The specified ternary and dyadic Jacobians both satisfy this theorem although the stated curve differentials have positive floors.
2. **Proved.** The ternary Jacobian sequence is \(\max(d,7/6+(d-1)17/18)\). The Bolza stable Néron slope is \(3/2\), its first-power defect is in \([1/4,3/8]\), and \(d=4\) suffices for zero.
3. **Proved.** All curve floors exist and are bounded. A neutral ground component ensures a finite plateau. Two explicit genus-two curves with the same two normalized elliptic component orders have floors \(1/18\) and zero. Neither the maximum nor the sum of their two isolated single-tail excesses predicts them.
4. **Proved.** All three Fermat one-copy thresholds and slopes are \(-1/8,-1/2\). The first form reaches the slope on every power from 23 over the ground field. The other two have a strictly positive ground-field floor. All three reach the slope after adjoining \(\zeta_8\).

## List A — Technical uncertainties and open questions

1. The exact one-copy Bolza Jacobian threshold and its least stabilization power remain open here. The upper and lower endpoints of the interval come from different arguments. The theorem gives no values for the intervening powers beyond the stated inequalities.
2. For the two Fermat forms with a coordinate multiplier the exact equal ground-field floors and their possible finite attainment remain open here.
3. In general genus, the geometric-component-only formula is refuted. A formula including arithmetic descent data, universal finite attainment without a neutral-component hypothesis, and possible additive stacking in other configurations remain open. The bound rules out unbounded growth and allows a decreasing sequence approaching its floor.
4. Neither an extension of the constant six to all abelian varieties nor a counterexample to that constant is obtained. Six is a necessary lower bound in every abelian dimension. The proof with smooth good reduction after extension leaves semiabelian degeneration with a toric part open in general. The global height and period-domain statements retain their independent quantifiers.

## Exact verification

The companion verifier compares all TAR members to the named Git tree using Git blob hashes and checks the archive declaration line bindings. It checks symbolic quotient and flex identities, orbit interpolation, discriminants, Newton faces, rational piecewise-linear maxima, the two centre choices, Fermat inertia, the paired Bolza budget and the deliberately incorrect inputs. The valuation extensions, reductions, and uniform-in-dimension estimates are proved in the text. Run the [verifier](../checks/astra_w17_residual_floor_and_jacobian_stabilization_check.py) with the offline SymPy environment and the optional self-test switch.

The normal run completed its certificates in 124.228 ms (0.30 s wall). The self-test completed in 162.091 ms (0.35 s wall) and rejected all eleven mutations. Both exited zero.
