# Rank four under Vojta, curves on the Fermat septic and the two BMY cusps

**Rank four holds under the explicit Vojta conjecture with a computable threshold and the printed normal-height bound \(6400(1+h_{\rm list})\).** A surface with two-dimensional Gauss image supplies a determinant of its second fundamental form. A surface with one-dimensional Gauss image requires a second Vojta inequality on that image. Planes and curves admit short normals by intersections of spans of the input rows. The first rank outside this proof is five.

**At seven, Vojta reduces the entire four-nonzero question to a finite geometric decision independent of the number-field degree.** Its bad cases are precisely rational plane normalizations with zero or two active branch points, and elliptic normalizations with none. Passing all tests would preserve the printed coefficient of the inverse-coefficient height and the printed prime-support allowance. The finite classification has not been carried out. No off-lines low-genus septic curve is exhibited.

**Assuming literal BMY, a uniform joint saving \(H/9-o(H)\) on all \(\log R<H\) inputs is impossible.** Such a saving would imply every \(1+\eta\) abc slope. Those slopes force the actual saving to be \(o(H)\) along \(1+(2^{6m}-1)=2^{6m}\), all of which satisfy \(\log R<H\). More generally the uniform saving coefficient is at most \(109/1296<1/9\). This determines the fate of the proposed uniform estimate. The best established all-input slope here is still \(35/33+\eta\).

The archive pin is `6e6f82cbf2965a122cbc35a09691547267178290`. Its statement tree is `8c3d5478ea29beb686fda26c93088e09b2f1e045`. The named Part 2 report first exists in its immediate child `1adc55ffbd564385472b17bc876ea874e217d9b4`, blob `22d62fc3df4c0f8b6c657a67b0ff96d7be4c8f0f`, with the same statement tree. The joint-cusp report at the requested pin has blob `9bfa08e70113f87c228e9e5aca9c41bdd6b423f4`. The authenticated TAR has 41 regular members, 346,624 bytes and SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. All geometric deductions below are paper proofs. *TAR* *(private archive)* · [Part 2](../wave-17/astra_w17_41file_deep_reduction_web_part2.md) · [Joint cusps](../wave-17/astra_w17_nonabelian_parshin_bmy_and_all_abelian_stabilization.md#L105-L115) · [Exact verifier](../checks/astra_w18_rank4_vojta_subspace_septic_and_bmy_joint_cusp_check.py)

## 1. The wonderful model in every rank

Use \(r\) for the number of coordinates, \(d=[F:\mathbb Q]\), \(\delta=1/(n+1)\) and \(H\) for the projective hyperplane class in this section. Remove zero rows and group proportional rows for the geometry. Keep the original affine sizes in \(h_{\rm list}\). At a selected place the \(r\) original forms are independent. An evaluation equal to zero supplies its own short normal. For the other points write \(m_S\) for a sum of normalized local Weil functions and \(h\) for absolute projective log height. The approximation premise implies selected proximity at least \((r+\delta)h(x)-O_R(1+h_{\rm list})\). Indeed normalize each row by its local sup norm. The total of the negative log norms introduced for one row is at most \(d\) times its affine height by the product formula on any nonzero coefficient. At infinity a normalized proximity is bounded below by \(-\log r\) in the corresponding local units. [Target definitions and quantifiers](../../statements_only/statements_only/EffectiveSubspace.lean#L20-L68)

Over the parameter field blow up the nonempty dense flats of codimension at least two in increasing dimension, using strict transforms as centres. One may equally take all intersection flats, the maximal building set. For the maximal model the boundary strata correspond to chains, with one transverse parameter for each flat in a chain. For the dense building set they correspond to nested sets. This is the projective wonderful-model theorem. The reduced total boundary \(D\) is strict normal crossings. The scheme-theoretic total pullback generally has multiplicities. Write \(m_W\) for the number of *distinct* hyperplanes through \(W\) and \(c_W\) for its codimension in the original projective space. At the generic point of \(W\) the earlier blowups are isomorphisms. The exceptional valuation therefore gives multiplicity one on each containing linear form and canonical discrepancy \(c_W-1\). For \(\mathcal A_0=\sum H_i\) this gives

$$
\begin{aligned}
K_Y&=\pi^*K+\sum_W(c_W-1)E_W,\qquad
\pi^*\mathcal A_0=\sum_i\widetilde H_i+\sum_Wm_WE_W,\\
K_Y+\sum_i\widetilde H_i&=\pi^*(K+\mathcal A_0)+\sum_W(c_W-1-m_W)E_W,\\
K_Y+D&=\pi^*(K+\mathcal A_0)+\sum_W(c_W-m_W)E_W .
\end{aligned}
$$

Here canonical divisors use compatible rational forms. In a single selected basis \(I\) the rows containing \(W\) belong to the \(c_W\)-dimensional annihilator of \(W\). Consequently

$$
D+\sum_W(c_W-1)E_W-\pi^*\sum_{i\in I}H_i\ \ge 0 .
$$

This effective-divisor comparison holds at every place for its own \(I\). Bounded-degree Vojta gives \(m_S(D)+h_{K_Y}\le\epsilon h_A+\mathrm{err}\) away from a computable proper exception, since the outside truncated count is at most the outside full sum. Using \(m_S(E_W)\le h(E_W)+O(1)\) cancels every canonical correction and gives \(M_{\rm sel}\le(r+\epsilon)h(x)+\mathrm{err}'\), with a base height added in families as below. In rank four the checker has a line of multiplicity three and a point of multiplicity six. The local bounds are two and three respectively. [Wonderful models, De Concini–Procesi](https://doi.org/10.1007/BF01589496) · [Vojta inequality](../../statements_only/statements_only/VojtaConjecture.lean#L322-L345)

## 2. Descent on rank-four surfaces

Work first on a geometric generic fibre in characteristic zero. Resolve an integral nonlinear surface \(X\subset\mathbb P^3\), resolve any rational maps used below, and take a log resolution \(Y\) of the row divisors. Let \(L\) denote the pullback of \(\mathcal O_X(1)\), \(s=(s_0,\ldots,s_3)\) its four coordinate sections and \(D\) a reduced SNC boundary containing all row zeros. Extra divisors in \(D\) are allowed. All inequalities are first obtained on a dense open. Curves discarded in the process are treated in §3.

**The differential tensor.** In local smooth coordinates \(u_1,u_2\) and a trivialization of \(L\), put

$$
B_{ij}=\det(s,\partial_1s,\partial_2s,\partial_i\partial_js).
$$

The four displayed vectors are rows. A change of frame of the four sections scales this tensor by the determinant of the frame change. A change of local generator gives a fourth power, since all derivative terms involving an earlier row disappear. A change of tangent frame by \(J\) gives \((\det J)J^{\mathsf T}BJ\) in the column convention. Thus \(B\) is regular with values in \(4L\otimes K_Y\otimes\operatorname{Sym}^2\Omega_Y^1\), using additive notation for line-bundle powers. The same determinant computed in a log tangent frame gives its image in the log bundles. At a boundary prime \(z=0\), \(z\partial_z,\partial_t\) preserve every ideal \((z^a)\). For an input frame \(I\), every log entry is divisible by \(z^{a(I)}\), where \(a(I)=\sum_{i\in I}\operatorname{ord}_E(L_i)\). This follows column by column, and frame covariance makes it a bound for the same tensor for every \(I\).

**Gauss image of dimension two.** Here \(\det B\ne0\). On a graph \(s=(1,u,v,f)\), \(B\) is the Hessian of \(f\), and its rank equals the rank of the derivative of the tangent-plane map. In characteristic zero this rank equals the dimension of its image. The determinant has effective zero divisor \(U\) of class \(8L+4K_Y\). The log determinant gains exactly the factor \(z^4\) in passing from an ordinary to a log frame at a boundary prime. Hence \(U+4D\ge2\sum_{i\in I}(L_i)_0\) for every frame. Away from the support of \(U+D\),

$$
M_{\rm sel}\le\tfrac12 h_U+2m_S(D)+O(1)
       =4h_L+2\{h_{K_Y}+m_S(D)\}+O(1).
$$

Vojta on \(Y\) absorbs the brace into arbitrarily small slope slack plus the field, base and place costs. The quadric graph \(f=u^2+uv+v^2\) gives \(\det B=3\).

**Gauss image of dimension one.** Let \(f:Y\to C\) be the resolved Gauss map to the smooth projective normalization of its image (a Stein factor is also permissible). On a dense smooth open the radical of the rank-one form \(B\) is \(\ker df\), as is seen in the same graph coordinates by differentiating the tangent plane. Thus its quadratic factor lies in the square of the pullback of the cotangent line of \(C\). Choose a reduced divisor \(T_C\) on \(C\) containing the critical values of \(f\), and include the reduced inverse image in \(D\). One can first resolve the row divisors and the graph, add the finitely many bad fibres, then resolve the resulting pair. New centres on the surface are points. Their images can also be included in \(T_C\), choosing values of tangencies, singularities and vertical components of the horizontal boundary so that the other fibres are transverse. In particular all multiple fibres have been marked.

The log tensor factors into the square of a pulled-back local frame of \(K_C+T_C\) times a section with divisor \(V\) of class

$$
4L+K_Y+D+2f^*(K_C+T_C).
$$

Here are both divisorial checks needed for its use. At a horizontal boundary prime a base differential is primitive in log cotangents, since the horizontal component maps separably to \(C\). At a marked vertical prime with \(f^*t=z^e b\), \(b\) a unit, \(f^*(dt/t)(z\partial_z)=e+z\partial_zb/b\) is a unit. Away from the boundary \(f\) is smooth in codimension one. Dividing out the two primitive covectors retains the divisibility by \(z^{a(I)}\), so \(V\) is effective and \(V\ge\sum_{i\in I}(L_i)_0\). Independently its log volume factor contributes at least one along every component of \(D\). At a marked vertical component evaluate the ordinary quadratic factor twice on \(z\partial_z\). Regularity gives two additional factors of \(z\), while the base log generator took a unit value. Thus

$$
 V\ \ge\ D+2(f^*T_C)_{\rm red}.
$$

Regularity in codimension one suffices on the smooth model. At a good outside prime reducing to \(D\), the full \(V\)-count pays one truncated prime. When \(f(P)\) reduces to \(T_C\) it pays two more, even in a multiple fibre or at a crossing. At the selected places it pays the **entire selected proximity**. Summing these two uses over disjoint sets of places gives

$$
M_{\rm sel}\le4h_L+
 \{h_{K_Y+D}-N^{(1)}_{S^c}(D)\}
 +2\{h_{K_C+T_C}(f(P))-N^{(1)}_{S^c}(T_C,f(P))\}+O(1).
$$

At finitely many presentation primes the lost truncations cost at most their log norms with these fixed multiplicities. Apply Vojta to both braces. The pullback of a chosen ample height of \(C\) is at most a fixed multiple of \(1+h_L\) on the birational open, by a rational presentation of the Gauss map. Both epsilons can therefore be chosen to spend less than any prescribed positive slope slack. The inverse image of an exceptional point of \(C\) is handled among the exceptional curves. For the tangent surface \(s=c(u)+v c'(u)\), \(c=(1,u,u^2,u^3)\), the tensor is \(\operatorname{diag}(-12v^2,0)\). This example needs the rank-one argument. A zero-dimensional Gauss image has constant tangent plane, which contains the whole image.

**Planes.** Suppose the component is a plane with relation \(y\) in the four-dimensional dual space. If an input row vanishes on it, return that row. For every possible independent input frame \(I\), let \(J_I\) be the support of \(y\) in that basis and \(U_I\) the span of those rows. The intersection \(W=\bigcap_I U_I\) contains \(y\) and is defined over the *original field*, since every \(U_I\) is spanned by input rows. Choose a short nonzero \(L_*\in W(F)\) by the minor bound below. If it vanishes at the given point, it is the required normal. Otherwise omit at each place the row of **least proximity in \(J_I\)**. Since \(L_*\) is a combination of these rows, that least proximity is at most \(\lambda_{L_*}+O_v(1)\). Summing costs at most \(h(x)+O(1+h_{\rm list})\), with a fixed-list rank-dependent constant. The remaining three restrictions to the plane are independent because the omitted coefficient of the unique relation was nonzero. Apply the rank-three wonderful-model estimate on that plane to their changing frames. It gives \(3h(x)\) plus slack and additive costs off a proper closed exception. This proves the four-unit bound there even for planes whose own defining coefficient is very large. The constants in the plane presentation may affect the threshold.

**Short intersection vector.** For any nonzero intersection of proper subspaces of \(F^r\) spanned by subsets of the rows, the equations obtained by adjoining a variable row to a basis matrix have coefficients given by minors of at most \(r-1\) input rows. One such equation has projective height at most \((r-1)h_{\rm list}+\log((r-1)!)\). Choose at most \(r-1\) independent equations for the full intersection. Solve for a nonzero kernel vector by maximal minors, using one free coordinate and setting the others to zero. At finite places the sup norm of a determinant is bounded by the product of row sup norms and at infinity there is the additional factorial. This gives

$$
h(L_*)\le (r-1)^2h_{\rm list}+r\log((r-1)!)
            \ \le\ 4^r(r+1)^2(1+h_{\rm list}).
$$

The full dual space allows a coordinate vector. Cramer's rule also expresses \(L_*\) in each required span with coefficient heights bounded by \(O_r(1+h_{\rm list})\). Taking the sum of the positive local comparison constants for the finite list of possible frames costs \(O_{r,R}(1+h_{\rm list})\). This construction works over \(F\) even when the surface component was recognized after field extension.

## 3. All exceptional curves and the uniform threshold

Let \(C\) be the smooth normalization of any curve image, in any rank, of hyperplane degree \(e>0\). Return an identically vanishing input row if one exists. At each distinct row zero \(Q\) put \(U_j(Q)=\operatorname{span}\{L_i:\operatorname{ord}_Q(L_i|_C)\ge j\}\), and \(w_Q=\sum_{j=1}^e\dim U_j(Q)\). This is the maximum total order among input bases, by successively extending bases of the nested spans. If \(w_Q+w_{Q'}>re\) at distinct points then for some \(j\),

$$
\dim U_j(Q)+\dim U_{e+1-j}(Q')>r.
$$

A short \(F\)-vector in their intersection restricts to a section vanishing to order at least \(e+1\) in total, hence vanishes identically on the curve. Section 2 bounds its height. Otherwise \(w_Q+w_{Q'}\le re\) for every pair, and \(w_Q\le re\) individually. This proof includes curves in proper linear spans.

For completeness, apply Vojta on \(C\) to its reduced set of marks. With arbitrary small positive \(\xi\), the local sums \(m_S(Q)\) are nonnegative up to presentation costs, each has upper bound \((1+\xi)h_L/e\) plus costs, and their sum is at most \((2-2g+2\xi)h_L/e\) plus costs off a finite exception. The individual cap and the lower estimate for \(h_K\) follow by taking a section of a multiple of a positive-degree divisor by Riemann–Roch. The sum bound then follows from Vojta with epsilon at most \(\xi/e\). For \(g=0\), a unit-cap linear program with total cap two fills the two largest weights first. For \(g\ge1\) only the slack can contribute a positive slope. Thus \(\sum_Q w_Q m_S(Q)\le(r+O_C(\xi))h_L+\mathrm{costs}\). It dominates the frame sum by effective-divisor comparison. A second curve point is unnecessary if there is only one mark. [Curve height argument](../wave-17/astra_w17_41file_deep_reduction_web_part2.md#L41-L51)

**Uniformity with moving input.** Parametrize the distinct projective rows by the corresponding open in a power of the dual projective space over \(\mathbb Q\), stratifying ranks and incidences. The product height of the parameter \(b\) is at most \(Rh_{\rm list}\). For fixed \(r,R,d,n\) work successively on irreducible base strata and on generic fibre components of the explicit exceptions. Compactify the base, resolve, and spread each generic-fibre construction over a dense smooth open. Relative divisor identities may acquire finitely many vertical components. Their positive or negative errors off the bad base locus are bounded in height, even for sums over a subset of places, by \(O(1+h(b))\). Indeed each such component is dominated with the required multiplicity by the pullback of an effective base hypersurface through its centre. Use a rational presentation of the base resolution on a dense open and the lower bounds for Weil functions of effective divisors. Relative canonical heights acquire the base canonical height under absolute Vojta, at this same cost. For relative Riemann–Roch comparisons extend the generic sections after a base twist, and include their horizontal zeros in the closed exception.

Choose absolute big divisors using a sufficiently positive base twist of the fibre hyperplane, or the pullback of the original product ample divisor on a birational resolution. Their heights and the heights of any fixed rational maps used above are \(O(1+h(x)+h(b))\) on their domains. For the Gauss target use the analogous ample divisor on its own curve family. After the models are fixed, choose each Vojta epsilon small enough for the sum of slope costs to be \(<\delta\). Bad reduction, equations of omitted denominators, failures of section separation and of SNC specialization have prime log sum \(O(1+h(b))\) on the chosen open, by spreading out and the product formula on the nonzero specialized denominators. Truncations at such primes are bounded by their log norms. In using absolute Vojta on an SNC compactification, differences in boundary presentation over the complement of the open have the same vertical bound.

Use all infinite places and rational primes below the selected finite places as base places of Vojta. On selected places retain the prescribed frames, and use lower bounds for effective Weil functions at the other extensions. A finite cover splitting generic components or marks has degree bounded by the construction. On a dense finite open its specializing coordinates have height \(O(1+h(b))\), by their monic equations on affine charts or the finite-map height comparison. Clearing denominators in a separating element and using its polynomial discriminant gives \(r_{F'}\le r_F+O(1+h(b))\) for a resulting compositum, with \(r_F=d^{-1}\log|\operatorname{disc}F|\). Equivalently, use successive generators after removing their discriminant divisors. The original local sums pull back with the usual local-degree weights. The absolute base-place log sum is at most \(\sum_{v\in T}\log Nv\), up to a fixed presentation factor. An isolated fibre point has height \(O(1+h(b))\) by the same finite-map calculation.

The bounded-polynomial list in the explicit Vojta exception is finite and effective. Resolution, graph normalization, generic smoothness, rank stratification, factorization and elimination over the resulting characteristic-zero fields are effective. Charts, divisor equations, section relations and a Weil modulus at the single required chart cutoff can be obtained by clearing denominators in upper and lower sup-norm comparisons. For the latter, express each Cartier height as a difference of globally generated heights and compute unit-ideal identities on common trivializations. These are terminating algebraic searches on fixed presentations. Absolute exceptions projecting away from the generic base are handled on smaller base strata. A component dominating the base gives a proper exception in its generic fibre. For the Gauss target pull back its finite generic-fibre exception along the dominant curve map. Resolving, shrinking and repeating decreases first base dimension or, at the same base, the dimension of the remaining fibre. This produces a computable finite maximum of the constants. [Explicit data and exception](../../statements_only/statements_only/VojtaConjecture.lean#L294-L345) · [Modulus and finite-field comparisons](../wave-17/astra_w17_41file_deep_reduction_web_part2.md#L82-L101)

It follows in rank four that either \(h(x)\le C(4,R,d,n)(1+h_{\rm list}+\log|\operatorname{disc}F|+\sum_{v\in T}\log Nv)\) or the target has an \(F\)-normal of its printed height. No inequality here compares \(C\) with the printed `singleBound`. In general rank the wonderful-model estimate and the exceptional-curve argument both hold. Already for a nondegenerate surface with five coordinate sections there is no four-column determinant transforming by a scalar under all changes of the five-section basis. With \(s=(1,u,v,u^2,uv)\) the first jets completed by \((s_{uu},s_{uv})\) have determinant 2, while completion by \((s_{vv},s_{uv})\) gives 0. This tests the proposed continuation of the surface argument. It does not disprove an all-rank theorem. Even in rank four the quadric \(X_0X_2=X_1^2\) contains \([1:t:t^2:t^3]\) with least rational normal height \(\log t\) for integral \(t\ge2\). The first nonzero coefficient of any integral relation is divisible by \(t\), and \((-t,1,0,0)\) attains the bound. Exceptional-surface membership alone cannot supply the printed normal.

There is also an arbitrary-rank hypersurface consequence. Put \(m=r-2\) and use the \(r\) determinant rows \(s,s_1,\ldots,s_m,s_{ij}\). If the Gauss map has full rank \(m\), the determinant of the resulting \(m\)-by-\(m\) quadratic form is a nonzero section of \(mrL+(m+2)K_Y\). Its log expression gains \(m+2\) at a boundary prime and is divisible to order \(m\,a(I)\). Dividing the resulting proximity inequality by \(m\) gives \(r h_L+(m+2)(h_K+m_S(D))/m\) plus costs. This covers the dense open of such hypersurfaces in every rank. Their lower-dimensional exceptions still require descent.

## 4. The nonlinear septic and a finite test independent of field degree

Put \(w_i=c_ix_i^7\), \(H=\mathcal O(1)\) on the fixed plane \(\sum w_i=0\), and \(D=\sum\{w_i=0\}\). Write \(s_c=d^{-1}\sum_{v\in S_c}\log Nv\) with \(S_c\) defined by the printed coefficient predicate. At a good prime outside \(S_c\), the vanishing orders of the four coordinates after subtracting their minimum are multiples of seven. Coordinatewise division gives \(7h(x)\le h(c^{-1})+h(w)\). Diagonal twists are geometrically isomorphic after taking seventh roots of the coefficients. All arithmetic estimates below take place on the same sum-zero plane. [FourTermEquation, height and off-lines clause](../../statements_only/statements_only/FourTermEquation.lean#L14-L35)

**A uniform first exception.** Use the *second* inequality of explicit Vojta, with \(S\) just the infinite place of \(\mathbb Q\). Its exceptional degree uses \(B=T(g,8)\), independent of \(d\). The possibly enormous factor depending on \(\log(2d)\) multiplies the field error. Coefficient primes enter through the truncated count, with coefficient one. Since \(K+D=H\), taking \(\epsilon=1/8\) gives

$$
\frac{17}{56}h(w)\le s_c+C_0(d)(1+r_F),\qquad
\frac{17}{56}=1-\frac18-\frac47 .
$$

Indeed at an outside prime meeting the boundary, at least one of the four nonnegative coordinate orders is \(\ge7\), and the full finite sum for each coordinate hyperplane is at most \(h(w)\) plus a fixed constant. This also explains why using \(S_c\) in the *source* error would lose the uniform coefficient. [Both explicit branches](../../statements_only/statements_only/VojtaConjecture.lean#L327-L345)

One concrete size for the data is \(g=32\). Use the first three projective coordinates as a plane basis, the three standard affine charts, \(\tau=(u,v)=(w_1/w_0,w_2/w_0)\), \(K=-3H_0\) from \(du\wedge dv\), \(A=H_0\), and its sections \(1,u,v\). On a chart indexed by \(t=1,u,v\) the relevant ratios are \(1/t,u/t,v/t\), the canonical equation is \(t^3\), and the boundary equation is \(\pm uv(1+u+v)/t^4\). Use the two nonconstant chart ratios as generators. The linear-in-the-value cleared relations have degree at most five and coefficient mass at most five. Thus the chart count, section index and all size conditions fit 32. The chart complements, support and section-unit exceptions contribute only lines here. Every remaining irreducible exceptional curve is a component of the homogenization of a nonzero \(P(u,v)\in\mathbb Z[u,v]\) of degree \(\le E\) and mass \(\le2^E\), where

$$
 E=\max(G(32),T(32,8))=G(32).
$$

For \(U=10^{16}33^5<2^{80}\), \(10^{2^{U/5}}\le2^{2^U}\), so the three-fold cutoff is bounded by the five-fold one. Writing \(T_j(x)\) for \(j\) successive powers of two, \(E=T_5(U)<T_{10}(1)\) and \(7E<T_{11}(1)<\operatorname{ack}(4,28)\le\operatorname{ack}(13,28)\). Here \(\operatorname{ack}(4,z)=T_{z+3}(1)-3\). The magnitude of \(E\) matters for the printed support budget, including when the decision is infeasible to run. [Polynomial size](../../statements_only/statements_only/VojtaConjecture.lean#L22-L29) · [Data](../../statements_only/statements_only/VojtaConjecture.lean#L218-L238) · [Two cutoff functions](../../statements_only/statements_only/VojtaConjecture.lean#L250-L262)

**Exact criterion on a nonlinear plane curve.** On its smooth normalization \(C\) let \(e=\deg H|_C\), \(g_C=g(C)\). A mark \(Q\) is *active* when some coordinate ratio has order nonzero modulo seven. Let \(b\) count active marks. Above \(C\) normalize one component of the coordinatewise seventh-root cover, of degree \(m\) over \(C\). At a completed geometric DVR all units have seventh roots. Thus inertia has order seven at each active mark and one everywhere else. Riemann–Hurwitz gives

$$
 2g'-2=m\,\Delta_C,\qquad
 \Delta_C=2g_C-2+6b/7,\qquad
 \deg\mathcal O_{S_7}(1)|_{C'}=me/7 .
$$

The normalization of the component really is the curve on the Fermat surface, since the map is the coordinatewise power map on the projective torus. A nonlinear plane image is generically off every cancellation divisor. For \(\Delta_C>0\) one always has \(\Delta_C\ge4/7\). For \(\Delta_C\le0\) the following list is exhaustive over an algebraic closure.

| Plane normalization | Active marks | Cover and lifted genus |
|---|---:|---|
| Rational | 0 | No nontrivial étale cover of the line, \(m=1\), genus zero. |
| Rational | 2 | The monodromies are opposite and nonzero. The cover is cyclic of degree seven, genus zero. |
| Elliptic | 0 | An étale isogeny after choosing origins, \(m=1,7,49\), genus one. |

One active mark is impossible since the sum of the orders of every coordinate ratio is zero. On the punctured line with two marks the coordinate ratios modulo seventh powers are generated by a single parameter, proving the cyclic assertion algebraically. In the elliptic case a connected geometric étale cover of an elliptic curve is an isogeny. Its deck group embeds in the translations of its seven-torsion. When \(b=0\), all four coordinate divisors have orders divisible by seven, so \(7\mid e\). No nonlinear plane curve of degree \(e<7\) can be bad. In this range every zero is active. If there are at most two marks, each of four sections must vanish at one and each mark can support at most two sections since no three lines meet. Two of the sections then have the same degree-\(e\) zero divisor at one mark. Their ratio is constant, contradicting nonlinear plane image. A non-cancelling line has at least three distinct marks, all active. Two marks on a line give two proportionality classes and the sum within each must cancel. A coordinate line represents the separately treated one-zero case.

For an explicit nonlinear test take \(w=(s^2,t^2,st,-s^2-st-t^2)\). Its plane conic has four active marks, namely zero, infinity and the two distinct zeros of \(u^2+u+1\) for \(u=s/t\). The ratio classes are generated by \(u\) and \(u^2+u+1\), independent modulo seventh powers by their orders at zero and at either quadratic root. Thus \(m=49,\ \Delta_C=10/7\), and each lifted component on the septic has degree 14 and genus 36. In the surface coordinates the conic equation factors into the seven quadrics \(z_0z_1=\zeta_7^j z_2^2\). This tests the effect of two simultaneous coordinate zeros on an actual nonlinear stratum.

**Arithmetic converse, with a printed support allowance.** On any good component \(C\) use the reduced divisor of *all* marks. Split the curve and its marks by a fixed field. Its compositum with \(F\) changes \(r_F\) by a bounded additive amount and does not increase the absolutely normalized \(s_c\). At a good prime reducing to a marked \(Q\), the specialized coordinate-ratio valuations are the branch orders times the intersection multiplicity. Hence, outside coefficient primes, intersection at an active mark has multiplicity divisible by seven. Ordinary Weil functions give

$$
 N^{(1)}(D_C)\le s_c+\sum_Q n_Q^{-1}h_Q+O_C(1),
 \qquad n_Q=7\text{ at active marks and }1\text{ elsewhere}.
$$

After spreading the marks as disjoint sections, each coefficient prime is charged once. The finitely many discarded presentation primes have bounded truncated cost. Apply bounded-degree Vojta on this curve with \(\epsilon=1/(7e)\) and ample class \(H|_C\). The rational divisor \(K_C+D_C-\sum_Q Q/n_Q-3H/(7e)\) has positive degree. A sufficiently divisible multiple is basepoint free, furnishing a height lower bound. It follows that \(2h(w)/(7e)\le s_c+C_C(d)(1+r_F)\) outside finitely many explicitly described points. Include their heights, isolated components, singular branches and intersections in the field term. Taking maxima over the one fixed finite list gives an admissible support coefficient at most \(7E\), already below the printed allowance. Multiplying by \(d\) returns the archive normalization and keeps coefficient one on `logHeight c⁻¹`. The field term is computable, with no comparison proved to \(\operatorname{ack}(13,d+29)\). Positivity on the finite list suffices because its degree bound is independent of \(d\).

Conversely, if one bad nonlinear component exists, take a number field defining its lift. A rational normalization acquires infinitely many points over one finite extension. For an elliptic normalization choose one algebraic nontorsion point and its field of definition. Such a point exists, for instance by the bounded naive height of torsion and a nonconstant finite map to the projective line. Its multiples give infinitely many points over that single field. Only finitely many lie over the cancelling pairs or the coordinate boundary. Northcott contradicts even a free finite field term with \(c_i=1\). Under Vojta any off-lines low-genus septic curve must project into the fixed finite exception, by the same argument applied to the first height inequality. Existence over \(\mathbb C\) would give an algebraic-number example by spreading the smooth source curve and nonconstant morphism, preserving smooth genus and generic non-cancellation on an open. Thus under Vojta the finite test is equivalent both to geometric exclusion and to the whole free FourTerm arrow after the \(N\ge9\) result. Each individual test consists of absolute factorization, normalization and divisors of rational functions. The universal yes/no answer remains open here.

**A further restriction on septic candidates.** For a nonlinearly projected curve on the septic, let \(d'\) be its hyperplane degree and \(r_i\) the number of distinct zeros of coordinate \(z_i\) on the normalization. Any three \(z_i^7\) are independent, and the four three-column Wronskians agree up to sign. At a zero of order \(k\) the corresponding column is divisible by order \(7k-2=5k+2(k-1)\). At most two coordinates vanish, so one may include both columns there. The Wronskian has degree \(21d'+3(2g'-2)\). Consequently

$$
 2\sum_i(d'-r_i)\le d'+6g'-6,\qquad
 2r_i\ge d'+6-6g'\quad\hbox{for every }i.
$$

In particular a rational lift needs at least \((d'+6)/2\) distinct branches on **each** coordinate plane. A smooth rational lift cannot be stabilized by the single-coordinate order-seven rotation. The rotation fixes those coordinate-plane points, while a nonidentity automorphism of order seven of the projective line fixes exactly two. A smooth elliptic lift also cannot have that stabilizer, since order seven automorphisms are translations and a coordinate hyperplane meets it. For singular lifts the fixed images may have permuted branches. General type of \(S_7\) and \(S_8\) follows from adjunction in both cases. The octic example shows why general type alone cannot finish the septic argument. The functional-equation literature gives restrictions at the borderline, and the audited degree-nine/ten class sieves explicitly leave normalization genera open. The general-type height clause of Bombieri–Lang also retains its exception. [Dong–Liao–Liu, historical scope, pp. 1–2](https://arxiv.org/abs/2104.06290) · [Gundersen–Ishizaki–Kimura](https://doi.org/10.1017/S001309152000005X) · [Audited degree-nine/ten sieve](../wave-14/opus_audit_w14_p09_p16_swarm.md#L204-L227) · [Octic witness](../wave-17/astra_w17_41file_root_dag_bmy_and_tower_forensics.md#L156-L184) · [BombieriLangHeights](../../statements_only/statements_only/BombieriLangHeights.lean#L311-L329)

**What surface bounds actually imply.** The tangent sequence gives \(c_1^2(S_7)=63\) and \(c_2(S_7)=7(7^2-4\cdot7+6)=189\), outside Bogomolov's range \(c_1^2>c_2\). For an integral curve of degree \(d'\) with only \(\nu\) ordinary nodes and normalization genus \(g'\), logarithmic BMY for the reduced pair gives

$$
 3d'\le504+2(2g'-2)+\nu .
$$

Indeed \(K=3H\), \(p_a=g'+\nu\), and adjunction gives \(C^2=2g'-2+2\nu-3d'\). Blowing up the nodes preserves \((K+C)^2\) for the reduced total boundary. The complement has Euler number \(189+2g'-2+\nu\), and the log canonical divisor is pseudoeffective. Substitution proves the bound. In particular a **smooth** rational candidate has degree at most 166 and a smooth elliptic one at most 168. The nodal term and other possible singularities prevent those bounds from classifying all normalizations. Wang's Theorem 1.1 for prime-degree Fermat surfaces expresses the self-intersection below \(2-d\) by plane singularities and Milnor numbers. It still requires information about those singularities. Segre's quartic line bound, Bremner and collaborators' quartic/sextic constructions, and Voloch–Zieve's finite-field point descriptions have different hypotheses from a characteristic-zero septic classification. [Log BMY, Langer Theorem 0.1](https://doi.org/10.1112/S0024611502013874) · [Wang, Theorem 1.1](https://arxiv.org/abs/2501.00319) · [Segre](https://doi.org/10.1093/qmath/os-14.1.86) · [Bremner et al.](https://doi.org/10.1142/S179304211450050X) · [Voloch–Zieve](https://doi.org/10.1142/S1793042113500954)

## 5. Sharp joint local cost and the obstruction on low radicals

Here \(a+b=c\) is primitive and positive, \(H=\log c\), \(R=\operatorname{rad}(abc)\), \(D=a^2-ac+c^2\). Use the same genus-two family, cubic parameter and field as at the pin. The literal refined determinant row sums \((\tau_\mathfrak p+\epsilon)\log N\mathfrak p\) over prime *ideals*. Define \(\rho(s)=3s\) for \(3s\le1\) and \(2-1/(3s)\) otherwise. At positive integer \(u\) the two costs including tame different are

$$
 S(u)=\rho(3/(2u)),\qquad e=6/\gcd(6,u),\quad j=eu/6,\qquad
 W_0(u)=2(1-1/e)+\rho(1/j)/e .
$$

For \(p\ne2,3\) dividing \(D\), the conjugate, relatively prime Eisenstein factors \(a+\zeta c,a+\zeta^2c\) force \(p\) to split, with valuation \(k=v_p(D)\) in one factor on each of the two opposite sheets. Both contributions survive field-degree normalization. The rational-prime weight is exactly \(J(k)=(S(3k)+W_0(3k))/2\) before epsilon. At \(k=1\) the two costs are \(4/3\) and \(11/6\), giving \(19/12\). The protected cost is \(W_0(1)=35/18\). Locally these are stable-model costs. Inserting semistable bridges splits positive thicknesses into parts and increases the sum of reciprocals. Rational tails add nonnegative costs. Stable contraction is unique, and the cap 2 is larger here. Thus taking the infimum in the printed \(\tau\) cannot lower the simple joint charge on this field. The other determinant row charges at least as much. The two node rows have the degree and normalization comparisons of the pinned construction. [Geometric nodes and four rows](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L224-L251) · [Literal inequalities](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L280-L288) · [Stable local charts](../wave-17/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification.md#L94-L132)

The two nonnegative savings outside 2 and 3 are

$$
 P=\sum_{p\mid abc}(35/18-W_0(v_p(abc)))\log p,\quad
 C=\sum_{p\mid D}((19/12)v_p(D)-J(v_p(D)))\log p .
$$

The pinned inequality gives \((11/6)H+P+C\le(35/18)\log R+O(\epsilon H)+o(H)+O_\epsilon(1)\). The leading determinant coefficient is five and \(\log D=2H+O(1)\). The common support has already been counted exactly once. [Joint height identity](../wave-17/astra_w17_nonabelian_parshin_bmy_and_all_abelian_stabilization.md#L107-L115)

**Actual sharpness of the joint charge.** Take \(a=1,c=t,b=t-1\) with \(t=2\bmod36\). A positive lower density of these integers have \(t,t-1,t^2-t+1\) simultaneously squarefree away from 2 and 3. At each \(p\ge5\) at most four residue classes modulo \(p^2\) are forbidden, by the discriminant \(-3\). The Chinese remainder theorem gives the density for each finite set of primes. The limiting product is positive. For \(X<t\le2X\) the tail with \(p>M\) costs \(O(X\sum_{p>M}p^{-2}+\pi(3X))\), since the quadratic has size \(<9X^2\) and each class gives at most \(X/p^2+1\) integers. The last prime count is \(o(X)\). On these inputs \(P=C=0\), and \(v_3(D)=1\). The joint contribution is \((19/12)\log D+O(1)\) on actual primes on actual inputs. These positive-density inputs have large radical. There is also an exact low-radical input \(1+63=64\), \(R=42\), \(D=4033=37\cdot109\). Away from 2 and 3 the protected prime is 7 to exponent one, and again \(P=C=0\). A single example does not determine an asymptotic saving.

**Uniform obstruction using the literal implication.** Suppose BMY holds and that on *all* \(\log R<H\) inputs \(P+C\ge\alpha H-o(H)\), with \(0\le\alpha\le1/9\). Then the pinned inequality gives every abc slope larger than

$$
 s_\alpha=\frac{35}{33+18\alpha}.
$$

Inputs with \(\log R\ge H\) already satisfy this conclusion. For a positive integer \(u\) put \(D_{\rm rep}(u)=\log(u/\operatorname{rad}u)\). The elementary lower tangents \(W_0(k)\ge2-k/18\), \(S(k)\ge2-2k/9\) give \(J(k)\ge2-5k/12\) and hence

$$
 35/18-W_0(k)\le(k-1)/18,\qquad (19/12)k-J(k)\le2(k-1).
$$

On the non-affine branches the two tangent remainders are \((j-3)^2/(3je)\) and \((2k-9)^2/(18k)\). Now take \(t=2^{6m}\), \(a=1,b=t-1,c=t\). Because \(9\mid t-1\), \(R\le 2(t-1)/3<t\) for every \(m\ge1\). Also \(D=t^2-t+1\mid t^3+1\). The only prime of \(t\) is omitted from \(P\). We therefore have

$$
 P+C\le D_{\rm rep}(t-1)/18+2D_{\rm rep}(t^3+1).
$$

Apply the resulting abc slopes to the *two different triples* \(1+(t-1)=t\) and \(1+t^3=t^3+1\). Their radicals are at most twice the radicals of \(t-1\) and \(t^3+1\), respectively. Taking upper limits for \(m\to\infty\) and then sending the slope slack to zero bounds the two deficiencies divided by \(H\) by \(1-1/s_\alpha\) and \(3(1-1/s_\alpha)\). Since the original triples are all low-radical, a necessary condition is

$$
 \alpha\le\frac{109}{18}\bigl(1-1/s_\alpha\bigr)
          =\frac{109}{18}\frac{2-18\alpha}{35},
 \qquad \alpha\le\frac{109}{1296}<\frac19.
$$

At the requested endpoint, sharp abc forces \(P+C=o(H)\) on this very family. The contradiction establishes **BMY \(\Rightarrow\) failure of the proposed uniform \(H/9-o(H)\) saving** without assuming abc independently or postulating infinitely many squarefree exponential values. The ceiling \(109/1296\) is an upper bound, with no assertion of attainability. The simple-charge slope \(35/33\) is exact for the joint first-value accounting. Whether different arithmetic information improves the all-input slope strictly, or gives a gain only for inputs whose radical falls a fixed proportion below \(H\), remains open. Such an estimate could still prove sharp abc.

## Gate C Strength Ledger

| Logical arrow and scope | Anchor or target | Foundational leverage |
|---|---|---|
| Explicit Vojta \(\Rightarrow\) rank-four free threshold with the printed normal | EffectiveSubspace, GEOM | Logarithmic second derivatives and the Gauss curve turn nonlinear surfaces into the two source height inequalities. |
| ZFC \(\Rightarrow\) wonderful discrepancies in all ranks, two-flag short normal on curves, full-rank hypersurface determinant | EffectiveSubspace | Row spans simultaneously measure local multiplicity and construct normals over the original field. |
| Under Vojta, the finite septic genus decision \(\Longleftrightarrow\) the free FourTerm file | FourTermEquation, ABC over fields | A degree-independent plane exception and Kummer inertia preserve a single printed support allowance. The finite tests are explicit and unresolved. |
| ZFC \(\Rightarrow\) sharp joint first charge on actual inputs. Literal BMY \(\Rightarrow\) impossibility of the uniform \(H/9-o(H)\) estimate | ANCHOR-ABC, qualitative rational slopes | The same prime-ideal average links stable nodes to repeated factors in \(t-1\) and \(t^3+1\). |
| Inherited finite rules \(\Rightarrow K_{\rm exact}=29,\ K_{\rm qual}=24\) | All 41 files | Disjoint mandatory seed classes match an attaining Horn closure. No new whole-file arrow enters either count. |

AXD, ERH, Artin and Dedekind acquire no new arrow. The graph counts are minima of the certified rule set and upper bounds for unrestricted basis sizes. The exact closure from `EffectiveSubspace` consists of itself, `EffectiveRidout`, `FueterPolyaExplicit`, `SkolemProblem` and `SkolemPositivity`. Adding either hypothetical whole-file free arrow would give 23, adding both would give 22. [Gate C rules](../../STRENGTH_LEDGER.md#L1-L10) · [Inherited graph](../checks/astra_w17_41file_deep_reduction_web_part2_check.py#L510-L558)

## List B — High-impact load-bearing proved claims

1. Vojta gives rank four with the literal \(F\)-normal budget, for arbitrary local frames and moving coefficients. The exceptional surface may have Gauss rank two, one or zero. The two-flag intersection handles all lower-dimensional curves.
2. The canonical correction cancels every local frame excess on the wonderful model in all ranks. The full-rank hypersurface determinant also works in every rank on its dense open.
3. At seven the only geometric failures of the field-degree-independent test have the three normalization and ramification types in §4. The positive cases retain the printed support factor and coefficient-height coefficient one. A negative test would produce an actual fixed-field counterexample.
4. The BMY cusp cost \(19/12\) occurs simultaneously on both sheets on actual inputs. Under BMY a uniform saving on all low-radical inputs has coefficient at most \(109/1296\), strictly below the required \(1/9\).

## List A — Remaining open gaps

1. Arbitrary rank from five onwards, including descent on higher-codimension nondegenerate varieties, and comparison to the printed `singleBound` even in rank four.
2. Whether any nonlinear septic candidate in the finite list has nonpositive orbifold degree. The literal field intercept at seven and in the established range \(N\ge9\), and a complete Bombieri–Lang implication, also remain open.
3. A strictly improved all-input BMY slope using some further arithmetic estimate, including a saving restricted to genuinely smaller radicals. The unrestricted \(1+\eta\) slope and the specified abc intercept remain open.

**Reproduction.** Run `uv run --offline --with sympy python3 -B attacks/checks/astra_w18_rank4_vojta_subspace_septic_and_bmy_joint_cusp_check.py --selftest`. The program authenticates the archive and full Git statement tree, checks the deciding printed clauses, determinant transformations, Gauss ranks, flag examples, septic inequalities and degree budgets, local cusp accounting, the obstruction algebra, and the 41-node Horn graph. Mutation tests distinguish the reduced discrepancy, a single frame, log orders, the uniform exception, split-prime normalization and unsupported graph promotions. The finite algebra checks do not enumerate the septic exception or verify the geometric arguments by formal proof.
