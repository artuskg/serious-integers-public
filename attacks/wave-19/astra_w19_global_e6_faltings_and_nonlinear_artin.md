# The ground-field Faltings height and the degree-one Artin obstruction

**Twelve is the least universal Cartesian exponent for the literal ground-field height.** In dimension six the finite term at \(w\) differs from six times the stable term by either zero or \(\tfrac12\log Nw\). In dimension twelve there is equality at every place. Over \(\mathbb Q\) one rational scalar and one finite family of rational functions work at every prime. The first successful dimensions on the four curves below are \(6,8,8,12\). The area of the normalized complex elliptic period parallelogram is exactly \(\operatorname{Im}\tau\).

**A critical-line pole survives the proposed analytic tests on spectra.** For one simple pole in an icosahedral triplet, two simple zeros in other factors at the *same point* are necessary and sufficient. For a binary icosahedral doublet one suffices. Full Weil positivity for the monomial functions excludes every off-line pole, even with unlimited compensation elsewhere. A single synthetic Euler system also realizes the isolated pair with nonnegative ordinary Dirichlet log coefficients and an explicit completion. Landau positivity alone permits poles at any real interior point. These results concern the stated tests. The arithmetic degree-one Artin question is open.

The source pin is **a2dfcc89a28b4a4a5d76bbb9d3852a3fdb83e7d6**. All 41 regular TAR members match the pin and checkout byte-for-byte. The 346,624-byte TAR has SHA-256 **fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8**. This is a paper proof with an exact Python verifier. The all-abelian proof is present at the ancestor `6e6f82c`. Module 95 supplies prior formal evidence for the indicated local results. *Archive* *(private archive)* · [Verifier](../checks/astra_w19_global_e6_faltings_and_nonlinear_artin_check.py) · [Module 95 scope](../wave-17/astra_w17_m95_stabilization_valuegroup_archimedean_bmy_lean.md#L21-L27)

## 1. The scalar, the valuation and the outer infimum

Let \(v_w=\operatorname{ord}_w\) have image \(\mathbb Z\) on \(L^\times\), put \(q_w=Nw=p^{f_w}\), and write \(F=L(E^d)\). Use a nonzero invariant \(L\)-differential \(\omega\) and \(\Omega_d=\boxtimes_{i=1}^d\omega\), the ordered wedge of its pullbacks. The integer \(d\) counts factors. The archive uses one exterior top form even on a product of dimension \(d\). An arbitrary element of `TopFormModel` by itself need not represent an invariant volume. The statements here concern models representing this particular form. [Archive definitions 17–35 and 53–66](../../statements_only/statements_only/LangSilvermanConjecture.lean#L17-L66)

Define the fixed-field finite norm by deleting the outer infimum and using \(L'=L,K'=F,w'=w\):
\[
 N_L(\Omega_d,w)=\sup_{W}\ \inf
 \{-v_w(c)\log q_w:\ c\in L^\times,\ \mathrm{InLogLattice}(W,c,\Omega_d)\}.
\]
Here \(W\cap L=\mathcal O_{L,w}\) and \(q_w\) is cofinal in its additive value group in the precise sense that for every \(a\in F\), some \(q_w^k a\in W\). We compare values in the divisible ordered hull in units of \(v_W(\pi_w)\), with \(v_w(\pi_w)=1\). This includes valuations with nonzero infinitesimals. For every allowed extension the ratio in `normalizedLogAbs` is
\[
 \frac{v_w(q_w)}{v_{w'}(q_w)}=\frac{e(w/p) f_w}{e(w'/w)e(w/p) f_w}=\frac1{e(w'/w)}.
\]
The logarithm is \(\log q_w=f_w\log p\). There is no \(f(w'/w)\) factor. `placeOrder` has the usual additive sign at nonzero scalars. [Archive lines 39–51 and 68–84](../../statements_only/statements_only/LangSilvermanConjecture.lean#L39-L84)

For a tuple \(T\) put \(J_T=(\bigwedge_j d\log T_j)/\Omega_d\). The literal condition is equivalent to the existence of **one** nonzero \(J_T\) with \(v_W(J_T)\le -v_w(c)\), in the units above. Indeed \(1=\sum c a_TJ_T\), with \(a_T\in W\), implies that at least one summand has value at most zero. Conversely take \(a_T=(cJ_T)^{-1}\). Thus an upper cost \(k\in\mathbb Z\) uses \(v_w(c)=-k\). Every integer is realized by a scalar in \(L^\times\), since \(\mathcal O_{L,w}\) is a DVR. This is a separate choice at each \(w\).

Let \(\Delta_\omega\) be the Weierstrass discriminant in the specified differential, and set
\[
 n_w=v_w(\Delta_\omega)-\max(0,-v_w(j)),\qquad s_w=n_w/12.
 \tag{1}
\]
For \(j=0\) use \(\max(0,-v_w(j))=0\). In a minimal frame \(n_w=\min(v_w(\Delta_{\min}),3v_w(c_4))\), with the usual infinity convention. The integer is the discriminant **drop** on passage to a semistable frame, measured downstairs. The surviving semistable discriminant order is \(\max(0,-v_w(j))\). Replacing \(\omega\) by \(\lambda\omega\) subtracts \(12v_w(\lambda)\) from \(n_w\). Formula (1) works without a global minimal equation and allows negative \(n_w\). [Minimal-order definition](../../statements_only/statements_only/SzpiroConjecture.lean#L39-L59) · [Stable frame and lower divisor](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L30-L36)

**Lower bound in the actual infimum.** After a semistable extension, \(u\omega\) is an invariant generator for \(v_w(u)=s_w\) in downstairs units. Take the generic DVR of the product of the reduced smooth identity components. Its constant uniformizer generates its maximal ideal. Every rational function is a uniformizer power times a unit, so all its logarithmic differentials are integral there. Hence every \(J_T\) costs at least \(ds_w\) at this valuation. For *each* admissible \(L',w'\) take a semistable compositum at a place above \(w'\) and restrict this DVR. Its restriction has the required constants and cofinality, and gives the same lower bound in downstairs units. The tensor-map injection and field-generation clauses in lines 79–81 identify \(K'\) with the fraction field of the compositum. Geometric integrality gives the injection for the extensions used in the opposite direction. [Product generic divisor](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L153-L157)

**Upper bounds meet the endpoint.** In a split semistable frame the fixed-field bounds for one factor hold at every valuation. For good reduction take smooth relative coordinates at the centre on the proper model. Their differential frame is a unit relative to the invariant volume, and dividing by the integral coordinate functions only lowers the determinant cost. The nodal case is covered by the semistable charts cited below. In an elliptic ground frame the all-rank dyadic proof gives a determinant of cost at most \(ds_w\) for \(d\ge6\). The ternary supersingular proof needs \(d\ge4\). Ordinary and potentially multiplicative reduction at 2 or 3 and every reduction type at \(p\ge5\) have one-factor covers. At a good prime in its integral invariant frame the bound is zero. The dyadic and ternary estimates exhibit rows at the exact endpoint, including at infinitesimal depths. Equality of an infimum of rational thresholds alone would not justify the rounding at an integral endpoint. [Dyadic rows](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L38-L93) · [All other charts](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L101-L121)

Here are the two descent details needed to use those local theorems in the archive.

1. A finite local semistable extension can be realized as a completion of a finite number-field extension, by approximating a primitive separable polynomial and applying Krasner's lemma. One may also use a global prime-to-\(p\) level extension giving semistability, followed by finite splitting extensions. Choose a scalar at the selected place having the order of the semistable multiplier. Only its order matters.
2. Let \(X/L\) be smooth geometrically integral, \(F=L(X)\), with a nowhere-vanishing top form. An attained determinant bound over the completion \(L_w\) descends to every cofinal \(W\) on \(F\). Quotient its value group by the convex subgroup of infinitesimals relative to \(v_W(\pi_w)\). This gives a rank-one valuation \(v_1\). Its completion \(\widehat F_1\) contains \(L_w\), and its residue field is unchanged, so the residual valuation defining \(W\) also defines a refinement there. Evaluate an affine chart of \(X_{L_w}\) at the given \(F\)-coordinates in \(\widehat F_1\). If the evaluation has zero kernel, restrict the refinement to \(L_w(X)\), take a successful tuple, and approximate its finitely many coefficients in \(L\). Functions, denominators and the nonzero Jacobian are rational expressions in those coefficients. Sufficient rank-one precision preserves their full values, including the endpoint comparison. If the kernel is nonzero, the point lies at the generic point of a proper subvariety over \(L_w\). In characteristic zero it is generically smooth. Choose an equation \(f\) in its ideal with nonzero conormal there and complete \(df\) to a basis by differentials of ground coordinates. The latter span after scalar extension and can be chosen nonzero at the point. Approximate the coefficients of \(f\) in \(L\). Its value tends to zero while its complementary differential minor tends to a nonzero value. The resulting \(d\log f_{\rm approx}\) and the complementary ground logarithms give arbitrarily **negative** rank-one determinant cost. A small ground constant perturbation avoids an identically zero function. This handles valuations evaluating a transcendental coordinate at a \(w\)-adic constant, where simply embedding \(L_w(X)\) in the completion would be incorrect. Conversely restriction of a cofinal valuation from \(L_w(X)\) to \(F\) preserves its comparisons on ground tuples.

For use with finite covers one can include the noncofinal valuations over \(w\) as well. Coarsen by the convex hull of \(v_W(\pi_w)\). The resulting nontrivial valuation is trivial on \(L\) and has proper centre on the smooth proper generic variety. At the generic point of that centre take a transverse parameter of positive coarsened value and complete it to a regular differential frame. The invariant volume is a unit in that frame. Regular complementary functions have nonnegative value. Taking their logarithms gives strictly negative coarsened cost and hence beats every finite constant budget. Thus the archive's cofinality restriction loses no extremizer needed here.

Combining both bounds, the semistable choice realizes the one-factor outer infimum exactly. For \(d\ge6\) the restricted generic DVR supplies the rounded lower bound and the ground tuple supplies the upper bound. In the archive's units,
\[
 \boxed{\quad \operatorname{finLogNorm}(E,w)=s_w\log q_w,\qquad
 N_L(\Omega_d,w)=\lceil d s_w\rceil\log q_w \quad(d\ge6).\quad}
 \tag{2}
\]
A ramified extension is used in the proof of (2). Evaluating its right-hand ground-field norm uses none.

## 2. The first exponent and the global height

For \(d=6\) equality with \(6\,\operatorname{finLogNorm}(E,w)\) is equivalent to \(2\mid n_w\). If \(n_w\) is odd, the fixed finite norm exceeds the target by \((\log q_w)/2\). For \(d=12k\), \(k\ge1\), it always equals the target. In six dimensions the independently defined graded degree \(m\) has cost \(\lceil6m s_w\rceil\log q_w\) for \(\Omega_6^{\otimes m}\). A single good tuple raised to that power suffices, and the component tests every tensor summand. Degree **two** already gives equality after dividing by two. No limiting process is required. The archive's `InLogLattice` has no such \(m\) argument.

There is an exact curve-dependent first exponent. Let \(h_w\) denote the first dimension with an **attained unrounded determinant cover** at cost \(ds_w\), without integrality imposed on that cost. Put \(D=\operatorname{lcm}_w\operatorname{den}(s_w)\), including denominator 1, and \(H=\max_w h_w\). Then
\[
 \boxed{d_1(E/L)=D\left\lceil H/D\right\rceil,\qquad
        \{d\text{ exact everywhere}\}=\{d\ge H: D\mid d\}.}
 \tag{3}
\]
For a single place use just its denominator and \(h_w\). To see the tail property in this formula, one successful one-factor cover splits on all factors. In the supersingular dyadic infinity chart take the two shallowest points after the addition changes. Given any successful \(h\)-block with \(h\ge2\), include those points in the first \(h\) and append the raw secant residuals of the remaining points. The block triangular determinant costs at most \(hs_w+\sum_{i>h}(s_w-\tau_i)\). With an affine point the pinned affine cover works in every dimension. At 3 retain the shallowest point in the block and append the abscissa differences. The other charts already split. These arguments prove persistence of *attainment*. The denominator condition now follows from the generic DVR. Good primes contribute \(h_w=D_w=1\) in a minimal frame. All but finitely many \(s_w\) vanish in any fixed rational frame.

For precision, (3) need not use an unknown local numerical slope in any test below six. Here is an alternative algebraic criterion for the exceptional small powers. For \(ds_w=a/b\) in lowest terms choose a local ground uniformizer \(\pi\). In \(F\) form the \(\mathcal O_{L,w}\)-algebra generated by the elements \(j_T=\pi^{-a}J_T^b\) for nonzero rational log determinants. The cost is attained exactly when
\[
                     1\in(\pi,\ j_T\text{ for all }T).
 \tag{4}
\]
A proper ideal is contained in a maximal ideal. A valuation ring of \(F\) dominating the resulting local domain (extend from its fraction field if necessary) has all the indicated elements in its maximal ideal, and induces \(w\) on the constants. Conversely any failing valuation makes this ideal proper. Noncofinal valuations were disposed of in §1. A successful identity (4) uses only finitely many determinants. This gives an exact alternative to (3): test only the multiples of \(D\) below 6, then include \(D\lceil6/D\rceil\). The paper does not give a coefficient-only lookup for \(h_w\) on arbitrary ramified number fields. Substituting 6 for every individual \(h_w\), or using the denominator alone, can both give the wrong minimum. A least dimension that works for **all larger** integers at literal degree one exists only when \(D=1\). As a single exponent valid for **every** \(E/L\), 12 is minimal. Already one potentially good place of discriminant order 7 forces \(12\mid d\). The mixed curve in §4 independently forces this divisibility over \(\mathbb Q\).

At an embedding \(s:L\hookrightarrow\mathbb C\) use the product affine ring, the concatenated transcendence coordinates and the product coefficient. Each fibre of ring homomorphisms in `archSqNorm` is a Cartesian product. The sum of squared absolute coefficients factors. Outside a proper algebraic subset each map is finite étale and the coefficient values are locally analytic on its sheets, so the densities are measurable up to a null set. Tonelli with product planar Lebesgue measure gives exactly
\[
                      \operatorname{archSqNorm}(\Omega_d,s)
                        =\operatorname{archSqNorm}(\omega,s)^d .
\]
For any other chart representing the same volume use the change-of-variables formula off the branch, pole and chart-complement loci. Those analytic subsets have zero area. The invariant volumes here have finite positive mass. No factorial or extra factor for a complex place enters. Each embedding occurs in the archive sum. [Squared mass](../../statements_only/statements_only/LangSilvermanConjecture.lean#L17-L35)

Let \(h_L^{\rm fix}\) use \(N_L\) in the positive-minus-negative finite sum and the unchanged embedding term. Invariant differentials and good reduction spread out away from finitely many places, so these sums are finite. Including the **minus** sign at archive line 91 gives
\[
 \begin{split}
 h_L^{\rm fix}(E^6)&=6\,\operatorname{relFaltingsHeight}(E)
                      -\tfrac12\sum_{n_w\ {\rm odd}}\log q_w,\\
 h_L^{\rm fix}(E^{12})&=12\,\operatorname{relFaltingsHeight}(E).
 \end{split}
 \tag{5}
\]
Thus computing \(h_L^{\rm fix}(E^{12})/12\) uses no extension quantifier. For the absolute stable Faltings height divide also by \([L:\mathbb Q]\) in the invariant metric \(i\,\omega\wedge\bar\omega/2\); conventions rescaling that metric add their usual constant. In the semistable frame the finite term is the Arakelov degree calculation with the lattice of scalars taking \(\omega\) to integral invariant forms. The product formula \(\sum_w v_w(\lambda)\log q_w=\sum_s\log|s(\lambda)|\) cancels the change of rational differential in (5). The field-degree divisions in `HeightConjecture` are explicit. This comparison does not establish the separate universal height bounds in that file. [Relative height](../../statements_only/statements_only/LangSilvermanConjecture.lean#L86-L91) · [Multipliers, arithmetic and archimedean normalizations](../../statements_only/statements_only/HeightConjecture.lean#L185-L199) · [Stable-height predicates](../../statements_only/statements_only/HeightConjecture.lean#L279-L297)

**Abelian varieties.** For \(A/L\) with nonzero invariant top volume, use \(s_w=v_{w'}(u)/e(w'/w)\) where \(u\Omega\) generates the semistable Néron determinant line. Use a local threshold \(h'_w\) supplied by the attained all-abelian theorem. The separation and retained-block estimate proves an actual nonpositive excess at \(d\ge h'_w\), also in wild mixed reduction. The completion descent and generic-component lower bound of §1 apply in arbitrary dimension. Hence \(N_L(A^d,w)=\lceil ds_w\rceil\log q_w\) for \(d\ge h'_w\), and the stable one-factor norm is \(s_w\log q_w\). Let \(D_A=\operatorname{lcm}_w\operatorname{den}(s_w)\), \(H_A=\max_w h'_w\); the good integral places have threshold 1. Every multiple of \(D_A\) at least \(H_A\) gives the exact global identity. A chosen threshold \(H_A\) by itself need not clear the denominators. The cited theorem gives existence for each variety, without a universal numerical exponent 12 or a sharp least dimension for all \(g\). [All-abelian statement](../wave-17/astra_w17_nonabelian_parshin_bmy_and_all_abelian_stabilization.md#L117-L124) · [Attained determinant bound](../wave-17/astra_w17_nonabelian_parshin_bmy_and_all_abelian_stabilization.md#L154-L175)

## 3. All coefficient strata at six and twelve

The table entries are exponents of the **inverse** witness scalar. Each group of labels lists every member with the indicated drop \(n_w\). In the sixfold column, the exact stable target before rounding is \(n_w/2\). The 26 and 12 coefficient strata are the classifications over \(\mathbb Q_2\) and \(\mathbb Q_3\); equation (2) also covers arbitrary \(L_w\) without imposing those rational coefficient classifications. [Dyadic tables](../wave-17/astra_w17_complete_dyadic_p2_classification.md#L24-L64) · [Ternary normal forms and exact discriminants](../wave-17/astra_w17_p3_wild_and_basechange_towers.md#L56-L89)

| Dyadic coefficient classes | \(n_w\) | \(k_6\) | \(k_{12}\) |
|---|---:|---:|---:|
| II-m1, III-m1, IV | 4 | 2 | 4 |
| II-p2, II-qL, III-l1 | 6 | 3 | 6 |
| II-qH | 7 | 4 | 7 |
| III-m2, I0-m2, I1, IV* | 8 | 4 | 8 |
| III-deep, I0-l1 | 9 | 5 | 9 |
| I0-deep, IIIs-l1 | 10 | 5 | 10 |
| IIs-l1 | 11 | 6 | 11 |
| I2-m3, I3, IIIs-m3, IIs-m3 | 12 | 6 | 12 |
| I2-deep | 13 | 7 | 13 |
| IIIs-l2, IIs-deep | 14 | 7 | 14 |
| IIIs-deep | 15 | 8 | 15 |
| star-l1, index \(j_*\ge2\) | \(\min(j_*+8,12)\) | \(\lceil n_w/2\rceil\) | \(n_w\) |
| star-deep, index \(j_*\ge4\) | \(\min(j_*+10,18)\) | \(\lceil n_w/2\rceil\) | \(n_w\) |

The first indexed family rounds up at index 3 alone. The second rounds up at indices 5 and 7 alone. The constant tails follow from \(v_2(c_4)=4,6\), respectively. Using the raw minimal discriminant order in those tails would give spurious growth with the star index.

| Ternary wild type, in Swan order 1, 2, 3 | \(n_w=k_{12}\) | \(k_6\) |
|---|---|---|
| II | 3, 4, 5 | 2, 2, 3 |
| IV | 5, 6, 7 | 3, 3, 4 |
| IV* | 9, 10, 11 | 5, 5, 6 |
| II* | 11, 12, 13 | 6, 6, 7 |

In a minimal frame good and multiplicative fibres both have \(n_w=0\), even for arbitrarily large multiplicative discriminant. For \(p\ge5\) the potentially good additive drops for II, III, IV, I0*, IV*, III*, II* are \(2,3,4,6,8,9,10\). Every potentially multiplicative \(I_n^*\) has drop 6. Only III and III* round at six. At 3 the tame additive rows III and III* have drops 3 and 9, and the \(I_0^*,I_n^*\) quadratic semistable twists have drop 6. The tame dyadic IV and IV* are already included above. The verifier derives all twelve wild ternary orders on representatives from the discriminant polynomial and checks the complete cylinders against the pinned normal-form theorem. It evaluates both unbounded dyadic tails symbolically.

## 4. One ground-field witness family at every finite prime

For any elliptic curve over \(\mathbb Q\), take a rational Weierstrass equation and its invariant differential, allowing a rational rescaling. Outside a finite set one can use a smooth integral short equation and the split coordinate tests \(x,y\). At each of the remaining primes §1 gives a tuple at the exact determinant bound in dimension twelve for **every** extending valuation. A finite list suffices there. In the compact constructible space of valuation rings over the specified constant valuation, the test \(v(J_T)\le a/b\) is clopen, by membership of \(\pi^a/J_T^b\). Compactness follows from the closed valuation-ring axioms in \(\{0,1\}^{F}\); fixing the intersection with the ground field is closed. The argument at noncofinal centres in §1 permits use of this compact space. Take the union of these finitely many lists and the good-prime tests. Use
\[
                      c_{12}=\prod_p p^{-n_p}.
\]
At each \(W\) the selected coefficient is \(1/(c_{12}J_T)\in W\). This is precisely the archive quantifier order. Neither the chosen tuple nor its coefficient must work at all valuations. No extra prime is charged for poles of unused tuples. The identical construction in dimension six, tensor degree two, uses \(\Omega_6^{\otimes2}\), the same scalar and \(J_T^2\).

Over a general number field the local heights still glue by the sum in (5). A **single scalar** at twelve with the optimal order at *all* places exists precisely when the ideal
\[
                   (\Delta_\omega)^{-1}\,\mathfrak d(j),\qquad
                   \mathfrak d(j)=\prod_w\mathfrak p_w^{\max(0,-v_w(j))}
\]
is principal. This is a genuine distinction. In \(L=\mathbb Q(\sqrt{-5})\) take \(j=(1+\sqrt{-5})/2\) and an elliptic curve with this invariant. The prime over 2 is ramified of norm 2. The numerator has norm 6 and order 1 there, so the denominator ideal is that prime. The norm equation \(a^2+5b^2=2\) has no integral solution, proving nonprincipality. Thus a global form and even an exact height identity need not supply a global scalar. All functions in the local determinant menus are still rational over \(L\).

### Explicit rational covers for the four curves

Use \(y^2=x^3+A x+B\), \(\omega=dx/(2y)\), \(V=3x^2+A\), and \(\psi=3x^4+6Ax^2+12Bx-A^2\). The following is a single finite prescription, including all index choices. `--cover E23 --dimension 12` on the verifier emits its entire function pool. Take all \(d\)-tuples from the pool with nonzero determinant. Repeated or constant functions cannot contribute. The pool has 882 descriptors at \(d=6\) and 6,948 at \(d=12\); this encoding avoids listing their combinatorially many wedges.

- Include \(x,y,V,\psi,C_2=3x,C_4=3x^2+A,C_6=y^2\) on every point.
- For each ordered pair \(P_k,P_j\), include \(x_j-x_k\) and \(\mathrm{Tangent}(P_k,P_j)=y_j-y_k-(V_k/2y_k)(x_j-x_k)\).
- For every anchor \(P=P_k\), choose \(Q=P_j\) or \(P_j+P_k\), \(j\ne k\). Write \(r=x(P),h=y(P),R=x(Q)-r,M=(y(Q)-h)/R\). Include
\[
 b_1=2M,\quad b_2=3r-M^2,\quad b_3=2h,\quad
 b_4=A+3r^2-2Mh,\quad R .
\]
  For \(i\ne j,k\), \(S=P_i\) or \(P_i+P_k\), include \(\mathrm{Secant}(P,Q,S)=y(S)-h-M(x(S)-r)\). Addition on a short equation uses \(x(P+Q)=M^2-x(P)-x(Q)\), \(y(P+Q)=M(x(P)-x(P+Q))-y(P)\). These equations define rational functions on the product function field, also when a particular specialization has coincident abscissas.

At 2 all four curves have potentially good supersingular reduction. With an affine point on a good model, use its tangent residual for the infinity points and \(\psi\) on the affine points. In the invariant frame \(D\psi=3(2y)^3\), with the transformed good \(2Y+a_1X+a_3\) a unit on the affine chart. When all points go to infinity, choose the shallowest anchor and add it once to points with cancelling leading parameter at that same depth. Reorder. The two anchor rows selected from \(b_1,b_2,b_3,b_4,R\) have excess at most \(2\sigma+2t\) for the two smallest depths \(\sigma\le t\). The complementary secant rows save \(\sum_{i\ge3}\tau_i\ge(d-2)t\). The change of point coordinates preserves invariant volume up to sign. All selected rows are contained in the displayed pool. The symbolic frame change and the bounds on both extreme rays of the depth cone are checked by the verifier. [Dyadic determinant and unit minor](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L38-L93)

At 3 on the supersingular good model the completed ordinate derivative is a unit at affine points. Use \(y_j\) there, and relative abscissa differences for the other points. With all points at infinity the \(C_i\) at the shallowest one contain a row of excess at most \(3\sigma\). In the good chart \(dC_6-XdC_4+X^2dC_2=a_4\,dX\), with \(a_4\) a unit. Each remaining abscissa difference saves at least its formal depth, proving the bound for all \(d\ge4\). The three raw translated coefficients above are constant multiples of the good ones. At a tame additive prime \(p\ge5\) scale the coordinates to the good or nodal short model. The logarithms of \(x,y,V\) survive constant scaling. At an ordinary double point \(D(2Y)=2V'\) and \(D V'=6X(2Y)\) have unit off-diagonal matrix at the node. At a smooth affine point at least one partial is a unit. At infinity \(D\log X\) has negative cost. In particular this covers the multiplicative prime 23, including valuations centred at its node. At every other odd good prime \(\operatorname{Res}(x^3+Ax+B,3x^2+A)=-\Delta/16\) is a unit, so the \(x,y\) tests cover the entire affine fibre; \(x\) covers infinity. This checks all good primes by one resultant, without a cutoff on \(p\). [Ternary and tame proof](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L101-L121)

| Curve, given by \((A,B)\) | Minimal discriminant | Drops at bad places | Single scalar at twelve | First globally exact \(d\) |
|---|---|---|---:|---:|
| \(E_1=(-1,0)\) | \(2^6\) | \(2:6\) | \(1/64\) | 6 |
| \(E_0=(-2,0)\) | \(2^9\) | \(2:9\) | \(1/512\) | 8 |
| \(E_{2,3}=(-6,0)\) | \(2^9 3^3\) | \(2:9,\ 3:3\) | \(1/13824\) | 8 |
| \(E_{\rm mix}=(-150,375)\) | \(2^4 3^3 5^6 23\) | \(2:4,\ 3:3,\ 5:6,\ 23:0\) | \(1/6750000\) | 12 |

Every listed discriminant order is below 12, so these frames are minimal. In the first three curves \(j=1728\). Their dyadic wild group is quaternion, with a strictly positive small-depth lower defect in dimensions 2 through 5. For \(E_0\), the fourfold cost is specifically \(49/16>3\). This proves the minima in the first three rows using the denominators, the local lower divisors and (2). At 3 the curve \(E_{2,3}\) has type III and Swan zero: \(v_3(A)=1,B=0\) on the cusp chart. Its sixfold loses \(\tfrac12(\log2+\log3)\) in (5). A quartic twist with \(j=1728\), including \(y^2=x^3-30x\), has potentially good reduction everywhere and cannot give a multiplicative prime. [Quaternion criterion and quartic twists](../wave-17/astra_w17_d0_dyadic_census_and_6p1_lista_closure.md#L65-L75) · [Exact low-dimensional costs](../wave-17/astra_w17_d0_dyadic_census_and_6p1_lista_closure.md#L105-L119)

The last curve is the quadratic twist by 5 of \(y^2=x^3-6x+3\). At 2 translate \(y\) by 1. The constant \(374\) has order 1 at the cusp, hence type II and Swan \(4-2=2\) by Ogg. At 3 its constant and linear coefficients both have order 1, giving II and Swan 1. At 5 it is the ramified quadratic twist of good reduction, type \(I_0^*\). At 23 the discriminant has order 1 and \(c_4=7200\) is a unit, giving \(I_1\). The local denominators at 2 and 3 alone force \(12\mid d\). Thus the four-curve test contains simultaneous wild reduction at 2 and 3 as well as genuine tame additive, multiplicative and good cases.

## 5. Which archimedean norm is in the archive?

Scanning all 41 sources finds seven explicit integral sites in five files. The distinctions below matter when passing to the cusp.

| Definition and occurrences | Quantity at an infinite place |
|---|---|
| `archSqNorm`, Lang–Silverman 30–35 and Height 30–35 | Sheet sum of \(\lvert c\rvert^2\) against product planar area. Its positive square root is the volume-form norm. [Lang–Silverman](../../statements_only/statements_only/LangSilvermanConjecture.lean#L30-L35) · [Height](../../statements_only/statements_only/HeightConjecture.lean#L30-L35) |
| `curveArea` and `faltingsHeightInt`, sharp Szpiro 89–95 | \(2\int_{\mathbb C}\lvert 4x^3+b_2x^2+2b_4x+b_6\rvert^{-1}dA\), the same elliptic squared period in Weierstrass coordinates, with sheet degree two. [Sharp Szpiro](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L89-L102) |
| `HasUnitMass`, Sharp Mordell 95–105, and scheme `mass`, Sharp Mordell 426–441 and BMY 83–84 | The intrinsic \(m\)-canonical density \(\lvert s\rvert^{2/m}dA(t)\) for \(s(dt)^m\), summed over sheets. Unit mass is an inequality, with separate normalization of a section in applications. [Laurent version](../../statements_only/statements_only/SharpMordellConjecture.lean#L89-L105) · [Scheme version](../../statements_only/statements_only/SharpMordellConjecture.lean#L421-L441) · [BMY](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L75-L84) |
| `integral` and `wedgeNorm`, BMY 162–167 | Mass of a complex linear combination against \(a\,dA\); infimum over determinant-one changes of basis of the product of the row masses to power \(m/2\). [Determinant metric](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L162-L167) |
| Disc and marked/divisor disc tests in Sharp Mordell | Supremum bound on Laurent coefficients of selected monic functions; marked versions bound evaluations as well. These are expansion and evaluation norms. [Disc](../../statements_only/statements_only/SharpMordellConjecture.lean#L44-L60) · [Marked](../../statements_only/statements_only/SharpMordellConjecture.lean#L144-L158) · [Divisor](../../statements_only/statements_only/SharpMordellConjecture.lean#L178-L193) |
| Scalar, coordinate and polynomial height operations | Vojta uses \(\lvert x\rvert_v^{\mathrm{mult}(v)}\) at infinity and assigns `logNorm` zero there. Effective Subspace uses a coordinate supremum, Effective Ridout a coefficient \(\ell^1\) norm. Other height and size expressions use ordinary absolute values, coefficient bounds, projective/logarithmic heights or moduli of complex numbers. Sharp Szpiro averages \(\log\max(1,\lvert\sigma j\rvert)\) in its naive height. These operations impose no logarithmic decomposition on a holomorphic differential. [Vojta](../../statements_only/statements_only/VojtaConjecture.lean#L69-L85) · [Effective Subspace](../../statements_only/statements_only/EffectiveSubspace.lean#L20-L36) · [Effective Ridout](../../statements_only/statements_only/EffectiveRidout.lean#L16-L34) · [ABC fields](../../statements_only/statements_only/AbcInequalityFields.lean#L14-L24) |

Pure Zilber–Pink forms bound their squared modulus times the absolute Gram determinant to weight \(k\); mixed forms bound the value along automorphism orbits. Bombieri–Lang's hyperbolic chain uses the Poincaré disc length \(\log((1+\lvert a\rvert)/(1-\lvert a\rvert))\). Skolem positivity takes the maximum complex root modulus, and Effective Roth also uses the coefficient \(\ell^1\) size. These are the other analytic size conventions most easily confused with a metric on the elliptic differential. [Pure forms](../../statements_only/statements_only/ZilberPinkConjecture.lean#L53-L60) · [Mixed forms](../../statements_only/statements_only/ZilberPinkConjecture.lean#L213-L224) · [Parallel height-file clauses](../../statements_only/statements_only/ZilberPinkHeights.lean#L49-L56) · [Mixed height-file clause](../../statements_only/statements_only/ZilberPinkHeights.lean#L178-L185) · [Disc length](../../statements_only/statements_only/BombieriLangHeights.lean#L236-L242) · [Root modulus](../../statements_only/statements_only/SkolemPositivity.lean#L78-L82) · [Roth coefficient size](../../statements_only/statements_only/EffectiveRoth.lean#L15-L21)

The only declaration named `IsLogarithmic` is Sharp Mordell 413–414. It quantifies over valuation subrings and represents a tensor as a scalar times a power of one rational logarithm. In `CanonicalLe` it is applied to **finite** places. An archimedean absolute value's closed unit ball is not even a subring, so a valuation subring with that intersection cannot exist; substituting such an absolute value into the implication makes it vacuous. The unqualified `AbcInequality.lean` and `AbsoluteShtukas.lean` requested in the brief are absent. The actual ABC members are Fields, Rationals and Relative. Plain Szpiro defines local discriminant/conductor and its bounds. The elliptic period integral occurs in *sharp* Szpiro. [Actual place quantifiers](../../statements_only/statements_only/SharpMordellConjecture.lean#L407-L441) · [Rational ABC](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L40) · [Relative ABC](../../statements_only/statements_only/AbcInequalityRelative.lean#L14-L26) · [Plain Szpiro](../../statements_only/statements_only/SzpiroConjecture.lean#L39-L63)

**Exact cusp calculation.** Write \(\tau=a+iy\), \(z=u+\tau v\), \(0\le u,v<1\). The Jacobian of \((u,v)\mapsto(u+av,yv)\) is \(y\). With the marked period \(1\), the squared mass of \(dz\) is \(y\). For \(m>0\) the archive density of \((dz)^m\) is again \(dA(z)\) and its mass is \(y\). On the unmarked compact elliptic curve every holomorphic \(m\)-differential is \(c(dz)^m\); a coefficient normalization \(c=1\), or unit coefficient at a marked evaluation point with no poles allowed, leaves precisely this section. With the flat metric \(|dz|\), the ordinary coefficient \(L^q\) norm is **exactly \(y^{1/q}\)** for all \(q>0\), including \(q<1\) as a quasi-norm. The raw \(q\)-th mass is \(y\). Only the exponent \(2/m\) on an \(m\)-differential is the coordinate-invariant density used in the archive. At \(q=2\) the period norm is \(\sqrt y\) with no additional factor.

The proposed infimum over exact expressions \(dz=\sum a_j\,df_j/f_j\) gives a different, sharp answer if its coefficients are constants or globally bounded meromorphic functions. Bounded meromorphic functions on a compact curve are constant. At each point the residue of the sum is \(\sum_j a_j\operatorname{ord}_P(f_j)\). Holomorphy puts \(a\) in the complex kernel of a finite **integer** divisor matrix. That kernel is spanned by rational relations. After clearing denominators each yields \(\prod f_j^{b_j}\) with zero divisor, hence a constant, and \(\sum b_j\,d\log f_j=0\). Consequently every holomorphic sum of that kind is zero. For \(dz\ne0\) the feasible set is empty at **every** \(\tau\); its infimum in the extended reals is \(+\infty\). Dropping the prescribed form and minimizing an unnormalized mass would instead allow zero. No archive definition assigns a finite archimedean `IsLogarithmic` extremum of this kind.

For the marked rational three-point problem SI-10 imposes a different space of sections and a monic evaluation. With \(L_0=\log(H/\delta)\), its stable monic mass lies between \(2\pi(1+L_0)\) and \(72\pi e(1+L_0)\), and the optimized log evaluation is \(\log H-\frac12\log(1+L_0)+O(1)\). The compact elliptic period calculation has no analogue of that additional marked-point loss. [SI-10 bounds and normalization](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L228-L242)

## 6. Landau and the stabilized powers

Write \(a(U)=\langle U,1\rangle\), \(P U=U-a(U)1\) and \(b(U)=\sum_\chi n_\chi\langle U,\chi\rangle\). The vector order below is trivial-first, followed by \(3a,3b,4,5\) in \(A_5\); \(2a,2b,3a,3b,4o,4s,5,6s\) in \(2.A_5\); and \(\mathrm{sgn},4+,4-,5+,5-,6\) in \(S_5\). Use the raw inductions \(I(H,\theta)\), including every subgroup and every linear character, with their trivial coordinates intact. At a regular point of the base zeta the pole tests are \(b(I)\ge0\). In the examples \(n_1=0\). The full entire-Hecke certificates at \(d\ge d_0\) express a positive integral multiple of \(P(\rho^{\otimes d})\) as a positive integral sum of nontrivial Hecke inductions. Thus \(b(P(\rho^{\otimes d}))\ge0\) for the **entire infinite family**, including stabilized reducible representations. Its divisor identity is exact. The geometric dimension 6 has no role in these analytic cutoffs. [Stabilization proof](astra_w19_universal_analytic_tensor_stabilization.md#L43-L72) · [Sharp thresholds](astra_w19_universal_analytic_tensor_stabilization.md#L110-L145)

| Target | One order vector \(n\) | Distinct raw columns | Bound \(C\) used below |
|---|---|---:|---:|
| \(A_5,\ 3a\) | \((0,-1,1,1,0)\) | 17 | 6 |
| \(2.A_5,\ 2a\) | \((0,-1,0,0,0,0,1,0,0)\) | 32 | 3 |
| \(S_5,\ 4-\) | \((0,1,0,-1,0,0,1)\) | 43 | 5 |
| \(S_5,\ 5+\) | \((0,1,1,0,-1,1,0)\) | 43 | 7 |

Swap \(a,b\) for the conjugate-over-the-character-field icosahedral partner. These irreps are individually self-dual. Complex conjugation of the **values** does not equate the orders of the two distinct real-valued triplets or doublets. Over \(\mathbb Q\) the usual base zeta has no real zero in \((0,1)\), by its alternating eta series. The \(S_5\) permutation characters \(1+4+\) and \(1+5-\) therefore protect those individual factors on that interval. The sign and 6 are monomial. The two remaining \(S_5\) rows above pass every monomial test. [Pinned real-interval analysis](astra_w19_universal_analytic_tensor_stabilization.md#L147-L174)

The checker constructs the full subgroup-linear induction columns by Frobenius reciprocity and tests each scalar product. It also checks infinite irreducible power tails separately. For the fusion matrix \(M_\rho\), the first entry of \(M_\rho^d n\) is the tested order. Once the whole vector is nonnegative all subsequent vectors are, since \(M_\rho\) has nonnegative entries. Linear twists are periodic. In particular this checks every exponent from 4 for the \(A_5\) triplets and from 12 for the spin doublets.

**What real positivity actually bounds.** For \(U=V\otimes\bar V\), the unramified coefficient of the logarithmic Euler series at a prime power is \(|\chi_V(g^k)|^2/k\). For \(U=I(H,1)\) it is the number of fixed cosets divided by \(k\). Averaging over inertia gives the same nonnegativity at ramified primes. On the real axis of absolute convergence these are strong constraints. Landau's theorem locates a singularity at the finite abscissa of convergence of a series with nonnegative coefficients. Here \(a(U)=\dim\operatorname{End}_G V>0\) for \(V\ne0\), and \(a(I(H,1))=1\). The pole at 1 already supplies that singularity for the logarithm. Analytically continuing the log across its first singularity does not continue the nonnegative Dirichlet series. In particular Landau gives no rule \(b(V\otimes\bar V)\ge0\) at an arbitrary interior real point. The exception \(V=0\) gives the constant function 1.

### A discrete Euler-product countermodel at a prescribed real point

Here is an explicit meromorphic system with ordinary Euler products over the rational primes, exact conjugation and functional equations, all the required log coefficients nonnegative, and a real pole. Its trivial function \(Z\) is specified below. Its Euler factors and degrees are synthetic. In the next construction \(Z\) can even be a number-field zeta.

For any of the four rows define \(M_{ij}=b(\chi_i\bar\chi_j)\). It is real symmetric. For \(V=\sum x_i\chi_i\), \(a(V\bar V)=\sum x_i^2\), \(b(V\bar V)=x^tMx\). The maximum absolute row sum bounds \(|b(V\bar V)|/a(V\bar V)\) for every nonzero \(V\), by \(2|x_ix_j|\le x_i^2+x_j^2\). Increase the bound if necessary to cover all \(|b(I(H,1))|\). This gives exactly the displayed \(C\). Thus the prime-side check covers arbitrary multiplicities, including the trivial summand of \(V\).

Put \(p=257\), \(B(s)=(1-p^{3/2-3s})^2\), and
\[
 Z(s)=\prod_{j=0}^{2}\zeta(3s-j)
               \prod_{q=2,3}(1-q^{1-3s})(1-q^{2-3s}),\qquad
 L_U(s)=Z(s)^{a(U)} B(s)^{b(U)}.                                  \tag{6}
\]
All Euler products converge absolutely for \(\Re s>1\). The only pole of the finite \(Z\) is simple at 1. It is regular and nonzero at \(1/2\), since \(\zeta(3/2),\zeta(1/2),\zeta(-1/2)\) are. Complete each zeta with the usual \(\pi^{-z/2}\Gamma(z/2)\); the three completed factors permute under \(s\mapsto1-s\). At \(1/3\) and \(2/3\) their two completed poles cancel against the two local corrections. Each reciprocal polynomial \(D_q(z)=(1-qz)(1-q^2z)\) satisfies \(D_q(z)=q^3z^2 D_q(1/(q^3z))\) for \(z=q^{-3s}\). A real exponential conductor factor makes it symmetric. Likewise the centered completion of \(1-p^{3/2-3s}\) is odd, so its square has root number \(+1\). All completed \(L_U\) satisfy the reflection and conjugation laws. Squaring avoids a spurious odd order at a self-dual point with positive root number.

At a prime \(\ell\) the only supported powers have degree \(3k\). The coefficient of \(\ell^{-3ks}\) in \(k\log Z\) is \(1+\ell^k+\ell^{2k}\) except at 2 and 3, where it is 1. At \(p\) the change in \(k\log L_U\) is \(-2b(U)p^{3k/2}\). For both positive-log families it is dominated by \(a(U)p^{2k}\), since \(\sqrt{257}>16>2C\). Thus each required Dirichlet coefficient is nonnegative, including *every* prime power. Each monomial composite is regular outside the allowed trivial pole, by \(b(I)\ge0\). Each stabilized \(F_d=B^{b(P\rho^{\otimes d})}\) is entire. The target has a genuine double pole at \(1/2\), with the full vector \(2n\) there.

The same construction puts a simple real pole at **any prescribed** \(\beta\in(0,1)\setminus\{1/2\}\) and at \(1-\beta\). Choose an integer \(m\) with \(m\min(\beta,1-\beta)>1\) and \(m\beta\notin\mathbb Z\). Use \(\prod_{j=0}^{m-1}\zeta(ms-j)\) in \(Z\). For each pair \(l,m-l\), \(1\le l<m/2\), use \((1-q^{l-ms})(1-q^{m-l-ms})\) at **two distinct fresh primes**. For \(l=m/2\) use one factor at each of two fresh primes. This removes the two completed poles at each interior grid point. At every correction prime its subtracted coefficients already occur in \(\sum_{j=0}^{m-1}q^{jk}\). Take \(B=(1-p^{m(\beta-s)})(1-p^{m(1-\beta-s)})\) at a fresh prime so large that \(p^{m-1-m\max(\beta,1-\beta)}>2C\). The same inequality gives prime-by-prime positivity. The synthetic base is nonzero at the two prescribed real points, since all the real zeta arguments there are nonintegral and none is a real zeta zero. The exponents and conductor corrections are reciprocal. These models also have vertical translates of the poles of the target Euler polynomial. Section 7 gives an isolated pair in the spectral category.

### A countermodel with an arithmetic trivial factor

There is a second, ordinary Euler-product construction in which \(L_1=\zeta_K\) for a genuine number field and every finite coefficient in (6) is replaced by standard Hecke data. It shows why the real-axis obstruction is not an artifact of the large prime parameters in (6). The functions indexed by test characters are still pseudo-Artin functions for the *tested* group.

Take the compositum \(M\) of the splitting fields of \(X^4-2X^2+b\) for \(b=7,11,39,47\). Each group embeds in \(D_4\), the dihedral group of order eight, by permuting the two pairs of opposite roots. Its quotient given by \(\sqrt b,\sqrt{1-b}\) has order four. These are the two quadratic sign characters of the full signed permutation group on two pairs. Its Frattini subgroup is its order-two centre, so surjection on that quotient forces the full group \(D_4\). The eight quadratic squareclasses are independent, as the verifier checks for all 255 nonempty products. Intersections in successive composita are Galois of 2-power degree, and a nontrivial one would contain a common quadratic field. Hence \(H=\operatorname{Gal}(M/\mathbb Q)=D_4^4\). Let \(K=M^{Z(H)}\), and \(\tau\) be the external tensor product of the four faithful planar doublets. Each is induced from a nontrivial quartic character of its rotation subgroup. Thus \(\tau\) is a genuine nontrivial monomial irrep, with entire Hecke function \(H_\tau\). Its real character vanishes off \(Z(H)\) and is \(\pm16\) on it. The permutation character of \(K\) is 256 there and zero elsewhere.

Choose a nonreal nontrivial zero \(\beta+iT\) of \(H_\tau\), \(T>0\), for instance the least positive ordinate with ties resolved by least real part. Such zeros exist by the Hecke zero-counting formula and nonvanishing on \(\Re s=1\). Use
\[
 Z=\zeta_K,\qquad B(s)=H_\tau(s+iT)H_\tau(s-iT),\qquad L_U=Z^{a(U)}B^{b(U)}.
 \tag{7}
\]
Then \(B\) is entire, has a real zero at \(\beta\), and its completion is self-dual by the functional equation. For every rational prime and power \(k\), let \(A_{p,k}\) be the Frobenius trace for the permutation character on inertia invariants. The trace for \(\tau\) has absolute value at most \(A_{p,k}/16\), by averaging the pointwise character bound over the inertia coset. The two shifts multiply this latter trace by \(2\cos(kT\log p)\). Thus every required coefficient of \(k\log L_U\) is at least \(A_{p,k}(a(U)-2|b(U)|/16)\ge0\). This includes ramified primes. All protected monomial products and all stabilized powers have the required analytic continuation. The target is \(1/B\) and has a genuine pole. The absolute location of \(\beta\) is implicit in a specified classical Hecke zero; (6) gave explicit locations. Under GRH for this \(\zeta_K\) and \(H_\tau\), their completed nontrivial zeros and the shifted zeros all lie on the critical line. Then (7) also passes every Weil test for the protected functions, including the trivial one. This last ordinary Euler-product realization of *joint* Weil positivity is conditional. The next zero-spectrum construction is unconditional.

The constructions leave the finite Euler factors of a prescribed \(G\)-extension unconstrained. Insisting that every induced function coincide with the actual Hecke function of its prescribed intermediate field at every prime changes the problem: Brauer induction then fixes each individual \(L_\chi\) as a meromorphic function. An arithmetic example with a genuine pole would be a counterexample to Artin. The archive requires precisely the local Frobenius determinants on inertia invariants. [Literal analytic target](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L51)

## 7. Weil positivity locates every surviving pole

Use the completed nontrivial divisor, with endpoint pole terms moved to the usual explicit-formula side. For a compactly supported smooth test \(h\) in log coordinates set \(H(z)=\int h(u)e^{(z-1/2)u}du\). On an autocorrelation the zero term is
\[
           W(h*\widetilde h)=\sum_z m_z H(z)\overline{H(1-\bar z)}.
 \tag{8}
\]
For a zero on the line this is \(m_z|H(z)|^2\). At a reflected off-line pair the two evaluations are distinct; equal positive multiplicities give an indefinite two-by-two block. Functional equations reflect around \(1/2\), and conjugation reflects around the real axis. A self-dual nonreal off-line point normally belongs to a quartet.

**Why infinitely many other zeros cannot repair an off-line point.** For a tested completed function with the usual strip and zero counting bounds, translate \(h\) by \(x\) in one slot of (8), and call the resulting cross form \(g(x)\). Positivity and Cauchy–Schwarz give \(|g(x)|\le g(0)\), since simultaneous translation leaves the diagonal unchanged. Writing \(c_z=m_zH(z)\overline{H(1-\bar z)}\), the zero expansion of \(g(x)\) is \(\sum c_z e^{(z-1/2)x}\). The \(c_z\) are absolutely summable by smoothness and vertical zero counting. Its one-sided Laplace transform is holomorphic on \(\Re u>0\). On \(\Re u>1/2\) it equals \(\sum c_z/(u-z+1/2)\); the latter continues meromorphically by normal convergence away from its discrete poles. Choose \(h\) with both evaluations nonzero at a chosen point. A nonzero net order with \(\Re z>1/2\) would give a pole of this holomorphic transform. Reflection treats the other side. On the line the positive-type distribution has nonnegative spectral weights, by Fourier uniqueness or by localizing a Fourier test at the chosen ordinate. Conversely a nonnegative discrete spectrum on the line makes (8) positive for all tests. This is the zero-side content of Weil's criterion, conditional as a premise for genuine Hecke zeros. Entireness alone does not supply it.

Apply this to every monomial. At any off-line interior \(z\) the order vector \(v\), including its trivial coordinate, satisfies \(I(H,\theta)\cdot v=0\) for every column. These columns span by Brauer induction; the verifier independently obtains ranks \(5,7,9\) for \(A_5,S_5,2.A_5\). Thus **every irreducible order is zero** there. This also excludes a real pole at any \(\beta\ne1/2\) once full Weil positivity is imposed. No finite or infinite ratio of on-line compensators can rescue such a pole. The stabilized tensors add no further condition at that point. Conditional on GRH for all monomial Hecke functions, Weil positivity of any of the cone-certified \(F_d\) follows by taking the positive multiple of its divisor supplied by the Hecke certificate.

**An isolated critical-line pole pair, with the exact positive spectrum.** Fix \(t>0\), for example \(t=1\), \(z_\pm=1/2\pm it\), and \(P_t(s)=(s-1/2)^2+t^2\). The following completed pseudo-system is explicit:
\[
 \mathcal L_U(s)=\frac{P_t(s)^{\,b(U)}}{[s(s-1)]^{a(U)}} .
 \tag{9}
\]
It has the exact direct-sum and reduced-tensor divisor laws and both symmetries. There is one simple pole at **each** of \(z_+,z_-\) in the target, and no other target pole. A tested monomial has the nonnegative order \(b(I)\) at both points. The trivial zeta has the usual two completed endpoint poles. Each reduced stabilized tensor has the polynomial \(P_t^{b(P\rho^{\otimes d})}\). For *every* test and *all* those functions the entire nontrivial Weil form is
\[
                 b(U)\bigl(|H(z_+)|^2+|H(z_-)|^2\bigr)\ge0 .
\]
In particular zero weights give the zero quadratic form. Replacing the pair by \(P_0\) gives the central double-pole version with positive root numbers. Additional effective line spectra can be superposed with additive multiplicities if desired. No such background is needed for (9).

For an explicit formula with a positive Landau side in the same **spectral** model, take \(X=6\) and define the right-half-plane functions by
\[
 \log L_U^*(s)=\int_X^\infty e^{-sx}
          \{a(U)e^x-2b(U)e^{x/2}\cos(tx)\}\,\frac{dx}{x}.
 \tag{10}
\]
The log density is nonnegative for every positive-log family by \(2C<16<e^3\). Its derivative is an explicit Laplace transform. Replacing the lower limit by zero in the logarithmic **derivative** gives the logarithmic derivative of \(P_t^b/(s-1)^a\), with the same sign convention on both sides. The subtracted finite-interval transform is entire, so integration gives \(L_U^*=e^{G_U(s)}P_t^b/(s-1)^a\) for an entire \(G_U\) additive in \(U\). The exact completion by \(e^{-G_U(s)}s^{-a}\) gives (9). This realizes the finite meromorphic divisor, the positive pole-free half-plane log measures, the reflection and the complete Weil forms simultaneously. The measure in (10) is continuous. It admits the following further realization with ordinary Euler factors at the rational primes.

### One unconditional Euler product with the isolated pair and both positivity tests

For each integer \(j\ge6\) take a positive quadrature rule on \([j,j+1]\) with nodes \(x_p=\log p\) and weights \(w_p\) of sum 1. The same rule is used for **every** representation. In the first block take \(p=449,659,997\) with the weights obtained by integrating their quadratic Lagrange basis. For example, writing \(u_i=\log p_i-6\), the \(i\)-th weight is
\[
 \frac{1/3-(u_k+u_l)/2+u_ku_l}{(u_i-u_k)(u_i-u_l)},\qquad \{i,k,l\}=\{1,2,3\}.
\]
The verifier certifies the brackets \((.10,.12),(.48,.51),(.90,.91)\) for these three \(u_i\) using rational Taylor bounds. The numerator signs are \(+,-,+\) throughout these boxes and the weights are positive. All three moment identities hold symbolically.

In each subsequent block let \(\delta_j\) be the maximum distance to the nearest prime node in that block. Use the largest integer \(1\le n\le j\) with \(\delta_j\le1/(64n^4)\), or use degree zero if there is none. There is a prime in each block by Bertrand's theorem. Choose the unique minimum-Euclidean-norm nonnegative weight vector matching the first \(n+1\) moments of Lebesgue measure, including the constant. This is a finite specification entirely in terms of the primes. Its feasibility, including for arbitrarily large \(j\), follows from two classical estimates:

- For a real polynomial \(P\) of degree \(n\) on a unit interval, Markov's inequality gives \(\|P'\|_\infty\le2n^2\|P\|_\infty\). If \(P\ge0\) at all nodes and \(\|P\|_\infty=1\), the minimum is at least \(-2n^2\delta_j\). Hence \(P\) attains \(+1\), and \(P\ge1/2\) on an interval of length at least \(1/(4n^2)\). Its integral is at least \(1/(8n^2)-2n^2\delta_j>0\). Finite cone separation puts the Lebesgue moment vector in the cone of the evaluation vectors. The zeroth moment gives \(\sum w_p=1\).
- The classical prime number theorem with de la Vallée Poussin remainder \(\pi(x)=\operatorname{Li}(x)+O(xe^{-c\sqrt{\log x}})\) guarantees a prime in every subinterval of these blocks of log length \(j^{-6}\) for sufficiently large \(j\). Apply the formula at both endpoints; the main difference is \(\gg e^j/j^7\). A grid inside the block also gives the endpoint covering bound \(\delta_j=O(j^{-6})\). Consequently the chosen degree is **exactly \(j\)** eventually. Only the existence of that tail is needed; the choice of weights makes no appeal to an unknown cutoff. See Montgomery and Vaughan, *Multiplicative Number Theory I*, for the classical prime number theorem with remainder.

Now define ordinary local Euler factors by
\[
 \lambda_{p,U}=\frac{w_p}{\log p}\bigl(a(U)p-2b(U)\sqrt p\cos(t\log p)\bigr),
 \qquad {\cal D}_U(s)=\prod_p \exp\{\lambda_{p,U}p^{-s}\}.                \tag{11}
\]
Use zero weight at all unused primes. This is a normalized ordinary Dirichlet Euler product, absolutely convergent for \(\Re s>1\) by summing the weights blockwise. For **every** permutation induction and \(V\otimes\bar V\), each \(\lambda_{p,U}\ge0\). The prime-power log coefficients for higher powers vanish. This checks coefficientwise Landau positivity on this very system, without a zero hypothesis.

To determine its entire continued divisor, subtract the integral in (10) from \(\log{\cal D}_U\) block by block. On any compact set of \(s\), Taylor-expand \(e^{-s x}\{a e^x-2b e^{x/2}\cos(tx)\}/x\) about \(x=j+1/2\) in the complex \(x\)-disc of radius \(j/2\). The supremum is at most \(e^{Cj}\) there with \(C\) depending only on the compact set and fixed data. On the real unit interval the Taylor error at degree \(j\) is \(O(e^{Cj} j^{-j})\). Positivity and sum one of the weights bound the quadrature error by twice this supremum error since all the polynomial moments match. The errors form a normally convergent series on every compact set of \(s\); the finitely many earlier blocks give entire errors as well. Thus their sum \(E_U(s)\) is entire, real under conjugation and additive in \(U\). It follows that
\[
          {\cal D}_U(s)=e^{E_U(s)+G_U(s)}
                          \frac{P_t(s)^{b(U)}}{(s-1)^{a(U)}}.             \tag{12}
\]
Completing by \(s^{-a(U)}e^{-E_U(s)-G_U(s)}\) gives exactly (9). This proves **on the same functions** a single simple pole pair in the target, absolute Euler convergence, all requested discrete prime-side signs, entirety of every protected reduced tensor, and all the completed Weil inequalities. The trivial finite factor has just its simple pole at 1. The explicit formula can equivalently be read distributionally on compact log tests: the prime measure for the negative logarithmic derivative has atoms \(\lambda_{p,U}\log p\) at \(\log p\). The completion supplies the difference between that measure and the inverse Laplace transform of the rational completed logarithmic derivative in (9). The zero side is exactly (8).

**Analytic boundary.** The local factors in (11) are exponentials and the displayed completion is nonstandard. The arithmetic determinant polynomials, the prescribed Hecke gamma factors and their growth are stronger data. There is a direct reason for this boundary in the model with a *finite full divisor*. A finite-order meromorphic function with a finite full divisor is \(e^{Q(s)}R(s)\) for a polynomial \(Q\) and rational \(R\), by Hadamard factorization. A normalized absolutely convergent ordinary Dirichlet series has exponentially small logarithmic derivative as real \(s\to+\infty\). Since \(Q'+R'/R\) then decays exponentially, first \(Q'=0\), then the rational function \(R'/R=0\). Such a function is constant. Nonconstant functions (12) with this finite full divisor therefore cannot also have the usual finite-order finite parts. This obstruction allows systems with infinitely many other zeros or trivial zeros. Construction (7) gives the separate finite-order, arithmetic-base comparison. Fixing the actual arithmetic inputs still leaves the degree-one Artin question open.

**Sharp compensation.** Count zero multiplicity in the other irreducibles at the *same* point, per unit target pole, and additionally give its dimension-weighted version. The following inequalities are the selected nontrivial raw monomial columns. The right-most number divides weighted positive multiplicity by target dimension. Feasible primal vectors are in §6, with \(n_1=0\). The selected rows also work if a base zeta zero is allowed.

| Target | Compulsory positive compensation for pole order \(u\) | Minimum other zeros / \(u\) | Minimum weighted zeros / \(u\) | Weighted zero/pole ratio |
|---|---|---:|---:|---:|
| \(A_5,\ 3a\) | \(n_{3b}\ge u,\ n_4+n_5\ge u\) | 2 | 7 | \(7/3\) |
| \(2.A_5,\ 2a\) | \(n_{4s}+n_{6s}\ge u\) | 1 | 4 | 2 |
| \(S_5,\ 4-\) | \(n_{\rm sgn}\ge u,\ n_6\ge u\) | 2 | 7 | \(7/4\) |
| \(S_5,\ 5+\) | \(n_{\rm sgn}\ge u,\ n_{5-}\ge u,\ n_{4+}+n_6\ge u\) | 3 | 10 | 2 |

The supports within each row are disjoint. Replacing any other negative order by zero can only help constraints with nonnegative columns, so allowing other poles never lowers these positive-cost bounds. Multiplying the §6 vectors by \(u\) attains them, including every integer \(u\), and the partner calculations are identical. The pair at \(\pm t\) doubles both numerator and denominator. Compensation at another ordinate cannot change a signed atom there. Actual Hecke zero coincidences and their multiplicities are arithmetic data which these tests do not provide.

## Gate C strength ledger

| Canonical anchor | Logical arrow and benchmark | Foundational leverage |
|---|---|---|
| ANCHOR-ABC | ZFC gives the finite-prime gluing and scalar formula on the elliptic inputs. ABC-QUAL-FREY is open here. | Discriminant orders give an exact height normalization; bounding those orders by radicals requires a separate inequality. |
| ANCHOR-AXD | ZFC gives the period norm and the archimedean factor in (5). AXD-DYADIC remains open. | The period is identified in the same metric used by sharp Szpiro; the odd and dyadic parts of modular degrees require additional arithmetic. |
| ANCHOR-ERH | Full monomial Weil positivity implies vanishing of every off-line irreducible order. Its truth for the required arithmetic functions and ERH-F12-SIZE are open. | A bounded translated Weil form detects even one uncompensated off-line atom via a Laplace-transform pole. |
| ANCHOR-ARTIN | ZFC gives narrow impossibility for extraction by the stated zero-spectrum tests at a critical-line point. ARTIN-A5-PAIR for genuine fields remains open. | The full induction matrix fixes the exact compensation cost and its high-power divisors, while prime-node quadrature realizes the same compensated spectrum with positive ordinary Dirichlet log coefficients. |
| ANCHOR-DED | Monomial GRH implies no off-line divisor of the nonnormal quotient; the real \(S_5\) one-constituent conclusions over \(\mathbb Q\) remain valid. DED-A5-RHO4 at complex on-line common zeros stays open. | Raw permutation characters include the base zeta; subtraction must retain its actual order at the point. |
| ANCHOR-GEOM | ZFC gives (2)–(5), including the literal degree-one identity at twelve and the nonprincipal single-scalar obstruction. General conjectural height and period-domain bounds remain open. | Integer scalar orders, exact all-rank log determinants and the sheet-integral metric determine both contributions to the same global height. |

[Canonical six-anchor register](../../STRENGTH_LEDGER.md#L13-L23)

## Universal Dual-List A · Remaining questions and scope

1. For a specified number-field \(G\)-extension, the arithmetic Hecke functions fix their prime side and require actual common zeros for cancellation. Whether a degree-one icosahedral Artin function has a pole remains open. The discrete model (6) uses a synthetic zeta; (7) has an arithmetic base and shifted true Hecke factors; (9) is the isolated-pair spectrum and (11) realizes it with ordinary positive-log Euler products for the required families and a nonstandard completion. None constructs an arithmetic Artin pole.
2. Full Weil positivity for genuine monomials and the auxiliary GRHs in the joint discrete version of (7) are additional hypotheses. The tests do not prove them, determine conductors or establish vertical growth estimates for the arithmetic benchmark. A single pair with the fixed arithmetic gamma factors and all number-field growth requirements is not constructed.
3. Formula (3) and the small-power criterion (4) specify the first elliptic hit. The 26/12 tables classify six and twelve; they do not determine every lower-dimensional exact determinant cover from just a coefficient-class label on all number fields. For higher-dimensional abelian varieties, the least individual threshold or a dimension-only sharp exponent is open here.
4. No literal archimedean `IsLogarithmic` mass occurs in the archive. The period identity and the empty constant-log feasible set settle the two specified interpretations. Changing the coefficient class to arbitrary bounded measurable functions, the allowed pole divisor, or the area normalization would define a new problem.
5. No global conjectural height, ABC, modular-degree or general Artin/Dedekind inequality is inferred from the height identity or the artificial analytic systems.

## Universal Dual-List B · Load-bearing results

1. Every elliptic ground field admits the degree-one height identity at twelve. The exact error at six is the sum in (5); tensor degree two removes it on the sixfold. The lower bound uses a cofinal DVR at every candidate in the extension infimum, and the upper bound descends even at completion-specializing valuations.
2. All fixed-field equality dimensions have the denominator and attained-cover characterization (3). The sharp universal exponent and the first dimensions on the four named curves are independently forced by divisibility and low-dimensional lower divisors.
3. A single finite rational pool and scalar work simultaneously at all primes over \(\mathbb Q\), with an explicit 6,948-function prescription at twelve. A nonprincipal denominator ideal gives a concrete global-scalar obstruction over \(\mathbb Q(\sqrt{-5})\) without affecting the height formula.
4. The archive mass of the normalized compact elliptic differential is exactly \(y\), the period norm is \(\sqrt y\), and a constant linear combination of meromorphic logarithms cannot be a nonzero holomorphic differential on any compact curve.
5. The discrete pseudo-systems satisfy nonnegative log coefficients for every Rankin square and every permutation character, all the certified tensor entireties, and the functional equations while permitting an interior real pole. The arithmetic-base example includes all ramified Euler coefficients.
6. Full monomial Weil positivity forces zero order throughout the open strip off the critical line. On it the explicit single-pair spectrum and the disjoint monomial bounds give matching Farkas optima in all four rows. Positive prime quadrature realizes the isolated pair and all coefficientwise Landau signs in one ordinary Euler product; its nonstandard completion and the finite-order obstruction are explicit.

## Reproduction

Run `uv run --offline --with sympy python3 -B attacks/checks/astra_w19_global_e6_faltings_and_nonlinear_artin_check.py --selftest`. Add `--details` for the stratum exponents and character witnesses. The `--cover` option prints the indexed rational family separately. The executable checks TAR custody, all discriminant and rounding calculations, symbolic chart certificates, the infinite good-prime resultant test, exact torus change of variables, subgroup induction columns, fusion tail certificates, sharp compensation, squareclass independence, exact prime-node quadrature and the prime-side inequalities. The valuative arguments, analytic continuation, Laplace-transform localization and transfer to number fields are proved in the text. [Exact verifier](../checks/astra_w19_global_e6_faltings_and_nonlinear_artin_check.py)
