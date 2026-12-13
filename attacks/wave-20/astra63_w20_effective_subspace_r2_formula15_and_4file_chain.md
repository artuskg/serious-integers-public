# Row 18, Round 2 · Bounded polynomial windows, projection tests and the approximation files

**Result.** A finite-dimensional kernel calculation removes the branch-dependent denominator degree in [Round 1, (13)–(15)](astra63_w20_effective_subspace_row18_allrank_descent.md#L183-L258). The polynomial degree used to lift a point can be fixed **before** learning any exceptional equations. The new bound tracks the degree, height and number of descendants, including the price of restricting linear forms to each image. V:A still needs a quantitative estimate on a useful choice of cuts and constants. Any number of simultaneously split ordered flags give the printed Row 18 unconditionally, including every pair of flags. A family of rank-two projections reduces to one fixed three-marked line, and a connected rank-four example fits the printed budget using only rank three. Proper linear projections alone have a sharp obstruction on a circuit.

**Archive result.** The only full printed file implication established here among the requested consumers is the already audited **18 ⇒ 15**. The tar contains no `EffectiveUnitEquation.lean`. A separate unit-equation lemma gives printed FourTerm slices. The cubic Roth cost and the septic curve test survive. **Gate C 0/6.** New paper arguments are unchecked. The conditional results state mathematical deductions from their indicated premises. No general proof of EV, Lean replay, new accepted graph edge or change to the 21/28 baseline is claimed.

## 1. LOAD-BEARING PROVED

### 1.1 Source identity and units

**EXACT-COMPUTED [theorem | unchecked | instance].** At SI `45c49e5abc3f8212abc43f04254c46822a19e9a8` the *tar* *(private archive)* has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. I streamed the original members, including the placeholder lines. All four existing files below match the checkout exactly. There are 41 distinct regular files, 314,896 source bytes and no toolchain file in the tar. Lean 4.34.1 is pinned by the [R7 build receipt](../wave-05/gateb_lean_audit_r7_astra.md#L3-L22). None of the placeholders is used as evidence.

| Full source | Bytes | SHA-256 |
|---|---:|---|
| [18 EffectiveSubspace](../../statements_only/statements_only/EffectiveSubspace.lean#L1-L77) | 2929 | `6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7` |
| [16 EffectiveRoth](../../statements_only/statements_only/EffectiveRoth.lean#L1-L29) | 951 | `c7f5da17aac794d893f722db38bf2534de79d57581eecdd2e53d6f3cf576f548` |
| [15 EffectiveRidout](../../statements_only/statements_only/EffectiveRidout.lean#L1-L55) | 1483 | `ce500f6345c95ab8eecc511ab8f7e1187b9ef841be0f943d21fb9b71f4e27a2d` |
| EffectiveUnitEquation | absent | No archive hash, binders, constant or graph vertex |
| [21 FourTermEquation](../../statements_only/statements_only/FourTermEquation.lean#L1-L39) | 1347 | `d3f2dd28ba65e089b505f5f7b7d706464e4b41dcfa8828cb2b170cd33820ca2e` |

Write \(d=[K:\mathbb Q]\), \(\Delta=\log|\operatorname{disc}K|\), \(\Sigma_T=\sum_{v\in T}\log Nv\), \(u=n+1,\ \delta=1/u,\ \gamma=\delta/r\). Absolute log heights use \(1/d\) times the sum with infinite multiplicity, finite absolute value \(Nv^{-\operatorname{ord}_v}\). Write \(\sum^*\) for these weights. Row 18's `relativeLogHeight` is a product, `affineHeight` its log divided by \(d\). Put
\[
 h=h(x),\quad H=\max_i h(1,L_i),\quad E=1+H+\Delta+\Sigma_T,\quad
 P=16(r+R+1),\quad J=\lfloor\log_2((d+1)u)\rfloor+1,\quad
 B=2^b,\quad b=P^{3r+70}(d+1)^7 u^6 J^7.
\]
Here and throughout Row 18 takes arbitrary \(r\ge2\), natural \(R,n\), all number fields and finite \(T\), independent frames from the list at every infinite place and at each place of \(T\), and \(x\ne0\). There is no finite frame requirement outside \(T\). If \(R<r\) there is no infinite frame. Return any nonzero vanishing input row. Otherwise for the selected rows let \(p_{iv}=(\log(\|x\|_v/|L_i x|_v))_+\), where the log takes the **whole ratio**. The weak product premise implies \(\sum^*_{v,i}p_{iv}\ge(r+\delta)h\). The size premise is **strict** \(h>BE\). The normal must be over \(K\), nonzero, annihilate \(x\), and have projective height at most \(4^r(r+1)^2(1+H)\). None of the estimates below inserts \(d\) into this normal.

**Arithmetic premise [implication | unchecked | class].** EV means the projective bounded-degree case of [383 V:A, 223–287](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L287), staged SHA-256 `b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a`. With a fixed smooth proper integral input, reduced geometric normal crossings \(D\), big \(A\), model, exclusions, presented heights, cap \(l\ge1\) and rational \(\epsilon>0\), it computes a proper \(Z\supset D\) and positive integer \(C\) with
\[
 h_{K_X+D}(P_0)\le d(F)+N^{(1)}(D,P_0)+\epsilon h_A(P_0)+C,\quad
 F=k_0(P_0),\quad [F:k_0]\le l,\quad d(F)=\log|\Delta_F|/[F:\mathbb Q].
\]
In positive dimension one may prescribe an integer \(C\) by changing \(Z\). A finite contact costs once, including at a crossing. Passing to a common extension is valid since the normalized loss of a contact is \(\sum(e_w-1)f_w/[F':F]\) times the old weight, paid by the relative different. A fixed compositum adds a computable bounded discriminant cost by an integral primitive generator's derivative. Thus selected primes can be deleted upstairs at cost at most \(\Sigma_T/d\), using a fixed EV model. See [R1 §1.3](astra63_w20_effective_subspace_row18_allrank_descent.md#L63-L76). This convention also applies to every direct EV argument below.

### 1.2 Replacing (13) with a kernel of bounded polynomials

**PROVED-FULL [implication | unchecked | universal].** Assume only the [R1 fixed-image estimate (3)](astra63_w20_effective_subspace_row18_allrank_descent.md#L78-L90) with its exceptions and the [R1 linear HN isolation](astra63_w20_effective_subspace_row18_allrank_descent.md#L36-L61). The following alternative to R1 §§1.7–1.8 requires no bound on the degree of a rational expression for a relation over the coefficient field. In particular the deduction under EV inherits the audit requirement for R1 §§1.2–1.6.

For an ordered frame take the nested spans \(U\) of prefixes ordered by decreasing \(p_{iv}\). Aggregate the weighted lengths of all positive levels, retaining the flag index if needed. With weights \(w_U\) this gives the degree \(b_0(W)=\sum w_U\dim(W\cap U)\). At the point let \(M\) be the largest maximum-slope subspace and \(k=\dim M\). Thus
\[
 b_0(M)=k\mu,\quad \mu\ge(1+\gamma)h,\quad b_0(W)\le\mu\dim W .
\]
The maximum may be taken geometrically, with original ground-field descent by the complementary-minor equations. For \(k<r\) R1 cuts out the Plücker line by \(l_k=\binom rk-1\) equations of complementary minors of original rows. Its contraction array spans \(M\), with nonzero rows of projective height at most \(a(H+\tfrac12\log r)\) where
\[
 a=\max_{1\le j<r}(r-j)l_j\le r2^r .
\]
In particular \(a=27\) at five, and \(ar\le4^r(r+1)^2\). The whole-space array is the identity. Entries of every array are integer polynomials in the \(m=rR\) row coordinates of degree \(\le a\), with log coefficient sum norm at most
\[
 W_0=\max_{j<r,\ j\ge1}\{\log(l_j!)+l_j\log((r-j)!)\}.
\]
This follows by expanding the determinant of the equations. Contractions by coordinate wedges just select signed entries.

Work on an irreducible tuple locus \(X\) over \(\overline{\mathbb Q}\), in a chart of \(\mathbb A^m\times\mathbb P^{r-1}\). For each feasible array fix \(k\) generically independent rows \(Y_j\), keeping its rank unchanged on the open under consideration. Discard arrays of generic rank below the required rank. For the contractions of a nondecomposable candidate of generic rank **above** \(k\), discard the open using a nonzero rank minor and retain the rank-drop locus for recursion. This costs one minor per such candidate. Write \(y_j=Y_j x\). If all these evaluations vanish identically, return the R1 normal when this array is the actual \(M\). Otherwise proceed as follows.

For each prefix \(U\) on any generic frame, the kernel of the matrix of rows \(Y_j,-L_i\) (linear combinations equal to zero) has dimension \(a_U=\dim(M\cap U)\). Choose its free-column solutions by a nonzero rank minor, multiplying through by that determinant. Along a flag take a nested basis by extending the previous one with some of these solutions. They have the identities
\[
 g x=\sum_{j=1}^k P_j(a_*)y_j=\sum_{i\text{ in prefix}}Q_i(a_*)L_i x,\qquad
 c=ra,\qquad W_1=\log(r!)+rW_0 ,
\]
where \(a_*\) denotes the row parameters. Both sets of coefficients have degree \(\le c\) and log sum norm \(\le W_1\). The matrix rank is at most \(r\). For the chosen nested extensions one can work purely generically. Only the ranks of the intersections at the actual point are needed, since the identity is polynomial and the independence argument below takes place at generic points. An originally zero prefix contributes nothing.

In the actual parameter ring on the closure of the image of \(X\) let \(D_j\) be the dimension of the degree-\(\le j\) monomial span \(A_j\) over the algebraic constants. Set
\[
 N=16mckru,\quad L=N+c,\quad D=D_N,\quad D'=D_L,\quad
 \mathcal W=A_L^k,\quad \mathcal K=\ker\big((f_j)\mapsto\sum f_j y_j\big),\quad
 q=kD'-\dim\mathcal K .
\]
The map is into the function field of \(X\) on the chart. One \(y_j\ne0\) gives \(D'\le q\le kD'\). Choose a basis \(z\) of the image among the \(f y_j\) with \(f\) a monomial. This defines a fixed, linearly nondegenerate projective image \(Z\). By [R1 (14)](astra63_w20_effective_subspace_row18_allrank_descent.md#L208-L218), or by deleting a uniformly random factor of a uniform monomial and using the divisor-closed standard monomials,
\[
 D'/D\le(1+c/(N+1))^m\le(1-mc/(N+1))^{-1},\qquad
 \theta=k(D'-D)/q\le\gamma/8.
 \tag{16}
\]

**The key inequality.** Let \(\mathcal W_U\subset\mathcal W\) be spanned by the prefix's \(a_U\) nested coefficient vectors \(P\) times \(A_N\). They are independent over the parameter field before multiplication, so \(\dim\mathcal W_U=a_UD\). Then
\[
 \sum_U w_U\dim(\mathcal W_U\cap\mathcal K)\le\mu\dim\mathcal K .
 \tag{17}
\]
To prove it, choose \(D'\) generic parameter points at which \(A_L\) evaluates isomorphically onto the product of \(D'\) copies of the constant field. They exist by successively separating nonzero functions. At each point use \(Y\) to identify the \(k\) coordinates with the corresponding \(M\). The resulting arrangement \(M\cap U\) has maximal slope at most \(\mu\) with the **actual** weights. Indeed, on the constant-rank open the incidence conditions for a \(j\)-plane in \(M\) to meet these subbundles in dimensions at least prescribed integers project to a closed set by properness of the Grassmannian. A pattern occurring generically must occur, possibly with greater intersections, at the actual parameter. There are finitely many patterns. Avoid all nongeneric ones at the evaluation points. The argument works for real weights and does not require enumerating them.

Under this isomorphism \(\mathcal W_U\) is contained in the direct sum of the corresponding intersections. A direct sum of arrangements of slope at most \(\mu\) has the same upper bound. Filter any test subspace by the summands, using that the projections of its intersections are contained in the intersections of its projections with the corresponding factors. Apply this to \(\mathcal K\). The evaluation grid need not consist of points with a common \(x\), since only the **preimage** subspace \(\mathcal K\subset A_L^k\) is being transported. This proves (17).

Along each flag choose a basis of the projected filtration greedily from the \(f g x\), then complete it with coordinates of \(z\) at level zero. These are constant linear forms on \(z\). The integrated sum of assigned levels is at least
\[
 \sum_U w_U\dim\big((\mathcal W_U+\mathcal K)/\mathcal K\big)
 \ \ge\ \mu(kD-\dim\mathcal K)=\mu q(1-\theta).
\]
Here a form receives the smallest score in its prefix. Ties do not contribute a separate length. Only the rank witnesses in the parameter space have to specialize, since every image basis is fixed over algebraic constants. If a basis form vanishes accidentally, it is included in the exceptional cut.

### 1.3 The new price in (15)

**PROVED-FULL [implication | unchecked | universal].** Put
\[
 T_0=L+a+1,\qquad W=W_1+W_0+2\log r+2,\qquad B_0=RT_0+W .
\]
For a chosen basis form of level \(v_0\), the local norm is at most \(\|x\|_v\exp(-v_0+B_v)\), where \(B_v=T_0\log\max(1,\|a_*\|_v)+W\mathbf1_{\infty}\). At positive level use the prefix expression. At level zero use either the prefix bound with the original row operator norm or the coordinate \(f y_j\). The same \(B_v\) bounds \(\log(\|z\|_v/\|x\|_v)\). It has absolute sum \(\le B_0(1+H)\). This works for every finite \(T\) without a cardinality loss.

Apply (3) at \(\tau=\gamma q/4\). For the term \(q\log(\|x\|/\|z\|)\) on the selected places, dropping the complement costs at most \(qB_0(1+H)\). Hence
\[
 q(1-\theta)(1+\gamma)h\le qh+\tau h(z)+(C_Z+2qB_0)E,\qquad
 h(z)\le h+B_0E.
\]
The replacement for (15) is therefore
\[
 \boxed{\displaystyle C_*=\frac{C_Z/q+(2+\gamma/4)B_0}
 {\alpha},\quad \alpha=3\gamma/4-(1+\gamma)\theta\ge9\gamma/16.}
 \tag{18}
\]
The condition for this estimate to pass on the branch is **exactly**
\(C_Z/q\le \alpha\,2^b-(2+\gamma/4)B_0\). It is enough that \(C_Z/q\le\gamma B/4\). Indeed \(W_0\le2^r(r\log2+r\log r)\), \(T_0\le16rR\cdot r^2 2^r\cdot r^2u+ra+a+1\), whence \(B_0\le P^{r+12}u\) and \(4ru(2+\gamma/4)B_0\le P^{r+14}u^2<2^b\). This leaves all factors \((d+1)^7 u^6J^7\) in the literal exponent. No estimate on \(q\) by a polynomial in \(R\) has been assumed. In fact \(q\le k\binom{m+L}{m}\).

For comparison, if one uses the original (15) unchanged, the exact allowance is \(C_Z\le [sD(1+\gamma)-q-\tau]B-sD(b_1+b_2)-(q+\tau-sD)b_2\) with the **original** \(s,D,q,\tau\). The improvement in (18) is the independence of \(T_0,W,B_0\) from all preceding cuts. No quantitative bound for the EV part of (3) is hidden in them.

### 1.4 Explicit propagation of exceptional complexity

**PROVED-FULL [implication | unchecked | universal].** This gives a finite certificate in the output parameters of the fixed-image computation. It bounds the cost of propagating those outputs without presupposing a numerical estimate on them.

Use the \(r\) affine \(x\)-charts independently, putting all \(p=m+r-1\) affine coordinates into \(\mathbb P^p\). For an irreducible closure \(X_i\) write \(\Delta_i\) for geometric degree and \(H_i\) for the absolute unshifted Fubini–Study arithmetic intersection height with \(\overline{\mathcal O}(1)\), standard model at finite places. At points it uses the Euclidean norm at infinity. Let \(h_1(F)\) use the coefficient sum norm at infinity and sup otherwise, projectively. Take \(\Delta_0=1,\ H_0\le(p+1)^2\), since the height of projective space in this convention is \(\frac12\sum_{j=1}^p\sum_{i=1}^j1/i\).

A hypersurface cut \(F\) of degree \(e\ge1\), height \(v=h_1(F)\), nonzero on the generic point, obeys
\[
 \sum_{\rm children}\Delta_{i+1}\le e\Delta_i,\qquad
 \sum_{\rm children} H_{i+1}\le e H_i+\Delta_i v .
 \tag{19}
\]
Here one can drop multiplicities, components at infinity and irrelevant components. For clarity, use the arithmetic Bézout formula for a section of \(\mathcal O(e)\) with the induced metric (Bost–Gillet–Soulé, *Heights of projective varieties and positive Green forms*, JAMS 7 (1994), arithmetic intersection with a divisor). The difference of the intersection height from \(eH_i\) is the sum of the integrals of the log norm of the section, bounded above by the log coefficient norm times the mass \(\Delta_i\) at each place. Equivalently clear denominators and subtract the vertical vanishing contributions on the closure. Base extension and division by field degree give (19) over the algebraic closure. Nonnegativity follows by induction cutting with a coordinate not identically zero, whose metric sup is at most one, starting with nonnegative point heights. This explains the metric choice and the lack of an unspecified Bézout constant.

For each generic \(Z\) one homogeneous equation of degree \(u_Z\) and height \(v_Z\) vanishing on the discarded subset but not identically on \(Z\) suffices. It can be obtained by elimination after the fixed-image construction, including chart complements, supports, the image of any birational bad loci and all pulled-back EV exceptions. The union is proper by the hypothesis (3). Skip an empty cut. One may instead take separate equations for the separate closed subsets. A single equation can discard extra good points, which are treated by the same recursion. Homogenize the affine coordinates of the map to common degree \(T_0\). The pullback costs at most
\[
                  e=T_0u_Z,\qquad v=v_Z+u_ZW .
 \tag{20}
\]
This is coefficient norm submultiplicativity, since all map coordinates have integral coefficients of sum norm \(\le e^W\). Rank and frame minors cost \(e\le c,\ v\le W_1\). With
\[
 I=1+\sum_{k=1}^{r-1} R^{(r-k)l_k},\qquad
 M=R^r+I(2+rR^r)
\]
there are at most \(M\) cuts per component when using one equation per image. Indeed count ordered complementary equations, then a rank minor per array, one minor for each prefix of each ordered frame, one image cut per array and the frame determinants. There is no need to choose a new coordinate chart for \(x\) midway. A row vanishing on a point is handled before this construction. All dimensions drop strictly on the residual loci.

For a path of length \(t\le p\) write \(P_t=\prod_{i<t}e_i\). Equations (19)–(20) give
\[
 \Delta_t\le P_t,\qquad H_t\le P_t\left((p+1)^2+\sum_{i<t} v_i/e_i\right).
 \tag{21}
\]
Use the actual degrees in (21) or the corresponding recurrence with simultaneous upper bounds for \(e_i,v_i\). If all level-\(i\) cuts are bounded by \(e_i^*,v_i^*\), the number of nodes through depth \(p\) is at most
\(r\sum_{t=0}^p M^t\prod_{i<t}e_i^*\), by summing degrees over **all parents**, with at most \(I\) calls to (3) per node. This counts calls, not a running time for the searches inside (3). A geometric child can be defined over an extension of the joint field of the parent and cut of degree at most \(e_i\Delta_i\), by its Galois orbit. A large field used to define the cut itself still needs accounting. To use R1's common field, one may multiply the degree bounds for all adjoining fields and add their normalized derivative costs as in §1.1. One may instead use each branch's own fixed field and take the maximum of those costs. No field degree is charged to the normal. At a terminal point \(h(x)\le H_t\) by chart normalization. A sufficient leaf test is (21) \(\le B\), or the sharper direct test \(h(x)\le BE\) for admissible terminal inputs. When enumerating a geometric point, its row coordinates and \(H\) are fixed, so \(B(1+H)\) already suffices as the right side.

**Input to the next call.** A point on \(X_i\) of absolute height \(\le S_i=H_i+p\Delta_i\log(p+1)\) can be chosen outside any given proper closed subset. Cut by \(\dim X_i\) general hyperplanes with coefficients roots of unity. Such tuples are Zariski dense, and generic sections avoid the subset. Apply (19) repeatedly. Thus \(q\) such points can be chosen with their \(z\)-values independent. A coefficient row expressing any \(f g x\) in the \(z\)-basis has affine height at most
\[
            q(T_0 S_i+W)+\log(q!).
 \tag{22}
\]
Use Cramer's rule at these points on the common degree-\(T_0\) homogenizations, keeping the denominator together with the numerators. The representation descends to the component's field of definition by uniqueness. The image degree is at most \(\Delta_i T_0^{\dim Z}\) by general hyperplane sections followed by taking general linear sections of the remaining fibres on the definition open. Its height is at most \((\dim Z+1)\deg Z\,(T_0 S_i+W+\log(q+1))\) by the upper height bound in Zhang's successive-minima inequality for this semipositive metric (*Positive line bundles on arithmetic varieties*, JAMS 8 (1995), §5), since the images of the small points are dense. Only (19) and the elementary pointwise bounds are needed for the recursion itself.

Equations (18)–(22) isolate the outstanding quantitative question. The unknowns are the outputs \(C_Z,u_Z,v_Z\) and fields for **one fixed-image call on the indicated inputs**, including its geometric preparation. This is finer than merely asking for termination. It permits very many components if their individual costs stay small. A bound on the *number* of components alone would fail the leaf test even at depth one.

### 1.5 Two flags and simultaneously split flags at the printed threshold

**PROVED-FULL [theorem | unchecked | class].** Suppose the flags of selected frames after ordering by decreasing \(p_{iv}\) take at most two distinct values as flags of \(K\)-subspaces. Ties may be chosen favourably. Then literal Row 18 holds unconditionally, including arbitrary \(T\). In particular this works for at most two selected places, even with two disjoint frames. The ordering condition concerns the entire flag, not merely the unordered bases.

For flags \(U_i,V_j\), the dimensions of \(U_i\cap V_j\) have mixed differences zero or one with every row and column sum one. Indeed the image in \(U_i/U_{i-1}\) increases from zero to a line as \(j\) increases. At each jump choose a vector in the intersection outside the sum of the preceding two intersections. Induction on \(i+j\) gives a simultaneous basis \(B_1,\ldots,B_r\). Use one actual representative frame for each flag, repeating it if necessary. Generate the intersection by kernel minors of the two prefixes as in §1.2. At a jump some generator works. Thus
\(h(1,B_i)\le 2r(r+1)H+\log(r r!)\le (r+1)^3(1+H)=H_*\).
Indeed the vector is an integer polynomial of degree \(\le r+1\) in the two frames with coefficient norm \(\le r r!\). A vanishing vector gives the printed normal.

Otherwise, at a place with an ordered frame, express the basis vector at each jump in its prefix using the inverse of that full frame. Each coefficient has height at most \(H_*+rH+\log(2r!)\) by the two determinants with a common denominator. At a positive score the norm of the evaluation is bounded by \(\|x\|_v e^{-p_{iv}}\) times the coefficient maximum and the triangle factor. At level zero use the vector's own norm. The resulting positive errors sum to at most
\[
 rH_*+r\log r+r^2 R^r(H_*+rH+\log(2r!)).
\]
For each nonvanishing vector the **signed** score sums to \(h\) over all places by the product formula, and dropping the unselected finite part costs at most \(H_*\). Hence \(\delta h\le P^{r+7}(1+H)\), contradictory at \(h>BE\). This estimate also handles repeated and rescaled rows. It improves the single projective basis case of [R1 §1.9](astra63_w20_effective_subspace_row18_allrank_descent.md#L288-L297).

**Extension [theorem | unchecked | class].** The same conclusion holds if arbitrarily many ordered flags are all spanned by subsets of one common basis. There is no height premise on that basis. Label its axes in the order of the first flag. For each axis intersect, over the flags, the smallest prefixes containing that axis. This intersection lies in the corresponding first-flag prefix and is not contained in its predecessor. Each prefix has equations given by columns of the inverse of its frame, up to transpose according to row convention. Clearing the determinant gives projective equation height at most \((r-1)(H+\tfrac12\log r)\) by Hadamard on the exterior product. Choose at most \(r-1\) independent equations for the intersection. Their maximal minors give a spanning list of kernel vectors, by taking free columns one at a time. Each has height at most \((r-1)^2(H+\tfrac12\log r)+\tfrac{r-1}2\log r\le H_*\). Select one outside the predecessor and normalize a coordinate to one. The resulting vectors are triangular in the first flag and exactly the requisite subset belongs to each other prefix, by independence and the dimension count. The same signed-score proof applies.

### 1.6 A universal line and a connected rank-four example

**PROVED-FULL [implication | unchecked | class].** Consider lists partitioned into \(a_2\ge1\) triples of rank two with every pair independent and \(r-2a_2\) single rows, the spans in direct sum. Thus \(R=r+a_2\), with arbitrary coefficients and arbitrary switching at all places. Extra unused rows are harmless. A single height estimate on the **fixed** sum-zero line in three coordinates suffices. Take \(\eta=1/(2a_2u)\). For a nonzero-coordinate point \(z=(z_1,z_2,z_3)\) on that line write
\[
 Q_S(z)=\sum_{v\in S}^*\sum_i\log(\|z\|_v/|z_i|_v),\quad S=T\cup S_\infty .
\]
EV at cap \(d\) over \(\mathbb Q\) on this line with three marks, \(K+D\simeq A=\mathcal O(1)\) and heights \(h(z)\), gives
\[
 Q_S(z)\le(2+\eta)h(z)+C_{\rm line}(1+\Delta+\Sigma_T).
 \tag{23}
\]
Indeed the full sum is \(3h(z)\), and the omitted finite sum dominates the truncated contact count outside \(S\). Use the integral sum-zero model, with no bad primes. One can take \(C_{\rm line}=\max(1,C,(1-\eta)M_d)\) with \(M_d\) the maximum height of nonboundary cut points of degree at most \(d\), zero for the empty list. This is a one-call, **nonrecursive** bound. A binary cut equation of coefficient height \(v\) in \((z_1,z_2)\) gives \(M_d\le v+\log 2\) by the univariate root bound with sum norm and the third coordinate.

For a triple take signed determinants \(t_i\) of the other two rows in any two columns of rank two. Each is nonzero, \(h(t_i)\le2H+\log2\), and \(z_i=t_i L_i x\) sums to zero. Thus \(h(z)\le h+B_1\) and \(\sum^*\log^+(\|x\|/\|z\|)\le h-h(z)+B_1\), with \(B_1=9H+3\log2+\log r\). At most two triple rows occur at a place. Their positive scores sum globally to at most
\[
 2(h-h(z)+B_1)+6H+3\log2+Q_S(z).
\]
Each singleton contributes at most \(h+H+\log r\) by the product formula. Summation gives the sufficient printed test
\[
             2u\{a_2 C_{\rm line}+P^3\}\le B .
 \tag{24}
\]
This is independent of the height and field of every moving triple except through \(d\) in (23). For fixed \(a_2,d,n\), EV thus gives literal Row 18 on this family for all sufficiently large ranks with an effective first sufficient rank, by adding independent singleton directions. For the minimum ranks EV alone leaves (24) to check.

**A quantitative reduction without EV.** Literal Row 18 just for the standard rows \(X,Y,-X-Y\) with \(n'=2a_2u-1\) gives (23) with \(C_{\rm line}=B'+4,\ B'=2^{b(2,3,d,n')}\). At each place omit a largest coordinate. The signed score for \((X,Y)\) differs from \(Q_S\) by at most \(2\log2\) in total. In the small case \(h(z)\le B'(1+\Delta+\Sigma_T)+\log2\), and a returned normal gives \(h(X,Y)\le144\). Otherwise apply the contrapositive of the approximation implication. For every \(r\ge3\), (24) now holds since
\[
 \frac{\log_2 B'}{b}\le
 (6/(2r+a_2+1))^{76}16^{-3(r-2)}r^{13}<1/4.
\]
Here \(\operatorname{bits}(2a_2(d+1)u)\le 2a_2 J\), \(2a_2\le r\). Bound the first base by \(3/4\), check \(r=3\), then the successive factor is at most \((4/3)^{13}/4096\). The remaining factors in (24) fit since \(2u(a_2+4a_2+P^3)<2^{b/2}\). At \(r=2,R=3\) this argument would spend a finer precision on the same rank and does not supply the comparison.

**Connected example [implication | unchecked | instance].** Take rank four with seven rational rows \(X_0,X_i,X_i+X_0\ (1\le i\le3)\) and \(n=0\), all fields and all \(T\). Each pair of arms with the hub gives a coordinate projection to rank three and five rows. Literal Row 18 on just these rank-three systems at \(n'=3\) suffices. To see it, write \(h'\) for the projected height and \(W'\) for the sum of selected positive scores belonging to its five rows. Complete them at each place with coordinate rows to a projected basis. The completion scores are nonnegative in projected coordinates. The positive norm loss has sum \(h-h'\) since coordinates are deleted. Hence
\[
 W'\le 3(h-h')+\text{projected signed score}.
\]
If \(h'>B'E\) with \(B'=2^{b(3,5,d,3)}\), a projected normal extends by zero, costing at most 1024, or \(W'\le(3+1/4)h\). Otherwise the sum of positive scores for the five rows in projected coordinates is \(\le5(h'+\log 2)\). Thus \(W'\le3h+2B'E+5\log2\le(3+1/4)h\) since \(b(3,5,d,3)/b(4,7,d,0)\le(3/4)^{79}2^7<1/4096\). Every arm row is counted twice and the hub three times. The total is at most \(39h/8<5h\), a contradiction. This works despite connectivity, since the required excess is one. Section 4 gives the exact range of the weaker flat tests.

### 1.7 The exact Ridout implication and the smaller Roth target

**LEAN-CERTIFIED [implication | kernel_verified | universal], prior R7.** The [source containing the export](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1648-L1656) has SHA-256 `9d592e975b1bb7d991517f6478c973245663b27c1f5f24dbbdec161365dc8bbf` as in [the published gate](../wave-05/gateb_lean_audit_r7_astra.md#L59-L88). I checked its bytes and the following arithmetic. The kernel status belongs to that receipt.

In [Ridout 28–46](../../statements_only/statements_only/EffectiveRidout.lean#L28-L46), let \(e=\deg f\ge2,\ u=t+1,\ C_f=\sum_{\mathrm{supp}f}|f_i|,\ W_f=1+\log C_f+\sum_{\ell\in S}\log\ell\). The integer polynomial is irreducible over \(\mathbb Q\), with specified real root \(\alpha\). For any signed \(x\ne0,\ y>0,\ (x,y)=1\) and finite set of rational primes, put \(P_S=\prod_{\ell\in S}|x|_\ell|y|_\ell\), \(M=\max(|x|,y)\). In the splitting field of degree \(D\le e!\), every infinite place has some root \(\beta_w\) mapping to \(\alpha\) under its representative embedding. Put the \(e\) root rows \((1,-\beta)\) and both coordinates in the list. Use the root row and \(Y\) at infinity and \(X,Y\) above all of \(S\). Both determinants are one. The left side is exactly
\[
                 (|\alpha-x/y|\,P_S\,y^2/M^2)^D .
\]
Indeed infinite multiplicities sum to \(D\), finite sup norms are one, and \(\sum_{v\mid\ell}e_v f_v=D\) in the rational norm product, while only \(\sum f_v\le D\) enters \(\Sigma_T\). The empty set is allowed. The absolute height is \(\log M\).

For leading coefficient \(a_f\), the \(a_f\beta\) are integral with all conjugates bounded by \(C_f\), by the polynomial equation when \(|\beta|\ge1\) and trivially otherwise. Thus \(H\le\log C_f\) by scaling the affinely prefixed vectors. Integral root monomials of individual exponents \(<e\) span the field. An integral sublattice basis selected from them gives \(|\operatorname{disc}|\le (D C_f^{e^2})^{2D}\) by the embedding determinant and the squared index. In particular \(E\le3D^2e^2W_f\).

Failure of the strict conclusion means \(|\alpha-x/y|P_S\le y^{-2-1/u}\). Since \(P_S\ge1/(|x|y)\), this yields \(M\le2(C_f+1)y\) once \(y^{-1/u}\le1/2\). At the required cutoff \(\log M\le2\log y\), so the weak Row 18 test holds at \(n'=2t+1\). Its normal necessarily has height \(\log M\) since all annihilators are multiples of \((-y,x)\). This contradicts the bound \(144(1+H)\). The strict size and normal comparisons, despite the inclusive input, follow from
\[
 3D^2e^2 2^{b(2,e+2,D,2t+1)}
 <R_e(t)=2^{((e+t+2)^{(2e+4)^{24u^2+2}}+2)^{16000}}.
\]
See [1493–1567](../lean_direct/DirectArrow_Subspace_Ridout_Complete.lean#L1493-L1567). With \(s=e+t+2\) the exponent \(b\le s^{14e+351}\), and \(b+\log_2(3D^2e^2)<s^{14e+352}\) suffices. Right associativity matters. Under R1 with computable multiplier \(C_{18}\), the same reasoning suffices with the free multiplier
\[
 150+4u+\max_{1\le D\le e!}3D^2e^2 C_{18}(2,e+2,D,2t+1)
\]
in place of \(R_e(t)\). R1 alone supplies no comparison between these two numbers.

**PROVED-FULL [implication | unchecked | universal], Roth transfer.** [Roth 12–20](../../statements_only/statements_only/EffectiveRoth.lean#L12-L20) has no primitivity or nonzero-numerator requirement. Use \(u=n+1,\ W_f=1+\log C_f,\ L_y=\log y\) and reduce \(x/y=A/B_y\) with \(B_y>0\). Put \(h_0=\log\max(|A|,B_y)\). If \(|\alpha-x/y|\le y^{-2-1/u}\), then \(h_0\le L_y+W_f\). The nonzero integer \(B_y^e f(A/B_y)\) has modulus at most \(\exp(e h_0) C_f(2C_f+1)^{e-1}|\alpha-x/y|\). Thus
\[
            (2+1/u)L_y\le e h_0+2eW_f .
 \tag{25}
\]
This includes \(x=0\) and the case of large common divisor. For \(e=2\) it gives \(L_y\le6u W_f\), strictly below the printed cutoff. Thus **all quadratics satisfy literal Roth unconditionally**.

For \(e\ge3\) use just the \(e\) distinct root rows over the splitting field, choosing \(\beta_w\) and any other root at each infinite place. No finite primes are selected. Independence is automatic. The product is at most \(\exp(D[-(2+1/u)L_y+2W_f])\) since the second normalized factor is at most \(2C_f+1\) and \(|B_y|/\max(|A|,B_y)\le1\). If \(L_y\ge8u(u+1)W_f\), then \((1/u-1/(u+1))L_y\ge8W_f\), so the Row 18 test holds at \(n'=n+1\). By (25) and the same normal comparison a sufficient inclusive multiplier is
\[
 e\left[150+8u(u+1)+\max_{1\le D\le e!}3D^2 e^2 C_{18}(2,e,D,n+1)\right].
 \tag{26}
\]
This works with either R1's computable cutoff or literal \(C_{18}=2^b\). The latter still overspends, even though the list is shorter and the precision loss smaller than in R7. See §4. An excessive sufficient bound is not a disproof of a logical implication.

### 1.8 Direct low-dimensional EV for the two approximations

**PROVED-FULL [implication | unchecked | class].** First fix \(f\). On \(\mathbb P^1/\mathbb Q\) mark its distinct roots, adding \(0,\infty\) for Ridout. They are disjoint since \(f\) has no rational root. Take \(\epsilon=1/(2u)\), degree cap one and the standard coordinates and heights. Put \(j=2\) for Ridout, zero for Roth. For the rational point \(A/B_y\) of the preceding argument the truncated count is bounded by
\[
 \log |B_y^e f(A/B_y)|+\mathbf1_{j=2}\{\log|xy|+\log P_S+\textstyle\sum_S\log p\}.
\]
Indeed outside \(S\) use the full orders of the integral product, while a prime of \(S\) costs once. In the Ridout case \(A=x,B_y=y\). Use primitive equations or exclude content primes. Under a violation, \(h_0\le L_y+2W_f\) by the preceding estimates once \(L_y\ge 4uW_f\). The other root factors cost at most \(3C_f+2\) each. The last display is bounded by \((e+j)h_0-(2+1/u)L_y+(3e+1)W_f\). EV gives the lower bound \((e+j-2-\epsilon)h_0-C\). Therefore \(L_y/(2u)\le(3e+6)W_f+C\) off the cut. On the cut (25), with \(3eW_f\) in place of \(2eW_f\) and an additional \(-\log P_S\le 2h_0\) for Ridout, gives \(2L_y\le(e+2)M_f+3eW_f\) where \(M_f\) bounds its rational point heights. Thus explicit tests for **either** printed multiplier \(U\) are
\[
 U>\max\big\{4u,\ 2u(3e+6+C/W_f),\ ((e+2)M_f/W_f+3e)/2\big\}.
 \tag{27}
\]
For all \(S\) take \(W_f=1+\log C_f\) in the denominators on the right. A fixed input V:A call alone gives no uniform bounds on these ratios as \(f\) varies.

**Moving marks at minimal dimension for this normalization.** For \(s\ge3\) projective row classes in rank two use the first three to normalize the marked projective line by a fractional linear transformation over the splitting field. Its matrix and inverse have heights \(O(1+\sum h(\ell_i))\) by \(2\)-by-\(2\) minors, as in §1.6. A marked point is the kernel of its row. For an explicit choice use \(z=(t_1\ell_1 x,t_2\ell_2 x)\) with the three determinant multipliers of §1.6, then change a sign. Heights of each remaining normalized mark are bounded by the original height plus the matrix height and \(\log2\). A selected proximity \(\log(\|\ell\|\|x\|/|\ell x|)\) changes by at most the local log condition number of the change of basis plus \(O(\log2)\) at infinity. This follows by applying the matrix and inverse to the row and the point. The log condition numbers have total bounded by twice the matrix height plus \(2\log2\) by the adjugate formula. Passing from unnormalized selected rows to these proximities costs at most the sum of affine row heights by the product formula on one nonzero entry per row. All errors here are computable linear costs.

Use \(s-3\) parameter lines \(t_i\) and the point line \(z\). The divisor on the product consists of three fixed marks and the graphs \(z=t_i\). It is SNC even above collisions, because each graph supplies a different parameter differential and at most one fixed mark occurs. In the product hyperplane classes \(K+D=(s-2)H_z-\sum H_{t_i}\). Apply EV at the splitting degree cap with \(A=H_z+\sum H_{t_i}\). Summing all normalized incidences dominates the selected pair up to \(s\log2\) at infinity. Their full sum is \(s h(z)+\sum h(t_i)\), and outside the selected places their full orders dominate the one-contact count. This gives \((2+\epsilon)h(z)+O_s(1+\sum h(t_i)+\Delta+\Sigma_T)+C\) for the selected score, off the cut. Choose \(\epsilon\) half the required transferred precision. The finite cut equations have the following consequence. A multihomogeneous equation of degrees \((a_i,b_z)\) and sum-norm height \(v\) which specializes to a nonzero binary form at the given parameters gives \(h(z)\le v+\sum a_i h(t_i)\) at its roots. This is the absolute root bound for the dehomogenization, with infinity of height zero. Only the common zero locus of its coefficient forms requires another call.

For \(s=3\) there is no parameter. For \(s=4\) the residual base is finite. For \(s=5\) it consists of curves and points. Normalize any base curve, pull back the sections and resolve crossings over the finitely many excluded parameter points. Sections are disjoint over the good open. The difference in the canonical and marked comparisons is vertical and is dominated in both signs by pullback of an effective base divisor of computable degree. On an affine birational open of the normalized base the heights of such divisors are \(O(1+\sum h(t_i))\) by fixed rational maps. Reapply the binary-form argument on the good open and handle the omitted base points separately. This proves the moving assertion in dimensions at most three. The same procedure works on resolved higher bases by [the rank-two argument](../wave-17/astra_w17_41file_deep_reduction_web_part2.md#L24-L35). Products are rational models of projective spaces in the first call. One cannot drop vertical components or silently use only smooth projective space in later calls.

Consequently cubic, quartic and quintic Roth need dimensions \(1,2,3\) respectively in this approach, and quadratic and cubic Ridout need \(2,3\). For all degrees with fixed \(f\) dimension one suffices. This yields computable cutoffs with the stated uniformity, leaving (27) or its moving analogue open. No lower bound on the dimension required by some other method is asserted.

### 1.9 Unit equations and the literal large-exponent part of FourTerm

**PROVED-FULL [implication | unchecked | class].** The following is a separate corollary with an explicit statement. Let \(m_0=3\) or \(4\), let \(w_i\ne0\) sum to zero over a number field \(F\) of degree \(d\), with no cancelling pair in the four-term case, and suppose every ratio is a \(T\)-unit. Put \(B_j=2^{b(j,j+1,d,0)}\) for \(j=2,3\). Literal Row 18 implies
\[
 h(w)\le (B_2+1)(1+\Delta+\Sigma_T)\quad(m_0=3),\qquad
 h(w)\le 2B_3(1+\Delta+\Sigma_T)\quad(m_0=4).
 \tag{28}
\]
In particular this covers \(a+b=1\) for two nonzero \(T\)-units and \(a+b+c=1\) for three, with no cancelling subsum. No effective-unit archive claim is attached to (28).

Scale one term to one. With \(X\) the first \(m_0-1\) terms take the coordinate forms and minus their sum. Omit one largest value at each selected place. Every resulting frame is independent. The product is \(\exp(-d[(m_0-1)h(X)+h(w)])\) by the product formula on units, and \(h(X)\le h(w)\le h(X)+\log(m_0-1)\). Thus \(n=0\) works with equality allowed. The small alternative costs \(B_{m_0-1}(1+\Delta+\Sigma_T)\) for \(h(X)\). In rank two a normal bounds it by 144. In rank three a normal of height \(\le1024\) cuts out a line on the sum-zero plane. No restricted coordinate is zero identically at a four-nonzero point. With only two proportionality classes each would have to sum to zero, forcing pair cancellation. Choose three distinct classes, with the first two coordinates \(X'\) on the line. Each further row is expressed using three-by-three determinants of two old rows and the normal. With the denominator included the log height is at most \(1024+\log6<1026\). Thus \(h(w)\le h(X')+2054\). On the chosen triple omit a largest value again. Independence and the same unit product work even though its three rows need not sum to zero. The output is \(h(X')\le\max(144\cdot1027,B_2(1027+\Delta+\Sigma_T))\). This fits (28) since \(b(3,4,d,0)>b(2,3,d,0)+16\). This makes the [earlier large-exponent argument](../wave-17/astra_w17_41file_deep_reduction_web_part2.md#L249-L257) explicit. With R1 replace \(B_j\) by \(\max(144,C_{18}(j,j+1,d,0))\) and the common four-term multiplier by \(J_d=2055+B_3+1027 B_2\). Direct EV on the three-marked line with \(\epsilon=1/2\) gives \(h(w)\le2(\Sigma_T/d+\Delta/d+C)+M_d\) for three units. For four, use the plane of §1.10 with count at most \(\Sigma_T/d\). On any exceptional curve there are at least three distinct marked points unless there is cancellation. Indeed a rational curve supported at two points has all coordinate ratios monomials in a parameter, and a sum relation forces groupwise cancellation. A nonconstant map has a mark. Hence \(K_C+D\) has positive degree in all cases and EV on each fixed normalization gives a computable multiplier for each \(d\).

**Exact FourTerm slice.** [Lines 14–35](../../statements_only/statements_only/FourTermEquation.lean#L14-L35) use the relative height \(h_{\rm rel}=d h\) and the **unnormalized** sum \(\Sigma_c\) over primes where at least one \(c_i\) is a nonunit. The nested finite-support sum counts each such prime once. Here all \(c_i\ne0\), \(N\ge7,\ N\ne8\), \(w_i=c_i x_i^N\), \(\sum_i w_i=0\) and \(w_i+w_j\ne0\) for every pair of distinct indices. At most one \(x_i\) can be zero. On the remaining three or four coordinates
\[
 N h(x)\le h(c^{-1})+h(w),\qquad
 \Sigma_{T_w}\le \Sigma_c+4d\,h(w)/N .
 \tag{29}
\]
The first inequality follows by coordinatewise multiplication, including the zero. The second uses the set of primes with some nonunit ratio of **nonzero** coordinates. Off coefficient support each positive primitive coordinate order is at least \(N\), and the summed full finite losses are at most the number of nonzero coordinates times \(d h(w)\). The inverse is pointwise. For instance \(c=(1,2,3,1)\) over \(\mathbb Q\) has inverse height \(\log6\), while its own height is \(\log3\).

Combining (28)–(29) gives the exact printed inequality under literal Row 18 whenever
\[
 N\ge16dB_3,\qquad
 \big[d\le2^{100}\quad\text{or}\quad \Sigma_c\le1+\Delta\big].
 \tag{30}
\]
Indeed absorption leaves \(h_{\rm rel}(w)\le4dB_3(1+\Delta+\Sigma_c)\). In the second case charge the whole expression to \(8dB_3(1+\Delta)\). In the first, \(4dB_3\) fits both coefficients separately. For \(s=\operatorname{bits}(d)\), \(b(3,4,d,0)=2^{553}(d+1)^7\operatorname{bits}(d+1)^7\le2^{553+14s}\). Thus \(8dB_3<2^{2^{680+14s}}<\operatorname{ack}(13,d+29)\), by \(\operatorname{ack}(4,j)=\operatorname{tower}_{j+3}(1)-3\) and monotonicity. For \(s\le101\) even \(2^{2^{2200}}<\operatorname{ack}(13,28)\) suffices. This preserves the coefficient **one** on \(h_{\rm rel}(c^{-1})\). The same printed conclusion holds at every permitted \(N\) under either support/degree condition in (30) if \(T_w\) lies in the coefficient support, since then no absorption is necessary. With R1 the absorption condition becomes \(N\ge8dJ_d\) and the resulting bound \(2dJ_d(1+\Delta+\Sigma_c)\) has no certified Ackermann comparison.

### 1.10 Direct surfaces for FourTerm, including the septic

**PROVED-FULL [implication | unchecked | class].** Put \(s_c=\Sigma_c/d,\ D_F=\Delta/d\). On the one-zero stratum the three-marked line with \(\epsilon=1/8\) gives \((7/8-3/N)h(w)\le s_c+D_F+C(d)\), after including finitely many exceptional heights. On the torus use the fixed sum-zero plane in \(\mathbb P^3\) with four coordinate lines, no triple intersection. Here \(K+D=H\), and with the four-coordinate presentation and cap \(d\) EV gives
\[
               (7/8-4/N)h(w)\le s_c+D_F+C(d)
 \tag{31}
\]
off its cut. At \(N=7\) the coefficient is \(17/56>1/4\). The numerical difficulty occurs on the curves.

For \(N\ge9\) the [Wronskian and curve proof](../wave-17/astra_w17_41file_deep_reduction_web_part2.md#L63-L105) gives \(h(w)\le64(s_c+D_F)+C_9(d)\). To record the hypotheses, on a normalized exceptional curve of degree \(m\) with ratio orders at a branch \(Q\), put \(n_Q=N/\gcd(N,\{\operatorname{ord}_Q(w_i/w_j)\})\). At good primes away from coefficient support the contact multiplicity is divisible by \(n_Q\). After adjoining roots of the ratios the Wronskian of three independent power coordinates has degree \(3N\deg M+3(2g'-2)\) and vanishes to total order at least \(4(N-2)\deg M\). This uses the fourth coordinate to omit a nonvanishing column, and \(N\deg M\) equals the covering degree times \(m\). Riemann–Hurwitz yields \(2g-2+\sum(1-1/n_Q)\ge m(N-8)/(3N)\ge m/27\). For a noncancelling line use its at least three distinct marks directly. Round each \(1/n_Q\) up on the mesh \(1/(256\,\#\{Q\})\). The truncated count is bounded by \(s_c+\sum\lambda_Q h_Q+O(1)\) since the marked sections spread disjointly at good primes. The positive remainder \(1/27-1/256-1/128-1/64\) permits EV with \(\epsilon=1/128\) against the pulled-back line, leaving height coefficient \(1/64\). One takes a maximum over finitely many rounded vectors and all isolated or singular image points. This is uniform in \(N\). A finite map pullback of the line is ample. The bound fits the support coefficient, with the remaining literal test
\[
                 64+d\,C_9(d)\ \le\ \operatorname{ack}(13,d+29)
 \tag{32}
\]
for nonnegative \(C_9\), enlarging it to cover the one-zero case. This is a sufficient test using the indicated bound.

**A separate septic certificate [implication | unchecked | class].** For \(N=7\) alone use the fixed smooth Fermat surface \(\sum z_i^7=0\subset\mathbb P^3\), \(z_i=x_i(c_i/c_0)^{1/7}\), over \(F'=F((c_i/c_0)^{1/7})\). Then \(7h(z)=h(w)\) and the degree cap over \(\mathbb Q\) is \(343d\). One has
\[
             d(F')\le D_F+\tfrac67s_c+4\log7 .
 \tag{33}
\]
At residue characteristic different from seven, adjoining roots of units is unramified after residue extension, so adjoining one seventh root of a uniformizer suffices for the whole ramified part. Thus the tame indices are at most seven and the normalized different fraction at most \(6/7\), supported on coefficient primes there. Above seven the local different exponent is at most \(e_w-1+e_w v_F(e_w)\) in the base normalized valuation. This follows by removing the unramified part and differentiating a uniformizer's Eisenstein polynomial, whose nonzero derivative terms have distinct valuations modulo \(e_w\). Since \(e_w\le343\), the normalized contribution is at most \(4\log7\) after summing. The field of the point may be smaller, which only helps.

In this call take \(D=\varnothing,\ K_X=3H,\ A=H,\epsilon=1,\ C=0\) with the standard heights. Off the prescribed cut \(2h(z)\le d(F')\). On each surviving curve of degree \(m'\) with normalization genus \(g'\ge2\), take \(\epsilon=(g'-1)/(2m')\) against the pulled-back line. The divisor \(K_C-(g'-1)H/m'\) has positive degree and its height has a computable lower bound by a basepoint-free multiple. Passing to a fixed splitting field, using (33) and including all isolated exceptions gives
\[
 h(w)\le L_d(D_F+\tfrac67s_c)+C_7(d),\quad
 L_d=\max\left(\tfrac72,\ \max_C 14m'/(g'-1)\right).
 \tag{34}
\]
The finite list depends on \(d\). Remove curves in the pair-cancellation locus and treat coordinate boundaries by the line argument. Thus a concrete certificate consists of the genus checks and
\[
       (6/7)L_d\le\operatorname{ack}(13,28),\qquad
       L_d+dC_7(d)\le\operatorname{ack}(13,d+29).
 \tag{35}
\]
No assumptions on the field heights of the \(c_i\) enter the support coefficient. In particular the uniform-in-\(d\) cost of the support is a genuine separate test.

**What would actually refute the height statement [implication | independent_audit | class for the geometric filter].** On a normalized sum-zero image let \(g\) be its genus and \(b_7\) the number of branches whose primitive orders are not all divisible by seven. A connected degree-\(h'\) Kummer lift satisfies
\[
 2g'-2=h'(2g-2+6b_7/7),\qquad m'=h'm/7 .
\]
A single active branch is impossible by summing ratio orders. Nonpositive defect requires exactly \((g,b_7)=(0,0),(0,2),(1,0)\). A noncancelling low-genus lift would give unbounded heights over one number field for \(c_i=1\), after adjoining a parametrizing point or an elliptic point of infinite order. Such a point exists by taking bounded-degree points of unbounded height from a finite map to the line and using canonical height and Northcott for torsion. This would contradict even a free height statement. [5401727 §F](astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L144-L257) and [the independent update](ACTIVE_ERRATA.md#L107) exclude rational two-active degree 22 and the elliptic degree-14 two-pair case. The audited rational floor here is **28**. The first possible elliptic degree remains 14 with further restrictions. The newly proposed floor 29 is separated in §2. Neither a low-genus counterexample nor an all-degree exclusion follows from the finite tests.

### 1.11 A sharp one-dimensional test and the actual explicit bound in 383

**PROVED-FULL [equivalence | unchecked | class].** On the standard three rows \(X,Y,-X-Y\), put \(z=(X,Y,-X-Y)\), \(h_X=h(X,Y)\). For nonzero coordinates let \(\Lambda_{\bar T}\) be the sum of the three full primitive coordinate orders outside \(T\), weighted by \(\log Nv/d\). At every finite place the two and three coordinate sup norms agree. The maximal selected signed score for Row 18, attained by omitting a largest value at each place, is exactly
\[
                   2h_X+h(z)-\Lambda_{\bar T}.
\]
Indeed \(Q_S=3h(z)-\Lambda_{\bar T}\), and changing the denominator at infinity costs exactly \(2(h(z)-h_X)\). Consequently the literal assertion for these rows with **all** frames is equivalent to
\[
 \Lambda_{\bar T}\le h(z)-\delta h_X
       \quad\Longrightarrow\quad h_X\le 2^{b(2,3,d,n)}(1+\Delta+\Sigma_T).
 \tag{36}
\]
If a coordinate is zero it supplies a height-zero normal. Otherwise above the cutoff the only possible normal has height \(h_X>144\), which proves both directions. This test has no losses from EV, arithmetic Bézout, extra field degree, or changing a strict inequality.

Over \(\mathbb Q\), write \(z=(a,b,-a-b)\) with coprime integers, \(M_0=\max(|a|,|b|),\ M=\max(M_0,|a+b|)\). Then \(\exp\Lambda_{\bar T}\) is the prime-to-\(T\) part of \(|ab(a+b)|\). At \(n=0,\ M_0>1\) the right side in the premise exponentiates to \(M/M_0<2\), since equality would require \(a=b\). Thus the premise is exactly that the three are \(T\)-units. The omitted height-zero case automatically satisfies the conclusion. For positive coprime \(A+B=C\), choosing \(a=C,b=-A\) makes \(M_0=C\). Conversely any signed triple gives such a positive triple by signs and permutation. Taking the minimal \(T\) proves that (36) at \(d=1,n=0\) is **equivalent** to
\[
          \log C\le 2^{96^{76}2^{14}}\bigl(1+\log\operatorname{rad}(ABC)\bigr)
 \tag{37}
\]
for every positive coprime triple. In particular an uncontrolled single point on a line cannot be dismissed merely by counting exceptions.

**PROVED-FULL [implication | unchecked | class].** The separate [integer appendix of 383, 7888–7916](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L7888-L7916) states
\[
 C\le\max\{\operatorname{tower}_6(10^{15}(1+\lceil1/\xi\rceil)),\ \operatorname{rad}(ABC)^{1+\xi}\},
 \qquad \operatorname{tower}_0(x)=x,\quad\operatorname{tower}_{i+1}(x)=2^{\operatorname{tower}_i(x)}.
\]
For the **line** estimate (23) take \(\xi=\eta/(1-\eta)\), so \(1+\lceil1/\xi\rceil=2a_2u\). In the radical alternative \(\Lambda_{\bar T}\ge (1-\eta)h(z)-\Sigma_T\). In the other alternative use \(h(z)\le(\log2)\operatorname{tower}_5(2\cdot10^{15}a_2u)\). This gives the latter number as an admissible \(C_{\rm line}\). Thus, conditional just on the appendix, (24) is explicit over \(\mathbb Q\), for example throughout the infinite family
\[
 r\ \ge\ \operatorname{tower}_4(2\cdot10^{15}a_2u)
\]
of the moving direct sums in §1.6. Indeed \(C_{\rm line}\le 2^r\), \(b\ge r^2\), and in that range \(2u(a_2 2^r+P^3)<2^{r^2}\) for \(R=r+a_2\). Extra unused rows increase the literal budget. This example is intentionally coarse. It trades rank for an entirely explicit EV-side allowance. For \(r=2,R=3,d=1,n=0\), even after taking the logarithm once, the appendix allowance far exceeds (37). It is a bound on the size of an integer, while the relevant target is a multiplier on its logarithm.

### 1.12 Independent finite checks

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [standard-library verifier](../checks/astra63_w20_effective_subspace_r2_formula15_and_4file_chain_check.py) ran on the existing AWS worker under Python 3.12.3 in `w20_astra63_effective_subspace_r2_formula15_4file_chain/v2`. The retained version `v1` lacked the last rational-line stage. Adding it changed the script hash, so `v2` recomputed all stages with the earlier journal preserved. From the repository use `python3 -B attacks/checks/astra63_w20_effective_subspace_r2_formula15_and_4file_chain_check.py`. The run included `--tex` pointing to the pinned 383 `build/main.tex` and `--journal ../stages.jsonl` in the isolated worker copy. The trusted local journal is append-only, with receipts bound to all input pins and the script. A second invocation reused all ten stages and matched every field except the resume counter.

| Check | Outcome and scope |
|---|---|
| [Sources and mutations](../checks/astra63_w20_effective_subspace_r2_formula15_and_4file_chain_check.py#L47-L164) | All four members byte-identical, absent unit file confirmed, R7 and V:A pins matched. **85/85** changed source clauses rejected by the designated line checks with the file hash bypassed for those tests. Counts were 35 Subspace, 14 Roth, 20 Ridout, 16 FourTerm. |
| [Windows and kernels](../checks/astra63_w20_effective_subspace_r2_formula15_and_4file_chain_check.py#L166-L260) | 3,456 exact window/price tests at ranks 2, 3, 4, 5, 6, 8 including equality and one-over on a proxy budget. 360 weighted polynomial systems with 1,848 flags. The latter use \(y_j=a^{h_j}\), triangular polynomial changes and actual exponent collisions. |
| [Cuts and flags](../checks/astra63_w20_effective_subspace_r2_formula15_and_4file_chain_check.py#L262-L331) | 4,374 recurrence steps, 80 polynomial substitutions, 2,142 circuit constraints, 33 proper nonempty star flats and 872 pairs of complete flags. These check numerical propagation, not the arithmetic intersection theorem. |
| [Consumers](../checks/astra63_w20_effective_subspace_r2_formula15_and_4file_chain_check.py#L333-L393) | 154 constant comparisons, 375 prime fibres, 1,374 signed integer unit examples and 28,224 ramification divisibility tests. No exhaustive septic proof or bound on an EV search. |
| [Rational line](../checks/astra63_w20_effective_subspace_r2_formula15_and_4file_chain_check.py#L431-L474) | 954 primitive signed triples, 11,788 support choices, 58,940 comparisons of the optimized local frame product with (36), and 11,784 precision-zero unit checks at positive height. |
| [Arithmetic controls](../checks/astra63_w20_effective_subspace_r2_formula15_and_4file_chain_check.py#L395-L429) | **25/25** paired good/bad arithmetic fixtures distinguished. Overall **110/110**, zero survivors. These are finite tests of formulas and clauses. They do not verify the paper proof. |

Stage result SHA-256 `9f41e90c5e5ad2e1d8eda243323a68e371fb2ababf45eeb65330efdd9aa41e6c`. Fresh stdout `890d223c763ee3e42f3bb7a6462a81818c45e6450b6748647534db891c09794d`. Resume stdout `38ae79d846220013b5728d1dde8ee6b39f791604bbc67e1ee826da309d4e7368`.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**CONDITIONAL [implication | unchecked | universal].** This table separates what each input pays. A free bound allows replacement of a printed multiplier by a computable one with the stated parameters.

| Target | R1 all ranks with a computable multiplier | Literal Row 18 | Direct EV or other indicated input |
|---|---|---|---|
| 18 EffectiveSubspace | Printed normal, computable threshold subject to the R1 proof | Premise | EV and R1 give the free statement. Two flags need no premise. Equations (18)–(22), (24) and (36) state quantitative tests. |
| 16 EffectiveRoth | Free by (26) | Free by (26), cubic comparison fails | Quadratics unconditional. Fixed polynomials use one line. Moving \(e=3,4,5\) use dimensions at most 1, 2, 3. Uniform printed cost open. |
| 15 EffectiveRidout | Free by §1.7 | **Entire printed file** by audited R7 | One line for fixed \(f\), dimensions 2 and 3 for moving degrees 2 and 3. No supplied uniform numerical rate. |
| EffectiveUnitEquation | Separate three- and four-unit corollaries | Explicit (28) | Line and plane bounds in §1.9. No such member to close. |
| 21 FourTermEquation | Large \(N\) depending on \(d\), degree-dependent support cost | Printed (30) and the indicated support-restricted family | Computable field cost for \(N\ge9\) and one zero. Septic requires the surviving genus and price tests (35). |

**Minimum promotion gates.** Independently audit (17), the conversion of the selected norms in (18), and the use of the metric in (19)–(22), in addition to [R1's fixed-image proof](astra63_w20_effective_subspace_row18_allrank_descent.md#L312-L318). For literal purposes bound one useful choice of all the \(C_Z,u_Z,v_Z\) and the associated fields along the tree, or bypass that tree. The test on a standard rational line is already (37). The smaller Roth target needs a new cost bound or a different implication. For FourTerm the numerical field comparison (32) remains independent of the septic geometry. After the source pin, [08a82ad, §§1.6–1.8 and residual table](astra63_w20_polyval_conjugate_shift_fourterm_deg28_fueter.md#L315-L324) and [erratum 109](ACTIVE_ERRATA.md#L109) proposed excluding all 196 degree-28 signatures, hence rational floor **29** [theorem | unchecked | class]. Degrees 29 and 30 remain open because of the mixed quadratic term. The distinct-residue exclusion through 35 does not apply to every signature. Use the independently audited floor 28 pending review of this update.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH [conjecture | unchecked | class].** In (36) only cut points satisfying a full-order inequality matter. On the rational line their *excess over the radical term* can be tiny even when the defining polynomial has huge height. A search certificate bounding that excess directly on the exceptional factors, using prime-power divisibility in the three coordinates, might be substantially smaller than a simultaneous degree and coefficient bound. The projection obstruction below suggests retaining simultaneous information about several different divisors before passing to their individual sums. Neither idea supplies an estimate here.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

### 4.1 Exactly what proper linear projections lose

**REFUTED [counterexample | unchecked | class].** Consider the following precise relaxation. Assign nonnegative weights \(w_i\) (in units of \(h\)) to distinct nonzero projective rows. Allow **every** proper row subspace \(U\) the zero-error constraint \(\sum_{L_i\in U}w_i\le\dim U\). This is also the test by projected HN intersection weights on local profiles having just one positive row per place. On a spanning circuit \(e_1,\ldots,e_r,\sum e_i\), every proper \(k\)-space contains at most \(k\) rows. Thus
\[
             w_i=(r+\delta)/(r+1),\qquad 0<\delta\le1
\]
passes them all at total \(r+\delta\). The optimum is \(r+1\) by the individual tests, attained by all weights one. For any finite preassigned collection of linear projections of ranks \(2,\ldots,r-1\) and finite projected frame lists this profile can be tested locally by taking a generic contact with each individual row hyperplane. Avoid the kernels and all other pulled-back hyperplanes except those proportional to that row. The projected norm stays a unit on a suitable local chart and a frame can charge at most one proportional row, only if the row belongs to the projection's row space. These are consistent local tests. **No simultaneous global point of the asserted height is constructed.** There is no refutation of a nonlinear argument, a joint arithmetic constraint or Row 18 itself.

More generally the optimum of this relaxation is \(r\) exactly for a disconnected loopless represented matroid of full rank \(r\ge2\). In a direct sum the proper component tests add to \(r\), attained by a basis. For a connected matroid the average indicator of all bases has total \(r\) and is strictly below the rank on each nonempty proper flat. Equality would force every basis to attain the rank of that flat there. Extending a basis of the complement would then give complementary rank \(r-\operatorname{rk}(\text{flat})\), a direct sum. There are finitely many flats, so scale that average up slightly. It suffices to test flats since spanning the contained rows can only lower the dimension. For the connected star of §1.6 the optimum is **exactly \(9/2\)**. Sum its three rank-three tests and divide by two. The hub has weight zero and each arm row \(3/4\) for a matching feasible point. Indeed if the flat contains the hub, the arms occur in pairs of rank one modulo the hub, with at most two such pairs. Otherwise at most one row per arm occurs and these are independent. Thus this relaxation cannot force a strict result at \(n=1\) in that example. The printed argument at \(n=0\) has positive slack.

### 4.2 Numerical and source obstructions

**BARRIER [counterexample | unchecked | instance].**

* For the cubic \(f=X^3-2,\ e=3,\ D=6,\ n=0\), the exponent of the Roth multiplier is \(2^{64}3^5=4482558809911421042688\). In (26) just the Row 18 exponent is \(96^{76}7^7 2^6 4^7\), already larger before any field or height costs. Even \(b(2,3,1,0)=96^{76}2^{14}\) exceeds it. Taking \(S=\varnothing\) in Ridout leaves its much larger multiplier and its coprimality clause. This falsifies these proposed numerical dominations only.
* V:A specifies no uniform numerical bound on its returned defining equations or their heights. This issue survives **prescribed intercept zero**. Any valid line cut over \(\mathbb Q\) can be enlarged by one arbitrary rational point \([1:M]\), or arbitrarily many such points, preserving the conclusion and effectivity. On a curve their degrees as a union grow with their number and the height of a point grows as \(\log M\). Even fixed degree of the extra component gives no coefficient height control. Thus no such bound can hold for **every** admissible output. This leaves the optimization over valid cuts open. The appendix allowance at \(a_2=u=1\) is \((\log2)\operatorname{tower}_5(2\cdot10^{15})\), whereas \(96^{76}2^{14}<2^{515}\). Substituting that allowance unchanged cannot pay (37).
* In (29) taking just coefficient primes can miss coordinate primes. At \(N=7,\ c=(1,1,1,-1),\ x=(3,1,1,\sqrt[7]{3^7+2})\) the pair checks hold, \(S_c=\varnothing\), yet the ratio \(3/1\) is a nonunit over 3. Including all of \(T_w\) via (28) costs \(8dB_3/N\) times \(h(w)\) in the four-term bound. This exceeds one even at \(d=1,N=7\) as a numerical absorption test. In the curve argument the Wronskian lower coefficient at seven is \(-1/21\) and at the excluded eight it is zero. Neither failure establishes a counterexample to the full target.
* The archive contains no regular member named `EffectiveUnitEquation.lean`. There is no legitimate way to certify a fifth literal conclusion or supply its SHA-256 from this input. The separate lemma (28) is provided with its exact assumptions.

### 4.3 Proposed rows for ACTIVE_ERRATA.md

| Source | Claim being restricted | Verdict | Replacement and evidence |
|---|---|---|---|
| Row 18 R2 §§1.5–1.6, 4.1 | Proper linear projection inequalities alone recover all high scores | REFUTED for the stated relaxation | A spanning circuit attains \(r+1\) and the rank-four star \(9/2\). Simultaneously split flags and the positive-slack star survive. No global counterexample. |
| Row 18 R2 §§1.2–1.4, 1.11 | A prescribed intercept bounds the exceptional recursion for every valid EV output | REFUTED for arbitrary outputs | Rational point padding works even at intercept zero. Seek one good output meeting (18)–(22). The standard rational line at zero precision is exactly (37). |
| Row 18 R2 §§1.7–1.10 | Count a five-file printed chain | GUARD | Only R7 closes a whole requested consumer. Unit file absent, cubic exponent overspent even at three rows, FourTerm has the restricted slices (30) and separate tests (32), (35). Preserve audited §F exclusions. |

## 5. DO-NOT-REDO & KILL CRITERIA

* If a proof uses only proper-flat scores, test a spanning circuit before trying additional projections. For a specific matroid compare its optimum with \(r+\delta\) and retain strict slack.
* If the polynomial lift solves for relations of unspecified denominator degree, use the finite kernel (17) and account for the image coefficients separately via (22).
* If a proposed exceptional bound controls only a count or an intercept, test one rational point of unbounded height. For the canonical three rows start with (36), including equality.
* If using Row 15 at empty support, retain primitivity and the actual multiplier. If applying Roth to an unreduced pair, use (25) or an equivalent denominator argument.
* If a FourTerm proof charges only coefficient support, check the example above. If the Wronskian slope is nonpositive, stop before applying the curve payment. Check both Ackermann slots independently.
* No shared erratum, tracked source, build or commit was changed by this lane. The Markdown digests below replace only the 64 hexadecimal digits of the report and inbox slots by zeros in each document. The verifier digest is literal.

```yaml
completion_record:
  proved: "[implication | unchecked | universal] Conditional on R1 linear isolation and the fixed-image estimate, a bounded polynomial kernel replaces the function-field denominators in all ranks. [theorem | unchecked | class] Simultaneously split flags give literal Row 18 unconditionally. [equivalence | unchecked | class] Standard rational rank two at n=0 is exactly (37). [implication | kernel_verified | universal] Prior R7 gives 18 to 15. [theorem | unchecked | finite_test] AWS rejected 110/110 mutations."
  open_assumptions: "EV and the R1 fixed-image proof remain conditional. No general printed 18, all-degree 16 or full 21 follows from the costs obtained. No unit-equation member exists. The septic floor 29 is pending review."
  hunches: "Control the excess of the height over the radical cost on exceptional factors, initially for the exact line test (36)."
  refuted: "All proper-flat payments can miss the gain on a spanning circuit. Prescribing the EV intercept does not bound every cut. The cubic numerical domination and the five-file inventory fail. See section 4 for proposed errata."
  do_not_redo: "Test circuits before using only proper flats. Retain every terminal height and the true Roth denominator. Keep the two FourTerm Ackermann comparisons separate."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — removes the branch-dependent lift degree and gives a sharp obstruction to proper linear projection tests."
  audit_needed: "Independently audit the kernel estimate (17), cut propagation (19) to (22), simultaneous flags, exact line criterion and the support and field terms of (30) and (35)."
  next_attack: "Prove a direct bound on the excess in (36) for the exceptional rational factors of the three-marked line."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_effective_subspace_r2_formula15_and_4file_chain.md 1aaf7e3593c8a3c0472cc478df1862852667dc99a2a5fc096e9bcc01bae8cedd"
    verifier: "attacks/checks/astra63_w20_effective_subspace_r2_formula15_and_4file_chain_check.py be45ec7b0e03aa5f5b5cbcf198f0f0d98c55b8efe8bd02a361d58688d767c04e"
    inbox: "wiki/inbox/20261213-033546_astra63-w20_effective-subspace-r2-4file-chain_0a62.md c517cff9eed63ee5b4b9585b6606a91b9b369e62bf6b2b293ac71ee24f779f3b"
```
