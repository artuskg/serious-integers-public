# Row 18 · An all-rank descent with the printed normal and a computable height cutoff

**Paper verdict.** I obtain the all-rank implication from effective bounded-degree truncated Vojta on fixed projective presentations, including rank five (§§1.1–1.9). The implication is new here and **unchecked**. The proof replaces the moving geometry by fixed images of monomials times linear forms. On each image, a flat graph gives the support comparison. Ordinary logarithmic HN filtrations give all the determinant inequalities **before** any fractional weights enter. The two numerical bounds in Row 18 have different outcomes. The original-field normal fits, with coefficient 27 at rank five. The proof gives an algorithm for the height multiplier. The comparison with literal `singleBound` is open. Gate C remains **0/6**. No change to the accepted 21/28 register.

**Source pin.** SI `eda48898a63ebe86339f9bfeadada36e5fbdaf99`, *archive* *(private archive)* SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`, [Row 18](../../statements_only/statements_only/EffectiveSubspace.lean#L1-L77) `6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7`, [Row 39](../../statements_only/statements_only/VojtaConjecture.lean#L334-L388) `85338fc1fa5666d25dfffaa21159c13a87d9a3db852a3f4a45e1ea6f7d69fcfd`. Both extracted members match byte for byte. No Lean build or kernel claim. [Graph](astra63_w20_41file_archive_closure_map_and_standalone.md#L24-L34) and [Row 18](astra63_w20_41file_archive_closure_map_and_standalone.md#L290) record four direct consumers 15, 23, 31, 32 and the joint use in 22 with 06 and 27. None is credited here as a new printed closure.

## 1. LOAD-BEARING PROVED

New proofs carry `unchecked` until independent audit. Only the explicitly attributed prior audits below have independent status. The finite tests certify their stated instances. The implication is a paper proof with a named hypothesis, so the arithmetic premise and the remaining numerical comparison are listed separately in §2.

### 1.1 Statement and exact interface

**PROVED-FULL [implication | unchecked | universal].** Assume EV, the following effective subcase of [V:A, lines 223–287](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L287). On every specified smooth geometrically integral projective variety over a specified number field, for a specified reduced strict normal crossings divisor (possibly empty), very ample auxiliary bundle, projective height presentations, fixed finite exclusions including infinity, relative degree cap and positive rational tolerance, one can compute the proper exceptional closed set and an additive upper bound for
\[
 h_{K_X+D}(P)-N^{(1)}(D,P)-d(F)-\epsilon h_A(P),\qquad
 d(F)=\log|\Delta_F|/[F:\mathbb Q].
\]
Here the input field in the inequality is the field of the point over the specified base. Section 1.3 gives the change to a common field and the alternative input from the archive. No assertion about the proof of V:A is needed.

For every \(r\ge2,\ R,n\ge0,\ d\ge1\) there is a **computable** \(C(r,R,d,n)\) with the following property. Use *all* the binders of [lines 61–65](../../statements_only/statements_only/EffectiveSubspace.lean#L61-L68), with \(d=[K:\mathbb Q]\). Put
\[
 h=h(x),\quad H=\max_j h(1,L_j),\quad
 E=1+H+\log|\Delta_K|+\sum_{v\in T}\log Nv,\quad
 \delta=1/(n+1),\quad \gamma=\delta/r .
\]
If \(h>CE\), a nonzero input row annihilates \(x\), or the **largest maximum-slope subspace \(M\) of rows defined in §1.2 is proper and contained in \(x^\perp\)**. In particular a nonzero \(y\in K^r\) with \(y\cdot x=0\) satisfies
\[
 h(y)\le A_r(H+\tfrac12\log r),\qquad
 A_r=\max_{1\le k<r}(r-k)\bigl(\tbinom rk-1\bigr).
 \tag{1}
\]
The vanishing-row case costs at most \(H\). If \(R<r\) the frame premise fails. Arbitrarily many finite places are permitted. The algorithm uses neither a bound on their number nor the input field as an extra argument.

**Prior scope [implication | independent_audit | class].** [B528](../../wiki/pages/10-verified-building-blocks.md#L2716-L2720), [the dependency guard](../../wiki/pages/01-dependency-graph.md#L5-L7) and [the deciding audit](opus55_audit_w20_c6f0ed7_ef917bc_54988fc.md#L63-L109) accept the linear isolation and reduction in [B4.1–2](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L213-L260). The qualification concerns B4.3–6. Beyond [rank four](../wave-18/astra_w18_rank4_vojta_subspace_septic_and_bmy_joint_cusp.md#L34-L110) the case analysis faces a threefold with Gauss image a surface and a plane with two relations in five coordinates, as well as higher jet types in general rank [rank-five proposal](astra63_w20_spar2_bmy_cluster1_collapse_vojta_iter_and_tail.md#L155-L191). A score estimate solely on the original ambient open leaves its curved exceptions untreated. [R6, under its landed filename](astra63_w20_lane4_r6_hostile_audit_w20_big3_salvage.md#L198-L266) gives a determinant test on a restricted class and a small normal *given membership*. [R7](astra63_w20_lane4_r7_r29_noncm_ls_and_laurent_53130.md#L212-L242) allows klt ambient, lc Cartier support and positive numerical multiples of a single polarization. See [audit 7](carbon_w20_crossfamily_audit_05dcca4_545219c_dc12a72_ab1afe8.md#L75-L76) and [audit 10](carbon_w20_crossfamily_audit_ee7233d_a7e534a_e6018d0_ec77fdb.md#L130-L132). Section 4 gives a rank-five obstruction to using just that ambient payment on every image.

### 1.2 Linear HN isolation, short normals and a finite rational list

**PROVED-FULL [theorem | unchecked | universal].** The following uses the metric argument of B4.1 with complementary minors as in R6. It also makes the space selected by real weights accessible to a finite calculation over the row parameters.

Use the absolute sum convention \(\sum^*_v\), meaning weights \(w.\mathrm{mult}/d\) at infinity and \(1/d\) at finite places with the archive finite absolute value \(Nv^{-\mathrm{ord}_v}\). [Lines 20–40](../../statements_only/statements_only/EffectiveSubspace.lean#L20-L40) call the product `relativeLogHeight`. Its log divided by \(d\) gives the projective height. The list alone prefixes a 1 to each row. Remove zero rows and return any nonzero vanishing row. Write \(S\) for all infinite places and \(T\). The negative log product divided by \(d\) is at least \((r+\delta)h\). At each selected place put
\[
 p_{iv}=\max(0,\log(\|x\|_v/|L_i x|_v)),\qquad
 U_{v,t}=\langle L_i:\ i\text{ in this frame},\ p_{iv}\ge t\rangle,\quad t>0.
\]
Let \(w_U\) be the weighted sum of lengths with \(U_{v,t}=U\). In the geometric row space \(V\) set \(b(B)=\sum_U w_U\dim(B\cap U)\). Frame independence gives \(b(V)=\sum_v^*\sum_i p_{iv}\ge(r+\delta)h\). All terms are invariant under lifting the selected places to an extension with their local degrees. This is a multifiltration on a vector space. No adelic lattice estimate is used to infer finite-height membership.

Intersections show supermodularity of \(b\). Finitely many incidence patterns give a maximum slope \(\mu\ge(1+\gamma)h\), and summing maximizers gives the unique largest one \(M\). Put \(k=\dim M\). For \(k<r\), the arrangement \(A_U=U\cap M\) on \(M\) has maximum slope \(\mu\), and \(B_U=(U+M)/M\) on the quotient has maximum \(\nu<\mu\) by taking inverse images. For \(a_U=\dim A_U\), the common linear conditions
\[
 p\in\bigwedge^{a_U}U\wedge\bigwedge^{k-a_U}V\quad(w_U>0)
 \tag{2}
\]
cut out exactly the line \(\bigwedge^k M\) even among general alternating tensors.

Here are details of the last assertion. For a weighted arrangement with maximal slope \(b_*\), choose a Hermitian metric with weighted sum of orthogonal projections at most \((b_*+\xi)I\) for any \(\xi>0\). If there is a proper nonzero maximizer, induct on it and its quotient, and scale the first summand of a splitting to zero. Each subspace tends to the direct sum of its intersection and projection. If there is none, the whole space is the maximizer. Minimize the weighted sum of log norms of transformed nonzero Plücker representatives under determinant-one transformations. For divergent ordered log singular values \(b_1\ge\cdots\ge b_l\) take a converging subsequence of right frames. The greedy nonzero pivot minor in the limiting frame stays bounded below. The number of its indices after \(j\) equals the dimension of intersection with the limiting suffix \(V_j\). Summation by parts bounds the objective below up to a constant by
\(\sum_{j<l}(b_j-b_{j+1})(b_*(l-j)-b(V_j))\), which diverges by strictness. At the minimum differentiation in traceless Hermitian directions gives the claimed projection identity, with trace fixing the scalar. Dimension one is immediate.

Take the first nonzero graded term of \(p\) in (2) for the filtration by at least \(j\) factors of \(M\). For each \(U\) separately a common adapted basis for \(M,U\) shows that this term in \(\bigwedge^j M\otimes\bigwedge^{k-j}(V/M)\) has at least \(a_U\) factors in \(A_U\oplus B_U\). Use the two metrics just proved. The sum over tensor slots of the orthogonal projection counts these factors. Its weighted expectation gives \(k\mu\le j(\mu+\xi)+(k-j)(\nu+\xi)\). Letting \(\xi\) decrease gives \(j=k\), proving (2). The incidence patterns and linear equations can be tested after embedding the finitely generated data in \(\mathbb C\).

Complete each \(U\) by its own original frame. In that basis each forbidden Plücker coordinate is zero. Its equation in standard coordinates is, up to common scalar and signs, the wedge of the complementary \(r-k\) **original** rows, by the complementary-minor identity. Choose \(\binom rk-1\) independent equations. At infinity the Euclidean norm of each equation is at most the product of the corresponding row sup norms times \(r^{(r-k)/2}\) by Hadamard. At finite places take the sup norm without this factor. Wedge the equations once and dualize to get (1) for the Plücker line. Contraction by coordinate covectors gives a nonzero row in \(M\) without increasing height. All operations use the ground field.

Consequently there is a finite list, depending only on \(r,R\), of **polynomial** arrays of rows whose span at the input can equal \(M\). Enumerate these equation choices and all contractions of the maximal-minor vector, allowing the whole space separately. Degrees for a chosen \(k\) are at most \((r-k)(\binom rk-1)\). The pointwise HN proof guarantees an applicable array. Tests of slope optimality or real weight comparisons are unnecessary in constructing the uniform bound. Whenever the argument below uses the array as \(M\), it is the actual maximizing choice at that point.

### 1.3 Common field, place costs and effective arithmetic input

**PROVED-FULL [implication | unchecked | class].** Fix finitely many schemes, maps, divisors and heights over algebraic numbers. Choose one number field \(k_0\) of definition after the geometric construction. With \(F=Kk_0\) one has \([F:k_0]\le d\) and \(d(F)\le d(K)+O_{k_0}(1)\) effectively. Indeed an integral primitive element of \(k_0\) has minimal polynomial over \(K\) a factor of its integral rational polynomial. At the root, its derivative divides the latter derivative integrally. The relative different divides the monogenic order different in this valuation bound, so the absolute normalized extra cost is bounded by the log norm of the fixed derivative divided by the fixed degree. The selected finite mass in \(F\) is at most \(\sum_{v\in T}\log Nv/d\) by \(\sum ef=[F:K]\).

A quotient point may have smaller field \(F_0=k_0(P)\). For each good prime of \(F_0\) with one contact the lost fraction on extension is
\[
 1-\frac{\sum f_w}{[F:F_0]}=\frac{\sum (e_w-1)f_w}{[F:F_0]} .
\]
The different exponents are at least \(e_w-1\). Consequently \(d(F_0)+N^{(1)}_{F_0}\le d(F)+N^{(1)}_F\), using the same fixed exclusions. Apply EV with a **fixed** set containing all bad model primes and infinity. Delete the selected finite primes upstairs at the cost just computed. There is one contact per prime on the target, even above a crossing. Every comparison of individual source counts below takes place in the common field \(F\).

All bounded costs here and below are computable. For clarity, on a fixed projective presentation use differences of globally generated bundles, giving the two sets of sections. To compare generating systems, on each projective coordinate chart dehomogenize on a largest coordinate so the affine coordinates have norms at most one. Trivialize on a finite principal cover. Clear denominators, use an identity expressing 1 in the covering functions to choose a principal open with denominator bounded below, and another such identity in the generating sections on that open. Polynomial coefficient norms then bound both directions at the place, with triangle factors only at infinity and unit bounds away from a computable finite set. Tensor products correspond to all pairwise products of generators. For an effective divisor use its section times generators of a high twist in a generating system of the twisted line, yielding local lower bounds. A rational map given on an open by equal-degree forms has height at most their degree times the source height plus a computable coefficient cost. All chart complements needed for rational comparisons may be excluded. Support inclusions spread by clearing the denominators in radical ideal identities on finite charts. These rules bound **partial** sums of local comparison errors uniformly over changing selections and extensions.

**Archive alternative.** The bounded-degree [explicit branch](../../statements_only/statements_only/VojtaConjecture.lean#L294-L345) suffices in place of EV. For smooth projective varieties and SNC pairs split over the fixed field, the usual top rational form gives the divisor of [lines 134–162](../../statements_only/statements_only/VojtaConjecture.lean#L134-L166) by a local differential basis. The crossing equations use part of a regular system in the completed stalk, with the stalk itself as flat formally smooth extension. A very ample divisor has the required section growth and supplies the independent ratios. Choose finite nonempty affine trivializations with nonzero coordinate-ring generators padded by ones, adding constant-field generators to chart zero. Select a transcendence basis from them. Clearing coefficients in algebraic dependences gives the [atlas size and equation bounds](../../statements_only/statements_only/VojtaConjecture.lean#L218-L238) and `AlgOfSize` for the form multiplier and sections. Use the chart comparisons above with [coordinate bound M](../../statements_only/statements_only/VojtaConjecture.lean#L274-L278) in place of 1. A sufficiently divisible integer times a power of \(M\) bounds both directions, since all coefficient denominators divide fixed integers and the Bézout identities involve fixed degrees. Increase the integer for the archimedean inequalities. This works with squared complex norms, for every \(M\), in particular at the required factorial. Use \(\epsilon\le1\). The height and count in [lines 178–186](../../statements_only/statements_only/VojtaConjecture.lean#L178-L186) acquire absolute units after the additional division by the base degree. At good finite places the minimum gives exactly the contact test. Use \(B_V=T(g+d[k_0:\mathbb Q],\lfloor1/\epsilon\rfloor)\). At \(\max(G(g),B_V)\) the exception in lines 312–314 is effectively enumerable by the finite integral polynomial bounds and the unit loci. Properness and the inequality are part of the premise. The existential bounds in [lines 347–354](../../statements_only/statements_only/VojtaConjecture.lean#L347-L354) alone would give no algorithm.


### 1.4 The fixed-image estimate and the flat graph

**PROVED-FULL [implication | unchecked | class].** Let \(Z\subset\mathbb P^{q-1}_{\overline{\mathbb Q}}\) be an integral linearly nondegenerate projective variety. Fix finitely many bases of linear forms with constant algebraic coefficients. For every rational \(\tau>0\), EV gives an effectively computable dense open and constant \(C_Z\) such that on it, in the field setting of §1.3 for a fixed degree cap,
\[
 P(z):=\sum_{v\in S_F}^*\sum_{i=1}^q
 \log\frac{\|z\|_v}{|\ell_{iv}(z)|_v}
 \le (q+\tau)h(z)+C_Z E . \tag{3}
\]
The chosen basis may differ at every place. For a zero-dimensional image \(q=1\), this follows from the finite heights of the scalar rows. Otherwise take a smooth projective resolution \(X\) with SNC total support \(D=\sum D_i\) of all row zeros. Put \(L\) equal to the pullback of the coordinate line, big and basepoint-free, and
\(m_i=\max_I\sum_{\ell\in I}\mathrm{ord}_{D_i}(\ell)\) over the allowed bases. Use the birational open and exclude the rows. Since \(\sum m_iD_i\) dominates each frame divisor, local comparison and the outside full counts give
\[
 P(z)\le\sum_i m_i(h_{D_i}-N_i)+O(1),\qquad
 0\le N_i\le h_{D_i}+O(1).
 \tag{4}
\]
Here \(N_i\) is the individual count outside the fixed exclusions and selected places. Using individual instead of union counts in (4) is valid because the outside *full* sum counts every order. The constants cover all choices since the list is finite.

For a dominant rational map \(f:X\dashrightarrow\mathbb P^p\), \(p>0\), let \(A_f\subset\Omega_X^1\) be the saturated generic cotangent image. Use **any subset** \(J\) of indices where the reduction of \(A_f\) at the generic DVR of \(D_i=(z_i=0)\) contains the conormal \(dz_i\). Put \(U=\det A_f+\sum_{i\in J}D_i\). Its line maps into \(\Omega_X^p(\log D_J)\), \(D_J=\sum_{i\in J}D_i\). In a primitive wedge the purely tangential terms are divisible by \(z_i\), exactly the condition for dividing by \(z_i\) in the log module. Extend across codimension two by local freeness. I claim a computable diagram with
\[
 \pi:X'\to X\ \text{birational},\quad g:X'\to Y,\quad
 V_0=g^*(K_Y+B)-\pi^*U\ \text{effective up to linear equivalence},\quad
 g^{-1}|B|\subseteq |V_0|\cup\pi^{-1}|D_J| .
 \tag{5}
\]
The divisor is taken from the line map below. There is no change of the point field. The following construction proves the delicate support step without a weak toroidalization hypothesis.

1. Resolve the graph to a smooth projective \(X_0\) over \(\mathbb P^p\). Choose a dense base open over which the map is smooth and exclude images of all nondominating components of the pullback of \(D_J\). In a relative projective embedding the family on this open defines a map to the Hilbert scheme. Take the closure of its graph on the base, then a smooth projective resolution \(Y\) with reduced SNC boundary \(B\) containing the complement of a possibly smaller good open. Pull back the universal family. It is flat, with the original integral generic fibre, hence integral by injection into the generic fibre on affine base charts. It maps to \(X_0\) by closed incidence, which holds generically and hence everywhere. Normalize to \(W\). The projection to \(X\) is birational. All fibres over \(Y\) have dimension at most \(\dim X-p\) by constancy of the Hilbert polynomial and finiteness of normalization. Thus **every vertical prime on \(W\) dominates a divisor on \(Y\)**. The normal source suffices at this stage.
2. At a horizontal prime the ordinary pulled-back base top wedge is primitive even after projection to tangential forms on that prime, by generic separability in characteristic zero. The pullback of the log form from \(U\) has at worst a normal log pole. As a rational multiple of the base wedge it must have regular multiplier, since a pole in the multiplier would give a tangential pole. This also handles a horizontal exceptional prime over \(D_J\). At vertical primes over the good open the map is smooth and the form is ordinary at their generic points, by the choice of open.
3. At any remaining vertical prime work in its DVR with parameter \(w\). It dominates a single generic boundary divisor, with parameter \(t=u w^e\), \(u\) a unit, and \(p-1\) other base parameters independent in the residue field. The pullback of the base log wedge has residue \(e\) times their nonzero tangent wedge. It is primitive in the log module. The pulled form from \(U\) is log at worst, since every pulled \(d\log z_i\) is an integral multiple of \(d\log w\) plus a regular form. The multiplier is regular. Where the form is ordinary the multiplier vanishes.
4. The rational line map thus has no divisorial poles and extends on normal \(W\). Its zero divisor is effective Cartier. Every component of the pullback of \(B\) lies in its support or that of the pullback of \(D_J\). This is a closed **support** inclusion everywhere, since the support of a nonzero effective Cartier divisor on an integral variety is a union of its prime components. Only now resolve \(W\) to \(X'\) and pull back this inclusion and the line map. This order of operations avoids any demand for fresh primitivity over a crossing.

At good outside primes (5) yields at most one target contact, paid by some \(N_i\), \(i\in J\), or a positive integral contact with \(V_0\). The latter costs at most \(h_{V_0}+O(1)\). At selected finite primes charge the mass of §1.3. Apply EV on \((Y,B)\) at the image, excluding the inverse image of its proper exception. Dominance makes the exclusion proper. Cancellation of \(h_{V_0}\) gives, with computable \(a_f,C_f\),
\[
 h_{\det A_f}+\sum_{i\in J}(h_{D_i}-N_i)
       \le \epsilon a_f h_L+C_f E .
 \tag{6}
\]
For instance \(a_f\) can be the degree of a homogeneous presentation of the auxiliary projective map on the original image chart. There is no Vojta invocation on singular \(W\). For effectivity one can enumerate smooth projective diagrams and verify the birational inverse, dominance, Cartier divisor identity up to a specified rational function and support inclusion by algebraic equations. The existence proof guarantees termination. Only finitely many such searches will be needed.

### 1.5 From integral logarithmic determinants to fractional cotangent slopes

**PROVED-FULL [implication | unchecked | class].** Work first in an exact geometric system. Let \(\alpha\) be additive on divisors modulo principal divisors, nonnegative on effective divisors, with \(\alpha(L)=1\). Set \(d_i=\alpha(D_i)\), \(0\le n_i\le d_i\). For every \(f,J\) of §1.4 impose the homogeneous constraint
\[
 \alpha(\det A_f)+\sum_{i\in J}(d_i-n_i)\le0 . \tag{7}
\]
The variables \(n_i\) are for individual counts. In particular, for a smaller log boundary only the corresponding \(n_i\)'s are charged.

**Geometric inputs and fields.** For any numerically trivial \(P\), both \(H_0\pm aP\) are ample for a fixed ample \(H_0\) and every positive integer \(a\). Hence \(\alpha(P)=0\), using a very ample multiple. Thus \(\alpha\) is movable in the convention of [Greb–Kebekus–Peternell](https://arxiv.org/abs/1408.4308) (GKP) and [Campana–Păun](https://arxiv.org/abs/1508.02456) (CP19), namely nonnegative on effective divisors. I use GKP §2, Theorem 4.2 for HN existence, uniqueness and additivity of maximum slope under reflexive tensor product, including boundary classes. I use CP19 Theorem 1.1 and its definition of algebraicity in §4 for an involutive saturated tangent subsheaf with positive minimum slope on a smooth projective variety. The arXiv source checks are GKP lines 414–416, 996–1006, 1033–1040, 1432–1442 and CP19 lines 136–139, 291–298, 766–770. No orbifold bracket theorem is needed.

These inputs apply over \(\overline{\mathbb Q}\) by extension to \(\mathbb C\). For precision, line bundles, curves and effective sections spread out and specialize over a connected finite-type base preserving numerical classes and intersection numbers, after shrinking to flat families. This proves agreement of the numerical tests in both directions. A complex saturated subobject of a given algebraic sheaf spreads with its torsion-free quotient. Shrink for flatness and fibrewise torsion-freeness, and specialize to an algebraic point. Rank and numerical determinant are constant, using a finite locally free resolution on a smooth base open. Thus maximal slopes and maximal ranks at that slope agree. Uniqueness descends the maximal piece, and induction descends the HN filtration. See also the related integral argument [Vojta manuscript lines 4997–5108](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L4997-L5108). Here we work over algebraic constants and require no Galois invariance of the arithmetic point.

**First take integral boundaries.** For every subset \(J\), put \(P_J=\Omega_X^1(\log D_J)\). For every nonzero coherent subsheaf \(G\subset P_J\) we have
\[
                    \alpha(\det G)\le\sum_{i\in J}n_i . \tag{8}
\]
Indeed, if this fails the HN prefix \(H_+\) of slopes \(\ge0\) has degree at least that of \(G\) and positive rank. The image of \(G\) in the negative quotient has nonpositive degree. The quotient of \(H_+\) by its intersection with \(G\) has nonnegative degree including its effective divisorial torsion. If \(H_+=P_J\), (7) for a generically finite map to projective space already gives (8). Otherwise
\(F_0=(P_J/H_+)^\vee\subset T_X(-\log D_J)\) has positive minimum slope and the quotient embeds into \(H_+^\vee\) of maximal slope at most zero. These statements use duality in codimension one. The Lie bracket of logarithmic vector fields modulo \(F_0\) is an ordinary bilinear tensor from \(F_0\otimes F_0\) to the quotient. It vanishes by the slope inequality, since the source has positive minimum slope and the image would be both a quotient and a subsheaf. Work reflexively off codimension two.

The saturation \(F_1\) in \(T_X\) is involutive by generic vanishing. Every torsion-free quotient of \(F_1\) receives a generically surjective map from \(F_0\), with positive-degree image and at most an effective addition in the determinant. CP19 gives a rational quotient with generic kernel \(F_1\). A transcendence basis of its field supplies \(p=\operatorname{rk}H_+\) independent first integrals. They can be taken over \(\overline{\mathbb Q}\), since annihilation by a fixed rational basis of \(F_1\) and independence of differentials are constructible equations and inequations in bounded-degree numerator and denominator coefficients, for the degrees of any complex solution. Thus \(H_+\) is the saturation of \(A_f\) in \(P_J\). At a DVR its determinant gains one copy precisely for \(i\in J'\subseteq J\) where the ordinary saturated fibre contains the normal covector. Indeed a lift of that covector has tangential coefficients divisible by the parameter and can be divided by it once. Without it tangential projection stays injective modulo the parameter. Now (7) for \(f,J'\) gives \(\alpha(\det H_+)\le\sum_{i\in J'}n_i\), the contradiction.

**Then introduce fractions.** If \(G\subset\Omega_X^1\) is saturated, let \(J(G)\) be all normal indices in the preceding DVR test. Apply (8) to its saturation in \(P_{J(G)}\). This gives
\[
 \alpha(\det G)+\sum_{i\in J(G)}(d_i-n_i)\le0
                 \quad\text{for every such }G . \tag{9}
\]
Take rational \(0\le t_i\le1-n_i/d_i\) if \(d_i>0\), and zero otherwise. Take a generically finite Galois cover \(p:Y'\to X\) clearing denominators along all \(D_i\), by adjoining roots of rational uniformizers, taking the Galois closure, normalizing and resolving equivariantly. This cover is solely geometric. The movable class upstairs evaluates a divisor \(B\) by \(\alpha(p_*B)/\deg p\). Pushforward respects numerical equivalence by projection against pulled-back curve classes on the smooth base, and sends effective divisors to effective divisors or zero.

In the generic pullback of \(\Omega_X^1\) use the reflexive lattice \(\mathcal E\) with generators \(w^{-e t_i}p^*dz_i,p^*dx_2,\ldots,p^*dx_l\) along primes above \(D_i\), where \(w\) is a uniformizer, \(e\) the index, \(l=\dim X\). Elsewhere use the ordinary pullback, including at exceptional primes. These are module generators in a pulled-back vector bundle. The lattice is coordinate independent since changing \(z_i\) by a unit contributes tangential coefficients divisible by \(z_i\), and \(et_i\le e\). It is coherent by taking the prescribed finitely many divisorial modifications between the ordinary and log pullbacks and reflexive hull.

If \(\mu_{\max}(\mathcal E)>0\), the unique maximal destabilizing term is invariant under the deck group. Its generic subspace descends by field descent to a saturated \(G\subset\Omega_X^1\). The same DVR test now adds exactly \(et_i\) upstairs for \(i\in J(G)\), zero otherwise. For a lift of the normal the tangential coefficients have order at least \(e\), so division by \(w^{et_i}\) is allowed. The remaining independent tangential pivots exclude any extra gain. Exceptional primes have degree zero. Summing \(ef\) over each prime downstairs gives degree
\(\alpha(\det G)+\sum_{i\in J(G)}t_i d_i\le0\) by (9), a contradiction. Hence every reflexive tensor power of \(\mathcal E\) has maximal slope at most zero by GKP. In particular the argument never brackets fractional derivations.


### 1.6 Jets and a terminating finite certificate for (3)

**PROVED-FULL [implication | unchecked | class].** For the coordinate section vector on \(X\) let \(c_j\) be the increment of the generic span of derivatives through order \(j\), starting with \(c_0=1\). A stopped span is closed under derivatives. Its Grassmann map has zero differential and is constant in characteristic zero, hence the full span by nondegeneracy. Thus \(\sum c_j=q\) by order \(q-1\). Form all determinants choosing \(c_j\) order-\(j\) rows in each block. They give a nonzero tensor
\[
 L^q\otimes\bigotimes_j\bigwedge^{c_j}\operatorname{Sym}^j\Omega_X^1
 \ \hookrightarrow\ L^q\otimes(\Omega_X^1)^{\otimes b},\qquad
 b=\sum j c_j\le q(q-1)/2 .
\]
In local étale coordinates changes of frame of \(L\) and of derivations add lower-order rows by the product rule. These terms vanish since the earlier blocks span the lower jets, or the earlier rows are dependent and the determinant is already zero. This verifies the tensor transformation on a dense open, hence everywhere by regularity. The injection is by symmetrization and alternation in characteristic zero. Retaining all entries avoids any assumption that a Hessian or a scalar invariant is nonzero.

For each coordinate tensor entry at \(D_i\) let \(v\) be its ordinary order and \(a\) its number of normal slots. Then \(v\ge0,\ v+a\ge m_i\). To see the second inequality, use a basis attaining \(m_i\), a constant linear change multiplying the determinant by a nonzero scalar. In a column of order \(c\), the operator \(z_i^u\partial_{z_i}^u\) with arbitrary tangential derivatives preserves the ideal \((z_i^c)\). Multiply each row by the corresponding power. Every product in the determinant then has order at least the sum of the column orders. Symmetrization preserves the lower bound. In the lattice of §1.5 the order is
\[
 e v+e t_i a\ge e t_i m_i .
\]
The saturated image of \(p^*L^{-q}\) in the tensor power has degree at least \(-q+\sum_i t_i m_i d_i\), and at most zero. Increase the rational \(t_i\) to their permitted endpoints. Thus the exact system (7) implies
\[
                  \sum_i m_i(d_i-n_i)\le q . \tag{10}
\]

**Effective extraction.** The system may be infinite. The argument below constructs a finite certificate independent of a search for a foliation. On this *fixed* \(X\) enumerate over the countable algebraic numbers all divisors, effective tests, principal identities, additive identities and independent rational tuples into projective spaces, with their eligible subsets \(J\). Generic ranks, saturation of the top minor by removal of common divisorial factors, and the conormal tests are computed by rational function and polynomial ideal operations. For each divisor \(A\) enumerate witnesses to \(b_AL\pm A\) being linearly equivalent to effective divisors. Bigness of \(L\) guarantees both for some positive integer \(b_A\). It follows that \(|\alpha(A)|\le b_A\). Include both witnesses whenever using that box constraint. Likewise bound the \(n_i\) using the \(D_i\) boxes. These choices can be dovetailed.

Adjoin the closed contrary bound \(\sum m_i(d_i-n_i)\ge q+\tau/2\). Compactness of the product of the boxes and (10) give a finite infeasible subsystem. Rational linear feasibility thus finds one after finitely many steps. In fact the unaugmented normalized system is feasible for the finite system when consistent, and the following extraction also handles inconsistency. Write each homogeneous inequality as \(\ell\le0\) and allow both signs of every equality. Farkas gives a finite nonnegative rational combination expressing
\[
         \sum_i m_i(d_i-n_i)-(q+\tau/2)\alpha(L)\le0 .
 \tag{11}
\]
For justification of homogenization, \(\alpha(L)\ge0\) since \(L\) is effective. At \(\alpha(L)=0\) the homogeneous box constraints force every variable occurring in the objective to vanish. At positive \(\alpha(L)\) normalize to 1. This proves validity on the finite homogeneous cone, hence (11) by duality, including the case with no positive slice.

For just these finitely many inequalities find the diagrams (5), choose the common field, and realize the variables by **actual heights and counts**, without first dividing by \(h_L\). Additive, principal, effective and box witnesses contribute bounded errors off finitely many supports by §1.3. For (6) with multiplier \(\lambda_f\), choose, for example,
\(\epsilon=\min(1,\tau/(2(1+\sum_f\lambda_f a_f)))\)
before invoking EV. The total slope loss is at most \(\tau/2\). If the frame comparison costs \(c_0 E\) and the respective inequalities cost \(c_j E\) after this choice, take \(C_Z=c_0+\sum\lambda_j c_j\), including the cost of \(h_L=h(z)+O(1)\) if needed. One may use the pulled-back coordinate metric for equality. Every excluded support or chart is proper and all target exceptions pull back properly by dominance. Restrict to the birational open and take the complement of the resulting open in \(Z\). This proves (3), including an algorithm for the exceptional equations. The finite search gives no advance estimate of their degrees.

### 1.7 Replace variable frames by fixed frames, keeping their ranks

**PROVED-FULL [theorem | unchecked | class].** This is the step permitting (3) to be applied without a Vojta estimate on an unspecified family. Take an irreducible locally closed piece \(X_*\) over \(\overline{\mathbb Q}\) of the space of tuples
\((a,x)\in\mathbb A^{rR}\times\mathbb P^{r-1}\), where \(a\) lists the row coefficients. Let \(F_a=\overline{\mathbb Q}(a)\) inside the function field of this piece. Coordinates of \(x\) are divided by one generically nonzero coordinate when computing relations. Actual evaluations below use homogeneous representatives. Work first on a dense open. All generic ranks mentioned can be maintained there by a finite list of nonzero minors.

Fix one candidate array from §1.2, with row span \(M\) over \(F_a\) of generic dimension \(k\). Its evaluation on the generic \(x\) has kernel
\[
 M_0=\{g\in M:g x=0\text{ in }\overline{\mathbb Q}(X_*)\},\qquad s=k-\dim M_0 .
\]
These are linear relations **over \(F_a\)**. They are computable by row reduction of the linear polynomials in \(x\) modulo the generic ideal over \(F_a\), obtained by localization and Gröbner reduction. For \(s=0\) every row of this array vanishes generically, hence throughout its polynomial domain. At points where the array implements the chosen maximizing space of positive rank, (1) follows. If \(s>0\), take \(y_1,\ldots,y_s\) from the original polynomial array whose evaluations are independent over \(F_a\). Denote these **scalar evaluations** by \(y_j\).

At the specialized points under consideration \(M\) is the true top term. The specializing subspace \(M_0\) lies in the point kernel and has dimension \(k-s\). Thus
\[
 \mu s\le b(M)-b(M_0)=
 \sum_U w_U\dim\big((M\cap U+M_0)/M_0\big).
 \tag{12}
\]
Here \(M\cap U+M_0\) means \((M\cap U)+M_0\). The first inequality uses \(b(M_0)\le\mu\dim M_0\), including \(M_0=0\). There is no assumption that specialized evaluation has kernel exactly \(M_0\).

Consider each of the finitely many orderings of each possible frame. The spaces on the right of (12) form a nested flag as the threshold varies. From the smallest subspace up, extend previously chosen bases, choosing new representatives \(g\in M\cap U\) over \(F_a\) at their first level of use. Complete with the full \(U=V\) at threshold zero. There are \(s\) representatives. Each evaluates in two ways, in the \(y_j\) and in the original frame rows of that level. Clear common denominators **on both sides together**, giving functions
\[
 g_\ell x=\sum_j P_{\ell j}(a)y_j
         =\sum_{i\in I_\ell} Q_{\ell i}(a)L_i x ,
 \tag{13}
\]
with polynomial multipliers of degree \(\le c\) for a computable common \(c\). The notation \(g_\ell\) includes the rescaling. Shrink to preserve the identities and ranks. The matrix \(P\) is invertible over \(F_a\). At a selected place give this vector the level \(u_\ell=\min_{i\in I_\ell}p_{iv}\), using the entire prefix as \(I_\ell\), or zero for the completion. Integrated over the place, the sum of assigned levels is the flag integral in (12). This follows by decomposing each nested flag into its successive dimension increments. Ties cost nothing. For level zero a raw original ratio may exceed one. It is bounded by the local row operator norm. This cost is included below.

**Dimension control.** In the coefficient ring \(\overline{\mathbb Q}[a]\) with its actual relations, take the span of monomials of total degree \(\le N\), dimension \(D_N\), with a standard monomial basis for a degree-compatible order. Put \(m=rR\). For \(N=8mc\,r(n+1)\), permitting \(N=0\) if \(c=0\),
\[
 1\le\frac{D_{N+c}}{D_N}
 \le\frac{\binom{m+N+c}{m}}{\binom{m+N}{m}}
 \le(1+c/(N+1))^m\le1+\gamma/4 . \tag{14}
\]
Indeed the standard monomials are closed under taking divisors. A uniform monomial of degree \(j+1\) with a uniformly chosen factor removed is uniform in degree \(j\), since the sum of predecessor-extension weights for any degree-\(j\) monomial is \(j+m\). Hence the fraction of standard monomials is nonincreasing by degree and so are the cumulative fractions. The final inequality follows from \(mc/(N+1)\le\gamma/8\) and the geometric series, since \(\gamma\le1/2\).

Set \(D=D_N,\ D'=D_{N+c}\) and take \(z\) with all \(q=sD'\) coordinates \(f y_j\) for basis monomials \(f\) through degree \(N+c\). They are linearly independent over the algebraic constants by independence of the \(y_j\) over \(F_a\). Their projective image closure is therefore linearly nondegenerate. For **each flag** the \(sD\) functions \(f g_\ell x\) through degree \(N\) are fixed algebraic linear forms in \(z\) by (13). They are independent over the constants by the invertibility of \(P\) and the same independence. Complete them by coordinate rows to a constant basis of size \(q\). This construction works even on a coefficient locus with many polynomial relations. Treating every formal monomial there as independent would break the argument.

### 1.8 Recovering membership and computing the threshold

**PROVED-FULL [implication | unchecked | universal].** Apply (3) with \(\tau=D\gamma/4\) to this one fixed image closure and the finite list of completed bases. Outside its pulled-back exception each \(f g_\ell x\) has local norm at most
\[
 \|x\|_v\exp(-u_\ell)\exp(B_v)
\]
with \(\sum_v^* B_v\le b_1(1+H)\), \(B_v\ge0\). To see this with constants, write \(A_v=\max(1,\max|a_j|_v)\) on the common field. Then \(\sum^*\log A_v\le RH\). A degree-\(b\) polynomial costs \(b\log A_v\) plus the log positive coefficient norm (sum norm at infinity, max at finite places). For the finite lists take the positive part and maximum, bounded globally by the sum of their individual costs. Use \(b=N+c+1\) for (13) including a possible level-zero row and one archimedean factor \(r^2\) for summation and row evaluation. The total archimedean weight is one. This specifies \(b_1\), with integer upper roundings allowed. The completion coordinates have nonnegative raw score. If entries vanish identically the generic independence test has failed, and accidental zeros are in the discarded closed set. For the map to \(z\) the same calculation with \(b=N+c+\deg(y)\), degree in \(a\) of the polynomial row giving \(y\), gives
\[
 \log(\|z\|_v/\|x\|_v)\le B'_v,\quad
 \sum_v^* B'_v\le b_2(1+H),\quad
 h(z)\le h+b_2(1+H).
\]
Use the maximum degree and norm over the finitely many entries. Dropping the unselected places from the reverse norm difference gives the bound \(h-h(z)+b_2(1+H)\) on the selected sum. No factor \(|T|\) occurs.

Summing the local estimates, (12), and (3) gives
\[
 \begin{aligned}
 Ds(1+\gamma)h
 &\le D\mu s\\
 &\le P(z)+sD\big(h-h(z)\big)+sD(b_1+b_2)E\\
 &\le sD h+(q+\tau-sD)h(z)+(C_Z+sD(b_1+b_2))E .
 \end{aligned}
\]
Here \(q+\tau-sD\ge0\). Thus every surviving choice with \(s>0\) satisfies \(h\le C_* E\), with
\[
 \boxed{\displaystyle C_*=
 \frac{C_Z+sD(b_1+b_2)+(q+\tau-sD)b_2}
      {sD(1+\gamma)-q-\tau}},\qquad
 sD(1+\gamma)-q-\tau\ge sD\gamma/2>0 .
 \tag{15}
\]
This derivation retains the full weak product hypothesis at equality. Each loss in (14) and the EV tolerance is charged before comparison.

**Effective recursion.** Start on the entire tuple space. At an irreducible piece do the calculation for all possible arrays and generic frames, omitting generically impossible ranks on a common open. A nonzero polynomial identity in the generic coordinate ring can vanish only on a proper sublocus. Discard zero loci of the finitely many required nonzero minors, denominators, coordinate charts, and inverse images of exceptions. A rational map used here is dominant onto its *own* image closure. Its inverse image of a proper exception on the definition open has proper closure. Treat array identifications only on the open where the chosen specialized span has its computed rank. A frame with identically zero determinant cannot specialize to an independent frame there. A row identically zero needs no test as a candidate normal, and a generically nonzero annihilating input row settles its open immediately.

Decompose the discarded loci and recurse, including every discarded chart. Each step drops **total** dimension, initially at most \(rR+r-1\). There is no induction on the dimension of a moving fibre and no new field depending on the height of \(x\). Zero-dimensional algebraic pieces have effectively bounded coordinate height, or the above argument works with \(q=1\). Elimination, irreducible decomposition over algebraic numbers and linear algebra over the finitely generated coordinate fields are effective. All field choices, diagrams, polynomial expressions and the finite recursion depend only on \(r,R,d,n\) and the fixed EV algorithm. Use the maximum of the nonnegative integer upper roundings of (15) and the zero-dimensional bounds. On the large side the only possible HN array has \(s=0\). It is nonzero, and cannot be all of \(V\) since \(x\ne0\). Its original equations specialize over \(K\) independently of every auxiliary field. This proves §1.1.

**Consequence with weaker input [implication | unchecked | universal].** With only bounded-degree Vojta with unspecified proper sets and constants as in Row 39 lines 347–354, the same finite argument gives existence of a uniform \(C\) without an algorithm. The geometric finite certificate is still available. In the recursion one can take the finitely many geometric components of the unspecified exceptions and proceed existentially.


### 1.9 Literal constants and the size of the unresolved comparison

**PROVED-FULL [theorem | unchecked | universal].** [Row 18 lines 50–51, 65–68](../../statements_only/statements_only/EffectiveSubspace.lean#L50-L68) uses the log height on **both** sides of the strict size test. Put
\[
 J=\lfloor\log_2((d+1)(n+1))\rfloor+1,\qquad
 b=[16(r+R+1)]^{3r+70}(d+1)^7(n+1)^6 J^7,\qquad B=2^b .
\]
The last argument is the precision \(n\). No logarithm of \(B\) is to be substituted for \(B\). Table entries in the middle column multiply \(H+\tfrac12\log r\), those on the right multiply \(1+H\).

| \(r\) | \(A_r\) | \(4^r(r+1)^2\) |
|---:|---:|---:|
| 2 | 1 | 144 |
| 3 | 4 | 1024 |
| 4 | 10 | 6400 |
| 5 | 27 | 36864 |
| 6 | 57 | 200704 |
| 8 | 276 | 5308416 |

At five \((\log 5)/2<1\). At eight \((\log 8)/2>1\), so \(276(1+H)\) does not follow merely by dropping the logarithm. Uniformly \(A_r\le r2^r,\ H+\frac12\log r\le r(1+H)\). Hence (1) is within the printed budget for every \(r\). The field discriminant, selected primes, degree, precision, and list length contribute **zero** to the normal beyond the stated affine row maximum. This calculation does not require bounds on any intermediate geometric height.

**Exact diagnostic for this proof.** Write \(U=C_Z+sD(b_1+b_2)+(q+\tau-sD)b_2\) and \(G=sD(1+\gamma)-q-\tau\). Before harmless integer rounding the branch passes precisely when \(U\le 2^b G\), with the analogous comparison at dimension zero. For \(U>0\) the exact log excess is \(\log_2 U-\log_2 G-b\). Taking the maximum over branches tests the *chosen upper bound*. A positive excess for this estimate would leave the truth of Row 18 undecided. The following accounting identifies where each exponent enters.

| Printed factor in \(b\) | Cost here and result |
|---|---|
| \(16(r+R+1)\), power \(3r+70\) | The elementary HN equations have degree at most \(A_r\). The row ring has at most \(m=rR\) generators and at most \(rR+r-1\) strict drops of dimension. The expanded rank is \(q\le s\binom{m+N+c}{m}\), with \(c\) from (13). No bound in terms of \(3r+70\) for the degrees of the successive exceptions or \(c\) has been used. |
| \((d+1)^7\) | The absolute score cancels the factor \(d\) exactly. Discriminant and selected costs are bounded by the unnormalized terms in \(E\). EV sees degree cap \(d\) over each fixed field. The dependence of its computed output on this cap and on the fixed fields arising in recursion is uncontrolled. |
| \((n+1)^6\) | The original precision loss is exactly \(1/(n+1)\). The HN margin is \(1/[r(n+1)]\). The window \(N=8mc\,r(n+1)\) is linear in \(n+1\) for fixed \(c\). The reciprocal of the remaining margin is at most \(2r(n+1)/(sD)\). The EV tolerances also depend on the dual certificate, auxiliary maps and expanded rank. |
| \(J^7\) and outer \(2^b\) | There is no logarithmic rounding loss other than the printed bit length. The elementary reciprocal margin alone fits since \(b>2r(n+1)\). There is no single-exponential estimate for \(C_Z\), the subsequent map heights or the height of final point exceptions in this proof. |

**Concrete mismatch [counterexample | unchecked | instance].** For \((r,R,d,n)=(5,6,1,0)\), \(b=192^{85}2^{14}\) has 659 bits, so \(B<2^{2^{659}}\). The archive's additive [threeFold](../../statements_only/statements_only/VojtaConjecture.lean#L252-L262) budget for even one call, before any multipliers, is
\[
 T(a,j)=\operatorname{tower}_3\!\left((j+2)^{\,2^{\,2\cdot10^{15}(a+1)^5}}\right)
 \quad(a,j\ge0).
\]
Already \(\operatorname{tower}_3(659)>B\). Thus the naive unit-cost insertion \(T\le B\) fails before including the fivefold exception cutoff, factorial modulus or recursion. This compares **allowances**. It gives no lower bound on the smallest admissible EV constant. In particular V:A lines 264–265 even permit prescribing the intercept in positive dimension by enlarging the exception. That exchange leaves its complexity to be bounded.

**One literal slice [implication | independent_audit | class].** As in [R6 lines 260–266](astra63_w20_lane4_r6_hostile_audit_w20_big3_salvage.md#L260-L266), if only \(r\) projective row classes occur in the selected bases, fix list representatives. At each place a frame uses each class once. Off the selected set each representative has total negative part at most \(H\), and a scaling ratio has height \(\le2H\) by comparing corresponding nonzero entries. Each actual row occurs at most once at a place. Thus in the nonvanishing case \((r+\delta)h\le rh+(r+2R)H\) by the product formula. Since \(B>(r+2R)(n+1)\), this contradicts the large-height premise unconditionally. It covers \(R=r\).

### 1.10 Independent finite verification

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [standalone verifier](../checks/astra63_w20_effective_subspace_row18_check.py) ran with Python 3.12.3 on the specified AWS worker. Its source and TAR checks are independent of the older verifiers. Run from the checkout with `python3 -B attacks/checks/astra63_w20_effective_subspace_row18_check.py`. Optionally pass `--journal PATH` for locally trusted, append-only stage receipts bound to the script and all three input hashes. On AWS the retained run directory is `w20_astra63_effective_subspace_row18/v2` under the worker home, with `--journal ../stages.jsonl`. The first fixture in `v1` used \(\tau=D/4\) and failed the unchanged slack check. The corrected fixture uses \(D/[4r(n+1)]\). The script hash changed, so the new run computed all stages afresh. A second invocation reused all 9 stages with identical results.

| Question | Exact outcome and limits |
|---|---|
| [Source and bounds](../checks/astra63_w20_effective_subspace_row18_check.py#L44-L125) | Both full archive members matched. 900 exponent tuples checked by repeated multiplication and independent bit-length calculation, with strict dyadic size and weak score boundaries. \(B\) is represented by its exponent. |
| [HN and exterior](../checks/astra63_w20_effective_subspace_row18_check.py#L159-L260) | 1,220 spans from split weights and non-coordinate three-line blocks at \(r=2,3,4,5,6,8\). The degree of a subspace for line inputs is the weight of contained lines. Their span has the same degree. For the polygon the span test suffices here since the predicted upper hull is increasing and every break is realized. 14,130 dual compound pairings in unimodular frames across every \(1\le k<r\) at these ranks, cofactor recovery, contraction and annihilation. |
| [R28](../checks/astra63_w20_effective_subspace_row18_check.py#L262-L338) | 54,182 local bracket checks including off-support repairs, 22 length tests and all 9 independent bases of the seven-row example (§4). This tests the local arithmetic of the bracket, with no algorithm for deciding klt or lc. |
| [Moving and local](../checks/astra63_w20_effective_subspace_row18_check.py#L340-L423) | 56 free-ring and monomial-quotient window checks, exact expanding cyclic frame examples, 32,076 jet-order inequalities, 1,296 different payments, 48 residue matrices and 34 two-place products at equality. |
| [Mutations](../checks/astra63_w20_effective_subspace_row18_check.py#L433-L500) | **68/68 rejected, 0 survivors**. Of these 34 alter actual Lean source fragments with the hash guard bypassed for the mutant test, and 34 perturb arithmetic, slopes or exterior computations. Each must fail at its intended check. Neither sample matrices nor source matching certify the geometric or arithmetic theorem. |

Canonical stage-result SHA-256 `6e5ba193857c84e92c6d95be94f34c95175cb94a21cfc780cd66bef41fee981d`. Fresh stdout SHA-256 `256e7fa39287fcf2e5f268a16f00e62da60d386ae36d297a447caa99e3c363f4`. Resume stdout SHA-256 `8999d27ea846c0d7d249f5697c5fe8efe54973ef95bacd5a6dfc7914f92864a0`. The resume count differs.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**CONDITIONAL [implication | unchecked | universal].** The open premises for an unconditional printed result are a valid arithmetic theorem providing the effective truncated estimates, and a quantitative bound on the full exceptional recursion or an argument bypassing it. For this proof the sufficient numerical certificate is (15) bounded by \(B\) on every surviving branch including point exceptions. A uniform explicit bound on the exceptional equations is essential if using a zero additive constant. A useful first quantitative target is a bound for a nondegenerate fixed image controlling the height and degree of **every output component**, with an explicit rule for composing the bound. No assertion that this approach has optimal cost is made.

**Audit gate.** Independently check the flat normal graph and its horizontal-prime argument in §1.4, (8)–(10), the finite homogeneous extraction, and the two representations in (13) on each recursive component. If upheld, these would replace the qualified curved step for a computable cutoff. Keep the current [ledger](../../STRENGTH_LEDGER.md#L116-L120) and [erratum](ACTIVE_ERRATA.md#L19) pending independent review. R28 alone has the scope in §1.1.

**External source status [implication | unchecked | class].** At `openai/math` `0a7d702ba75db81ba09de7600adeefcd637588c1` the staged Vojta source has SHA-256 `b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a`. Its dependencies remain outside this proof, consistent with [the external guard](ACTIVE_ERRATA.md#L93). The staged subset omitted CP. I checked the pinned public [CP challenge lines 51–81](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/CurvePeriodSubspace.lean#L51-L81) and [solution interface lines 149–182](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L149-L182) against [both SHA-256 pins](../checks/astra63_w20_41file_archive_closure_check.py#L92). For algebraic rows their normalized product is the archive product to power \(1/d\), because the finite local-degree root cancels its exponent. At \(h>0\), taking \(\epsilon=\delta/2\) converts weak to strict. The conclusion supplies a finite list of proper submodules for fixed data. It contains no stated bound on their normals or on the final exceptional height. CP is unused in the proof. CP19 above denotes Campana–Păun.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH [conjecture | unchecked | class].** A possible way to avoid paying the heights of all output equations is to search only for low-height projections of the high-score sublocus. The counterexample below is paid by two rank-two projections even though every fractional packing of the ambient type fails. It would be useful to know whether a bounded family of such maps, with complexity controlled by the input row matroid and its representation, suffices on successive exceptions. The flat-graph argument constructs no such complexity bound.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

### 4.1 A rank-five barrier to a common ambient R28 payment

**Audited input [implication | independent_audit | class].** Recall the distinction between the global and local tests in [R7](astra63_w20_lane4_r7_r29_noncm_ls_and_laurent_53130.md#L214-L242). For \(A\equiv eH_0\) and \(E_i\equiv d_iH_0\) with \(d_i\ge1\), order the \(c_i\)'s by decreasing value with lengths \(d_i\). The level immediately to the right of length \(\dim X+1\), or zero at the end, satisfies \(m(\dim X+1)+\sum d_i(c_i-m)_+\le re\). At an exceptional valuation write \(u_i=v(E_i)\), \(a\) for log discrepancy without boundary and \(c'\) for the actual maximum. The bracket is
\[
 m(a-1)-(c'-m)_++\sum_i(c_i-m)_+u_i .
\]
Over the support, \(a\ge\sum u_i\ge1\) and \(c'\le\sum c_i u_i\) give nonnegativity, splitting at \(c'=m\). Off the support, \(m(a-1)\) may be negative. R7 pays that deficit by extension of a canonical section with positive twist. The following example fails the global test even with no local deficit.

**REFUTED [counterexample | unchecked | instance].** Even for a smooth surface with reduced SNC support, allowing arbitrary fractional mixtures of ambient log determinants paid from the given order budgets need not suffice once numerical proportionality is dropped. Work on \(X=\mathbb P^1_s\times\mathbb P^1_t,\ A=(1,2)\). Take the five coordinate sections
\[
 s_0t_0^2,\quad s_0t_0t_1,\quad s_0t_1^2,\quad s_1t_0^2,\quad s_1t_1^2 ,
\]
and add \(s_0t_0(t_0-t_1),\ s_0(t_0-t_1)^2\). These are seven rational rows of rank five, a basepoint-free system, birational onto its image since both ratios are read on the first chart. Each selected basis is a frame of the five-dimensional span. The five prime components over \(s_0=0,s_1=0,t_0=0,t_1=0,t_0=t_1\) have maximal frame weights
\[
                           (3,2\,;\,5,5,3).
\]
Indeed the three-dimensional \(s_0\) block uses a basis of quadrics and both \(s_1\) rows are compulsory. At either coordinate point of \(t\) the quadrics contribute at most \(0+1+2\), attained by the coordinate basis, and the two compulsory rows contribute 2. At the diagonal only the new rows vanish, to orders 1 and 2, and they extend to a basis.

Let the weights be \(c_i\), frame divisor \(C\), and \(D_j=\sum_{c_i\ge j}E_i\). With common level \(m\), the R28 determinant difference is \(mK_X+5A-\sum_i(c_i-m)_+E_i\). For \(0\le m\le3\) its second coordinate is \(m-3\). At \(m\ge3\) its first coordinate is \(5-2m<0\). Thus there is no real \(m\ge0\) with both nonnegative. Both coordinates must be nonnegative on this surface for pseudoeffectivity.

More generally, give arbitrary reduced divisors on this support nonnegative coefficients of total mass \(m\). If each component is used at most \(c_i\) times to allow the outside truncation charge, its use is at most \(\min(c_i,m)\). The resulting difference is bounded above componentwise in numerical class by the failed test. The same obstruction persists after birational modification for payments obeying these strict-transform budgets, by pushforward of pseudoeffective divisors and of the canonical class. This excludes that scalar ambient proof, including mixtures. The actual klt/lc R28 theorem retains its numerical hypotheses.

**Positive control [implication | unchecked | instance].** Separate projections suffice. The two \(s\)-marks cost at most \(5h_s+O(1)\) by the full heights. On the \(t\)-line take three copies of the three-mark EV estimate. The first three layers cost at most \(3(2+\epsilon)h_t+O(E)\), since \(K_{\mathbb P^1}\) has degree \(-2\). The remaining two copies of both coordinate marks cost \(4h_t+O(1)\). After removing the pulled-back exceptions this yields \(5(h_s+2h_t)+3\epsilon h_t+O(E)\), as required, since the coordinate map has height \(h_s+2h_t+O(1)\). This also shows why the counterexample does not challenge the claimed all-rank implication.

### 4.2 Proposed rows for ACTIVE_ERRATA.md

| Source | Claim or formula | Verdict | Guard and replacement | Evidence |
|---|---|---|---|---|
| Row 18 §4.1 | Extend the single ambient R28 determinant payment to arbitrary SNC supports by mixing levels | REFUTED in this relaxation | Rank-five \(\mathbb P^1\times\mathbb P^1\), orders \(3,2\,;\,5,5,3\), admits no scalar fractional packing within its component budgets. Use separate projections. R6/R7 with proportionality stand. | §4.1 and nine bases |
| Row 18 §§1.1–1.9 | Admit the all-rank implication as a printed edge on the strength of a computable bound | GUARD | New paper route to the free implication awaits independent review. Unit insertion of the archive threefold allowance already exceeds the target at \(5,6,1,0\). The actual optimal cutoff remains open. | (15), §1.9 |

## 5. DO-NOT-REDO & KILL CRITERIA

* If only a canonical normal **given membership** is available, stop before inferring that the point is annihilated. Use (12)–(15) or prove membership independently.
* If a proposed scalar ambient proof obeys the support budgets of §4.1, test the two rulings first. Failure requires a different input such as a quotient estimate.
* If a quotient comparison counts contacts in different fields, require the different correction of §1.3. If it assumes primitive base forms on an arbitrary resolution above higher-codimension centres, require a proof or use (5) before resolving the source.
* If a moving lift uses formal monomials, first test their independence on the actual coefficient locus. If a projected image is contained in the proposed exceptional set, apply EV to the image closure itself.
* If the only available output is computability or an arbitrarily small intercept with unrestricted exceptional equations, keep the printed comparison open. No change to the archive or the shared errata was made.

The following Markdown digests replace only the 64 hex digits in the report and inbox slots of each document by zeros before hashing. The verifier uses its literal file hash. The handback gives all literal file hashes.

```yaml
completion_record:
  proved: "[implication | unchecked | universal] For every r at least 2 and all R,d,n, effective bounded-degree truncated Vojta on fixed projective presentations gives Row 18 with a computable height multiplier and the printed normal. The top row space annihilates the point above this bound unless an input row already does. The rank-five coefficient is 27. [theorem | unchecked | finite_test] All 68 mutations rejected."
  open_assumptions: "EV as a theorem and the literal upper bound on the exceptional recursion remain open. The all-rank paper implication awaits independent audit."
  hunches: "Low-complexity quotient maps on the high-score locus may reduce the cost of handling exceptional equations."
  refuted: "A smooth rank-five system on the product of two lines defeats fractional ambient log determinant payments with the given support budgets beyond numerical proportionality. Unit insertion of the threefold allowance fails at (5,6,1,0)."
  do_not_redo: "Do not infer annihilation from the normal bound alone. If a scalar ambient payment obeys the component budgets, test both rulings first. Require full exceptional complexity before claiming the printed cutoff."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — a fixed-image proof targets the qualified all-rank implication and separates the scalar R28 obstruction from the threshold problem."
  audit_needed: "Independently check the flat graph, integral to fractional slope passage, jet and finite certificate argument, monomial independence on actual coefficient loci and total-dimension recursion."
  next_attack: "Bound the complexity of every exceptional output in the fixed-image estimate and propagate it through formula (15)."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_effective_subspace_row18_allrank_descent.md 7d0055e69f76f4682ebec9c565ae2fc57c8f2b8582283397b731873affeaa9fd"
    verifier: "attacks/checks/astra63_w20_effective_subspace_row18_check.py 06cb6f1df739a4937ae76e4030454d17dba530eff4af43859165a53d8664895b"
    inbox: "wiki/inbox/20261213-025905_astra63-w20_effective-subspace-row18_0a9b.md e2df7a3e3daaba821c1c6f47db11cbcfd341002e925e49424eaddcb11874287a"
```
