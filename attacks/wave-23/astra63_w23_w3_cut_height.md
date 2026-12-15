# Row 25 · Heights of exceptional points from the equations of their parents

**Result.** For any supplied finite descent of the specified kind, the maximum in (B) below bounds the original projective height of **every geometric point leaf**, including conjugates. It uses no minimal polynomial of a leaf coordinate. The cost at a parent is a sum of coefficient heights weighted by products of degrees, followed by the cost of its map to the original projective space. Across parents take a maximum. Formula (M) gives a second bound using the largest roots, useful when the sum of heights is large. The proof also covers a positive-dimensional exceptional fibre mapping to one point. Section 1.7 gives the comparison with representative price (5). Section 4 separates avoidable enlargement of a cut from growth forced on every valid output.

**Status.** Base `cde35eb6ab04a7302866edfb0e5bff0711589218`. Paper, `exec: false`. All new mathematics is one-lineage `[unchecked]`. Gate C delta 0/6 and 0/41. Gate D delta 0/6 and 0/41. No solver, construction of moduli data, leaf test or kernel verification is claimed.

### Source check, separate from application

* [D2](astra63_w23_effective_vojta_D2.md#L120-L185), ordinary SHA-256 `f4522c3e93393cc35de4d36befe595a8498434a005ca1883abc90b7d90102e22`, supplies the question at [15–32](astra63_w23_effective_vojta_D2.md#L15-L32), [166–185](astra63_w23_effective_vojta_D2.md#L166-L185) and [208–249](astra63_w23_effective_vojta_D2.md#L208-L249). I use the construction as a specification. [Errata 488–490](../wave-20/ACTIVE_ERRATA.md#L488-L490) and the underlying *arithmetic* *(private archive)*, *reconstruction* *(private archive)* and *composition* *(private archive)* readings retain D1, the unstaged dictionary and the incomplete computability argument. Neither the proposed good-spread construction nor a leaf algorithm is used.
* *EV* *(pinned Tier-1 external import)*, SHA-256 `f3c3a370e897939a1dae4b1e94a5bf1e8880697d7e157c881eea801aa4ced60e`, matches *manifest 133–140,487–491* *(pinned Tier-1 external import)*. The *map* *(pinned Tier-1 external import)* names `[trusted_external_import]`, `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`, `OAI.NumberTheory.EffectiveVojta.Solvers.{coverage,solve_correct,prescribed_correct}`. I checked the *statement text* *(pinned Tier-1 external import)*, which ends in `sorry` proofs in this comparator. No proof of the imports is inferred from that text.
* The subject query pointed to [CP-W3-036, 8–36](../persistent/astra63_programm_a_wall3/CP-W3-036.md#L8-L36) and [(5), 97–104](../persistent/astra63_programm_a_wall3/CP-W3-036.md#L97-L104), and to [P3.027, 297](../wave-22/astra63_w22b_triage_p2_p3.md#L297). Their registered spans at `56169c37` and `d7206428` agree with the base. Compare [D2:259](astra63_w23_effective_vojta_D2.md#L259). The other relevant leads concern [qualitative elimination](../wave-20/astra63_w20_effective_subspace_row18_allrank_descent.md#L255), [a varying linear normal](../wave-21/astra63_w21_intake_twingoldfqt_stage2_audit.md#L322) and [arbitrary recursive majorants](../wave-20/astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps.md#L591). None supplies a quantitative EV theorem. [Archive L](../../statements_only/statements_only/LangSilvermanConjecture.lean#L304-L379) matches the TAR member, SHA-256 `2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1`.

## 1. LOAD-BEARING PROVED

### 1.1 What is supplied and what is charged

**PROVED-FULL [implication | unchecked | class].** Fix integers $a,R,\ell\ge1$, $J\ge0$, and an interior $V$ open in its original projective closure in $\mathbb P^N$ over a number field. Use one algebraic closure throughout. Write $h=h_{\mathbb P^N}$ for the absolute logarithmic projective sup height and $h_\lambda=h/\ell$, with natural logs. The geometric bound works for any such interior. For each geometric integral positive-dimensional node $W$ closed in $V$, supply the actual finite arithmetic presentations below, with the chosen coefficient embeddings.

1. Supply $W$, its dense open $W^\circ$, the projective birational map $\pi:X\to\bar W$ from a geometrically integral resolution, an isomorphism over $W^\circ$, and $X^o=\pi^{-1}W=X\setminus D_X$. Here $D_X$ is the reduced inverse exterior. Supply the **map** into the fixed $\mathbb P^N$, the selected patch $U_i$ including its immersion into $X$, the regular generators on it, and the nonzero section $\sigma$ in local frames. Include covering opens, transition maps and all domains of rational expressions. Finite chart diagrams suffice. The solver modification in D2 is the identity on $X$, distinct from $\pi$.
2. Supply the actual code, primitive element and valid cut $(i,p)$ with its integer $C$. By *EV:571–623* *(pinned Tier-1 external import)*, *826–835* *(pinned Tier-1 external import)* and *994–1026* *(pinned Tier-1 external import)*, the retained open is $U_i\cap\{p(\alpha,\mathbf z)\ne0\}$. A germ is a unit exactly when its residue is nonzero. Its complement $Z$ includes **all** of $X\setminus U_i$. Validity makes $Z$ proper closed. The geometric estimate only needs these geometric data and properness.
3. The roots are the geometric components of $V$. Recurse on the reduced geometric components of
\[
 E_W=(W\setminus W^\circ)\ \cup
 \pi\big(X^o\cap((X\setminus U_i)\cup (U_i\cap V(p))\cup V(\sigma))\big). \tag{A}
\]
The union upstairs is closed in $X^o$, and $X^o\to W$ is proper by base change. Both terms downstairs are closed and of smaller dimension than $W$ by irreducibility, birationality and nonvanishing. Each child uses its own closure, field, charts and cut if positive-dimensional. The old cut does not enter the new exterior. Along a branch there are at most $\dim V$ positive-dimensional calls. Allow all dimensions of children, including jumps straight to zero.

Only the presentations of the root locus and **positive** nodes, with their cuts, are used. Do not supply point equations obtained by first splitting off individual leaves. Use the following finite lists for the root locus and for each (A). Present their sets of geometric points as unions of images of pieces
\[
 \mathcal P=\{x\in\mathbb A^n:f_1=\cdots=f_s=0,\ g_1\cdots g_b\ne0\}
 \quad\xrightarrow{\ \Phi=[\phi_0:\cdots:\phi_N]\ }\quad\mathbb P^N .
\]
All entries are polynomials over some number field $K$ for this piece, and $\Phi$ is defined everywhere on it. Each image must lie in the intended set and together they cover it. Here is a direct construction.

* Use standard affine charts, splitting any open given by a union of principal opens. For $W\setminus W^\circ$ impose failure of **all** applicable open alternatives. Do the same for $X\setminus U_i$ on covering charts of $X^o$. A failed conjunction is a union of failures of its tests. Split finite Boolean expressions into unions of conjunctions. Keep every chart relation. On $U_i$ impose its equations and the decoded $p=0$, with the chart map. On frames impose the local numerator of $\sigma=0$ where denominators are units. If using D2:120–128, the simultaneous zeros of **all** $F_{lj}$ on $X$ give exactly this divisor's support because each generator list has a nonvanishing member.
* For the second term of (A) use the source pieces with the displayed $\pi$ in original coordinates. No projective image elimination is required. Clear a common denominator in a projective tuple only on its domain. Include other charts at missing points. A graph in affine coordinates may use $v g-1=0$ to impose $g\ne0$, or keep the inequation. An inverse or ratio defined only on a localization stays there. If a recipe is used, retain its equations, inequations, auxiliaries and output graph in each clause and take the union. Projection forgets the witnesses. One cannot generally negate an existential graph by negating its matrix. Use actual open-immersion data to take patch complements.
* In *EV:492–562* *(pinned Tier-1 external import)*, read rational pairs with denominator zero as zero, coefficients in ascending powers of the **same** $\alpha$ satisfying `Represents` at that node, and products on zero-based indices with repetitions. An out-of-range variable kills the term. Use the resolved patch arity, or the input followed by the declared auxiliaries in a clause. Combine equal monomials. `EqPatch.Encodes` is exact on field points over every extension. The patch list need not cover $X$. Neither it nor a list of height values on one patch supplies the missing global diagram.

### 1.2 Coefficient costs before any point calculation

**[theorem | unchecked | universal].** Use absolute values extending the ordinary real or $p$-adic ones, with weights $n_v=[K_v:\mathbb Q_v]/[K:\mathbb Q]$. For a nonzero polynomial, or a tuple $F$, put
\[
 H_1(F)=\sum_v n_v\log \|F\|_v,\qquad
 \|F\|_v=\max_{\text{rows }j}
 \begin{cases}\sum_\nu |F_{j,\nu}|_v&v\mid\infty,\\
 \max_\nu |F_{j,\nu}|_v&v\nmid\infty .
 \end{cases}
\]
Use a single row for a scalar. This is nonnegative by comparison with any nonzero entry and the product formula, invariant under common scaling and extension. Evaluation gives
$h(\Phi(x))\le e\,h([1:x])+H_1(\Phi)$ for $e=\max_j\deg\phi_j$, directly by local maxima. The original chart inclusion with coordinates $1,x_j$ has cost zero and degree one.

Here are purely coefficient-based upper bounds $H_j\ge H_1(f_j)$ and $H_\Phi\ge H_1(\Phi)$. For each primitive element $\alpha$ write its primitive integral polynomial as $A Z^m+\sum_{i<m}a_i Z^i$, $A>0$. Then $\gamma=A\alpha$ is integral with monic relation having lower coefficients $a_i A^{m-1-i}$. Every conjugate has modulus at most $B=1+\max_{i<m}|a_i A^{m-1-i}|$ by the geometric series bound. This works also for nonintegral EV generators. Express coefficients as rational polynomials in the relevant $\gamma$'s, including each factor $A^{-i}$ from conversion. Clear their rational denominators by one positive integer per equation, or **one for the whole map tuple**. With resulting integral coefficients $b_{j,\nu,I}$ of $x^\nu\gamma^I$, use
\[
 U(F)=\max\big(1,\max_j\sum_{\nu,I}|b_{j,\nu,I}|\prod_\alpha B_\alpha^{I_\alpha}\big),
 \qquad H_1(F)\le\log U(F).
\]
Indeed the finite norms are at most one and every archimedean row is bounded as displayed. Relations among different generators do not impair this majorant. Use their actual embeddings for equalities, taking a compositum when necessary. Its degree is at most the product of the generator degrees. No linear disjointness or common primitive element across nodes is needed.

For clarity an expression can be propagated as $(d,L,U)$ with $\deg F\le d$ and $LF$ integral of weighted coefficient sum at most $U$ per row. Products use $(d+d',LL',UU')$, sums use $(\max(d,d'),LL',L'U+LU')$, and a common denominator $L_*$ multiplies a row bound by $L_*/L$. These follow by expansion and convolution. A monomial in the emitted code has degree at most its surviving index-list length before substitution. Substitution uses the same operations, or degree at most $\deg F\max_j\deg z_j$ for polynomial generators. Rational substitutions additionally pay for the cleared denominator powers and their domains. Identically zero equations can be removed and a nonzero constant equation makes the piece empty. Guard primes affect the arithmetic inequality separately.

### 1.3 Explicit bound and recurrence

**PROVED-FULL [theorem | unchecked | class].** On each piece order the nonconstant equations by decreasing degree $d_1\ge\cdots\ge d_s\ge1$. Consider every $0\le c\le\min(n,s)$, omitting impossible codimensions if known. Define
\[
 \Delta_0=1,\quad A_0=0,\qquad
 \Delta_c=\prod_{i=1}^c d_i,\qquad
 A_c=\sum_{i=1}^c \frac{\Delta_c}{d_i}
 \left(\max_{j\ge i} H_j+\log(s-i+2)\right) .                   \tag{B0}
\]
For $s=c>0$ one can instead use $H_i+\log 2$ in each parenthesis. If for every contributing coordinate basis the $c$ equations after a generic slice as below have finite projective common zero set upon homogenization to $d_i$, one can use just $H_i$. This condition is open in the slice parameters by upper semicontinuity of fibre dimension for the projective family, so it can be imposed alongside the open conditions in Step 1. For $c=1$ one can always use $A_1=\min_j H_j$, $\Delta_1=\min_j d_j$. For $c=0$ there is no nonzero equation on a contributing piece.

For a list $\mathcal L$ at a parent (or the initial whole locus), compute
\[
 \begin{split}
 T(\mathcal L)&=\max_{\mathcal P,c}\big(H_\Phi+e A_c\big),\\
 D(\mathcal L)&=\max_{\mathcal P,c}[K:\mathbb Q]\,\Delta_c,\\
 B(\mathcal L)&=\sum_{\mathcal P}[K:\mathbb Q]\sum_c\binom nc\Delta_c .
 \end{split}
\]
Include zero in empty maxima. With $\mathcal L_0$ the initial list and $\mathcal L_W$ the list for (A), let $\mathfrak L=\{\mathcal L_0\}\cup\{\mathcal L_W:\dim W>0\}$. The answer is
\[
 \boxed{\quad
 \max_{z\ {\rm leaf}}h(z)\ \le\ T_*=\max_{\mathcal L\in\mathfrak L}T(\mathcal L),
 \qquad \max_{z\ {\rm leaf}}h_\lambda(z)\ \le\ T_*/\ell=:\mathcal T .
 \quad}                                                        \tag{B}
\]
More explicitly, at a node take the componentwise maximum of its $(T,D)$ and those returned by its **positive-dimensional** children, and add the $B$'s. Apply the same rule at the initial list. The second coordinate bounds $[\mathbb Q(z):\mathbb Q]$ for the projective point (coordinate ratios), and the sum bounds the number of distinct geometric point leaves even allowing all coefficient conjugates. Repeated nodes can overcount. These formulas use the input costs of renewed presentations whenever they occur. Even if the positive-dimensional children have been computed, neither their individual point descendants nor the list of which parents actually have a point child need be known. They do not infer those costs from the previous cut degree.

In fact, for each contributing component of codimension $c$ with constant image $z$,
\[
 [K(z):K]\le\Delta_c,\qquad
 h(z)\le H_\Phi+e\,A_c/[K(z):K].                                \tag{C}
\]
No such field degree needs to be known to use (B). The intrinsic marked field of moduli may differ from $K(z)$.

### 1.4 Proof of the height and degree bounds

**Step 1. Reduction to isolated affine zeros.** A point component $\{z\}$ of the finite union of images comes from some $x$ in some piece. Take a geometric irreducible component $Y$ of $V(f_1,\ldots,f_s)$ through $x$. Its intersection with the inequations is dense open in $Y$. Its image has irreducible closure relative to the intended set and contains $z$, hence is just $\{z\}$ by maximality of this component. This uses neither an isolated preimage nor purity. In particular it works on the entire exceptional fibre of a contraction. Codimension $c$ is at most $s$ by the height theorem for ideals generated by $s$ elements in a polynomial ring.

Select $n-c$ of the coordinate functions forming a transcendence basis on $Y$. Fix this index subset for the moment. Over a nonempty open of their affine space the fibre on $Y$ is finite nonempty and avoids both the excluded locus and all other components. Indeed its coordinate algebra is a domain finite over the polynomial subalgebra after inverting one nonzero element, by clearing denominators in monic algebraic relations for the remaining generators. The resulting finite dominant map is surjective, and each unwanted proper closed subset has smaller dimension and nondense image. Intersect these opens for **all** components with this same basis and constant image, including their $K$-conjugates. A tuple $\xi$ of roots of unity lies in this open, by Zariski density of products of infinite subsets of the line. This is an existence argument only. It costs no height, since $h([1:\xi:w])=h([1:w])$ at every choice of the remaining coordinates $w$.

Thus every such image has a representative among isolated zeros in $\mathbb A^c$ of $f_j(\xi,w)=0$. Other components can remain positive-dimensional. We will show that the number of distinct isolated zeros is at most $\Delta_c$ and the **sum** of their heights $h([1:w])$ is at most $A_c$. Choosing one zero per distinct image gives (C) by summing over the full $K$-orbit of $z$ with the same slice. Conjugate points have equal absolute height. Summing the counts over the $\binom nc$ possible bases and then allowing the $[K:\mathbb Q]$ embeddings proves the count. For $c=0$ use the one empty tuple. For $c=1$ arrange also that no nonzero $f_j$ specializes identically to zero, another finite open condition. Apply the univariate factor estimate of Step 4 to each separately. Substituting roots of unity never increases the local row bounds. This proves both minima in 1.3.

**Step 2. The exact resultant input and its norm.** Here are details to fix all constants. For $c+1$ forms $G_i$ in $c+1$ variables of positive degrees $b_i$, the dense homogeneous resultant $\mathcal R$ is integral, has degree $D_i=\prod_{j\ne i} b_j$ in block $i$, is one on the coordinate powers in order, and vanishes exactly at a common projective zero. At a complex place,
\[
 |\mathcal R(G_0,\ldots,G_c)|\le\prod_i\|G_i\|_1^{D_i},          \tag{R}
\]
where the norms are coefficient sums. At a finite place the same assertion uses Gauss maxima.

For completeness the algebra underlying this input is as follows. Over characteristic zero the common-root incidence above $\mathbb P^c$ is a vector bundle (one independent linear equation per coefficient block), irreducible of dimension one below the coefficient space. Its image is closed by projectivity and is a hypersurface. In fact, fixing all blocks but $i$ to $X_j^{b_j}-X_i^{b_j}$ for $j\ne i$ gives a transverse grid of $D_i$ points and a form in block $i$ can hit just one. The corresponding fibre is finite, giving the dimension assertion. Take the irreducible equation, defined over $\mathbb Q$ by this construction, primitive over $\mathbb Z$. Block scaling gives multihomogeneity. For general other blocks the $D_i$ distinct points give $D_i$ different linear factors in block $i$, each once. To see simplicity, in a complex neighborhood of the grid the roots vary in disjoint analytic branches by the implicit function theorem and compactness. On each branch the incidence with block $i$ is a hyperplane bundle. A block-$i$ partial derivative of the irreducible equation is nonzero generically on the incidence, since the equation depends on that block in characteristic zero. Its nonvanishing is dense in each such analytic open, and projects to a dense open there in the other blocks by local triviality. Intersect for the finitely many branches. Each hyperplane now has a point with nonzero derivative, proving the degrees. For normalization take all monomials of degree $1+\sum_i(b_i-1)$. For each choose a dividing $X_i^{b_i}$ and replace that factor by $G_i$ to form a coefficient row. The square determinant vanishes at common roots by evaluation and is one at the coordinate powers. The irreducible equation divides it over $\mathbb Z$ by the vanishing ideal of the hypersurface and Gauss's lemma. This proves the normalization and the finite-place claim.

To prove (R), start with nonzero resultant. Holding all but block $i$ fixed, the others have finite common zero set since a positive-dimensional projective set meets every hypersurface of positive degree. Normalize each such $P$ to sup norm one. In variable degree $b$ the resultant as a polynomial in $G$ is
\[
 c_1^b\prod_P G(P)^{m_P},\qquad \sum m_P=D_i ,
\]
up to sign, with $|c_1|$ and $m_P$ independent of $b$. Indeed its zero hypersurfaces are exactly these evaluation hyperplanes. Substituting $G=L^b$ gives the $b$-th power of the linear-block resultant by equality of the universal zero sets, irreducibility, degrees and coordinate normalization. Comparing linear factors proves the formula.

Replace this block by $G'=\sum_{j=0}^c u_j X_j^k$, $|u_j|=1$. Some phases give $\sum_P m_P\log|G'(P)|\ge0$ by averaging on the torus, integrating first in a coordinate with $|P_j|=1$ for each summand. This uses $\int\log|a+b e^{it}|\,dt/(2\pi)=\log\max(|a|,|b|)$, from the power series for $\log(1-z)$ and its integrable boundary limit. Hence $\log|\mathcal R|/\prod b_j$ before replacement is at most its new value plus $\log\|G_i\|_1/b_i$. Replace all blocks in turn. The last resultant equals the determinant of the phase matrix to power $k^c$ up to sign, by surjectivity of coordinate powering, irreducibility of the determinant and the degrees and normalization above. The residual normalized log is at most $(c+1)\log(c+1)/(2k)$ by Hadamard. Let $k$ tend to infinity. This proves (R) without a height-convention constant.

**Step 3. Square systems without losing isolated points.** Write $q_j=f_j(\xi,w)$, homogenizing in $W_0,W_1,\ldots,W_c$, with $w_i=W_i/W_0$. In row $i=1,\ldots,c$ take
\[
 F_i=\sum_{j=i}^s a_{ij}q_j^{[d_i]},\qquad
 G_i=F_i+t W_i^{d_i},                                         \tag{S}
\]
where $[d_i]$ means homogenize to that degree and $a_{ij}$ are independent indeterminates. Each formerly isolated point remains isolated in the square system at $t=0$. In its local ring the tail $q_i,\ldots,q_s$ cuts a set of dimension at most $i-1$, since another $i-1$ equations isolate the point (each equation drops dimension by at most one there). Starting with $i=c$ and descending, the current dimension is at most $i$. On each component of dimension $i$ through the point some tail member is nonzero. A generic combination therefore drops the dimension to at most $i-1$. This works over successive algebraic closures of the parameter fields and simultaneously at all isolated points. The dimension facts used here are Krull's principal ideal theorem and the dimension formula for affine varieties over a field, applied at closed points. If $s=c$ simply use $F_i=q_i^{[d_i]}$.

Take an integer $k\ge1$ and the test form $G_0=\sum_{j=0}^c U_j W_j^k$. The resultant $R_k$ of $G_0,G_1,\ldots,G_c$ is nonzero as a polynomial. Its top $t$ coefficient is the resultant with $W_i^{d_i}$, nonzero at $U=(1,0,\ldots,0)$. Take its **lowest nonzero** $t$ coefficient $R_k^0$, and from this any nonzero coefficient $P_k(U)$ in the $a_{ij}$. It is homogeneous of degree $\Delta_c$ in $U$. For each isolated point $w$,
\[
 U_0+\sum_{j=1}^c U_j w_j^k\quad\text{divides }P_k(U).          \tag{F}
\]

Here is why the lowest coefficient works even at a singular multiple zero. Over the algebraic closure of the parameter field consider the $c$ affine equations $G_i(1,w,t)=0$ in $c+1$ variables through $(w,0)$. Every component there has dimension at least one and none can lie in $t=0$ by isolation. Adjoin free $U_1,\ldots,U_c$ and set $U_0=-\sum U_j w_j^k$ along such a component. The resultant divided by its common power of $t$ vanishes on the dense part $t\ne0$, hence at the original point for all free $U_j$. This proves divisibility of $R_k^0$ by the monic linear form. The linear form is independent of the $a_{ij}$, so division by it commutes with taking parameter coefficients. Extra components at infinity or elsewhere may contribute factors or cause the initial power of $t$ to be positive. They cannot remove (F). If the square projective special fibre is finite, $t$ can be omitted altogether, since some test form avoids those finitely many points.

**Step 4. Paying for the factors.** For any polynomial $P$ use the sum over places of local log Gauss norms at finite places and torus averages of $\log|P|$ at infinity, with weights $n_v$, extending to a common splitting field as needed. This sum is additive under products by the Gauss lemma and integration. It is nonnegative for a nonzero polynomial by successive one-variable Jensen bounds using a lexicographically leading coefficient and the product formula. The same induction gives log integrability, since the positive part is bounded on the torus and the leading coefficient polynomial has integrable log. For a linear form the sum dominates projective height by integrating first in a largest coordinate at each infinite place. This proves the univariate bound used in Step 1 by factoring and majorizing the torus average by log coefficient sum.

Take $k$ arbitrarily large with the power tuples of the finitely many distinct isolated points still distinct. For example take $k$ congruent to one modulo the orders of all nontrivial root-of-unity ratios among corresponding nonzero entries. Zeros and ratios of infinite order pose no problem. Thus (F) gives distinct factors, at most $\Delta_c$ of them. Their contribution is at least $k\sum_w h([1:w])$.

Write $m_{ij}$ for the exponents selected in the coefficient $P_k$ and $r_i=k\Delta_c/d_i$. Then $\sum_j m_{ij}\le r_i$ by the resultant block degrees. At an archimedean place put the $U_j,t$ on unit circles and $|a_{ij}|=1/\|f_j\|_v$ using the **original** equations. By (R) and the coefficient integral formula, the log torus mean for $P_k$ is at most
\[
 \Delta_c\log(c+1)+\sum_i r_i\log(s-i+2)
             +\sum_{i,j}m_{ij}\log\|f_j\|_v .
\]
At a finite place only the last sum is needed, by expanding the integral polynomial and the ultrametric inequality. Indeed every occurrence of $a_{ij}$ pays for one coefficient of $q_j$ and all other entries are integral monomials. Summing uses $H_1(f_j)$ with the **same multiplicities at all places**. Divide by $k$ and let $k\to\infty$ to obtain (B0). For the square choice insert a separate scalar $a_{ii}$ on each $q_i$ before coefficient extraction. There are only two terms per row including the perturbation, or one without it. This proves the two improvements. This argument derives the height estimate on paper, without computing a determinant or any slice.

**Step 5. An alternative that need not charge the sum of all root heights [theorem | unchecked | class].** One can take the smaller of (B) and the following finite upper bound. This is useful for large cuts with small roots. It requires polynomial operations on the source data, still no coordinate solutions.

In this step $\Delta_c$ always denotes the unshortened product in (B0), including $d_1$ for $c=1$ when using (S). For each candidate coordinate basis of size $n-c$ now use indeterminates $\xi$ and work over the algebraic closure of the rational function field in $\xi,a_{ij}$. Step 1 gives an isolated generic slice point on each contributing component for that basis. Use (S), replacing the test form by
\[
 G_0=\sum_{j=0}^N U_j\phi_j(\xi,W)^{[e']}+t W_0^{e'},\qquad e'=\max(1,e).
\]
The top power of $t$ has coefficient one. In the lowest nonzero $t$ coefficient take **any** nonzero coefficient $P(U)$ in $\xi,a_{ij}$, of $U$-degree at most $\Delta_c$. For each constant image $z$ under consideration, $\sum_j z_j U_j$ divides $P$. Indeed in Step 3 near the special point solve $G_0=0$ for a variable $U_j$ with $\phi_j$ nonzero there. This is regular there on the affine chart and specializes to the hyperplane of $z$. Its equation up to scaling is independent of all parameters, so the vanishing descends to every coefficient. For $c=0$ simply take a nonzero coefficient of $\sum U_j\phi_j(\xi)$ when the map is defined. In a univariate patch mapping by $[1:x]$ one may bypass this construction and work on the known chart directly with any nonzero defining polynomial.

On a possible chart $z_j\ne0$ put $r=(z_i/z_j)_{i\ne j}$. Write $P=\sum_{q=0}^m P_q(U_{\ne j}) U_j^q$ with $P_m\ne0$. If $m=0$ no such factor occurs. Otherwise choose $N$ independent integer row vectors $v_i$ where $P_m(v_i)\ne0$. The grid $\{0,\ldots,\Delta_c+1\}^N$ suffices, since multiplying $P_m$ by a nonzero linear form killing the previous span gives degree at most $\Delta_c+1$ and cannot vanish throughout that grid by univariate interpolation in succession. Write $V_1$ for the row matrix. The roots $-v_i r$ of the specializations $p_i(T)=P(U_j=T,U_{\ne j}=v_i)$ need never be matched or found. The case $N=0$ has height zero.

For any integer $l\ge1$ take $p_{i,l}=\det(TI-C_i^l)=\sum_{b=0}^m a_{ib} T^b$ for the companion matrix of the monic normalization of $p_i$. These monic polynomials have the $l$-th powers of the roots as roots by triangularization. With $\kappa_v=2$ at infinity and $1$ elsewhere put
\[
 B_v=\max\left(1,\ \kappa_v\max_{1\le i\le N,\,0\le b<m}|a_{ib}|_v^{1/(m-b)}\right),\qquad
 h(z)\le H_1\big(\operatorname{diag}(1,V_1^{-1})\big)+
                \frac1l\sum_v n_v\log B_v .                     \tag{M}
\]
Here the matrix means its tuple of linear forms. If a root exceeded $B_v$, the leading term would dominate by the geometric series or ultrametric bound. Thus $B_v$ bounds all $|v_i r|_v^l$. Invert the linear map by 1.2, the sign being immaterial. The $B_v$ agree over extensions on the same base place and only denominator primes and archimedean places contribute to their sum. Take the maximum over possible charts, bases, pieces and lists, with empty contributions zero. This may replace $T_*$ in (B) if smaller. The univariate version uses the single polynomial and no matrix cost. For a monic integral polynomial of degree $m\ge1$ whose roots at every archimedean embedding have modulus $\le L$, $L\ge1$, this version costs at most $\log L+\log(2m)/l$, since $|a_b|\le\binom mb L^{l(m-b)}$. In particular for $\prod_{n=2}^M(x-n)$ the bounds approach the exact maximum $\log M$ while (J) below grows as $\log(M!)$. Extraneous factors may still increase (M).

### 1.5 A valid negative cut on a curve, with a separate section contribution

**PROVED-FULL [theorem | unchecked | instance].** This is a geometric and EV example under the conventional dictionary, without a moduli interpretation. Over $K_*=\mathbb Q(\omega)$, $\omega^2+\omega+1=0$, use the smooth plane cubic
\[
 X^3+Y^3=Z^3,\qquad D=\{X=M_0 Z\},\qquad W=\text{cubic}\setminus D,
\]
where $M_0$ is a product of 60 distinct rational primes other than 3. Smoothness follows from the partials, geometric integrality from the simple zeros of $1-x^3$ (it is not a cube), and $D$ consists of three distinct geometric points. Take both maps to be identities onto their respective targets, $W^\circ=W$. The canonical line is trivial by plane adjunction ($K_{\text{degree }d}=\mathcal O(d-3)$ for a smooth plane curve), so the log line is $\mathcal O(1)$. Take $P=H=\mathcal O(1)$, $T_0=\mathcal O$, $a=8,\ell=1,R=2,b_{\rm EV}=1,\varepsilon=1/16$. The error line is very ample. On the sole patch $Z=1$ use arity two, equation $x^3+y^3-1$, height pairs $([x,y,1],[1])$, homogeneous contact with tuple $[x,y,1]$, equation $X-M_0 Z$ and guard 3 excluding places above 3. Use single unconditional clauses with no auxiliaries, primitive element $\omega$ and its displayed minimal polynomial. These coordinates give the affine presentation, height generators and closed embedding over every extension. The equation cuts precisely the required support. With $t=1,m=16,r=3$ choose
\[
 \sigma=(X-3Z)^{13},\qquad F_l=(X-3Z)^{13}X_l^3 .
\]
The D2 row-sum $U=4^{13}$ gives the integer in D2:161–164 for $J=0,N'=1$ as $C=-(2+1+27)=-30$. Use patch index zero and $p=y(x-\omega/2)$. In the order $x,y$ its index lists are $[0,1],[1]$ with coefficient lists $[(1,1)]$ and $[(0,1),(-1,2)]$. This is a proper cut and we now verify correctness directly.

**Degree-one points.** Every $K_*$-point has a zero coordinate. Here is the descent to justify exhaustiveness. The Eisenstein ring is Euclidean for the complex norm by rounding both lattice coordinates (squared error at most $3/4$). Put $\lambda_0=1-\omega$, of norm 3, so $v_{\lambda_0}(3)=2$. Units $\pm1,\pm\omega,\pm\omega^2$ represent the six distinct invertible classes modulo $\lambda_0^2$. Thus the cube of any element prime to $\lambda_0$ is $\pm1$ modulo $\lambda_0^4$ by expansion. For a primitive solution with all entries nonzero of $A^3+B^3+C_0^3=0$, pairwise coprimality follows and some entry must be divisible by $\lambda_0$ since no sum of three signs is zero modulo $\lambda_0^4$.

It suffices to rule out primitive $A^3+B^3=u C_0^3$ with $u$ a unit and $n=v_{\lambda_0}(C_0)>0$, all entries nonzero. The cube congruence forces $3n\ge4$. The three factors $A+\omega^jB$ all have positive valuation, their pairwise differences have valuation one, and they are coprime off $\lambda_0$. Rotating $B$ makes their valuations $3n-2,1,1$ in that order. Unique factorization writes them as units times those powers of $\lambda_0$ times pairwise coprime cubes $D_j^3$ prime to $\lambda_0$. Take their linear relation with weights $1,\omega,\omega^2$ and divide by $\lambda_0$. This gives
$v_1D_1^3+v_2D_2^3=-v_0(\lambda_0^{n-1}D_0)^3$
with units $v_i$. Reduction modulo $\lambda_0^2$ forces $v_2/v_1=\pm1$ by the distinct unit classes. Absorb the sign into the cube. This is the same primitive problem at $n-1>0$, impossible by descent.

On the retained patch the only eligible points therefore have $x=0,\ y^3=1$. All three survive. Their two heights vanish, and the primitive equation $X-M_0 Z$ hits exactly over the primes dividing $M_0$. Thus $N=\log M_0\ge60\log 2>30$ by residue-degree summation (all are unramified in the quadratic field of discriminant $-3$). With $\delta_{K_*}=\log(3)/2$ this proves EV correctness, including the identity lift. No assertion about a particular solver selecting this cut is necessary.

**Before splitting the leaves**, omit the irreducible positive-dimensional root from the point maximum and use $Z=1$ and either $y=0$, $2x-\omega=0$ or $x-3=0$ in addition to the cubic. Each pair has degrees $(3,1)$, heights bounded by $(\log3,\log4)$, no common point at infinity and a finite intersection. The map cost is zero. Thus $A_2\le\log3+3\log4=\log192$. The missing patch has $X=1,Z=0,Y^3=-1$, of cost at most $\log 2$ by the univariate rule. Formula (B) gives $\mathcal T\le\log192$, degree at most 6 over $\mathbb Q$.

One can sharpen this example directly. The affine lines $x=\omega/2,3$ yield respectively $[\omega:\sqrt[3]{7}:2]$ and $[3:\sqrt[3]{-26}:1]$ with all cube-root choices. The finite maxima are one, the complex maxima are 2 and 3. The $y=0$ and missing-patch points have height zero. So the actual maximum is $\log3$, from the section alone. All coefficient conjugates give the same answer. On the first line $y^3=7/8$ has no root in the quadratic field since a cube root of 7 has degree three over $\mathbb Q$. This tests a geometric leaf outside the relative degree promise. Points of $D$ are excluded entirely. At $R=1$ no marked field containing $K_*$ is eligible, and at $R=2$ precisely relative degree one is allowed here.

### 1.6 Exactly what the solver assertions buy

**[theorem | unchecked | class].** The paper reading of EV:954–1054 is as follows. A problem has a number field, smooth proper integral $X$, étale-local crossings ideal, big error line, integral $Y$ projective over the base with map to $X$ isomorphic over each listed affine patch, at least one nonempty patch, the two line presentations, contact, $b\ge1$ and rational $\varepsilon>0$. `Encoded` requires the primitive polynomial, degree and tolerance, and the two lists aligned at every index with equations, both height recipes and contact. `coverage` is $\forall P\,\exists\alpha,u$. Each of the next assertions has its own **one** partial recursive function before $\forall u,P,\alpha$ subject to that encoding. The first halts there with a cut and integer $C>0$. The second, only for $0<\dim X$, halts for **every** supplied $C\in\mathbb Z$ with a cut. Both require `Solved`, including the resolved index, closed proper exception, and for every algebraic point outside it and $D$, every minimal field of definition of relative degree $\le b$, a unique lift and for every lift
\[
 h_{KD}\le N_L+\delta_L+\varepsilon h_A+C.
\]
Here $N_L$ is the normalized truncated contact in that minimal field. See *EV:409–419* *(pinned Tier-1 external import)*, *669–706* *(pinned Tier-1 external import)* and *910–938* *(pinned Tier-1 external import)*. The relative degree condition restricts the inequality, never the geometric zeros.

Given a witness, syntactic sizes are partially recursive on the same promise by list arithmetic. On a total computable sequence of promised inputs this gives existence of total recursive sizes along that sequence. At fixed length there are finitely many bit strings in a fixed finite-alphabet encoding, hence a finite maximum over the promised ones for a fixed witness. These observations give no displayed index, validity decider, stopping bound for all strings, or comparison with any particular printed function.

**A minimum with different quantifiers.** For one problem with sole patch $\mathbb A^1_K$ in its ordinary coordinate and a fixed $C$ admitting a valid cut, let $S$ consist of those geometric patch coordinates off $D$ where the universally quantified correctness clause fails, including any lift failure. Then $S$ lies in the zeros of any valid polynomial. Its union $S'$ of conjugates over $K$ is finite. The monic $p_{\min}=\prod_{z\in S'}(x-z)$ belongs to $K[x]$, is encodable, divides every valid polynomial, and is valid by definition, including the empty product. Thus the least degree is exactly $|S'|$. This minimum concerns one problem. A simultaneous selector would have to serve every interpretation of a code. With $h_{\rm coeff}$ the projective sup height of the coefficient vector, for **every** valid degree-$d'$ polynomial $p$,
\[
 \sum_{z\in S'} h([1:z])\le h_{\rm coeff}(p)+\tfrac12\log(d'+1),
 \qquad h_{\rm coeff}(p_{\min})\le \sum_{z\in S'}h([1:z])+|S'|\log2 .
\]
For the first inequality use Step 4 and bound the archimedean log mean by log root-mean-square on the circle, then use orthogonality of monomials. For the second multiply the linear factors using coefficient sums at infinity and Gauss norms elsewhere. This gives a quantitative existence criterion up to the stated losses on a line. It does not require deciding $S$, nor assert minimum height at minimum degree.

### 1.7 From the raw price to (5)

**PROVED-FULL [implication | unchecked | class].** The following is a sufficient test. Its arithmetic assumptions are additional to (B). They are stated here to make the price comparison independent of any unverified conclusion about (D).

**Moduli and presentations.** For each $a$ used take D2:19–21 **M** (separated fine principally polarized level-three moduli, root specified, field and DVR functors) **plus D1**, quasi-compactness and finite presentation over $\mathbb Z[1/3,\zeta_3]$. Include both root choices as needed. Supply **H**, the arithmetic open immersion with $\mathcal O(1)=\ell\lambda$, and the section property on positive-dimensional strata, instantiated on the actual resolutions. In detail, at each positive node over $k_0\supset K_*$ supply smooth projective $X$, reduced SNC inverse exterior $D_X$, $H=\pi^*\mathcal O(1)$ big, $A_X=\omega_X(D_X)$, and
\[
 0\ne\sigma\in H^0(X,A_X^m H^{-r}),\qquad
 m=2a\ell t,\quad r=3t,\quad t\ge1 .
\]
Require the D2:111–133 presentations with $P$ very ample, $T_0=P A_X^{-1}$ generated, generator lists $p_i,t_j,u_l$ of $P,T_0,H$ respectively, $u_l$ the **original** pulled-back coordinates, and degree-$m$ polynomials $F_{lj}(p)=\sigma u_l^r t_j^m$ in $P^m$. Supply common coefficient clearing and an archimedean row bound $U_W\ge1$ with finite norms at most one. Use EV's identity modification and heights $h_{KD}=h([p_i])-h([t_j])$, $h_A=h([u_l])=\ell h_\lambda$, as well as $\varepsilon=1/(2a\ell)$. Require genuine `Problem`, `Encoded` and `Solved` with these identifications. The full conventional meanings of the scheme, bundle, section, field, height, contact, valuation, degree and computability definitions are assumed where used (D2:21,215 and U1). In particular the field-generated normalization of *EV:250–264* *(pinned Tier-1 external import)* agrees with absolute height. Proportional lists and finite extensions then preserve it by the product formula and local degrees.

**Contact inputs.** Specify a finite excluded set and actual comparison data. For example supply a projective spread of $\bar V$ with the **integral** fine interior open over the localized base, including inversion of 3, a proper counting model mapping to it compatibly with $\pi$ and target the inverse exterior. Require good principally polarized reduction away from 3 to extend the marking to an interior DVR point. The precise abelian-scheme inputs for this formulation are extension of a generic principal polarization as a principal polarization on a good abelian scheme over a DVR, and extension of the symplectic full level by finite étaleness of 3-torsion with its pairing. For homogeneous contact supply equality of its primitive reduction support with the same target off the exclusions, with any discrepancies confined to a specified finite set $T_W$ of base places. These data and extension facts are hypotheses, with no inference of their production from field points or the bare EV code. In either formulation one may charge all places over $T_W$ by
$\rho_W=[k_0:\mathbb Q]^{-1}\sum_{\mathfrak q\in T_W}\log N\mathfrak q$.
For exact comparison outside the EV exclusions take $\rho_W=0$.

**Point fields and the estimate.** For every marked $z/M$ of degree $f=[M:\mathbb Q]\le R$ on $W^\circ$ put $E=Mk_0$. Its inverse lift $x$ is over $E$. The minimal field $L=k_0(x)$ is generated by the affine residue coordinates, since those coordinates suffice by the affine relations and belong to every field of descent. Hence
$[L:k_0]\le[E:k_0]\le[M:K_*]=f/2$
by spanning, as $K_*\subset M,k_0$. Use $b_{\rm EV}=\max(1,\lfloor R/2\rfloor)$, or the weaker bound $R$. Write $\delta_F=\log|\operatorname{disc}F|/[F:\mathbb Q]$ and $s_M(z)=f^{-1}\sum_{v\nmid3,\ {\rm bad}}\log Nv$ for the principal object. On the surviving open the lift is off $D_X$. We need
\[
 N_L+\delta_L\ \le\ N_E+\delta_E
 \le s_M(z)+\rho_W+\delta_M+\delta_{k_0}.                         \tag{D}
\]
Here are direct justifications under the displayed inputs.

* For the same contact and exclusions, a model hit persists exactly by uniqueness of the extension on a proper separated model and base change of its closed-point image. For homogeneous contact a primitive tuple and independently primitive nonzero equations stay primitive upstairs, orders of evaluations multiply by ramification indices and changes of primitive choices are by units. Off the support the sums are finite by spreading the point over a ring of integers with finitely many primes inverted, or by a nonzero equation evaluation. For $w\mid v$ in $E/L$, write $e_w,f_w,d_w$ for relative ramification, residue degree and different exponent. If $h_v$ is the hit indicator, the difference of the first two combined terms, upstairs minus downstairs, is
$[E:\mathbb Q]^{-1}\sum_{v,w\mid v}(d_w-h_v(e_w-1))\log Nw$
by $\sum e_w f_w=[E:L]$ and discriminant transitivity. Indeed $d_w\ge e_w-1$ even wildly. Locally an element of valuation at least $1-e_w$, times any integer and then a downstairs uniformizer, lies in the upstairs maximal ideal. Modulo that uniformizer its multiplication is nilpotent, with zero trace. Cancel the uniformizer to obtain integral trace before that last multiplication, the inverse-different criterion.
* At good places of $M$ outside the exclusions and discrepancies, the supplied interior extension after base change and the projected model extension agree by separatedness. There is no hit even if reduction exits the birational open. Summing residue degrees above the remaining places costs at most $s_M(z)+\rho_W$ since $\sum f(w/v)\le[E:M]$. Primes already omitted by EV cost zero.
* For clarity the compositum inequality has a short trace proof. The separable algebra $M\otimes_{\mathbb Q}k_0$ is a product of fields with the chosen $E$ as one factor. The relative trace dual of $\mathcal O_M\otimes_{\mathbb Z}\mathcal O_{k_0}$ is $\mathcal O_M\otimes_{\mathbb Z}\mathfrak D_{k_0/\mathbb Q}^{-1}$ by a trace-dual basis. Any element of $\mathfrak D_{E/M}^{-1}$ in the chosen factor, extended by zero in the others, pairs integrally with the tensor order. Project back to get $\mathfrak D_{E/M}^{-1}\subseteq\mathfrak D_{k_0/\mathbb Q}^{-1}\mathcal O_E$. Thus the relative different divides the extended absolute one. Norms and the tower discriminant identity give $\delta_E\le\delta_M+\delta_{k_0}$. The number-field identities used here are that the trace dual is the inverse different, its inverse's ideal norm gives the relative discriminant, and absolute discriminants in a tower multiply by the relative discriminant norm after raising the base discriminant to the relative degree.

Off $V(\sigma)$ the height of the $F_{lj}$ list is exactly $r h_A+m h([t_j])$ by the product of the local maxima. Evaluation bounds it by $m h([p_i])+\log U_W$. Thus $\frac{3}{2a}h_\lambda\le h_{KD}+\log U_W/m$. Using `Solved` and (D) gives
\[
 h_\lambda\le a(s_M(z)+\delta_M)+P_W,\qquad
 P_W=a\left(\delta_{k_0}+\rho_W+\log U_W/m+C_W\right).             \tag{E}
\]
With $C_W$ prescribed as D2 (7), i.e.
$-(\operatorname{bits}|\operatorname{disc}k_0|+\operatorname{bits}N'+\operatorname{bits}U_W+\lceil J/a\rceil)$
for integral $U_W$, $N'$ the product of rational primes below $T_W$ or 1, this gives $P_W\le-J$. Indeed $\rho_W\le\log N'$ and $\log n\le1+\lfloor\log_2 n\rfloor$. For the positive-intercept solver keep $P_W$ as written. Each point either survives somewhere or reaches a point leaf by (A), regardless of multiple paths. Therefore
\[
 C^\#_{a,R}=\max\big(\{0,\mathcal T\}\cup\{P_W:W\text{ positive}\}\big)
 \quad\Longrightarrow\quad
 h_\lambda(z)\le a(s_M(z)+\delta_M)+C^\#_{a,R}.                  \tag{G}
\]
This is uniform over the indicated fields and all such marked points. With prescribed constants the raw $\mathcal T$ suffices, in particular majorizing every nonnegative leaf excess in D2 (8) at $J=0$. We used neither attainment in a minimal marked field nor a bad-reduction test on the leaves. We do not identify the raw maximum with the optimal excess.

**Actual representatives.** Keep the quantifiers of [CP036 (5)](../persistent/astra63_programm_a_wall3/CP-W3-036.md#L97-L104). For every $g>0$, number field $F$ of degree $D$, abelian $A/F$ of dimension $g$, $k=F(A[15])$ of degree $d\le15^{4g^2}D$, use one actual geometrically simple subvariety $B\subset A_k$ of each geometric type, $\beta=\dim B$, with a $k$-polarization, ordered full level three and primitive cube root. Require effective descent in the sense of existence of its marked form over its own field of moduli $K_*\subset M\subset k$ recovering $B$ over $k$, and a principally polarized symplectically marked $Z=(B\times B^\vee)^4$ over that $M$, $a=8\beta$. Its marked field may be smaller. Assume good reduction of $B/M$ implies good reduction of $Z$ and bad reduction of $B$ off 3 persists to $k$. For the latter it suffices to use the Néron–Ogg–Shafarevich criterion (good reduction iff trivial inertia on $T_3$ away from 3) and the torsion-free kernel of reduction modulo 3 in $\mathrm{GL}_{2\beta}(\mathbb Z_3)$. Triviality after finite extension gives finite inertia and level puts it in that kernel. Thus with $S=S_k(B)=d^{-1}\sum_{v\ {\rm bad}}\log Nv$ including places above 3, one has $s_M(z)\le(d/f)S$, by at least one place above each bad place counted downstairs.

Independently require the original stable-height normalization, duality and product rule and the **numerical** comparison
\[
 8h_{\rm st}(B)=h_{\rm st}(Z)\le h_\lambda(z)+c_a,\qquad c_a\ge0 .
\]
This is precisely [D2:219–223](astra63_w23_effective_vojta_D2.md#L219-L223), with leading coefficient one in the chosen embedding. For $f\le R$ put $Q_{a,R}=1+(C^\#_{a,R}+c_a)/8$. With $H(B)=1+\max(0,h_{\rm st}(B))$, (G) implies
\[
 \frac{H(B)}{(2d)^{1000}(1+S+\delta_M)}
 \le \frac{\max(\beta d/f,Q_{a,R})}{(2d)^{1000}}
 \le \frac{\max(\beta,Q_{a,R})}{(2f)^{1000}} .                  \tag{H}
\]
The first step bounds the weighted average with weights $1,S,\delta_M$ and coefficients $Q_{a,R},\beta d/f,\beta$. The second uses $d\ge f$. A sharper leaf-only test uses $H(B)\le 1+(\mathcal T+c_a)/8$ and $1+S+\delta_M\ge1+\tfrac12\log3$ by the tower over $K_*$. On survivors with $J\ge c_a+8$, (E) gives $H(B)\le\max(1,\beta(s_M(z)+\delta_M))$.

In particular a **sufficient** comparison for (5), $H(B)\le C_g(2d)^{1000}(1+S+\delta_M)$, $C_g\le(2D)^{\operatorname{ack}(4,g+2)}$, on the bounded branch is
\[
 \max\{g,\max_{1\le\beta\le g} Q_{8\beta,R}\}
       \le 4^{1000}\,2^{\operatorname{ack}(4,g+2)} .              \tag{I}
\]
Indeed $f\ge2,D\ge1$. To use one dimension-only multiplier for **all** degrees, one option is to verify
$\max\{\beta,Q_{8\beta,f}\}\le (2f)^{1000}\,2^{\operatorname{ack}(4,g+2)}$
for every $1\le\beta\le g$ and every even $f\ge2$, using trees with $R=f$. Alternatively, beyond a proved cutoff one needs an independent tail bound. For example, if one also has the first row $h_\lambda\le a s_M(z)+U_g f^{1/4}(1+\delta_M)$, the remainder in $H$ after $\beta s_M(z)$ is at most $A f^{1/4}(1+\delta_M)$ with $A=1+(c_a+U_g)/8$. For $f\ge (A/(2\beta))^4$ this gives $H\le2\beta(s_M(z)+\sqrt f(1+\delta_M))\le 2gd(1+S+\delta_M)$, enough with multiplier $g$. A common integer cutoff must cover all $\beta$, and the bounded comparison must still be verified. No such first row is used in (B)–(I).

## 2. CONDITIONAL / PARTIAL / NUMERIC

**CONDITIONAL [implication | unchecked | class].** No actual moduli tree or small-output theorem is supplied here. A first application needs the finite arithmetic moduli and Satake presentations of D2:19–21,217 with D1, the indicated resolutions, line and section identities (or proofs producing them), the EV dictionary, contact data and extension properties of 1.7, and the actual cuts or bounds controlling these same costs. A run would also require an index and an implemented encoder. The optional fixed-intercept consequence in Section 4 needs the stated unramified-tower input. No tower theorem enters (B), (M), (I) or the finite degree-sensitive obstruction. The separate stable comparison requires a numerical $c_a$ in this normalization. Invoking a theta comparison would further require the precise stable-to-theta inequality, determinant bound, arithmetic weight, extension and absence of common interior zeros on the compatible finer cover. No such analytic input is verified here. The smallest numerical test is a fully presented positive-dimensional node ending in points, with (B0) evaluated on each of its three sources of exclusions and the missing birational open. The cubic verifies the mechanics outside moduli. It supplies no value of $c_a$ or representative in (5).

**Archive boundary.** Even success in (I) leaves the choice and descent of actual representatives, the all-degree issue, and the separate representative-to-archive transfer. In particular keep the precise inputs [CP036:24–36](../persistent/astra63_programm_a_wall3/CP-W3-036.md#L24-L36) and the reduction itself as obligations.

* (P) For **every** positive-dimensional semistable polarized $Y/k$ of dimension at most $g$ and surjection to a geometrically simple quotient $B$ with $B[3]$ rational over $k$, put $y=\min(H(Y),\max(1/(32gd),S(B),(\delta(B)-12d)/(2d)))$, $V_0=2^{100}(g+1)^{36}(H(Y)+\log^+(1/y))/y$. Require at most $V_0^{64g}$ distinct images of $k$-points of height $\le H(Y)/V_0^2$ on the indicated quotient.
* (O) For a finite generating set of canonical heights at most $v$, require both original-field model predicates at every threshold $\ge D(N_0J_0)^6(H(A)+v)$, where $m_0=16g,\ N_0=15(m_0!(64m_0^2)^{m_0}+1),\ J_0=N_0^{4(8g)^2}$. This includes the unnormalized bad sum, eventual multipliers, relative Faltings constraint, all semistable-or-proper tests and the ground and Néron lattices [L:249–258,284–286,335–342,367–368](../../statements_only/statements_only/LangSilvermanConjecture.lean#L335-L342).
* CP036 uses $L_0=\max(1,\max_i H(B_i)/\max(1,S(B_i),\delta(B_i)/(16d)))$ and threshold $(2DL_0)^{2^{28}(g+1)^5}$. Its numerical and geometric transfers to the printed integer are separate. [L:304–379](../../statements_only/statements_only/LangSilvermanConjecture.lean#L304-L379) requires every ground $F\subset\overline{\mathbb Q}$, $A,m,c$, $q=c.\mathrm{canon}$, $B_*=(2D)^{\operatorname{ack}(32,g)}$. For $g>0$ it requires Below and Over at $B_*q(P)$ for every generating singleton, Over at $B_*t$ for every generating real sublevel and Over at $(B_*r)^r\mathrm{reg}$ for every independent generating $r$-list, with the half-pairing. Generation uses the ground endomorphism module with a fixed nonzero multiple as in L:319–323. HeightGap in **all** dimensions requires $1\le B_*q(P)$ off finite order and the count $\le B_*(\lfloor\sqrt{B_*T}\rfloor+1)^r$ for every natural $r,T$ and every subgroup of rank $\le r$. The leaf bound alone proves none of these conclusions.

## 3. HUNCHES & UNEXPLORED BRIDGES

None.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**Arbitrary outputs [counterexample | unchecked | class].** Fix a sole ordinary affine-line patch with empty equation list on $\mathbb P^1$, a valid nonzero $p$ and its integer $C$. Multiplication by $\prod_j(x-N_j)$ for distinct new integers $N_j>1$ preserves a nonempty retained open and every correctness requirement by restriction. The factors are encodable. Degree, number of geometric exceptions and their heights are unbounded. Even with **one** new factor the projective coefficient height is unbounded at fixed resulting degree. Indeed for any polynomial with distinct nonzero integral roots $n\in I$, remove its power of $x$ and call the remaining nonzero constant coefficient $b$. At every finite place the Gauss norm divided by $|b|_v$ is at least $\prod_{n\in I}|n|_v^{-1}$ by multiplicativity, and the archimedean coefficient maximum divided by $|b|_v$ is at least one. Hence
\[
                     h_{\rm coeff}(p)\ge\sum_{n\in I}\log|n|.    \tag{J}
\]
This survives normalization and even arbitrary further polynomial factors. Scalar rescaling alone would leave projective height unchanged.

This obstruction extends to the **uniform witness quantifiers**. Fix a promised code with this unique arity-one, equation-free patch. For any interpreting problem, `EqPatch.Encodes` realizes every base-field coordinate, and properness of the old exception implies a nonzero polynomial there. Thus the enlarged cut stays proper for every interpretation simultaneously by infinitude of the field. For either existential function one may postcompose at this single input (including the chosen $C$ for the second) with this finite list operation, retaining the returned integer for the first. Equality of finite codes and multiplication by $x-N$ are computable by list operations and rational arithmetic. Partial recursiveness is preserved. Hence even among witnesses satisfying the full assertions there is no common finite upper bound at that input. This leaves the possibility of a good choice of witness entirely open.

**Forced growth without padding [counterexample | unchecked | class].** On the three-point line take $K_*$, $D=0+1+\infty$, identity maps, sole patch $[x:1]$, $P=H=A_X=\mathcal O(1)$, both height pairs $([x,1],[1])$, $b=1$, $\varepsilon=1/16$, homogeneous contact $XZ(X-Z)$, guard 3 as in 1.5. These give the ordinary EV problem and code (the log line has degree one). For prescribed $C=-T$ and every integer $n\ge2$ on the patch,
$N_{K_*}\le\log(n(n-1))<2\log n$,
by primitive reduction and residue-degree summation. Thus **every** valid cut must vanish on all $2\le n\le m$ whenever
\[
             T\ \ge\ \tfrac12\log3+\tfrac{17}{16}\log m .
\]
Otherwise $(15/16)\log n\le N_{K_*}+\delta_{K_*}-T$ fails, also at equality in the displayed threshold. For $m\ge2$ this forces degree at least $m-1$, projective coefficient height at least $\log(m!)$ by (J), and raw leaf height at least $\log m$. The necessity holds conditional only on validity. Existence for all $T$ here would use `prescribed_correct`. This rules out uniformity in $C$ even for minima, and polynomial growth in $|C|$ for these two sizes. It says nothing against an upper bound depending sufficiently on $C$, or against (5) on actual representatives.

**A degree-sensitive strengthening [implication | unchecked | class].** In that same three-point presentation allow the input bound $b$ to vary. Take **any** number field $E\supset K_*$ of degree $n\le2b$ and an integer $L\ge2$. If
\[
 T\ge\delta_E+\tfrac{17}{16}\log(3L),\qquad
 D_0=\big(L\sqrt{\pi/2}\,\exp(-\delta_E/2)\big)^n,
\]
then every valid polynomial has degree $\ge D_0$ and projective coefficient height $\ge D_0\log L$. All the roots used for this lower bound have heights in $[\log L,\log(3L)]$.

Indeed $E$ is totally imaginary. In one complex embedding from each pair the lattice of integers has covolume $2^{-n/2}|\operatorname{disc}E|^{1/2}$ by replacing each pair of conjugate rows in the integral-basis determinant by real and imaginary parts. Average the lattice count in translates of the product of disks of radius $L/2$ over a fundamental parallelepiped. Tiling gives volume divided by covolume, namely $D_0$. Choose a translate with at least that many points and subtract one of them. Adding $2L$ gives distinct integers $\alpha$ of $E$ in the disk of centre $2L$ and radius $L$ in every embedding. For $F'=K_*(\alpha)$ we have $[F':K_*]\le b$, $\delta_{F'}\le\delta_E$ and $|\alpha-1|<|\alpha|$ at every infinite place. Thus
$N_{F'}\le [F':\mathbb Q]^{-1}\log|\operatorname{Norm}_{F'/\mathbb Q}(\alpha(\alpha-1))|<2h([1:\alpha])$.
The same contradiction forces every one of these roots. The finite-place argument of (J) over $E$ charges the sum of their normalized log absolute norms, at least $D_0\log L$.

For example $E=K_*(2^{1/b})$ has degree $2b$ by Eisenstein at the inert prime 2. Its normalized log discriminant is at most $\tfrac12\log3+\log b+\log2$ by the relative power-basis discriminant $b^b2^{b-1}$ in absolute value. Taking $L=4b$ and the ceiling of the threshold with this upper bound gives $T=O(\log(2b))$ and $D_0\ge(2\sqrt b)^{2b}$ directly. Thus neither size admits a polynomial bound in $b$ and $|C|$ even with the rest of this packet fixed. For **fixed** $T$ the same exponential-in-degree obstruction follows conditionally along a sequence with bounded $\delta_E$, taking fixed sufficiently large $L$ and then $T$. The exact additional input would be the class field tower existence theorem of Golod–Shafarevich in the form “some number field has extensions of unbounded finite degree unramified at all finite places.” Such extensions have constant normalized log discriminant, and adjoining $K_*$ adds at most $\delta_{K_*}$ by (D). This external theorem was not source-verified here. The preceding calculation with $2^{1/b}$ requires no infinite tower. These witnesses concern coefficient and degree costs in this presentation. They do not force comparably large individual leaf heights or settle the moduli problem.

**Smallest boundaries and geometric shortcuts [counterexample | unchecked | instance].**

* A nonvacuous fixed-input control for 1.6 and the padding test is $\mathbb P^1/\mathbb Q$, empty divisor, sole affine patch, identity, $b=1$, $h_{KD}=-2h$ via $(\mathcal O,\mathcal O(2))$ with lists $[1],[x^2,x,1]$, and $h_A=h$ via $\mathcal O(1)$, $\varepsilon=1$. Use the standard embedding and homogeneous equation 1 for empty contact, no exclusions. Then $C=0$, $p=1$ works, as does $C=1$. At $C=-1$ the precise affine failures are $0,1,-1$, since $3h\ge1$ for height at least $\log2$ and rational height zero has just these affine values. Thus $x(x^2-1)$ is minimum degree and $2$ survives. This control has no section property (4). In dimension zero, $\operatorname{Spec}\mathbb Q$ with whole patch, identity, trivial $[1]$ lists, empty contact, $b=1$ and $\varepsilon=1$ has big error line there and cannot exclude its point. Prescribing $-1$ would demand $0\le-1$.
* Missing patch alone can carry the whole price. In the empty-divisor control use $U=\mathbb P^1\setminus\{[N:1]\}$ with coordinate $u=1/(x-N)$, $N>1$. Present the original coordinates by $[Nu+1:u]$ and their degree-two products. With $p=1,C=0$ there is no affine zero yet the missing point costs $\log N$. A cut-only or intercept-only height estimate misses it. With a fixed patch the cubic instead shows a distinct maximum from the section.
* For a contracted fibre the blowup of $\mathbb A^2$ at $(N,0)$ has a chart $(u,v)\mapsto (N+u,uv)$. The exceptional equation $u=0$ has no isolated affine zeros. Its image is the codimension-two point $[1:N:0]$ of height $\log N$. Here $A_1=0$, $H_\Phi=\log(N+1)$, so the map cost in (B) is asymptotically sharp. Replacing $N$ by a primitive element $\alpha=N+\sqrt2$ gives fixed formal coefficient code $\alpha$, fixed field degree and unbounded height (both embeddings have modulus at least $N-\sqrt2$). Likewise $x-1/N$ has bounded archimedean coefficients and root height $\log N$. The primitive polynomial and denominators matter.
* The products of **other** degrees in (B0) are necessary in general. In $\mathbb A^c$, $c\ge2$, take $x_1-N=0$ and $x_i-x_{i-1}^d=0$ for $2\le i\le c$, $d,N\ge2$, with $\Phi=[1:x_c]$. At infinity the highest powers force $x_1,\ldots,x_{c-1}=0$, leaving just the projective $x_c$-axis point. The projective intersection is finite. The unique affine image has height $d^{c-1}\log N$. The square bound is $d^{c-1}\log(N+1)+(c-1)d^{c-2}\log2$, asymptotically sharp for fixed $c,d$ as $N$ grows. Thus a linear sum of unweighted input heights misses an arbitrarily large factor.
* Homogenizing $x=0,\ xy-y=0$ in the affine plane keeps the affine origin but adds $[0:1:0]$ in $[X:Y:Z]$. Worse, $x=0,\ xy-y=0,\ xz-z=0$ in affine three-space has only the origin and its separate homogenizations contain the line $X=W=0$ at infinity, with $W$ homogenizing. Every test form of positive degree meets that line, so the undeformed resultant vanishes identically. The special-fibre improvement of 1.3 would be unjustified by affine finiteness. A closure of a restricted domain can likewise add all the missing endpoints, as for $x\ne0$ in the line. Formula (A) uses actual domains, and (F) only requires divisibility. No factor is declared an actual leaf by elimination alone.

## 5. DO-NOT-REDO & KILL CRITERIA

* If a presented image can leave the intended set, repair the graph, denominators and patch alternatives before using Step 1. If a test form meets an excess component for every choice, keep the deformation. If re-embedding changes the tuple, charge its map into the original coordinates.
* If a proposed universal bound ranges over all valid outputs, apply (J) at one fixed code. If it concerns a minimum for the prescribed solver, compare first with the forced roots at $C=-T$. Neither test eliminates a controlled selector meeting the needed budget.
* If (I) fails with these upper bounds, no violation follows. One may instead reduce the bound, choose another valid presentation or cut, or restrict to actual representatives and their corrected prices. A counterexample to a claimed price on a required representative needs the actual ratio in (H) above that price, respecting the choice of representatives.

**Precise open question.** Can one exhibit or bound a choice of valid arithmetic presentations and cuts, with a numerical stable comparison, for which $\max\{\beta,Q_{8\beta,f}\}\le (2f)^{1000}2^{\operatorname{ack}(4,g+2)}$ for every $g\ge1$, $1\le\beta\le g$ and even $f\ge2$, or through an independently justified cutoff with the tail separately priced? This is a sufficient target for (5). The existence of one small enough choice remains unproved. Every supplied tree now has an upper bound computable from its equations before finding its point coordinates.

The self-digest is SHA-256 of the UTF-8 file with only its own 64 hexadecimal digits replaced by 64 ASCII zeros, preserving the final newline. The sole deliverable is this report.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] For every supplied finite tree in 1.1, (B0) and (B) bound all geometric leaf heights, counts and degrees before solving the point coordinates, with (C) for each orbit and (M) for direct maximum bounds. [implication | unchecked | class] For every valid three-point cut under the threshold condition in Section 4, degree is at least D_0 and log coefficient height is at least D_0 log L. [implication | unchecked | class] Under 1.7, (I) suffices for (5) at f <= R. Paper, exec: false."
  open_assumptions: "Numerical arithmetic moduli, D1, contact and EV dictionary, actual controlled presentations and outputs, marked descent and reduction, stable comparison, all degrees or a proved tail. The archive transfer including (P) and (O) is separate. Gate D delta 0/6 and 0/41."
  hunches: "none"
  refuted: "[counterexample | unchecked | class] Bounds uniform over valid outputs or all witnesses at a fixed line input, polynomial dependence on the absolute prescribed integer for minimum degree or coefficient height on the three-point line, and omission of patch, map or excess-component costs."
  do_not_redo: "If the projective intersection has excess dimension, keep the perturbation. If a size claim concerns a selector, test forced roots. Failure of an upper estimate does not refute (5)."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM — explicit degree-weighted height bound for a supplied descent, with a separate necessary growth test for prescribed cuts."
  audit_needed: "Independent review of the coordinate slices, resultant norm and degeneration, orbit and maximum bounds, Eisenstein descent, trace comparison, lattice lower bound, numerical conversion and solver quantifiers."
  next_attack: "Bound a valid choice of presentations and cuts together with c_a against the all-degree inequality in the precise open question."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_w3_cut_height.md 1a663f1d233fbc06b38325c1057e19b70552ea2995e0c161bccd62b27aa78c3e"
```
