# Wall 2 on the Fermat septic — quintic exclusion and rational sextic elimination

**Baseline** `c9cbbe2b3e54dc4fd961ceb79d24e8266720b128`. Work is over \(\overline{\mathbf Q}\). Let \(C\subset X_7\) be an integral nonplanar image of degree \(d\), let \(p=p_a(C)\), and let \(g\) be its normalization genus.

| Status | Result |
|---|---|
| **PROVED** | \(X_7\) contains no integral nonplanar quintic of any geometric genus. This includes both double-transposition characters, every singular \((2,3)\) elliptic quintic on a smooth quadric, and every orientation of a quadric cone. |
| **PROVED** | No rational sextic has compatible \(C_3\) or \(S_3\) symmetry. A rational sextic with \(p=1\) has trivial monomial stabilizer. Cusps are excluded for every \(p\). |
| **COMPUTED** | Exact coprime eliminants exclude a single-transposition section family and four secant families. An additional two-jet identity excludes the normal \(V_4\) family with a common image of the fixed branches of one involution. |
| **OPEN** | The unrestricted saturated nodal-sextic system, including asymmetric curves and higher-\(p\) involution strata outside the exclusions below. No characteristic-zero counterexample was obtained. The number-field height assertion has wider scope. |

Carbon’s audit and checker occur in the pinned tree. The W10-04 response is a working-copy input. Its SHA-256 is `610bfa32872ff564d830281c69aae2c641cb2bda4aca8e24b8c5634e67c4545c`, matching Carbon's recorded bytes. [Audit](webui_audit_w10_03_04_carbon.md#L90-L129) · [Carbon checker](../checks/webui_audit_w10_03_04_carbon_check.py#L909-L945) · *Response* *(private archive)* · [Height statement](../../statements_only/statements_only/FourTermEquation.lean#L24-L38)

## 1. PROVED — an arithmetic-genus bound on all three pair projections

Write \(m_L=C\cdot L\) for the 147 Fermat lines and \(T=\sum_L\binom{m_L}{2}\). The W6 line-lattice result gives
\[
T\ge 2d^2-7p+7.
\]
The lines span the *rational* Néron–Severi group. Their Gram spectrum is \(21^{(1)},(-7)^{(72)},(-14)^{(18)},0^{(56)}\), and exactly 90 primitive Fermat characters have all Galois conjugates of Hodge type \((1,1)\). With \(A,B\) the squared norms of the \(-7,-14\) projections of \(m\), respectively, \(\sum m=21d\), \(A+B=21d+2T-3d^2\), and \(C^2=d^2/7-A/7-B/14=2p-2-3d\). Hence \(B=4T-8d^2+28p-28\ge0\). The verifier replays the Gram identity on every column, its four traces and the character count. [W6 proof and audit](../wave-06/webui_audit_w6_05_07_carbon.md#L100-L117) · [Lattice replay](../checks/astra_w10_x7_nodal_and_quintics_check.py#L276-L320)

For \(d<7\), \(C\) avoids points with two zero coordinates. At such a point the seventh-power factorization forces a hyperplane section to vanish to order at least seven on a branch, contrary to its degree. Fix a pairing and map **the image curve \(C\) itself** to \(\mathbf P^1\times\mathbf P^1\) by the two coordinate ratios. For the pairing \(01|23\) put \(u=x_0/x_1,\ v=x_2/x_3,\ w=x_1/x_3\). Generically
\[
w^7=-\frac{v^7+1}{u^7+1},\qquad k(C)=k(u,v)(w).
\]
Both pencils are basepoint-free of degree \(d\). The generic degree over \(k(u,v)\) is one or seven by Kummer theory and divides \(d<7\). Thus the image \(\Gamma\) has bidegree \((d,d)\) and the map is birational. *Disjoint-zero argument* *(private archive)*

Blow up the 49 points \((\alpha,\beta)\) with \(\alpha^7=\beta^7=-1\). All four coordinates are units above each such point. In the surface local ring,
\[
(v-\beta)\frac{v^7-\beta^7}{v-\beta}
=-w^7(u-\alpha)\frac{u^7-\alpha^7}{u-\alpha}.
\]
The divided differences take the nonzero values \(7\beta^6,7\alpha^6\). Hence the grid ideal pulls back to the invertible ideal \((u-\alpha)\) of the single line \(L_{\alpha\beta}\), also on \(C\). The universal property of the blowup lifts the map from \(C\), including at its singular points. The induced map \(C\to\Gamma'\) to the strict transform is finite birational. The exceptional divisor pulls back to \(L_{\alpha\beta}|_C\), so the multiplicity of \(\Gamma\) at the grid point is exactly \(m_{L_{\alpha\beta}}\). The cokernel of \(\mathcal O_{\Gamma'}\hookrightarrow\pi_*\mathcal O_C\) has nonnegative length. Consequently
\[
(d-1)^2-\sum_{L\text{ in this pairing}}\binom{m_L}{2}
=p_a(\Gamma')\ \ge\ p_a(C).
\]
Summing the three inequalities gives **\(T\le3((d-1)^2-p)\)**. Equality implies that all three lifted maps are isomorphisms to their images. This retains the singularity genus even when a singular point of \(C\) lies on a Fermat line.

### Quintic certificate and the Weierstrass equations

At \(d=5\), upper minus lower is \(4p-9\). Castelnuovo's arithmetic-genus bound for a nondegenerate integral space quintic gives \(p\le2\). Thus every such quintic is excluded. For \(g=1\), the pairs (lower, upper) at \(p=1,2\) are \((50,45),(43,42)\). An integer resultant packages the contradiction. Initially \(T\le45\) and \(T\ge43\), forcing \(p=2\). The strengthened upper bound then gives \(T\le42\). For \(H(T)=\prod_{i=43}^{45}(T-i)\), \(J(T)=\prod_{i=0}^{42}(T-i)\),
\[
\operatorname{Res}(H,J)=\prod_{i=43}^{45}J(i)=43!\,44!\,45!/2\ne0.
\]
This is an eliminant of proved necessary intersection conditions. The geometric argument transfers it to the full Weierstrass incidence problem. [Resultant replay](../checks/astra_w10_x7_nodal_and_quintics_check.py#L323-L344)

In \(k[x,y]/(y^2-D)\), \(D=x^3+Ax+B\) squarefree, write \(f_i=U_i+V_i y\), with degrees at most \(2,1\). The septic gives 18 coefficients of \(1\) and 17 of \(y\). For the paired forms \(f,\epsilon f(x,-y),h,\epsilon h(x,-y)\), \(\epsilon=+1\) leaves the 18 even equations and \(\epsilon=-1\) leaves the 17 odd equations. A general quadric is imposed by the kernel of the \(10\times10\) matrix with columns \(f_i f_j\), \(i\le j\), in the basis \(1,\ldots,x^5,y,\ldots,x^3y\) of \(H^0(10O)\). The rank of the symmetric form from the kernel vector specifies a smooth quadric or cone. An invertible change of the four sections changes the septic coefficients as well.

On \(y^2=x^3+x+1\) the checker finds a one-dimensional quadric kernel of ranks \(4,4,3\) for \([1:x:y:xy]\), \([x:x^2:y:xy]\), \([1:x:x^2:xy]\), respectively. The first has a cusp at infinity. The latter two identify \((0,\pm1)\) with distinct tangent directions. The first two satisfy \(f_0f_3=f_1f_2\), the third \(f_0f_2=f_1^2\). All miss the septic. The tests repeat after a nonmonomial change of basis, with a fresh septic evaluation. The genus proof applies to every orientation and also to smooth elliptic quintics with no quadric. [Incidence and controls](../checks/astra_w10_x7_nodal_and_quintics_check.py#L347-L416)

## 2. PROVED — order three and the arithmetic-genus-one symmetry boundary

For a rational sextic on the squarefree-disjoint locus, Carbon's \(W(f_0^7,f_1^7,f_2^7)=c(\prod f_i)^5\), \(c\ne0\), implies immersion. At a putative cusp at zero, \(c_{i,1}=\lambda c_{i,0}\). A vanishing coordinate then has a multiple zero. If all are units, the derivative row of the power Wronskian is \(7\lambda\) times its value row, contradicting the nonzero right side. In particular a rational image with \(p=1\) has one ordinary node. Diagonal seventh-root twists of a compatible subgroup can be removed as in W10-04. The stabilizer injects into \(S_4\), since an order-seven source automorphism cannot preserve six distinct coordinate zeros. *Wronskian* *(private archive)* · *Symmetry normalization* *(private archive)*

**Full \(C_3\) elimination.** Conjugate the source generator to \(t\mapsto\omega t\). A fixed coordinate section in a nonzero residue class of exponents modulo three would have a multiple zero at \(0\) or \(\infty\). Its constant is therefore nonzero and its exponents are \(0,3,6\). The common character is trivial in this lift. The other sections are \(F(t),F(\omega t),F(\omega^2t)\). They are units at zero by disjointness and \(F'(0)\ne0\) by immersion. Section scalings and source scaling give
\[
F=1+t+bt^2+ct^3+dt^4+et^5+gt^6,\qquad f_3=1+ht^3+jt^6.
\]
Independent section scalings preserve the multilinear equations. Take coefficients of \((R_3-R_0)/(-7)\). The first five solve successively for \(h,d,e,j,g\), with constant pivots \(6,-24,-60,120,1140\). For example \(h=6b+c+5\). From the resulting rows \(P_5,P_6,P_7\), eliminate \(c\) using \(\operatorname{Res}_c(P_5,P_6)\) and \(\operatorname{Res}_c(P_5,P_7)\). Their degrees in \(b\) are 11 and 14, their rational gcd is 1, and the primitive positive-leading eliminants have Sylvester determinant **55 modulo 101**. This integer determinant proves emptiness over \(\overline{\mathbf Q}\) and excludes \(S_3\) as well. [Exact rows and elimination](../checks/astra_w10_x7_nodal_and_quintics_check.py#L60-L106)

**All compatible symmetries at \(p=1\).** At \(d=6\) the improved interval is \(79-7p\le T\le75-3p\). For \(p=1\), \(T=72\) and \(B=0\). Each lifted pair projection is an isomorphism to its image. For a single transposition the two fixed source points map into its fixed plane because the isolated fixed target point is on a coordinate axis. At any smooth fixed branch its nonzero tangent is anti-invariant, transverse to the fixed plane. An exchanged pair of branches mapping to a fixed point must use the unique node. Its two distinct tangents are exchanged and therefore both transverse to that plane. The pullback of the fixed plane can have degree at most \(2+2=4\), contradicting degree six.

For the double transposition \(\sigma=(01)(23)\), write \(L_j\) for \(x_0=-\zeta^j x_1,\ x_2=-\zeta^j x_3\), with \(\zeta\) a primitive seventh root. Then \(\sum_j m_{L_j}=6\). Indeed the quadric \(x_0x_3=x_1x_2\) cuts out these seven lines and seven in the other ruling. In the line index space take the difference of their indicator vectors, centering each in its 49-line family. The checker verifies this is a \(-14\) eigenvector. Each family has total intersection \(7d\), so centering cancels in pairing with \(m\). Since \(B=0\), the two ruling totals agree and add to \(2d\).

If \(P\in C\cap L_j\) for \(j\ne0\), then \(\sigma P\) is obtained from \(P\) by scaling the \(02\) coordinate pair by \(\zeta^{-2j}\) relative to the \(13\) pair. All coordinates are nonzero, so these are distinct points of \(C\). Their lifted \(02|13\) images coincide because the ratio map is invariant under this seventh-root scaling, and so is its unique lift on the axis-free locus. This contradicts the isomorphism. All six intersections would therefore be on \(L_0\). The hyperplane pencil through \(L_0\) then has residual degree zero on the normalization, forcing \(C\) into a plane. This excludes both involution types. Every nontrivial subgroup of \(S_4\) contains an element of order two or three, proving the claim. [Line eigenvector and interval checks](../checks/astra_w10_x7_nodal_and_quintics_check.py#L247-L320)

## 3. COMPUTED — involution systems and multiple secants

For a single transposition normalize the switched pair to \(F(t),F(-t)\), \(F_0=F_1=1\) (subscripts here denote coefficients of \(F\)). The two fixed coordinate sections \(U,V\) are even because an odd lift would make both vanish at the source fixed points. Both have nonzero constants by squarefreeness. Scale them to constant one. Set
\[
F=1+t+bt^2+ct^3+dt^4+et^5+gt^6,\quad
U,V=1+(s\pm r)t^2+(v\pm rj)t^4+(g+w\pm rk)t^6 .
\]
Here \(r\ne0\) because the Wronskian of \(F^7,U^7,V^7\) at zero is a nonzero multiple of \(r\). In \((R_i-R_0)/(-7)\) take the average for \(i=2,3\) and their difference divided by \(2r\). Reflection leaves one independent row at even degree and two at odd degree. Through degree four the pivots for \(c,v,j,e,w,k,g\) are \(-6,24,24,-60,120,120,1140\). The verifier constructs all **21 remaining polynomials in \(b,s,q=r^2,d\)**. Their common zero set with \(q\ne0\) and the original admissibility conditions is open as a research question.

The entire normalized slice \(U=1+(t^2+t^6)/2\), with \(F,V\) free, is empty. Six pivots leave \(b\) and \(h=[t^2]V\). Rows \((n,i)=(4,2),(5,2),(5,3)\) yield two degree-12 eliminants in \(h\), rational gcd 1, primitive Sylvester determinant **8 modulo 101**. This also tests the intransitive \(V_4\) subfamily obtained by requiring \(F\) palindromic and pairing \(U\) with its reversal. [Slice and full reduction](../checks/astra_w10_x7_nodal_and_quintics_check.py#L109-L176)

For a double transposition, the positive eigenvalue at a source fixed point would map the seventh-power plane series to the isolated fixed point of the permutation on \(\sum X_i=0\). In an invariant affine chart both local coordinates are odd, so its Wronskian vanishes. All original coordinates there are units. Hence the negative lift is necessary. For the normal \(V_4\) choose generators \(t\mapsto-t,1/t\) and write \({\rm rev}F=t^6F(1/t)\). The quartet is \(F,-F(-t),-{\rm rev}F,{\rm rev}F(-t)\). If the branches at \(0,\infty\) have the same image, normalization gives \(F_0=1,\ F_6=\epsilon=\pm1\) by applying the gluing condition to both \(F\) and its reversal. Write the five intervening coefficients \(a,b,c,d,e\). The odd part of \(F^7-({\rm rev}F)^7\) must vanish. Its linear coefficient is \(7(a-e)\), and then its cubic coefficient is \(42a(b-\epsilon d)\). Immersion gives \(a\ne0\), so \({\rm rev}F=\epsilon F(\epsilon t)\) and the coordinate span has dimension at most two. [Two-jet certificate](../checks/astra_w10_x7_nodal_and_quintics_check.py#L179-L193)

**The nodal matrix.** For a monomial quartet with exponents \(a_i\), put \(s_i=\sum_{j\ne i}a_j\). The coefficient of \(t^{\sum a_j-3}\) in \(R_i\) is
\[
-7a_i\left((a_i-1)(a_i-2)-5s_i(a_i-1)+15s_i(s_i-1)-28\sum_{j\ne i}a_j(a_j-1)\right).
\]
Multilinear extension gives the \(57\times7\) matrix with row order \(i=1,2,3\), then degrees \(0,\ldots,18\). For a common image at \(0,\infty\), all \(c_{i,0}=\mu c_{i,6}\) with \(\mu\ne0\) arbitrary. The fourth-section basis \(t,t^2,\ldots,t^5,t^6+\mu\) gives the exact \(57\times6\) reduction. Other identifications add ordinary evaluation rows with their own gluing scalar. Moving a second pair to \(1,-1\) fixes a cross-ratio and is a specialization. [Matrix construction](../checks/astra_w10_x7_nodal_and_quintics_check.py#L29-L57)

Set \(P=1+t^6,\ H=t^5+t^3-2t,\ D=t^2+t^3-t\). In each row of the table the first two consecutive maximal minors (row windows starting at 0 and 1, zero-based) have rational gcd 1 in \(k\). Their primitive integer Sylvester determinant modulo 101 is displayed. This excludes **every** \(k\in\overline{\mathbf Q}\) in the indicated affine family, even before testing the fourth section for admissibility.

| Gluing on the fourth section | First three sections | Columns | Residue |
|---|---|---:|---:|
| \(0\sim\infty,\ \mu=1\) | \(P,P+t^5+t^2-2t,P+k(t^2+t^3+2t)\) | 6 | 78 |
| Also \(1\sim-1\), equal values | \(P,P+H,P+kD\) | 5 | 37 |
| One triple \(0,\infty,1\), \(f(1)=2f(\infty)\) | \(P,P+H,P+k(t^2-t)\) | 5 | 91 |
| Four distinct node pairs | \(A,B,C+kh_3\) below | 4 | 61 |

For the last row use binary quadratics with affine expressions \(q=(t,t^2-1,(t-2)(t-3),(t-4)(t-6))\), and \(h_i=\prod_{j\ne i}q_j\). The first quadratic has its second root at infinity. Put \(A=\sum h_i,\ B=h_0+2h_1-h_2+3h_3,\ C=h_0-h_1+2h_2+h_3\). The four matching rows have rank **three** and kernel \(\langle h_0,h_1,h_2,h_3\rangle\). The first gluing scalar is \(-144\). The system \([h_i]\) is birational because reciprocal coordinates recover the ratios of quadratics spanning \(H^0(\mathcal O(2))\). Its four distinct double fibers force \(p\ge4\), hence exactly four nodes by Castelnuovo. In all four tests the first three sections at \(k=1\) have a squarefree product of degree 18. [Bases, gluing rows and maximal minors](../checks/astra_w10_x7_nodal_and_quintics_check.py#L199-L244)

## OPEN — next elimination and replay

For \(p=1,2,3,4\) the new \(T\)-intervals are respectively \([72,72],[65,69],[58,66],[51,63]\). The next bounded elimination is the 21-polynomial single-transposition ideal in four variables. Saturate by \(q\), the binary product discriminant and a nonzero rank-four minor on each chart. For the remaining double-transposition lift, the odd parts of \(F^7\) and \(G^7\) must be proportional. General involution strata with arithmetic genus at least two, general secants including arbitrary cross-ratios, and asymmetric sextics still require certificates.

The verifier is self-contained. Each stage arms `signal.alarm(15)`. The full commands below exited 0 in **1.638 s** and **1.576 s** of wall time, including the launcher. Both selected SymPy 1.14.0's Python ground type. A third offline run using cached python-flint 0.9.0 selected the FLINT ground type and exited 0 in **1.224 s**. For each requested environment, a `tempfile.TemporaryDirectory()` roundtrip ran the nodal stage, resumed the two missing stages, then resumed all three without recomputation. [Verifier and checkpoint interface](../checks/astra_w10_x7_nodal_and_quintics_check.py#L419-L481)

```sh
uv run --offline --with sympy python3 -B attacks/checks/astra_w10_x7_nodal_and_quintics_check.py --stage all
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/astra_w10_x7_nodal_and_quintics_check.py --stage all
```

Verifier SHA-256 is `e8b946748a3091a5d1f77d6b51dd17aba58df865a62f929f06d9c70f73067a62`.
