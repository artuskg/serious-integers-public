# Arithmetic log volumes on two quartics, Kummer quotients and genus-two pencils

Research base `422b4603e4ecbbc47b9bc4e249ffe864fe786660`. The independent source TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. All costs use additive valuations with \(v(p)=1\). For a volume \(\Omega\), the cost of a rational top log wedge \(D\) is \(w(D/\Omega)\). The uniform infimum of upper bounds is \(\alpha\). An upper cover applies to every rank, with rational multiples of \(w(p)\) compared in the divisible ordered hull. A divisorial lower bound applies to **every** rational log wedge at its valuation. Write \(s\) for the geometric cost and \(\delta_d=\alpha_d-ds\). Scaling a volume by \(c\) subtracts \(v(c)\) from each single-copy cost and leaves the total defect invariant. [Archive definition](../../statements_only/statements_only/LangSilvermanConjecture.lean#L46-L84)

**Main results.** The Kummer has \(\alpha_d=5d/4\) for every power. On the literal all-plus Fermat curve every rational canonical form has zero floor. The only positive ternary pencil locus is \(v_3(b/a)=1\). Every Bolza line has floor \(1/8\). The Bolza Jacobian has exact second and third costs \(51/16,73/16\), and \(d_0=4\). A genus-one torsor has nowhere-vanishing volume and floor \(1/3\). For the named diagonal K3 the exact one-copy cost is \(7/4\), with geometric cost bounded below by \(5/4\). Section 4 also gives a wild quartic with both costs exactly 3. The first Bolza Jacobian cost, the named diagonal K3 floor, and the signed Fermat benchmark still have unresolved endpoints.

## 1. Two complete genus-two pencils

Put \(\eta=dx/(2y)\), write the differential as \((ax+b)\eta\), and divide the coefficients by a scalar of value \(m=\min(v(a),v(b))\). The table gives primitive costs. For the input representative subtract \(m\) from both \(s\) and \(\alpha_1\). Take \(v(0)=+\infty\).

| Curve and primitive coefficients | \(s\) | \(\alpha_1\) | \(c_\infty\) |
|---|---:|---:|---:|
| Ternary, \(b\) a unit | 1 | \(7/6\) | 0 |
| Ternary, \(v(b)=1\) | 0 | \(1/6\) | \(1/6\) |
| Ternary, \(v(b)\ge2\) | 0 | 0 | 0 |
| Bolza, \(a+b\) odd | 1 | \(11/8\) | \(1/8\) |
| Bolza, both coefficients odd | \(1/2\) | \(7/8\) | \(1/8\) |

**Ternary proof.** The outer elliptic generic point has \(x\) a separating residue unit and \(\eta\) of order zero. On the inner elliptic, \(v(x)=5/3\) and \(\eta\) has order \(-1\). These give the displayed slopes by the component rule. In the first row partition the factors according as \(b\) or \(ax\) has smaller value (either in a tie). The product of witnesses for these selected terms costs at least as much as the same witness for the input form, by the valuation inequality. For \(k\) factors of the first kind use the raw cover of cost \(R(k)=\max(k,7/6+(k-1)17/18)\) for \(k\ge1\), with \(R(0)=0\). On the others the \(x\eta\) cover costs at most zero. Since \(R\) increases, this proves the upper \(R(d)\). The independent inner raw divisors have \(w(x)=5/3\) on every factor, so the multiplier is a unit. The stable generic divisor gives the other branch. This proves the exact sequence \(R(d)\).

For the second row the only factors for which the scalar cover can exceed zero have \(w(x)=5/3\) and \(8/3<w(y)<3\). Indeed the scalar estimates for \(x\eta\) and \(3\eta\), selected by the smaller multiplier value, are exactly those for \((x+3)\eta\) away from ties. On a tie the denominator can only improve the cost. At each exceptional factor the multiplier has value one. Retain the point of greatest \(w(y)\), cost at most \(1/6\), and append its abscissa differences of projected cost at most \(w(y_i)/3-1<0\). One sharp inner divisor and independent outer generic points give the reverse inequality. In the last row the separate upper bounds for \(ax\eta,b\eta\) are at most zero and \(7/6-2\). The outer divisor gives equality in every power. Thus the positive locus in projective coordinates is exactly \(v(b/a)=1\). [Charts, covers and divisors](../wave-17/astra_w17_valuegroup_genus2_d0_and_cover_archimedean.md#L173-L207)

**Bolza proof.** Both elliptic tails and the sharp one-copy divisor have \(w(x-1)=1/2\). At each such point the multiplier has value \(j=0\) for opposite coefficient parities and \(j=1/2\) for two odd coefficients. This gives \(s=1-j\), the sharp single-copy lower bound \(11/8-j\), and the lower bound \(d(1-j)+1/8\) from the persistent two-tail divisor. On every tube the raw witness costs decrease by exactly \(j\). Outside, put \(z=x-1,\ t=w(z)\). With two odd coefficients the multiplier has value \(t\) for \(t<1/2\) and at least \(1/2\) for \(t\ge1/2\). The rational scalar cover costs at most \(t/2\) after subtraction for \(t<0\), zero at \(t=0\), and \(t\) for \(0<t<1/2\). For \(t\ge1/2\) subtract at least \(1/2\) from the raw scalar bound. With opposite parities, choose the smaller of the multiplier valuations of \(ax,b\). The published single and mixed covers for \(\eta,x\eta\) give the claimed upper bounds.

For the large-power cover over the unramified field followed by \(i\), the raw outside bound is \(3t/2\) for \(t<1/2\), including negative \(t\), and at most \(3/4\) otherwise. After the odd-odd subtraction it is at most \(1/4\), a saving of at least \(1/4\) below \(s=1/2\). At zero use the unit-derivative cover. The same outside saving and exactly the same tube surcharges therefore apply in both cases. The published two-anchor determinant and one quadratic descent give excess at most \(1/8\) for \(d\ge6\). The lower construction over the field of one good tail has \(w(x-1)=1/2\) on its independent smooth points and its exceptional point, giving equality in every such power. Every rational line on Bolza has positive floor. [Scalar bounds and persistence](../wave-17/astra_w17_valuegroup_genus2_d0_and_cover_archimedean.md#L80-L116) · [Mixed rows and determinant bounds](../wave-17/astra_w17_m0d3_coupled_diagonal_budget_and_bolza_square.md#L145-L200)

## 2. The two dyadic plane Fermat equations

For the curve in the question, \(F^+ : X^4+Y^4+Z^4=0\), put \(\eta=dx/y^3\) on \(Z=1\). **The entire rational canonical plane has floor zero.** In particular the exact common answer for \(x\eta,y\eta,(x+y)\eta,(x+1)\eta\) is zero. For a primitive linear factor \(M=aX+bY+cZ\) the remaining costs are

| Parities | \(s\) | \(\alpha_1\) |
|---|---:|---:|
| One or two coefficients odd | \(-1/2\) | \(-1/6\) |
| Three odd | \(-3/4\) | \(-1/2\) |

**The one-copy cover and lower divisor.** Choose a unit homogeneous coordinate as denominator and another unit as the dependent affine coordinate \(y\), so \(x\) is integral. The plane residue changes by the usual unit sign under permutation, with the linear factor transformed homogeneously. Write \(h=1+x+y,\ q=x^2+x+1,\ t=w(q)\). The polynomial for \(h\) is
\[
 h^4-4(1+x)h^3+6(1+x)^2h^2-4(1+x)^3h+2q^2=0.
\]
The constant follows from \(1+x^4+(1+x)^4=2q^2\). Thus \(w(h)\ge\min(1/2,1/4+t/2)\), with equality for \(t<1/2\) by the unique-maximum-term exclusion for the Newton weights. Take \(Dx=y^3,Dy=-x^3\). In this range \(Dh=y^3-x^3\) has value \(t\), by substituting \(y=h-1-x\) and reducing modulo terms of value greater than \(t\). The derivative of \(q\) is a unit. The better of the two log costs is at most \(\min(t/2-1/4,-t)\le-1/6\). At \(t\ge1/2\) use \(q\) directly. An integral linear multiplier only lowers this cost. For \(h\eta\), subtracting \(w(h)\) gives at most \(-1/2\) in both ranges. For a general odd-odd-odd primitive linear form, write it as \(h+2M'\) in the chosen affine coordinates and select the smaller multiplier value. The \(2M'\) term alone has cost at most \(-7/6\).

Over unramified cube-root constants let \(x-\zeta\) be Gauss of weight \(1/6\), with \(\zeta^2+\zeta+1=0\). The initial fourth power of \(h\) is a unit constant times \(P\,\operatorname{in}(x-\zeta)^2\), \(P=\operatorname{in}(2)\). Its odd order at \(P=0\) makes the fourth-power equation irreducible over the rational graded field in characteristic two. Thus \(1,h,h^2,h^3\) are orthogonal, \(w(h)=1/3\), and the two generator gains for \(x-\zeta,h\) are both \(-1/6\). Gauss, the product rule and the quotient rule give this lower bound for every raw log. Among primitive coefficient triples precisely the all-odd ones vanish at the residual projective point \([\bar\zeta:\bar\zeta^2:1]\), and for these \(M=h+2M'\) has value \(1/3\). This proves both sharp one-copy costs by restriction of a divisor.

**Geometric components.** Unit rescaling of a homogeneous coordinate over \(\mathbb Q_2(\zeta_8)\) identifies the geometric curve with the signed quartic studied at the pin. It preserves the valuations of the homogeneous coordinates and the raw generators on charts with unit dependent coordinate. The three elliptic components, one for each small coordinate, exhaust the genus. A small coordinate has order \(1/4\), and the raw plane generator on a unit chart has order \(1/2\). On each component choose the small coordinate as \(x\). Then \(q\) is a unit, so the exact polynomial above gives \(w(h)=1/4\). A primitive factor with one or two odd coefficients is a unit on two elliptic components. An all-odd factor has order \(1/4\) on all three. On the compact-type tree a least order is attained on an elliptic component by the zero-residue argument. These orders give the stated slopes and their divisorial lower bounds on every power. [Geometric charts and genus exhaustion](../wave-17/astra_w17_residual_floor_and_jacobian_stabilization.md#L185-L205)

**Coordinate and two-coordinate forms.** For the transposition quotient set \(U=x+y, V=2(xy-U^2)\). Then \(V^2=2(U^4-1)\), and \(2dU/V=(x-y)\eta\). The point \((1,0)\) makes this smooth genus-one completion elliptic. Its invariant form has stable cost \(-1/2\). Indeed after scaling the ordinate by \(\sqrt 2\), a further unit rescaling of coordinates gives the geometric quartic elliptic model with differential of stable cost zero at the pin. The factor \(\sqrt 2\) in the form subtracts \(1/2\). Pullback of the six-point elliptic cover settles \((x-y)\eta\) from six copies. A sign change and permutations handle each two-coordinate sum. [Elliptic quartic generator](../wave-17/astra_w17_residual_floor_and_jacobian_stabilization.md#L185-L199) · [Six-point theorem](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L87-L125)

For the coordinate \(Z\), i.e. \(\eta\), write \(e=w(x-y)\). Each point with \(e\le0\) can join the elliptic block, with extra cost at most \(e\). For \(e>0\), both coordinates have negative value, since otherwise their equal residues contradict the quartic equation. In \(z=1/y,\ t=x/y\), we have \(z^4=-(1+t^4)\), \(w(t-1)=w(z)+e\). The binomial expansion at 1 forces \(w(z)=1/4\), by comparing the constant 2 and the fourth power when this equality fails. In this chart \(\eta=z\,dz/t^3\) up to sign, so \(z\) alone costs \(-1/2\). Over the degree-four field of \(c^4=-2\), expansion of \(z^4+2=1-t^4\) gives
\[
 w(z^4+2)\ge\min(1+4e,3/2),\qquad
 w(z-c)\ge 1/4+\min(e,1/8).
\]
For the latter assertion if \(w(z-c)<3/8\), its fourth power leads uniquely in \(z^4-c^4\). The log of \(z-c\) saves at least \(\min(e,1/8)\) over the scalar witness. Pooled coefficient elimination loses this saving on at most three factors, where the scalar witness is available. With at least six nonpositive \(e\)'s use their elliptic block. Otherwise let \(k\) be the number needed to reach six. If the \(k\)-th smallest positive \(e\) is at most \(1/8\), use the first \(k\) to fill that block. At \(d\ge23\) at least \(d-9\ge k\) further factors repay the cost. In the other case leave the positive points in the pooled block, and use scalar covers on the at most five nonpositive points. After omitting the at most \(k-1\) small positive points and three anchors there are at least \(d-8\) savings of \(1/8\) (the number of nonpositive points plus \(k\) is six). These pay the at most \(5/3\) scalar excess. Permutation proves ground-field vanishing for all three coordinate factors. [Coefficient elimination](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L134-L151)

**The all-odd line and perturbations.** The 3-cycle in \(X,Y,Z\) preserves \(h\eta\), by the projective residue formula. Its only geometric fixed points on the curve are \([1:\zeta:\zeta^2]\) and its conjugate. Riemann–Hurwitz gives quotient genus one. Over the unramified quadratic field the quotient has a point, hence is elliptic, and the form descends. At any prolongation a prime-to-residue-characteristic Galois extension is tame after henselization. The unramified part preserves the integral log span by étaleness. In the totally tamely ramified part an element of a prescribed value has a prime-to-\(p\) power of that value in the lower group. In the henselian tame presentation root adjunctions of monomials give \(d\log u=(1/e)d\log(u^e)\), and unramified unit adjunctions are étale. Equivalently here the tame cyclic cubic, after roots of unity, has a Kummer presentation. In the nonsplit unramified case apply étaleness, and in a totally ramified case choose a Kummer generator of new value, whose three power-basis terms have distinct value cosets. Log differentiation of their sums gives integral coefficients. Consequently the curve and elliptic quotient costs agree in each power, also over geometric constants. The elliptic theorem gives equality to \(-3d/4\) from six copies. Finally, if \(\omega_0\) reaches \(ds_0\) from \(N\) onward and \(\alpha_1(\theta)<s_0\), the sum \(\omega_0+\theta\) has upper bound \(ds_0\) for all sufficiently large \(d\). Partition by the smaller coefficient value at each point. For \(k\) points assigned to \(\omega_0\) the total upper bound is \(\alpha_k(\omega_0)+(d-k)\alpha_1(\theta)\). For \(k<N\) the fixed excess is absorbed for large \(d\). Every primitive form is one of the seven parity representatives just treated plus twice an integral linear factor, whose scalar cost is at most \(-7/6\). This proves the entire-plane assertion.

**The signed benchmark.** The prior reports use \(F^-:X^4+Y^4=Z^4\). This curve has a rational point, whereas \(F^+\) has none because primitive fourth powers are 0 or 1 modulo 16, and one to three odd coordinates cannot sum to zero. The earlier positive floors apply to \(F^-\). For those coordinate multiples the strongest pinned interval is already \((0,7/16]\), with a finite plateau \(\max_b(\alpha_{J_b}+1/2)\). The all-plus values do not evaluate those two signed one-copy problems. [Signed plateau and residual fields](../wave-17/astra_w17_bmy_slope1_parshin_and_abelian_d0.md#L137-L150)

## 3. Exact Kummer K3 in every power

For \(S=\mathrm{Km}(E_1^2)\) and the specified \(dx_1\wedge dx_2/(4w)\),
\[
            s=\alpha_1=5/4,\quad \alpha_d=5d/4\ (d\ge1),\quad c_\infty=0,\quad d_0=1 .
\]
In particular the stable cost differs from the stable cost 1 of its abelian double cover. The wild geometric quotient changes the calculation even over algebraic constants.

**Ground functions.** On the ordered abelian double cover put \(z_i=x_i-1,\ u_i=y_i/z_i\), so \(u_i^2=h(z_i)=3+z_i+2/z_i\). Write \(x=z_1,y=z_2,B=u_2/u_1\) in this section only. All of \(x,y,B\) are rational on the Kummer. They satisfy
\[
 B^2=h(y)/h(x),\qquad \Omega=\frac{d\log x\wedge d\log y}{4 B h(x)} .
\]
Inversion \(z\mapsto2/z\) leaves \(h\) fixed and changes the sign of \(d\log z\). We can therefore choose \(w(x),w(y)\le1/2\). If one has value zero and \(h\) has positive value, the original elliptic abscissa \(z+1\) has positive value. Translation by the rational point \((0,0)\) changes that abscissa to \(-1/(z+1)\), giving a new \(z\) of negative value. This translation commutes with simultaneous negation and preserves the volume. Thus in our charts \(w(h(z))=\min(0,w(z))\).

For \(c=0,1,-1\), differentiation gives
\[
 (d\log x\wedge d\log(B-c))/\Omega=2(y-2/y)/(B-c).
\]
Interchanging the factors is also allowed. If one value, say \(w(y)\), is nonpositive, use \(c=0\). The cost is \(1+(w(y)+w(h(x)))/2\le1\). Otherwise both \(h\)'s are units. Choose a sign \(c\) maximizing \(w(B-c)\). The product of the two differences is
\[
 B^2-1=(y-x)(1-2/(xy))/h(x).
\]
If the smaller of \(w(x),w(y)\) is \(a<1/2\), this product has value at least \(a\). Put the variable of value \(a\) in the numerator of the previous determinant. Its cost is at most \(1+a/2\le5/4\).

It remains to cover \(w(x)=w(y)=1/2\). Set \(k=y/x,\ j=2/(xy)\), and write
\[
 t=w(k-1),\quad u=w(j-1),\quad T=w(k+1),\quad U=w(j+1).
\]
These are nonnegative. The chosen denominator has value at least \(1/4+(t+u)/2\). Use \(d\log(k-e)\), choosing \(e=\pm1\) to maximize its denominator, and \(d\log(B-c)\). Up to sign the quotient by \(\Omega\) is
\[
 \frac{2y}{h(x)(B-c)}\frac{k-1}{k-e}
        \left(3(1+j)+(4/y)(1+k)\right).
\]
Replacing \(y\) by \(2/y\) interchanges \(k,j\) and changes only the harmless volume sign. If \(U\le T\), the bracket has value exactly \(U\) since \(w(4/y)=3/2\). The contribution from the bracket and the ratio together is \(U+t-\max(t,T)\). For \(T\le U\) the exchanged bound is \(T+u-\max(u,U)\). If \(\min(T,U)\le1\), the selected quantity is at most \((t+u)/2\) because below one the valuations of the plus and minus versions coincide, and if either minus valuation is below one its plus valuation is the same. If both plus valuations exceed one then \(t=u=1\), and subtracting the larger plus valuation gives at most one. Thus in all cases the cost is at most \(1+1/2+(t+u)/2-[1/4+(t+u)/2]=5/4\). These finite rational comparisons hold in any ordered value group.

**Divisorial lower witness.** Take constants \(\rho^4=2\), set \(x=\rho^2 X,\ y=\rho^2Y,\ B=1+\rho Z\) and \(H(X)=X+1/X\). The integral equation on the unit torus is
\[
 Z^2+(2/\rho)Z=\frac{H(Y)-H(X)}{3+\rho^2 H(X)}.
\]
Its special equation \(Z^2=H(Y)+H(X)\) is geometrically integral by the simple pole in \(Y\). Its derivative in \(Y\) is generically nonzero. At the generic vertical DVR the special coordinates \(X,Z\) are separating, the constant uniformizer is \(\rho\), and the logs of these units generate the relative determinant there. The preceding first determinant with \(c=1\) has value \(1+1/2-1/4=5/4\). Every log of every rational function is integral in the smooth coordinates because its constant uniformizer power differentiates to zero. Independent products of this geometrically integral component give the bound \(5d/4\), including after any finite enlargement of constants and on restriction to the ground field. Together with separate copies of the all-rank cover this proves every equality.

For \(S_0=\mathrm{Km}(E_0^2)\), \(E_0:y^2=x^3-2x\), the change of abscissas by \(\sqrt2\) and of the product ordinate by \((\sqrt2)^3\) identifies the two Kummers over \(\mathbb Q_2(\sqrt2)\). Its volume changes by \(1/\sqrt2\), hence \(s_0=7/4\), with equality on all powers over that quadratic field. Over the ground field \(\alpha_1(S_0)\ge11/6>7/4\) by pulling back to the ordered abelian square, whose sharp divisor is known. Quadratic constant descent loses at most one in the entire top wedge, uniformly in \(d\). This gives \(0\le c_\infty(S_0)\le1\). [Ordered square divisor](../wave-17/astra_w17_dimd_subadditivity_and_rlog_model.md#L65-L88) · [Quadratic descent](../wave-17/astra_w17_residual_floor_and_jacobian_stabilization.md#L37-L55)

## 4. A wild smooth quartic with an exact answer

We use the explicitly permitted alternative quartic for the second K3 experiment. Let
\[
 F(a,b,c,d)=a^3b+b^3c+c^3d+d^3a+abcd,\qquad
 \tau(a,b,c,d)=(c,d,a,b),\qquad \rho^2=2 .
\]
Take the quartic \(X\) over \(\mathbb Q_2\) with polynomial
\[
        F(A+\rho C,B+\rho D,A-\rho C,B-\rho D).
\]
Conjugation of \(\rho\) permutes the two pairs, so every coefficient is rational. With the projective residue volume for **this polynomial exactly as written**, \(s=\alpha_1=3\), \(\alpha_d=3d\), \(c_\infty=0\), \(d_0=1\). Multiplying the residue volume by 8 gives both single-copy costs zero. The variable change has determinant 8, and the original residue is a good generator on \(Y:F=0\). Smoothness of its projective special fibre follows from the four unit Jacobian ideals in the verifier. The projective generic fibre is consequently a smooth K3. The twist is genuinely wild. In characteristic zero the involution has eight isolated fixed points. Each two-dimensional eigenspace gives a projective line, and on the plus and minus lines the restrictions have four distinct roots over algebraic closure (the verifier checks both binary quartics). The same count also follows from the symplectic involution theorem. The Lefschetz fixed-point formula gives trace 6 on second cohomology, of dimension 22. Proper smooth base change on \(Y\) therefore gives nontrivial quadratic wild inertia on \(X\).

**Uniform cover.** Use the generator with cost zero after adjoining \(\rho\). In a split henselian prolongation there is no loss. In an invariant prolongation quadratic top-wedge descent costs at most \(w((f-\sigma f)/f)\) for any chosen comparison \(f\). For recall, among the comparison and all the wedge entries select \(u\) of least relative conjugate difference. Writing an entry \(h=a+bu\) in the fixed basis shows \(bu/h,a/h\) integral. Hence at most one row \(d\log u\) needs descending. The identity \((\sigma u-u)du=dN(u)-u\,d\operatorname{Tr}(u)\) pays the stated loss. Étale descent of log differentials handles the henselization. [Quadratic lemma](../wave-17/astra_w17_residual_floor_and_jacobian_stabilization.md#L37-L55)

Away from the special fixed locus an integral function on an invariant affine has distinct residues from its conjugate and costs zero for this test. Invariant affines exist by taking a product of conjugate ample sections nonvanishing on the orbit, after an unramified enlargement if needed. On the special fixed line \([a:b:a:b]\), the quartic cuts out \(a^2b^2\). At \([1:0:1:0]\) work in \(a=1\), and put \(r=c-1,v=b,H=d-bc\). The independent good parameters are \(r,v\) because the differential of the defining equation in these coordinates has unit \(H\)-coefficient. The involution gives \(c\mapsto1/c,\ v\mapsto d/c\). The comparison functions \(\rho,c,v+1\) allow a descent loss of at most
\[
             B=\min(1,w(1-c^2),w(H)).
\]
Here \(w(r)\ge B/2\), by \(1-c^2=-r(r+2)\). Modulo \((2,H,r^2)\) the equation is \(v^2 c^2=0\), with \(c\) a unit. Consequently \(w(v)\ge B/2\) as well. The two relative rows \(d\log r,d\log v\) save at least \(B\), paying the entire descent. Cyclic permutation gives the same residue calculation at \([0:1:0:1]\). The proof only uses the displayed reduction there. The generic point of the good component and its independent products supply the matching lower divisors.

**A geometrically non-Kummer choice.** The preceding numerical answer for the displayed rational polynomial does not require a Picard-rank claim about it. If geometric non-Kummer status is required, the same experiment admits the following fully specified member over \(\mathbb Q_2\). Use the 19 orbit sums (one copy for a singleton) of degree-four monomials under \(\tau\), in lexicographic order. Add to \(F\) twice their linear combination with coefficients \(t_1,\ldots,t_{19}\in\mathbb Z_2\). Define this tuple by successive binary digits. Enumerate the nonzero integer polynomials in 19 variables by increasing degree plus sum of absolute coefficients, breaking ties lexicographically in graded monomial order. Starting with the whole residue cube, at each step take the least precision strictly above the preceding precision, then the lexicographically first lift of the current tuple modulo that power of two, on which the next polynomial is nonzero modulo that power. A nonzero polynomial cannot vanish on a product of 2-adic open balls. The construction is effective and the resulting coefficients are algebraically independent. All mod-2 identities, including the cyclically permuted ones, and the all-rank proof therefore apply verbatim. Generic smoothness and the eight distinct characteristic-zero fixed points persist since these are open conditions satisfied by the rational member.

Indeed the invariant quartics have projective parameter dimension 18. In characteristic zero the eigenspaces have dimensions 2 and 2, so the normalizer of the involution in the projective linear group has dimension 7. The projective automorphism group preserving a smooth quartic polarization is finite in characteristic zero. Thus the generic member, even on forgetting the chosen involution, has polarized moduli dimension 11. Kummer K3s of abelian surfaces, with any fixed type of abelian polarization, vary in dimension at most 3. The choices of K3 polarization are discrete, and these are countably many algebraic families over the algebraic numbers (use the relative Picard schemes on level covers). None contains the generic point of this 11-dimensional family. Algebraic independence realizes that generic point over the specified local field. This gives a wild, geometrically non-Kummer example with the exact same costs.

**The originally named diagonal surface.** For \(X_4:a^4+b^4+c^4+d^4=0\) itself we have \(1\le s\le\alpha_1\le2\). To see the lower bound take two copies of \(x^4+y^4=u^4+v^4=1\), with independent points, and \(\xi^4=-1\). The dominant generically finite map \([x:y:\xi u:\xi v]\) pulls the specified form back to \(\xi^{-2}(dx/y^3)\wedge(du/v^3)/4\). Geometric minimum components of the two curves give total cost \(2-1=1\) on this product. Restriction across the finite extension bounds every downstairs log determinant below there. The calculation persists after further constant extensions. For the upper bound put a unit coordinate in the denominator and another in the dependent position. The two remaining affine coordinates are integral, and their logs have cost at most \(v(4)=2\). The rational quartic twist above has a separate equation and supplies no equality for the diagonal surface.

### The diagonal surface has exact ground cost 7/4

The elementary bound can be sharpened to \(\alpha_1(X_4)=7/4\). Put \(h=\sum a_i\) in homogeneous coordinates. On a unit affine chart the quartic implies \(w(h)\ge1/4\) by the multinomial expansion. Pick a chart denominator \(a_i\) of minimum value, normalized to zero, and write \(H=h/a_i\). The coefficient of \(d\log(a_j/a_i-c)\wedge d\log H\) relative to the standard volume, up to sign, is
\[
       \frac{4((a_k/a_i)^3-(a_l/a_i)^3)}{(a_j/a_i-c)H},
       \qquad\{i,j,k,l\}=\{0,1,2,3\}.
\]
When the residues of the four cubes are not equal, select a pair \(k,l\) with unit difference leaving a unit \(a_i\) outside the pair. This is possible with four units, with three units, or with two units by pairing a unit with a nonunit. A single unit is excluded by the equation. Take \(c=0\). When all cubes agree in residue all coordinates are units. Work unramifiedly with the three cube roots of unity. For each pair the unique root \(c\) matching the residue ratio satisfies \(w(a_j/a_i-c)=w(a_j^3-a_i^3)\), since 3 is a unit. Choose the pair \(i,j\) maximizing this distance. Its denominator pays the numerator distance of the complementary pair. Both cases prove \(7/4\) in arbitrary rank.

For a matching divisor take the two independent unit Gauss coordinates \(x,y\) on the affine chart, put \(P=1+x+y,q=x^2+y^2+xy+x+y+1,g=xyP\), and write the dependent coordinate as \(h-P\). The quartic becomes
\[
 h^4-4Ph^3+6P^2h^2-4P^3h+2q^2+4g=0 .
\]
The constant has value one, and the four powers \(1,h,h^2,h^3\) have distinct value cosets. In particular every log lies in the integral span of \(dx,dy,d\log h\), by Gauss and the orthogonal power basis. All two-row determinants in this span cost at least \(2-1/4\). Two copies of the one fractional row cannot occur. A minor with a unit cube difference attains the bound.

There is also a stronger geometric lower bound \(s(X_4)\ge5/4\). Take \(\rho^4=2,\ k^2=6\), set \(T=h/\rho\) and \(V=(h^2-kPh-\rho^2q)/2\). At the two-variable unit Gauss component the quartic gives integral \(T,V\), with residues
\[
              \bar T^2=\bar q,\qquad \bar V^2=\bar g+\bar q^2 .
\]
Indeed square the numerator defining \(V\) and use the quartic. All terms have value at least two. The reduced Jacobian of \(q,g\) in \(x,y\) is \((x+1)(y+1)(x+y)\ne0\). Thus the two residue adjunctions exhaust degree four and give the inverse Frobenius field of the rational special plane. The normalized integral presentation by these two monic quadratic steps is smooth at the generic point because the reduction of the two defining equations has independent \(x,y\) minors. Explicitly use \(T^2-q=(k/\rho)PT+(2/\rho^2)V\) and the equation from the square for \(V\), reducing \(T^2\) with the first equation. Its reduction is the displayed second equation. Hence \(T,V\) give separating coordinates. Now
\[
 dT\wedge dV=-\frac{1}{2\rho}\big(kh\,dh\wedge dP+\rho^2 dh\wedge dq\big).
\]
The coefficient of \(dh\wedge dq\) in \(dx\wedge dy\) is a unit, its reduction being the same nonzero product divided by \(\bar P^3\). The other term has strictly larger value. Relative to \(\Omega_4\) the determinant has value \(2-1-1/4+1/2=5/4\). Smoothness and independent generic products give this lower bound after every constant enlargement. In summary, the actual diagonal quartic has \(5/4\le s\le7/4\) and exact \(\alpha_1=7/4\). Its geometric optimum and residual floor are open in this calculation.

## 5. A polynomial bound for potentially good abelian varieties

Let \(e\) be the order of the good-reduction inertia image, i.e. the minimal ramification index after an unramified enlargement, \(e_K=v_K(p)\) in integral ground units, and \(N_p=4,3,1\) for \(p=2,3,\ge5\), respectively. For every potentially good abelian variety, in every dimension,
\[
 d_0\ \le\ N_p e(e-1)\max(1,e_Kv_p(e))\qquad (p\mid e).
\]
If \(p\nmid e\) then \(d_0=1\) by tame log descent. In a good extension of degree \(q=e_{L/K}f_{L/K}\), the minimal \(e\) divides \(e_{L/K}\), and the latter can replace \(e\) on the right. Unramified degree does not enter. The bound is quadratic up to \(v_p(e)\), has no further factor involving \(g\), and improves the previous exponent \(2g+3\). Absolute ramification still enters for the wild case. [Previous bound and normalization](../wave-17/astra_w17_bmy_slope1_parshin_and_abelian_d0.md#L110-L120)

**One parameter of small nilpotence order.** Over an unramified enlargement use a minimal totally ramified Galois good field of degree \(e\). Its inertia group acts faithfully on the special abelian variety by group automorphisms. For each nonidentity \(\sigma\) quotient by the connected reduced fixed abelian subvariety. On the quotient of dimension \(h>0\), \(1-\bar\sigma\) is an isogeny because a finite-order operator on the rational Tate module is semisimple, and the discarded Tate subspace is exactly the invariant subspace. The degree is at most \(4^h\), since its \(2h\) complex eigenvalue factors have absolute values at most two. At a fixed point the local coordinate algebra \(R\) of the kernel has length at most \(4^h\). Translate to the identity after residue enlargement.

Here are details of the small exponent. Work over perfect algebraically closed residue constants, descending the finite choices unramifiedly. For the local algebra of a finite connected group scheme, of embedding dimension \(t\), translation makes \(\Omega^1_{R/k}\) free of rank \(t\). In a minimal power-series presentation the differentials of the generators form a basis. The defining ideal is therefore stable under every ordinary partial derivative. In the power series ring decompose by the exponent vectors modulo \(p\), using the commuting projections for \(x_i\partial_i\). Applying the corresponding iterated derivatives to each component extracts its \(p\)-th-power coefficient up to invertible factorials. Thus the ideal is generated by its part in the ring of \(p\)-th powers, and \(\dim_k R=p^t\dim_k R^p\). The Frobenius images are again local Hopf algebras and this identity iterates. If the cotangent rank of \(R^{p^j}\) is less than \(h\), a nonzero ambient tangent-linear combination of the parameters has \(p^j\)-th power in the square of that image's maximal ideal. Subtract a term in the square of the original maximal ideal to make this power zero, using perfection to take coefficient roots. This gives a smooth ambient parameter \(z\) with \(z^{p^j}=0\) in the kernel. If already \(t<h\) use exponent one. Length \(\le4^h\) rules out ranks equal to \(h\) through indices \(0,1,2\) at 2, through \(0,1\) at 3, and at index 0 for \(p\ge5\). This proves the exponent bound \(N_p\). The smooth quotient pulls a suitable parameter back to the original abelian variety, with its power in the original fixed ideal. Local functions suffice since the kernel algebra is Artinian.

As in the pinned good-model argument, on an invariant integral affine pick algebra generators \(f_j\). Let \(H\) be the decomposition group of a prolonged product valuation over the henselization of the ground product field. If it is trivial the descent is free. Put \(\epsilon=w(\pi_L)\), and for each point define
\[
 b_i=\min(\epsilon,\max_{1\ne\sigma\in H}\min_j w(f_j(P_i)-(\sigma f_j)(P_i))),\qquad b=\min_i b_i .
\]
At a centre with \(b_i>0\), the parameter just constructed has \(w(z)\ge b_i/N_p\) since its power lies in the difference ideal modulo \(\pi_L\). Smooth local coordinates including it give a relative log volume of cost \(\le s-b_i/N_p\). When \(b_i=0\) ordinary good coordinates suffice. Finite invariant affine covers and unramified residue enlargements are as in the pinned proof. [Local coordinates and separation](../wave-17/astra_w17_residual_floor_and_jacobian_stabilization.md#L104-L127)

**Eliminate tensor rows on the whole function field.** Let \(E/F\) denote the constant extension over the henselian ground product field, of degree \(m=|H|\). For any finite list of logarithms in \(E\), the whole list is in the integral span of ground logarithms and at most \(m-1\) additional logarithms. To prove it choose an \(F\)-basis with 1 last. At the first position ignore entries with zero coefficient, divide every other entry by its first coefficient, and retain a normalized entry \(h_*\) of greatest value. For each other normalized \(h\),
\[
  d\log h=((h-h_*)/h)d\log(h-h_*)+(h_*/h)d\log h_* .
\]
Both multipliers are integral. Omit zero terms. The stripped coefficient contributes a ground logarithm. All differences and the entries initially ignored lack the first coefficient. Iterate to the last basis direction, which is ground. Alternation now puts at most \(m-1\) exceptional rows in the full top determinant, regardless of its dimension. This argument allows the retained functions to depend on all the points.

When \(b<\epsilon\) use a point attaining \(b\), and an integral ground-linear combination \(u\) of its generators with all \(w(u-\sigma u)\le b\). Avoiding finitely many proper linear subspaces of residue coefficients gives it. Form the orbit polynomial \(P(T)\), and for each selected nonzero \(z\) use \(R_z(T)=\sum_\sigma\sigma z\prod_{\tau\ne\sigma}(T-\tau u)\). At the invariant prolongation coefficients of \(P\) are integral and those of \(R_z\) have value at least \(w(z)\). Let \(a=P'(u)\), let \(M\) be the extended integral ground log span. Differentiating \(P(u)=0\) and \(R_z(u)=za\) gives \(a\,du\in M\) and \(a\,d\log z\in M+\mathcal O\,du\). A wedge with \(j\ge1\) exceptional rows therefore loses at most \((j+1)w(a)\). After multiplying those rows by \(a\) only one \(du\) can survive. Thus the total descent loss is at most \(m(m-1)b\), compared with savings \(\sum b_i/N_p\ge db/N_p\).

For \(b=\epsilon\) use \(u=S\pi_L\) with an independent Gauss variable \(S\) of weight \(-\epsilon\) and formal differential zero. This gives \(du=0\). The valuation of the orbit derivative is at most
\[
 \sum_{1\ne\sigma\in G}\{w(\sigma\pi_L-\pi_L)-\epsilon\}
 \le e v_K(e)\epsilon .
\]
Indeed the ordinary different of a degree-\(e\) Eisenstein generator has order at most \(e-1+ev_K(e)\) because the nonzero derivative monomials have distinct orders modulo \(e\). All summands of the displayed sum are nonnegative. Now only the \(m-1\) exceptional rows pay \(w(a)\), and every factor saved \(\epsilon/N_p\). Coefficientwise log differentiation of Gauss polynomials removes the formal variable, since each term divided by its polynomial is integral. Henselization descends by étaleness, and wedge expansion selects an actual ground determinant. These estimates prove the bound in arbitrary rank. The product good divisor gives the matching lower \(ds\). For tame inertia henselian tame log base change gives equality on each power directly. One may also use the same constant calculation with zero log different. [Interpolation and removal of Gauss variables](../wave-17/astra_w17_nonabelian_parshin_bmy_and_all_abelian_stabilization.md#L155-L175)

## 6. A geometric obstruction and an exact criterion for torsors

Suppose a smooth projective \(X\) with a nonzero top volume has an all-rank cover of geometric cost \(s\) over a finite extension of degree \(q\) and independent minimum divisors giving \(ds\). Pooled descent makes \(\delta_d\) decreasing for \(d\ge n=\max(1,q-1)\). Every finite extension \(M/K\) over which a reduced generically smooth geometrically integral component carries a constant-normalized generator of value \(s\) gives the bounds
\[
         \sup_{M\ {\rm as\ above}}(\alpha_M(X)-s)\ \le c_\infty
              \ \le \alpha_K(X^n)-ns .
\]
Indeed append independent points of the neutral component over \(M\). Separating residue coordinates followed by an étale chart give the old row block and new integral rows in all full determinants. Equivalently the relative coordinate Gauss extension of the old valuation preserves its old log span in the old directions by the coefficientwise Gauss rule, and the étale extension adds no loss. This works in every dimension. If a neutral component already exists unramifiedly over \(K\), the reverse monotonicity holds for every \(d\). The right bound is then equality. Thus a finite necessary and sufficient test in this case is \(\alpha_K(X^n)=ns\). It applies to the ternary balanced line and to the earlier neutral-component examples. The two examples \(C_i,C_1\) have the same geometric component orders but floors \(1/18,0\). Their different wild descent fields enter the inequalities. Bolza uses a partial good-tail field for its matching lower bound. [Pooled descent](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L134-L151) · [Neutral propagation and examples](../wave-17/astra_w17_residual_floor_and_jacobian_stabilization.md#L146-L185)

**Trivial canonical divisor is insufficient.** There is a genus-one torsor with a nowhere-vanishing volume and exact floor \(1/3\). More generally if \(T\) is a torsor under a good abelian variety \(E/K\), its compatible invariant volume has, in good units, \(s=0\) and \(\alpha_K(T^d)=\alpha_K(T)\) for every \(d\). In fact the rational isomorphism \((t_1,\dots,t_d)\mapsto(t_1,t_2-t_1,\dots,t_d-t_1)\) identifies this volume with that on \(T\times E^{d-1}\). Independent good generic points give the reverse of the separate-witness upper bound. A finite splitting field gives \(s=0\). In particular the single-copy good-generator test is necessary and sufficient in this class.

For a numerical example take \(\pi^3=-2\), \(K=\mathbb Q_2(\pi)\), \(L=K(\sqrt\pi)\), and the good supersingular elliptic \(E:Y^2+Y=X^3\). The rational two-torsion point \(P=(\pi/2,-1/2)\) has formal parameter \(-X/Y=\pi\). Twist by the quadratic cocycle given by translation by \(P\). The invariant good differential descends to the volume on \(T\). The quotient \(E'=E/\langle P\rangle\) has good reduction by taking the quotient of the abelian scheme by the finite flat schematic closure. The isogeny \(E\to E'\) pulls a good generator back to a multiple of valuation \(1/3\). Indeed its formal parameter series is a unit times \(t(t-\pi)\) by Weierstrass preparation (special kernel connected of length two, and these are both generic roots). The isogeny also descends to \(T\to E'\). Pullback of good log witnesses gives the all-rank upper bound \(1/3\) for the descended volume.

For the lower bound take the generic good divisor on \(E_L\). Its restriction to \(K(E)\) has value group \(\frac13\mathbb Z\). On the residue field of \(E\), the first-order difference \((t_P^*f-f)/\pi\) for an integral local function induces the nonzero translation-invariant tangent derivation applied to \(\bar f\). This follows by expanding the group action at the identity section modulo \(\pi^2\). The first coefficient of the formal parameter of \(P\) is 1. If \(f\in K(E)^\times\) is a \(+1\) or \(-1\) eigenfunction of translation, scale to a unit by a \(K\)-constant. Its first difference has zero reduction since \(v(2)>v(\pi)\). Its residue lies in the kernel of a nonzero derivation on a one-variable separably generated field over a perfect field, namely the square subfield. Thus its log differential vanishes modulo \(\pi\), giving cost at least \(1/3\) in the good frame. Every function on the torsor writes \(f_++\sqrt\pi\,f_-\) with such eigenfunctions. The two terms have distinct value cosets, so their individual log bounds pass to their sum with integral multipliers. This proves the matching divisorial bound, including persistence on every power. The obstruction is wild translation on the retained torsor factor. Both computed K3 examples have zero floor. This torsor rules out Mechanism A as a general theorem, even with smooth projective geometric fibres and \(\operatorname{div}\omega=0\).

## 7. Bolza Jacobian over the original dyadic field

Use the invariant volume whose ordered Abel pullback is \((x_2-x_1)\eta_1\wedge\eta_2\). The stable determinant cost is \(3/2\). We obtain
\[
 \boxed{\quad 7/4\le\alpha_1\le15/8,\quad
 \alpha_2=51/16,\quad \alpha_3=73/16,\quad
 \alpha_d=3d/2\ (d\ge4),\quad d_0=4.\quad}
\]
The calculation below distinguishes constant descent on the full determinant from adding an independent scalar loss to each point.

**The quadratic action on repeated points.** Enlarge unramifiedly, take \(I=K(i)\), \(\delta=i-1\) and the pinned centres \(a_j=A_j+B_j\delta\). The two residues of \(B_j\) are the primitive cube roots. On one tube put \(r=x-a,\ l=f'(a)/(4d),\ d=f(a)/4,\ Q(r)=2+lr+r^2,\ u=y/Q(r)\). On \(1/2<t=w(r)<1\), \(w(Q)=w(y)=1\) and \(w(Du)=2t\) in the raw frame. Set \(h=\sigma a-a,\ C_0=h^2-(\sigma l)h,\ C_1=\sigma l-l-2h\) for the constant involution. With \(D_0(r)=(C_0+C_1r)/(Q(r)+C_0+C_1r)\), one has \(\sigma u-u=-uD_0(r)\). Here \(w(C_0)=3/2,w(C_1)=1,w(D_0)=1/2\) throughout either tube. More precisely \(l=(5+i\sqrt{-15})/a\) for the first centre with the pinned sign, and the other \(l\) is its multiple by \(1/i\). Thus \(l/\delta\) reduces to 1, \((\sigma l-l)/2\) reduces to 1, and \(h/2\) reduces to \(\bar B_j\). The leading coefficient of \((2C_1-C_0l)/4\) is \(1+\bar B_j\ne0\). Subtracting two rational functions gives
\[
 \frac{D_0(r_i)-D_0(r_h)}{r_i-r_h}=
 \frac{2C_1-C_0l-C_0(r_i+r_h)-C_1r_ir_h}
 {(Q_i+C_0+C_1r_i)(Q_h+C_0+C_1r_h)} .
\]
This is a unit throughout a tube. Consequently for \(T=u_i-u_h\) and \(p_0=w(r_i-r_h)\) we have \(w(\sigma T-T)=p_0\) whenever \(w(T)+1/2>p_0\). [Centres and constants](../wave-17/astra_w17_valuegroup_genus2_d0_and_cover_archimedean.md#L95-L116) · [Tube coordinates](../wave-17/astra_w17_m0d3_coupled_diagonal_budget_and_bolza_square.md#L145-L178)

**A row visible only over the ground field.** On the independent opposite-pair divisor over \(I\) all \(r_i\) have weight \(7/8\). Take one anchor on each tube. The two-anchor keys have weights \(1/4,5/8\). Each additional \(T_i=u_i-u_{h(j)}\) has weight \(13/16\). Each extension is orthogonal with purely inseparable initial quadratic, by the odd constant order or the simple zero in the new Gauss variable. The integral determinant-one frame over \(I\) has two anchor rows of gain \(9/8\) and remaining rows \(D_i\) of gain \(15/16\). Their gains add, and the opposite Vandermondes subtract \(d/2\). The two-anchor subfield has value group \(\frac18\mathbb Z\), and the full field for \(d\ge2\) has group \(\frac1{16}\mathbb Z\). These assertions follow directly from the weights and the orthogonal towers. [Sharp divisor over the quadratic field](../wave-17/astra_w17_bmy_slope1_parshin_and_abelian_d0.md#L123-L135)

The involution preserves this valuation and acts trivially on its graded field. On the base Gauss field it shifts each abscissa by value 1 and acts trivially on graded constants. Each successive irreducible initial quadratic gives a unique prolongation and a purely inseparable graded extension, on which a graded automorphism extending the identity is the identity. On a repeated point, the preceding difference identity gives \(w(\sigma T_i-T_i)=7/8\). Define the derivation
\[
 V=\sum_{i\ {\rm nonanchor}} c_iD_i,\qquad c_i=(\sigma T_i-T_i)/(D_iT_i).
\]
Every \(c_i\) has value \(-7/8\). On each \(T_i\) the first difference agrees exactly with \(V\). On each abscissa the first difference has gain \(1/8\), and \(V\) has gain at least \(1/4\). On the two anchor keys \(V=0\), and trivial graded action with the anchor value group gives first-difference gain at least \(1/8\). The constant gain is at least \(1/2\). Therefore for every \(f\ne0\)
\[
 w((\sigma f-f)-Vf)>w(f)+1/16 .
\]
Indeed each of the first difference and the derivation has gain at least \(1/16\). The sole error in the first-difference product rule is a product of two differences and has strictly greater gain. The bound propagates to Gauss polynomials, fractions, and each orthogonal basis expansion. In particular, on ground functions \(V\) has gain at least \(1/8\) by discreteness. Replace one nonanchor \(D_i\) by \(V/c_i\), an integral row operation of determinant one. Its gain on ground functions is at least 1, improving \(15/16\) by \(1/16\). Restriction to unordered ground fields now proves the lower bound
\[
        2(9/8)+(2d-2)(15/16)-d/2+1/16
        =3d/2+(3-d)/8+1/16\qquad(d\ge2).
\]
At powers two and three this is stronger than restriction of the quadratic-field threshold alone.

**All-rank upper cover.** Use the paired cover of the pinned reports. In each occupied tube its anchor has least depth \(s_j=\min(1-w(r))_+\) over its points. Put \(s=\min_j s_j\), \(v=s_1+s_2\) when both occur. Relative to the point baselines \(1-b/2\) (\(b=(1-w(r))_+\)), the total two-anchor surcharge \(H\) satisfies \(H\le\min(3/8,3v/2)\). A single tube has surcharge at most \(3/8\). An opposite pair saves half the sum of its two depths, a same-tube pair saves \(1/2-|b_1-b_2|/2\), a mixed pair saves at least \(1/4+b_1/2\) for its tube depth, and an outside pair saves at least \(1/2\). These savings are against the stable Jacobian cost after descending the geometric swaps over \(I\). An opposite pair is labelled over the base henselization by the two distinct residues of \((x-1)^2/2\), and can pay the constant descent using the better of its two abscissas. [Paired witnesses](../wave-17/astra_w17_residual_floor_and_jacobian_stabilization.md#L74-L101)

If there is a nonopposite and an opposite pair, the prior upper excess is \(H-(m-1)v/2-(d-m)/4\) for \(m\) opposite pairs. This is at most \(1/8\) at \(d=2\), and at most zero at \(d=3\), using \(H-v/2\le1/4\). If no pair is opposite, the pinned bound suffices at \(d=3\). For \(d=2\) a same-tube pair of equal capped depths or a completely outside pair saves \(1/2\). Even with the full \(1/2\) constant loss the total excess is then at most \(1/8\). Otherwise both pairs are mixed or have unequal same-tube depths. A mixed pair is labelled in the henselization because the other point has a different residue of \((x-1)^2/2\), or a different value distinguished by the valuation. If this rational function has a pole, one may change its affine coordinate by a fractional linear map with integral coefficients separating the two specializations. Its constant loss is at most the tube depth. For an unequal same-tube pair use the unordered comparison \((x_1-a_j)(x_2-a_j)\). The numerator of its relative conjugate difference is \(-h(r_1+r_2)+h^2\). The smaller uncapped radius value is strictly less than one and distinct from the other, so the first term leads. This gives loss at most the least capped depth of the pair (a negative result excludes an invariant prolongation). Each of the two pairs saves at least \(1/4\) plus half its own least tube depth. Together these pay the smaller of the two constant losses, leaving excess at most \(H-1/2\).

Suppose all pairs are opposite and \(d=2\) or 3. Select a nonanchor of depth \(b\) in the tube with \(s_j=s\), and its anchor. The opposite pairs are labelled henselianly, so their functions can be used before the final constant descent. With \(s=0\) this descent is free. For \(b>0\) set \(t=1-b\). The ground abscissa difference has projected cost \(2-p_0\). We claim that, if \(s+2b\le1\), this selected point together with the **entire** constant descent costs at most 1. For \(p_0\ge1+s\) append the abscissa difference and use the anchor's descent cost \(s\).

Otherwise the cubic remainder estimates give
\[
 w(u_i^2-u_h^2)\ge p_0+2t-1,\qquad
 w(T)\ge(p_0+1-2b)/2 .
\]
For the first inequality factor each difference of powers in the remainder \(f(a+r)-dQ^2\). Its coefficients of degrees \(2,3,4,5\) have lower values \(2,1,1/2,0\). Both denominators have value 2 before subtraction, and \(w(Q_i-Q_h)\ge p_0+1/2\). These give the bound term by term. For the second inequality \(p_0<1+s\le1+2b\). If \(w(T)<1\), its square leads in \(T^2+2u_h T\), and otherwise the bound already holds. Also \(p_0<1+s\le2-2b\), giving \(w(T)+1/2>p_0\). Use the relative row \(T\) and use this *same function* as comparison for quadratic descent. Their combined cost is at most \(2t+p_0-2w(T)\le1\). This argument applies to the whole wedge and pays the constant extension only once.

Compared with its baseline the selected point therefore costs at most \(b/2\) extra, while it saved \((b-s)/2\) more than the minimum in the opposite-pair budget. The remaining charge is at most \(s/2\le v/4\). If \(s+2b>1\) but \(b\ge2s\), use the old charge \(s\). The same additional saving covers the difference. In the only other case \(s>1/5\), \(b>(1-s)/2\). The old bound is at most
\[
 3/8-ds+s-(b-s)/2 < 1/8-(d-7/4)s ,
\]
already sufficient for both powers. In the main cases it remains to maximize \(\min(3/8,3v/2)-(d/2-1/4)v\), attained at \(v=1/4\). The resulting excesses are \(3/16,1/16\), respectively. They match the ground divisors above. Four factors suffice by the pinned paired cover, giving the exact least dimension. The extra first-difference row uses a repeated point in a tube. For one Jacobian factor the pinned interval still stands here.

## Gate C Strength Ledger

Here U is an unconditional local mathematical theorem and N a refutation in the specified class. A dash records no established logical arrow to that universal anchor or its named benchmark. [Canonical anchors](../../STRENGTH_LEDGER.md#L13-L23)

| Result | ABC / Frey | Axiom D / dyadic | ERH / F12 | Artin / A5 pair | Dedekind / A5 | GEOM / local log lattice |
|---|---|---|---|---|---|---|
| Kummer, quartic and curve determinant values, Bolza powers | — | — | — | — | — | U, exact values or one-sided bounds as stated |
| Potentially good ramification-index bound | — | — | — | — | — | U, finite-dimensional attainment |
| Canonical triviality forces zero in all smooth projective varieties | — | — | — | — | — | N, explicit smooth genus-one torsor |
| Neutral component finite test | — | — | — | — | — | U under its reduction and cover hypotheses |

**Foundational leverage.** The determinant of the valuation-ring span of rational logarithms simultaneously explains the scalar thresholds, the wild descent cost on a quotient, and the obstruction that survives the independent good factors of a torsor. The local arrows concern the literal log lattice. The global height upper bound and period-domain predicates have additional quantifiers. [Height and stable bound](../../statements_only/statements_only/HeightConjecture.lean#L279-L292) · [Period-domain interface](../../statements_only/statements_only/ZilberPinkHeights.lean#L304-L312)

## Universal List B — proved claims

1. Each Kummer power costs \(5d/4\), through a ground cover and an independent smooth-component divisor. The permitted wild quartic twist has \(\alpha_d=3d\). Both stabilize at one. The named diagonal K3 has exact ground cost \(7/4\). Two distinct divisors bound its geometric cost from below and certify its one-copy cost.
2. Both genus-two pencils are complete. The all-plus genus-three quartic has a complete rational canonical-plane classification, including its one-copy costs. The signed and all-plus curves are arithmetically distinct.
3. A repeated-point first difference increases the ground Bolza determinant. Its matching top-wedge cover gives \(51/16,73/16,6\) at powers two through four and least stabilization dimension four.
4. Potential good reduction gives \(d_0\le N_p e(e-1)\max(1,e_Kv_p(e))\) for wild inertia, with tame \(d_0=1\). A smooth projective genus-one torsor has floor exactly \(1/3\), despite its nowhere-zero invariant form. The two K3 examples require no group law.

## Universal List A — outstanding endpoints

1. On the named diagonal K3 the stable cost lies in \([5/4,7/4]\). The sign of its residual floor has not been decided here. The permitted alternative wild quartic has a complete answer. The exact ground floor of the optional \(E_0\)-Kummer is also open here.
2. On the signed curve \(X^4+Y^4=Z^4\) at the pin, the exact common positive coordinate floor in \((0,7/16]\) remains open. The answer zero for the explicitly requested all-plus equation cannot close that signed endpoint.
3. The exact Bolza Jacobian one-copy cost lies in \([7/4,15/8]\). With only the two opposite anchor points the orthogonal value group over \(I\) is \(\frac18\mathbb Z\). There is no repeated-point key of weight \(13/16\). At the sharp repeated-point radius, the second anchor key already has a leading conjugate difference at gain \(1/8\). Inferring another \(1/16\) gain from the higher-power construction at one copy would be unjustified.
4. A general necessary and sufficient reduction criterion without a neutral component, an absolute-ramification-independent bound for all potentially good abelian varieties, and a numerical polynomial bound for wild mixed semiabelian reduction remain open here. The known all-abelian eventual-zero theorem applies to mixed reduction with a nonexplicit separation integer. [All-abelian theorem](../wave-17/astra_w17_nonabelian_parshin_bmy_and_all_abelian_stabilization.md#L145-L175)

## Verification and scope

The [exact verifier](../checks/astra_w19_kummer_k3_curve_floor_and_sharp_abelian_d0_check.py) compares all 41 archive members to both their pinned Git blobs and their checkout bytes. It checks the displayed identities, characteristic-two ideals, weighted faces and rational piecewise-linear inequalities, including exact strict-inequality elimination. Geometric smoothness arguments, the persistence of valuations, the use of good reduction, and the passage from orthogonal bases to bounds on every log wedge are proved above. The verifier preserves the open intervals in List A. Run it with the offline SymPy environment, optionally passing `--selftest` to exercise the mathematical and custody mutations.
