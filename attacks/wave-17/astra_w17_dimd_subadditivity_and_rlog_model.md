# Cartesian powers recover the stable dyadic slope, and five logarithmic section rings

Wave 17, Phase IV, Lane 2. Research pin `a15c693ba99581e811264407d3db72563e5b175f`. Write \(k=\mathbb Q_2\), \(D x=2y\), \(D y=3x^2+A\) on \(y^2=x^3+Ax+B\), and \(\omega=dx/(2y)\).

## Executive summary

| Variety | Split cost | Exact fixed-field cost | Stable cost | Excess |
|---|---:|---:|---:|---:|
| \(E_0^2\), \(A=-2\) | \(5/2\) | \(11/6\) | \(3/2\) | \(1/3\) |
| \(E_3^2\), \(A=1\) | \(5/3\) | \(7/6\) | \(1\) | \(1/6\) |
| \(E_1^3\), \(A=-1\) | \(21/8\) | \(27/16\) | \(3/2\) | \(3/16\) |

The threefold costs \(9/16\) per factor. Each upper bound uses finitely many rational functions over \(k\) in arbitrary ordered value groups. Each lower bound uses a single rank-one divisor and controls every nonzero rational logarithmic determinant.

For \(E_1\), if \(\alpha_d=\alpha_2(E_1^d)\), then
\[
 \alpha_1=7/8,\qquad \alpha_2=5/4,\qquad
 \boxed{\quad d/2\ \le\ \alpha_d\ \le\ d/2+3/16\quad(d\ge3).\quad}
\]
The upper constant is optimal uniformly on this range. The defect \(\alpha_d-d/2\) is nonincreasing from \(d=3\). The exact limits per factor for \(E_1,E_0,E_3\) are respectively \(1/2,3/4,1/2\). They equal \(v_2(\Delta_{\min})/12\).

Each of the five marked elliptic curves has a finite normal proper model with exactly one vertical prime. The full ring is its reflexive section ring. The minimal numbers of homogeneous algebra generators for \(E_1,E_0,E_*\) are \(19,12,17\). Section 7 gives the elements and finite defining relations, with a machine-readable form. For general \((C,P,D)\) the universal assertion in the question is **false**. A horizontal zero of the vector field can lower the generic rank, which no finite list of vertical inequalities can do. Section 8 computes the generic fibre exactly and gives a complete counterexample on the projective line.

## Gate C strength ledger

Here U denotes unconditional \(\mathrm{ZFC}\Rightarrow\) the stated subtheorem. N denotes narrow class impossibility for the indicated class. The five arithmetic anchors are rational ABC, Axiom D, ERH, Artin holomorphy and Dedekind. G is the geometric interface. These comparisons assert no universal anchor. [Strength ledger](../../STRENGTH_LEDGER.md#L3-L21)

| Result | ABC | AxD | ERH | Artin | Dedekind | G |
|---|---|---|---|---|---|---|
| Fixed-field determinants, their ranks and sharp costs in §§2–4 | U | U | U | U | U | U, local graded extension of `InLogLattice` |
| Stable limits and the uniform three-anchor bound in §5 | U | U | U | U | U | U, canonical top form |
| Explicit models, ideals, section rings and minimal presentations in §§6–7 | U | U | U | U | U | U, coefficient pole window |
| Generic-fibre formula in §8 | U | U | U | U | U | U, arbitrary nonzero rational vector field |
| Every finite vertical-only presentation with prescribed horizontal part \(\bar P\) on the counterexample | N | N | N | N | N | N, generic-rank obstruction |

**Foundational Leverage.** The valuation-ring span of logarithmic differentials gives one structure for the archive’s `TopFormModel` frame, its `InLogLattice` wedge test and the finite-place coefficient condition on pole-bounded `SharpMordell` forms, and computes how their local costs change under Cartesian powers. [Top-form frame](../../statements_only/statements_only/HeightConjecture.lean#L17-L26) · [Valuation-ring span](../../statements_only/statements_only/LangSilvermanConjecture.lean#L53-L65) · [Curve condition](../../statements_only/statements_only/SharpMordellConjecture.lean#L408-L415)

## 1. Conventions and inputs

At a valuation \(w\) on \(k(E^d)\) with \(W\cap k=\mathbb Z_2\), a tuple of nonzero functions has cost
\[
 L_w(f_1,\ldots,f_d)=w\det(D_jf_i)-\sum_i w(f_i)
\]
when the determinant is nonzero. For a multiple of \(\Omega^m\), \(\Omega=\bigwedge_i\omega_i\), one needs one tuple with \(mL_w\le w(\text{coefficient})\). Finite sums of products give the same condition by taking a least-valued factor in the finite expression. Rational constants in comparisons stand for their multiples of \(w(2)\) in the divisible hull. All strict inequalities below make sense in every ordered group. A block witness with a further function \(g\) depending on the block and one extra point adds exactly \(w(D_{\rm extra}g/g)\) to the cost. Zero derivatives have infinite value.

We use the established one-curve covers \(R_i\), upper bounds for the least log gain. On \(E_1\), put \(d=x+1,\ z=y-d,\ h=3d^2-8d+2\), \(B=Dz=h-2z\). If \(w(d)\ne1/2\) then \(R\le1/4\). Otherwise \(w(y)=1/2,\ c=w(h)\ge1\), \(R\le c/2-1/4\) for \(c\le2\), and always \(R\le7/8\). For \(c<2\), \(w(z)=1/4+c/2\) and \(w(B)=c\). The known square has all-ranks cost \(5/4\). On \(E_0\), \(q=x,\ H=q^2+2,\ c=w(H)\). The outer bound at \(w(q)\ne1/2\) is \(1/4\). At \(w(q)=1/2\), \(R\le c/2-1/4\) if \(c\le2\), and \(w(y)=5/4,\ R\le5/4-|c-5/2|\) if \(c>2\). We recall the \(E_3\) bounds in §2. The split-only costs in the table are sharp by simultaneous Gauss on independent critical parameters followed by finite prolongation. [One-curve bounds](astra_w17_polewindow_graded_lattice.md#L122-L176) · [The \(E_0\) cover](../wave-16/astra_w16_audit_6p4_duality_and_z5.md#L127-L155) · [Prior square and mixed determinant](astra_w17_higherdim_shtukas_and_pair1.md#L49-L133)

For the lower bounds we use the following elementary rule. A Gauss variable of weight \(t\) satisfies the monomial-minimum formula, with no cancellation at tied values. At a finite extension, elements in distinct value cosets are orthogonal. Elements of the same value after scaling are orthogonal if their residues are independent. In either case \(w(\sum a_i e_i)=\min w(a_i e_i)\). For a derivation, a uniform gain bound \(w(Af)\ge w(f)+b\) on the base and the listed Gauss variables or orthogonal basis elements extends to all rational elements by the product, sum and quotient rules. The derivation may take values in the final field. An integral row operation of determinant one preserves the logarithmic Jacobian. Thus lower bounds on the gains of \(d\) such rows add for every nonzero determinant.

## 2. The positive-sign square \(E_3^2\)

Use \(d=x-1,\ z=y-d,\ B=3d^2+4d+4-2z=Dz\). Then \(z^2+2dz=d^3+2d^2+4d+2,\ Dd=2y\). Put \(a=\min w(d_i)\). If \(a\le1/3\), the corresponding one-curve bound is at most \(1/6\), so adding \(5/6\) suffices. Otherwise \(w(z_i)=1/2\). Set \(r=d_2-d_1,\ S=z_2-z_1,\ t=w(r)\).

For \(1/3<a<3/4\), \(w(S)\ge3a/2\). Indeed \(w(z_i^2-2)\ge3a\) for both \(i\), and \(S^2+2z_1 S=z_2^2-z_1^2\). At an index of minimum \(a\), \(w(B_i)=2a\), so \(S\) costs at most \(a/2\) in that direction. If \(a\le2/3\) add \(5/6\). If \(a\ge2/3\) add the other factor’s bound \(3/2-w(d_j)\le3/2-a\). Both totals are at most \(7/6\). For \(a\ge3/4\), the same quadratic gives \(w(S)\ge9/8\). If either \(w(B_i)=3/2\), its relative gain is at most \(3/8\) and the other factor costs at most \(3/4\).

In the remaining face both \(w(d_i)=3/4,\ w(y_i)=1/2\), and \(c=\min w(B_i)>3/2\). Relabel so \(w(B_1)=c\). If \(t\ge13/12\), a curve witness and \(r\) cost at most \(3/4+3/2-t\le7/6\). Otherwise \(3/4\le t<13/12\). Subtraction gives
\[
 S^2+2(y_1+r)S=B_1r+(3d_1+2)r^2+r^3.
\]
For \(c\le3/4+t\), its Newton lower bound gives \(w(S)\ge(c+t)/2\), hence a relative cost at most \(3/8\). For \(c>3/4+t\) it gives \(w(S)\ge t+3/8\). Now \(B_2-B_1=(6d_1+4)r+3r^2-2S\) has value \(2t\) by strict comparison. In \(J(r,S)=\pm2[y_1(B_2-B_1)-(y_2-y_1)B_1]\), the second term inside has value at least \(t+c>1/2+2t\). The cost is at most \(3/2+2t-t-(t+3/8)=9/8\). This proves the cover.

**Lower divisor.** Give \(d_1,d_2\) independent Gauss weights \(2/3\). The residue field is \(\mathbb F_2(T,U)\) with \(T=\overline{d_1^3/4}, U=\overline{d_2/d_1}\). Adjoining \(z_1\) adds the value \(1/2\) outside \(\tfrac13\mathbb Z\). Next \(w(S)=1\) and \(\overline{(S/2)^2}=T(U^3-1)\), by subtraction of the two ordinate equations. The terms involving \(2d_i z_i\) have value \(13/6>2\). The simple zero at \(T=0\) proves a residue quadratic. These two steps exhaust the extension degree. The rows \(A=D_1+(B_1/B_2)D_2\) and \(D_2\) have determinant one. The ratio is a unit, \(AS=0\), and \(A\) gains at least \(5/6\) on \(d_1,d_2,z_1\). The second row gains at least \(1/3\) on these generators and \(S\), since \(w(B_2)=4/3\). Orthogonality proves \(L_w\ge7/6\) for every pair.

## 3. The ramified square \(E_0^2\)

Write \(q=x_1,\ y=y_1,\ r=x_2-q,\ S=y_2-y,\ u=y/2,\ Z=S-ur\). Put \(B_i=3x_i^2-2,\ H_i=x_i^2+2\), and
\[
 a=3q-u^2=q(4-H_1/4),\quad b=B_1-y^2=(3-q)H_1+4q-8.
\]
Use \(a,b\) for functions and \(C,t,M,\beta,\nu\) for values. The exact identities are
\[
 \begin{aligned}
 Z^2+2(y+ur)Z&=r^3+ar^2+br,\\
 P=D_2Z&=B_2-2u y_2=3r^2+2ar+b-2uZ,\\
 D_1Z&=-b-(B_1/2)r,\\
 J(r,Z)&=2(y_2B_1-yB_2)+r y_2B_1 .
 \end{aligned}                                                     \tag{1}
\]
If splitting does not already give \(11/6\), both \(w(x_i)=1/2\), both curve bounds exceed \(7/12\), and at least one exceeds \(11/12\). Choose \(C=w(H_1)=\max_i w(H_i)\). Then \(13/6<C<19/6\), \(w(y)=5/4,\ w(u)=1/4,\ w(a)=C-3/2\). Write \(t=w(r),\ M=w(Z),\ \beta=w(B_1),\ \nu=w(b)\). Here \(\beta=\min(C,3)\) away from \(C=3\) and \(\beta\ge3\) there. Also \(\nu=\min(C,5/2)\) away from \(C=5/2\) and \(\nu\ge5/2\) there. If \(t<5/6\), \(w(H_2)=2t\) and the second factor costs at most \(7/12\). Hence \(t\ge5/6\). Equation (1) always gives
\[
 M\ \ge\ \min\{9/4,\ 5/4+t,\ 3t/2,\ t+(C-3/2)/2,\ (\nu+t)/2\}.       \tag{2}
\]

**First range, \(C<7/3\).** If \(t\ge3/2\), then \(w(y_2)=5/4\) because \(w(H_2)=C\). The first curve witness and \(r\) cost at most \(13/12+9/4-t\). For \(t<3/2\), \(w(P)\le\min(2t,C)\). Indeed \(w(H_2)\le\min(2t,C)\) by expanding \(H_2-H_1\) and using maximality of \(C\) at the tie. Since \(C<7/3\), \(B_2\) has this same \(H_2\)-value. The correction \(2u y_2\) is strictly higher. For \(t<1\), \(w(y_2)=1/4+t\). For \(t\ge1\), it is at least \(5/4\). In (2) take \(\nu=C\). Subtract each of its five terms from \(\min(2t,C)\). Each difference is at most \(3/4\). For the last three, the maximum is at \(t=C/2\). Thus the first curve and \(Z\) cost at most \(13/12+3/4=11/6\).

**Second range, \(C\ge7/3,\ t<3/2\).** Equation (2) gives \(M\ge t+5/12\). In particular \(\nu\ge7/3\). When \(\beta>1+t\) one has \(w(S)=t+1/4\) from \(S^2+2yS=B_1r+3qr^2+r^3\), and \(w(B_2-B_1)=2t\). In (1) the term \(-2y(B_2-B_1)\) has value \(9/4+2t\). Both \(2S B_1\) and \(r y_2 B_1\) have larger value, using \(w(y_2)\ge\min(5/4,t+1/4)\) and \(\beta>2\). Therefore \(L(r,Z)\le9/4+t-M\le11/6\). If \(\beta\le1+t\), then \(C=\beta<5/2,\ \nu=C,\ t\ge C-1\). Here \(w(H_2)=C\), \(w(y_2)=5/4\), and \(w(P)=C\). Subtracting (2) from \(C\) bounds the relative gain by \(7/12\). The five inequalities use \(t\ge C-1,\ C\ge7/3\).

**Third range, \(C\ge7/3,\ t\ge3/2\).** At \(C\ge3\), both \(w(H_i)\ge3\), and splitting suffices. Otherwise \(w(H_2)=C,\ w(y_2)=5/4\). Off \(C=5/2\) we have \(w(P)=\nu=\min(C,5/2)\), by comparing \(B_2\) with \(2u y_2\). Subtracting (2) from \(\nu\) gives at most \(7/12\). At \(C=5/2\), set \(\kappa=\nu-5/2\) and \(T=H_1/(4q)\). The function \(F=b/(4q)=(3-q)T+1-2/q\) has value \(\kappa\). Since \(D_1T=y(1-4T^2+qT)\), \(D_1 F\) has value \(5/4\), the unique leading derivative coming from \(T\). The first curve now costs at most \(5/4-\kappa\). For \(\kappa\ge1/6\) append \(r\). For \(\kappa<1/6\), (2) gives \(M\ge2\), and (1) gives \(w(P)=5/2+\kappa\) by a unique minimum. Appending \(Z\) costs at most \(7/4\) in total. This completes all faces.

**Lower divisor.** Give \(H_1\) Gauss weight \(7/3\), with \(T=\overline{H_1^3/128}\). The equations \(q^2=H_1-2,\ y^2=q(H_1-4)\) give successive new cosets \(1/2,5/4\). The full group is \(\tfrac1{12}\mathbb Z\) and the residue field is \(\mathbb F_2(T)\). Put \(g=H_1^2/(8q)\) and extend by Gauss in \(r/g\), with independent residue \(U\). Then \(t=7/6,\ w(a)=5/6,\ w(b)=7/3\), and \(ar^2\) is uniquely lowest on the right of (1). Thus \(w(Z)=19/12\). The squared residue of \(2Z/(urg)\) is \(1/T\), since \(a/u^2\) has leading term \(H_1/4\) and \(H_1/g^2\) reduces to \(1/T\). Its odd pole proves that \(1,Z\) is an orthogonal quadratic basis. In \(P\), \(3r^2\) and \(b\) have value \(7/3\) and their different Gauss powers prevent cancellation. Also \(w(D_1Z)=7/3\). Use \(A=D_1-(D_1Z/P)D_2\) and \(D_2\). The multiplier is a unit. The gains of \(A\) on \(H_1,q,y,r\) are at least \(17/12,7/4,13/12,13/12\), and \(AZ=0\). The gains of \(D_2\) on \(r,Z\) are \(13/12,3/4\). This proves \(L_w\ge13/12+3/4=11/6\) for every pair.

## 4. The negative-sign threefold \(E_1^3\)

Let \(\delta=7/16\). A pair on two factors costs at most \(5/4\), so it suffices whenever a third partial costs at most \(\delta\). Write \(r_{ij}=d_j-d_i,\ k_{ij}=(z_j-z_i)/r_{ij},\ c_i=w(h_i),\ B_i=h_i-2z_i\). If scalar or difference partials already suffice, we are done. Otherwise all \(w(d_i)=w(y_i)=1/2,\ c_i>11/8\), and all \(w(r_{ij})<17/16\), since \(D_jr_{ij}=2y_j\). The identity \(h_j-h_i=(6d_i-8)r_{ij}+3r_{ij}^2\) gives \(w(h_j-h_i)=2w(r_{ij})\) here. By the ultrametric inequality we may label so
\[
  11/16<t=w(r_{13})=w(r_{23})\le s=w(r_{12})<17/16 .
\]
We may assume every \(w(B_i)>1/2+t\). Indeed, a violation implies \(\min c_i\le1/2+t<2t\) because \(w(2z_i)>1/2+t\) on these rows. Then all the \(c_i\) equal this minimum and the three single-curve bounds together are at most \(3((1/2+t)/2-1/4)\le27/16\). For the \(13,23\) secants one has \(w(k_{ij})=1/4\). This follows by subtracting the two ordinate equations, with cubic terms \(B_i r+(3d_i-4)r^2+r^3\). Their unique minimum is \(1/2+2t\), and the linear coefficient \(2(y_i+r)\) has value \(3/2>1/4+t\).

Use the signed area and its three relative ordinates
\[
 N=r_{12}(z_3-z_1)-r_{13}(z_2-z_1),\qquad
 Z_i=z_i-z_j-k_{jk}(d_i-d_j)\quad(\{i,j,k\}=\{1,2,3\}).
\]
Thus \(w(Z_1)=w(Z_2)=M=w(N)-t,\ w(Z_3)=M+t-s\). Each \(D_iZ_i=B_i-2y_i k_{jk}\). Unless some \(Z_i\) gives the required third partial, these three derivative values strictly exceed \(w(Z_i)+\delta\). A zero partial also satisfies this strict inequality.

Take the secant through points 1 and 3, with \(k=k_{13}\) and slope \(1+k\) in the original coordinates. Replacing \(k_{23}\) by \(k\) in the first partial changes it by a term of value \(3/2+M-t>M+\delta\), from \(k_{23}-k=N/(r_{13}r_{23})\). Consequently \(w(B_1-2y_1 k)>M+\delta\). The cubic cut out by this line, in \(R=d-d_1\), is
\[
 R(R-r_{13})(R-b),\qquad b=(B_1-2y_1k)/r_{13}.
\]
Indeed the linear coefficient before factoring is \(B_1-2y_1k\), and \(0,r_{13}\) are roots. Substituting point 2 gives \(Z_2^2+2(y_1+(1+k)r_{12})Z_2=r_{12}(r_{12}-r_{13})(r_{12}-b)\). The linear coefficient has value \(3/2\). This implies
\[
                  M\ge\min(3/2,\ s+t/2,\ s+\delta).                    \tag{3}
\]
For detail, the quadratic bound is \(\min(3/2,(s+t+\min(s,w(b)))/2)\). If \(M\) is below the first two bounds, then \(2M\ge s+t+w(b)>s+M+\delta\). This proves (3), including strict endpoints in a non-Archimedean ordered group. It also gives \(M-s>1/4\). The identity \(k_{12}-k_{13}=\pm N/(r_{12}r_{13})\) now gives \(w(k_{12})=1/4\).

For \(t<7/8\), (3) gives \(M\ge s+t/2\) since \(s+t/2<3/2\). At least one \(c_i\le2t\), from a difference of \(h\)'s of value \(2t\). For that index \(w(B_i)=c_i\le2t<7/4=w(2y_i k_{jk})\). Every \(w(Z_i)\ge3t/2\), so the indicated partial costs at most \(t/2<\delta\). This contradicts failure of all three partials.

For \(t\ge7/8\), (3) gives \(M\ge21/16\). Use \(r_{12},r_{13},N\) together. The derivation \(A=\sum_i(y_1/y_i)D_i\) kills both differences. In \(AN\) the unweighted alternating sum \(r_{23}B_1-r_{13}B_2+r_{12}B_3\) equals \(3r_{12}r_{13}r_{23}-2N\) exactly. The first term has value \(s+2t\). The second is higher since \(1+M>s+t\). The two corrections from \(y_1/y_i-1\) have value at least \(s+t-1/2+w(B_i)>s+2t\). Here \(w(y_i-y_1)=w(r_{1i})\) because all three \(k_{ij}\) have value \(1/4\). Hence \(w(AN)=s+2t\). In the determinant-one frame \(A,D_2,D_3\), the remaining minor is \((2y_2)(2y_3)\). The cost is exactly \(3-M\le27/16\). This proves the upper bound.

**Lower divisor.** Give \(h=h_1\) Gauss weight \(7/4\), \(T=\overline{h^4/128}\). One has \(w(d_1)=1/2,\ w(z_1)=9/8\) from the two quadratics in §1. The unit \(X=\overline{8d_1/h^2}\) satisfies \(X^2=1/T\), giving residue degree two. The next extension adds the new value \(9/8\). Both degree bounds are exhausted. The residue field is \(\mathbb F_2(X)\) and the group is \(\tfrac18\mathbb Z\). Give \(r_{12}\) Gauss weight \(7/8\) by adjoining \(r_{12}z_1/4\) with an independent residue. With \(S_2=z_2-z_1\), its quadratic gives \(w(S_2)=9/8,\ k=S_2/r_{12}\) of value \(1/4\). The unit \(k/(h^3/32)\) has squared residue \(X/T=X^3\), by the leading term \(k^2\sim3d_1\). It is a nonsquare even after the independent residue extension. This makes \(1,S_2\) an orthogonal basis.

Next give \(r_{13}\) independent Gauss weight \(7/8\) and set \(Z=z_3-z_1-kr_{13}\). Its cubic is \(r_{13}(r_{13}-r_{12})(r_{13}-b)\), with \(b=(B_1-2y_1k)/r_{12}\) of value at least \(7/8\). By Gauss its value is \(21/8\). The linear coefficient of the quadratic in \(Z\) has value \(3/2\), so \(w(Z)=21/16\) is outside the preceding group. The new basis \(1,Z\) is orthogonal. In \(D_3 Z\) the term \(3r_{13}^2\) has value \(7/4\). A tie with the constant \(r_{12}b\) cannot cancel, by Gauss. The other terms \(-2(r_{12}+b)r_{13}\) and \(-2(1+k)Z\) are higher.

For \(i=1,2\), \(w(D_iZ)\ge7/4\). In fact \(w(B_i)\ge7/4\), \(w(2y_i k)=7/4\), and \(D_i k=\pm(B_i-2y_i k)/r_{12}\) has value at least \(7/8\). Set \(A_i=D_i-(D_iZ/D_3Z)D_3\). Both multipliers are integral and \(A_i Z=0\). On \(h,d_1,z_1,r_{12},S_2,r_{13}\) both rows gain at least \(5/8\). For \(h\) use \(Dh=(12d_1-16)y_1\) of value 3. For \(r_{12},r_{13}\) the numerator has value at least \(3/2\), and for \(z_1,S_2\) at least \(7/4\). The row \(D_3\) vanishes on the first two factors, gains \(5/8\) on \(r_{13}\) and \(7/16\) on \(Z\). Successive Gauss and basis extensions give \(L_w\ge2(5/8)+7/16=27/16\). All three lower constructions in §§2–4 have discrete rank one and residual transcendence degree equal to the dimension. The matching finite covers attain the bounds at these valuations. In degree \(m\) the least integral scalar valuation is therefore \(\lceil m\alpha\rceil\) in all three cases.

## 5. Cartesian powers and stable reduction

**Subadditivity.** Restrict any valuation on a product to two disjoint blocks and use the two block tuples. The Jacobian is block diagonal. This proves \(\alpha_{i+j}\le\alpha_i+\alpha_j\). For infimal thresholds use arbitrarily close admissible rational upper thresholds. Equivalently the integral exponents can be compared at a common divisible tensor degree. The rank-one lower bound below is linear, so Fekete gives a finite limit equal to \(\inf_d\alpha_d/d\).

**An explicit good frame.** For \(A=-1,-2,1\) write \(a=v_2(A)\). In one finite extension choose \(r\) with \(3r^4+6Ar^2-A^2=0\), \(v^2=r^3+Ar,\ \lambda=(3r^2+A)/(2v),\ u^3=2v\). Then \(\lambda^2=3r\). Since \((r^2/A+1)^2=4/3\), \(w(r)=a/2,\ w(v)=1/2+3a/4\). With \(x=r+u^2 X,\ y=v+\lambda u^2 X+u^3Y\), the equation becomes
\[
             Y^2+(2\lambda/u)XY+Y=X^3,\qquad
             v_2(2\lambda/u)=1/2,\quad s_0=v_2(u)=1/2+a/4 .
\]
The special fibre \(Y^2+Y=X^3\) is smooth, including infinity. The invariant frame scales by \(\omega=u^{-1}\omega_{\rm good}\), so \(D=uD_{\rm good}\). This also gives \(s_0=v_2(\Delta_{\min})/12\) directly from the discriminant transformation and the given minimal equations (their discriminant valuations 6,9,6 are below 12).

**Lower bound for every \(d\).** On the good product use the generic DVR of its geometrically integral special fibre. Every \(D_{{\rm good},i}\) preserves the DVR, by differentiating regular functions and localizing at the generic point, and kills the constant uniformizer. Writing each rational function as a uniformizer power times a unit gives nonnegative good log gains. Restriction to the original function field gives a rank-one valuation at which every determinant costs at least \(d s_0\).

**Descent using at most three points.** Extend an arbitrary original valuation to the finite constant extension. For each point choose either \(x-r\) or \(y-\lambda x-(v-\lambda r)\) of partial gain at most \(s_0\). To see this on the good equation, if \(X,Y\) are integral then \(D_{\rm good}X=2Y+(2\lambda/u)X+1\) is a unit. Otherwise \(w(X)<0,\ w(Y)=3w(X)/2\) by comparing the equation. Then \(D_{\rm good}Y=3X^2-(2\lambda/u)Y\) has value \(2w(X)\), giving a negative good gain. All choices can be descended as follows.

* Among points of the first kind, retain a point \(j\) with maximal \(w(x_j-r)\). For every other one replace \(x_i-r\) by \(x_i-x_j\). The \(i\)-derivative agrees and the denominator value can only increase.
* Among points of the second kind, write \(g_i=y_i-\lambda x_i-(v-\lambda r)\). Retain a point \(j\) maximizing \(w(g_j)\). For each other point \(g_i-g_j=(x_i-x_j)(m_i-\lambda)\), \(m_i=(y_i-y_j)/(x_i-x_j)\). Its \(i\)-log gain is at most \(s_0\). By the log product rule at least one factor has \(i\)-log gain at most \(s_0\). Use \(x_i-x_j\) whenever it works. Among the remaining points retain one \(l\) maximizing \(w(m_l-\lambda)\). For each other such \(i\) use \(m_i-m_l\), with the same \(i\)-derivative and larger or equal value.
* Empty categories need no retained point. Every resulting witness belongs to the original field and depends only on its own point and retained points. Their complementary minor is diagonal. There are only finitely many possible rational tuples in this construction for fixed \(d\).

Consequently, for **any** \(3\le n\le d\) one can pad the retained points to \(n\) and use an arbitrary \(n\)-factor cover on them. This proves \(\alpha_d\le\alpha_n+(d-n)s_0\), including infimal thresholds by approximation. In particular \(d s_0\le\alpha_d\le d s_0+\alpha_3-3s_0\) for \(d\ge3\), and the defect decreases weakly from that dimension. For \(E_1\) the least uniform upper additive constant for \(d\ge3\) is exactly \(3/16\) by §4. For the other two curves, \(\alpha_3\le\alpha_2+\alpha_1\) already suffices. Dividing by \(d\) proves all three claimed limits. The descent only prolongs a valuation to choose indices. Every upper determinant used in the fixed-field inequality is rational over \(\mathbb Q_2\).

## 6. Five finite models and their entire vertical divisors

The five short Weierstrass coefficients \((A,B)\), in row order below, are \((-2,0),(-1,0),(4,0),(1,0),(2,2)\). The coefficient algebra uses formal degree \(T\), representing the tensor power of the fixed frame. Thus \(R_{\log,m}\subset H^0(E,\mathcal O(mO))T^m\) tests \(w(f)\ge m\,w(Du/u)\) for some \(u\) at every valuation over the place. Vertical orders below are integer DVR orders.

Here is an explicit two-chart normalization for every row. Let \(G\) be the indicated key polynomial of weight \(p/l\) in lowest terms. Set \(S=G^l/2^p\). Take the integral closures **in \(k(E)\)** of \(\mathbb Z_2[S]\) and \(\mathbb Z_2[S^{-1}]\), and glue along their common localization. This specifies the rings, their embeddings and both gluing maps from the five displayed equations. The same model is the finite part of the Stein factorization of the proper normalized graph of the pencil \([G^l:2^p]\) on a proper model of \(E\). The map of the normal generic curve to the line is finite. Excellence gives finite normalization over both affine charts, hence a normal proper flat \(\mathbb Z_2\)-model \(\mathcal C\) with generic fibre \(E\). Every vertical component lies over the generic point of the special projective line by finiteness and dimension. It suffices to count all extensions of that one Gauss DVR.

| Curve | \(d,z,G\) | \(p/l\) | \((w(d),w(z))\) | \((e,f)\) above \(k(G)\) | \(\operatorname{ord}_V(2),a_V\) | \(D_{\log}\) |
|---|---|---:|---:|---:|---:|---|
| \(E_0\) | \(x,y,x^2+2\) | \(5/2\) | \(1/2,5/4\) | \(2,2\) | \(4,5\) | \(\bar O-5V\) |
| \(E_1\) | \(x+1,y-d,3d^2-8d+2\) | \(17/8\) | \(1/2,5/4\) | \(1,4\) | \(8,7\) | \(\bar O-7V\) |
| \(E_2\) | \(x-2,y-2x,d\) | \(7/4\) | \(7/4,9/4\) | \(1,2\) | \(4,5\) | \(\bar O-5V\) |
| \(E_3\) | \(x-1,y-d,d\) | \(2/3\) | \(2/3,1/2\) | \(2,1\) | \(6,5\) | \(\bar O-5V\) |
| \(E_*\) | \(x,y-x,x^2+2x+2\) | \(13/8\) | \(1/2,3/4\) | \(1,4\) | \(8,7\) | \(\bar O-7V\) |

**Component count.** From \(k(S)\) to \(k(G)\) the new value \(p/l\) exhausts the degree \(l\). The residue field is still \(\mathbb F_2(\bar S)\). In the \(E_0\) row the square of \(4x/G\) reduces to \(1/\bar S\), giving a residue quadratic. The ordinate \(y\) then adds a new value \(5/4\). In \(E_1\) the squared units \(X=d/(G^4/256),\,Z=z/(G^2/8)\) reduce successively to \(1/\bar S,\bar X\). In \(E_*\) the squared units \(X=d/(G^4/64),\,Z=z/(G^6/512)\) reduce to \(1/\bar S,\bar X^3\). Each rational right side has odd order in the preceding residue field. In \(E_2\), \(Z=z/(d^3/8)\) satisfies \(\bar Z^2=1/\bar S\). In \(E_3\), \(w(z)=1/2\) is outside \(\tfrac13\mathbb Z\). Thus in each row the product of the relative indices exhausts the algebraic degree bound, respectively \(4,4,2,2,4\). The fundamental inequality, summed over all prolongations, gives precisely one prime \(V\), with the listed multiplicity. The entries \(a_V\) multiply the normalized critical gains by that multiplicity. For \(E_0\), \(H/(4x)\) has transcendental residue since its square reduces to \(1\) times \(\bar S\), so the single-curve critical chart from §1 is the same valuation. The other four charts are exactly the critical valuations in the cited pole-basis theorem. [Critical ideals and orthogonal bases](astra_w17_polewindow_graded_lattice.md#L95-L120) · [Four residue calculations](astra_w17_polewindow_graded_lattice.md#L142-L207) · [The \(E_0\) lattice](../wave-16/astra_w16_audit_6p4_duality_and_z5.md#L108-L150)

**Actual affine rings.** The following free bases also specify the normalization without an integral-closure computation. For a quartic key take \(e\in\{1,d,z,dz\}\), \(n_G=4\). When \(G=d\) take \(e\in\{1,z\}\), \(n_G=2\). Form \(b=eG^j\) for \(0\le j<l\) and let \(n_b\) be its pole order at \(O\). Write \(b'=2^{-\lfloor w(b)\rfloor}b\) using the weights in the table. On the finite chart the ring is \(\bigoplus_b \mathbb Z_2[S]b'\). On the infinity chart it is \(\bigoplus_b\mathbb Z_2[S^{-1}]b'S^{-\lceil n_b/(ln_G)\rceil}\). Multiplication is the original curve multiplication and gluing is equality in the common Laurent ring. Indeed on the generic finite chart the monic equations and the pole basis span the functions regular off \(O\) freely over \(k[S]\). On the overlap one may invert \(S\). At \(O\) the orders \(n_b\) are pairwise distinct modulo \(ln_G\), so regularity bounds each Laurent coefficient separately by exactly the displayed power of \(S^{-1}\). Finally the Gauss and quadratic towers above are orthogonal over \(k(S)\). The sole vertical inequality imposes exactly the displayed dyadic coefficient factors. The height-one criterion on each normal affine chart proves both formulas. Their free ranks over the corresponding base charts, in table order, are \(8,32,8,6,32\).

On a normal scheme sections of the divisorial sheaf \(\mathcal O(mD_{\log})\) are precisely the rational functions obeying the height-one orders. Horizontally these give \(H^0(E,\mathcal O(mO))\). Vertically the only inequality is \(\operatorname{ord}_V f\ge m a_V\). The single-divisor pole-basis theorems cited above prove this is the whole lattice in every degree and for arbitrary-rank tests. Thus the indicated reflexive section rings agree with \(R_{\log}\). The coefficients happen to be integral on these models. Normalizing the valuation by \(w(2)=1\) and inserting that normalized value directly as the divisor coefficient would give the wrong section ring.

## 7. Minimal generators and finite defining relations

Write \(N=\operatorname{ord}_V(2),\ A_0=a_V,\ \alpha=A_0/N\). On the three rows with quartic key put \(h=G\) and \(b_d=w(d), b_z=w(z), b_h=w(h)\). For each \(m\ge0\) and \(n\in\{0,2,3,\dots,m\}\) (always include 0) define
\[
 n=2i+3j+4k,\quad 0\le i,j\le1,\ k\ge0,\qquad
 e(m,n)=\lceil m\alpha-i b_d-j b_z-k b_h\rceil,\quad
 b_{m,n}=2^{e(m,n)}d^i z^j h^kT^m .                                    \tag{4}
\]
The representation of \(n\) is unique. These are the established \(\mathbb Z_2\)-bases. Let \(U=b_{N,0},\ V_0=b_{4N,4N}\). The algebra is **free** over \(\mathbb Z_2[U,V_0]\) on the \(4N^2\) elements of (4) with \(k<N\) and spare degree \(l=m-n<N\). Indeed subtracting \(N\) from \(l\) or \(k\) removes \(U\) or \(V_0\) exactly, including the power of 2. Every index has exactly one such reduction. In a fixed degree, different expressions have different pole orders unless all their indices agree. This proves independence as well as finite generation. For \(E_2,E_3\), use \(d^k z^j\) with \(n=2k+3j,\ j\le1\), periods \(N\) in \(l,k\), and \(V_0=b_{2N,2N}\). The same proof gives free ranks \(2N^2\), respectively 32 and 72.

In the following table **each ordered pair is the actual element \(b_{m,n}\) of (4)**. Variables occur in the displayed order starting with index zero.

| Curve | Minimal homogeneous \(\mathbb Z_2\)-algebra generators \((m,n)\) |
|---|---|
| \(E_1\) | \((1,0),(2,2),(3,3),(4,2),(4,4),(5,5),(6,3),(6,6),(7,4),(7,7),(8,8),(9,9),(10,10),(12,11),(13,12),(19,19),(20,20),(31,31),(32,32)\) |
| \(E_0\) | \((1,0),(2,0),(2,2),(3,0),(3,3),(4,3),(4,4),(5,3),(5,4),(6,4),(7,7),(8,8)\) |
| \(E_*\) | \((1,0),(2,2),(3,3),(4,2),(4,4),(6,5),(7,6),(9,9),(10,10),(22,19),(23,20),(25,23),(26,24),(28,27),(29,28),(31,31),(32,32)\) |

**Structure constants.** In a product of the basis elements, multiply the functions and eliminate \(z^2\) first and then \(d^2\), using this table recursively. All rational denominators in it are odd.

| Curve | \(d^2\) | \(z^2\) |
|---|---|---|
| \(E_1\) | \((h+8d-2)/3\) | \(dh/3-4d^2/3+4d/3-2dz\) |
| \(E_0\) | \(h-2\) | \(dh-4d\) |
| \(E_*\) | \(h-2d-2\) | \(dh-3h+6d+8-2dz\) |

If the coefficient at order \(j\) in the unscaled reduction is \(c_j\), put
\[
 H_j(g;m,n)=2^{e(a,p)+e(m,n)-e(a+m,j)}c_j,\qquad g=(a,p).
\]
These are in \(\mathbb Z_{(2)}\) by (4) and multiplication of admissible sections. In each degree \(m\le5N\), form over \(\mathbb F_2\) the span of all columns of \(b_g b_{m-a,q}\) for the previously selected \(g,\ a<m\). In increasing pole order adjoin each unit basis column that increases the rank. This gives exactly the displayed lists by binary elimination. The verifier carries out all degrees, all product columns and every proposed pivot. Induction on degree and Nakayama show that the selected lifts generate through degree \(5N\), which contains the two periods and the entire free-module basis. The omitted-product quotient is \((R_+/(2R_++R_+^2))_m\). Its dimension in each degree is a lower bound on every homogeneous generating set. This proves minimality. The same quotient bounds the total number even for arbitrary algebra generators after subtracting their degree-zero terms.

**Defining relations on these very variables.** The indexed relations below give one equation for each generator and each member of the free-module basis. This form permits exact reproduction without a large printed Gröbner basis. In the polynomial ring \(\mathbb Z_2[X_g]\) define the following auxiliary *polynomials* \(\Phi_{m,n}\). Put \(\Phi_{0,0}=1\). For \(1\le m\le5N\), enumerate the columns \((H_j(g;m-a,q))_j\), first in the displayed generator order \(g=(a,p)\) with \(a\le m\), then in increasing \(q\) of degree \(m-a\). Retain the first columns that increase rank modulo 2. Let \(C_m\) be the resulting square matrix with rows in increasing pole order. Its determinant is odd by the previous calculation. If the column vector of selected products \(X_g\Phi_{m-a,q}\) is \(L_m\), set \((\Phi_{m,n})_n=(C_m^{\mathsf t})^{-1}L_m\). This is an explicit adjugate divided by an odd scalar. The image of \(\Phi_{m,n}\) is \(b_{m,n}\).

For an index \((M,j)\), write \(j=2i+3z+4k\), \(k=Nv+k_0,\ M-j=Nu+l_0\), with the two remainders between 0 and \(N-1\). Set \(j_0=2i+3z+4k_0\) and
\[
 \Psi_{M,j}=\Phi_{N,0}^{\,u}\Phi_{4N,4N}^{\,v}\Phi_{j_0+l_0,j_0}.
\]
The promised polynomials generating the ideal of defining relations are
\[
 \boxed{\quad X_g\Phi_{m,n}-\sum_j H_j(g;m,n)\Psi_{m+a,j}
      \qquad(g=(a,p)\text{ in its displayed row},\ k<N,\ m-n<N).\quad}       \tag{5}
\]
Here \(n,m\) range over the free-module basis in (4). For instance, on \(E_0\) the total degree-two constants give the relation \(X_{(1,0)}^2=2X_{(2,0)}\) since \(b_{1,0}=4T\) and \(b_{2,0}=8T^2\). Formula (5) gives the full ideal over the DVR, including all 2-primary information. Indeed the quotient is generated as a module over the polynomials in the two period lifts by the finite \(\Phi\)-basis, by reduction after multiplying by one variable at a time. Its surjection onto the actual ring sends these module generators to a free basis over two algebraically independent periods. A linear combination in the kernel therefore has every coefficient polynomial zero. This proves injectivity.

The verifier’s `--presentation E0`, `--presentation E1` and `--presentation Estar` emit (5) as exact JSON straight-line expressions on the minimal variables. Each lift column gives the generator index, smaller basis index and sparse rational normal-coordinate vector. Each relation gives the generator index and module-basis index followed by the terms \((H_j,u,v,j_0+l_0,j_0)\). The respective relation counts are \(768,4864,4352\). Redundant zero relations are harmless.

## 8. The horizontal obstruction and the universal assertion

Let \(K/\mathbb Q_p\) be finite with uniformizer \(\pi\), \(C/K\) smooth, projective and geometrically integral, \(P\) rational, and \(D\) a nonzero rational \(K\)-derivation. The definition using \(a_v\) requires \(D\ne0\). For each closed point \(Q\) of the generic curve, put \(b_Q=\operatorname{ord}_Q(Dt)\) for any local uniformizer \(t\). This is the order of the vector field there. The lowest horizontal log gain is exactly \(b_Q-1\). Indeed \(dt\) is a local frame by smoothness and residue separability, and the logarithmic derivative of a function has at most a simple pole in this frame. The choice \(t\) attains the bound.

For every degree there is an exact generic-fibre formula
\[
 R_{\log,m}[1/\pi]/T^m
 =\{f\in H^0(C,\mathcal O(mP)):\ 
           \operatorname{ord}_Q f\ge m(b_Q-1)\ \text{for every closed }Q\}.   \tag{6}
\]
Here division by \(T^m\) means taking coefficients. Necessity follows by composing the \(Q\)-order with the valuation of its finite \(p\)-adic residue field. This valuation has the required restriction to \(K\), and a scalar power of \(\pi\) cannot repair a failure in its first ordered component.

For sufficiency, fix a nonzero \(f\) on the right. Choose one rational \(u_0\) with \(Du_0\ne0\). Only finitely many horizontal primes violate \(\operatorname{ord}_Q f\ge m\operatorname{ord}_Q(Du_0/u_0)\). At each, adjoin a rational local parameter as another witness. The minimum of this finite family now works horizontally everywhere. On any normal proper model take the normalized blowup principalizing the fractional ideal generated by \((Du_i/u_i)^m\). The generic curve is unchanged since its ideals are locally principal. The invertible ideal on the new model satisfies the desired horizontal divisor inequalities. There are finitely many vertical primes, so some \(\pi^N f\) meets all of their inequalities too. Normality gives membership locally in the invertible ideal, and properness gives a centre for every valuation over the place. At that centre divide by a least-valued generator. This proves (6).

Equivalently the generic coefficient divisor has coefficient \(\min(\mathbf 1_{Q=P},1-b_Q)\) at \(Q\). Only finitely many coefficients are nonzero. In particular the **exact obstruction to retaining the prescribed generic section spaces in all degrees** is \(b_P\ge1\) or \(b_Q\ge2\) for some \(Q\ne P\). Sufficiency of the opposite inequalities for retaining those spaces follows directly from (6). For necessity one can use a constant away from \(P\), or a section with a pole of exact order \(m\) at \(P\) for \(m\ge2g\). On every finite normal proper model, the ring defined by \(\bar P-\sum a_i V_i\) has the entire prescribed generic section space after inversion: for any such section finitely many vertical deficits can be cleared by one power of \(\pi\). Thus a failure of (6) to span that space proves impossibility for **every** finite model in the question.

**Exact counterexample.** Take \(C=\mathbb P^1_K,\ P=\infty,\ D=x^2\,d/dx\). At \(Q=0\) the horizontal minimum is 1. A polynomial of degree at most \(m\) must therefore be \(a x^m\). Conversely \(u=x\) gives \(Du/u=x\), hence every \(a\in\mathcal O_K\) works. At the ordinary Gauss divisor all \(D\)-log gains are nonnegative by Gauss differentiation, while \(x\) has value zero. It forces \(a\) integral. Thus \(R_{\log}=\mathcal O_K[xT]\) exactly. Its generic rank in degree \(m>0\) is 1. The proposed model ring has rank \(m+1\). This is a horizontal obstruction even though the actual ring is finitely generated. It settles the universal quantifier for arbitrary \(D\). For horizontally compatible data, (6) removes this obstruction. A uniform finite-model theorem for that smaller class is a further question.

**A positive case for other curves.** Suppose \(b_P\le0\) and all other \(b_Q\le1\). Suppose that a proper regular split semistable model has a disjoint boundary of smooth horizontal sections containing \(P\) and all horizontal zeros of \(D\), and admits local étale coordinate maps with rational parameters at its smooth points and nodes \(xy=\pi\). Then this model works in all degrees. The relative dualizing line twisted by the marked sections has local frames \(dt\) at smooth unmarked points, \(dt/t\) at a section, and \(dx/x=-dy/y\) at a node. Contract with \(D\) to obtain an invertible fractional ideal. At a generic vertical point the fibre is smooth of multiplicity one. Writing any rational function as \(\pi^a\) times a DVR unit proves its log derivative belongs to the ideal, and a smooth relative parameter, translated to be a unit if needed, attains the generating order. The ideal is thus calibrated at every vertical component. Horizontally its order at a marked point is \(b_Q-1\), and elsewhere it is \(b_Q\le0\). The pole budget and the vertical tests therefore place every candidate section in the \(m\)-th power of the ideal by normality. Locally each contracted frame is a logarithmic derivative or its regular multiple, since \(dt=t\,d\log t\). At every valuation centre this gives the required witness. This proves the assertion on the stated semistable class.

## List A · Remaining mathematical questions

1. Determine each \(E_1\) defect from dimension four onward, including whether it ever vanishes and the value of the limiting **total** defect. The first three exact costs and the limit of the **per-factor** cost leave these questions open.
2. With \(b_P\le0,\ b_Q\le1\) elsewhere, characterize finite vertical determination for arbitrary curves. Formula (6) decides generic rank. The five models in §6 also decide every integral degree on those curves.
3. Relate the fixed-field local computations to a global implication among the unmodified archive statements. No common foundational definition of the integers for all 41 files follows from these local theorems.

## List B · Load-bearing results for independent verification

1. \(E_0^2=11/6,\ E_3^2=7/6\). Check the \(C=5/2\) witness \(b/(4q)\) and the two nonsquare residue calculations.
2. \(E_1^3=27/16\). Check the conditional area bound (3), the strict Vandermonde comparison, and the final \(21/16\) quadratic value.
3. Three retained points suffice to descend product witnesses. Check the affine two-point subtraction, padding, and restriction of the good-product Gauss divisor.
4. The five finite normalizations have one vertical prime each. Check total indices and the conversion from normalized slope to integer divisor order.
5. Minimal generator counts are \(19,12,17\) for \(E_1,E_0,E_*\). Check the odd-determinant basis lifts and the free-module proof of (5).
6. Formula (6) gives the horizontal generic-fibre obstruction. The projective-line example has the explicit full ring \(\mathcal O_K[xT]\).

## Verification and custody receipts

The verifier used CPython 3.14.6 and SymPy 1.14.0. The TAR is 346,624 bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. All 41 regular Lean members (314,896 source bytes) matched the files on disk and their Git blobs at `a15c693ba99581e811264407d3db72563e5b175f`. The shared checkout advanced to `4c917bcd3973ac34be3dabdca4cf67d38e8028c0` during the work. The verifier addressed the original pin explicitly and checked the supplemental report bytes.

| Research input | SHA-256 |
|---|---|
| Prior square and mixed determinant | `a7daa7dbff596d72bd3efa213d61790ba1d2698fab80a4924c552e5acdd407b7` |
| Graded pole lattice | `9e3fd6352fd27eca89db023c054c9e19e48f9ecfe8dde7eaffbc1329c6386d54` |
| Carbon’s cross-family audit | `d1cac6cb8bca9b67da070b3f57c3abdbadc007e66ecf52ead103662c54bb6152` |
| Gate C ledger as supplied in the shared checkout | `8372b7a1576b517c37551d2f2f63213db348023d316ebf1f879ee668e6449b54` |

Run the [verifier](../checks/astra_w17_dimd_subadditivity_and_rlog_model_check.py) with `uv run --offline --with sympy python3 -B attacks/checks/astra_w17_dimd_subadditivity_and_rlog_model_check.py --selftest --checkpoint "$checkpoint"`. Add `--resume` to recheck custody and reuse the completed stages. Each stage has a 15-second real-time alarm. The exact polynomial identities, 71 ordered-group affine implications, 12 weighted initial equations, finite residue calculations, column reductions and relation circuits complement the field-theoretic proofs above. The 12 mutation controls include reduced target bounds, a reversed minor term, a wrong residue normalization, loss of a triangular cancellation, a reversed vertical sign and the deletion of one generator on each presentation.

| Fresh stage | Stage-body nanoseconds |
|---|---:|
| custody | 440627917 |
| identities | 114582708 |
| E0-square | 33906042 |
| E3-square | 7052459 |
| E1-cube | 13447958 |
| lower-towers | 653834 |
| residues | 8960542 |
| descent | 11799083 |
| models | 449084 |
| E1-ring | 52042541 |
| E0-ring | 5048083 |
| Estar-ring | 51297750 |
| mutations | 34357375 |

All 13 stages passed. Total stage-body time was 774,225,376 ns, excluding interpreter startup and checkpoint writes. The resumed run passed, rechecking custody in 400,356,292 ns and reusing the other 12 records. Fresh checkpoint SHA-256 `00135b5c96c3688ff925e241c446142604c41454d06de2fe43c4e013ce0fa8bf`. Resumed checkpoint SHA-256 `31b11b36d192a255f8a62f853e3bda2e2213892e01ff1efbdd205e0a43755c22`.

The verifier is 24,174 bytes and 570 lines, SHA-256 `525ce58af85f4aa3c4bda6d92051e36a2fc58c63ab177d880a73c0a48e34f43a`. The exact relation circuits below were also emitted through the command-line entry point. Their digests cover compact sorted-key JSON without its output newline.

| Circuit | Variables | Indexed relations | SHA-256 |
|---|---:|---:|---|
| E1 | 19 | 4864 | `f0d31df79991edc880740d9f9337eebc6b47a691c5e2efd12029fa73d1007251` |
| E0 | 12 | 768 | `a61669a4b5074d75a8a05ec4496ffe75eace13cefad5b2079a278de1007f647a` |
| Estar | 17 | 4352 | `4a70d941fdd1092c00df41601d144af331e51895d1ac09814de514e3bf926538` |
