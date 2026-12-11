# Dyadic logarithmic 2-forms on two abelian surfaces, the geometric archive, and the Pair 1 intercept

Wave 17, Phase IV, Lane 2. Research pin `b187548f87f52ae059fe5f1cb30c010c8abd6803`. The two curve labels throughout are \(E_1:y^2=x^3-x\) and \(E_0:y^2=x^3-2x\). All local numerical weights have \(v_2(2)=1\).

## Executive summary

**Mixed rational functions strictly lower both product thresholds.** For the base-field, all-valuations determinant condition in the question, the exact answers are \(5/4\) on \(E_1^2\) and \(27/16\) on \(E_1\times E_0\). In both cases a finite cover works in every ordered value group, and one rank-one valuation bounds the determinant of **every** pair of rational functions. The matching valuations occur away from the simultaneous one-curve maxima. A composite valuation cannot increase either answer.

| Surface and canonical frame \(\Omega=\omega_1\wedge\omega_2\) | Sum of curve slopes | Exact surface slope | First \(m\) with \(I_1^{\otimes m}\subsetneq I_m\) |
|---|---:|---:|---:|
| \(E_1\times E_1\) | \(7/4\) | \(5/4\) | \(2\) |
| \(E_1\times E_0\) | \(17/8\) | \(27/16\) | \(4\) |

**The source attribution changes the interpretation.** The tar, Git tree at the pin and working source agree on all 41 files. There is no `AbsoluteShtukas.lean` or `BMY.lean`. The BMY source is `BogomolovMiyaokaYau.lean`. The exact Lane E slice consists of the two abelian height files and the two Zilber–Pink files. The closest vertical determinant predicate is `LangSilvermanConjecture.Arithmetic.AbelianHeights.InLogLattice`. The stated surface condition is a natural fixed-field graded extension. `Semiabelian.StableHeightWith` in the height file and the horizontal Bombieri–Lang predicates have different quantifiers. Section 5 gives literal examples and a precise obstruction to forgetting Frobenius. [Source inventory](../checks/astra_w17_higherdim_shtukas_and_pair1_check.py#L52-L106)

**For Pair 1, the factor \([F:\mathbb Q]\) survives every splitting tower and tensor power.** An exact countermodel to the scalar comparison rules works simultaneously over all number fields, extensions, diagonal indices and tensor degrees. It even has attained least heights and a zero-error forward evaluation comparison. This answers the formal scaling question in alternative (b). The archive fixes `diffHeight` and `CanonicalLe`, so the countermodel leaves the implication between the unmodified arithmetic propositions open. [Native bound and least height](../../statements_only/statements_only/SharpMordellConjecture.lean#L727-L764) · [Receiver](../../statements_only/statements_only/SharpMordellConjecture.lean#L578-L594)

## Gate C strength ledger

Every proof below belongs to its indicated row, including the local lemmas and arithmetic examples. **U** means unconditional `ZFC =>` the stated auxiliary theorem, or the stated conditional implication as a whole. **N** means *narrow class impossibility*, with the excluded construction specified in the row. Each symbol applies separately against its column. No row establishes a converse to an anchor or logical independence of the anchor statements. A is the printed `AbcInequalityRationals`, D is Wave 1 Axiom D for Frey modular degrees, R is `ExtendedRiemannHypothesis`, H is `ArtinHolomorphy` and Z is `DedekindConjecture`. [Gate C source at `208f74c`](../../STRENGTH_LEDGER.md#L3-L21)

| Claim | A | D | R | H | Z |
|---|---|---|---|---|---|
| U1. Rank-one top-line reduction and the two sharp surface lattices, §§1–4 | U | U | U | U | U |
| N1. Tensor-additive prediction from the two one-curve slopes and fixed tensor power of the scalar degree-one lattice, §§2–4 | N | N | N | N | N |
| U2. Source census, realizations of the top-form and period predicates, and the regular/logarithmic test, §§1 and 5 | U | U | U | U | U |
| N2. Reconstruction through forgetting the Frobenius map, marked point, or orientation as specified in §5 | N | N | N | N | N |
| U3. Exact tower and tensor scaling for the native line height, §6 | U | U | U | U | U |
| N3. Pure scalar transfer using absolute/relative degrees, least bounds, covariances and the one-sided comparison, §6 | N | N | N | N | N |

## 1. The predicate and the one-variable input

Let \(k=\mathbb Q_2\), let \(K=k(S)\), and write \(df=D_1f\,\omega_1+D_2f\,\omega_2\). For \(f,g\ne0\), set \(J(f,g)=D_1fD_2g-D_2fD_1g\). At a valuation \(w\) with \(W\cap k=\mathbb Z_2\), a witness has \(J\ne0\) and cost
\[
                 L_w(f,g)=w(J(f,g))-w(f)-w(g).
\]
The local condition for \(a\Omega^{\otimes m}\), \(a\ne0,\ m>0\), is \(w(a)\ge mL_w(f,g)\) for some such pair. This follows directly by dividing by the chosen tensor of logarithmic wedges. Nonzero witnesses are units of **the field**. A requirement that they be units of \(W\) is a different restriction. In every comparison below, a rational constant \(b\) in a weight expression means \(b\,w(2)\) in the divisible hull of the ordered value group. This convention handles arbitrary rank without dividing by a possibly non-cofinal group element.

**U1, finite sums.** In a one-dimensional top exterior power, write each nonzero logarithmic wedge as \(j\Omega\). In any finite \(W\)-linear sum of products of \(m\) such coefficients, the valuation is at least \(m\) times the smallest value among the individual nonzero factors in the nonzero summands. Dividing by the \(m\)-th power of a factor realizing that minimum gives a coefficient in \(W\). The reverse inclusion uses a one-term sum. The same argument works under a fixed local restriction on the allowed factors. It requires neither a least value for the whole infinite generating set nor discreteness. This explains precisely the algebra shared with the degree-one span in `InLogLattice` and the tensor expression in `IsLogOn`. [Degree-one span](../../statements_only/statements_only/LangSilvermanConjecture.lean#L53-L58) · [Boundary and pluri-wedge](../../statements_only/statements_only/BombieriLangHeights.lean#L257-L267)

Here are the scalar inequalities used from the curve proofs. On \(E_1\) put \(d=x+1,\ z=y-d,\ h=3d^2-8d+2\), \(Y=d+z\), and \(\Phi(d)=d^3-4d^2+2d\). Then
\[
 z^2+2dz=\Phi(d),\qquad Dd=2Y,\qquad Dz=h-2z,\qquad Dh=(12d-16)Y .
\]
The cheaper of \(z,h\) has log cost \(R_1\le7/8\). If \(w(d)\ne1/2\), then \(R_1\le1/4\). If \(w(d)=1/2\), then \(c=w(h)\ge1,\ w(Y)=1/2\). For \(1\le c\le2\), \(R_1\le c/2-1/4\), including the tie \(c=2\). For \(c>2\), \(w(z)=5/4\). These assertions follow from \(z^2+2dz=d(h-4d+4)/3\) by comparing the quadratic terms. [Six curve cases](astra_w17_polewindow_graded_lattice.md#L122-L151)

On \(E_0\) write \(q=x,\ v=y,\ u=v/2,\ H=q^2+2,\ B_0=3H-8\). Then \(D_0q=4u,\ D_0u=B_0/2,\ D_0H=8qu\). The functions \(-q/v,H\) give \(R_0=\min(w(H)-w(v),\,2+w(q)+w(v)-w(H))\le5/4\). For \(w(q)\ne1/2\) this is at most \(1/4\). If \(w(q)=1/2\) and \(w(H)\le2\), it is at most \(3/4\). Otherwise \(w(v)=5/4\), and \(R_0=5/4-|w(H)-5/2|\). These follow from \(v^2=q(H-4)\). A witness in each factor gives the sum of their costs, since the cross derivatives vanish. Unrestricted witnesses require the following analysis. [Six cases for the specified \(E_0\)](../wave-16/astra_w16_audit_6p4_duality_and_z5.md#L127-L155)

## 2. The square has slope \(5/4\)

**U1, upper cover.** Give the second copy subscripts 2, the first subscripts 1. Put \(r=d_2-d_1,\ s=z_2-z_1,\ t=w(r)\), and \(c_i=w(h_i)\). A split witness suffices if either \(w(d_i)\ne1/2\), since \(1/4+7/8<5/4\). Otherwise \(w(Y_i)=1/2\). Put \(c=\min(c_1,c_2)\). The identity \(h_2-h_1=(6d_1-8)r+3r^2\) implies \(t\ge\min(c/2,3/2)\). Indeed for \(t<3/2\) its right side has unique least term \(3r^2\).

If \(c\le2\), use a curve witness from the factor with value \(c\) and \(r\) on the other differential direction. The cost is at most \(c/2-1/4+3/2-t\le5/4\). If \(t\ge9/8\), the same pair costs at most \(7/8+3/2-t\le5/4\). It remains to cover \(c>2,\ 1<t<9/8\). Here use \(r,s\) together. Subtraction of the two curve equations gives
\[
 s^2+2(Y_1+r)s=(h_1-2z_1)r+(3d_1-4)r^2+r^3.
\]
The unique least term on the right has value \(1/2+2t\), and the linear coefficient on the left has value \(3/2>1/4+t\). Hence \(w(s)=1/4+t\). Also \(D_2z_2-D_1z_1=3r^2+(6d_1-8)r-2s\) has value \(2t\). In \(J(r,s)=\pm2(Y_1(D_2z_2-D_1z_1)-(Y_2-Y_1)D_1z_1)\), the second term inside the parentheses has value \(>2+t>1/2+2t\), and the first has value \(1/2+2t\). Thus \(L_w(r,s)=3/2+2t-t-(1/4+t)=5/4\). This gives rational functions even at comparisons infinitesimally close to a boundary. [Polynomial and ordered-group checks](../checks/astra_w17_higherdim_shtukas_and_pair1_check.py#L113-L197)

**U1, lower valuation.** On \(k(T)\) take ordinary dyadic Gauss, where \(T=h_1/4\), and extend to \(k(E_1)\). The quadratic equations give \(w(d_1)=1/2,\ w(z_1)=5/4\). In the second equation the factor \(T+1-d_1\) has nonzero residue. The four spanning elements \(1,d_1,z_1,d_1z_1\) have distinct weights modulo \(\mathbb Z\). Thus they are an orthogonal basis, the value group is \(\tfrac14\mathbb Z\) and the residue field is \(\mathbb F_2(\bar T)\). Extend by Gauss in \(U=r/2\), of weight zero with new independent residue. Then \(w(h_2)\ge2\), \(w(s)=5/4\) by the subtracted equation, and
\[
                \overline{(s/z_1)^2}=\bar U^2/(\bar T+1).
\]
Indeed the leading constants are \(3d_1r^2\) and \(4d_1(T+1-d_1)/3\). The simple pole at \(\bar T+1=0\) makes the ratio a nonsquare in \(\mathbb F_2(\bar T,\bar U)\). The remaining extension is at most quadratic. Thus \(1,s\) is an orthogonal basis over \(k(E_1)(r)\), even though their value cosets coincide. The residue degree also proves the existence of the claimed function-field realization for any prolongation.

Use the two derivations \(A=D_1+(Y_1/Y_2)D_2,\ B=D_2\), whose determinant against \(D_1,D_2\) is one. The ratio \(Y_1/Y_2\) is a unit, and \(Ar=0\). For \(A\), the gains \(w(Af)-w(f)\) on \(h_1,d_1,z_1,s\) are at least \(1,1,3/4,3/4\). For \(s\) this uses \(w(D_i z_i)\ge2\). For \(B\) the nonconstant tests are \(r,s\), with gains at least \(1/2,3/4\). Zero derivatives have infinite gain. In a rational Gauss subfield these bounds extend to all polynomials by the monomial minimum and the product rule, and to fractions by the quotient rule. In an orthogonal basis they extend to every sum of basis multiples by the same minimum argument. Apply this successively to the two towers above. Every \(A\)-log derivative therefore has value at least \(3/4\) and every \(B\)-log derivative at least \(1/2\). The determinant of any two logarithmic derivatives has value at least \(5/4\). Equality here is already attained by \(z_1,r\).

## 3. The mixed surface has slope \(27/16\)

**U1, upper cover.** Use \(d,z,Y,h\) from \(E_1\) and \(q,v,u,H,B_0\) from \(E_0\). Write \(D\) for differentiation in \(E_1\) and \(D_0\) for differentiation in \(E_0\). It suffices to consider \(w(d)=w(q)=1/2,\ w(h)>1,\ w(H)=5/2+\delta>2\), with \(|\delta|<7/16\). All excluded cases follow from the explicit split costs in §1, including \(w(h)=1\). Set
\[
 r=d-q,\quad t=w(r),\quad Z=z-u r,\quad
 a=3q-4-2u-u^2,\quad b=3q^2-8q+2-2qu,\quad c_0=qH-4q^2.
\]
Here \(w(u)=1/4,\ w(Y)=1/2\), and \(t>1/2\) because the residue of \((d/q)^2\) is 1 in characteristic 2. Use the split \(E_0\) witness of cost \(R_0=5/4-|\delta|\) with \(r\) whenever \(t\ge17/16-|\delta|\). Its second contribution is \(w(Dr/r)=3/2-t\). For \(t<1\), \(w(h)=2t\) by expanding \(h(q+r)\), since \(w(h(q))=2\). Thus an ordinary split pair suffices whenever \(t<1\) and \(t\le11/16+|\delta|\). These tests cover everything outside
\[
         |\delta|<3/16,\qquad 11/16+|\delta|<t<17/16-|\delta|.              \tag{1}
\]
In particular if \(|\delta|\ge3/16\), failing the deep test forces \(t<1\). If \(|\delta|<3/16\), \(11/16+|\delta|<1\).

The mixed equation and its first derivative are
\[
 \begin{split}
 Z^2+2(q+(1+u)r)Z &= r^3+ar^2+br+c_0,\\
 P:=DZ &=3r^2+2ar+b-2(1+u)Z,\\
 Z^2+2qZ&=rP-2r^3-ar^2+c_0.                                             \tag{2}
 \end{split}
\]
Use \(u^2=qH/4-q\). In (1), \(w(a)=1+\delta,\ w(b)=7/4,\ w(c_0)\ge3+\min(\delta,0)\). The linear coefficients in the first and last quadratics have value \(3/2\). A relation \(V^2+lV=R\) always implies \(w(V)\ge\min(w(l),w(R)/2)\). Consequently \(M=w(Z)\) satisfies
\[
 M\ge\min\{3/2,\,3t/2,\,t+(1+\delta)/2,\,7/8+t/2,\,3/2+\min(\delta,0)/2\}>1.       \tag{3}
\]
For \(t\ne7/8\), \(p=w(P)=\min(2t,7/4)\) by the unique least term in (2). Subtracting each of the five lower bounds inside the minimum in (3) from \(p\) gives at most \(7/16+|\delta|\). For the first and last terms use \(p\le7/4\). For the three middle terms the maxima occur at \(t=7/8\), giving \(7/16,\ 3/8-\delta/2,\ 7/16\). Thus the \(E_0\) witness together with \(Z\) costs at most \(27/16\). [Exact affine inequality certificates](../checks/astra_w17_higherdim_shtukas_and_pair1_check.py#L200-L234)

**The tie \(t=7/8\).** Put \(p=7/4+k\), \(k\ge0\). The last equation in (2) improves (3) to
\[
           M\ge\min(21/16+k/2,\ 11/8+\delta/2).                           \tag{4}
\]
The competing bounds \(3/2,\ (1+3t)/2,\ (3+\min(\delta,0))/2\) are all at least its second term in (1). Also \(D_0r=-4u,\ D_0 Z=-(B_0/2)r+4u^2\), with the last two terms of weights \(19/8+\delta,\ 5/2\). The \(E_0\) witness with \(Z\) costs \(3-|\delta|+k-M\). The following choices cover the tie except for the explicitly treated face \(\delta=1/8\).

| Region | Pair and upper cost | Reason from (4) |
|---|---|---|
| \(\delta\le0\) | \(r,Z\), cost \(3+\delta-M\) | \(M\ge21/16+\delta\) |
| \(0<\delta<1/8,\ k\ge2\delta\) | \(r,Z\), cost \(3+\delta-M\) | \(M\ge21/16+\delta\) |
| \(0<\delta\le1/8,\ k\le2\delta\) | \(E_0\) witness, \(Z\) | \(M\ge21/16+k-\delta\) |
| \(1/8\le\delta<3/16,\ k\le1/4\) | \(E_0\) witness, \(Z\) | \(M\ge21/16+k-\delta\) |
| \(1/8<\delta<3/16,\ k\ge1/4\) | \(r,Z\), cost \(25/8-M\) | \(M\ge23/16\) |

In the first two rows the two terms of \(J(r,Z)\) have weights \(31/8+\delta<4\) and \(4+k\). In the last row the weights are \(4<4+k\). These strict comparisons give the required upper estimates on a determinant. Merely taking the minimum at equality would give a lower estimate.

**The simultaneous tie.** Suppose \(\delta=1/8,\ k>1/4\), so \(M\ge23/16\). Define functions of \(E_0\) by
\[
 \lambda=8u^2/B_0,\qquad c_*=q+\lambda,\qquad \mu=D_0c_*/D_0u,
 \qquad r'=d-c_* .
\]
Then \(w(\lambda)=7/8,\ D_0Z=-(D_0u)r'\), and \(w(r')=7/8+\ell,\ \ell\ge0\). If \(\ell=0\), \(J(r,Z)\) has value 4 by a unique minimum, giving the last-row bound. If \(\ell\ge1/16\), take the \(E_0\) witness and \(r'\). Their cost is at most \(9/8+3/2-15/16=27/16\).

For \(0<\ell<1/16\), \(w(D_0u)=13/8,\ w(D_0c_*)=2,\ w(\mu)=3/8,\ w(D_0\mu)\ge3/2\). To verify the last three claims, \(q,u,B_0\) have log gains \(7/4,11/8,9/8\) under \(D_0\). In \(D_0\lambda=\lambda(2D_0u/u-D_0B_0/B_0)\) the second term gives the unique minimum. In \(D_0c_*=4u+D_0\lambda\) this minimum survives. Expanding \(\mu\) with \(D_0u=B_0/2,\ D_0B_0=24qu\) gives Laurent monomials in \(q,u,B_0\), each of weight at least \(3/8\). Differentiating each gives the gain at least \(9/8\) needed for \(D_0\mu\).

The two terms of \(J(r',Z)\) have values \(4+\ell\) and \(15/4+k\). If they differ, its cost is at most \(4+\ell-(7/8+\ell)-M\le27/16\). At \(k=1/4+\ell\) put
\[
 U=(h-2z)/(2Y),\qquad e=U-u,\qquad f=r'-\mu e .
\]
Here \(DZ=2Y e,\ w(e)=1/2+\ell,\ w(U)=1/4,\ w(f)\ge7/8+\ell\). Differentiating the first-curve tangent gives \(DU=6d-8-4U-2U^2\), of value at least \(3/2\). Hence \(w(Df)=w(2Y-\mu DU)=3/2\). By the definition of \(\mu\), \(D_0f=-(D_0\mu)e\) has value at least \(2+\ell\). In \(J(f,Z)\) the two term values are \(4+\ell\) and at least \(4+2\ell\). The strict gap proves \(L_w(f,Z)\le27/16\). This also proves \(f\ne0\). All the upper witnesses in this section are fixed rational functions of the two curves. The comparisons include value-group elements infinitesimally above or below the indicated rationals. [Exact derivative identities](../checks/astra_w17_higherdim_shtukas_and_pair1_check.py#L113-L147)

**U1, matching mixed valuation.** On \(k(T)\), \(T=H/(4q)\), take ordinary dyadic Gauss. Extend to \(k(E_0)\). The relations \(q^2-4Tq+2=0,\ v^2=4q(Tq-1)\) give \(w(q)=1/2,\ w(v)=5/4\). The four distinct cosets for \(1,q,v,qv\) exhaust the degree, giving an orthogonal basis, residue field \(\mathbb F_2(\bar T)\), and value group \(\tfrac14\mathbb Z\). The identity \(D_0T=v(1-4T^2+Tq)\) and the derivatives of \(q,v\) give \(w(D_0b/b)\ge5/4\) for every \(b\in k(E_0)^\times\). This is the Gauss derivative and orthogonal-basis argument of §2.

Give \(r\) Gauss weight \(7/8\) over this valued field. Here \(\delta=0\). In (2) the terms \(r^3,br\) tie at \(21/8\) and their distinct powers cannot cancel at Gauss. Thus \(w(Z)=21/16\), outside the base group \(\tfrac18\mathbb Z\), and \(1,Z\) is an orthogonal basis of the quadratic extension. In \(P\), the terms \(3r^2,b\) similarly give \(p=7/4\). We have \(w(D_0Z)=19/8\) by the strict minimum, and \(w(Dr)=3/2,\ w(D_0r)=9/4\).

Set \(A=D,\ B=D_0-(D_0Z/P)D\). On \(k(E_0)\), \(A=0\) and \(B=D_0\). For \(A\), the gains on \(r,Z\) are \(5/8,7/16\). For \(B\), \(BZ=0\), and \(w(Br)\ge\min(9/4,5/8+3/2)=17/8\), giving gain at least \(5/4\). Gauss and the orthogonal basis extend these gains to **every rational function**. The triangular change preserves the determinant. Therefore \(L_w(f,g)\ge7/16+5/4=27/16\) for every nonzero logarithmic wedge. At this valuation \(T,Z\) attains the bound. The new transcendental Gauss residue and finite prolongation in each lower construction give rank one and residual transcendence degree two. [Weights and negative controls](../checks/astra_w17_higherdim_shtukas_and_pair1_check.py#L236-L289)

**U1 and N1, split witnesses and higher rank.** The split-only optimum really is the sum in the executive table. Take the simultaneous weighted Gauss valuation on two algebraically independent parameters. For the square use \(h_1,h_2\) of weight \(17/8\) each. For the mixed surface use \(h_1\) of weight \(17/8\) and \(T=H/(4q)\) of weight zero. Extend this single valuation to the finite product function-field extension. Its restriction to each one-variable rational subfield is precisely the prescribed Gauss valuation. At every prolongation over \(h_i\), the two successive quadratic residue extensions in the one-curve proof force every logarithmic gain on \(k(E_1)\) to be at least \(7/8\). The distinct-coset proof over \(k(T)\) similarly forces \(5/4\) on \(k(E_0)\). Thus every nonzero split minor costs at least the sum there. A finite tensor basis over the two-variable Gauss field need not be orthogonal. Our surface lower proofs establish the required orthogonality in different coordinates.

A naive pair of independent lexicographic valuations would give different values to \(2\otimes1=1\otimes2\). Genuine rank-two examples are obtained by refining either lower valuation by a nontrivial valuation of its residue function field, for example one above the divisor \(\bar T=0\) on its rational residue subfield. Units of \(\mathbb Z_2\) have residue in \(\mathbb F_2^\times\), so the composite still contracts correctly. At such a refinement equality of first coordinates need not decide a witness. The upper covers work directly in the full ordered group, which resolves that issue. [One-factor residue extensions](astra_w17_polewindow_graded_lattice.md#L147-L151) · [Second-factor Gauss basis](../wave-16/astra_w16_audit_6p4_duality_and_z5.md#L127-L135)

## 4. The graded tensor jump and the actual height models

**U1 and N1.** For both products and every \(m\ge1\),
\[
              I_m=2^{\lceil m\alpha\rceil}\mathbb Z_2\,\Omega^{\otimes m}.
\]
The universal witnesses prove sufficiency even in higher rank. The lower valuation proves necessity, and integrality of the scalar valuation gives the ceiling. Degree zero gives \(\mathbb Z_2\). The first strict inclusion on the square compares \(16\) with \(8\) at \(m=2\). On the mixed surface it compares \(256\) with \(128\) at \(m=4\). At \(m=8\), the two intrinsic exponents are 10 and 14, compared with 16 for both degree-one tensor powers. This is the full graded lattice on the scalar line. On an abelian surface the global regular pluricanonical sections are precisely this line over the ground field, because the invariant frame trivializes the canonical bundle and the proper geometrically integral variety has only constant global functions.

**U2, explicit `TopFormModel`.** Over \(\mathbb Q\) take the affine product ring localized at \(y_1y_2\), coordinates \(x_1,x_2\), and coefficient \(1/(4y_1y_2)\). This is a finitely generated subalgebra with the required fraction field, the coordinates are a transcendence basis, and `formIn` is exactly \(\Omega\). At the complex embedding the squared coefficient fibre sum is the change-of-variables integral of the squared holomorphic volume form, with the common Euclidean normalization. Away from the branch locus it factors into the two one-variable integrals. Branch and deleted divisors have measure zero. Each integral is positive and finite by smoothness, compactness and nonvanishing of the invariant differential. This proves `Regular` for the model. [Model, metric and form](../../statements_only/statements_only/HeightConjecture.lean#L17-L45)

In `HeightConjecture` the local tests are `RegularOn` (sums of wedges of ordinary differentials of ring elements), `IsSmoothPlace` (valuative, essentially finite type and formally smooth), and `smoothMultipliers`. `SmoothModel.multipliers` tests regularity at every model point. `DegreeBelow` combines a fractional ideal norm with the complex integral. `Eventually` quantifies over number-field composita after a finite extension. `StableHeightWith` uses a GLB for the resulting set of degree bounds and an explicit global inequality. In particular the number-field hypotheses in `formIn` and the global height definitions are handled by the rational model above. The \(\mathbb Q_2\) calculation determines a fixed original-field scalar filtration. It supplies no value for the global stable height. [Finite tests](../../statements_only/statements_only/HeightConjecture.lean#L149-L162) · [Degree and extension quantifiers](../../statements_only/statements_only/HeightConjecture.lean#L185-L205) · [Stable bounds and statement](../../statements_only/statements_only/HeightConjecture.lean#L279-L308)

In `LangSilvermanConjecture`, `InLogLattice O c ω` means \(\omega\in c\Lambda_O\) for the \(O\)-span of top wedges of field-unit logarithmic differentials. In the multiplier convention of this report the argument scaling \(\omega\) is \(c^{-1}\). For \(m=1\) at fixed \(O\) the determinant reduction of §1 applies literally. `finLogNorm` takes an infimum over constant extensions and composita, a supremum over valuation rings with the correct contraction **and** a cofinality condition \(O[1/p]=K'\), then an infimum of normalized values. The two rank-one witnesses satisfy cofinality. The surface cover is stronger in its domain of valuations. Neither that infimum over extensions nor the global `relFaltingsHeight` is computed by the scalar exponent. [Vertical log lattice and norm](../../statements_only/statements_only/LangSilvermanConjecture.lean#L53-L91)

In `BombieriLangHeights`, `PluriForm` is the right tensor of exterior powers. `logJacobian` is exactly the determinant of logarithmic derivatives in a derivation basis. `IsLogForm` also imposes chart regularity and `UnitOff`. `IsDivisorialForm` has a single tuple with a nonzero determinant, a power and a valuation-ring inequality. Its rings contain **all of \(\mathbb Q\)**, carry the divisorial residue test, and impose unit conditions away from the boundary. The same constants condition appears in `IsLogGeneralType`. Every \(W\) in §§2–3 excludes \(1/2\), which proves the two valuation families are disjoint. A constant nonzero power of 2 is a unit at every horizontal test, so that family alone cannot distinguish any two such scalar multiples. Finally, `SharpMordellConjecture.IsIntegralForm` uses the one-variable Laurent derivative, and `IsLogarithmic` uses powers of one Kähler one-form. Neither definition in that file has a surface top exterior power. [Horizontal divisors and tensor type](../../statements_only/statements_only/BombieriLangHeights.lean#L36-L60) · [Logarithmic Jacobian](../../statements_only/statements_only/BombieriLangHeights.lean#L93-L105) · [Divisorial form](../../statements_only/statements_only/BombieriLangHeights.lean#L156-L159) · [Boundary](../../statements_only/statements_only/BombieriLangHeights.lean#L257-L267) · [Laurent test](../../statements_only/statements_only/SharpMordellConjecture.lean#L88-L93) · [Intrinsic curve test](../../statements_only/statements_only/SharpMordellConjecture.lean#L405-L414)

## 5. What the geometric pillar actually specifies

**U2, source result.** All 41 regular tar members have matching pinned blobs and working bytes. No source contains the case-insensitive token `shtuka`. The four archived names below also matched the four staged Lane E sources byte for byte. Lane E describes the four-file slice and the subsequent external leg clue separately. An announcement about absolute shtukas supplies no definition of objects, morphisms, Frobenius, or legs in this archive. [Lane E slice and second-stage clue](../wave-15r/lane_e_triangulation_unblinded_synthesis.md#L16-L39) · [Archive and announcement provenance](../../wiki/pages/00-executive-synthesis.md#L3)

| Actual Lane E file | Core data and endpoint |
|---|---|
| `HeightConjecture.lean` | `TopFormModel` presents the top form and an archimedean metric. Ordinary regularity at smooth places, Néron models, eventual base extension, stable degree, and a sharp global slope appear in the endpoint. [L17–45](../../statements_only/statements_only/HeightConjecture.lean#L17-L45) · [L153–190](../../statements_only/statements_only/HeightConjecture.lean#L153-L190) · [L279–310](../../statements_only/statements_only/HeightConjecture.lean#L279-L310) |
| `LangSilvermanConjecture.lean` | The same presentation has the additional vertical logarithmic wedge span and extension-optimized finite norm. The boundedness predicates also use regular multipliers, canonical point heights and the regulator determinant. Its statement joins `LangSilverman`, `OverGround` and `HeightGap`. [L17–35](../../statements_only/statements_only/LangSilvermanConjecture.lean#L17-L35) · [L53–91](../../statements_only/statements_only/LangSilvermanConjecture.lean#L53-L91) · [L332–342](../../statements_only/statements_only/LangSilvermanConjecture.lean#L332-L342) · [L367–379](../../statements_only/statements_only/LangSilvermanConjecture.lean#L367-L379) |
| `ZilberPinkConjecture.lean` | Integral Lie structure constants satisfy alternation and Jacobi. A real period point satisfies \((\mathrm{ad}\,J)^3=-\mathrm{ad}\,J\) and a Killing-form positivity test. A complex frame, arithmetic subgroup and holomorphic determinant-weight forms define closed sets. Rational Lie subalgebras define special loci, followed by defect, optimality and atypical finiteness. The mixed datum adds a rational weight and unipotent subspace. The endpoint gives pure and mixed effective bounds. [L15–60](../../statements_only/statements_only/ZilberPinkConjecture.lean#L15-L60) · [L75–106](../../statements_only/statements_only/ZilberPinkConjecture.lean#L75-L106) · [L170–191](../../statements_only/statements_only/ZilberPinkConjecture.lean#L170-L191) · [L305–313](../../statements_only/statements_only/ZilberPinkConjecture.lean#L305-L313) |
| `ZilberPinkHeights.lean` | The shared period and frame predicates lead to congruence subgroups, complexity of special loci, bounds on optimal subvarieties, and projective models separating orbits with bounded integral equations. The mixed endpoint controls model equations and heights. [L15–58](../../statements_only/statements_only/ZilberPinkHeights.lean#L15-L58) · [L221–252](../../statements_only/statements_only/ZilberPinkHeights.lean#L221-L252) · [L278–288](../../statements_only/statements_only/ZilberPinkHeights.lean#L278-L288) · [L385–395](../../statements_only/statements_only/ZilberPinkHeights.lean#L385-L395) |

The separately requested `BogomolovMiyaokaYau.lean` starts with a **relative-dimension-one** smooth proper curve. `IsDualising` specifies the derivation by a presentation Jacobian, `IsNodal` tests formal unramifiedness of a quotient, and `IsModel` imposes properness, flatness, geometrically reduced fibres and local charts. `IsGenerator` identifies the chart derivation with a generator of one-forms. `wedgeIndex` is an index of a global section frame. `BoundsWith` compares determinant degrees in degrees one and two and includes node thickness and discriminant terms. These operations use curves and their models even when the arithmetic total space has dimension two. [Curve and genus](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L15-L46) · [Jacobians and nodality](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L105-L111) · [Models and generators](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L146-L160) · [Index](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L174-L187) · [Bounds](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L280-L288)

**U2, two concrete realizations.** For a raw predicate comparison take \(K=\mathbb Q(t,v)\) and \(\eta=d\log t\wedge d\log v\). Its logarithmic wedge witness works at every valuation. At \(O=\mathbb Z[t,v]_{(t)}=\mathbb Q(v)[t]_{(t)}\), an essentially finite-type formally smooth valuation algebra over \(\mathbb Z\), no \(c\in\mathbb Q^\times\) makes \(c\eta\) ordinary regular. Indeed \(dt,dv\) are a basis of the localized module of differentials relative to \(\mathbb Q\) and \(c/(tv)\) has a simple pole. This compares `RegularOn` and the raw logarithmic span. The abelian example satisfying `TopFormModel.Regular` is in §4.

For the period predicate take the standard integral Lie lattice \(\mathfrak{sl}_2\) with \(H=[E,F]\), \([H,E]=2E,\ [H,F]=-2F\), and \(J=(E-F)/2\). In the real basis \(H,E+F,E-F\), \(\mathrm{ad}\,J\) sends the first two vectors to \(-(E+F),H\) and kills the third. The Killing matrix is \(\operatorname{diag}(8,8,-8)\). Therefore \((\mathrm{ad}\,J)^3=-\mathrm{ad}\,J\) and \(-K(1+2(\mathrm{ad}\,J)^2)=8I_3>0\). The archive complex dimension is one. The full group of integral bracket automorphisms preserving this component satisfies the arithmetic condition of the pure conjecture by index one. This supplies an actual rational period datum and an exact matrix check. [Period predicate](../../statements_only/statements_only/ZilberPinkConjecture.lean#L15-L49) · [Matrix verification](../checks/astra_w17_higherdim_shtukas_and_pair1_check.py#L291-L304)

**N2, Questions A and B.** The published height slice literally shares the degree-one vertical log-wedge primitive and, through §1, its local one-witness realization. §§2–4 exhibit a genuine non-tensorial graded extension. The missing source has no specified category on which to test a faithful functor. The following constructions give precise limits to recovering a putative category through the proposed forgetful operations.

1. On \(X=\mathbb P^1_{\mathbb F_3}\) over \(S=\operatorname{Spec}\mathbb F_3\), take the line bundle \(\mathcal O_X\). In an equal-characteristic shtuka the Frobenius on this base \(S\) is the identity. Give the bundle Frobenius isomorphisms \(+1\) and \(-1\), everywhere regular, with zero modification at any fixed legs. Over \(\mathbb F_3(t)\) an isomorphism between them would have to satisfy \(a=-a\), impossible for \(a\ne0\). Both give exactly the same field, valuation rings, ordinary and logarithmic differentials, graded scalar filtrations and pointed-curve pole spaces when those are taken solely from \(X\). Moreover the bundle automorphisms \(+1,-1\) of the first object induce the same identity on this field and all the data built solely from its maps. The specific forgetful functor to this field data fails injectivity on a Hom set, which is the categorical test for faithfulness. This is an example from the classical category whose definition was just given.
2. On the unchanged field and differential of \(E_1\), \(x\) has a pole of order two at infinity and a zero at \((0,0)\). Forgetting the marked point loses the answer to the very first genus-one pole-window test for this named function. Specifying the marked point recovers the question. [Pointed pole window](../../statements_only/statements_only/SharpMordellConjecture.lean#L44-L52)
3. On five letters identified with \(\mathbb F_5\), conjugation by multiplication by 2 takes translation by 1 to translation by 2. The conjugator fixes 0 and is a four-cycle on the nonzero letters. Every permutation centralizing translation by 1 is its power and is even. Thus the two translations are in distinct \(A_5\) classes, swapped by relabeling with an odd permutation. Their cycle types coincide in every prime observation retaining only this five-letter cycle type. Such data cannot alone supply the signed \(5A/5B\) label used in T-3. An oriented representation supplies extra input.

Thus §5 gives a literal local height interface on the Diophantine side and separate period-domain predicates in the actual geometric slice. An extra Frobenius structure can distinguish objects after all the listed field-based observations agree. There is no archive theorem assigning an absolute-shtuka core predicate to Z1/Z3/Z5, to Z2, or to a logically independent third pillar. Formally, adjoining a new categorical sort with no defining axioms allows the same old structure to be expanded by the terminal category or by a discrete two-object category. Induction on old formulas shows that every old sentence has the same truth value in both expansions. This proves underdetermination by an unconstrained extra symbol. The existence of a substantive realization of a separately specified category remains a different mathematical question.

## 6. Pair 1 and the native absolute degree

**U3, literal normalization.** At L593 the genus is zero, \(2\le n\le s,\ d=[F:\mathbb Q]\le s,\ G(s)=\mathrm{nestedBound}(24,s)\) and \(\epsilon_s=1/(s+1)\). A split has \(e=[E:F]\). The receiver bounds the unnormalized log evaluations of an \(m\)-section by
\[
 me\big((1+\epsilon_s)(\textstyle\sum_{v\in S}\log Nv+\log|\mathrm{discr}\,F|)+G(s)+4s\big).
\]
`Pair.IsGoodAt` includes the marked distinguished point. Good reduction outside \(S\) gives \(d\,P.\mathrm{conductor}\le C_S:=\sum_{v\in S}\log Nv+\log|\mathrm{discr}\,F|\). The finite bad set is a subset of \(S\). [Pair and marked reduction](../../statements_only/statements_only/SharpMordellConjecture.lean#L326-L350) · [Conductor bound](../../statements_only/statements_only/SharpMordellConjecture.lean#L369-L373) · [Normalized conductor](../../statements_only/statements_only/SharpMordellConjecture.lean#L616-L622) · [All splits and evaluation bound](../../statements_only/statements_only/SharpMordellConjecture.lean#L542-L555) · [Pair 1](../../statements_only/statements_only/SharpMordellConjecture.lean#L582-L594)

A rational marked point on a genus-zero smooth proper curve gives \(C\simeq\mathbb P^1_F\) by Riemann–Roch applied to that point. Choose an affine coordinate with its pole there. For \(n\ge2\) write
\[
 h(P)=\mathrm{diffHeight}_E(\alpha)/[E:\mathbb Q]
\]
for the logarithmic projective height of all differences of the split marks in the archive's absolute-degree normalization. Any admissible generator with a pole at the marked point differs by an affine transformation over \(F\). Translation preserves differences, and scaling disappears by the product formula. The splitting extension does not affect \(h(P)\). Indeed each archimedean log sum and each finite-place local sum over a further extension scales by its degree in the total projective height, by the local-degree formula. This also compares nonnested splits in their compositum. A split and a monic marked polynomial exist, so the genus-zero disc set in L638–642 is exactly \([h(P),\infty)\). The two-mark height is zero. For \(n\ge3\) the stability condition in `Least` and `SharpMordellDisc` holds. `Least` alone specifies a GLB. In this line computation its attainment follows from the closed ray. [Difference height](../../statements_only/statements_only/SharpMordellConjecture.lean#L25-L27) · [Polynomial and split disc](../../statements_only/statements_only/SharpMordellConjecture.lean#L638-L642) · [Least](../../statements_only/statements_only/SharpMordellConjecture.lean#L759-L764)

The native inequality supplies \(h(P)\le(1+\epsilon_s)P.\mathrm{conductor}+G(s)\). Therefore
\[
 \mathrm{diffHeight}_E/e=d\,h(P)\le(1+\epsilon_s)C_S+d\,G(s).
\]
A further split \(E'/E\) of degree \(j\) multiplies both the numerator and \(e\) by \(j\), exactly. For any admissible section, its \(k\)-th tensor power multiplies logarithmic evaluations by \(k\), preserves the unit-mass condition because \(|f^k|^{2/(km)}=|f|^{2/m}\), and multiplies the receiver degree by \(k\). The corresponding finite logarithmic witness is simply raised to its \(k\)-th tensor power. Thus even simultaneous unbounded \(j,k\) leave the coefficient unchanged. Reapplying the native inequality over larger base fields also retains its additive \(G(s')\) in absolute-height units and may require a larger index \(s'\). The following model treats all these indices together. [Native degree identity](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5011-L5043) · [Prior open intercept](astra_w17_polewindow_graded_lattice.md#L83-L85)

**N3, a countermodel to formal transfer.** Specify the class of proofs under test by their allowed data. The underlying bases and splitting towers are genuine number fields with the tower law. Conductors and good sets retain their arithmetic meanings. The numerical objects are an affine-invariant normalized height, its raw height after every split, a least disc upper ray, and an evaluation functional homogeneous in the tensor degree and in splitting degree. Impose the native height inequalities for *all* permitted \(s,F,P\), nonnegativity, base-change invariance of the normalized line height and the forward form comparison with the raw line height. This class includes the degree conversion, raising a fixed section to a power, passing to arbitrarily large splits, and taking the GLB. It does not prescribe the local complex integrals or identify a height with the actual log of coordinate differences.

On every base set \(H(P)=G(3)\) for genus zero and three geometric marks, and \(H(P)=0\) otherwise. Set the abstract disc ray to \([H(P),\infty)\), the split raw height to \([E:\mathbb Q]H(P)\) and the raw \(m\)-evaluation to \(m[E:\mathbb Q]H(P)\). This defines all objects, including arbitrary conjugates, models and further base changes. The GLB is attained and the one-sided form comparison holds with equality and zero error. Every native numerical inequality holds. For a nonzero \(H\), every valid \(s\ge3\) and \(G(s)\ge G(3)\), while the conductor is nonnegative. For the others nonnegativity suffices. To check the monotonicity directly, \(b\mapsto\mathrm{ack}(4b+21,b+5)\) is increasing and exceeds its argument. Iterating such a map, then iterating it an increasing positive number of times as in `jump`, preserves these properties. In particular \(G(3)>16\), already from \(\mathrm{ack}(3,8)>16\). [Ackermann diagonal](../../statements_only/statements_only/SharpMordellConjecture.lean#L9-L12) · [Nested bound](../../statements_only/statements_only/SharpMordellConjecture.lean#L70-L75)

Use \(F=E=\mathbb Q(i),\ s=n=3,\ P=(\mathbb P^1,\infty,\{0,1,-1\})\), \(m=1\), and \(S=\{(1+i)\}\). The standard projective line and the four sections are a smooth proper model with disjoint étale marks away from 2. Here \(d=2,\ e=1,\ C_S=\log2+\log4=3\log2\). The artificial evaluation is \(2G(3)\). The requested ceiling is \(G(3)+12+(15/4)\log2<2G(3)\), since \(\log2<1\) and \(G(3)>16\). The same violation scales in every further split and tensor degree. The model also covers \(d=1\) and all \(s\) hence it cannot be repaired by imposing those instances of the same scalar rules.

The example is intentionally explicit about its logical force. On these very marks the **actual** normalized difference height equals \(\log 2\), as the largest complex difference is 2 and the differences include a finite-place unit 1. Redefining that height or the mass cannot refute the fixed arithmetic implication. The full literal (a) and a counterexample to the literal receiver under the actual hypotheses are both unresolved here. Alternative (b) holds for formal consequences of the degree and height comparison rules. The prior deduction with the smaller `DiscMordell` clause uses \(d\,\mathrm{ack}(19,s+5)\le G(s)\) and does prove the printed receiver on paper. [Smaller-premise comparison](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5045-L5077) · [Normalization required by the native route](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5089-L5128)

**N3, changing only the archimedean normalization.** A second obstruction keeps the literal disc data, all finite-place witnesses, and the degree laws fixed. On the same pointed line take \(t=1/z\), \(m=3\), and
\[
                 \eta=\frac{(dz)^{\otimes3}}{[z(z-1)(z+1)]^2}.
\]
Its coefficient in the \((dt)^{\otimes3}\) frame is \(-(1-t^2)^{-2}\), of value \(-1\) at the distinguished point. Its three double poles give integrable local densities \(|z-a|^{-4/3}\) at the marked points, so the complex mass \(M\) at either embedding is positive and finite. At every finite place \(2\eta\) is admissible. The product of the logarithmic differentials of \(z/(z-1),(z-1)/(z+1),(z+1)/z\) is exactly \(2\eta\) as a tensor. Choosing the cheapest factor at each extension valuation gives the literal single-cube witness. The finite evaluation is \(-2\), with finite support.

Set \(N=G(3)+32\). In a comparison system replace complex mass everywhere by \(A^{-2}\) times its given value, with the single constant \(A^2=2^{2N}M\). This leaves every literal `DiscLe`, `discHeight`, `SharpMordellDisc` and `Least` instance unchanged, irrespective of its truth value. Take \(2^{3N}\eta\) at infinity and \(2\eta\) at the finite places. The changed complex mass is exactly one. The raw logarithmic sum is \((6N-2)\log 2\) by the complex multiplicity and the product formula. This exceeds \(3(G(3)+12+(15/4)\log2)\) by \(\tfrac12<\log2<1\). This example pinpoints a receiver input that the native disc predicates do not specify. The archive itself fixes \(A=1\). [Mass and local tests](../../statements_only/statements_only/SharpMordellConjecture.lean#L423-L441) · [Cubic identity and margin](../checks/astra_w17_higherdim_shtukas_and_pair1_check.py#L307-L327)

## List A — Technical uncertainties

1. **Native arithmetic Pair 1.** A proof exploiting actual difference heights, relations between different configurations, or the actual archimedean mass is outside the scaling obstruction. The normalized intercept for all stable higher-degree bases remains open.
2. **Absolute-shtuka source and the 41-file reconstruction.** No category of absolute shtukas is among the pinned declarations. A faithful realization or a theory of the integers explaining all 41 files requires additional mathematical data. The elementary categorical obstruction has the specific forgetful scope in §5.
3. **Stable versus original-field height.** The two local graded lattices are exact. A comparison through the extension infima, global ideal norm and complex metrics for the stable height remains open here.
4. **Verification level.** The all-valuations and function-field arguments are paper proofs. The verifier checks identities, exact polyhedral inequalities, residual obstructions, arithmetic and source custody. A Lean formalization of these new proofs is pending.

## List B — High-impact load-bearing claims

1. **Square lower divisor.** The square of the normalized mixed difference reduces to \(\bar U^2/(\bar T+1)\) and gives residue degree two despite coincident value cosets.
2. **Mixed upper tie.** At \(t=7/8,\ \delta=1/8,\ k=1/4+\ell\) the final function \(f=r'-\mu e\) separates the minor weights by at least \(\ell>0\), in arbitrary rank.
3. **Mixed lower divisor.** Distinct Gauss monomials force weight \(21/16\) for \(Z\). The corrected derivation annihilating \(Z\) retains gain \(5/4\) on the second factor and the whole product field.
4. **Source boundary.** The degree-one vertical log span, the horizontal pluri-Jacobian and the eventual smooth-model degree have different literal domains. Forgetting Frobenius already destroys faithfulness on automorphisms of a line.
5. **Native intercept.** The quadratic-field witness defeats every split or tensor amplification in the scalar class. A counterexample for the archive's fixed mass would require actual arithmetic evaluations.

## Verification and SHA-256 receipts

```sh
uv run --offline --with sympy python3 -B attacks/checks/astra_w17_higherdim_shtukas_and_pair1_check.py --selftest
uv run --offline --with sympy python3 -B attacks/checks/astra_w17_higherdim_shtukas_and_pair1_check.py --resume --selftest
uv run --offline --with sympy python3 -B wiki/tools/validate_wiki.py --math
```

Python 3.14.6, SymPy 1.14.0. Each fresh stage had a 15-second SIGALRM. `--stage` selects an individual stage, `--checkpoint` selects its durable state, and `--resume` verifies script, environment and record digests before reuse. Custody runs afresh on every invocation. The numerical inequalities use rational Fourier–Motzkin elimination with strict endpoints and nonempty hypotheses. Universal quantification over rational functions uses the written orthogonality and derivation proofs. Eight mutations cover the archive seal, both slopes, the residual square class, the mixed derivation correction, the degree factor, the finite cubic witness and a changed checkpoint record.

| Fresh stage | Nanoseconds | SHA-256 of exact stage result |
|---|---:|---|
| custody | 508323875 | `946e52501c3fc1c92de0155211dfcd6cad266d27c073a1724fda4496d93e74b0` |
| inventory | 2614666 | `b45265fe11bf0d7865c7852fafa0136961d3d59acfa04eb66e0d7734d9d745db` |
| identities | 105293375 | `59865e5787a315d8b6c33e738131fe46b0b9530ecb01915bbb33489397c18014` |
| square_cover | 4565542 | `755b37e321d98fdca5d4703fcdba7cf56f2ad9305fb8cbc748d359aa9ef2bdee` |
| mixed_cover | 54519625 | `8c999d34ff0768b8f063d3bf40af940a1b8c7642d1e3cc7cf43cd9b50b54f58f` |
| lower_valuations | 1420584 | `77595db320c3150a1fef9c40a0bab4b7f8fcd86d8289b23a0548fc50211b51c2` |
| powers | 320125 | `78f4cb6a0af6b88beefcdb68e6e884fa12003b602009ab7b41fddbd655e69aed` |
| toys | 1129667 | `3b6eb127f3e15389d6fe748b6cc3fed9c6e9a425f323c11c8b4677fe7182a3eb` |
| intercept | 13630625 | `e811c9063a0ddfb2ce7a00d6d5fe541e41262924525ffeb0c39357c00cb4c759` |
| selftest | 4537833 | `93c8a8c1828385de804dab3ecf27b0ff1fa334f5268bdd3f9ef86f2eb8ededcf` |

The fresh measured stage sum was **696,355,917 ns**, with a maximum of **508,323,875 ns**. The resume run rechecked custody in **527,754,750 ns**, reused nine stages and reproduced the same combined digest. Timings exclude process startup and checkpoint I/O.

| Item | SHA-256 |
|---|---|
| Original tar, all 41 regular members | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| Wave 17 pole-window report | `9e3fd6352fd27eca89db023c054c9e19e48f9ecfe8dde7eaffbc1329c6386d54` |
| Prior Lane 2 report | `935c5fb64865fa430f8cd728fc3b336faacb5ffe27692f13040702592122b4c6` |
| This verifier | `b34de98940228621f3e5d7173364714114ec5fbd26bbda56c631b078355a0521` |
| Combined stage results | `cee40a51550c3f7c7c11d12f37fbb090799d200afb9632b8000beee9cf7240b2` |

The inbox and handoff identify the final report bytes. No Lean compilation was used.
