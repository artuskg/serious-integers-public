# Cartesian powers recover the semistable differential over the original local field

Wave 17, Phase IV, Lane 2. Base `e1f072772420e322ce84f9de1b9fc4978741e62c`, with the Cartesian-power input at its immediate child `904c497ac844b3982910fa622b30a5dafd3f1121`. All numerical valuations below give the rational prime value one.

## Executive summary

**The universal elliptic identity holds.** Let \(E/K\) be an elliptic curve over a finite extension of \(\mathbb Q_p\). Use the minimal invariant differential and measure all extensions in the same base units. Write \(D_\Delta=v(\Delta_{\min})\), put \(v(0)=+\infty\), and set
\[
 s=\frac{D_\Delta-\max(0,-v(j))}{12},\qquad B=v(64\Delta_{\min}).
\]
For every \(d\ge1\), the logarithmic top-form threshold on the **original** function field satisfies
\[
 \boxed{\,0\le\alpha_K(E^d)-ds\le4(B-s).\,}
 \qquad
 \boxed{\,\lim_{d\to\infty}\alpha_K(E^d)/d=s=\min_{L/K\ \mathrm{finite}}\alpha_L(E,\omega_{\min}).\,}
\]
Four retained points suffice to remove all extension constants from the upper witnesses. The lower bound comes from the generic divisor of a reduced semistable fibre. The explicit uniform constant can be much larger than the actual defect.

| Curve | \(p\) | \(v(\Delta_{\min})\) | \(v(j)\) | \(\alpha_1\) | Exact square where computed here | Limit per factor |
|---|---:|---:|---:|---:|---:|---:|
| \(E_{1,3}\), roots \(0,1,-3\) | 2 | 8 | **4** | \(3/4\) | **\(11/8\)** | **\(2/3\)** |
| \(y^2=x^3+27x+18\) | 3 | **7** | 5 | \(5/6\) | **\(4/3\)** | **\(7/12\)** |
| \(y^2=x^3+3x+3\) | 3 | 3 | 3 | \(1/3\) | **\(5/9\)** | \(1/4\) |
| \(E_*: y^2=x^3+2x+2\) | 2 | 6 | 9 | \(7/8\) | — | \(1/2\) |
| \(E_2: y^2=x^3+4x\) | 2 | 12 | 6 | \(5/4\) | — | \(1\) |
| \(E_{8,1}\), roots \(0,8,-1\) | 2 | 10 | 2 | \(1\) | — | \(5/6\) |
| \(E_1: y^2=x^3-x\) | 2 | 6 | 6 | \(7/8\) | \(5/4\), prior input | \(1/2\) |
| \(y^2=x(x-32)(x+3)\), genuinely potentially multiplicative | 2 | 14 | **\(-2\)** | \(1\) | **\(2\)** | **\(1\)** |

The first displayed Frey curve is potentially good. The primary triadic curve has type IV and Swan conductor 3. The genuinely potentially multiplicative row distinguishes the stable value \(1\) from the raw discriminant quotient \(7/6\).

**The fourfold and the total defect.** On \(E_1\), \(\alpha_2(E_1^4)=17/8\), with total defect \(1/8\). In fact \(\alpha_2(E_1^d)=d/2\) for every \(d\ge12\), so the total defect has limit **zero**. On each triadic example equality with \(ds\) starts exactly at \(d=4\).

## Gate C strength ledger

U means the unconditional arrow \(\mathrm{ZFC}\Rightarrow\) the subtheorem in that row. N means narrow class impossibility for the specified numerical rule. The five arithmetic columns are the canonical universal anchors. The geometric column specifies the scope of the local result. [Canonical ledger](../../STRENGTH_LEDGER.md#L3-L21)

| Claim | ABC | Axiom D | ERH | Artin | Dedekind | Geometric interface |
|---|---|---|---|---|---|---|
| Elliptic lower divisor, four-point descent, explicit bound and common limit | U | U | U | U | U | U for the local logarithmic top line |
| Exact squares, exact dyadic fourfold and finite stabilization in the stated cases | U | U | U | U | U | U for all rational logarithmic wedges |
| Stable limit for a regular differential on a smooth projective curve | U | U | U | U | U | U for the relative dualizing line of a split semistable model |
| Raw minimal-discriminant quotient as predictor on every elliptic curve | N | N | N | N | N | N, the potentially multiplicative example has \(1\ne7/6\) |

**Foundational Leverage.** The least valuation of a logarithmic wedge recovers the semistable differential multiplier underlying `HeightConjecture.StableHeightWith` from fixed-field powers, relating the valuation lattice in `LangSilvermanConjecture.InLogLattice` and `finLogNorm`, the curve tensor test in `SharpMordellConjecture.IsLogarithmic` and the top exterior tensor in `BombieriLangHeights.PluriForm`. [Semistable multipliers and height](../../statements_only/statements_only/HeightConjecture.lean#L282-L293) · [Logarithmic lattice and scalar normalization](../../statements_only/statements_only/LangSilvermanConjecture.lean#L46-L84) · [Curve tensor predicate](../../statements_only/statements_only/SharpMordellConjecture.lean#L407-L415) · [Exterior tensor](../../statements_only/statements_only/BombieriLangHeights.lean#L35-L47)

## 1. The local threshold and its lower divisor

For a nonzero form \(\omega\) on \(E\), define \(D\) by \(df=(Df)\omega\). On \(F_d=K(E^d)\) write \(D_i\) for the corresponding partial derivations, and \(\Omega_d=\omega_1\wedge\cdots\wedge\omega_d\). For a valuation \(w\) restricting to the given valuation ring of \(K\), a tuple of nonzero rational functions has cost
\[
              w\det(D_j f_i/f_i).
\]
A zero determinant has infinite cost. The threshold \(\alpha_d\) is the infimum of rational bounds \(q\) such that every \(w\) admits a tuple of cost at most \(q\), in base valuation units. Comparisons use the divisible hull of the value group. This definition includes higher rank. One may normalize \(v(\pi_K)=1\) instead, provided the same scale is used everywhere. On the top exterior line, a finite sum with valuation-ring coefficients can meet a threshold only if one summand meets it. In a tensor degree \(m\), the minimum-cost factor in a product proves the equivalence with the infimal graded scalar threshold. Multiplication of \(\omega\) by a base constant \(c\) subtracts \(d\,v(c)\) from the \(d\)-factor cost. [Predecessor conventions and determinant rule](astra_w17_dimd_subadditivity_and_rlog_model.md#L42-L48)

By the semistable reduction theorem choose a finite \(L/K\) with good or multiplicative reduction. Take an integral semistable Weierstrass equation over \(L\). Write \(x=r+u^2X,\ y=t+\lambda u^2X+u^3Y\). Then
\[
     \omega_{\min}=u^{-1}\omega',\qquad D=uD',\qquad
     v(u)=(v(\Delta_{\min})-v(\Delta'))/12.
\]
For good reduction \(v(\Delta')=0\) and \(j\) is integral. For multiplicative reduction \(c'_4\) is a unit and \(v(\Delta')=-v(j)\). This proves the formula for \(s=v(u)\) in the summary, even when the original cubic was additive. These arguments use the standard elliptic semistable reduction theorem and the Weierstrass change-of-variables formulas.

The semistable Weierstrass cubic has geometrically integral reduced special fibre, smooth or nodal. At the generic point of its \(d\)-fold fibre product the local ring is a DVR with uniformizer \(\pi_L\). Indeed the product is flat and smooth at that generic point and its special fibre is integral. On an affine open each \(D'_j\) preserves the coordinate ring and therefore this localization. Writing \(f=\pi_L^n a\) with \(a\) a unit shows \(w(D'_j f/f)\ge0\) for **every** rational \(f\). Restriction of this single DVR valuation to \(F_d\) gives cost at least \(ds\) for every tuple. It has rank one and its base uniformizer is cofinal. The same argument applied after a compositum bounds \(\alpha_{M}(E^d,\Omega_d)\) below by \(ds\) for every finite \(M/K\), in the original units.

## 2. Semistable witnesses and descent with four retained points

On an integral Weierstrass equation set
\[
 U=2y+a_1x+a_3,\qquad V=3x^2+2a_2x+a_4-a_1y,\qquad Dx=U,\quad Dy=V .
\]
First work in semistable coordinates with the primed differential. At an integral smooth centre \(U'\) or \(V'\) is a unit. Thus \(X\) or \(Y\) has logarithmic gain at most zero. At an ordinary node,
\[
 \binom{D'U'}{D'V'}=
 \begin{pmatrix}a'_1&2\\6X+2a'_2&-a'_1\end{pmatrix}
 \binom{U'}{V'} .
\]
Its determinant is the negative of the discriminant of the quadratic tangent cone, a unit at the node, including in residue characteristic two. An invertible integral matrix preserves the minimum of the two component values. Hence \(U'\) or \(V'\) has gain at most zero. At infinity \(w(X)<0\) and \(2w(Y)=3w(X)\), by the monic equation. The function \(-X/Y\) has positive value and its derivative is a unit, since
\[
    XV'-YU'=X^3-a'_4X-2a'_6+a'_3Y .
\]
The log quotient rule then gives \(X\) or \(Y\) with gain at most zero. These tests and §1 prove \(\alpha_L(E^d,\Omega_d)=ds=d\,\alpha_L(E,\omega_{\min})\) over the semistable extension. Thus the extension infimum is a minimum.

**Interpolation lemma.** Suppose an extension-field witness \(h_i=\sum_{k=1}^n c_k f_{ki}\) is used on a set of indices \(i\), with common constants \(c_k\) and rational entries over the original field. Entries may already depend on retained points, but among the remaining points they depend only on \(i\). Suppose its \(i\)-logarithmic gain is at most \(b_i\). All but at most \(n-1\) of these indices have original-field witnesses meeting their own bounds, with dependence only on their own point and retained points.

To prove this, drop zero entries and pick a nonzero pivot entry \(f_{1i}\). The same rational expression is evaluated at independent points, so its vanishing identically is common to the group. If the pivot has the required gain, use it. Otherwise \(H_i=h_i/f_{1i}\) has the required gain by logarithmic differentiation. Retain an index \(j\) maximizing \(w(H_j)\) among the remaining ones. Then \(H_i-H_j\) has value at least \(w(H_i)\) and has the same \(i\)-derivative. In particular it is nonzero when needed. Its expansion
\[
 H_i-H_j=\sum_{k=2}^n c_k
       \left(\frac{f_{ki}}{f_{1i}}-\frac{f_{kj}}{f_{1j}}\right)
\]
has one fewer coefficient. Repeat, ending at a single term, whose constant disappears under logarithmic differentiation. The non-retained functions depend only on themselves and retained points, so their complementary Jacobian is diagonal. Rational witnesses on the retained block complete the determinant. For fixed \(d\) there are only finitely many index choices. This proof uses differences and ratios over \(K\) even if a prolonged valuation was used to choose indices.

Under the Weierstrass change, \(X,Y,U',V'\) are constant multiples, respectively, of
\[
       x-r,\qquad y-\lambda x-(t-\lambda r),\qquad U,\qquad V-\lambda U .
\]
Their support sizes are \(2,3,1,2\). Prolong any valuation of \(F_d\) to \(L(E^d)\), apply the semistable cover, and apply the lemma to each group with \(b_i=s\). At most \(1+2+0+1=4\) points remain. In the potentially good case the first two witnesses suffice, leaving at most three points. On any retained block one can use separate one-curve witnesses. Thus
\[
   0\le\alpha_d-ds\le\min(d,4)(\alpha_1-s),
\]
with 3 replacing 4 in the potentially good case. Infimal bounds follow by rational approximation. More generally the total defect is nonincreasing from dimension 4, since the retained block can be padded to any prescribed size between 4 and \(d\).

For an explicit bound in coefficients put \(G=4x^3+b_2x^2+2b_4x+b_6=U^2\), in standard Weierstrass notation. Then \(G'=4V+2a_1U\) and \(\operatorname{Res}(G,G')=-64\Delta_{\min}\). The integral Bézout identity for the resultant at an integral centre forces \(\min(w(U),w(V))\le B\). Thus \(x\) or \(y\) costs at most \(B\) in the minimal frame. At infinity use the quotient calculation above on the original integral equation. This proves \(\alpha_1\le B\), hence the uniform bound in the summary. Dividing by \(d\) proves the universal limit. The base-field logarithmic tuples in this proof are defined over \(K(E^d)\) for every \(d\).

For the archive normalization, `InLogLattice` places \(c\) on the side \(\omega=c\sum a_j\,d\log f_j\). Its finite-place logarithm for a rational prime is \(-v(c)\log p\). Degree-one scalars on a fixed field are rounded to the value group of its constants. On the semistable field \(s=v(u)\) belongs to that group, and the lower divisor satisfies the archive's cofinality condition. Thus the local stabilized coefficient is \(s\log p\) in rational-prime units. The archive also quantifies over number-field composita, and `StableHeightWith` imposes a global height bound. The local theorem computes the multiplier entering that comparison. [Literal scalar quantifiers](../../statements_only/statements_only/LangSilvermanConjecture.lean#L53-L84) · [Prior degree-one rounding](astra_w17_p3_wild_and_basechange_towers.md#L321-L329)

## 3. The reduction-type discriminators

For \(y^2=x^3+Ax^2+Bx+C\), \(c_4=16(A^2-3B)\) and \(\Delta=16\operatorname{disc}(x^3+Ax^2+Bx+C)\). For \(E_{1,3}\) this gives \(c_4=208,\Delta=2304\), hence \(v_2(j)=12-8=4\). The model is minimal since \(8<12\). Tate's \(I_1^*\) designation at this wild prime is compatible with **potentially good reduction**. The claimed semistable shift \(1/2\) is impossible for this equation. More generally, for \(v(j)<0\) the shift of a minimal frame is \(v(c_4)/4\). Over \(\mathbb Q_2\), \(c_4\) is odd if \(a_1\) is odd and is divisible by 16 if \(a_1\) is even, using \(c_4=(a_1^2+4a_2)^2-24(a_1a_3+2a_4)\). Thus a dyadic potentially multiplicative minimal frame cannot have shift \(1/2\).

In fact every dyadic \(I_1^*\) is potentially good. Otherwise the Tate-module representation is a ramified quadratic twist of a multiplicative representation, up to an unramified character. Its inertia invariants vanish and its wild part is two copies of the quadratic character \(\chi\), since the multiplicative unipotent monodromy is tame. Its conductor is \(2a(\chi)\le6\). The quadratic conductor-discriminant formula gives the inequality because one can use an integral generator \(\sqrt D\) with \(v_2(D)\le1\), whose polynomial discriminant \(4D\) has exponent at most 3. Ogg's formula for the six components of \(I_1^*\) now gives \(v_2(\Delta_{\min})\le11\). But additive reduction forces \(a_1\) even, hence \(v_2(c_4)\ge4\), and \(v_2(j)<0\) would require \(v_2(\Delta_{\min})>12\). This contradiction rules out the entire proposed dyadic type as a potentially multiplicative discriminator.

For \(E_{8,1}\), \(c_4=16\cdot73,\ v_2(\Delta)=10\), giving \(v_2(j)=2\). For \(E_*\), \(\Delta=-2240,\ v_2(\Delta)=6\). Both displayed frames are minimal by their discriminants. For \(E_2\), \(\Delta=-4096\). A further integral minimization would give good reduction, which is impossible because the curve is 2-isogenous to additive \(E_1\). Indeed the isogeny identifies their rational \(\ell\)-adic Tate modules for \(\ell\ne2\), and the Néron–Ogg–Shafarevich criterion detects good reduction. All three have integral \(j\). Consequently their limits are \(5/6,1/2,1\), respectively. Applying the three-point bound to their known one-curve costs gives total defects at most \(1/2,9/8,3/4\), uniformly in dimension. [Frey reduction table](astra_w17_wild_mason_and_frey_rival3p.md#L181-L193) · [One-curve thresholds](astra_w17_polewindow_graded_lattice.md#L153-L207)

**A genuine dyadic test.** Take \(E^\dagger:y^2=x(x-32)(x+3)\). Its discriminant has value 14, \(c_4=16\cdot1129\), and \(v_2(j)=-2\). To lower the discriminant by 12, use a scale 2 after absorbing a unit. The change \(x=r+4X,\ y=t+4\lambda X+8Y\) would force \(\lambda\) integral, \(4\mid t\) and \(r\) integral from \(a'_1,a'_3,a'_2\). Integrality of \(a'_4\) makes \(r\) even. Modulo 16, \(a'_6\) then forces \(4\mid r\), since \(r-29\) is odd. But \(3r-29-\lambda^2\equiv3-\lambda^2\bmod4\) cannot vanish. This proves minimality. Twisting by \(-1\) gives \(y^2=x(x+32)(x-3)\), and \(x=4X,\ y=8Y+4X\) gives
\[
                   Y^2+XY=X^3+7X^2-6X .
\]
Here \(c_4=1129\) is a unit and \(v_2(\Delta)=2\). Over the ramified quadratic \(\mathbb Q_2(i)\) this multiplicative model represents \(E^\dagger\), has Kodaira type \(I_4\) in extension-uniformizer units, and the original frame has shift 1. The quadratic character of \(\mathbb Q_2(i)\) has conductor exponent 2 (discriminant \(-4\)). Thus the conductor of \(E^\dagger\) has exponent 4 and Ogg gives eleven components, i.e. type \(I_6^*\) for this additive model. For a direct upper bound on every power, order the three values of \(x\) minus a root as \(l\le h\le k\). Some root distance is a unit, so \(l\le0\), and \(2w(y)=l+h+k\). The root with value \(k\) gives gain \(1+(l+h-k)/2\le1\). Splitting these witnesses and applying §1 proves \(\alpha_2((E^\dagger)^d)=d\) for **all** \(d\).

## 4. The exact dyadic Frey square

Translate the root 1 on \(E_{1,3}\) to get \(y^2=x(x+1)(x+4)\), and write \(D\) for its invariant derivation. Set
\[
   q=x/2=1+\ell,\quad v=y/x,\quad h=(v-3)/\ell .
\]
In this section \(v\) is a rational function, and \(w\) denotes a valuation. Direct differentiation and the equation give
\[
 v^2=9+2\ell^2/q,\quad D\ell=2vq,\quad Dv=2\ell(2+\ell)/q,\quad
 h^2+6h/\ell=2/q,\quad
 \frac{Dh}{D\ell}=\frac{2+\ell}{v q^2}-\frac{h}{\ell}.                         \tag{1}
\]
The pinned one-curve cover gives gain at most \(3/4\). Outside \(w(q)=0,\ 0<\beta=w(\ell)<1/2\) it gives at most \(1/2\). Inside this range \(w(v)=0,\ w(h)=1/2\), and the cover gives \(\min(1-\beta,1/2+\beta)\). These statements also follow by comparing \(v-1,\ell\) in the original chart. Thus a split pair already works for \(11/8\) unless both points have \(1/8<\beta_i<3/8\). [Full one-curve cover](astra_w17_wild_mason_and_frey_rival3p.md#L226-L245)

Write \(T=\ell_2-\ell_1,\ H=h_2-h_1,\ t=w(T),\ M=w(H)\), and \(\delta=\max_i|\beta_i-1/4|\). By (1), \(w(h_i^2-2)\ge5/4-\delta\). Comparing \(H^2+2h_1H=h_2^2-h_1^2\) gives \(M\ge5/8-\delta/2\). If \(\delta>0\), an index realizing it has \(w(Dh_i)=5/4-\delta\). Indeed the two terms for \(Dh_i\) in (1) have distinct values \(1+\beta_i\) and \(3/2-\beta_i\). Using \(H\) in this direction costs at most \(5/8-\delta/2\), and the other point costs at most \(3/4\).

It remains to treat \(\beta_1=\beta_2=1/4\). If \(t\ge3/8\), append \(T\) with relative gain \(1-t\le5/8\). If either \(w(Dh_i)\le M+5/8\), append \(H\) in that direction. For the remaining case assume
\[
   1/4\le t<3/8,\qquad w(Dh_i)>M+5/8\quad(i=1,2).
\]
Let \(G_i=(1-q_i^{-2})/v_i\), \(e_i=h_i-G_i=-\ell_i Dh_i/D\ell_i\), so \(w(e_i)>M-1/8\). Subtracting the two quadratics gives
\[
 H^2+(2h_1+6/\ell_2)H=2T S,\qquad
 S=-1/(q_1q_2)+3h_1/(\ell_1\ell_2).
\]
Replacing \(h_1\) by \(G_1\) in \(S\) gives numerator \(6q_2-3T-h_1\ell_1q_1\ell_2\) over \(v_1q_1^2\ell_2q_2\), of value \(t-1/4\) after division. The error has value \(w(e_1)-1/2\). Consequently \(M\ge t+3/8\). In detail, if \(M<t+3/8<3/4\), the left side has value \(2M\). Both possible lower bounds for its right side are strictly greater than \(2M\), using \(w(e_1)>M-1/8\).

Put \(k_i=(2+\ell_i)/(v_iq_i^2)\) and \(R_i=Dh_i/D\ell_i=k_i-h_i/\ell_i\). We claim \(w(R_2-R_1)=2t-1/4\). First \(k_2-k_1\) agrees with \(T/3\) to error of value \(>2t-1/4\). Indeed \(1/(v_2q_2^2)-1/3\) has value at least \(1/2\), \(w(q_2^2-q_1^2)\ge2t\), and \(v_2-v_1=h_2T+\ell_1H\) has value at least \(t+1/2\). Next
\[
 h_1/(\ell_1\ell_2)=\ell_1/(3\ell_2)+\text{error of value }>t-1/4.
\]
For the \(G_1\) part use \((2+\ell_1)/(v_1q_1^2\ell_2)\), and for the error use \(w(e_1)>M-1/8\ge t+1/4\). Lastly \(w(H/\ell_2)\ge t+1/8>2t-1/4\). Thus
\[
 R_2-R_1=k_2-k_1+h_1T/(\ell_1\ell_2)-H/\ell_2
\]
has the same initial term as \((T/3)(1+\ell_1/\ell_2)\). The latter has value \(2t-1/4\), since \(2\ell_2-T\) has value \(t\). The tuple \(T,H\) now has cost \(2+(2t-1/4)-t-M\le11/8\). All strict value comparisons hold in arbitrary ordered groups.

**Matching divisor.** Give \(\ell_1,\ell_2\) independent Gauss weights \(1/4\). In the ordinary fraction field of the associated graded ring the variables are independent over \(\mathbb F_2(P)\), with \(P=\operatorname{in}(2)\). Equation (1) forces \(\operatorname{in}(h_1)^2=P\), irreducible by the odd order at \(P=0\). The group remains \(\tfrac14\mathbb Z\) and \(1,h_1\) is an orthogonal basis of this quadratic. For the second quadratic \(w(T)=1/4,\ w(S)=0\), since the independent initial \(\ell_2\) prevents cancellation. Its linear coefficient has value \(3/4\), hence \(M=5/8\), a new coset. This gives the orthogonal basis \(1,H\). On both points \(w(Dh_i)=5/4\), since the leading cancellation in (1) would require \(\operatorname{in}(\ell_i)^2=\operatorname{in}(h_i)\) up to a residue unit, excluded by Gauss independence and \(\operatorname{in}(h_i)^2=P\).

Use the determinant-one rows \(D_1+(Dh_1/Dh_2)D_2,\ D_2\). The first kills \(H\) and gains at least \(3/4\) on \(\ell_1,\ell_2,h_1\). The second gains at least \(5/8\) on all four generators. Gauss on polynomials bounds the derivatives of coefficients by their termwise minimum. Successive orthogonal expansions give the same bounds on their sums, and the quotient rule gives them on the field. Every logarithmic determinant therefore costs at least \(3/4+5/8\) at this one rank-one divisor. This proves \(\boxed{\alpha_2(E_{1,3}^2)=11/8}\), of excess \(1/24\) over the stable square.

## 5. Wild triadic powers in every dimension

Use the two specified cubics \(F(x)=x^3+Bx+C\). Let \(r\) be a root, \(a=w(r)\), \(S=w(3r^2+B)\), \(s=S/4\), \(b=(S+a)/2\), and \(\rho=(S-a)/2\). The Newton polygon has a single slope and the terms in \(3r^2+B\) have distinct values. The table follows from these facts, the cubic discriminant, the cusp tests \(v(C)=1\) for II and \(v(C)=2,\ v(B)\ge2\) for IV, and Ogg's conductor formula. [Triadic cusp tests and conductor formula](astra_w17_p3_wild_and_basechange_towers.md#L56-L98)

| \((B,C)\) | \(a\) | \(S\) | \(s\) | \(b\) | \(\rho\) | Type | \(v_3(\Delta)\) | Swan |
|---|---:|---:|---:|---:|---:|---|---:|---:|
| \(27,18\) | \(2/3\) | \(7/3\) | \(7/12\) | \(3/2\) | \(5/6\) | IV | 7 | 3 |
| \(3,3\) | \(1/3\) | 1 | \(1/4\) | \(2/3\) | \(1/3\) | II | 3 | 1 |

Choose \(u\) with \(v(u)=s\). Setting \(x=r+u^2X,\ y=u^3Y\) gives \(Y^2=X^3+(3r/u^2)X^2+((3r^2+B)/u^4)X\). The quadratic coefficient has positive value, the linear coefficient is a unit and the fibre is smooth, with affine cubic derivative a unit everywhere in characteristic three.

Write \(k_i=w(y_i)\). At \(k_i\ge3s\) the point is in the affine integral chart and \(y_i\) costs at most \(s\). At \(k_i<3s\) the infinity relation gives \(w(x_i-r)=2k_i/3\). If there is an integral point \(j\), use \(x_i-x_j\) on the remaining indices, each of cost at most \(k_i/3<s\) in its own direction. If all \(k_i<3s\), choose \(j\) with maximal \(k_j=k\). Again \(x_i-x_j\) gives relative gain at most \(k_i/3\). On the retained point, if \(w(x_j)\ne a\), the witness \(x_j\) costs at most \(a/2\le s\), by the unique cubic or constant leading term. If \(w(x_j)=a\), the two witnesses \(x_j,y_j\) cost \(k-a,S-k\), respectively. This proves the upper bound below by maximizing \(\min(k-a,S-k)+(d-1)k/3\) for \(k\le3s\). It increases up to \(b\), and above \(b\) its slope is \((d-4)/3\). The value at \(3s\) is \(ds\).

For a matching lower bound give all \(y_i\) independent Gauss weights \(b\). Then \(x_1\) has weight \(a\), and its initial cubic is \(X^3=-\overline{C/3^{3a}}\,P^{3a}\) over the graded fraction field with \(P=\operatorname{in}(3)\). Since \(3a=1\) or 2, this is irreducible. Adjoin \(T_i=x_i-x_1\) successively. Their equations are
\[
 T_i^3+3x_1T_i^2+(3x_1^2+B)T_i=y_i^2-y_1^2 .
\]
At weight \(2b/3\) the two intermediate terms have strictly larger weight than \(2b\), so the Newton polygon forces that weight. The initial equation is \(\mathsf T_i^3=\mathsf Y_i^2-\mathsf Y_1^2\). The right side has a simple zero at \(\mathsf Y_i=\mathsf Y_1\), also after the earlier adjunctions, whose equations omit this independent variable. This proves irreducibility and hence orthogonality of the successive cubic bases \(1,T_i,T_i^2\).

The row \(\sum_i(y_1/y_i)D_i\) kills all \(T_i\) and gains at least \(\rho\) on \(x_1,y_1,\ldots,y_d\). Each separate row \(D_i,\ i\ge2\), gains at least \(b/3\) on every generator, with equality on \(T_i\), since \(D_iT_i=2y_i\). The row change has determinant one. The Gauss and orthogonality argument of §4 proves the sum of the row gains for every rational logarithmic determinant. With the separate semistable lower bound this gives the exact formula
\[
 \boxed{\ \alpha_3(E^d)=\max\{ds,\ \rho+(d-1)b/3\}\ } .
\]
The difference of the two branches, second minus first, is \((4-d)(3s-b)/3\), with \(3s>b\). In particular the primary example has first four costs \(5/6,4/3,11/6,7/3\). The alternative has \(1/3,5/9,7/9,1\). Their largest total defects are \(1/4\) and \(1/12\), respectively, both at \(d=1\).

## 6. The dyadic fourfold and the limit of the total defect

Here \(E=E_1:y^2=x^3-x,\ s=1/2\). Use the flex \((r,l)\), tangent slope \(\lambda\), and \(u^3=2l\) of the pinned good model. Then \(x=r+u^2X,\ y=l+\lambda u^2X+u^3Y\) and
\[
         Y^2+A XY+Y=X^3,\qquad w(A)=1/2,\quad w(u)=1/2 .
\]
At an affine integral point \(D'X=2Y+AX+1\) is a unit. At a point reducing to infinity put \(\tau=-w(X)/2>0\), so \(w(Y)=-3\tau\). There
\[
             w(D'Y)=-4\tau,\qquad w(D'X)>-3\tau .
\]
The first equality follows from \(D'Y=3X^2-AY\). Call \(\tau=0\) on the affine chart. The gain of a base function, computed in these coordinates with \(D=uD'\), contains the shift \(s\). [Good model](astra_w17_dimd_subadditivity_and_rlog_model.md#L127-L138) · [Flex valuations](astra_w17_p3_wild_and_basechange_towers.md#L229-L271)

**One-point bounds at shallow depth.** The division polynomial \(\psi_3(x)\) is rational over the original field. After the coordinate change it is \(u^8(3X^4+A^2X^3+3AX^2+3X)\), by its four roots (the abscissas of nonzero three-torsion modulo sign) and its leading coefficient. On the integral affine chart its polynomial derivative is a unit, as is \(D'X\), so its gain is at most \(s\). For \(0<\tau<1/16\), both derivatives still have value zero. In the polynomial derivative the three nonconstant terms have values \(2-6\tau,\ 1-4\tau,\ 3/2-2\tau\), all positive. The polynomial has value \(-8\tau\). This gives gain \(s+8\tau\).

There is another bound \(s+1/8=5/8\) throughout this shallow range. With \(d_0=x+1,\ z=y-d_0,\ h=3d_0^2-8d_0+2\), the flex value \(d_f=r+1\) satisfies \(w(d_f)=1/2,\ w(d_f^2+2)=7/4\). Indeed \(3(d_f^2+2)^2=16+12d_f^3\). Consequently \(w(3d_f^2-8d_f+2)=7/4\). Now \(w(x-r)=1-2\tau>7/8\). Expanding the quadratic \(h\) around \(d_f\) shows \(w(d_0)=1/2,\ w(h)=7/4\). In \(z^2+2d_0z=d_0(h-4d_0+4)/3\) this gives \(w(z)=9/8\), and \(Dz=h-2z\) has value \(7/4\). Hence \(z\) has gain \(5/8\). [One-curve identities](astra_w17_polewindow_graded_lattice.md#L123-L150)

**Two points giving a line for all the others.** If some point \(P_j\) is affine integral, its tangent slope \(m'_j=D'Y_j/D'X_j\) on the good equation is integral. Its raw tangent \(m_j=\lambda+u m'_j\) belongs to the original field. For each point \(P_i\) at infinity use the raw function \(y_i-y_j-m_j(x_i-x_j)\). After dividing by \(u^3\) this is \(Y_i-Y_j-m'_j(X_i-X_j)\), of value at least \(-3\tau_i\) and \(i\)-derivative of value \(-4\tau_i\). Use \(\psi_3\) on every affine point. The block determinant costs at most \(ds\) on this whole case.

Suppose all points reduce to infinity and \(d\ge2\). There is a unimodular change of points over \(K\), followed by reordering, with \(0<\tau_1\le\cdots\le\tau_d\), such that the good-coordinate secant \(m'\) of the first two has \(w(m')\ge-\tau_2\). Here are the details. Start with a point of smallest depth as \(P_1\). Use the local parameter \(z_0=-X/Y\) at the identity, of value \(\tau\). For every other point of the same depth whose initial parameter cancels that of \(P_1\), replace that point by \(P_i+P_1\). Its depth increases. The addition law has linear term \(z_{0,i}+z_{0,1}\), and its error belongs locally to the product of the two parameter ideals, since it vanishes on both identity sections. Its value is at least \(2\tau_1\) in any ordered group. This local-ring argument also applies to noncomplete valuation rings. The point changes preserve \(\Omega_d\) up to sign by translation invariance. Reorder the remaining points. If \(\tau_2>\tau_1\), the difference quotient gives \(w(m')=-\tau_2\). If the two depths coincide then \(P_1+P_2\) still has that depth by construction, and
\[
                (m')^2+A m'=X_1+X_2+X(P_1+P_2)
\]
forces \(w(m')\ge-\tau_2\).

For \(i\ge3\), use the raw residual ordinate
\[
       f_i=y_i-y_1-\frac{y_2-y_1}{x_2-x_1}(x_i-x_1).
\]
In good coordinates it is a constant multiple of \(Y_i-Y_1-m'(X_i-X_1)\). Its value after removing the constant is at least \(-3\tau_i\). Its \(D'_i\)-derivative has value exactly \(-4\tau_i\), since \(w(m'D'_iX_i)>-4\tau_i\). Thus each of these **base-field** relative gains is at most \(s-\tau_i\). Any block on the first \(n\ge2\) points can be completed with these functions. The finitely many elementary additions used to select points are also base-field maps.

**Fourfold upper bound.** If \(\tau_4\ge1/16\), complete the known \(27/16\) threefold cover with the fourth residual ordinate. The total is at most \(27/16+1/2-1/16=17/8\). If \(\tau_4<1/16\), use \(z\) on the first point and \(x_2-x_1\) on the second. The latter has relative gain at most \(s+2\tau_2\), since \(D'X_2\) is a unit and \(w(X_2-X_1)\ge-2\tau_2\). On points 3 and 4 use the two residual ordinates. Their total is bounded by
\[
       4s+1/8+2\tau_2-\tau_3-\tau_4\le17/8 .
\]

**Eventual zero.** If \(\tau_2<1/16\), use \(\psi_3\) on point 1, \(x_2-x_1\) on point 2, and residual ordinates thereafter. The excess is at most \(8\tau_1+2\tau_2-\sum_{i=3}^d\tau_i\le(12-d)\tau_2\). If \(\tau_2\ge1/16\), use the known \(5/4\) square cover and the remaining ordinates. The excess is at most \(1/4-(d-2)/16\). With the affine case and the lower bound of §1 this proves \(\alpha_d=d/2\) for **every \(d\ge12\)**.

**Fourfold lower bound.** We give the fourth prolongation of the pinned threefold divisor. Write \(d_i=x_i+1,\ z_i=y_i-d_i,\ B_i=D_i z_i\), \(R_i=d_i-d_1\), \(k=(z_2-z_1)/R_2\), and \(b=(B_1-2y_1k)/R_2\). The prior divisor gives \(w(R_2)=w(R_3)=7/8,\ w(k)=1/4,\ w(b)\ge7/8,\ w(y_i)=1/2,\ w(B_1),w(B_2)\ge7/4\). In its determinant-one frame two rows gain \(5/8\) and \(D_3\) gains \(7/16\) on the entire three-point field. The two rows are \(A_i=D_i-(D_i Z_3/D_3 Z_3)D_3\) for \(i=1,2\), with integral multipliers and \(Z_j=z_j-z_1-kR_j\). [Threefold divisor, orthogonal tower and row bounds](astra_w17_dimd_subadditivity_and_rlog_model.md#L119-L125)

Adjoin \(R_4\) with independent Gauss weight \(7/8\). The secant identity gives
\[
 Z_4^2+2(y_1+(1+k)R_4)Z_4=R_4(R_4-R_2)(R_4-b).
\]
The right side has value \(21/8\) by Gauss. The linear coefficient has value \(3/2\), giving \(w(Z_4)=21/16\). This time the value already belongs to the prior group. In the graded fraction field, however, the initial right side is a monic cubic polynomial in the new independent initial \(R_4\). Its pole of order three at infinity excludes a square, also when the initial term of \(b\) drops out. The initial quadratic is therefore irreducible, and \(1,Z_4\) is orthogonal.

Direct differentiation, equivalently subtracting the slope of the line in the Weierstrass invariant vector field, gives
\[
 D_4Z_4=3R_4^2-2(R_2+b)R_4+R_2 b-2(1+k)Z_4 .
\]
Its value is \(7/4\) by the independent quadratic term in \(R_4\). For \(i=1,2\), \(w(D_i k)\ge7/8\) from \(D_i k=\pm(B_i-2y_i k)/R_2\). Thus \(w(D_iZ_4)\ge7/4\), while \(D_3Z_4=0\). Correct each \(A_i\) by subtracting \((A_iZ_4/D_4Z_4)D_4\). Both multipliers are integral. The corrected rows keep their gains on the old field, gain at least \(5/8\) on \(R_4\) because its derivative has value at least \(3/2\), and kill \(Z_4\). The row \(D_3\) kills both new generators. The row \(D_4\) kills the old field and gains \(5/8,7/16\) on the new generators. Gauss and the orthogonal quadratic extend these estimates to every rational function. Row operations preserve the determinant, hence every rational logarithmic wedge has cost at least \(2(5/8)+2(7/16)=17/8\). Together the two bounds prove
\[
         \boxed{\alpha_2(E_1^4)=17/8,\qquad
           \lim_{d\to\infty}\big(\alpha_2(E_1^d)-d/2\big)=0.}
\]

The fourth prolongation can be repeated with each fresh independent \(R_i\). The initial cubic always has odd degree in the new variable, the two high-gain rows can again be corrected, and all previous \(D_j\) for \(j\ge3\) kill the new \(Z_i\). This gives \(\alpha_2(E_1^d)\ge 2(5/8)+(d-2)7/16\) for \(d\ge3\). In particular the fivefold still has total defect at least \(1/16\).

## 7. Higher genus

Let \(C/K\) be a smooth projective geometrically connected curve of genus at least one, and let \(0\ne\eta\in H^0(C,\Omega^1)\). Use the same threshold for the product of its pullbacks. After a finite extension take a proper regular split semistable model with reduced fibre and strict normal crossings, subdividing nodes after further extension if necessary. For its relative dualizing line let \(m\) be the minimum vertical order of \(\eta\) along the components. Write \(\pi\) for the extension uniformizer, \(s_C=-m\,v(\pi)\). The form \(\eta'=\pi^{-m}\eta\) extends as a regular dualizing section. Indeed the vertical orders are nonnegative, the generic form is holomorphic and a line-bundle section on a regular model extends across codimension two.

At smooth points a parameter \(t\) with \(dt\) generating the relative line gives \(\eta'=a\,dt=at\,d\log t\) with integral coefficient. At a split node choose local parameters \(x,y\) with \(xy=\pi\), absorbing a unit into one parameter. The relative dualizing generator is \(dx/x=-dy/y\). These are Zariski local descriptions on this strict model. At a node regular parameters cut out the two smooth components and give the étale chart to the split node. Quasicompactness supplies a finite list of rational functions. Properness gives a centre for every valuation, hence a one-point upper cover over the extension with gain at most \(s_C\) in the original frame. On a minimum-order component, \(\eta'\) generates the line at its smooth generic point. Its dual derivation preserves that generic DVR and kills \(\pi\). Taking the product of this same geometrically integral component \(d\) times proves the lower \(d s_C\), including after restriction to the original field or an intermediate field. Over any other finite extension pass to a common further extension. A minimum component persists with nonvanishing normalized form at its smooth generic point, giving the same lower bound there.

For an original-field one-point bound, choose a proper flat model over \(\mathcal O_K\). The image of its coherent relative Kähler differential sheaf in rational differentials restricts to \(\Omega_C^1\) on the generic fibre. Some \(\pi_K^N\eta\) extends to a global section of the image, by localization of global sections on a quasicompact separated scheme. It is locally a finite sum \(a_j\,dt_j\) of integral functions and differentials, hence a sum of \(a_jt_j\,d\log t_j\). At a valuation centre a single summand suffices for the one-dimensional upper test, giving \(\alpha_K(C,\eta)\le N v(\pi_K)\).

Finally each rational witness \(h\in L(C)\) of the semistable cover is a finite linear combination of functions in \(K(C)\) with constant coefficients in \(L\), because geometric integrality makes \(K(C)\otimes_K L\) a field. If \(n_h\) is its support size, §2 retains at most \(M=\sum_h(n_h-1)\) points. We obtain
\[
  0\le\alpha_K(C^d)-d s_C\le M\big(Nv(\pi_K)-s_C\big),\qquad
  \lim_d\alpha_K(C^d)/d=\min_{L/K}\alpha_L(C,\eta)=s_C .
\]
In particular this applies to \(dx/(2y)\) on the smooth projective genus-two curve \(y^2=x^5-x\). The argument establishes the limiting identity for this form without assigning a numerical value to its minimum vertical order. Holomorphy is used in extending the normalized form over horizontal divisors. Higher-dimensional abelian varieties would also require control of the top exterior determinant across their semistable compactifications.

## List A · Remaining questions

1. The least stabilization dimension for \(E_1\) lies between 6 and 12 inclusive. The uniform dimension 12 proved here suffices for exact vanishing and for the limit of the total defect.
2. Eventual **total** vanishing for arbitrary elliptic curves, optimal additive constants in the four-point bound, and numerical minimum vertical orders in individual higher-genus examples remain open here. The stable limit and a dimension-independent bound are proved.
3. The general higher-dimensional abelian-variety case, the global archive height inequalities and a foundational characterization common to all 41 statements remain open.

## List B · Proved or refuted

1. **Proved** the universal fixed-field elliptic limit, the semistable minimum, the all-dimension lower bound and the coefficient bound \(4(v(64\Delta_{\min})-s)\), with all-ranks descent.
2. **Proved** the corrected \(E_{1,3}\) square \(11/8\), its limit \(2/3\), the remaining three dyadic limits and the two wild triadic formulas in all dimensions. **Refuted** the proposed reduction data for the two displayed discriminators and the raw-discriminant universal rule.
3. **Proved** \(\alpha_2(E_1^4)=17/8\) and exact total-defect vanishing from dimension 12. **Proved** the stable-limit analogue for a nonzero holomorphic differential on every smooth projective geometrically connected curve of positive genus over a \(p\)-adic field.

## Verification and custody

The [exact verifier](../checks/astra_w17_universal_cartesian_stable_slope_check.py) checks the identities, changes of coordinates, support sizes, endpoint inequalities, parity and pole-order certificates used above. The all-valuations quantifiers and the passage to arbitrary dimension are proved in the text. The verifier ran with `uv run --offline --with sympy python3 -B`, Python 3.14.6 and SymPy 1.14.0. Each live stage has a 15-second `SIGALRM`. Use `--selftest` for the mutation stage and `--resume --selftest` with the same `--checkpoint` to reuse completed stage records. The checkpoint key covers the verifier source, software versions, pins and stage selection.

The TAR SHA-256 is `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` (346,624 bytes). All 41 regular Lean members, totaling 314,896 source bytes, agreed byte for byte with the base Git objects and working sources. The overlay has identical archive blobs, and all four required research inputs matched their pinned files. Verification used Python and SymPy. The verifier SHA-256 is `7e7ef7ed25539103e74f4f59327efb3c5d47627639db8697c98ca1e2657e4e7f`.

| Fresh stage | Elapsed ns | SHA-256 of deterministic result |
|---|---:|---|
| custody | 3,278,232,209 | `da23b8c2b8b7c15666fc987791cb854e60935ffd8d465770f9a6cc8c4538c221` |
| invariants | 30,338,709 | `cb01e11a413a41eb213c31e8265acb1020b28cf36659a3c547e105fdd762f32c` |
| semistable identities | 102,810,959 | `544617780111bf9540cffe4aaae1511d9ac4509efbc7b6c8aabe78f937a9472d` |
| interpolation | 44,868,583 | `86fab8a1e73414abd97924a10b91fe0bd6e693b6c7c38d512aef1dd51da9c861` |
| multiplicative twist | 8,737,167 | `6f07077eca1d9573562b88fcab2eaab70724b8e4e7a8c1978347124c0dc43cba` |
| Frey chart | 86,881,875 | `fc5127cba2dc1e538480431058c5b85de2649e9cd445e93cb9493a2cab4278c2` |
| Frey weights | 284,875 | `c0c51468624cd8b7513ad6cd5ad6ee64108dc69f7209bb1e288849a18e94f102` |
| triadic powers | 13,706,583 | `b147de078905a0801bc7d7d6fd241085a45db43e7924d1077814a31b81f388b2` |
| fourfold identities | 28,381,333 | `fc8bd05bbf41b452ff4dd3dd8e5b14eece548b459a7174c5cb499579d85d79a0` |
| fourfold inequalities | 1,246,000 | `d3571037c8545e79f3febf20943e51574483b0218cd1e6e31bfd2a973571d152` |
| ten rejected mutations | 123,219,750 | `116465e8b5e4f06571d942a4b1536de82d4d9d49597dc0fec96308b85e8f49e1` |

The fresh run took **3,729,432,209 ns**. Resume took **1,131,374,792 ns**, including a fresh **1,126,396,125 ns** custody stage and ten reused stages. Both exited zero with result SHA-256 `ae8e1b2457e95399f9778b90634aa15fe6c3ce2d632844b4732a6ec36387f390`. These elapsed times cover the verifier's staged work and checkpoint I/O. The wiki submission carries the digest of the completed report.
