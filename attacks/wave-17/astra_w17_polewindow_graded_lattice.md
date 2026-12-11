# Two pole orders, four logarithmic lattices and the quartic slope

Wave 17, Phase IV, Lane 1. Research pin `1782802122af0feebd8320104fc641a488bc0501`. All arithmetic slopes use the additive normalization $v(2)=1$, including over a ramified field. A tensor power is written $\omega^m$.

## Executive Summary

Over $K=\mathbb Q_2(2^{1/4})$ the exact scalar slope of $E_0$ in its original differential is **$7/8$**. Two rational functions cover every valuation ring. At the critical divisor the successive residue extensions have equations $X^2=1/t$ and $Z^2+Z=1+1/X$. The second has a simple pole on its right side. This certifies the lower bound even for rational functions with coefficients in the entire quartic field.

Each of the four requested $\mathbb Q_2$ curves has one explicit divisorial inequality cutting out its **entire graded lattice**. The respective slopes of $E_1,E_2,E_3,E_*$ are $7/8,5/4,5/6,7/8$. The pole-order-two and pole-order-three norms distinguish even those examples with the same scalar slope. The two type-II curves give a counterexample to uniformity on $(\mathrm{II},6,6,4)$. These are independent, same-family algebraic verifications. Google/Anthropic cross-family certification of the W16-6P5 leads is pending.

The stated one-point isogeny map has a horizontal obstruction already in degree two. Its exact replacement lands in the lattice allowing both kernel points. The differential is preserved. Above the target's critical divisor a new source function has logarithmic derivative of value $5/8$, while the target functions there all have value at least $5/4$ whenever their derivative is nonzero.

Two monic functions suffice for the entire finite disc window on every genuine pointed curve of positive genus. They also give the finite-place forms evaluation bound with the same tangent and marked evaluations. The four independent archive rows are **1, 2, 6, 7**. Rows 1 and 6 are genus zero. For 2, 6 and 7 we supply the geometric chart arguments that, combined with the existing conditional ring theorems, prove the forward comparisons on paper. Row 1 has a precise intercept loss on its native route and a proved alternate route using a smaller archive premise. The absolute Diophantine inequalities, the converse global height estimate and the proposed common theory of all 41 statements remain open. No new Lean theorem is claimed. [Archive definitions](../../statements_only/statements_only/SharpMordellConjecture.lean#L436-L449) · *Four independent rows and Pair 5* *(private archive)* · [Calibration](../../calibration/ATLAS.md#L11-L27)

## Gate C strength ledger

Columns use the literal archive statements. **A** denotes `AbcInequalityRationals`, **M** `SharpMordellConjecture`, **R** `ExtendedRiemannHypothesis`, **H** `ArtinHolomorphy`, **Z** `DedekindConjecture` and **D** the Wave 1 Frey-newform assertion $m_f\ll_\epsilon N^{2+\epsilon}$. **U** means *unconditional special case or auxiliary theorem*, proved without that column's conjecture. **I** means *narrow class impossibility*, proved by the indicated counterexample without that conjecture. **$\le$** means the stated restricted consequence follows from the column's assertion. None of these symbols asserts logical independence.

| Claim and scope | A | M | R | H | Z | D |
|---|---|---|---|---|---|---|
| G1. Finite window, marked evaluation and the two explicit normalizations | U | U | U | U | U | U |
| G2. One finite test is insufficient uniformly. The fixed complex endpoint is independent | I | I | I | I | I | I |
| G3. Rows 2, 6, 7 as implications **from their disc premises**. Row 1 with the smaller premise or the normalized intercept | U | U | U | U | U | U |
| G4. Changing height units alone cannot absorb the native Row 1 intercept. A bounded additive inverse comparison fails on the cusp family | I | I | I | I | I | I |
| G5. Exact local graded lattices, scalar slopes and pole norms, including the quartic | U | U | U | U | U | U |
| G6. Finite-divisor criterion for the logarithmic derivation ideal, and its verification on these curves | U | U | U | U | U | U |
| G7. Two-mark pullback and filtered inertia identification | U | U | U | U | U | U |
| G8. One-mark pullback, uniform type-II slope, and an additive correction depending only on filtered inertia | I | I | I | I | I | I |
| Previously proved equivalence of the restricted triple bound and qualitative rational abc | U | U | U | U | U | U |

On primitive rational triples the all-$\epsilon$ restricted forms bound is $\Leftrightarrow$ ordinary all-$\epsilon$ rational abc by the two-sided height estimate and absorption of a log-log error. For the bound itself the Gate C relations are $\mathrm{bound}\le\mathrm A$ and $\mathrm{bound}\le\mathrm M$. A implies qualitative rational abc directly and M implies it by pointed-line specialization. The reverse direction with the particular tower in A remains open. No implication from these local computations to any of the six full assertions is established. The conductor in the forward rows is the base-field bad-prime sum with absolute-field discriminant, and the archimedean mass uses ordinary complex area with the archive's infinite-place multiplicities. [Triple comparison](../wave-16/fable_review_w17_phase4_and_listb.md#L111-L116) · [Explicit constant comparison](../wave-12/astra_w12_p1_sharp_mordell_to_abc_lean.md#L21-L34) · [Frey and strength-ledger distinction](../wave-16/fable_review_w17_phase4_and_listb.md#L16-L30)

## 1. What two pole functions give at a finite place

**G1.** Let $C/F$ be smooth, proper and geometrically integral, let $P$ be rational, and fix a genuine order-one Laurent expansion of the algebra of functions regular off $P$. Work in a scalar field of the archive disc witness. Keep its expansion $\iota$ and tangent $\mu$ fixed. At a finite place suppose there are monic bounded functions $f,l$ with their only poles at $P$, of coprime positive orders $a,b$. For a marked disc require their evaluated values at the split marks to be integral. Then every order $k\ge 2g$ has a bounded monic witness, integral at the same marks. Taking $a=2g,b=2g+1$ reduces the $2g+1$ order tests to two. The quantifiers on $\mu$, the field, the map, the characters, finite support and the global sum are retained. [Window](../../statements_only/statements_only/SharpMordellConjecture.lean#L44-L60) · [Marked window and reductions](../../statements_only/statements_only/SharpMordellConjecture.lean#L178-L198) · [Preceding normalization theorem](../wave-16/astra_w16_audit_6p4_duality_and_z5.md#L221-L243)

**Normalization.** Complete the coefficient field at the place, writing $L$ for the field and $R$ for its complete DVR. A basis of functions with distinct pole orders shows that order and leading tangent normalization extend to the scalar span. The map on its field is injective by geometric integrality. The degrees of $f,l$ as maps to the projective line are $a,b$, hence $[L(C):L(f,l)]$ divides $\gcd(a,b)=1$. Put $T=1/f$. In the given expansion $T=X^a$ times a unit of $R[[X]]$. Successive reduction modulo $T$ gives the finite free basis $X^j$ for $0\le j<a$ over $R[[T]]$. The $T$- and $X$-adic topologies here are equivalent. In the fraction fields the $X$-orders of the smaller field are $a\mathbb Z$ and the order of $l$ is $-b$. The distinct cosets of $1,l,\ldots,l^{a-1}$ force the full local degree $a$. Thus the tensor of $L(C)$ with $\operatorname{Frac}R[[T]]$ over $L(T)$ is the field $\operatorname{Frac}R[[X]]$.

Normalize $\mathbb P^1_R$ in $L(C)$. Excellence makes this a finite normal proper surface, flat over $R$ by torsion-freeness. Over the closed point $T=0$ the completed finite algebra is normal by excellence, with total fraction field just computed. Its integral closure is $R[[X]]$. There is a unique point above $T=0$ in the closed fibre, smooth and rational. The section $P$ there is $X=0$. Indeed $T=X^a$ times a unit and the generic zero is $aP$. Each geometric special component surjects to the line under the finite map and meets this smooth point. Thus there is one component, generically reduced. The normal surface is $S_2$, so the Cartier special fibre has no embedded points. Perfectness of the residue field preserves reducedness geometrically. The fibre is geometrically integral of arithmetic genus $g$ by flatness.

**Riemann–Roch and descent.** On this possibly singular fibre the dualizing sheaf is torsion-free of rank one of degree $2g-2$. A nonzero section of its twist by $-(k-1)P$ would inject $\mathcal O$ into a negative-degree rank-one torsion-free sheaf. Serre duality gives $H^1(\mathcal O((k-1)P))=0$ for $k\ge2g$. Proper finiteness, the uniformizer exact sequence and Nakayama give the same vanishing over $R$. The sequence for the last principal part at $P$ therefore lifts its coefficient $1$. The resulting $f_k$ has $X^k f_k\in R[[X]]^\times$ with constant term 1. Integral $f$-values keep the specializing marks off $P_s$ because a finite value of $f$ specializes away from $f=\infty$. These sections evaluate $f_k$ integrally. For descent, choose a number-field pole basis monic in the $\iota$ frame. Each basis function has bounded coefficients after clearing a power of the uniformizer on the model. Retain the leading coefficient exactly and approximate the finitely many lower coefficients over the dense number field. All expansion errors are then integral, as are the finitely many evaluation errors. The number-field basis combinations give the finite sums required in the archive.

**The finite forms clause.** At the component valuation in this formal chart, $\partial_X R[[X]]\subset R[[X]]$ and differentiation does not lower the $\pi$-order of a fraction. Hence every $d\log u$ has integral coefficient in the $dX$ frame at that vertical prime. For an admissible logarithmic tensor, the existential multiplier in its valuation ring yields the same integrality for its $m$-differential coefficient. Choose an actual relative étale parameter near $P_s$, whose differential differs from $dX$ by a formal unit. On that smooth neighborhood the coefficient has no horizontal pole, since the tensor is regular off the marked horizontal sections and these miss $P_s$. Normality now extends it across the closed point by the height-one criterion. If the value is $a_0(dt)^m$ at $P$, its constant term satisfies
\[
                    |a_0|_v\,|\mu\, (jt)'(0)|_v^m\le1.
\]
Here $j$ is the original expansion and $t$ the archive parameter. Scalar extension preserves the logarithmic condition by restriction of valuations and pullback of the witness. If two different splitting fields occur, make this comparison in their compositum and use the local degree weights. This proves a forward finite **inequality**. Equality of the optimized disc and forms heights does not follow. [Intrinsic finite and infinite witnesses](../../statements_only/statements_only/SharpMordellConjecture.lean#L407-L441) · [Field descent at the ring level](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3774-L3823)

**Worked normalizations.** For $y^2=x^{2g+1}-c x$ take $(g,c)=(1,2),(2,1)$ only. On the second affine chart set $r=1/x$ and $v=y/x^{g+1}$. Then
\[
             v^2=r-c r^{2g+1},\qquad T=1/x^g=r^g .
\]
On the overlap these formulas are inverse. Both affine charts are finite over their charts of $\mathbb P^1_{R}$ for $f=x^g$ and $T=1/f$. The generic curves are smooth. The special affine equations are geometrically integral since the odd-degree right side on the finite chart is nonsquare, including at 2. Their generic special points are regular, and the hypersurfaces are Cohen–Macaulay. Serre's criterion makes the glued model normal. Above $T=0$ it has parameter $v$, with $r=v^2$ times an integral unit of constant term 1 by the integral implicit-function theorem. These are the actual finite normalizations. For $g=2$, $x=y^2/(f^2-1)$ recovers the missing function from $f,y$. The functions with the requested consecutive monic principal parts are

| Curve | Starting orders | Functions in the full window, in order |
|---|---|---|
| $E_0$ | $x,y$ of orders 2, 3 | $x,y,x^2$ |
| Bolza | $x^2,y$ of orders 4, 5 | $x^2,y,x^3,xy,x^4$ |

The checker verifies the inverse, the formal implicit equation through order 26 and every window principal part. Integrality to all orders follows from the displayed unit equation. The $E_0$ surface at $(2,x,y)$ has defining equation in the square of the maximal ideal, so it is singular there. The two affine sections $(-1,\pm1)$ have integral evaluations and coincide in its special fibre. Thus disc witnesses alone do not certify smooth reduction of the whole curve or étaleness of its marks.

**G2, sharpness and the infinite place.** Testing order $2g$ alone can succeed on $y^2=x^{2g+1}-1/\ell$ at an odd prime $\ell$ with $x=X^{-2}$. Then $x^g$ is monic and bounded. The coefficient of $y$ at order $2g+1$ is $-1/(2\ell)$ in the positive-leading branch. Every other monic witness differs by a polynomial in $x$ and has the same offending coefficient. At an archimedean place fix $k=4g$ and $1/k<\lambda<1/(k-1)$. In a rational local parameter use $t=sX/(1+\lambda X^{k+1})$ for small positive rational $s$. The monic normalized pole rows of order $j\le k$ converge in coefficient supremum norm to $X^{-j}(1+\lambda X^{k+1})^j$. This follows by analyticity near $t=0$ and Cauchy's estimate on the closed $X$-disc. For $j<k$ the nonleading coefficients are bounded strictly below 1. The pivots at $-j$ of the lower rows tend to the identity matrix, so boundedness forces any lower correction coefficients to stay bounded. At exponent 1 only the top limiting row contributes, with coefficient $k\lambda>1$. Thus the fixed complex expansion can pass all earlier tests and fail the last one. This quantifies over alternative monic functions at that expansion. The global height can also choose a different expansion. [Full endpoint argument](../wave-16/astra_w16_audit_6p4_duality_and_z5.md#L234-L242)

## 2. Disposition of the four transfer pairs

**G3–G4.** The four *independent* rows are the following. The other positive-genus marked receiver, Pair 5 at L674, follows from Pair 7 by `DivisorFormsAt → CanonicalHeightWith` at the same constants. Pairs 3 and 4 already have unconditional Lean implications. All four numbered independent arrows point from a disc premise to forms. The widely discussed inverse comparison is a separate assertion. [Pair census and reduction](../wave-12/gateb_lean_audit_w12_m81_m83_m87_m88_fable.md#L218-L245) · [Exact receiver for Pair 5](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4813-L4820)

| Pair and literal receiver | Finite contribution | Remaining input or obstruction |
|---|---|---|
| **1**, L593, genus zero, `DivisorFormsAt`, `nestedBound 24 s + 4*s` | Diameter on the pointed line. The positive-genus window has no application | Native `SharpMordellDisc + Least` supplies the normalized disc infimum. For $[F:\mathbb Q]>1,\ n>2$ its printed intercept acquires a base-degree factor. The smaller `DiscMordell` clause or the sharper `NormalizedLineIntercept` completes the forward implication. |
| **2**, L594, positive genus, `PairHeightDiagonal → DivisorFormsAt`, `nestedBound 23 s + 4*s` | Two functions close the marked window and the finite evaluation bound. To apply the ring *premise* one must also build `DivisorReduction` at good primes | Smoothness of the affine model and finite unramified marked quotient come from `IsGoodOutside`. The construction below supplies them on paper. The complete disc premise already includes the archimedean witnesses. |
| **6**, L677, genus zero, `LineHeightWith → DivisorFormsAt`, `ack 16 (s+5) + 4*s` | Diameter and a degree-one coordinate give the line chart on every split | Riemann–Roch on the rationally pointed genus-zero curve and the complex mass dictionary give the general scheme comparison on paper. The ring estimate uses the stated relative degree from the start. |
| **7**, L678, positive genus, `PairHeightAt → DivisorFormsAt`, `ack 19 (s+5) + 4*s` | Same two-function marked finite comparison on each split. `PairHeightAt` already accepts the scheme pair | The affine algebra, reduced ideal, evaluation characters and mass comparison give `HasDivisorChart` below. No smooth special-fibre model or new sign assumption is required in this comparison. |

**Scheme-to-ring proof.** Expand at the rational distinguished point in any rational uniformizer, using its completed local field. In L126–127 a valuation ring containing the constant field has a centre by properness. A nontrivial such ring is the DVR at a closed point, since any proper overring of a DVR in its fraction field is the field. The ring at $P$ contains no element of negative $P$-order. Every other ring contains one, by Riemann–Roch applied to a function with its sole pole at $P$. Thus `regularOff` is precisely the image of $A=\Gamma(C-P,\mathcal O)$. This is a smooth affine curve algebra with fraction field $F(C)$. Its missing pole orders number $g$ by Riemann–Roch, with $g=\dim H^0(C,\Omega^1)$ as in L268–270. The vanishing ideal of the reduced marks has quotient the product of their residue fields, by affineness and the Chinese remainder theorem. It is nonzero, radical, and its quotient has dimension $\deg\Delta$. With empty marks use the unit ideal. After the splitting extension, the scalar span algebra is the affine algebra of the base-changed punctured curve. Evaluation at the distinct split sections gives the required characters and exhausts the finite quotient's characters. The marked basepoint is the unique lift over the original rational point.

For an intrinsic $m$-section on the split curve, choose $N$ bounding its pole orders at the marks. Multiplication by $c^N$ for any affine $c$ vanishing at all marks makes the tensor a global section of $(\Omega^1)^{\otimes m}$ on the affine. There its module is generated by products of $m$ ordinary differentials of elements of $A$, exactly the archive span. Regularity and evaluation at the distinguished point are in its completed DVR. For the mass comparison choose any nonconstant $\phi$ in the affine ring and write the coefficient in the $(d\phi)^m$ frame as $a/b$ in its fraction field. Both the intrinsic mass in the original $dt$ frame and the character sum for $\phi$ integrate $|\eta|^{2/m}$. The complex area change of variables gives this identity on the complement of the finitely many branch, exceptional and pole values. Removing these sets preserves the nonnegative integral, including in the divergent case. The conjugate embeddings are treated individually. The single tangent rescaling across places cancels by the product formula. This supplies the `SectionChart` comparison, including its field-generation clause. [Section-chart definition and transfer](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4286-L4337) · [Divisor chart](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4361-L4380) · [Geometric section dictionary](../wave-16/astra_w16_audit_6p4_duality_and_z5.md#L22-L31)

**The extra input for Pair 2.** At each good prime use the smooth proper $R$-model and the closed étale marked subscheme given by archive L326–329, now with $R$ the valuation DVR in $F$. The subscheme is finite étale by properness. Its generic rational distinguished component extends as a disjoint section $P_R$ because a finite étale algebra over a normal DVR is normal and contains the generic idempotents. The other components give the finite étale closure of the reduced marks. The geometric fibres of a smooth proper family have locally constant numbers of connected components. Their generic number is one, so the smooth special fibre is geometrically integral. The complement of $P_R$ is affine, since the section has positive degree on each fibre and is relatively ample. Its algebra $B$ is smooth over $R$ and spans $A$ after extension to $F$. The contracted ideal cuts out precisely that finite étale closure by flatness, including the empty case.

Choose a local relative parameter at the closed point of $P_R$, rational on the generic fibre and a generator of the conormal along the section. The generic Laurent expansion has coefficients in $F$, and the completed integral local ring is $\widehat R[[X]]$. For $f\in A$, membership in $B$ is equivalent to nonnegative vertical order since all horizontal poles lie on $P_R$ and the model is normal. It is also equivalent to integrality of all Laurent coefficients, because after clearing the vertical order a nonzero reduction on the irreducible special fibre has a nonzero Laurent germ at the smooth point. Powers of the section parameter clear its horizontal pole there. Conversely every integral section has bounded Laurent expansion. The principal-part sequence in §1 over $R$ supplies all monic witnesses over $F$ in this integral parameter, whose tangent factor against the original generic expansion lies in $F^\times$. This constructs all fields of `HasReductionChart`, using the good model specifically where the archive requires it. Together with the printed conditional result it proves the **implication**, at the stated $+4s$ loss. [Good scheme input](../../statements_only/statements_only/SharpMordellConjecture.lean#L326-L344) · [Ring output](../../statements_only/statements_only/SharpMordellConjecture.lean#L183-L198) · [Pair 2 reduction](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4901-L4938)

**Genus zero and the constants.** On a smooth proper genus-zero curve with rational $P$, $\ell(P)=2$ and a nonconstant member has one simple pole. Its degree-one finite map to $\mathbb P^1$ is an isomorphism over $F$. The reduced marked polynomial in this coordinate is monic and has the archive divisibility property. On a split use the reciprocal of the coordinate translated by one marked value as parameter, obtaining exactly the translated line characters in `HasLineChart`. For at least two marks of local diameter $D_v$, $d\log((z-a)/(z-b))$ for a diameter pair achieves $D_v$ in the reciprocal-coordinate frame at infinity. For the upper bound normalize the marks to integral unit diameter. The Gauss derivative does not decrease valuation and the denominators of a marked section have unit Gauss norm and unit constant term. This gives the finite evaluation inequality at every $m$. The section-chart and area arguments give the forward ring constant $\frac12\log(256/\pi)[F:\mathbb Q]\le 4s$. Thus the literal chart implications for 6 and 7, and the alternate route for 1, apply to all geometric inputs of their stated kinds. [Line comparison](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4834-L4871) · [Split transfer](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L4939-L4957)

Specifically, write $G=\mathrm{nestedBound}(24,s)$ and $d_F=[F:\mathbb Q]$. The native genus-zero premise bounds $\mathrm{diffHeight}/[E:\mathbb Q]$ by $(1+\epsilon)P.\mathrm{conductor}+G$. The receiver divides by $[E:F]$. The prime sum and field discriminant scale correctly, since $d_F P.\mathrm{conductor}\le\sum_{v\in S}\log N v+\log|\mathrm{discr}F|$. The intercept becomes $d_FG$. Two marks give zero projective difference height, and $d_F=1$ has no loss. For stable higher-degree bases this argument needs $G/d_F$ in the native units. Alternatively $d_F\,\mathrm{ack}(19,s+5)\le G$ is proved for the separate smaller `DiscMordell` clause. This identifies exactly what the unit conversion proves. The native implication itself remains open. The reverse bounded-error height comparison is genuinely false on the primitive cusp triples, whose disc height is $\log H$ and whose limiting forms height is $\log H-\tfrac12\log(1+\log(H/\delta))+O(1)$. The effect persists on the fixed elliptic family in the preceding audit. Consequently shrinking the finite test count cannot deliver a uniform inverse with additive constant. Producing an absolute upper bound from the conductor likewise requires a global height inequality beyond the transfer. [Exact normalization](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5089-L5131) · [Smaller-premise route](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5045-L5080) · [Archimedean cusp](../wave-16/astra_w16_audit_6p4_duality_and_z5.md#L67-L74)

## 3. From logarithmic derivatives to a graded basis

Write $k=\mathbb Q_2$, $L=k(E)$, $\omega=dx/(2y)$ and $df=(Df)\omega$. On a short equation $y^2=F(x)$, $Dx=2y,\ Dy=F'(x)$. For a valuation ring $W$ over the base DVR, an element $f\omega^m$ is admissible there precisely when some nonconstant $u\in L^\times$ has
\[
                  w(f)\ \ge\ m\,w(Du/u).                                      \tag{1}
\]
Zero is always admissible. This is the additive version of L413–414. The corresponding Laurent statement L91–93 follows by extension and contraction of valuation rings after embedding the function field, cancelling the same differential frame in numerator and denominator. We write $L_m(E,O,2)$ for these forms restricted to $f\in H^0(E,\mathcal O(mO))$. This finite-place lattice uses the specified horizontal pole budget. Unit mass is an additional archimedean condition. For the scalar line $\alpha$ is the limiting least admissible scalar valuation per tensor degree. The covers here give an attained bound at every valuation and a matching divisor, so over $\mathbb Q_2$ scalars give the least required $2$-valuation $\lceil m\alpha\rceil$. For rational coefficients intersect the lattice with $\mathbb Q(E)$, equivalently take $\mathbb Z_{(2)}$ in the bases below.

**G5.** The table gives monic pole coordinates up to odd unit factors, their values at the indicated divisorial valuation $w_*$, and $\alpha$. Within a row $d,z,h$ name functions on that row's curve. Use $w_*(2)=1$.

| Curve | $d$ of order 2 | $z$ of order 3 | $h$ of order 4 if used | $(b_d,b_z,b_h)$ | $\alpha$ |
|---|---|---|---|---|---|
| $E_1:\ y^2=x^3-x$ | $x+1$ | $y-d$ | $3d^2-8d+2$ | $(1/2,5/4,17/8)$ | $7/8$ |
| $E_2:\ y^2=x^3+4x$ | $x-2$ | $y-2x$ | — | $(7/4,9/4,-)$ | $5/4$ |
| $E_3:\ y^2=x^3+x$ | $x-1$ | $y-d$ | — | $(2/3,1/2,-)$ | $5/6$ |
| $E_*:\ y^2=x^3+2x+2$ | $x$ | $y-x$ | $x^2+2x+2$ | $(1/2,3/4,13/8)$ | $7/8$ |

In degree $m$ an exact $\mathbb Z_2$-basis is
\[
     \boxed{\quad 2^{\lceil m\alpha-i b_d-j b_z-k b_h\rceil}
                      d^i z^j h^k\,\omega^m,\qquad 2i+3j+4k\le m.\quad}          \tag{2}
\]
Here $j=0,1$. With $h$ present use $i=0,1$ and $k\ge0$. Without $h$ use $i\ge0,\ k=0$ and omit $b_h$. This includes $m=0$. Each displayed monomial has a different pole order and there is exactly one at each available order $0,2,3,\ldots,m$, so Riemann–Roch gives a field basis.

**Proof principle, upper.** For a finite set of rational witnesses put $R_w=\min_u w(Du/u)$. It suffices to prove, at every valuation,
\[
  R_w\le\alpha A,\qquad n_G R_w\le (n_G\alpha-b_G)A+w(G)
       \quad(G=d,z,h\text{ when present}),\qquad A=w(2)>0.                    \tag{3}
\]
Add the first inequality $m-2i-3j-4k$ times and the others with multiplicities $i,j,k$. Rounding upwards gives (1) for each vector and for its integral span, with one minimizing witness for the whole sum. Values in the case tables below use units of $A$, denoting rational linear inequalities in the divisible hull of the ordered group. Positive rational linear combinations therefore apply in every rank.

**Proof principle, lower.** Give a rational subfield $k(H)$ a weighted Gauss valuation. Its value on a polynomial is the minimum of its coefficient weights plus the monomial weights, even at a tie. Consequently $w(P'(H))\ge w(P(H))-w(H)$, also for fractions by the quotient rule. Suppose $1,e_2,\ldots$ is an orthogonal field basis in the indicated extension and $w(DH/H),w(De_i/e_i)\ge\alpha$. Leibniz and the Gauss inequality give $w(Du/u)\ge\alpha$ for **all** $u$. A witness attaining equality makes the lower threshold closed. This differentiates characteristic-zero rational coefficients *before reduction*. Purely inseparable residue extensions specify an orthogonal basis. Gauss differentiation on the rational base gives the coefficient bound.

For the two $h$ rows, write a function as $\sum_{i,j}d^iz^j P_{ij}(h)$ over $k(h)$. Residue independence proves orthogonality between these four summands and Gauss proves it inside each polynomial. For the two $d$ rows use $P(d)+zQ(d)$. Thus at $w_*$ inequality (1) is exactly the separate lower bound on every coefficient in (2). The following constructions prove both this independence and all of (3).

### 3.1. The source of the isogeny, $E_1$

The identities controlling the chart are
\[
 \begin{split}
 q=y=d+z,\quad z^2+2dz&=d(d^2-4d+2)=d(h-4d+4)/3,\\
 Dd=2q,\quad Dz&=h-2z,\qquad Dh=(12d-16)q .
 \end{split}
\]
Write $a=w(d), b=w(z), c=w(h)$. A cover is $\{z,h,d\}$ (the first two suffice). In the tables a displayed $R$ means an upper bound for $R_w$.

| Region | Forced values | $R$ and witness |
|---|---|---|
| $a<1/2$ | $c=2a,\ b=3a/2$ | $a/2$, $z$ |
| $a>1/2$ | $c=1,\ b=(1+a)/2$ | $(1-a)/2$, $z$ |
| $a=1/2,\ 1\le c<2$ | $b=1/4+c/2$ | $c-b$, $z$ |
| $a=1/2,\ c=2$ | $b\ge5/4$ | $2-b$, $z$ |
| $a=1/2,\ 2<c\le17/8$ | $b=5/4$ | $c-b$, $z$ |
| $a=1/2,\ c\ge17/8$ | $b=5/4$ | $3-c$, $h$ |

For $a\ne1/2$ the unique smallest term of $d^2-4d+2$ is $d^2$ or $2$. The linear term of the quadratic in $z$ has coefficient of value $1+a$ above half its constant value. For $a=1/2$ use the second expression for that constant, splitting at $c=2$. The tie gives the indicated lower bound, which suffices even for arbitrarily large $b$. Here $w(q)=1/2$ and $w(Dh)=3$. Substitution in the six linear rows gives
\[
          R\le7/8,\quad 2R\le5/4+a,\quad 3R\le11/8+b,\quad 4R\le11/8+c.
\]

Take the Gauss base $H=h$, $w(h)=17/8$, residue $\mathbb F_2(t)$ with $t=\overline{h^8/2^{17}}$. The two quadratics with unit leading coefficient force $a=1/2,b=5/4$ at every extension. For example $h=3d^2-8d+2$ forces the constant and quadratic terms to balance. Reducing the units
\[
                    X=d/(h^4/256),\qquad Z=z/(h^2/8)
\]
gives $t\bar X^2=1,\ \bar Z^2=\bar X$. The element $1/t$ has odd order at $t=0$, and $\bar X$ has odd order at $\bar X=0$ in the resulting rational field. Each step has residue degree two. The degree upstairs is at most four, hence $1,d,z,dz$ is orthogonal. The gains for $d,z,h$ are $1,7/8,7/8$. This proves necessity for the whole lattice.

### 3.2. The target of the isogeny, $E_2$

Set $q=x=d+2$. The curve becomes
\[
        z^2+4qz=q d^2,\qquad Dd=2z+4q,\qquad Dz=3d^2+4d-4z .
\]
Use $\{d,z\}$. With $a=w(d), b=w(z)$, for $a<1$ we have $w(q)=a,\ b=3a/2$ and $z$ gives $R=a/2$. For $a=1$, put $c=w(q)\ge1$. Then $b=1+c/2$ and $z$ gives $R=1-c/2$. For $a>1$, $w(q)=1$. For $1<a<5/2$ we have $b=a+1/2$, and for $a\ge5/2$ we have $b\ge3$. These follow from the quadratic by comparing $3=w(4q)$ to half the value of $qd^2$. For $1<a\le7/4$, $z$ gives $R=a-1/2$. For $a\ge7/4$, $d$ gives $R=3-a$. These rows imply
\[
                   R\le5/4,\qquad 2R\le3/4+a,\qquad 3R\le3/2+b .
\]

Give $H=d$ Gauss weight $7/4$ and put $t=\overline{d^4/128}$. The quadratic forces $w(z)=9/4$. For $Z=z/(d^3/8)$ it gives $\bar Z^2=1/t$. The odd pole at zero proves irreducibility, so $1,z$ is orthogonal **despite the coincident value cosets**. Both $d$ and $z$ have gain $5/4$. This proves (2) for every degree.

### 3.3. The type-II control, $E_3$

Here $q=y=d+z$ and
\[
 z^2+2dz=d^3+2d^2+4d+2,\qquad Dd=2(d+z),\qquad Dz=3d^2+4d+4-2z.
\]
Use $\{d,z\}$. For $a=w(d)<1/3$, $b=w(z)=3a/2$ and $z$ gives $a/2$. At $a=1/3$ we have $b\ge1/2$ and $z$ gives $2/3-b$. For $1/3<a\le2/3$ we have $b=1/2$ and $z$ gives $2a-1/2$. For $a\ge2/3$ the same $b$ holds and $d$ gives $3/2-a$. The constant and cubic terms give these quadratic Newton bounds, including the tie at $1/3$. They yield
\[
                   R\le5/6,\qquad 2R\le1+a,\qquad 3R\le2+b .
\]
Take $H=d$ of Gauss weight $2/3$. The equation forces $w(z)=1/2$ outside the base group $\frac13\mathbb Z$. Thus $1,z$ is orthogonal by disjoint cosets. Both derivatives attain gain $5/6$. This proves the scalar and all nonconstant coefficient bounds independently of a Tate-cell formula.

### 3.4. The second type-II curve, $E_*$

The equalities needed at ties are
\[
 \begin{split}
 q=y=d+z,\quad q^2=d^3+2d+2,\quad h=d^2+2d+2,\qquad
 z^2+2dz=(d-3)h+6d+8,\\
 Dq=3d^2+2,\qquad Dz=3h-8d-2z-4,\qquad Dh=4(d+1)q .
 \end{split}
\]
Use $\{q,z,h\}$ and $a,b,c$ as in §3.1. For $a<0$, $w(q)=b=3a/2,\ c=2a$, and $q$ gives $a/2$. For $0\le a<1/3$, $w(q)=3a/2,\ b\ge a,\ c=2a$ and $q$ again gives $a/2$. At $a=1/3$, $w(q)\ge1/2,\ b=a,\ c=2a$ and $q$ gives $2/3-w(q)$. For $1/3<a<1/2$, $w(q)=1/2,\ b=a,\ c=2a$, and $q$ gives $2a-1/2$. For $a>1/2$, $b=w(q)=1/2,\ c=1$, and $q$ gives $1/2$. At $a=1/2$ we have $w(q)=1/2,\ c\ge1$:

| Range of $c$ | $b$ | $R$ and witness |
|---|---|---|
| $1\le c<3/2$ | $c/2$ | $c-b$, $z$ |
| $c=3/2$ | $\ge3/4$ | $c-b$, $z$ |
| $3/2<c\le13/8$ | $3/4$ | $c-b$, $z$ |
| $c\ge13/8$ | $3/4$ | $5/2-c$, $h$ |

Indeed $(d-3)h$ competes with $6d$ at $c=3/2$. The linear coefficient of the quadratic has value $3/2$. In the first three rows $3h$ is the unique smallest term of $Dz$. The resulting bounds are
\[
             R\le7/8,\quad 2R\le5/4+a,\quad
             3R\le15/8+b,\quad 4R\le15/8+c .
\]

Give $H=h$ Gauss weight $13/8$, set $t=\overline{h^8/2^{13}}$. The $h$ equation forces $a=1/2$ and the $z$ equation forces $b=3/4$. Scale by $X=d/(h^4/64),\ Z=z/(h^6/512)$. The two initial equations are
\[
                     t\bar X^2=1,\qquad t\bar Z^2=\bar X .
\]
The second right side after division is $\bar X/t=\bar X^3$. Its valuation at $\bar X=0$ is three in $\mathbb F_2(\bar X)$, proving nonsquareness. Thus $\{1,d,z,dz\}$ is orthogonal over $k(h)$ by the successive residue degrees $2,2$. At this divisor the gains for $h,d,z$ are $7/8,1,7/8$. In particular, for a coefficient $A(h)$ use $w(DA)\ge w(A)+7/8$ even when its leading residue is a square. If the leading derivative vanishes it can only improve this inequality. For $Dq$, the two lowest terms in $3d^2+2$ cancel. Substituting $3h-6d-4$ gives $w(Dq)=3/2$. This checks explicitly the potential characteristic-two error without differentiating the residue identities. Combining the lower and upper bounds proves (2). The two type-II slopes differ by $1/24$.

## 4. Which geometric data determine the log lattice?

**G6.** At a divisorial valuation $v$, use the fractional ideal
\[
       J_v(D)=\sum_{u\in L^\times}\mathcal O_v\,Du/u,\qquad
       \delta_v=\operatorname{ord}_v J_v(D)/\operatorname{ord}_v(2).
\]
Taking the **minimum** over logarithmic derivatives gives the local constraint. A divisor that maximizes this minimum and admits a matching all-valuations cover determines the scalar slope. The maximum over individual derivatives would be unbounded, since $D(u^{2^j})/u^{2^j}=2^j Du/u$. To establish attainment in a vertical divisorial DVR, write each element as a power of a uniformizer times a unit. Derivatives of units in the localization of a finite-type affine chart are bounded below by the minimum for derivatives of algebra generators and zero, by the product and quotient rules with unit denominators. Including the logarithmic derivative of a uniformizer gives a finite lower bound. Discreteness and the existence of a nonzero derivative give attainment.

Here is a **model criterion with both directions**. It applies to a smooth proper curve over a complete dyadic local field, a fixed nonzero rational differential and a prescribed effective horizontal pole divisor for coefficients. Fix a nonempty finite set $S$ of vertical divisorial valuations on proper models. At degree $m$ let $B_m(S)$ be the space with the horizontal budget and the inequalities $\operatorname{ord}_v f\ge m\operatorname{ord}_v J_v$ for $v\in S$. The equivalence of norms on finite-dimensional spaces over a local field makes this an integral lattice. It therefore has a finite basis over the base DVR. The following condition is necessary and sufficient for $S$ to cut out the full graded lattice.

For each positive degree and each member $f$ of such a basis, there must exist finitely many rational $u_i$ with $Du_i\ne0$ and a proper normal model principalizing the fractional ideal $\mathcal I=((Du_i/u_i)^m)_i$, such that $\operatorname{div}(f)$ dominates the Cartier divisor of local generators of $\mathcal I$. This is an ordinary order test along the finitely many relevant prime divisors of that model, including horizontal ones. If $\bigoplus B_m(S)T^m$ is finitely generated as an algebra, the same test on one finite set of homogeneous algebra generators suffices. No finite-generation hypothesis is needed for the degree-by-degree equivalence.

**Proof.** Necessity of the $S$ inequalities follows from (1). For a section that satisfies (1) everywhere, on the space of all valuation rings containing the base DVR and excluding its inverse uniformizer the sets $\{W:f/(Du/u)^m\in W\}$ are basic opens. This space is quasi-compact as the closed complement of one basic open in the quasi-compact Riemann–Zariski space of valuation rings containing the DVR. Thus finitely many witnesses suffice for that section. Principalize their fractional ideal by its blowup and normalization on a proper model, using the usual blowup of a fractional ideal. For a vertical prime the desired divisor inequality follows at its DVR. At a horizontal prime where it failed, compose its order valuation with an extension of the base valuation to its residue field, finite over the base field. This vertical rank-two valuation would violate all of the finitely many witnesses, a contradiction. This proves the model condition.

Conversely the divisor inequality on a normal model says $f/\mathcal I$ is integral in every local trivialization by the codimension-one criterion. Every valuation ring over the place has a centre by properness. There, a generator with least valuation among the finite witnesses gives (1). At fixed $W$, sums of integral multiples and products of admissible homogeneous sections use the least logarithmic derivative among the witnesses of the summands or factors. This proves sufficiency and the assertion about homogeneous generators. The criterion tests ordinary principalization and orders of divisors. A uniform bound on the number of divisors for arbitrary curves remains open here.

**One sufficient model condition.** On a proper normal model suppose an invertible fractional ideal $\mathcal J$ is locally generated by regular linear combinations of finitely many $Du/u$, with $\operatorname{ord}_E\mathcal J=\operatorname{ord}_E J_E$ for every vertical component. At every horizontal prime $P$ require $\operatorname{ord}_P\mathcal J\le -n_P$, where $n_P$ is its allowed pole multiplicity. Then the finitely many vertical components cut out all degrees. The horizontal pole budget and the vertical tests imply $f\in\mathcal J^m$ by normality. At every valuation centre some logarithmic derivative in the local generating expressions has order at most that of a local generator of $\mathcal J$. This gives (1). Necessity of the vertical tests follows from their calibration to the actual divisorial ideals. Invertibility with the stated calibration is sufficient even on a model whose special fibre has several components.

**Finite test in an orthogonal pole basis.** Suppose a candidate divisor supplies the orthogonal monomial basis of §3, the generator orders $n_G$ and rational weights $b_G,\alpha$. Let $\alpha$ be its attained minimum derivative order normalized by $v(2)$, and let $N$ clear all denominators. A single divisor determines all degrees **if and only if** the constant $2^{N\alpha}\omega^N$ and the individual tensors $2^{N(n_G\alpha-b_G)}G^N\omega^{N n_G}$ satisfy the model criterion. Indeed these tensors meet the candidate divisor inequalities with equality, so determination implies their admissibility. Conversely at any $W$ choose one witness for each of these finitely many tensors and take the least of their logarithmic derivative values. Dividing the resulting ordered-group inequalities by $N$ gives precisely (3). Quasi-compactness in the preceding proof gives a finite rational witness set valid in every degree. This equivalence explains why testing the scalar endpoint alone can miss nonconstant basis restrictions.

**Application and intrinsic separator.** In §§3.1–3.4 the Gauss extension has a discrete value group and transcendence-degree-one residue field. To realize it as a vertical divisor, start with the rational-slope Gauss divisor on the rational base, obtained by successive point blowups or the normalized blowup of a two-monomial ideal. Then normalize in the displayed finite function-field extension. In each case that single prime gives $B_m$ by orthogonality. The rational covers establish (3), hence verify the criterion in every degree. The candidate algebra is finitely generated here. Write a basis monomial as $eV^k$ with $V=h$ or $d$ and $e$ in the finite residual basis. Write $m=n_e+kn_V+l$ with $l\ge0$. Choose a common weight denominator $N$. Removing $N$ powers of $V$ or $N$ units of spare degree $l$ removes the exact scalar factor $2^{N(n_V\alpha-b_V)}$ or $2^{N\alpha}$, respectively, leaving a basis vector after lowering the degree accordingly. The remaining $k,l<N$ give finitely many generators together with those two periodic factors.

There is a distinction finer than $\alpha$ recoverable from the lattice itself. For a function $f$ of pole order $n$ let $k_r(f)$ be the least integer with $2^{k_r}f^r\omega^{nr}\in L_{nr}$. In the one-divisor situation $k_r(f)=\lceil r(n\alpha-w_*(f))\rceil$. Thus for monic principal part in the $\omega$-normalized tangent, $\beta_n=\sup_f(n\alpha-\lim k_r(f)/r)$ is intrinsic. In each of the adapted bases the largest possible $w_*(f)$ at orders 2 and 3 is exactly the displayed generator weight because the leading coefficient is fixed up to a unit and the lower rows are orthogonal. This also applies to the previously proved $E_0$ basis $x^iy^j(x^2+2)^k$. A unit change of normalized tangent leaves these weights unchanged. [Earlier $E_0$ basis and component](../wave-16/astra_w16_audit_6p4_duality_and_z5.md#L108-L151)

| Pointed curve and differential | $\alpha$ | $\beta_2$ | $\beta_3$ |
|---|---:|---:|---:|
| $E_1$ | $7/8$ | $1/2$ | $5/4$ |
| $E_*$ | $7/8$ | $1/2$ | $3/4$ |
| $E_3$ | $5/6$ | $2/3$ | $1/2$ |
| $E_0$ | $5/4$ | $1/2$ | $5/4$ |
| $E_2$ | $5/4$ | $7/4$ | $9/4$ |

The triple is calculated from the logarithmic derivation ideal and the principal-part filtration, and separates all five inputs. In particular it distinguishes equal scalar thresholds in different integral geometries. No value for any sealed curve was used.

## 5. The 2-isogeny on sections and on inertia

**G7–G8.** On $E_1$ use $(x,y)$, and on $E_2$ use $(X,Y)$. The map
\[
             X=x-1/x,\qquad Y=y(1+1/x^2)
\]
satisfies $Y^2=X^3+4X$ and $dX/(2Y)=dx/(2y)$. It extends to a map of the smooth projective curves taking $O$ to $O$ and is therefore an isogeny. The generic preimages have abscissae solving $x^2-Xx-1=0$. The nontrivial involution $x\mapsto-1/x,\ y\mapsto y/x^2$ fixes $(X,Y)$. This proves degree two. The kernel is $\{O,T=(0,0)\}$ and the isogeny is étale in characteristic zero.

A target element $f\omega_2^m$ satisfying (1) remains logarithmic upon pullback, by contracting every source valuation ring to the target and pulling back its selected rational witness and multiplier. Its pole bound becomes $m(O+T)$, since $\phi^*O=O+T$. Write $L_m(E_1,O+T,2)$ for the resulting two-mark lattice. The image there has the following explicit basis for $i\ge0,\ j=0,1,\ 2i+3j\le m$:
\[
  2^{\lceil5m/4-7i/4-9j/4\rceil}
   \left(\frac{x^2-2x-1}{x}\right)^i
   \left(\frac{y(x^2+1)-2x(x^2-1)}{x^2}\right)^j\omega_1^m.                  \tag{4}
\]
These vectors are independent by dominance and span the exact pullback by (2). In degree two, $2(X-2)\omega_2^2$ pulls back to a form with an order-two pole at $T$, where $y$ is a parameter and $x$ has order two. More generally a nonconstant target coefficient has a pole at $O$ and hence a pole of the same order at $T$ upstairs. Thus the intersection of (4)'s span with the one-point lattice is **exactly** $2^{\lceil5m/4\rceil}\mathbb Z_2\omega_1^m$. Inside the source scalar line its index is $2^{\lceil5m/4\rceil-\lceil7m/8\rceil}$. This resolves the proposed arrow in every degree.

**Geometric explanation of the lost equality.** Prolong the target critical valuation to the source field. Write $U=X-2$ so $w(U)=7/4,\ w(X)=1$. The source $d=x+1$ satisfies $d^2-(2+X)d+X=0$, forcing $w(d)=1/2$. Its source key polynomial is
\[
              h=3d^2-8d+2=(3X-2)x,\qquad w(h)=7/4 .
\]
The source quadratic from §3.1 then gives $w(z)=9/8$ and $w(Dz/z)=7/4-9/8=5/8$. In the target field every logarithmic derivative has value at least $5/4$ there. Thus extension of the field supplies new rational witnesses, and the logarithmic derivation ideal strictly enlarges at this point. Conversely on the source critical divisor $w(h)=17/8$, hence $w(3X-2)=17/8$ and $w(U)=2$. Its restriction differs from the target maximizing valuation, which has $w(U)=7/4$. These two explicit comparisons locate the change in the integral geometry of the map.

**Tate and inertia checks.** For $E_1$ the changes $x=u+1,\ y=v+u$ give coefficients $(2,2,0,2,0)$, $b_8=-4$, and type III. For $E_3$ the same change gives $(2,2,0,4,2)$ and type II. For $E_*$ the original coefficients already have type II and $\Delta=-2240$. All three discriminant valuations are six and the displayed models are minimal. For $E_2$ take $X=u+2,\ Y=v+4$. Then $v^2+8v=u^3+6u^2+16u$, with $(a_1,a_2,a_3,a_4,a_6)=(0,6,8,16,0)$. These satisfy the indicated order tests for $I_3^*$, including $v_2(b_6)=6<7$. Its discriminant has value 12. A nonminimal equation here would give good reduction. This is excluded by the prime-to-three isogeny identification of $T_3$ with the bad potentially good source and the good-reduction criterion. Ogg's formula $f=1+v_2(\Delta_{\min})-\#\text{components}$ gives $f=5$ for $E_1,E_2$ and $f=6$ for $E_3,E_*$. Their additive potentially good tame conductor contribution is two. Thus the Swan conductors are $3,3,4,4$, respectively. [Tate predicates and component counts](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L146-L194)

For completeness, the filtered $3$-adic representation is the representation at the **dyadic** decomposition group. The isogeny and its dual compose to multiplication by 2, a $3$-adic unit. Thus they identify the integral Tate modules with every upper-numbering inertia subgroup action. To see the common labels directly, $E_1$ has integral $j$, so its inertia image is finite. Modulo 3 it lies in $\mathrm{SL}_2(\mathbb F_3)$ by the Weil pairing over the strict unramified base, and reduction is injective on this finite image (the principal level-3 kernel is torsion-free). For $x^3+Ax+B$ the monic 3-division quartic has cubic resolvent $(s-2A/3)^3+\Delta/27$. For $A=-1,\ B=0$ the discriminant is a cube in the maximal unramified extension since its valuation is six and units have cube roots there. The three resolvent roots therefore split. The action on the four projective lines is in $V_4$, whose inverse image is $Q_8$. Every proper subgroup is cyclic. Diagonalizing a cyclic image gives two inverse characters with the same integral Swan by Hasse–Arf, contradicting the odd Swan 3. Hence the image is $Q_8$. Each nontrivial subgroup contains the central $-1$, so the fixed-space codimension is two until the final break. $G_1=G_0=Q_8$ and Swan 3 leaves $\sum_{i\ge2}|G_i|=4$ over the nontrivial terms. Each positive successive quotient is elementary abelian, excluding an immediate drop from cyclic order four to one. Thus $G_2=G_3=C_2,\ G_4=1$. Lower breaks $1,3$ give upper breaks $1,3/2$. The $Q_8$ computation for the different curve $E_0$ in the preceding review uses a different filtration. [Independent check and comparison](../wave-16/fable_review_w17_phase4_and_listb.md#L78-L93) · [Earlier source-cell inertia audit](../wave-16/opus_audit_w16_6p1_dyadic_e4.md#L95-L111)

The two differences $\alpha-v_2(\Delta_{\min})/12$ are respectively $3/8$ and $1/4$. Hence no universal formula $v_2(\Delta_{\min})/12+F(\text{filtered inertia})$ is possible. This counterexample tests the additive formula specifically. The labelled pole norms in §4 record integral data absent from the common filtered representation.

## 6. Exact quartic base change

**G5.** Put $\pi^4=2$, $K=\mathbb Q_2(\pi)$. In this section $(x,y)$ are the coordinates of $E_1$ under $x_0=\pi^2 x,\ y_0=\pi^3 y$ on $E_0$. Thus $\omega_0=\pi^{-1}\omega_1$ and $D_0=\pi D_1$. It remains to determine the slope for $D=D_1$ over $K$. Use the following elements of $K(E_1)$:
\[
 C=1+\pi^2,\qquad B=\pi^2 C,\qquad e=C+\pi,\qquad
 d=x-C,\quad z=y-B-ed,\quad H=3d^2-2\pi B .
\]
They satisfy
\[
 \begin{split}
 z^2+2(ed+B)z
    &=d^3-2C\pi d^2-2\pi B d
      =d(H-4\pi B)/3-2C\pi d^2,\\
 Dd&=2y,\qquad Dz=H-4C\pi d-2ez,\qquad DH=12 d y,\\
 y^2&=B^2+(3C^2-1)d+3C d^2+d^3 .
 \end{split}                                                                  \tag{5}
\]
These identities use $\pi^4=2$ and $y^2=x^3-x$. The earlier $w(H)=2$ valuation gives the valid, nonoptimal original lower bound $13/16$. The choice below is derived by balancing the two right-hand terms of the first line at $w(d)=7/8$. [Prior bracket](../wave-16/astra_w16_audit_5geom_breuil_kisin.md#L135-L152)

**All-valuations upper cover.** Use just $\{d,z\}$. Put $a=w(d)$, still in units of $w(2)$. If $a<7/8$, the cubic $d^3$ in (5) is the unique term of smallest value on the right, since the competing terms have values $5/4+2a$ and $7/4+a$. The linear coefficient has value at least $1+\min(a,1/2)>3a/2$. Consequently $w(z)=3a/2$. In $Dz=3d^2-2\pi B-4C\pi d-2ez$, the unique minimum is $2a$, so $w(Dz/z)=a/2<7/16$. If $a\ge7/8$, the final line of (5) has unique smallest term $B^2$ of value 1, since $w(3C^2-1)=3/2$. Thus $w(y)=1/2$ and $w(Dd/d)=3/2-a\le5/8$. The endpoint is included. This proof covers every ordered value group allowed by the archive and uses only functions over the given quartic.

**Matching divisor.** At the boundary $a=7/8$, if $w(H)>7/4$ the term $dH/3$ has value $7/8+w(H)$ and $2C\pi d^2$ has value 3. Their equality selects $w(H)=17/8$. Give $K(H)$ this weighted Gauss valuation. Its value group is $\frac18\mathbb Z$, and $t=\overline{H^2/\pi^{17}}$ is transcendental over $\mathbb F_2$. At any prolongation $3d^2=H+2\pi B$ forces $w(d)=7/8$. For $X=d\pi^5/H$ reduction gives $t\bar X^2=1$, irreducible over $\mathbb F_2(t)$ by the odd order of $1/t$.

Now use $Z=z/\pi^6$. Its quadratic in (5), divided by $\pi^{12}$, is integral in the valuation ring after the first extension. The reduction of its linear coefficient is 1 because $2B/\pi^6=C$ and $w(d)>w(B)$. On the right, $dH/(3\pi^{12})$ reduces to $t\bar X$ and $4\pi B d/(3\pi^{12})$ vanishes. The remaining term $-2C\pi d^2/\pi^{12}$ reduces to $t\bar X^2=1$. Hence
\[
                     \bar Z^2+\bar Z=1+t\bar X=1+1/\bar X .
\]
There is no Artin–Schreier preimage in $\mathbb F_2(\bar X)$, because every pole of $r^2+r$ has even order, while the pole at $\bar X=0$ is simple. The normalized quadratic is monic with nonzero constant residue, so $Z$ is a unit and $w(z)=3/2$. Both residue degrees are two. No value-coset independence is being assumed. The two quadratic equations give total degree at most four, and the residue-independent basis $1,d,z,dz$ attains it.

At this divisor $w(y)=1/2$, and the three gains are
\[
    w(Dd/d)=5/8,\qquad w(Dz/z)=17/8-3/2=5/8,\qquad
    w(DH/H)=27/8-17/8=5/4 .
\]
For $Dz$ the $H$ term is uniquely smallest. The orthogonal-basis and Gauss derivative argument of §3 applies to every element of $K(E_1)$, giving the lower bound $5/8$. The upper cover proves equality. Returning to the original frame gives
\[
             \boxed{\alpha_{K}(E_0,\omega_0)=1/4+5/8=7/8.}
\]
In uniformizer units the degree-$m$ scalar lattice is $\pi^{\lceil7m/2\rceil}\mathcal O_K\omega_0^m$. In particular the previous $8\omega_0^4$ fails, and $\pi^{14}\omega_0^4$ passes. All chart functions are defined even over the number field generated by the fourth root. Restricting the lower valuation and using the same upper functions gives the same answer at its indicated place.

## List A — Technical uncertainties and scope

1. **The native Pair 1 intercept.** The comparison leaves $d_FG(s)$ on stable higher-degree bases. Whether its stated native hypotheses alone imply the sharper normalized intercept is open. The alternate smaller-premise implication is proved.
2. **Formalization status.** The generic chart, smooth good-prime algebra and mass comparison in §2 are paper proofs invoking standard curve and surface theorems. The cited modules certify conditional receiver types and the previously constructed explicit-line cases. No kernel replay of the new chart constructions took place here.
3. **Extent of single-divisor determination.** The model criterion in §4 and the five examples do not classify which arbitrary wild elliptic curves have a one-divisor answer, or give a uniformly bounded model construction for all curves. Critical-divisor uniqueness among all valuations is unnecessary for the proofs.
4. **Global heights and verification.** A fixed-expansion endpoint obstruction does not exclude a better complex expansion in the height infimum. Producing conductor majorants or the foundational theory of all archive statements is open. W16-6P5 §§3.3–3.6 supplied unaudited leads. The computations here are same-family verifications awaiting independent Google/Anthropic certification. The sealed holdouts were excluded.

## List B — High-impact claims for second-family verification

1. **Quartic lower boundary.** Verify the coefficient of $\bar Z$ is one, both terms of value 3 survive, the residue right side has its simple pole, and (5)'s two witnesses cover the equality face $a=7/8$ and arbitrary-rank valuations.
2. **Four complete lattices.** Check coefficientwise necessity at inseparable residue extensions, the unbounded tie rows at $c=2$ and $c=3/2$, and the simultaneous inequalities (3). For $E_*$ the second equation is $\bar Z^2=\bar X^3$ and the coefficient derivative is taken over $k(h)$.
3. **Isogeny and type.** Check (4)'s horizontal poles and the $5/8$ source witness above the $5/4$ target divisor. Check minimality on the $I_3^*$ row before comparing the discriminant corrections $3/8$ and $1/4$.
4. **Disc transfer.** Audit the normalization completion, singular-special-fibre duality, marked descent, and equality of the bounded-coefficient algebra with the affine algebra of the supplied good model. Check complex branch integrals and the distinct absolute and relative degree denominators row by row.
5. **Model criterion.** Test the quasi-compactness passage to finitely many witnesses per generator and the use of composite rank-two valuations to detect a missed horizontal divisor. The criterion separates finite generation of the candidate algebra from existence of one maximizing divisor.

## Verification and custody receipts

The archive SHA-256 is `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`, 346,624 bytes. All 41 regular Lean members, 314,896 source bytes, were compared individually to the working sources and the pinned Git blobs. The Sharp Mordell source SHA-256 is `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283`. The verifier is 24,276 bytes, 601 lines, SHA-256 `3ea6cc7da7baba1251f7fa545450aca0cfb73e2cea9c49bfa8caae0209d5e095`. [Verifier](../checks/astra_w17_polewindow_graded_lattice_check.py) · [Required earlier lattice and window audit](../wave-16/astra_w16_audit_6p4_duality_and_z5.md#L108-L141) · [Phase-IV review criteria](../wave-16/fable_review_w17_phase4_and_listb.md#L16-L30)

The shared branch advanced during verification and its later ATLAS revision differs from the research snapshot. The verifier reads the auxiliary research blobs at the stated pin. A second, isolated checkout with detached HEAD exactly at the pin supplied the fresh timings below. The whole 41-member working archive also passed the three-way check on the shared branch. The permitted unaudited lead slice, from the §3.3 heading through §3.6, has 7,716 bytes and SHA-256 `ea52d786b47efd1c6180512d796ef13b73e301108bad3420da75e837a54b72d2`.

The fresh run with CPython 3.14.6 and SymPy 1.14.0 exited 0. The stage times sum to 784244124 ns. Each stage has a 15-second `SIGALRM`. Times are measured stage-body nanoseconds, exclusive of interpreter startup and checkpoint writes. The fresh checkpoint SHA-256 is `cf8e7ad81da9e58d6dc8d57007a60ba205cfc3e853edf28cdce95dc9f2dac3f1`.

| Stage | Nanoseconds | Verified result |
|---|---:|---|
| custody | 416425583 | Three-way comparison of all 41 sources |
| polewindow | 21012125 | Both normalization charts, 8 monic principal parts, implicit coefficients through degree 26 |
| E1 | 47923250 | 15 feasible initial regions, 4 universal bounds |
| E2 | 15619042 | 5 regions, 3 universal bounds |
| E3 | 14538875 | 3 regions, 3 universal bounds |
| Estar | 58151791 | 21 regions, 4 universal bounds |
| quartic | 44100917 | 20 regions, 2-function cover, inseparable and separable residue equations |
| isogeny | 16705375 | Pullback equation, differential, kernel pole, corrected scalar indices and inertia arithmetic |
| pole-profile | 5054833 | Five distinct low-order pole profiles and the earlier $E_0$ lower chart |
| mutations | 144712333 | 28 rejected mutations plus strict-facet controls |

The upper verifier tropicalizes exact polynomial identities. In each equation at least two terms share the minimum. For a purported failing derivative bound it allows either tied minima or every term above the threshold. It eliminates the resulting rational linear systems by exact Fourier–Motzkin elimination, retaining strict endpoints. Infeasibility over these supersets certifies every valuation, including higher rank because the elimination uses only ordered-group operations. The lower verifier reduces the scaled leading equations in characteristic two and checks the characteristic-zero derivative gains. The odd-order and simple-pole irreducibility arguments above supply the field-theoretic proofs. The pole and rounding regression checks cover 2,080 basis vectors per curve through degree 64. Formula (2) for all $m$ follows from (3) and orthogonality.

Run `uv run --offline --with sympy python3 -B attacks/checks/astra_w17_polewindow_graded_lattice_check.py --selftest --checkpoint "$checkpoint"` with a writable checkpoint path. Add `--resume` to reuse receipts bound to the script, archive pin and runtime. The executed resume rechecked custody in 436583541 ns and reused all nine remaining receipts. `--stage NAME` selects stages. The mathematical work and receipts introduce no new Lean axiom.
