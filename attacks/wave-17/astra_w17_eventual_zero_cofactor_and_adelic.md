# Six elliptic factors suffice for exact logarithmic stabilization

Wave 17, Phase IV, Lane 2. Research base `bf3364e0c005713162fef53f430e535c776372d7` and its Cartesian-slope child `a3f9b6aaec372ac74863263d5baf273aa2c49bba`. All extensions carry the same units \(v(p)=1\). The tests below use the named public examples.

## Executive summary

For every elliptic curve over every finite \(K/\mathbb Q_p\), with its minimal differential, put \(s=(v(\Delta_{\min})-\max(0,-v(j)))/12\), with \(v(0)=+\infty\). Then
\[
                 \boxed{\alpha_K(E^d)=ds\quad\text{for every }d\ge6.}
\]
**Six is the least possible universal bound.** For \(E_1:y^2=x^3-x\) over \(\mathbb Q_2\), the new exact fivefold value is \(41/16>5/2\), and the sixfold has value \(3\). The full sequence through dimension six is \(7/8,5/4,27/16,17/8,41/16,3\). Four is the optimal universal bound in residue characteristic three, and one suffices in residue characteristics at least five. A moving Weierstrass equation bounds the cost of its first two dyadic points by their formal depths. Each further point saves its own depth. This proves an equality of total costs in the original field.

For a smooth geometrically integral \(r\)-fold, a degree-\(q\) constant extension with a logarithmic top-wedge cover of cost \(s\) gives \(\alpha_K(X^d)\le\alpha_K(X^n)+(d-n)s\) for \(d\ge n\ge q-1\). A single retained point eliminates one common constant coefficient across **every row of every point**. On \(X=E_1\times E_0\), \(E_0:y^2=x^3-2x\), the extension minimum and fixed-field per-factor infimum are both \(5/4\). In fact \(\alpha_{\mathbb Q_2}(X^d)=5d/4\) for every \(d\ge6\).

A finite set of rational tuples on \(E_1^{12}\) attains the optimal finite-place total \(6\log 2\) with the single scalar \(2^{-6}\). For the rational marked triple, the stable unit-mass evaluation at infinity is **exactly additive** under every Cartesian power, even among mixed rational sections. Its per-factor SI-10 cusp loss persists. At fixed tensor degree the complex extremum tensorizes exactly, and a separate real-coefficient bound controls the archive's quantifier. Coefficient extraction preserves the fixed-expansion \(4g\) obstruction at positive genus.

## Gate C strength ledger

U denotes the arrow \(\mathrm{ZFC}\Rightarrow\) the stated subtheorem, with no conjectural anchor as hypothesis. N denotes an impossibility for the independently specified class in that row. The anchors have their canonical meanings. [STRENGTH_LEDGER.md](../../STRENGTH_LEDGER.md#L3-L25)

| Claim | ABC | Axiom D | ERH | Artin | Dedekind | Geometric interface |
|---|---|---|---|---|---|---|
| Optimal universal dimension six, exact fivefold, rational finite-place cover | U | U | U | U | U | U for the local exterior logarithmic lattice and its rational scalar |
| Pooled constant descent, component lower bound, surface \(5/4\) | U | U | U | U | U | U for the top exterior line in every dimension under the stated model hypotheses |
| Stable product evaluation and positive-genus coefficient extraction | U | U | U | U | U | U for the marked product of curves with product mass and rectangular pole spaces |
| Removing the unbounded SI-10 loss by mixed rational pluriforms on these powers, or removing the last fixed-map pole test by rectangular products | N | N | N | N | N | N for the two specified classes |

**Foundational Leverage.** The valuation of a logarithmic top wedge recovers the semistable differential multiplier in finite Cartesian dimension, while the product mass and its evaluation recover the same archimedean cusp loss per factor, linking the finite and infinite operations in the archive's height definitions. [Finite lattice](../../statements_only/statements_only/LangSilvermanConjecture.lean#L46-L90) · [Semistable multiplier](../../statements_only/statements_only/HeightConjecture.lean#L279-L292) · [Mass and evaluation](../../statements_only/statements_only/SharpMordellConjecture.lean#L423-L441)

## 1. Thresholds and the lower divisor

For \(F=K(X^d)\) write \(\Omega_d=\bigwedge_i\omega_i\). At any valuation \(w\) of \(F\) inducing the given valuation ring on \(K\), the cost of an ordered tuple of \(rd\) nonzero rational functions is \(w((\bigwedge_j d\log f_j)/\Omega_d)\), including \(+\infty\) for a zero wedge. The threshold is the infimum of the rational uniform upper bounds over all these valuations, with tuples allowed to vary with \(w\). Compare bounds in the divisible ordered hull using \(w(p)\). In particular an infinitesimal positive depth in a higher-rank group is a positive depth in every inequality below. If \(\Omega_d=\sum c_j W_j\) with \(W_j\) logarithmic wedges and \(w(c_j)\ge -b\), at least one \(W_j\) has cost \(\le b\), by dividing by \(\Omega_d\). Conversely one such wedge gives the single required coefficient. For an elliptic invariant differential write \(df=(Df)\omega\).

Over a finite semistable field use an integral smooth or nodal Weierstrass model and its invariant frame \(\omega'\). The change of variables has weights \(2,3\), with \(\omega=u^{-1}\omega'\), \(v(u)=s\). Indeed the discriminant changes by \(u^{12}\) and the semistable discriminant has value \(\max(0,-v(j))\). At the smooth generic point of the product of the reduced special cubics the local ring is a DVR with constant uniformizer. The good-frame partial derivations preserve it and kill the uniformizer. On writing \(f=\pi^k a\) with \(a\) a unit, every \(D'_i f/f\) is integral. Thus every determinant in the original frame costs at least \(ds\) there. Restrict this valuation to the original field, or first pass to a compositum to get the lower bound over any finite extension. The generic divisor has rank one and the base uniformizer is cofinal. [Pinned lower-divisor proof](astra_w17_universal_cartesian_stable_slope.md#L47-L63)

## 2. The dyadic supersingular bound

Assume \(p=2\) and \(v(j)>0\), allowing \(j=0\). Choose a good equation over a finite extension, with coefficients \(a_1,a_2,a_3,a_4,a_6\) in the rest of this section. In residue characteristic two the reduction of \(c_4\) is \(\bar a_1^4\). Thus \(\bar a_1=0\), and smoothness forces \(\bar a_3\ne0\) (otherwise an affine zero of the cubic derivative gives a geometric singularity). Write
\[
 U=2Y+a_1X+a_3,\qquad V=3X^2+2a_2X+a_4-a_1Y,\qquad D'X=U,\quad D'Y=V .
\]
Lowercase \(x,y\) denote the original coordinates. Prolong any valuation to the good field. The abscissa division polynomial \(\psi_3=3X^4+b_2 X^3+3b_4 X^2+3b_6 X+b_8\) satisfies \(D'\psi_3=3U^3\) because \(\partial_X\psi_3=3U^2\) on the cubic. Here the division polynomial uses the standard Weierstrass invariants. Its raw counterpart equals \(u^8\psi_3\), by its roots and leading coefficient. At any affine integral centre \(U\) is a unit, so the raw \(\psi_3\) costs at most \(s\).

A point at infinity has \(\tau=-w(X)/2>0,\ w(Y)=-3\tau\), by the Weierstrass equation. There \(w(V)=-4\tau,\ w(U)>-3\tau\). If point \(P_j\) is affine integral, its good tangent slope \(m'_j=V_j/U_j\) is integral. For each point \(P_i\) at infinity the raw tangent-line residual \(y_i-y_j-m_j(x_i-x_j)\), with \(m_j\) the raw tangent, equals \(u^3(Y_i-Y_j-m'_j(X_i-X_j))\). The expression in parentheses has value at least \(-3\tau_i\), and its \(i\)-derivative has value \(-4\tau_i\). These rows and the affine \(\psi_3\) rows have block triangular Jacobian. This settles every valuation with an affine point.

### 2.1 The two retained points

Suppose all points reduce to the identity. Choose a shallowest point. If another point of the same depth has cancelling leading formal parameter in its sum with this point, replace it by the sum. This is an elementary integral change of the point coordinates and preserves their invariant top form up to sign. In the smooth local ring at \((O,O)\), addition in the parameter \(-X/Y\) equals the sum of the two parameters modulo their product ideal because the error vanishes on either identity axis. Thus the replacement increases its depth, including for noncomplete valuation rings of arbitrary rank. Reordering gives depths \(0<\sigma=\tau_1\le t=\tau_2\le\cdots\). The good secant \(m\) of points 1 and 2 has \(w(m)\ge-t\). If the depths differ, compare differences of the coordinates. If they coincide, \(P_1+P_2\) has that same depth by construction and \(m^2+a_1m=X_1+X_2+X(P_1+P_2)+a_2\) gives the bound. No division here is by an identically zero function on the product. [Formal point changes and secants](astra_w17_universal_cartesian_stable_slope.md#L201-L213)

Set \(r=X_1,\ h=Y_1,\ R=X_2-X_1\). Translate and shear the equation by \(X=r+\xi,\ Y=h+m\xi+\upsilon\). The new coefficients are
\[
\begin{aligned}
 b_1&=a_1+2m,& b_2&=a_2+3r-a_1m-m^2,\\
 b_3&=a_3+a_1r+2h,& b_4&=a_4+2ra_2+3r^2-ma_3-(h+rm)a_1-2mh,\\
 b_6&=a_6+ra_4+r^2a_2+r^3-ha_3-rha_1-h^2=0 .
\end{aligned}
\]
Doing the same construction in the raw equation gives \(u^j b_j\) and \(u^2R\). Indeed the relative abscissa and secant-corrected ordinate in the two moving frames differ just by \(u^2\) and \(u^3\). Hence the logarithms of the nonzero \(b_1,b_2,b_3,b_4,R\) provide original-field logarithmic differentials. A coefficient identically zero contributes zero ordinary differential and is omitted throughout.

### 2.2 Inverting the differential of the change

Apply the coefficient transformation with the inverse parameters \((-r,-m,rm-h)\) to an infinitesimal variation of the \(b_j\), holding those inverse parameters fixed at the point of calculation. Denote the resulting ordinary one-forms in slots \(2,4,6\) by \(\beta_2,\beta_4,\beta_6\). They are
\[
\begin{aligned}
 \beta_2&=db_2+m\,db_1,\\
 \beta_4&=db_4-2r\,db_2+m\,db_3+(h-2rm)\,db_1,\\
 \beta_6&=-r\,db_4+r^2db_2+(h-rm)\,db_3+(-rh+r^2m)\,db_1.
\end{aligned}                                                     \tag{1}
\]
Here \(db_6=0\). The infinitesimal change in the original good coordinates is translation by \(dr\) in \(X\) and by \(dm\,X+dh-r\,dm\) in \(Y\). Thus, with \(e=dh-r\,dm\),
\[
 \begin{pmatrix}\beta_2\\ \beta_4\\ \beta_6\end{pmatrix}
 =\begin{pmatrix}3&-a_1&0\\2a_2&-a_3&-a_1\\a_4&0&-a_3\end{pmatrix}
   \begin{pmatrix}dr\\dm\\e\end{pmatrix}.                       \tag{2}
\]
Reduction of the determinant is \(\bar a_3^2\ne0\). In particular \(dm,e\) are integral linear combinations of the three \(\beta\)'s.

Call \(B\) a loss bound for an expression in logarithmic forms if its displayed coefficients have value \(\ge-B\). The following bounds keep the two depths separate. The basic losses for \(r,h,m,R\) are \(2\sigma,3\sigma,t,2t\). For \(b_1,b_2,b_3,b_4\) they are \(t,2t,3\sigma,3\sigma+t\), using \(b_4=V_1-mU_1\). In (1) replace \(db_j\) by \(b_j\,d\log b_j\). The losses for \(\beta_2,\beta_4,\beta_6\) are respectively \(2t,2\sigma+2t,4\sigma+2t\). By alternation \(e\wedge dm\) uses **two distinct** \(\beta\)'s, so its loss is at most \(6\sigma+4t\).

Since \(Y_2=h+mR\),
\[
 dY_1\wedge dY_2
   = R e\wedge dm + m e\wedge dR + rm\,dm\wedge dR.
\]
The three losses are at most \(6\sigma+6t,\ 4\sigma+5t,\ 6\sigma+5t\). Division by \(V_1V_2\), of value \(-4\sigma-4t\), expresses \(\omega'_1\wedge\omega'_2\) in logarithmic wedges with loss at most \(2\sigma+2t\). By §1 a pair of the raw functions has cost at most \(2s+2\sigma+2t\). The unit minor in (2) removes any dependence on the ramification index of \(K\).

### 2.3 Dimension six and the exact fifth value

For \(i\ge3\) use the raw secant-line residual of \(P_i\). In the good frame this is \(u^3(Y_i-h-m(X_i-r))\), where the parenthesized function has value at least \(-3\tau_i\), with \(i\)-derivative of value exactly \(-4\tau_i\). The complementary Jacobian is diagonal. In total the excess is at most
\[
       2\sigma+2t-\sum_{i=3}^d\tau_i\ \le\ (6-d)t .
\]
It is therefore zero at the threshold for every \(d\ge6\) by the lower divisor. This argument applies at arbitrary depth. No rational lower cutoff on a positive depth is needed.

More precisely, write \(\delta_j=\alpha_K(E^j)-js\). On the two anchors one can also use an arbitrary square cover of excess \(\delta_2+\epsilon\). Maximizing \(\min(4t,\delta_2+\epsilon)-(d-2)t\) on the two sides of \(4t=\delta_2+\epsilon\), then letting \(\epsilon\) decrease to zero, gives
\[
             \delta_d\le (6-d)\delta_2/4\qquad(2\le d\le6).
\]
The same comparison works in an ordered group by comparing \(4t\) with the rational bound. On \(E_1\) the pinned square has \(\delta_2=1/4\). For \(d\ge3\) the pinned divisorial bound is \(2(5/8)+(d-2)7/16\), which matches the new upper bound for \(3\le d\le6\). In particular \(\alpha_5=41/16\) and \(d_0(E_1)=6\). [Square and threefold](astra_w17_dimd_subadditivity_and_rlog_model.md#L7-L20) · [Fivefold lower divisor and its prolongation](astra_w17_universal_cartesian_stable_slope.md#L222-L240)

## 3. The other reduction cases and the named tests

**Residue characteristic three, \(v(j)>0\).** Complete the square over \(K\) and over the good field. Write the good model as \(Y^2=X^3+a_2X^2+a_4X+a_6\). The completed ordinate on the original model is \(u^3Y\). Reduction of \(c_4=16(a_2^2-3a_4)\) gives \(\bar a_2=0\), and smoothness forces \(\bar a_4\ne0\). At any integral point \(D'Y=3X^2+2a_2X+a_4\) is a unit, so \(Y\) costs at most zero in its own frame. At infinity \(w(X)=-2\tau,\ w(2Y)=-3\tau\). With an affine anchor, use abscissa differences against it for each point at infinity, at relative cost at most \(-\tau_i\).

If all points reduce to infinity choose a shallowest point \(X=X_1\) of depth \(\sigma\). The coefficients after translation by it are \(C_2=a_2+3X,\ C_4=a_4+2a_2X+3X^2,\ C_6=Y^2\). All are raw functions up to constant scalings, and
\[
                dC_6-X\,dC_4+X^2\,dC_2=a_4\,dX .
\]
The coefficients after inserting \(dC_j=C_j\,d\log C_j\) have loss at most \(6\sigma\). Dividing by the unit \(a_4\) and by \(2Y\) leaves anchor loss at most \(3\sigma\). Every other \(x_i-x_1\) has gain at most \(-\tau_i\) in its own good direction. Thus \(d\ge4\) suffices. The two public triadic curves have strictly positive defect at three and zero from four, by their exact pinned formulas. [Both lower bounds and exact formulas](astra_w17_universal_cartesian_stable_slope.md#L155-L183)

**Residue characteristic two or three, \(v(j)\le0\).** There is a semistable model over \(K\) of the same \(j\),
\[
                Y^2+XY=X^3+c,\qquad -c(1+432c)=1/j .
\]
Hensel's lemma applies since \(1+864c\) is a unit for integral \(c\), and \(c\equiv-1/j\) in the residue field. Its \(c_4\) is 1. The special fibre is smooth for \(v(j)=0\) and nodal for \(v(j)<0\). Here \(j\ne0,1728\), so the original curve is a quadratic twist of this one (possibly trivial). Its twist acts by negation. Hence \(X\) descends, and \(U=2Y+X\) is anti-invariant and descends up to a constant from the quadratic field. On this model
\[
                (D'\log X)(D'\log U)=1+6X.
\]
At any integral centre the product is a unit. At infinity \(D'\log X=1+2Y/X\), with \(w(2Y/X)=v(2)-\tau\). Unless \(\tau=v(2)\) this costs at most zero. The tie can occur only in residue characteristic two, where \(w(6X)=-v(2)<0\), so the product identity covers it too. This includes centres specialising to the node. Splitting the one-variable cover across the factors gives equality for every \(d\ge1\).

**Residue characteristic at least five.** Use a short minimal model with \(c_4=-48A,\ c_6=-864B\). The identity \(c_6^2=c_4^3-1728\Delta\) gives \(v(A)\ge4s,\ v(B)\ge6s\). Scale \(x=u^2X,\ y=u^3Y\) over a finite extension with \(v(u)=s\). The resulting short equation is good or has unit \(c_4\) and a node. The four semistable functions \(X,Y,2Y,3X^2+A/u^4\) descend up to constant factors. For completeness, at an integral smooth point one partial \(U,V\) is a unit. At a node the matrix taking \((U,V)\) to \((D'U,D'V)\) has unit determinant by the nondegenerate tangent cone, so the minima of these two pairs agree and one logarithmic gain is \(\le0\). At infinity \(D'\log X\) has value \(-\tau\). This proves the one-factor and hence every product equality. [Semistable derivative matrix](astra_w17_universal_cartesian_stable_slope.md#L65-L80)

| Dyadic curve | \(v(\Delta_{\min})\) | \(v(j)\) | \(\alpha_1\) | \(\alpha_6\) | \(\alpha_d\) for every \(d\ge6\) | Proved range for least \(d_0\) |
|---|---:|---:|---:|---:|---:|---|
| \(E_1,\ x^3-x\) | 6 | 6 | \(7/8\) | 3 | \(d/2\) | **6** |
| \(E_0,\ x^3-2x\) | 9 | 6 | \(5/4\) | \(9/2\) | \(3d/4\) | \(3\)–\(6\) |
| \(E_3,\ x^3+x\) | 6 | 6 | \(5/6\) | 3 | \(d/2\) | \(3\)–\(6\) |
| \(E_*,\ x^3+2x+2\) | 6 | 9 | \(7/8\) | 3 | \(d/2\) | \(2\)–\(6\) |
| \(E_2,\ x^3+4x\) | 12 | 6 | \(5/4\) | 6 | \(d\) | \(2\)–\(6\) |
| \(E_{8,1},\ x(x-8)(x+1)\) | 10 | 2 | \(1\) | 5 | \(5d/6\) | \(2\)–\(6\) |

Here the cubic is the right side of \(y^2=f(x)\). The verifier computes all six pairs of invariant valuations directly. Minimality for \(E_2\) uses the good-reduction criterion and its isogeny to additive \(E_1\). The other discriminants are already below 12. The strict squares \(11/6\) on \(E_0\) and \(7/6\) on \(E_3\) give the indicated lower bounds on their least dimensions. [Reduction and minimality](astra_w17_universal_cartesian_stable_slope.md#L105-L111) · [Exact squares](astra_w17_dimd_subadditivity_and_rlog_model.md#L7-L13) · [Individual thresholds](astra_w17_polewindow_graded_lattice.md#L94-L106)

## 4. Constant-field descent for an arbitrary top wedge

Let \(X/K\) be smooth and geometrically integral of dimension \(r\ge1\), with nonzero rational top form \(\omega\). Suppose \(L/K\) is finite of degree \(q\), and a finite collection of \(r\)-tuples in \(L(X)^\times\) covers all valuations over the base place with determinant cost at most \(s\). Geometric integrality gives the field \(L(X)=L\otimes_K K(X)\), and likewise on powers. Prolong \(w\) on \(K(X^d)\) to this field on the product. Choose one successful tuple on each factor. In the relative differential space of factor \(i\), write \(d_i\) for projection of the total differential, killing constants and all other factors. We prove
\[
      \boxed{\ \alpha_K(X^d)\le\alpha_K(X^n)+(d-n)s
                       \quad(d\ge n\ge q-1).\ }                    \tag{3}
\]
Use \(n\ge1\), or set the empty-block threshold to zero when \(q=1\). One may replace \(q\) by the dimension of a common coefficient space supporting the selected functions, after harmless constant rescalings, if this bound holds uniformly. In particular (3) implies the proposed \(Mr(q-1)\) bound for every nonempty cover.

**Eliminating a coefficient.** Use a common \(K\)-basis \(c_1,\ldots,c_b\) of the current coefficient space. A live nonzero expression at any row of point \(i\) has the form \(h=\sum c_k f_k\), where the rational \(f_k\) use only \(i\) and already retained points. Arrange a common change of basis over \(K\) making the first coefficient \(f_1\) nonzero for every live row. A first coefficient functional can be chosen outside the finite union of the proper \(K\)-linear kernels of these row vectors because \(K\) is infinite. Extend that functional to a basis of the dual. Divide every expression by its own \(f_1\), giving \(H=c_1+\sum_{k>1}c_k f_k/f_1\). Among all live rows, at all points and in all row positions, retain the point of one \(H_*\) with maximal \(w(H_*)\). Discard all obligations on that entire point. For each surviving row put \(G=H-H_*\). Its coefficient of \(c_1\) vanishes, \(d_iH_*=0\), and \(w(G)\ge w(H)\). Consequently
\[
            d_i\log h=d_i\log f_1+(G/H)\,d_i\log G.                 \tag{4}
\]
For \(G=0\) the second term is zero and needs no logarithm. Its coefficient otherwise belongs to the prolonged valuation ring. Already extracted rational rows stay available after any later point is retained. Repeating (4) costs at most \(b-1\) points because at \(b=1\) a nonzero constant multiple of a rational function already has a rational log differential. Each original row on a surviving factor now belongs to the integral span of the projected log differentials of rational functions depending only on that factor and the retained points. The splitting coefficients in (4) need only belong to the extended valuation ring.

**Cofactors, simultaneous rows and determinant.** Holding the other rows fixed defines a linear functional on one-forms by exterior multiplication and division by \(\omega_i\). Its value on \(d_i\log g\) is the stated cofactor \(L_i(g)\), up to the sign of the row's position. It may vanish on many candidates. Wedge all \(r\) identities (4) after completing descent. The original nonzero determinant of cost \(\le s\) is an integral combination of wedges of rational candidate rows. The ultrametric inequality forces at least one *complete*, nonzero rational determinant of cost \(\le s\). This also justifies replacing rows one at a time using the current cofactor, provided its other rows are the current ones. Selecting unrelated individually nonzero cofactors would not justify simultaneous nonvanishing.

Pad the retained set to \(n\) by promoting arbitrary remaining points. Use an \(n\)-block cover at cost \(\alpha_K(X^n)+\epsilon\) on its restriction. Arrange the \(n\)-block rows first and the chosen rows from each other point afterwards. The full Jacobian has a zero upper-right block and a block-diagonal complementary minor, each \(r\times r\) diagonal determinant nonzero. Its determinant is the product of the selected determinants, irrespective of derivatives in the retained directions. Values of these base-field determinants agree under restriction. Taking the infimum gives (3), including the immediate case \(d=n\). Every choice uses finitely many comparisons. For fixed \(d\) a finite original menu produces finitely many branches, since bases can be fixed for each algebraic branch before testing values. This gives a finite menu when the retained block has one. The argument only uses finite maxima and order comparisons, so it covers arbitrary-rank valuations.

## 5. When a component gives the matching lower bound

A one-sided cover at an arbitrary \(s\) cannot imply the opposite inequality. On \(\mathbb G_m^r\) with its coordinate log volume, the coordinate tuple has cost zero everywhere, and the generic torus component gives lower bound zero on every power. The same tuple also satisfies the cover hypothesis with \(s=1\).

**Lower-divisor criterion.** It suffices to have a finite extension \(L/K\), \(c\in L^\times\) with \(v(c)=s\), and a flat model on which a geometrically integral special component is reduced and relatively smooth at its generic point and \(c\omega\) generates the relative top line there. The product of this smooth open with itself \(d\) times is smooth over the DVR and its special component has a generic DVR. Any rational \(f\) is a constant uniformizer power times a unit there, so \(d\log f\) is integral in the relative cotangent lattice. The product of the normalized generators is a unit top form at that point. This proves \(\alpha_K(X^d)\ge ds\) by restriction and proves the same bound after any other finite constant extension by a compositum. This criterion needs only the indicated generic open. To get a matching upper bound from a model one must also cover the centres of the other valuations.

**Proper smooth and strictly semistable models.** Suppose a proper regular model over \(\mathcal O_L\) has reduced split strict normal-crossings fibre and the standard semistable charts. Let \(\mathcal K^{\log}\) be its relative logarithmic top line, allowing also a specified horizontal relative normal-crossings boundary transverse to the strata. Assume \(\omega\) has at most the permitted horizontal log poles and no other horizontal poles. Write \(m_i\) for its orders along the special components as a rational section of that line. Then the matching slope in the original units is
\[
                      s=-\min_i m_i\,v(\pi_L).
\]
Indeed \(c=\pi_L^{-\min m_i}\) makes \(c\omega\) an integral log section because the line is invertible and on a regular scheme nonnegative orders at every codimension-one point give regularity. It is a generator at a generic minimum component, after an unramified splitting if needed. The component test excludes every smaller upper cost.

On a strict chart \(t_0\cdots t_k=\pi_L\) a generator is a wedge of \(d\log t_1,\ldots,d\log t_k\) and ordinary smooth parameters \(dz_j\), with \(d\log z_j\) for horizontal boundary parameters. The same description holds using local component equations, absorbing a unit in one of them. At any centre ordinary \(dz_j=z_j\,d\log z_j\) has an integral coefficient. More intrinsically the relative log differential module is generated by ordinary differentials of regular functions and logarithms of the local divisor equations. On the split strict model one can take local equations and local lifts of a differential basis of each smooth stratum. They generate by Nakayama. This avoids descent of functions from an étale neighbourhood. Finite affine subcovers and properness now yield a finite rational upper menu over \(L\) for every valuation rank. A smooth proper model is the case with no crossings. For a holomorphic generic form on a proper flat original-field model, a constant uniformizer power of the form extends into the coherent image of the top Kähler sheaf in rational forms. This follows by localization of global sections on a quasicompact separated model. Expanding its local generators gives a finite cover by the same argument. More generally it suffices to assume \(\alpha_K(X)<\infty\). Using split tuples for the retained points in (3) then gives the extension minimum and the fixed-field per-factor infimum both equal to \(s\).

**Normal crossings with tame multiplicities.** The component formula also applies on a proper regular split log-smooth normal-crossings model with special fibre \(\sum N_iD_i\), all \(N_i\) prime to \(p\), with the same horizontal assumption. Use orders \(m_i\) in the *relative logarithmic* top line and replace \(\min m_i\) by \(\min(m_i/N_i)\). Locally write \(\pi_L=u_0\prod t_i^{N_i}\). After division by \(\prod t_i^{m_i}\) the coefficient of \(\omega\) in a local log frame is regular. Thus at any centre its value is at least \(\sum m_i w(t_i)\ge\min(m_i/N_i)\,w(\pi_L)\). The integral log generators give the upper bound. For the lower bound take a tame extension \(\pi_L=\varpi^e\) with each \(N_i\mid e\), splitting residue components and roots of unity as needed. At a generic minimum component one can étale-locally take an \(N_i\)-th root of the unit and replace \(t_i\) by that unit times \(t_i\). After base change and normalization the equation there splits into smooth branches \(t'_i=\zeta\varpi^{e/N_i}\). The remaining smooth parameters still generate the relative top line and the vertical order becomes \(em_i/N_i\). The étale calculation checks regularity and nonvanishing at the generic point of an actual normalized component, which descend along étale local rings. Apply the lower-divisor criterion there. The reduced strict case has \(N_i=1\). Bare normal-crossings support without these log and multiplicity hypotheses supplies no such proof for wild nonreduced fibres.

**A surface with a strict first-power defect.** On a common good field for \(E_1,E_0\), the product of their invariant generators gives \(s=1/2+3/4=5/4\) for \(X=E_1\times E_0\). The generic product component gives \(\alpha_K(X^d)\ge5d/4\) over every intermediate field, including the original \(K=\mathbb Q_2\), and the good field realizes equality in every dimension. Over \(K\), regrouping \(X^d=E_1^d\times E_0^d\) and applying §2 to each group gives the matching upper bound for all \(d\ge6\). Thus
\[
  \min_{L/K\ {\rm finite}}\alpha_L(X)
       =\inf_{d\ge1}\alpha_K(X^d)/d=5/4,\qquad
       \alpha_K(X)=27/16,\qquad \alpha_K(X^6)=15/2 .
\]
The first-power value comes from the pinned mixed-surface computation. [Mixed upper and lower witnesses](astra_w17_higherdim_shtukas_and_pair1.md#L67-L137) · [Common good frames](astra_w17_dimd_subadditivity_and_rlog_model.md#L127-L143)

## 6. One rational family for every finite prime

Work on \(F=\mathbb Q(E_1^{12})\). Make a finite set \(\mathcal W\) by the following prescription. At 2 take the coordinate permutations and elementary additions of §2. For each ordering use the affine flex polynomials and tangent residuals, or take all two-row choices from the raw \(b_1,b_2,b_3,b_4,R\) on two anchors followed by their ten raw secant residuals. Discard identically zero functions and zero wedges. The tangent, secant, moving coefficients and group additions are computed on the given equation with rational coefficients. The good coordinates prove the bounds and introduce no coefficients in \(\mathcal W\). For valuations directly on \(F\), the flex construction gives a good frame in a number field at 2 (use a good prime there and its conjugates in a Galois closure). A prolongation of any \(w\) to the constant compositum exists, and Galois conjugation over \(F\) permits the chosen prime. Thus the proof covers global function-field valuations as well as those on the completed-constant function field. [Algebraic flex and good equation](astra_w17_dimd_subadditivity_and_rlog_model.md#L127-L138)

Add all split tuples choosing \(x_i\) or \(y_i\) in each coordinate. The discriminant of the raw model is 64. At every odd prime the affine fibre is smooth and either \(2y\) or \(3x^2-1\) is a unit at an integral centre. The corresponding logarithm costs at most zero. At infinity \(x\) itself has negative logarithmic cost because 2 is a unit. These two rational functions suffice at every odd prime including 3. Consequently the single finite set satisfies
\[
 \forall p,\ \forall w\mid p,\quad
 \min_{T\in\mathcal W}w\!\left(\frac{\bigwedge d\log T}{\Omega_{12}}\right)
 \ \le\ \begin{cases}6,&p=2,\\0,&p>2.\end{cases}
\]
The lower divisors give equality after taking the supremum at each prime. The single rational scalar \(c=1/64\) works in `InLogLattice` because for a tuple with Jacobian \(J\), the coefficient \(1/(cJ)\) is integral at the given valuation. Thus the finite logarithmic cost is exactly \(6\log2\), with no denominator penalty. The tuple can vary with the place and valuation within this one family, precisely as the finite-cover question allows. [Orientation of the scalar and normalized logarithm](../../statements_only/statements_only/LangSilvermanConjecture.lean#L46-L84)

## 7. Unit-mass evaluation on the marked rational product

Use the three distinct finite marks \(0,a,c\), \(b=c-a\), and the observation point \(\infty\), in the frame \(d(1/z)\) in each factor. The product boundary is the union of the coordinate marked divisors. Evaluate at \((\infty,\ldots,\infty)\) in the exterior product frame, requiring a regular nonzero evaluation there. These are the geometric product versions of the curve predicates. The archive itself specifies a curve and independent forms at its places. The mass convention is product planar area, i.e. the density of the top pluriform in product coordinates. [Archive section and mass](../../statements_only/statements_only/SharpMordellConjecture.lean#L423-L441) · [One-factor normalization](../wave-16/astra_w16_audit_6p4_duality_and_z5.md#L24-L43)

Normalize the finite marks by their real diameter \(H\) to \(0,\lambda,1\), with \(\lambda=\delta/H\le1/2\) after reflection, where \(\delta\) is the least spacing. Write \(S(z)=z(z-\lambda)(z-1)\), \(p_m=2/m\) and \(k=m-3\). At a generic smooth marked divisor the mass is finite exactly when its pole order is \(<m\). A higher order already makes a transverse one-variable integral infinite on an open set of other coordinates. The product boundary has normal crossings, so these bounds suffice. A rational section with the prescribed polarization and unit leading evaluation has, up to the frame sign, the form
\[
  \frac{P(z_1,\ldots,z_d)\,(dz_1\wedge\cdots\wedge dz_d)^m}
       {\prod_i S(z_i)^{m-1}},\qquad
  \deg_{z_i}P\le k,\qquad [z_1^k\cdots z_d^k]P=1.                  \tag{5}
\]
Indeed multiplying by the allowed denominators gives a polynomial on affine space, and the canonical bundle has degree \(-2\) in every factor. This includes every marked mixed rational \(f\Omega_d^{\otimes m}\) via \(f=P\prod_i S(z_i)\). No nonzero evaluation is possible for \(m<3\).

Let \(J_{m,d}^{\mathbb F}\) be the infimum of the mass in (5) for coefficient field \(\mathbb F\), with \(J_m^{\mathbb F}=J_{m,1}^{\mathbb F}\). Write \(d\mu_m(z)=|S(z)|^{-2(1-1/m)}dA(z)\). The mass is \(\int |P|^{p_m}d\mu_m^{\otimes d}\). Rational approximation of the lower coefficients keeps the top coefficient 1 and gives the same infimum as real coefficients. On bounded coefficient sets the integrands are dominated by a constant times the product of \((1+|z|)^{2k/m}d\mu_m\), integrable at the marks and with \(O(|z|^{-4})\) density at infinity. Rational scalar rescaling likewise gives the supremum of the unit-mass logarithmic evaluation
\[
             M_{m,d}=dm\log H-\frac m2\log J_{m,d}^{\mathbb R}.      \tag{6}
\]
The factor \(H^{-2d}\) in the unnormalized monic mass follows by the change of variables in each coordinate.

The marking is essential if the unit-mass condition is read in isolation. In a coordinate \(t\) at the observation point 0, the cubic \(\epsilon^3(dt)^3/\prod_{j=1}^3(t-j\epsilon)^2\) has mass independent of rational \(\epsilon>0\) by \(t=\epsilon u\), and evaluation \(1/(36\epsilon^3)\). A fixed positive rational scalar makes every member unit-mass, so unrestricted moving poles give an infinite evaluation supremum already in dimension one. On a product the substitution \((t_1,t_2)\mapsto(t_1+t_2,t_2)\) in two such exterior-product densities gives mixed rational examples with the same mass by change of variables on the affine plane. These poles violate the prescribed marked boundary in (5).

### 7.1 Fubini, complex slices and rational descent

For any one-variable complex polynomial of degree at most \(k\) with leading coefficient \(A=[z^k]P\), its weighted mass is \(\ge J_m^{\mathbb C}|A|^{p_m}\), also when \(A=0\). Slice a mixed polynomial in its last variable, integrate this bound by Tonelli and iterate on the leading-coefficient polynomial. This is valid also when \(p_m<1\). Products of monic competitors give the opposite bound over \(\mathbb C\). In the real case the very last one-variable polynomial is real. Thus
\[
       J_{m,d}^{\mathbb C}=(J_m^{\mathbb C})^d,\qquad
       (J_m^{\mathbb C})^{d-1}J_m^{\mathbb R}
          \le J_{m,d}^{\mathbb R}\le (J_m^{\mathbb R})^d.           \tag{7}
\]
One cannot put \(J_m^{\mathbb R}\) on an arbitrary complex slice solely because the original multivariate polynomial has real coefficients.

At \(m=4\) the real and complex one-variable infima also agree exactly. Here \(P=z-u-iv\). At a fixed real abscissa \(x\) off the marks, the weight in the vertical coordinate \(y\) is even and decreasing in \(|y|\). Among translates of each interval of fixed length its mass is greatest when centred at zero. Integration over the level sets of the increasing function \(((x-u)^2+|y-v|^2)^{1/4}\) therefore bounds its weighted integral below by the value at \(v=0\). Integrate in \(x\) and approximate real \(u\) by rationals. Equation (7) now gives exact rational tensorization at both \(m=3\) and \(m=4\).

There is a sharper rational upper bound at *fixed* \(m\). Given a monic complex \(P\), write \(P^\#(z)=\overline{P(\bar z)}\), and \(T=\prod_iP(z_i)\). The polynomial \((T+T^\#)/2\) is real and monic in the joint top coefficient. Subadditivity of \(x^{p_m}\) for \(0<p_m\le1\) and invariance of the measure under conjugation give
\[
       J_{m,d}^{\mathbb R}\le 2^{1-p_m}(J_m^{\mathbb C})^d,\qquad
       \lim_{d\to\infty}(J_{m,d}^{\mathbb R})^{1/d}=J_m^{\mathbb C}.
\]
In particular any fixed-degree per-factor evaluation improvement over the rational split value is bounded by \(\tfrac12(1-2/m)\log2\) after division by \(m\), uniformly in the cusp and the number of factors. Indeed \(J_m^{\mathbb R}\le 2^{1-p_m}J_m^{\mathbb C}\) and \(J_{m,d}^{\mathbb R}\ge(J_m^{\mathbb C})^d\).

**Exact rational stable identity.** A product of monic admissible sections at degrees \(m,n\) is admissible at degree \(m+n\). Its density is the geometric mean of their densities with weights \(m/(m+n),n/(m+n)\). Hölder's inequality gives subadditivity of \(m\log J_{m,d}^{\mathbb F}\). Thus the ordinary limit \(\lim_m J_{m,d}^{\mathbb F}=\inf_{m\ge3}J_{m,d}^{\mathbb F}\) follows by writing every large degree as \(jm+r\) with fixed \(m\ge3\) and \(3\le r\le m+2\). Positivity is uniform in degree by (7) and the one-variable lower estimate below. For a one-variable complex competitor at \(m\), the section times its conjugate is a real monic competitor at \(2m\). In (5) its numerator is \(S\,P P^\#\), of degree \(2m-3\). Cauchy–Schwarz on the geometric mean of the two original mass densities shows its mass is at most the original mass. Therefore
\[
   J_*:=\inf_{m\ge3}J_m^{\mathbb C}=\inf_{m\ge3}J_m^{\mathbb R},\qquad
   \inf_{m\ge3} J_{m,d}^{\mathbb R}=J_*^d,\qquad
   \boxed{\ \lim_m M_{m,d}/m=d\,\lim_m M_{m,1}/m.\ }          \tag{8}
\]
The middle equality follows from (7) in both directions. Thus the archive-style limsup is an ordinary limit on these inputs. The degree change in this argument preserves the archive's rational coefficient restriction by the density argument above.

The pinned three-mark estimate gives \(2\pi\Phi_m\le J_m^{\mathbb C}\le J_m^{\mathbb R}\le72\pi e\,\Phi_m\) where \(\Phi_m=1+\frac m2((H/\delta)^{2/m}-1)\). Hence, writing \(L_0=\log(H/\delta)\),
\[
 \log H-\tfrac12\log(72\pi e(1+L_0))
 \ \le\ \frac1d\lim_m M_{m,d}/m
 \ \le\ \log H-\tfrac12\log(2\pi(1+L_0)).
\]
Equality (8) identifies even the one-factor bounded remainder for each individual triple. Mixed sections cannot reduce the unbounded \(\tfrac12\log(1+\log(H/\delta))\) loss. At \(m=3\), \(k=0\) leaves only the constant monic numerator, so the unscaled monic mass is exactly \(B_3^d|abc|^{-2d/3}\), and the cubic evaluation is \(d(\log|abc|-\tfrac32\log B_3)\). Taking the \(d\)-th root yields the same conductor extractor as on the original triple. [Uniform SI-10 estimates](../wave-16/astra_w16_audit_6p4_duality_and_z5.md#L45-L72) · [Exact cubic integral](../wave-16/astra_w16_audit_6p4_duality_and_z5.md#L244-L256)

### 7.2 Fixed expansions and the last pole order

On the rational line the archive window is \([2g,4g]=[0,0]\). The last positive pole order only arises at positive genus. For fixed expansions on pointed curves of positive genus, use the product pole divisor \(\sum k_i\,\mathrm{pr}_i^*(x_i)\) and the coefficient sup test in the product Laurent variables. Its section space is \(\bigotimes_i H^0(C_i,\mathcal O(k_i x_i))\), by degree-zero Künneth, also over the coefficient field of the chosen expansion. Extract the coefficient of \(\prod_{j\ne i} X_j^{-k_j}\) in a mixed section. This applies linear leading-coefficient functionals to the other factors, producing an actual one-variable section of pole order at most \(k_i\). A jointly monic section becomes monic of exact order \(k_i\), and its coefficients form a subset of the bounded product coefficients. Conversely the product of any collection of monic bounded rows is monic and bounded, since its separate-variable coefficients are products. Existence on the rectangular product is therefore **equivalent** to existence on each factor.

For clarity, on the pinned fixed-map example take \(K_0=4g,\ N=K_0+1,\ 1/K_0<a_0<1/(K_0-1)\), and expand a rational uniformizer as \(t=s_0X/(1+a_0X^N)\) with \(s_0>0\) rational and small. The monic order-\(j\) basis functions tend in coefficient sup norm to \(X^{-j}(1+a_0X^N)^j\). Every tested \(j<K_0\) is bounded. In every putative bounded monic order-\(K_0\) combination the pivot coefficients bound the lower-basis multipliers, because the pivot matrix tends to the identity. At \(X^1\) the limiting contribution is \(K_0a_0>1\) and all lower functions contribute zero. Hence the last order fails in every power by coefficient extraction. The pole-order proof uses the coefficient condition in `IsDisc`. Optimizing over a new expansion is a separate quantifier. [Archive fixed expansion](../../statements_only/statements_only/SharpMordellConjecture.lean#L44-L59) · [All-point-type construction and convergence](../wave-16/astra_w16_audit_6p4_duality_and_z5.md#L234-L242)

## List A · What remains open

1. The least stabilization dimensions inside the stated intervals for \(E_0,E_3,E_*,E_2,E_{8,1}\), and the optimal anchor count for each particular higher-dimensional cover.
2. Equality \(J_m^{\mathbb R}=J_m^{\mathbb C}\) at every individual \(m\) and every real triple beyond the cases proved here. The exact stable rational identity, fixed-degree complex identity and uniform fixed-degree cusp obstruction hold independently of this equality.
3. Log-lattice behavior on general wild nonreduced models outside the component and cover hypotheses, and the effect of optimizing the archimedean pole window over all expansions.
4. A global arithmetic section with the Z5 positivity estimate, the universal height inequalities, and a foundational definition of the integers explaining all 41 statements remain open. In particular the exact cubic extraction of \(|abc|\) does not give an upper height bound in terms of its radical. [Canonical obligations](../../STRENGTH_LEDGER.md#L27-L40)

## List B · Proved results

1. **Optimal elliptic stabilization.** Six factors suffice over every finite extension of every \(\mathbb Q_p\). The exact \(E_1\) fivefold \(41/16\) forces six. Four is sharp at 3 and one suffices for \(p\ge5\).
2. **Descent in every dimension.** At most \(q-1\) retained points handle every row simultaneously. A reduced minimum component or the stated tame log model gives the matching lower bound. On \(E_1\times E_0\) the common infimum is \(5/4\), attained by fixed-field powers from six.
3. **Simultaneous finite places.** One finite rational family and \(c=2^{-6}\) attain \(6\log2\) on \(E_1^{12}\) over \(\mathbb Q\).
4. **Archimedean boundary.** Stable rational unit-mass evaluation is exactly additive, the unbounded SI-10 gap persists per factor, and the independent last fixed-expansion test survives all rectangular products.

## Verification and custody receipts

The exact verifier ran with `uv run --offline --with sympy python3 -B`, Python 3.14.6 and SymPy 1.14.0, with bytecode disabled. Each fresh stage has a 15-second `SIGALRM`. Use `--selftest` for the eight rejected mutations and `--resume --selftest` against the same `--checkpoint` for reuse. The checkpoint binds source, pins and software versions, and custody runs live on every resume. SymPy checks the moving equation, its inverse and infinitesimal action, the unit minor, both rays of the full depth cone, the other reduction charts, the named cubics, the row elimination, the block determinant, the finite scalar and the polynomial degree and cubic pullback identities. The valuation quantifiers, geometric component argument, Hölder and Fubini inequalities are proved in the text. [Verifier](../checks/astra_w17_eventual_zero_cofactor_and_adelic_check.py)

The TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` and 346,624 bytes. All 41 regular Lean members (314,896 bytes) agreed byte for byte with the working sources and the base Git blobs. Both pins carry the same archive tree. The overlay's four required reading hashes, in the order universal slope, higher-dimensional surface, Wave 16 duality, canonical ledger, are `eab8d7d4d7006c8bc5d88fdef3d56aec39d1ac888392cba5c64c7d1d8a7a5f70`, `a7daa7dbff596d72bd3efa213d61790ba1d2698fab80a4924c552e5acdd407b7`, `a08235b10a3a8c6852c16c2572c8528232d5c2ba7ce28d8328d9638032e53915` and `8372b7a1576b517c37551d2f2f63213db348023d316ebf1f879ee668e6449b54`. The verifier SHA-256 is `857d15bd662adb644057ddd783fe1825888071457dac795d9dd8946502754217`.

| Fresh stage | Elapsed ns | Deterministic result SHA-256 |
|---|---:|---|
| Archive and pinned inputs | 420,993,250 | `5a2a86889062f1d3d720fd67bf37d2bbde7650d5bcc3906498c579d0cdecada1` |
| Moving elliptic frame | 394,311,708 | `2716b2eea352cc100402692a49ffc1163542806352680c48f3d51e52db688c3a` |
| Dyadic depth cone | 28,276,875 | `3b44d2ba13ad5643bd41a6bce9c1ba2d98f0829cfcdbc53110de7a0ec5193141` |
| Other reduction charts and flex | 126,649,125 | `cfc75834c19078a41a25ec8549c7b91fdf426b49e112715d86083409e96a0f13` |
| Named examples and least dimension | 4,388,458 | `dbf6e55faebadd6b4025fdea9dbc3ced54fd707185a3c875f704ac75b041740c` |
| Pooled rows and exterior determinant | 101,255,917 | `675302e9ef11147d8fc952a233de81022c811730aa06d6f4976370ea63ffcd0e` |
| Model and all-prime identities | 21,706,625 | `3db65cd12bf53e51b6a592c428a425ac8fdfc89d0edf204ba392a0ae8431c560` |
| Archimedean algebra | 182,948,125 | `d001896fa092ea25a087f9fa912f3241706a9548e99db899f0ad707389b283ee` |
| Eight rejected mutations | 643,697,958 | `bd6e3688e1f1527157cc119952e8e4e872a292a5f62a9105030f51d49ad06338` |

Fresh self-test took **1,944,207,458 ns** internally and **3,582,000,166 ns** wall. Resume took **293,794,417 ns** internally and **1,325,723,042 ns** wall, including a live **288,850,750 ns** custody check and eight reused stages. Both exited 0 with result SHA-256 `9404fc348dd36b675dc5c09a4f7640b68ed85de75d6fefc713bd279dcb675f92`. The inbox entry records the completed report digest. H1 remained sealed throughout.
