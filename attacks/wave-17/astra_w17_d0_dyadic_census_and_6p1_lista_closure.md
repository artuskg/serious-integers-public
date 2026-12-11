# Dyadic stabilization, quaternion inertia and the regular semistable lattice

Research pin `55b679acf021191b53afe837f041f8b52d1e1f0c`. The archive has 41 regular members, 346,624 bytes and SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. All 41 member contents equal their tracked statement blobs at that pin. The TAR and response are separately hash-pinned local inputs. The audit identifies its response by SHA-256 `2e704569f29264224bc3fe6acf6e291cce75ceb7d4a75958fe77152f72ff50e9`. The two sources use \(E_3\) for different curves. Here it denotes \(y^2=x^3-3x+4\). [Audit receipt](opus_audit_w17_6p1.md#L250-L259) · [Prior product table](astra_w17_eventual_zero_cofactor_and_adelic.md#L123-L132)

Over \(\mathbf Q_2\) the least stabilization dimension is six precisely for quaternion wild inertia. All five requested benchmarks attain six. The linear upper ramp is sharp on three of them and strict in all three interior dimensions on the other two. The [census](#census) gives their slopes and representatives of every positive and negative excess class. On a regular semistable proper curve the special-component tests also determine the fixed-field logarithmic lattice in every degree and valuation rank, inside the generic log-canonical space.

## The quaternion obstruction

Let \(D_i\) differentiate against the invariant form of factor \(i\). Write \(s=(v(\Delta_{\min})-\max(0,-v(j)))/12\), with \(v(2)=1\). The cost is the valuation of a logarithmic Jacobian determinant in these frames. A rational upper bound has to work in every ordered value group, in units of \(w(2)\). Put \(\delta_d=\alpha(E^d)-ds\). We use the established all-rank upper bound \(\delta_d=0\) for \(d\ge6\), \(\delta_d\le(6-d)\delta_2/4\) for \(2\le d\le6\), and the reduced-component lower divisor \(ds\). [Definitions and lower divisor](astra_w17_eventual_zero_cofactor_and_adelic.md#L30-L36) · [All-rank cover](astra_w17_eventual_zero_cofactor_and_adelic.md#L81-L99)

**Theorem.** If the wild inertia on potentially good dyadic \(E\) is \(Q_8\), then \(d_0(E)=6\). For fixed \(d\ge2\) and all sufficiently small positive \(t\) of odd denominator, after finite tame extension putting \(t\) in the constant value group there is a divisorial test of cost \(ds+(6-d)t\). Its restriction is a divisorial lower test over the original field. Equality of the local costs is asserted over the auxiliary field. In particular the fivefold has a positive rational gap.

**Stable residue field.** Take a finite tame extension \(K\), including any necessary unramified extension, after which the good extension \(L/K\) is totally ramified Galois with group \(G=Q_8\). Use the field of the prime-to-two level-three structure, remove its residue extension and take the fixed field of wild inertia. Write \(e=8\) for the relative index. Choose good coordinates reducing to \(Y^2+Y=X^3\), extending residue constants finitely if needed. Wild inertia fixes the residue constants and acts faithfully on this curve, diagonally on its powers. Its eight transformations are
\[
 X\longmapsto X+c^2,\qquad Y\longmapsto Y+cX+b,\qquad
 c\in\mathbf F_4,\quad b^2+b=c^6 .
\]
Substitution verifies the equation, and the four choices of \(c\) and two choices of \(b\) exhaust the Sylow group. Faithfulness follows from good reduction and étale three-torsion. At the generic point of the good special product the extension of residue fields has degree at least eight by the faithful action. The constant field extension has degree eight. The restricted residue field is therefore the invariant field and the value groups coincide. There is \(g\) in the product field over \(K\) whose primary value equals that of a uniformizer \(\varpi_L\) and whose residue after division by \(\varpi_L\) is 1. An arbitrary lift of that value has invariant normalized residue, since wild inertia fixes the initial of \(\varpi_L\). Divide it by a unit lifting that invariant residue.

**Invariant parameters.** In the special product let \(k,b_0\) be the slope and intercept of the line through the first two points, \(h=b_0+k^3\), and \(Z_i=Y_i-kX_i-b_0\) for \(i>2\). Use the \(d\) functions
\[
 U=k^4+k,\qquad V=k^6+h^2+h,\qquad Z_3,\ldots,Z_d.
\]
Substituting the line in the cubic and translating \(X\) by \(k^2\) gives the depressed cubic with coefficients \(U,V\). The translated abscissa and the residual ordinates are invariant under the simultaneous group action. In characteristic two \(dU=dk,\ dV=dh\), hence \(dU\wedge dV=dk\wedge db_0\).

In independent formal directions of the identity put \(X_i\sim T_i^2,\ Y_i\sim T_i^3\), where the \(T_i\) are independent with pole weight one. This follows from the uniformizer \(-X/Y\). The pole weights of \(k,b_0,h\) are \(1,3,3\). Write \(K_0,B_0\) for the leading slope and intercept on the cusp. The leading invariant functions are
\[
 K_0^4,\qquad B_0^2,\qquad T_i^3-K_0T_i^2-B_0\quad(i>2).
\]
The first two directions are ordered roots of \(T^3-K_0T^2-B_0=0\). Its derivative is \(T^2\) in characteristic two and its generic constant term is nonzero. Conversely the ordered pair determines \(K_0,B_0\) rationally, so these are algebraically independent. Each further residual ordinate adds an independent variable followed by a separable cubic. The full direction field over the displayed leading functions has inseparable degree exactly \(4\cdot2=8\).

There is also an explicit trace lift. The special function \(H=h k^3\) has \(G\)-trace 1. The central pair \(h,h+1\) first gives \(k^3\), then \(\sum_{c\in\mathbf F_4}(k+c)^3=1\). Use the same coordinate expressions on a good mixed-characteristic model. For any lift \(Q\) of an invariant use \({\rm Tr}(H Q)/{\rm Tr}(H)\); for the uniformizer use \({\rm Tr}(H\varpi_L)/{\rm Tr}(H)\). These are defined over the fixed field and have exactly the primary initials specified above.

The Jacobian of \(k,b_0\) in the two good invariant frames is, up to sign, the Vandermonde of the three abscissas cut out by the line. Indeed \(db_0+X_i\,dk=(D'Y_i-kD'X_i)\omega'_i\), and the partial on the right is the derivative of the line-intersection cubic at \(X_i\). Each abscissa difference has pole weight two since the three leading roots are distinct. Each \(D'_iZ_i=3X_i^2-k\) has pole weight four. Dividing the determinant by \(UV\prod Z_i\) gives valuation \((4+6+3(d-2))-(6+4(d-2))=6-d\) at the auxiliary infinity divisor.

**Lifting to a numerical divisor.** Lift \(U,V,Z_i\) to primary-value-zero rational functions \(q_j\) over \(K\) by the invariant-residue assertion. On the good product take independent formal parameters at Gauss depth \(t\) at the identity. In the good field the group is the constant group after a tame extension realizing \(t\), and the residue is the rational direction field. One construction takes the generic point on the blowup chart with parameters \((-X_i/Y_i)/c_t\), \(v(c_t)=t\), on the identity branch. For a fixed rational function the primary initial and then its leading homogeneous term at the identity give the value and initial for all sufficiently small \(t>0\). Indeed write numerator and denominator as polynomials in good \(X_i,Y_i\), of degree at most one in each \(Y_i\) by monic division. Their coefficients form finite lists. Among terms of least constant value the distinct \(X_i^{a_i}Y_i^{b_i}\), \(0\le b_i\le1\), have distinct pole multiindices \(2a_i+3b_i\). Ties of total degree cannot cancel at independent \(T_i\). Terms with a larger primary value remain higher for small \(t\). Apply the same comparison to all partials and the determinant. Every good-frame logarithmic partial of \(g\) has a strictly positive primary gap or vanishes, since \(g/\varpi_L\) reduces to 1 and the good derivations preserve the primary DVR.

It remains to control *all* rational functions at one numerical \(t\). After adjoining constants of odd ramification index \(m\) to realize \(t\), use a power of \(g\) times a new ground constant to generate the value group. In new integer units the old generator and the new ground uniformizer have coprime values \(m,8\). The logarithmic partials of this generator \(g_t\) retain the positive primary gap uniformly, since the derivative multiplier is an integer. The restriction has the same value group as the good field. Divisoriality and finiteness here can also be seen directly: on the normalized \(q_j\) the valuation is Gauss by algebraic independence of their residues. Its DVR is a localization of a polynomial algebra over the complete ground DVR. The full product field is finite over this rational field, so the localized normalization is the restricted DVR and is essentially of finite type by excellence. All eight automorphisms preserve the valuation and act trivially on its residue: they fix the initials of constants and of the scaled formal parameters. In good mixed-characteristic coordinates their substitutions at the identity have integral coefficients, unit linear term reducing to 1, and higher terms of higher \(t\)-weight. The residue extension is purely inseparable of degree eight. Indeed the valuation is divisorial, hence has an excellent DVR. Finite extensions of its completion have degree equal to ramification index times residue degree. All eight automorphisms belong to the decomposition group. A separable residue subextension lifts by henselization, so the trivial action on the residue rules it out.

Scale each \(q_j\) by a ground constant to a unit. Their direction initials have inseparable degree eight in the full direction field by the cubic calculation. Multiplicativity of inseparable degrees makes the restricted residue field separable over the field of these \(d\) initials. At the restricted DVR \(W\), the logarithmic module is generated by the \(d\log q_j\) and \(d\log g_t\). Indeed \(W\) is essentially of finite type over the ground DVR, the conormal sequence generates \(\Omega_{W/R}\otimes\kappa(W)\) by \(dg_t,dq_j^{\rm norm}\), and Nakayama gives the ordinary generators. Every field element is a power of the uniformizer times a unit. A top wedge using \(d\log g_t\) costs strictly more than the displayed determinant for small \(t\), by the positive primary gap and finite comparison. This proves the lower bound uniformly in all rational tuples at that divisor. Restoring the original invariant frame adds \(ds\). Restriction through a finite constant extension preserves residue transcendence degree \(d\), and can only increase the minimum over rational tuples.

## Converse and an inertia test for every coefficient row

**Tame descent of the logarithmic span.** A finite tame change of constants preserves the threshold for a fixed frame in the original units. Restriction of a lower bound is immediate. For an upper bound pass locally to the henselization of the given valuation ring. Henselizations and unramified extensions are ind-étale locally, and their differentials of integral elements are integral combinations of differentials downstairs. Their value group is unchanged, so a logarithm of any element is a base logarithm plus a logarithm of a unit. After a further unramified extension a finite tame extension of a henselian field is generated by radicals of elements of the ground field, of prime-to-residue-characteristic orders generating the relative value group. For the constant extensions here one can take a root of the constant uniformizer: divide out the part of its value class already present, absorbing unit radicals in the unramified extension by Hensel. The remaining radical powers are an orthogonal basis by distinct value cosets. Its logarithm is a unit multiple of a base logarithm. Termwise differentiation in this basis expresses any logarithm integrally in the old logarithms. This proves the assertion also at arbitrary rank. In a top line a finite integral expansion with the required bound supplies an old tuple meeting the bound.

**Quadratic descent.** For a quadratic constant step and a valuation invariant under its involution \(\gamma\), descending any given finite top-wedge cover costs at most \(v(2)\). It costs at most \(\epsilon=w((\gamma f-f)/f)\) if this is smaller for some nonzero \(f\) upstairs. A split step costs zero by henselization. To prove the bound choose a trace-zero generator \(\theta\). Write every test function as a base element times \(\theta-c_j\), omitting pure base functions. Include the probe \(f\) and \(\theta\). Choose \(h=\theta-c\) of largest value on this finite list. Each logarithm is an integral combination of old logarithms and \(d\log h\), by expanding \(\theta-c_j=h+(c-c_j)\). If \(w(h)=w(\theta)\), then \(d\log h=-(c/h)d\log c\) is already integral in base logarithms (also if \(c=0\)). Otherwise \(w(h)>w(\theta)\), and
\[
 d\log N(h)=(1+h/\gamma h)d\log h,\qquad
 w(1+h/\gamma h)=w(2\theta)-w(h)<w(2).
\]
Indeed \(2h\) has larger value than \(h-\gamma h\). The displayed loss is at most that of the included probe. Alternation uses the exceptional logarithm at most once. Invariance gives nonnegative displacement values. This argument needs no maximal approximation over an infinite field.

**Classification of the maximum.** On a supersingular good curve over the maximal tame base the wild group is trivial, \(C_2,C_4\), or \(Q_8\). For descent it suffices to work over a finite tame field realizing the chosen data. In the two cyclic cases pick an affine flex and good flex coordinates
\[
 x=r+u^2X,\qquad y=h+\lambda(x-r)+u^3Y,\qquad
 Y^2+a'_1XY+a'_3Y=X^3,\qquad v(u)=s .
\]
Here \(a'_3\) is a unit, \(v(a'_1)>0\); a nonzero three-torsion point exists over the good field after unramified enlargement. The central involution takes the raw flex and its tangent to their negatives, fixes \(r\), and changes \(h,\lambda\) by the raw negation formulas. At any point above the identity of formal depth \(\tau>0\) put \(a=s-\tau\). The function \(f=y-h-\lambda(x-r)\) has value \(3a\), and the difference of its conjugates, up to sign, is
\[
 (2h+a_1r+a_3)+(2\lambda+a_1)(x-r)
       =u^3a'_3+u a'_1(x-r)
\]
in terms of the raw \(a_1,a_3\). Its displacement is at most \(3\tau\), except possibly if \(2\tau=v(a'_1)\) and the two initials cancel. Such exceptional points at this depth all have the same initial normalized abscissa and therefore the same leading formal parameter (Frobenius is injective). Use the shallowest point as probe whenever it is nonexceptional. If it is exceptional, replace each other exceptional point by its sum with that point. All exceptional points have the same depth and leading parameter. The integral group-coordinate change has determinant one, and formal addition increases each replaced depth. After sorting, either a shallowest nonexceptional point is available or the second point is nonexceptional and supplies the probe. The good ordinate on every factor at infinity has relative logarithmic cost \(s-\tau_i\), since \(D'Y=3X^2-a'_1Y\) has weight \(-4\tau_i\). An affine factor is already covered with total cost at most \(ds\) over the original field by the affine-anchor argument. [Affine centre and formal addition](astra_w17_eventual_zero_cofactor_and_adelic.md#L38-L49)

For \(C_2\), the single descent costs at most \(3\tau_1\) or \(3\tau_2\) in these two cases. The sum of the depths pays this cost for \(d\ge4\). For \(C_4\) first descend the central step. At the second quadratic step \(x_1-r\) is available over the intermediate field. A generator moves the abscissa of the affine flex to a different one on the good special fibre: order-four automorphisms translate its good abscissa by a nonzero element. Thus \(v(r-r^\gamma)=2s\), giving displacement exactly \(2\tau_1\). For \(d\ge5\), \(\sum\tau_i\ge5\tau_1\) and \(\sum\tau_i\ge\tau_1+4\tau_2\ge2\tau_1+3\tau_2\). These arbitrary-rank bounds prove \(d_0\le4\) for \(C_2\) and \(d_0\le5\) for \(C_4\). With tame good reduction one has \(d_0=1\) by tame descent. For ordinary or potentially multiplicative reduction the original one-point cover gives \(d_0=1\). We have proved the exact pointwise criterion
\[
                        d_0(E)=6\quad\Longleftrightarrow\quad G_{\rm wild}=Q_8 .
\]
[Ordinary and multiplicative cases](astra_w17_eventual_zero_cofactor_and_adelic.md#L111-L119)

**How to apply the criterion inside a class.** The four flex abscissas are the roots of the three-division quartic. Over the maximal tame field its splitting group is the quotient of \(G_{\rm wild}\) by its central signs. For a short equation \(y^2=x^3+Ax+B\) the monic quartic is \(x^4+2Ax^2+4Bx-A^2/3\). The squares of the three pair sums of its four trace-zero roots are \((-4A+\zeta^iD)/3\), where \(D^3=-\Delta\), \(i=0,1,2\). This follows by expanding their cubic resolvent. Up to the square 36 these are \(c_4+12\zeta^iD\). When \(c_6\ne0\) their product is a nonzero square and the roots of the quartic are half signed sums of the three chosen square roots. Thus the test is whether **all three** quantities are nonsquares over the maximal tame field. It is invariant under the initial short-coordinate change. For \(j=1728\) the nonzero pair-sum squares are scalar multiples of \(\zeta-1,\zeta^2-1\). Their product has square class 3, ramified over the unramified base and still nonsquare over the tame base. They are Frobenius conjugate up to a common rational scalar, hence independent. Thus all the rational quartic twists at \(j=1728\) have \(Q_8\). At \(j=0\) the four abscissas are 0 and the roots of a pure cubic and the projective group is tame.

The radical test is finite. Use the unramified quadratic field and \(2^{1/3}\); the cube root of the rational unit part of \(-\Delta\) lies in \(\mathbf Q_2\) by Hensel. A nonzero element \(z\) acquires a square root over the maximal tame field precisely when its valuation in \(2^{1/3}\)-units is even and its unit part is a square modulo 4 over the unramified closure. In one direction a ramified quadratic stays wild after tame extension. In the other, once the quotient is \(1+4c\), solve \(v^2+v=c\) by unramified extension and Hensel. Square residues at earlier levels can be tested by successive digits because the residue field is perfect.

Three shortcuts determine whole rows. An odd Swan conductor forces nonabelian inertia by the determinant-one character decomposition and Hasse–Arf; the only nonabelian possibilities have wild group \(Q_8\). If \(0<v(j)<12\), the good flex equation has \(v(a'_1)=v(j)/12\), from \(c'_4=(a'_1)^4-24a'_1a'_3\). Over the fixed field of the central signs, twist by their quadratic character to have tame good reduction: the inertia action there is scalar and the twist kills it. After tame base enlargement that twist has a good flex equation with the same \(j\). Consequently an odd \(v(j)<12\) forces the projective wild degree to be divisible by four. A value \(v(j)=2\bmod4\) in this range forces a nontrivial projective group. If \(3\nmid\nu=v(\Delta_{\min})\), tame inertia has order divisible by three, since \(v(u)=\nu/12\) at good reduction. Its conjugation in the binary tetrahedral group excludes a projective wild group of order two. Finally, if \(v(j)=6\) and \(6\mid\nu\), then \(D\in\mathbf Q_2\) and \(b=c_4/(12D)\) is a rational unit. With \(c_6\ne0\), \(c_6^2=(12D)^3(b^3+1)\) forces \(b\equiv3\bmod4\): the other parity of the odd unit would give an odd square valuation. The product identity puts \(c_4+12D\) in the square class of \(b^2-b+1\equiv3\bmod4\). Its two companions are conjugate, so all three are nonsquares.

## Census

Here “all”, “mixed” and “none” quantify over the coefficient class and refer to the property \(d_0=6\). The pointwise radical criterion decides the mixed rows. Every class from the two published tables occurs below. [Dyadic class definitions and scalar costs](astra_w17_complete_dyadic_p2_classification.md#L27-L64)

| Coefficient classes | Attain six | Deciding evidence |
|---|---|---|
| II-qL | all | The normalized coefficients give \(v(c_4)=5,\ \nu=6,\ v(j)=9\). |
| III-m1, III-l1, III-m2, IIIs-l1, IIIs-m3, IIIs-l2 | all | Odd Swan conductor. |
| I2-m3 | all | \(v(b_2)=3,\ v(b_4)=4\) in the usual invariant notation, so \(v(c_4)=6,\ \nu=12,\ v(j)=6\). |
| II-qH, I0-l1, I1, I2-deep, I3, IIs-l1 | all | Odd Swan conductor. |
| II-m1, II-p2, III-deep, I0-m2, I0-deep, IIIs-deep, IIs-deep | mixed | Opposite examples below. |
| IV, IV* | none | \(\alpha_1=s\). |
| IIs-m3 | none | \(\nu=12\) puts inertia inside \(Q_8\): the projective cubic resolvent splits over the unramified base. With full \(Q_8=G_1\), its commutator lies in \(G_2\), so the first Swan contribution is 2 and the next is positive. The row has Swan 2. |
| star-l1 | indices 2, 3 all; indices \(\ge4\) none | \(v(j)=4-j_*\) through the ordinary boundary, with \(j_*\) the star index. At 2 use \(v(j)=2,\ 3\nmid\nu\); at 3 use \(v(j)=1\). Beyond the boundary \(\alpha_1=s\). |
| star-deep | index 4 mixed; indices 5, 6, 7 all; indices \(\ge8\) none | \(v(j)=8-j_*\); the values \(3,2,1\) force \(Q_8\) (at 6, \(\nu=16\)). Then \(\alpha_1=s\). |

The following pairs are given as \((a_1,a_2,a_3,a_4,a_6)\). Membership uses the terminal Tate chart and the coefficient selectors in the pinned tables. The two abscissa tests use the actual degree-three tame uniformizer where necessary.

| Mixed row | \(d_0=6\) | \(d_0<6\) |
|---|---|---|
| II-m1 | (4,0,2,2,2) | (0,0,2,0,2) |
| II-p2 | (0,0,0,-3,4) | (0,0,0,0,2) |
| III-deep | (8,0,8,6,0) | (8,0,8,6,8) |
| I0-m2 | (4,2,4,8,8) | (0,0,4,0,8) |
| I0-deep | (4,0,8,8,8) | (0,0,0,0,8) |
| IIIs-deep | (8,0,16,24,64) | (8,0,16,24,0) |
| IIs-deep | (4,0,16,32,32) | (0,0,0,0,32) |
| star-deep at index 4 | (0,2,0,16,0) | (0,2,16,16,0) |

**Named benchmarks.** Every displayed entry has an all-rank cover and a divisorial lower bound. The square on \(E_0\) and the full \(E_1\) sequence use the pinned product certificates. The proofs below give the remaining sharp product bounds. In every row \(\alpha_n=ns\) from \(n=6\).

| Curve (right side of the short equation) | \(s\) | \(d_0\) | \(\alpha_1\) | \(\alpha_2\) | \(\alpha_3\) | \(\alpha_4\) | \(\alpha_5\) | \(\alpha_6\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| \(E_0,\ x^3-2x\) | 3/4 | 6 | 5/4 | 11/6 | 29/12 | 49/16 | 121/32 | 9/2 |
| \(E_3,\ x^3-3x+4\) | 1/2 | 6 | 5/6 | 7/6 | 51/32 | 33/16 | 81/32 | 3 |
| \(E_*,\ x^3+2x+2\) | 1/2 | 6 | 7/8 | 5/4 | 27/16 | 17/8 | 41/16 | 3 |
| \(E_2,\ x^3+4x\) | 1 | 6 | 5/4 | 17/8 | 99/32 | 65/16 | 161/32 | 6 |
| \(E_{8,1},\ x(x-8)(x+1)\) | 5/6 | 6 | 1 | 7/4 | 41/16 | 27/8 | 67/16 | 5 |
| \(E_1,\ x^3-x\) | 1/2 | 6 | 7/8 | 5/4 | 27/16 | 17/8 | 41/16 | 3 |

The ramp \(\delta_n=(6-n)\delta_2/4\) holds for all \(2\le n\le6\) in the last four rows. Its inequality is strict at *each* of \(n=3,4,5\) in the first two rows. The excess in the \(E_0\) threefold is \(1/6\), attained by prolonging the square divisor. The fourfold and fivefold attain their bounds on a different divisor.

Here \(E_0,E_2,E_1\) have \(j=1728\); \(E_3\) has \((\nu,v(j))=(6,6)\); \(E_*\) has \(v(j)=9\); \(E_{8,1}\) has \((10,2)\). [Scalar lower divisors for these equations](astra_w17_valuegroup_genus2_d0_and_cover_archimedean.md#L50-L77) · [Published square and fivefold certificates](astra_w17_eventual_zero_cofactor_and_adelic.md#L87-L99)

**Representatives of all eight positive classes and every negative range.** The tuple is the integral \((a_1,a_2,a_3,a_4,a_6)\) before completing the square. The first five rows together with II-qL (\(E_*\)), III-l1 (\(E_1\)), and IIIs-l1 (\(E_{8,1}\)) exhaust the positive classes. The next four rows represent the negative ranges with positive scalar defect. Every representative in this table has \(d_0=6\). The sharp profiles pertain to the indicated curves. The class-wide conclusions are in the two classification tables.

| Class and representative | \(s\) | \(\alpha_1\) | \(\alpha_2\) | \(\alpha_3\) | \(\alpha_4\) | \(\alpha_5\) | \(\alpha_6\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| III-m1 (0,0,2,6,0) | 1/3 | 1/2 | 3/4 | 17/16 | 11/8 | 27/16 | 2 |
| III-m2 (0,0,4,6,0) | 2/3 | 9/8 | 5/3 | 71/32 | 45/16 | 109/32 | 4 |
| I2-m3 (0,2,0,8,0) | 1 | 11/8 | 9/4 | 51/16 | 33/8 | 81/16 | 6 |
| IIIs-m3 (0,0,8,24,0) | 1 | 11/8 | 9/4 | 51/16 | 33/8 | 81/16 | 6 |
| IIIs-l2 (4,0,0,24,0) | 7/6 | 13/8 | 8/3 | 119/32 | 77/16 | 189/32 | 7 |
| star-l1, 3 (2,2,8,0,0) | 11/12 | 1 | 15/8 | 89/32 | 59/16 | 147/32 | 11/2 |
| star-deep, 5 (4,2,16,0,0) | 5/4 | 3/2 | 21/8 | 123/32 | 81/16 | 201/32 | 15/2 |
| star-deep, 6 (4,2,0,32,0) | 4/3 | 3/2 | 11/4 | 65/16 | 43/8 | 107/16 | 8 |
| star-deep, 7 (4,2,32,0,0) | 17/12 | 3/2 | 23/8 | 137/32 | 91/16 | 227/32 | 17/2 |

Across the two negative families the **scalar defect** is \(\alpha_1-s=\mathrm{Sw}/12+\Delta_{\rm wild}\). The exact class-wide behavior is

| Family and index | Wild excess | \(\alpha_1-s\) | \(d_0\) | \(\alpha_n,\ n\ge d_0\) |
|---|---:|---:|---:|---|
| star-l1, 3 | \(-1/12\) | \(1/12\) | 6 | \(11n/12\) |
| star-l1, \(\ge4\) | \(-1/6\) | 0 | 1 | \(n\) |
| star-deep, 5 | \(-1/12\) | \(1/4\) | 6 | \(5n/4\) |
| star-deep, 6 | \(-1/6\) | \(1/6\) | 6 | \(4n/3\) |
| star-deep, 7 | \(-1/4\) | \(1/12\) | 6 | \(17n/12\) |
| star-deep, \(\ge8\) | \(-1/3\) | 0 | 1 | \(3n/2\) |

For explicit representatives also covering every index in the two zero-defect tails take \((l,2,m,p,2^{2k+6})\), with \(l=2,4\) respectively. For odd index \(2k+1\) use \(m=2^{k+2},p=2^{k+4}\), and for even \(2k+2\) use \(m=2^{k+4},p=2^{k+3}\). These are terminal double-root charts, giving a representative throughout each tail. When \(\alpha_1=s\), the product of the one-factor upper witnesses costs at most \(ns\), and the special-component divisor gives the opposite bound. The negative rows with \(d_0=6\) have strictly positive total defect in each of dimensions two through five.

**An exact contrasting sequence within II-p2.** For \(y^2=x^3+2\), take the good flex \((0,\sqrt2)\), horizontal tangent, with \(s=1/2\). In the all-infinity cell put \(a_i=s-\tau_i\), ordered decreasingly. Then \(w(x_i)=2a_i,\ w(y_i-\sqrt2)=3a_i\). The first point costs at most \(a_1\) for \(3a_1\le1/2\) using \(y_1\). For \(3a_1>1/2\) it costs at most \(\min(4a_1-1/2,3/2-2a_1)\) using \(y_1,x_1\). Every further \(y_i-y_1\) costs at most \(a_i\) in its direction. The two lines meet at \(a_1=1/3\), giving
\[
 \alpha_d=\max\{d/2,\,5/6+(d-1)/3\}.
\]
For the strict square branch use independent Gauss \(w(x_i)=2/3\). The first ordinate adds value \(1/2\), and \(S=y_2-y_1\) has weight 1 and initial square \({\rm in}(x_2)^3-{\rm in}(x_1)^3\), nonsquare by its simple factor \(X_2-X_1\). The corrected row \(D_1+(x_1^2/x_2^2)D_2\) kills \(S\) and gains \(5/6\) on the two abscissas and \(y_1\). The second row gains at least \(1/3\) throughout. Gauss and the orthogonal quadratic bases extend the gains to all fractions. In the group generated by the two abscissa weights and the constants, \(1/2\) is new; the next residue equation is taken after this first quadratic. The first step alone attains \(5/6\); the reduced component attains \(d/2\). Thus this class contains exact least dimensions **three and six**.

### The requested type-II square

For \(E_3\), \(d=x-1,\ z=y-d\) satisfy \(z^2+2dz=d^3+2d^2+2\), \(B=Dz=3d^2+4d-2z,\ Dd=2y\). We spell out the transfer of the square argument since the earlier result used a different cubic. Put \(a=\min w(d_i),\ R=d_2-d_1,\ S=z_2-z_1,\ t=w(R)\). At \(a\le1/3\) the smaller point's \(z\) costs at most \(1/6\) by its quadratic (at equality \(w(z)\ge1/2\)); the other point costs at most \(5/6\). Otherwise both \(w(z_i)=1/2\). For \(1/3<a<3/4\), \(w(z_i^2-2)\ge3a\), hence \(w(S)\ge3a/2\), by \(S^2+2z_1S=z_2^2-z_1^2\). At the minimum \(w(B_i)=2a\); \(S\) costs at most \(a/2\). Append the other scalar bound \(5/6\) for \(a\le2/3\), and \(3/2-a\) from its abscissa otherwise.

For \(a\ge3/4\) the same calculation gives \(w(S)\ge9/8\) (use the bound \(3\cdot3/4\) for \(w(z_i^2-2)\)). If some \(w(B_i)=3/2\), its relative cost is at most \(3/8\), and the other abscissa costs at most \(3/4\). Otherwise both \(w(d_i)=3/4\). Relabel with \(c=w(B_1)=\min w(B_i)>3/2\). If \(t\ge13/12\), use the first abscissa and \(R\), of combined cost at most \(3/4+3/2-t\). If \(3/4\le t<13/12\), subtraction gives
\[
 S^2+2(y_1+R)S=B_1R+(3d_1+2)R^2+R^3 .
\]
At \(c\le3/4+t\), \(w(S)\ge(c+t)/2\), so its partial costs at most \(3/8\). Otherwise \(w(S)\ge t+3/8\). Then \(B_2-B_1=(6d_1+4)R+3R^2-2S\) has value \(2t\). The Jacobian of \(R,S\) is, up to sign, \(2[y_1(B_2-B_1)-(y_2-y_1)B_1]\); the second summand in brackets has weight at least \(t+c>1/2+2t\). The resulting cost is at most \(9/8\). These comparisons prove the all-rank \(7/6\) upper bound. On independent Gauss \(w(d_i)=2/3\), \(z_1\) adds the value \(1/2\), and \(S/2\) has residual square \(T(U^3-1)\), \(T=\overline{d_1^3/4}, U=\overline{d_2/d_1}\). Its simple zero at \(T=0\) forces degree two. \(D_1+(B_1/B_2)D_2\) kills \(S\) and gains at least \(5/6\) on \(d_1,d_2,z_1\); \(D_2\) gains \(1/3\) or better on the four generators. Orthogonality gives the matching divisorial lower bound. [Parallel square computation](astra_w17_dimd_subadditivity_and_rlog_model.md#L48-L64)

### Raw Jacobian for the \(E_0\) square

For \(E_0\) the pinned square gives \(\delta_2=1/3\). Use a flex \((r,h)\) with tangent \(\lambda\) and \(s=3/4\). Its equations give \(\lambda^2=3r,\ v(r)=1/2,\ v(h)=5/4,\ v(\lambda)=1/4,\ v(r^2+2)=5/2\). Indeed \(r^2=2(1\pm2/\sqrt3)\) and \(v(1\pm1/\sqrt3)=1/2\) by the quadratic of \(\sqrt3-1\). Write \(R=x_2-x_1,\ S=y_2-y_1,\ k=S/R,\ z=S-y_1R/2,\ B_i=3x_i^2-2\). Direct differentiation gives
\[
 J(R,z)=2(y_2B_1-y_1B_2)+R y_2 B_1 .
\]
The sign uses the ordered rows \(D_1,D_2\). The corrected slope below uses this identity on the whole interval \(0<\tau_2<1/4\). [Square divisor and differential gains](astra_w17_dimd_subadditivity_and_rlog_model.md#L68-L95)

## A9 and A10. All ranks on a regular semistable curve

Let \(R\) be a DVR with fraction field \(K\), uniformizer \(\pi\), and \(\mathcal C\) a regular proper semistable curve with smooth generic fibre. Let \(S\) consist of disjoint marked sections in the smooth locus (possibly empty). Inside \(H^0(C,\omega_C(S_K)^{\otimes m})\) the fixed-field all-valuation logarithmic lattice equals
\[
 H^0(\mathcal C,\omega_{\mathcal C/R}(S)^{\otimes m}).
\]
It is cut out there by the generic DVRs of the finitely many special components. This also holds after restriction to any prescribed smaller generic pole window. No assumption of algebraically closed or perfect residue field is needed. Write \(\Lambda_W=\sum_{f\in K(C)^\times}W\,d\log f\). In a field line membership in \(\Lambda_W^m\) is exactly the existential log test: from any finite sum of products choose a factor of least valuation among the contributing products' logarithmic factors. Its \(m\)-th power spans the given element integrally. Conversely one witness gives membership. For the literal Laurent-field presentation use a local expansion with nonzero pullback of a rational differential frame (for example, the uniformizer at a smooth rational mark). The common frame coefficient cancels on both sides of the valuation comparison. The subfield generated by the affine algebra is the embedded function field. Restriction of valuation rings gives one direction and the valuation-extension theorem gives the other. The intrinsic differential-line statement applies also to curves for which such a marked presentation has not been chosen. [Literal dictionary checked by the audit](opus_audit_w17_6p1.md#L201-L209)

At the generic point of a reduced special component the local ring \(A\) is a DVR with uniformizer \(\pi\), the morphism is smooth there, and a local frame of the dualizing sheaf has a dual derivation \(D\) preserving \(A\). For \(f=\pi^i u\) with \(u\) a unit, \(Df/f=Du/u\in A\). Ordinary relative differentials generate the frame and \(df=f\,d\log f\) for each nonzero regular function. Thus the logarithmic and dualizing lattices agree there. Nonnegative component orders of a generic log section imply extension to \(\mathcal C\): the generic hypothesis supplies nonnegative orders in the indicated *twisted line* at every horizontal prime; the component tests give them at all vertical primes. A noetherian normal local domain is the intersection of its height-one DVRs. Apply this after trivializing the line bundle.

Conversely let \(W\) be any valuation ring of the function field restricting to \(R\). Properness gives its centre and \(W\) dominates the corresponding local ring \(A\). At an unmarked smooth centre choose a regular function \(t\) whose \(dt\) generates the relative differential line at the centre: differentials of regular functions generate it, and one generates by reduction modulo the maximal ideal. Thus \(dt=t\,d\log t\) is in \(\Lambda_W\). At a smooth marked centre use a local equation \(t\) of the section. The section in a smooth relative curve is a relative parameter, so \(dt/t\) generates the twisted line. At split normal crossings with actual local branch equations \(u,v\) and \(uv=\pi\), the dualizing generator is \(du/u=-dv/v\). This identity follows from the hypersurface residue \(du/F_v\) for \(F=uv-\pi\); a unit factor in the product can be absorbed into \(v\).

For a self-node or nonsplit node the branch equations may exist only étale locally. Here is the descent in the *original field*. At a node \(A\) is a regular local ring of dimension two. Choose an original local dualizing frame \(\eta\). The canonical homomorphism \(\Omega_{\mathcal C/R}\to\omega_{\mathcal C/R}\) defines \(df=(Df)\eta\) with \(D(A)\subset A\). After faithfully flat strict henselization at a geometric node there are split semistable parameters, étale locally of the form \(uv=\pi\) up to a unit: in the nodal smoothing equation the thickness is one by total regularity. Equivalently one can use the split completed strict henselian chart, which is faithfully flat. Relative duality and the map from differentials commute with the étale chart. There \(D\) is a unit times \(u\partial_u-v\partial_v\). In particular it preserves the maximal ideal and induces an invertible map on its cotangent space. The residue extension at the geometric node is separable (the geometric singular locus of a nodal fibre is finite étale on its reduced support), \(D\) kills the residue field, and the maximal ideal extends to the maximal ideal in this local étale extension. Thus descent gives \(D(\mathfrak m)\subseteq\mathfrak m\) and an invertible residue-linear map on \(\mathfrak m/\mathfrak m^2\). This argument also follows by checking the two assertions on any original regular parameters after the faithfully flat base change. In characteristic two the two signs give the same *unit* eigenvalue.

For original parameters \(x_0,y_0\), Nakayama now gives \((Dx_0,Dy_0)=(x_0,y_0)\) in \(A\). For any ordered value group the minima of the two pairs agree. Choose the parameter attaining the minimum derivative value. Its own value is at least that minimum, so \(Df/f\) has value at most zero. Hence \(\eta\in W\,d\log f\), and every integral multiple of \(\eta^m\) passes at \(W\). In particular this treats refinements of a component valuation along a point or branch, without choosing a branch in \(K(C)\), a real radius, or a rank-one specialization. The same upper proof applies to each local-generator tensor power. This proves both implications.

The generic pole hypothesis is essential. On \(\mathbf P^1_R\), \(dx/x^2\) passes the unique vertical DVR. Compose the \(x\)-adic order with the valuation of \(K\) on its residue, ordered lexicographically. Then \(w(x)=(1,0)\), \(w(\pi)=(0,1)\), and the first coordinate of the coefficient of any \(d\log f\) relative to \(dx\) is at least \(-1\). The form with coefficient \(x^{-2}\) fails. Rank-one compactness alone does not prove the general all-rank assertion for arbitrary models.

## A8 and A5. The 277 curve in every degree and its integral closure

Put \(h=x^3+x^2+x+1,\ F=y^2+hy+x^2+x,\ \omega=dx/F_y\). Glue the finite monic double-cover charts over \(\mathbf P^1_R\), \(u=1/x,\ v=u^3y\), with second equation \(v^2+(1+u+u^2+u^3)v+u^4+u^5=0\). They are flat and proper over \(R=\mathbf Z_p\). The two infinity sections \(P_0,P_-\) have \(v=0,-1\) there and vertical partial a unit. In characteristic two a possible affine singularity needs \(x=1,y=0\); \(F_x=1\) there. Dividing by \(h^2\) gives an Artin–Schreier equation with right side \(x/(x+1)^5\), with an odd pole over the algebraic closure. Thus the fibre is geometrically integral.

At \(p=277\), \(h^2-4(x^2+x)\) has discriminant \(2^{12}277\) and gcd with its derivative \(x-22\) modulo 277. The other four geometric roots are simple, so the fibre is geometrically integral. The unique singular point is \((22,101)\); its tangent form is \(120X^2+112XY+Y^2\). The discriminant \(153\) satisfies \(153^{138}=-1\bmod277\) and the Hessian determinant is nonzero. Since \(F(22,101)=277\cdot4106\) with \(4106\) a unit, the total hypersurface is regular there and the ordinary node has thickness one. More explicitly its local maximal ideal is generated by \(X=x-22,Y=y-101\); \(\pi\in(X,Y)^2\) by Taylor expansion. After the unramified quadratic splitting extension the ordinary double point has completed parameters \(u_0v_0=\pi\) up to a unit. Downstairs \(DX=F_y,DY=-F_x\) have invertible linear part in \(X,Y\), giving the ideal equality of the preceding theorem directly.

On the affine chart the hypersurface dualizing line is generated by \(\omega\), even at the node. At infinity \(\omega=-u\,du/(2v+1+u+u^2+u^3)\) vanishes once on each section. A generic pluriform satisfying the component tests has integral affine coefficient in \(R[x]\oplus R[x]y\), by the theorem and monic division. Conversely for an integral affine coefficient only the two horizontal pole orders remain. Equivalently the two standard basis types stay independent in the generic point of the integral reduction. The involution sends \(y\) to \(-h-y\), which has a different leading term at either infinity, and \(2y+h\) has order \(-3\) there with leading coefficient a unit.

For the canonical window let the coefficient be \(a(x)+b(x)y\). Subtract its involute. At either infinity the difference \(b(x)(2y+h)\) has pole at most \(m\), hence \(\deg b\le m-3\). It follows that \(\deg a\le m\). The converse is immediate at both infinities. Thus, for **all \(m\ge1\)** and both primes, the \(R\)-basis consists of
\[
 x^i\omega^m\ (0\le i\le m),\qquad x^jy\omega^m\ (0\le j\le m-3).
\]

For the marked section \(P_-\), the coefficient budgets are \(m\) at \(P_0\) and \(2m\) at \(P_-\). The involution argument now gives \(\deg b\le2m-3\). At \(P_0\) the formal expansion \(y_0=u\,s(u)=\sum_{r\ge1}c_ru^r\) is uniquely integral in every order, by
\[
 u^4s^2+(1+u+u^2+u^3)s+1+u=0,\qquad s(0)=-1 .
\]
The coefficient of the newest unknown is always 1. Define
\[
 H_{m,j}=x^jy-\sum_{r=1}^{j-m-1}c_r x^{j-r}.
\]
This deletes exactly the excessive principal part at \(P_0\); the correction has degree at most \(j-1\), so it respects the other budget. Subtracting the linear combination of these \(H_{m,j}\) specified by \(b\) leaves an integral polynomial of degree at most \(m\). Uniqueness follows from the affine free basis. The pointed basis is \(x^i\omega^m\) for \(0\le i\le m\) and \(H_{m,j}\omega^m\) for \(0\le j\le2m-3\), with empty index sets omitted. The involution gives the basis for \(P_0\) (the sign on \(\omega^m\) is a unit). The same proof works at all remaining primes, where the sextic discriminant is a unit. This is an all-degree argument by principal parts; the first correction \(H_{5,7}=x^7y+x^6\) is a check.

For A5 set \(f=xy,\ g=x^2y+x=x(f+1)\) and \(U=\mathcal C\setminus P_-\), deleting the full section. At \(P_0\), \(f=s(u)\) and \(g=(s(u)+1)/u\) are integral. At \(P_-\), \(u^4 f=v\) is a unit. Hence \(f\) defines a morphism to \(\mathbf P^1_R\), with inverse image of the affine line exactly \(U\). Its restrictions to both geometrically integral fibres are nonconstant, with a pole of order four, so it has finite geometric fibres. Proper and quasi-finite implies finite. Thus \(U\) is normal affine, finite over \(R[f]\). Its coordinate ring \(B\) contains \(g\) and is integral also over \(R[f,g]\); \(x=g/(f+1)\) and \(y=f(f+1)/g\) give their common fraction field. Every element of that field integral over \(R[f,g]\) is integral over \(B\), hence lies in the integrally closed ring \(B\). This proves the claimed normalization over each of the two DVRs.

## A1, A2, A4 and A7

**Uniqueness.** We use the Berkovich curve over \(\mathbf Q_2\) and the fixed-field rational tests of the audit. Rigid points have rate \(-\infty\) by a function with a simple local zero in characteristic zero. On a maximizing rank-one point with cost \(\alpha\), if a valuation-ring unit \(z_0\) has \(w(Dz_0)=\alpha\), its residue must be transcendental over \(\mathbf F_2\). Otherwise lift its separable minimal polynomial to a monic \(P\in\mathbf Z_2[T]\). Then \(w(P(z_0))>0\), \(P'(z_0)\) is a unit, and the logarithmic gain of \(P(z_0)\) is strictly less than \(\alpha\). The case \(P(z_0)=0\) is impossible because \(Dz_0\ne0\). This excludes all algebraic residue directions, including ones of nontrivial residue degree.

For \(E_1\) take \(d=x+1,\ z=y-d,\ H=3d^2-8d+2\). The scalar cover forces \((w(d),w(z),w(H))=(1/2,5/4,17/8)\) at any maximum: away from the last two cells the bounds are strictly smaller, and in those cells they are \(c-5/4,3-c\), \(c=w(H)\). Both \(z,H\) have rate \(7/8\) there. The unit \(z_0=8z/H^2\) has derivative of that value by the even exponent. For \(t=\overline{H^8/2^{17}},X=\overline{256d/H^4}\), the two initial equations give \(tX^2=1,\ \bar z_0^2=X\). Transcendence forces \(t\) transcendental. This is exactly the Gauss valuation of weight \(17/8\) on \(H\), by grouping tied powers modulo eight. The two initial quadratic extensions then exhaust the field degree four. The prolongation is unique and has residue transcendence degree one, hence is type 2 over \(\mathbf Q_2\). [Initial equations and scalar faces](astra_w17_polewindow_graded_lattice.md#L122-L151)

The entire III-l1 row obeys the same argument. In the normalized coordinates of the classification, write \((l,n,m_0,p,q)\) for the coefficients, \(z\) for the ordinate, \(H=d^2+(2nd+p)/3\). The coefficient orders are \(1,\ge6,\ge2,1,\ge3\). Put \(a=w(d),b=w(z)\). For \(a<1/2\), \(d^3\) uniquely leads the cubic right side and \(w(ld+m_0)>3a/2\), so \(b=3a/2\) and \(Dz\) has rate \(a/2\). For \(a>1/2\) the whole cubic has weight \(>3/2\) and \(w(ld+m_0)>3/2\); hence \(b>3/4\) and \(p\) leads \(Dz\) with rate \(1-b\). Both exclude a maximizer. At \(a=1/2\) put \(c=w(H)\ge1\). In its cubic expansion \((d+n/3)H+Kd+J\) the latter two term weights are \(5/2,\ge3\). For \(c<2\) this gives \(w(z)=1/4+c/2\); at \(c=2\), \(w(z)\ge5/4\); for \(c>2\), \(w(z)=5/4\). At a maximum \(Dz=3H-lz\) forces \(c\ge w(z)+7/8\), hence \(c\ge17/8\). Here \(w(Dd)=3/2\) and \(w(DH)=3\), forcing equality. The same normalized units as above have \(tX^2=1\) and \(\bar z_0^2=X\) since the leading coefficient of \(Kd\) is \(4\) times an odd unit. This proves uniqueness throughout the actual \((\mathrm{III},6)\) coefficient class.

The response's odd-parameter family \(y^2=x^3+2Ax+2B\) has type **II**, \(\nu=6\). Put \(z=y-x,\ H=x^2-2x+2B\). Then
\[
 z^2+2xz=(x+1)H+2(A-B+1)x,\quad Dz=3H+4x+2(A-3B)-2z,\quad DH=4(x-1)y .
\]
Here \(A-B+1\) is odd and \(2(A-3B)\) is divisible by four. Outside \(w(x)=1/2\), \(y\) has gain strictly below \(7/8\): for \(w(x)<1/3\) the cubic dominates and its rate is \(w(x)/2\); at \(1/3\) use \(w(y)\ge1/2\); between \(1/3\) and \(1/2\) the rate is \(2w(x)-1/2\), and above \(1/2\) it is \(1/2\). At \(w(x)=1/2,\ w(y)=1/2\), \(w(DH)=5/2\), so \(c=w(H)\le13/8\) at a maximum. For \(1\le c<3/2\), \(w(z)=c/2\); at \(c=3/2\), \(w(z)\ge3/4\); above it \(w(z)=3/4\). In these ranges \(w(Dz)=c\) up to \(13/8\), forcing \(c=13/8\). With \(t=\overline{H^8/2^{13}}, X=\overline{64x/H^4}, z_0=512z/H^6\), the equations give \(tX^2=1,\ t\bar z_0^2=X\). The unit \(z_0\) attains rate \(7/8\) by its even exponent on \(H\). Thus \(t\) is transcendental, the first quadratic has an odd pole at zero and the next has right side \(X/t=X^3\) of odd order. Their degrees exhaust four, the lower gain bound follows on the orthogonal basis \(1,x,z,xz\), and the unique maximizing type-2 point follows. All arguments are over \(\mathbf Q_2\).

**The III-star face.** On \(y^2+2xy=x^3+8x\) put \(H=x^2+8,\ Y=y+x\). At \(w(x)=3/2\), \(Y^2=x^2+xH\) gives \(w(Y)=3/2\). Thus \(Dx=2Y\) gives cost exactly 1 throughout. The following witnesses also prove the supporting inequalities on this whole face, including its boundaries. Set \(t=\overline{x^2/8},\ c=w(H)\). Use \(y(y+2x)=xH,\ Dy=3H-16-2y\).

| Region | \(w(y)\) | Witness and upper rate |
|---|---|---|
| \(t\ne1,\ c=3\) | \(9/4\) | \(y,\ 3/4\) |
| \(t=1,\ 3<c<7/2\) | \((3/2+c)/2\) | \(y,\ c-w(y)\) |
| \(c=7/2\) | \(5/2\) | \(x,\ 1\) |
| \(c>7/2\) | the two conjugate weights are \(5/2,c-1\) | \(x,\ 1\) |

Indeed below \(7/2\) the \(3H\) term leads \(Dy\). At equality the ordinate and its conjugate must both have value \(5/2\). Above equality their difference in absolute ordinate coordinates has value \(5/2\) (equivalently the two factors \(y,y+2x\) differ by \(2x\)). Substitution gives \(R\le1,\ 2R-w(x)\le1/2,\ 3R-w(y)\le1/2,\ 4R-w(H)\le1/2\) for the displayed upper rates \(R\). The classified III-star lattice uses weights \((3/2,5/2,7/2)\); changing the monic key from \(x^2+8/3\) to \(H\) changes it by a constant of higher weight. [Remaining faces and all-degree basis theorem](astra_w17_complete_dyadic_p2_classification.md#L133-L198)

**Bolza degree eight.** For \(y^2=x^5-x\), \(z=x-1,\ U=y-2,\ V=z^4+2z^2-4z+4\), take \(w(V)=21/8\) Gauss and \(T=\overline{V^8/2^{21}}\). Monic balance forces \(w(z)=1/2\) and \(w(U)=5/4\), the latter from
\[
 U^2+4U=(z+5)V+8z^3+4z^2+20z-24 .
\]
Here \(20z\) leads with value \(5/2\). Put \(A=\overline{z^2/2},X=\overline{2^{10}z/V^4},Z=\overline{16U/V^2}\). The equations yield
\[
 A^2+A+1=0,\qquad X^2=A/T,\qquad Z^2=X.
\]
The verifier constructs the four-element constant field, checks the simple pole of \(A/T\), the rational-field substitution \(T=A/X^2\), the simple zero of \(X\), and performs elimination and an eight-dimensional basis-rank check over \(\mathbf F_2(T)\). Thus the separable, inseparable, inseparable degrees are \(2,2,2\). In particular the degree-eight assertion concerns the residue extension over the weighted Gauss field of \(V\). The field degree upstairs is at most \(4\cdot2\); the residue calculation exhausts it and proves orthogonality.

## Sharp product certificates

Here is a quantitative version of the quaternion divisor, together with the upper certificates needed for the named curves. Work in completed-square coordinates \(y^2=x^3+Ax^2+Bx+C\) with invariant derivation \(Dx=2y\). In a good flex frame \(x=r+u^2X,\ y=h+\lambda(x-r)+u^3Y\), take \(u^3=2h,\ \lambda^2=3r+A,\ 2h\lambda=3r^2+2Ar+B\). This yields \(Y^2+e_1XY+Y=X^3,\ e_1=2\lambda/u\). Write \(a_i=s-\tau_i,\ a=a_2\), with \(\tau_1\le\tau_2\le\cdots\). On the all-infinity cell \(w(x_i-r)=2a_i,\ w(y_i-h-\lambda(x_i-r))=3a_i\). On sorting and removing equal leading parameters in the first tie, \(R=x_2-x_1\) has value \(2a\) and the raw secant \(k=(y_2-y_1)/R\) satisfies \(w(k-\lambda)\ge a\). The additional secant residuals cost at most \(a_i\) in their own directions.

**Equal-depth lower certificate.** Put \(a=s-t\) on the independent-direction divisor, with \(a\) initially of odd denominator in the original units. Adjoin the necessary tame constants so that \(a\) is in the ground group. On the raw secant line, translate the abscissa to the centroid of its three intersections to obtain a depressed monic cubic with coefficients \(U,V\) of degrees four and six in Weierstrass weights. In good coordinates these are \(u^4 U',u^6 V'\); this holds because the centroid and each root change by the very same affine transformation. Similarly the residual ordinates \(Z_i\) for \(i>2\) scale by \(u^3\). For \(t>0\), the cusp-leading terms in the good frame have weights \(-4t,-6t,-3t\) and leading functions \(K_0^4,B_0^2,T_i^3-K_0T_i^2-B_0\) up to nonzero constants. Thus the raw functions have values \(4a,6a,3a\), which are ground values.

Suppose a raw function \(g\) of the first two points has constant value generating the good constant group with the tame ground group (an odd numerator in eighths suffices after removing the tame factor). Then the old and good fields on the divisor have the same group. The purely inseparable residual degree eight and the separating residue basis from the quaternion proof apply now at this particular \(t\): scaling the raw functions to units produces exactly the stated leading functions up to constants, and the wild substitutions still act trivially on the scaled formal-parameter initials. Powers of \(g\) and ground constants give a uniformizer. Thus all log top wedges are bounded by those on the list \(g,U,V,Z_3,\ldots,Z_d\). Every nonzero one uses all \(Z_i\), since the other three functions use just the first two points.

If \(3t<\min(1,v(e_1))\), the good-frame partial logarithmic gains of \(U',V'\) on each anchor are at least \(2t\), and their pair costs exactly \(4t\). Here are precise error estimates. The good line has slope \(k'\) and intercept \(b'\), of pole weights 1 and 3 in units of \(t\). The centroid is \(((k')^2+e_1k')/3\). Expanding the monic line cubic shows that the differentials of its depressed coefficients agree with \(dk'\) and \(d(b'+(k')^3)\), up to sums with coefficient valuation at least \(\min(1,v(e_1))\) of differentiated monomials of pole weights at most 4 and 6. This follows by reduction modulo \((2,e_1)\) and the coefficient denominator 3. The partials of \(k',b'\) have pole weights 2 and at most 4 by the line identities. The errors therefore have value at least \(\min(1,v(e_1))-5t,\ \min(1,v(e_1))-7t\), strictly above \(-2t,-4t\). The leading determinant of the displayed differentials is the Vandermonde of weight \(-6t\). If the raw partial gains of \(g\) are at least \(s+2t\), every pair costs at least \(2s+4t\) in the original frames. Each \(Z_i\) contributes exactly \(a\) in its own direction. This proves a divisorial cost \(ds+(6-d)t\). These lower bounds extend to any rational endpoint \(t_0\) reached from below: for each *fixed* rational tuple its cost is continuous along the independent-direction Gauss valuations. In the good field the monic pole basis gives the minimum of finitely many affine functions in \(t\) on each polynomial, with independent initial directions at ties. Apply this to numerator and denominator of each nonzero determinant; the zero determinant costs infinity throughout. Use the same formal Gauss parameters over an algebraic closure of the constants for these comparisons. At a rational endpoint a finite constant extension realizes its depth and its independent direction residues, so its restriction to the original field is again divisorial. Taking the inequalities for each original tuple before passing to the infimum gives a lower bound at that endpoint divisor itself.

**Two elementary upper tests.** Use raw \(R,k\). For a constant \(\ell\), set \(B_i=D_i(y_i-\ell x_i)\). Up to sign the Jacobian of \(R,k\) is \(2[y_1(B_2-B_1)-(y_2-y_1)B_1]/R\). In the following applications \(p=w(R)=2a\) and the first summand in brackets has value \(w(y_1)+2p\), strictly smaller than the second. With a corrected slope \(g=k-\phi(P_1)\), a correction to the Jacobian has value \(w(2y_2 D_1\phi)\). A rational point \(Q\) of depth \(T>0\) also supplies a fixed anchor. Whenever \(\tau_2\ge T\), use the secant through \(P_1,Q\) and its residual on \(P_2\). This costs at most \(a_2\) in the second direction. At a tie with \(Q\) first translate each cancelling point by \(Q\), then sort: the depth increases, and no new cancellation at depth \(T\) is introduced. Otherwise the good secant bound is the larger of the two depths with a minus sign. The scalar first-factor bound completes the pair. Translation and these point additions preserve the top form up to sign.

**\(E_*\).** The flex satisfies \(v(r)=v(h)=1/2,\ v(\lambda)=1/4,\ v(h-r)=7/8\). For example \(r\) satisfies \(r^4+4r^2+8r-4/3=0\), and \(v(r^2+2)=7/4\) follows from \((r^2+2)^2=16/3-8r\). In \(h^2-r^2=4+(r-1)(r^2+2)\) the weight is \(7/4\). When \(a>1/4\) both \(x_i,y_i\) have value \(1/2\) and \(w(k)=1/4\). With \(\ell=0\), \(w(B_2-B_1)=2p\), and \(w(B_1)\ge\min(7/4,\,3/2+2a_1,\,4a_1)>1/4+p\). Consequently \(R,k\) cost \(3/2-1/4=5/4\). When \(a\le1/4\), \(y_2-y_1\) has value at least \(3a\), and \(D_2 y_2=2h\lambda+6r(x_2-r)+3(x_2-r)^2\) has value \(4a\) by strict dominance. Appending this difference to the first scalar costs at most \(7/8+1/4\). For the lower certificate take \(g=y_1-x_1\). At \(0<t<1/16\) it retains value \(7/8\), since \(2a>7/8\). Its derivative has value \(3/2\): its flex value is \(2h(\lambda-1)\), and all varying terms have higher value. Thus its good logarithmic gain is \(1/8\ge2t\). The lower certificate at \(t=1/16\) matches the square and the universal upper ramp in every dimension.

**\(E_3\).** Here \(v(r-1)=3/4\) by the translated flex quartic \(3d^4+12d^3+24d+24\), \(v(h)=1/2,\ v(\lambda-1)=3/8\) by \(\lambda^2-1=2+3(r-1)\). For \(t=\tau_2<1/8\), use \(g=k-1\) and \(\ell=1\). Both \(w(x_i-1)=3/4\) and \(w(y_i)=1/2\). In the \(d,z\) notation of the square calculation, \(w(B_1)\ge3/2\) and \(w(B_2-B_1)=2p\), since \(B_2-B_1=(6d_1+4)R+3R^2-2(k-1)R\) and \(p<1\). Thus \(R,g\) cost \(3/2-3/8=9/8\), giving retained excess \(1/8\). At \(t\ge1/8\) use the exact square excess \(1/6\). Maximizing \(\min(4t,1/8)-(d-2)t\) below the cut, and \(1/6-(d-2)t\) above it, gives \(\delta_d\le(6-d)/32\) for \(3\le d\le5\). On independent equal directions each raw partial of \(k\) has value \(2a\): it is a difference of two of the three distinct leading abscissas, by the line-intersection derivative formula. Hence \(g\) of value \(3/8\) gains \(2a-3/8\ge s+2t\) through \(t=1/32\). The lower certificate proves equality.

**\(E_2\).** Take \(Q=(2,4)\). Here \(v(r)=1,\ v(h)=2,\ v(\lambda)=1/2\). The flex equation gives \(r^2=-4(1\pm2/\sqrt3)\), hence \(v(r^2-4)=7/2\) and \(v(r-2)=7/4\). The depth of \(Q\) is \(T=1/8\). At \(t<T\), put \(k_Q=(y_1-4)/(x_1-2)\) and \(g=k-k_Q\). The good secant through \(Q\) and \(P_1\) has value exactly \(-T\) since \(Q\) is strictly deeper. Thus \(w(g)=s-T=7/8\). Both \(w(x_i)=1,w(y_i)=2,w(k)=1/2\). With \(\ell=0\) we have \(w(B_1)\ge7/2,\ w(B_2-B_1)=2p\); the latter follows from \(v(6x_1)=2>p\). The raw \(D_1 k_Q\) is up to sign \(x_1-x(P_1+Q)\), of value strictly greater than \(2a_1\) since the leading good formal parameter of \(P_1\) is unchanged by the deeper \(Q\). Thus the Jacobian correction is higher and \(R,g\) cost \(3-7/8=17/8\). At \(t\ge T\) use the fixed anchor, giving square cost at most \(5/4+1-1/8=17/8\). On the independent divisor the partials of \(g\) have value \(2a\) and its good logarithmic gain is \(1/8-2t\ge2t\) up to \(1/32\). This supplies the sharp square and the entire ramp with \(\delta_2=1/8\).

**\(E_{8,1}\).** Take \(Q=(0,0)\). The flex quartic \(3r^4-28r^3-48r^2-64=0\) forces \(v(r)=v(h)=3/2\), \(v(\lambda-1)=3/4\) by \(\lambda^2-1=3r-8\). The depth of \(Q\) is \(T=1/12\). On \(t<T\), both \(w(x_i)=w(y_i)=3/2\), \(w(k-1)=3/4\). With \(\ell=1\) the exact difference is \(B_2-B_1=(6x_1-14-2k)R+3R^2\) with first coefficient of value \(7/4>p\). Expansion at the flex gives \(w(B_1)\ge\min(13/4,7/4+2a_1,4a_1,1+3a_1)>3/2+p\). Indeed its linear coefficient is \(2(\lambda^2-\lambda)\). The pair \(R,k-1\) therefore costs \(5/2-3/4=7/4\). At \(t\ge T\) the fixed anchor gives at most \(1+5/6-1/12=7/4\).

For the primitive function take \(g=y_1/x_1-1\). The good secant at the flex through \(Q\) has value \(-T\) (the flex is the good affine origin), hence \(v(\lambda-h/r)=s-T=3/4\). Also \(\lambda-h/r=(r^2+8)/(2h)\), so \(v(r^2+8)=13/4\). It follows that \(v(r-8/r)=7/4\), \(v((h/r)^2-1)=7/4\), and \(v(h/r-1)=7/8\). At \(a>13/16\), the deviation of \(y_1/x_1\) from \(h/r\) has value at least \(\min(2a-3/4,3a-3/2)>7/8\). The exact derivative \(D_1g=x_1+8/x_1\) has value \(7/4\): the constant in its numerator has value \(13/4\) and \(4a>13/4\). Thus the good gain is \(1/24\ge2t\) through \(t=1/48\). Since \(v(e_1)=1/6>3/48\), the lower certificate applies. The whole ramp follows with \(\delta_2=1/12\).

**Sharpening \(E_0\).** In the earlier notation use the better corrected slope \(g=k-y_1/2-x_1\). At the flex put \(T_f=(r^2+2)/(4r)\); the quartic gives \(T_f^2=(r^2-2)/4,\ T_f^4=1/3,\ v(T_f-1)=1/4\). For \(K_f=\lambda-h/2\),
\[
 K_f^2-r^2=2r+(T_f-1)r^2-\lambda h .
\]
The middle term uniquely leads with value \(5/4\), hence \(v(K_f-r)=5/8\). On \(t=\tau_2<1/4\), \(a>1/2\), both \(w(x_i)=1/2,w(y_i)=5/4,w(k)=1/4\). Expansion of \(g\) about the flex gives
\[
 w(g)\ge\min(5/8,a,2a_1-3/4,3a_1-1)\ge\min(5/8,2a-3/4).
\]
Here \(D(y_i)=B_i=3x_i^2-2,\ w(B_1)\ge\min(5/2,3/2+2a_1,4a_1)>1+p\) and \(w(B_2-B_1)=2p\). In the displayed Jacobian for \(R,z\) of the earlier calculation the first term after grouping is still uniquely leading, of value \(9/4+2p\). Passing from \(z\) to \(g=z/R-x_1\) divides this Jacobian by \(R\) and adds a term of value \(9/2\), strictly above \(9/4+p\). Consequently \(R,g\) cost at most \(9/4-\min(5/8,2a-3/4)\). The retained excess is at most
\[
 \min(4t,\ 1/3,\ \max(1/8,2t)).
\]
For \(t\ge1/4\) its value \(1/3\) is the global square bound. Subtract \((d-2)t\); the possible peaks occur at \(1/32,1/16,1/6\) or zero. This gives \(\delta_3\le1/6,\ \delta_4\le1/16,\ \delta_5\le1/32\). On independent equal directions with \(0<t<1/32\), \(g\) has the pure flex value \(5/8\). Its raw partials have value \(2a\); in the first partial \(D(y_1/2+x_1)\) has value at least \(3/2>2a\). Thus its raw logarithmic gain is \(2a-5/8\ge s+2t\), certifying the matching fourfold and fivefold.

For the remaining threefold prolong the published \(11/6\) square divisor. Its two determinant-one rows have gains \(13/12,3/4\), \(w(R_2)=7/6,\ w(y_i)=5/4,\ w(k)=1/4,\ w(B_i)\ge7/3\). Adjoin independent Gauss \(R_3=x_3-x_1\) of weight \(p=7/6\). For \(Z_3=y_3-y_1-kR_3\) its quadratic has linear coefficient \(2(y_1+kR_3)\) of value \(9/4\) and right hand side \(R_3(R_3-R_2)(R_3-b)\) with \(b=(B_1-2ky_1)/R_2\) of weight at least \(p\). Hence \(w(Z_3)=3p/2=7/4\); the monic cubic in the independent initial has odd pole at infinity and gives an orthogonal quadratic basis. The own derivative of \(Z_3\) has value \(2p\) by the leading quadratic in \(R_3\); the other two derivatives have value at least \(2p\) since \(w(D_i k)\ge p\). Subtract an integral multiple of \(D_3\) from each old row to kill \(Z_3\). Both still gain at least \(13/12\) on \(R_3\), since \(w(2y_i)=9/4\) for all three points. The new row gains at least \(p/2\) on all generators. Orthogonality therefore proves the lower \(11/6+7/12=29/12\). [Square divisor and its two rows](astra_w17_dimd_subadditivity_and_rlog_model.md#L88-L95)

### Seven fixed-anchor representatives

Write \(Y\) for the completed-square raw ordinate in this section, and \(f(x)=x^3+Ax^2+Bx+C\). Take a rational \(Q=(0,\sqrt C)\), either sign when \(C\ne0\), and \(a_Q=v(r)/2,\ T=s-a_Q>0\). The value of the good abscissa of \(Q\) is \(-2T\), so \(T\) is its formal depth. The following three inequalities are sufficient:
\[
 v(h)=3s-1,\qquad v(\lambda)+2a_Q\ge v(h),\qquad 3a_Q\ge v(h).
\]
For \(0<t=\tau_2<T\), the two completed ordinates have the identical initial \(h\). Let \(x_3\) be the abscissa of the *third intersection of their line* in this paragraph. Formal addition gives \(w(x_i-x_3)\ge p=2a\) for each anchor, and \(w(R)=p\) by removal of equal leading parameters. Differentiation of the line intersection gives the exact identities
\[
 D_1 k=x_1-x_3,\quad D_2 k=x_2-x_3,\quad
 J(R,k)=-2\{Y_1(x_2-x_3)+Y_2(x_1-x_3)\}.
\]
The bracket is \(Y_1R+(Y_1+Y_2)(x_1-x_3)\); the second term is higher in residue characteristic two. Thus \(w(J(R,k))=3s+p\). Put \(k_Q=(Y_1-Y_Q)/x_1\). The good slope through \(Q,P_1\) has value \(-T\), since \(Q\) is strictly deeper, whereas the good anchor slope has value \(\ge-t\). Consequently \(w(k-k_Q)=a_Q\). The point \(P_1+Q\) has the same leading formal parameter as \(P_1\), so \(D_1 k_Q=x_1-x(P_1+Q)\) has value \(>2a_1\). Its Jacobian correction has value \(>3s+p\). The logarithms of \(R,k-k_Q\) cost \(3s-a_Q=2s+T\).

At \(t\ge T\) the fixed-anchor upper test gives pair excess \(\le\delta_1-t\le T\) whenever \(\delta_1\le2T\). For this test one may replace an anchor with cancelling initial at depth \(T\) by its translate by \(Q\) and reorder the pair. Its new larger depth only improves the bound. Residuals for the remaining factors may still use the original cleaned pair, by the triangular determinant formula. The universal \(4t\) cover then yields \(\delta_d\le(6-d)T/4\) for \(2\le d\le6\).

The table records the matching lower certificate on the independent-direction divisor of depth \(t_0=T/4\). The entries in the last two columns are the value of \(g\) at the flex and a lower bound for its raw partial logarithmic gains at \(t_0\). The gains reach \(s+2t_0\). Each row also satisfies \(3t_0<\min(1,v(2\lambda/u))\).

| Row | \((A,B,C)\) | \(s,T\) | \(v(r),v(h),v(\lambda)\) | \(g\) | \(v(g_f)\) | Gain |
|---|---|---|---|---|---:|---:|
| III-m1 | (0,6,1) | 1/3, 1/12 | 1/2, 0, 1/4 | \(Y-1\) | 7/8 | 3/8 |
| I2-m3 | (2,8,0) | 1, 1/4 | 3/2, 2, 1/2 | \(Y-4\) | 19/8 | 9/8 |
| IIIs-m3 | (0,24,16) | 1, 1/4 | 3/2, 2, 3/4 | \(Y-4\) | 21/8 | 9/8 |
| star-l1, 3 | (3,8,16) | 11/12, 1/24 | 7/4, 7/4, 0 | \(kx-Y-4\) | 21/8 | 15/16 |
| star-deep, 5 | (6,32,64) | 5/4, 1/8 | 9/4, 11/4, 1/2 | \(kx-Y-8\) | 27/8 | 21/16 |
| star-deep, 6 | (6,32,0) | 4/3, 1/12 | 5/2, 3, 1/2 | \(Y-8\) | 25/8 | 11/8 |
| star-deep, 7 | (6,64,256) | 17/12, 1/24 | 11/4, 13/4, 1/2 | \(kx-Y-16\) | 33/8 | 23/16 |

Here is the exact coefficient algorithm certifying the table. Eliminate \(r=(\lambda^2-A)/3,\ 2\lambda h=f'(r)\) in \(h^2=f(r)\); the resulting monic polynomial of \(\lambda\) has degree eight. Wild inertia acts regularly on the eight nonzero three-torsion points (every nonidentity element of \(Q_8\subset\mathrm{SL}_2(\mathbf F_3)\) acts without fixed nonzero vectors). The local slope field therefore has degree eight and is totally ramified; \(r,h\) are recovered from its root. For a coefficient \(c(\lambda)\), \(v(c)=v_2(\operatorname{Res}(M,c))/8\), where \(M\) is monic. Substitute \(x=r+U,\ Y=h+\lambda U+V,\ k=\lambda+W\) after monic reduction in \(Y\). On the equal-depth divisor the weights of \(U,V,W\) are \(2a,3a,a\). Their initials up to constant units are \(T_1^2,T_1^3,K_0\), with \(T_1,K_0\) independent (the other abscissa direction is algebraic over them). The exponents \(2i+3j\) with \(j=0,1\) are distinct for distinct \((i,j)\). Consequently the minimum for \(U^iV^jW^n\) is attained without cancellation, also at ties. For \(g\) the flex term has least value throughout \(0<t<t_0\). Both raw derivatives have value at least the minimum of the expansion weights of \(2Yg_x+f'(x)g_Y\) and \(2a+w(g_k)\), by the line identities. This proves the stated gains and makes the calculation reproducible by rational polynomial operations. Use odd-denominator \(a\) approaching \(s-t_0\) from above, then the endpoint argument. The square and each later power meet the all-rank cover.

### Two representatives with a second maximum on the square

Use \(e=0\) for III-m2, \(f=x^3+6x+4,\ z=Y-2,\ \mu=0\). Use \(e=1/2\) for IIIs-l2, \(f=x^3+4x^2+24x,\ z=Y-2x,\ \mu=2\). Write \(s=e+2/3,\ \alpha_1=e+9/8,\ b_i=a_i-e,\ b=b_2,\ t=2/3-b\). Set \(\phi=z_1/2^{1+2e},\ g=k-\phi\). The flex norm computation gives
\[
 v(r)=2e+1/2,\quad v(h)=3e+1,\quad v(\lambda)=v(\lambda-\mu)=e+1/4,\quad
 v(z_f)=3e+5/4,\quad v(g_f)=e+3/8 .
\]
The equal-depth lower certificate for \(g\) has raw gain \(\ge e+13/16=s+2(7/96)\) at \(t=7/96\). This attains \((6-d)7/96\) excess for \(d=3,4,5\).

**Upper bounds for every rank.** In the weight calculations here subtract \(2e,3e,3e,e\) from the respective weights of \(x,Y,z,k\); a raw derivative adds another \(e\) to the amount subtracted. A normalized pair cost has \(2e\) removed. For \(b>3/8\) both \(Y_i\) retain the leading \(h\), since \(1/4+2b>1\) and \(3b>1\). The preceding identity gives \(w(J(R,k))=3s+2a\). If \(b_1>1/4\), Taylor expansion gives
\[
 w(\lambda-\phi)\ge e+\theta,\qquad \theta=\min(3/8,\,2b_1-3/4).
\]
Indeed the three normalized terms have weights \(3/8,\ 2b_1-3/4,\ 3b_1-1\). Hence \(w(g)\ge e+\min(b,\theta)\). In \(Dz_1=2h(\lambda-\mu)+2\lambda(\lambda-\mu)U_1+3U_1^2-2\mu V_1\), the normalized weights of the first three terms are \(9/4,3/2+2b_1,4b_1\). The last is absent for \(e=0\); for \(e=1/2\) its weight is \(3/2+3b_1\). In particular \(4b_1\) leads for \(1/4<b_1<9/16\). In that interval \(z_1=z_f+(\lambda-\mu)U_1+V_1\) has normalized weight \(\min(5/4,1/4+2b_1)\), or at least that weight at the tie.

* For \(b\le3/8\) append \(Y_2-Y_1\) to the first scalar. Its value after normalization is \(\ge\min(3b,1/4+2b)\). In \(D_2Y_2\) the \(3U_2^2\) term leads, so the normalized cost is \(\le b\) up to \(b=1/4\), then \(\le2b-1/4\). Together with \(9/8\) this gives pair excess \(\le7/24\).
* For \(3/8<b\le1/2,\ b_1\le1/2\) use \(z_1,z_2\), each of normalized cost at most \(3/4\). For \(b_1\ge9/16,\ 3/8<b<5/8\), the normalized derivative weight of \(\phi\) is at least \(5/4>2b\). Hence \(R,g\) has the uncorrected Jacobian value and gives excess \(\le 2-3/8-4/3=7/24\). At \(b\ge5/8\), the universal \(4t\le1/6\) suffices.
* When \(3/8<b\le b_1<9/16,\ b_1>1/2\), use \(z_1\) and \(Y_2-Y_1-\phi R\). Their normalized costs are at most \(4b_1-5/4,\ 2b-\theta\), respectively. The residual ordinate has normalized weight at least \(2b+\theta\); its own derivative \(f'(x_2)-2Y_2\phi\) is led by \(3U_2^2\). Indeed \(2+\theta>4b,\ 1+1/4+\theta+2b>4b,\ 1+1/4+3b>4b\). In this range \(\theta=2b_1-3/4\), so pair excess is at most \(2b_1+2b-11/6\). For \(b\le1/2\) this is at most \(7/24\).
* In the remaining box \(1/2<b\le b_1<9/16\), \(R,g\) gives the additional pair excess \(17/12-2b_1\), since \(4b_1-1>2b\) makes the derivative correction higher. The minimum of the two bounds is at most their average \(11/24-t\), and at most \(1/12+2t\) by \(b_1\ge b\). These two lines meet at \(t=1/8\).

Off the box use \(\min(4t,7/24)\). Subtract \((d-2)t\) from each retained-pair bound and maximize. The ends of the exceptional interval lie in \(5/48\le t\le1/6\). Its square bound peaks at \(1/3\) at \(t=1/8\); for \(d=3,4,5\) its maximum is bounded by the ordinary peak \((6-d)7/96\) at \(t=7/96\). These affine comparisons hold in divisible ordered groups.

**Divisorial square at \(t=1/8\).** Set \(a=e+13/24,\ p=2a,\ H=x_1^2+B/3\). Give \(H\) independent Gauss weight \(4a\). Then the leading square of \(x_1\) is the initial of \(-B/3\), with constant valuation \(4e+1\), odd. The shifted equations are \(z^2+4z=x(x^2+6)\) and \(z^2+4xz=x(x^2+24)\), respectively. Since \(x^2+B=H+2B/3\), its constant term dominates; \(z_1^2\) has leading term a constant times the initial of \(x_1\). Thus \(x_1,z_1\) have weights \(2e+1/2,3e+5/4\). In the graded rational Gauss field the initial of 2 is independent of the initial of \(H\). The first square has odd constant exponent, the next has odd \(x_1\) exponent in the resulting field. Both adjoining steps have orthogonal quadratic bases.

Adjoin independent Gauss \(R\) of weight \(p\). The remaining quadratic in the raw \(g\) is
\[
 g^2+2(Y_1/R+\phi)g
 =R+(3x_1+A-\phi^2)+(f'(x_1)-2Y_1\phi)/R .
\]
For \(e=0\) the middle term is \(2x_1-x_1H/4+z_1\). For \(e=1/2\) it is \(4+2x_1-x_1H/16+x_1z_1/4\). The unique initial is \(-x_1H/2^{2+4e}\) of weight \(2e+2/3\). The numerator of the last term is \(3H-x_1H-4x_1+2z_1\) and \(3H-x_1H/2+x_1z_1\), respectively, both led by \(3H\) of weight \(2p\). The outer terms on the right therefore have weight \(p>2e+2/3\), and the linear coefficient has weight \(>e+1/3\). Thus \(w(g)=e+1/3\); the odd exponent of the independent \(H\) in its leading square gives the last orthogonal quadratic basis. This finite extension of the two-variable Gauss valuation is divisorial.

The relative derivative \(D_2g=x_2-x_3=R-(f'(x_1)-2Y_1\phi)/R+2Y_1g/R\) has weight \(p\). The first two terms have distinct powers of the independent \(R\), and the last is higher. Also \(w(D_1g)\ge p\) by the line identity and \(w(D\phi)>p\). Correct \(D_1\) by an integral multiple of \(D_2\) to kill \(g\); this row operation preserves the determinant. The corrected row gains at least \(e+11/12\) on \(H,x_1,z_1,R\): use \(DH=4x_1Y_1,\ Dx_1=2Y_1,\ w(Dz_1)=4e+13/6\), and \(w(D_i R)=3e+2\). Here \(Y_2=Y_1+kR\) has the initial of \(Y_1\). The second row gains at least \(e+3/4\) on the full basis, with its minimum on \(g\). Gauss expansions, the three orthogonal monic bases and the quotient rule extend the bounds to the full field. Every logarithmic determinant therefore costs at least \(2e+5/3=2s+1/3\). This gives the matching square and proves both profiles.

## Audit verdicts

| Opus item | Verdict | Deciding evidence |
|---|---|---|
| A1 | Proved | A maximizing residue unit of exact derivative rate forces the Gauss parameter on \(E_1\) to be transcendental. Both quadratic residue degrees are exhausted. |
| A2 | Proved, with the family label corrected | The same argument gives uniqueness throughout III-l1. The odd-parameter family in the audited response is II-qL, type II with \(\nu=6\), and has its own unique type-2 maximum. |
| A4 | Proved on the requested face | At \(w(x)=3/2\) the witnesses \(x,y\) give all four support inequalities, including \(t=1\) and both sides of \(w(H)=7/2\). |
| A5 | Proved | The pole-order-four map is finite. The normal affine complement of the marked section and \(R[f,g]\) have the same fraction field. |
| A7 | Proved and executable | The successive degrees over \(\mathbf F_2(T)\) are \(2,2,2\); the last two are purely inseparable. The eight tower monomials have determinant \(T^4\) in the power basis in characteristic two. |
| A8 | Proved for every \(m\ge1\) | The semistable component test and the integral principal-part recurrence give both bases at 2 and 277, for either infinity mark. |
| A9 | Proved inside the generic log-canonical window | Normality supplies extension; the local dualizing generator passes the log test at every rank. The double-pole example refutes the unrestricted statement. |
| A10 | Proved for the semistable application | The node ideal identity in the original function field and the smooth parameter proof work in arbitrary ordered value groups. An implication for arbitrary models from rank-one compactness remains unsupported. |

## Gate C Strength Ledger

| Universal archive anchor | Pillar / benchmark | Logical relation and remaining mathematical step |
|---|---|---|
| ANCHOR-GEOM | OBL-Z1-LATTICE / OBL-GEOM; GEOM-INTERFACE | Unconditional: the fixed-field top-wedge thresholds in the census and the regular semistable finite-component theorem, including the stated generic pole hypothesis. A transfer to global heights or to a mixed period-domain predicate is open. |
| ANCHOR-ABC | OBL-Z3-BRIDGE; ABC-QUAL-FREY | The local lattices are unconditional. Deriving an all-\(\varepsilon\) global radical/height inequality requires a separate global estimate. |
| ANCHOR-AXD | OBL-Z5-AXD; AXD-DYADIC | The local inertia criterion controls stabilization. The modular-degree/congruence bound remains open. |
| ANCHOR-ERH | OBL-Z2-SIZE; ERH-F12-SIZE | No implication established; the zero-free or Weil-positivity estimate remains open. |
| ANCHOR-ARTIN | OBL-Z2-HOLO; ARTIN-A5-PAIR | No implication established; the even icosahedral holomorphy problem remains open. |
| ANCHOR-DED | OBL-Z2-HOLO; DED-A5-RHO4 | No implication established; the indicated zeta-quotient holomorphy problem remains open. |

## List B — High-impact load-bearing proved claims

1. The dyadic maximum is equivalent to quaternion wild inertia. Fourteen bounded coefficient rows attain it throughout, seven bounded rows split, and three bounded rows exclude it. The two unbounded classes have the index-by-index behavior in the census.
2. All five named curves have \(d_0=6\), as do all positive-excess classes. The complete representative profiles include strict interior ramp failures on \(E_0,E_3\), III-m2 and IIIs-l2. Negative-excess indices have \(d_0=6\) exactly when their scalar defect is positive, and \(d_0=1\) otherwise.
3. On a regular semistable proper curve, finitely many component tests cut out the all-rank lattice in the generic log-canonical space. This gives the canonical and both pointed lattices of 277.a.277.1 in every degree, together with the normalization of its affine marked model.
4. The maximizing type-2 points are unique for \(E_1\), III-l1 and the odd-parameter II-qL family. The missing III-star face satisfies the graded bounds. The Bolza residue field has exact degree eight.

## List A — Remaining open questions

1. Determine the early Cartesian slopes of *every member* of each coefficient class. Exact representative profiles and the pointwise maximum criterion do not determine that finer stratification. II-p2 already contains both least dimensions three and six.
2. Determine the precise least dimensions and all early slopes across the central and cyclic-four inertia loci. The uniform bounds proved here are four and five, respectively.
3. Beyond regular semistable models, determine when a finite collection of vertical divisors cuts out the fixed-field lattice at every valuation rank. The generic horizontal pole condition is necessary even on a regular smooth model.
4. Opus A3 and A6 and the separate mathematical, implementation and provenance issues A11–A20 retain their recorded status. The A4 verdict above concerns the requested III-star point cell. [Original audit list](opus_audit_w17_6p1.md#L209-L231)

The [standalone verifier](../checks/astra_w17_d0_dyadic_census_and_6p1_lista_closure_check.py) checks the archive, Tate selectors, resolvents, flex norms, upper-envelope breakpoints, leading derivatives, residue extensions, descent identities and model equations. Its mutation mode is \(\texttt{--selftest}\). The arbitrary-rank and all-degree deductions use the arguments above.
