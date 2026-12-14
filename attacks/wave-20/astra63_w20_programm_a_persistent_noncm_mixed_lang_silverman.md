# Programm A · Heights on mixed products, degenerations and a diffuse family

**Wave 20 · Gate C: 0/6 added.** This is paper mathematics with finite arithmetic checks. The universal [Row 25 statement](../../statements_only/statements_only/LangSilvermanConjecture.lean#L335-L379) remains open. The [v25 ledger](../../STRENGTH_LEDGER.md#L5-L16) at `9688c8c` records **C 1/6 anchors, 3/41 files on paper, D 0/6, 0/41**. This submission changes neither tally. No Lean compilation, kernel certification or edit of a tracked file is claimed.

**Main results for review.** For the original diffuse B5 family the prime ramifying the quadratic *parameter* makes two nonisogenous conjugate fibres agree on reduction. Evaluations of multiples therefore lie on a proper graph in the special fibre. The evaluation determinant has a finite cokernel of length at least $nR/(64a)$ in (45), even after arbitrary geometric gluing. This proves the three clauses in every degree for that family by §§1.15–1.16, subject to the paper proof and its cited inputs. The real square variant needs a separate argument. A large polynomial discriminant alone does not suffice. A different argument, (305)–(308), treats every geometric power of a non-CM $E/F$ with odd multiplicity, scalar ground endomorphisms and integral $j$, as well as the mixed cases stated there. It uses the Galois action before passing to the Hom field. In §1.102 the ramification of an odd character gives a further mixed theorem for every multiplicity. The explicit family (319) has arbitrarily many independently varying integral invariants and allows any CM part and any geometric kernel.

#### How to read this report

| Starting question | Shortest route and scope |
|---|---|
| What does the archive charge? | [§1.1](#literal-interface) reduces the three clauses to (1). The upper comparison uses the original Néron lattice and the **sum** over bad places. Torsion and the absolute gap require no generating set. [§1.7](#intrinsic-descent) pays for descent using a torsion frame. |
| Which mixed products satisfy all three clauses? | [§§1.2–1.4](#mixed-products) give the A4 audit, the CM ray field and the relative $j$ polynomial, (A5) with three transfer options, and exact geometric losses. [§§1.13–1.14](#kodaira-audit) delimit (A5+) and the individual-index route. |
| When can one discard every bound on the kernel? | [§§1.6–1.10](#evaluation-determinant) and [§§1.15–1.17](#good-diagonal) prove (43) using support, integral monodromy or good reduction, type by type. [§§1.62–1.77](#kernel-tests) give additional order, gcd, trace, period and torsion tests. See (23) for an unbounded class and (240) for rational-invariant torsion. [§§1.96–1.102](#orbit-splitting) instead use the Galois action on Hom, including the odd-multiplicity theorem (307), the sharp connected-quotient cost (312), the quadratic sign test (313) and the reflection and rotation tests (315)–(317). In §1.102 the odd character in (235) gives (318) and the mixed integral family (319). |
| What survives for an arbitrary elliptic curve? | [§§1.81–1.85](#spectral-regulator) give the printed regulator inequality for lists of length at least five and the count when the actual sublevel spans rank at least three. [§§1.92–1.95](#toric-estimates) give the decomposition test, $\#E(F)_{\rm tors}\le2^{256}(15^4D)^{12}\sqrt{1+h(j)}$ and (302). The negative height power in (302) matters. |
| Can a small set of places force a gap? | [§§1.78–1.80](#quartic-obstruction) give actual quartic examples where even the bad, infinite and preselected good contributions on **all** multiples, divided by the squared multiplier, have vanishing supremum from above. The missing global height is paid at other good places. [§§1.53–1.54](#relative-different) separate point and parameter ramification. |
| What changes on compact quaternionic surfaces? | [§§1.35–1.38](#theta-regulator) correct the theta and regulator calculations. [§§1.86–1.91](#qm-eight) use eight actual directions and three branch fields. [§§1.55–1.57](#price) verify the free-constant power argument and isolate a sufficient price in (170). |
| Which import reaches the printed number? | [§1.18](#marked-line) isolates (55). [§§1.71–1.72](#rational-tests) use the explicit rational comparator alone for the abc step and give (226) for rational and specified further parameters, with arbitrary kernels. A bare computable bound for a Vojta cut has no such quantitative implication. |
| What needs audit first? | Check (15)–(20), (42)–(48), (57), (172), the exponents in (260), (271), (300)–(304), the descent in (288)–(293), and the local orbit and projection calculations (305)–(308), (314)–(320). See [the receipt map](#receipt-map), [pending gates](#pending-gates) and [proposed corrections](#negative-register). |

**Status convention.** New paper arguments are `unchecked`. An `independent_audit` tag applies only to the indicated prior argument with the stated qualifications. Only audited premises should be imported downstream. The CM input is the internally audited `ee7233d` with the explicit dependency in §1.3. Comparator uses are implications from the exact named statements. In particular the *local RA interface* *(pinned Tier-1 external import)* contains `sorry`. Treat the granted Tier-1 comparator statement as an input under the ledger policy. No proof follows from the stub itself.

**Separate Bucket 2 material.** To keep cross-references stable, §§1.19–1.34, 1.39, 1.41, 1.43–1.52 and 1.58–1.61 carry inline `CONDITIONAL-PREPRINT` labels. Every use of AC, W or VJ paper lemmas beyond a named comparator, and every conclusion depending on such a use, belongs to **Bucket 2**. This includes the proposed universal Row 25 and Height deductions, even when all steps after an assumed estimate are spelled out. Standalone algebra, estimates proved without the papers, external audits and explicitly stated logical reductions can be read independently. None of the advertised local, regulator or rational-evaluation results requires the proposed polynomial-degree ATG extension. See §2 for the distinct verification gates.

**Common question.** How much height must be spent when many reductions coincide? On an abelian variety one can measure the coincidence by lengths of evaluation cokernels. On the parameter space it contributes once to a radical or a different. On a finite set of points it constrains a positive semidefinite matrix. These are three separate inequalities with compatible normalizations. The step from a sharp bound for arithmetic differentials to all the required height bounds is still conditional. The genus-two sign check in (115) is independent of that step.

## 1. LOAD-BEARING PROVED

<a id="literal-interface"></a>

### 1.1 Scope, provenance and literal interface

**PROVED-FULL [implication | independent_audit | class] for the interface.** Fix $A/F$ of dimension $g$, $D=[F:\mathbb Q]$, an archived embedding $c$, and write $h_A=c.\mathrm{canon}$. All logs are natural unless subscripted. Use
\[
 W_A=\sum_{v\ {\rm bad\ for}\ A/F}\log Nv,\qquad
 M_A=\max(1,W_A,h_N(A/F)).
\]
Here $h_N$ uses the original Néron differential lattice and the product-area metric. Write $h_{\rm st}$ for its semistable value after extension and $h_{\rm D}=h_{\rm st}+(g/2)\log\pi$ for the Deligne convention. Heights are absolute. **There is no division of $W_A$ by $D$.**

The mathematics is pinned to `f91de999fe52edc782ec06b64709d40a87274f06`. The *archive* *(private archive)* SHA-256 is `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Archive member `statements_only/LangSilvermanConjecture.lean`, workspace source `statements_only/statements_only/LangSilvermanConjecture.lean` and pinned blob agree at `2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1`. This is a source audit. [Line 379](../../statements_only/statements_only/LangSilvermanConjecture.lean#L379) still has `sorry`. No theorem-prover build or change to the archive is part of this result.

The following checks use [the general model comparison, especially lines 177–220](astra63_w20_lane4_r3_audit_big1_turn2_g30_units_hecke_and_models.md#L177-L220), including its periodic-component proof and its use of the **corrected** Künnemann theorem. They specify exactly what we import when using that comparison.

1. [105–165 and 304–333](../../statements_only/statements_only/LangSilvermanConjecture.lean#L304-L333). A proper geometrically integral group here is an abelian variety by characteristic zero, with the indicated dimension. The field tests at the generic points of overlaps glue the projective chart maps, since the scheme is integral. The basic-open identities identify inverse images of coordinate charts. Geometric point injection and properness imply finiteness, sufficient for an ample pullback of $\mathcal O(1)$. Active charts give the same projective height, inactive ones zero. Division by $D$ gives absolute height. In the limit on multiples, bounded and linear terms disappear. This gives the positive canonical quadratic form off torsion with the original integral polarization homomorphism. If an actual symmetric bundle over $F$ is needed, use the tensor product with the inverse-map pullback. Its height is $2h_A$.
2. [17–35 and 64–66](../../statements_only/statements_only/LangSilvermanConjecture.lean#L17-L66). On a common birational open the separating coordinates give a finite étale sheet calculation after shrinking. The excluded images have measure zero, so summation over sheets computes the squared product-area norm, with factor $(i/2)^g$ and the wedge sign. A divisorial pole already diverges transversely. Normality and triviality of the canonical bundle then identify the regular data with nonzero invariant top forms. Such data exist by adjoining the coefficient in separating coordinates and finitely many field generators.
3. [39–91 and 183–188](../../statements_only/statements_only/LangSilvermanConjecture.lean#L39-L91). The order ratio for $Nv$ is $1/e(w/v)$. Tensor injection and field generation force the geometric constant-field compositum. In a common further semistable extension write the differential as $a\eta$ with $\eta$ a Néron generator. The identity-component generic vertical DVR restricted back satisfies both valuation tests, including cofinality. Its ordinary and logarithmic top lattices coincide since relative differentials kill the uniformizer and $df=f\,d\log f$ for nonzero integral $f$. Every scalar in the earlier test has order at most that of $a$ in common units. For the reverse bound, at the single place in question use Künnemann, *Height pairings for algebraic cycles on abelian varieties*, Thm 5.6(iii) and §5.8, pp. 517–518. After extension and localization use the projective regular reduced strict crossings model. The smooth locus maps to the Néron model and the generator extends to the dualizing line across codimension two. In an étale chart $\pi=t_1\cdots t_b$ the residue generator is $\bigwedge_{i<b}d\log t_i$ wedged with the remaining smooth differentials. Strictness gives local functions in the given field. Properness supplies a center even for higher-rank valuations. Thus $a$ works. Stability of the identity lattice and conjugacy in a normal closure show the infimum is $-v_w(a)\log Nv/e$. Only finitely many terms contribute. The leading minus and the half log of the squared norm give `relFaltingsHeight` $=D h_{\rm st}$.
4. [206–258 and 284–286](../../statements_only/statements_only/LangSilvermanConjecture.lean#L206-L258). An essentially finite type formally smooth valuation ring is here a field or an essentially smooth DVR. Spread to a smooth neighborhood. At a horizontal DVR use generic properness, and at a vertical one spread the generic map by finite presentation after clearing denominators. The Néron property pulls back integral forms. Conversely the generic vertical DVR of a Néron component detects the full order. The printed local rings are stalk images by flatness and generic density. Both original multiplier ideals have orders $-v(a)$ in the original lattice, hence `DegreeBelow` there tests $h_N$. A semistable extension witnesses `Eventually` for all subsequent constant composita, by persistence of the identity lattice. Conversely take a common semistable overfield of any witness.
5. [169–177, 221–245, 270–272 and 335–342](../../statements_only/statements_only/LangSilvermanConjecture.lean#L335-L342). The residue condition applied also to inverses preserves the valuation ring and is precisely inertia. Fixing prime-to-residue-characteristic torsion is the good reduction test. A proper smooth comparison gives good reduction by smooth proper base change and Néron–Ogg–Shafarevich. Its proper map to the Néron model is surjective, and dominating vertical DVRs agree. In the other alternative the monoid power is $[n]$. Apply the cited periodic-component theorem at each residue characteristic $p$ to the locally quasi-finite extension of $[p]$ on the smooth separated quasi-compact model with nonempty special fibre. It gives an open immersion into the Néron model and semiabelian reduction. No group law on the input model is presumed. A retained vertical component already detects the full lattice. Thus this last universal model test either has no qualifying object or tests the stable degree. Base change gives $h_{\rm st}\le h_N$.

In particular `Below` is the threshold $\max(1,W_A,h_{\rm st})$, and `Over` is $\max(1,h_N)$. For later use suppose $g>0$ and constants $G,T_0,Y\ge1$ give
\[
 h_A(P)\ge G^{-1}\quad(P\text{ nontorsion}),\qquad
 \#A(F)_{\rm tors}\le T_0,\qquad
 M_A\le Y t\quad\text{if }h_A\le t\text{ on a generating }S.                 \tag{1}
\]
**All three** [lines 352–377](../../statements_only/statements_only/LangSilvermanConjecture.lean#L352-L377) follow for any integer $B\ge\max(16G,T_0,Y)$. Indeed the module uses $F$-endomorphisms, with one fixed nonzero division witness. A torsion set cannot generate by Mordell–Weil. Density of rational points persists over an extension by expanding the coefficients of vanishing functions in a ground-field basis. Apply (1) to a singleton and to the *entire* generating real sublevel, necessarily with $t>0$. For an independent generating list of length $r>0$, successive minima $\lambda_j$ of its lattice for $\sqrt{h_A}$ are realized by independent vectors. Their finite index multiplies the original witness, so they still generate. Minkowski II with the inscribed cube and the exact half in the Gram pairing give
\[
 r^r\mathrm{reg}(P)\ge\prod\lambda_j^2\ge G^{1-r}M_A/Y.
\]
The empty list cannot generate. For every subgroup of rank $s\le r$ use disjoint balls of half the minimum in its free quotient. At integer $T\ge1$ the count is at most
\[
 T_0(1+2\sqrt{GT})^s\le B(1+\lfloor\sqrt{BT}\rfloor)^r
\]
since $\lfloor x\rfloor\ge x/2$ for $x\ge1$. At $T=0$ only torsion occurs. This proves finiteness and the natural-square-root `encard` inequality, also for $r=0$. At $g=0$ the variety is a point, the dimension implications are vacuous and the count works with 1.

**Two comparison costs.** For a semistable extension of relative degree $m$ unramified outside a set of ground log weight $W$, the Lie lattices at $R\subset R'$ satisfy
\[
 R'\Lambda_0\subseteq\Lambda_1\subseteq\mathfrak D_{R'/R}^{-1}R'\Lambda_0,\qquad
 h_N(A/F)\le h_{\rm st}(A)+g(W/D+\log(m!)).                              \tag{2}
\]
For the second inclusion extend trace from the generic fibre on the smooth restriction of scalars of an affine identity neighborhood by the Néron property. Differentiate and test all integral scalar multiples. The different exponent is at most $e-1+e\,v_R(e)$ by the Eisenstein derivative after unramified base change. Sum using $\sum ef=m$ and $e\mid m!$. This is relative even at wild primes. A convenient extension is $F(A[15])$ of relative degree $\le15^{4g^2}$, unramified at good primes off 15, semistable by the full-level criterion using 3 or 5. In (2) one can thus always take $W=W_A+D\log15$.

For dimension $a$ and absolute field degree $d$ put
\[
 b(Y/k)=\big((14a)^{64a^2}d\max(1,\log d,h_{\rm st}(Y))^2\big)^{1024a^3}.      \tag{3}
\]
[Gaudron–Rémond, *Polarisations et isogénies*](https://lmbp.uca.fr/~gaudron/art13.pdf#page=2), pp. 2058–2060, use the original stable normalization. Thm 1.1 gives a symmetric ample line on $Y/k$ with top intersection $\le b$. Thm 1.4 reads “Soient $K$ une extension de $k$ et $A'$ une variété abélienne définie sur $k$ et isogène à $A$ sur $K$. Il existe un couple de $K$-isogénies $A\rightleftarrows A'$ de degré au plus $\kappa(A)$.” The notation on p. 2059 takes the **maximum** of the two degrees. Here $\kappa(A)$ is (3). Both varieties must be defined over the indicated $k$. For scalar composites, factor multiplication by the degree through one map separately. We use $|h_{\rm st}(Y)-h_{\rm st}(Y')|\le(\log\deg f)/2$ for an isogeny $f$, by the isogeny inequality and stable duality.


<a id="mixed-products"></a>

### 1.2 Independent audit of Coach 3 A4

**PROVED-FULL [theorem | independent_audit | class].** I recover the coefficient and hypotheses of [A4, lines 280–338](../coach_reviews/review_03_gpt_20261212.md#L280-L338), including its bounded-height alternative. Write
\[
 M=2^{24}g^7,\qquad U=(2D)^M,\qquad V=U^M,\qquad B_{\rm A4}=V^{100g}.
\]
Let $X=\prod E_i^{m_i}$ be a product of pairwise geometrically nonisogenous non-CM elliptic types, of dimension $g$. Set $F_i=F(j_i)$, $[F_i:F]\le U$, $H_i=h(j_i)$, $J_i$ the absolute archimedean part of that height, and at poles $n_v=-v(j_i)$, $d_v=n_v\log Nv/[F_i:\mathbb Q]$. Use zero for an empty maximum. Assume
\[
 1+H_i\le U\max\{1+J_i,\max_v d_v,\sum_v d_v/n_v^2\}.                  \tag{A5}
\]
Assume $A\sim_{\overline{\mathbb Q}} X$ and either a geometric map $A\to X$ of degree at most $U$ or $1+H_i\le U$ for every $i$. Then (1) holds with $(G,T_0,Y)=(V^{24},V^{10g},V^{34})$.

**Model and field, lines 286–301.** In each block use $a=j/(1728-j)$, $y^2=x^3+3ax+2a$. Non-CM excludes $0,1728$. We get $c_4=-144a$ and $\Delta=-1728a^2(a+1)$, so $c_4^3/\Delta=j$. The sum/product height bounds, starting with $h(a)\le2H+\log3456$, give $h(3a),h(2a),h(\Delta)\le100(1+H)$. The model need not be minimal. Under $x=u^2X+r$, $y=u^3Y+s u^2X+t$, the old discriminant is $u^{12}$ times the new and pullback of the old invariant differential is $u^{-1}$ times the new. Away from denominator and nonunit-discriminant places it already has good integral reduction. At other places the stable calculation uses a semistable minimal differential, preserving the height by the product formula in the global comparison. In particular a global change of variables to a single minimal model over a general number field is unnecessary.

In product-area normalization the [elliptic modular formula](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L442-L449) is
\[
 12h_{\rm st}(E)=H-J-\operatorname{mean}_\sigma
  \log\big((2\pi)^{12}y_\sigma^6|q_\sigma\prod_{l\ge1}(1-q_\sigma^l)^{24}|\big),
 \quad y=\Im\tau,\quad q=e^{2\pi i\tau}.
\]
The finite term is the semistable minimal discriminant, hence $H-J$. In the fundamental domain $|q|\le1/200$. The correction to $\log|q|$ has absolute value $\le24|q|/(1-|q|)^2<1$ and $|E_4|\le1+240\sum l^4|q|^l<4$. Thus $\log^+|j|\le2\pi y+10$. Conversely $-\log|q|\le\log^+|j|+7$ by splitting at $1/1000$ and using $|E_4-1|<1/3$ below it. This gives $h_{\rm st}(E)\le2(1+H)$. We also use
\[
 H\le 24 h_{\rm st}(E)+100 .                                               \tag{4}
\]
Indeed $\log^+|j|\le 2\pi y+10$ and $6\log y\le\pi y+1$ for $y\ge\sqrt3/2$. Substitution proves the looser displayed bound.

Take the compositum $B_0=F\prod F_i$ and the full Hom field $L/B_0$ of $A\to X$. The finite Galois image acts faithfully mod 3 by torsion-freeness of the principal congruence kernel. Rank $\sum m_i^2\le g^2$ gives $d=[L:\mathbb Q]\le DU^g3^{g^4}\le U^{g+2}$. Endomorphisms of $X$ are already over $B_0$, and rational inversion gives all reverse maps over $L$. Use the given isogeny or (3) with **source $X/L$**, $h_{\rm st}(X)\le2gU$ in the bounded case. Then $((14g)^{64g^2} U^{g+2} U^6)^{1024g^3}\le V$. Hence some $f:A\to X$ has degree $C\le V$. The scalar reverse $\phi$ satisfies $f\phi=\phi f=[C]$ on the respective objects, $\deg\phi=C^{2g-1}$.

**Discrepancy, lines 303–312.** Over $L'=L(E_i[15])$ the degree $d'\le15^4d\le V^{1/16}$. At each finite place take 3 or 5 different from its residue characteristic. Full level gives semistability and makes multiplicative reduction split, since the nonsplit sign on the toric line would be nontrivial while the Weil pairing makes the cyclotomic character trivial mod that auxiliary prime. Use [Baker–Petsche v1](https://arxiv.org/abs/math/0507228v1), (7)–(9), (13)–(16), (21), (25), (31)–(32) and Thm 8. For $N=V^8$ distinct points of origin height $\widehat h\le(1+H_i)V^{-3}$,
\[
 0\le\mathcal D\le4(1+H_i)V^{-3}
    +(\tfrac12\log N+H_i/12+16/5)/N<(1+H_i)V^{-2}.
\]
Given $6N$ points, a sixth-circle sector for one chosen character has $N$ of them and the mean modulus is at least $\cos(\pi/6)>1/2$.

* At an embedding with largest $\log^+|j|$ use $\omega=\tau$, $\omega'=1$ in (8), so the frequency is the second lattice coordinate. The heat time is $1/N$. The two opposite modes together give at least $y\exp(-2\pi/(Ny))/(4\pi)$ before weighting, hence also the weaker $1/(8\pi)$ version. As $y\ge\sqrt3/2$ the weighted lower bound exceeds $(1+J_i)/(10^4d')$.
* At a pole the intersection is nonnegative and the **diagonal included** circle term is $\tfrac12 B_2$ times the local log. Its complex coefficient is $1/(4\pi^2 k^2)$ for each $k\ne0$. For $w\mid v$ the absolute log is $e(w/v)n_v\log p/e(w/p)$ and its degree weight is $e(w/p)f(w/p)/d'$. Summing gives exactly $d_v$, with no further residue-degree factor. At one place above a largest pole the first mode and a sector give $\max d_v/(10^4 d')$.
* At all poles simultaneously, for **any** subset the frequency $k=e(w/v)n_v$ is identically 1 as a character on the available phases. Indeed the Tate representative has integral valuation. Using $e(w/v)\le d'$ and summing gives at least $(10^4(d')^2)^{-1}\sum d_v/n_v^2$. Replacing $k$ by $n_v$ before ramified base change would be invalid.

Select just the winning test of (A5). Since $10^4(d')^2 U<V^2$, each possible win contradicts the upper bound. There are fewer than $6N$ small points. All torsion is small, and a nontorsion point of height below $(1+H_i)V^{-21}$ would supply $6N$ distinct small positive multiples since $36V^{-5}<V^{-3}$. Thus
\[
 \#E_i(L)_{\rm tors}\le V^9,\qquad
 \widehat h(Q)\ge(1+H_i)V^{-21}\quad(Q\text{ nontorsion}).               \tag{5}
\]

**Simultaneous directions, lines 314–320.** The form of $\phi^*c$ in product principal coordinates has positive integral symmetric blocks $P_i$ since cross Hom vanishes and $\operatorname{End}E_i=\mathbb Z$. For row norm squared $bP_i^{-1}b^t$ the dual squared minimum is at least 1. In dimension $m$ the products of matched opposite minima are each at least 1 by integral pairing. The product of all $2m$ minima is at most $m^m$ by Minkowski II on the Euclidean unit balls and the inscribed cube. Thus one gets $m$ independent integral rows of squared norm $\le m^{2m}\le V$ in each block. Positive semidefinite comparison, or Cauchy–Schwarz in the height pairing, gives
\[
 \widehat h(b\,\mathrm{pr}_i fP)\le (bP_i^{-1}b^t) C^2 h_A(P)\le V^3h_A(P).
\]
The selected rows have finite joint kernel. Hence (5) gives $G=V^{24}$. Counting via $f$ costs its kernel $C$ only once and gives $T_0=V^{10g}$. These statements do not assume a generator. If $S$ generates with $h_A\le t$, each isotypic block receives some nontorsion input. Otherwise every rational endomorphism transported through $f$ preserves that block, so clearing denominators and then killing the finite torsion exponent would kill the projection of a dense set. Therefore $1+H_i\le V^{24}t$ for every $i$.

**Ramification and conclusion, lines 322–338.** For the monic minimal polynomial over $F$ of $j_i$ of degree $r_i$, the coefficient heights are at most $r_i(H_i+\log2)$ and the discriminant height at most $r_i(r_i-1)(2H_i+\log2)$. This follows by elementary symmetric functions and by multiplying conjugate differences. A nonzero scalar of height $h$ over a degree-$d$ field has each of its zero and pole supports of log weight at most $dh$. Outside coefficient poles and nonunit discriminants the polynomial is étale. The total downstairs charge is at most $20D\sum r_i^2(1+H_i)$. This is a **relative** polynomial calculation, with no ground discriminant. Add the primes below 15 and those below the short-model exclusions at cost $\le10^3d\sum(1+H_i)$.

If $\sigma\ne1$ in $\operatorname{Gal}(L/B_0)$ then $u=\sigma f-f\ne0$ since fixing $f$ and $\operatorname{End}^0 X$ fixes the whole rational Hom. Also $u e=(fef^{-1})u$ for $e\in\operatorname{End}_F A$. Thus $uS$ cannot be torsion by the same density argument. Choose **once per element** $P_\sigma\in S$ and a selected row giving $Q=b\,\mathrm{pr}_i fP_\sigma$ with $R_\sigma=\sigma Q-Q$ nontorsion. Its height is at most $4V^3t$. At every remaining place with this inertia element it reduces to zero. Its $x$-coordinate has a pole on the good model.

For $y^2=x^3+A_4x+A_6$, the duplication lift is
\[
 (X^4-2A_4X^2Z^2-8A_6XZ^3+A_4^2 Z^4,\ 4Z(X^3+A_4XZ^2+A_6 Z^3)).
\]
The eight degree-seven products by cubic monomials have determinant $\Delta^2$. Apply the adjugate to recover $X^7,Z^7$. At an archimedean place the loss factor is at most $8!\,8^7\max(1,|A_4|)^{14}\max(1,|A_6|)^{14}$ and at finite places omit $8!\,8^7$. The determinant drops out globally. Telescope with $\sum_{j\ge1}4^{-j}=1/3$ and $h(x([2^j]R))/4^j\to2\widehat h(R)$. Thus $h(x(R_\sigma))\le 2\widehat h(R_\sigma)+10^5(1+H_i)$.

One upper norm dominates the lower norm. Summing once over the inertia witnesses costs $\le d^2(8V^3t+10^5\max(1+H_i))$. No normality of $L/F$ is required. The combined charge is at most $V^{30}t$. Off it, the isogeny on rational Tate modules and unramified descent give good reduction. The extension $L(X[15])$ has absolute degree $\le 15^{4g^2}d\le V$, adds no ramification outside that set and makes $A$ semistable. By (2) and the isogeny inequality,
\[
 h_N(A/F)\le2\sum m_i(1+H_i)+g\log C+g(V^{30}t/D+\log(V!))\le V^{34}t.
\]
Here $\log(V!)\le V^2$ and $t\ge V^{-24}$. This proves (1) and the A4 claim. An actual curve over $F$ needs no isogeny bound at all in dimension one, since it is a twist of the model for its own $j$. Integral $j$ or at most $U-1$ distinct poles imply (A5). No uniform bound on their orders was used.


### 1.3 Mixed theorem with the ray and relative-polynomial descent

**PROVED-FULL [theorem | unchecked | class].** Allow any geometric CM factor, any dimension, order and multiplicities, in addition to the non-CM types of §1.2. Keep $[F_i:F]\le U$ and (A5) for the non-CM types. Each of the following alternatives suffices for the three literal clauses with $B_{\rm mix}=V^{200g^3}$.

* There exists a geometric isogeny from $A$ to $C'\times\prod E_i^{m_i}$ of degree at most $U^{64g^4}$, with **any** CM partner $C'$.
* $1+H_i\le U$ for all the non-CM types. There is no kernel restriction.
* For the prescribed models over $k=F\prod F_i$ the joint adelic image has index at most $U$ in the product of $\mathrm{GL}_2(\widehat{\mathbb Z})$ with common determinant. There is no kernel restriction or height ceiling. A weaker integral condition in §1.4 suffices.

The non-CM conditions are empty for a pure CM variety. There the sharper [all-CM theorem](astra63_w20_sextic_and_abelian_cm_lang_silverman.md#L7-L17) gives $(2D)^{2684354560g^{10}}$. The CM input in this section and below includes the explicit imaginary-quadratic estimate $L(1,\chi_{-d})\ge1/(1000\log d)$ of [`3b65a17` §1.2](astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_lang_silverman.md#L19-L53), following Guo, [arXiv:2610.30476](https://arxiv.org/abs/2610.30476). I use the internal paper audits [Carbon T1-C07–12](carbon_w20_crossfamily_audit_ee7233d_a7e534a_e6018d0_ec77fdb.md#L49-L54) and [Opus C03–C28](opus55_w20_hostile_audit_ee7233d_all_cm_lang_silverman.md#L22-L47) of `ee7233d`, including the latter's C10 qualification on specialist review of that input. There is no reliance on the simultaneous unit-span remark at line 198. The non-CM-only results have no such analytic dependency.

**Fields.** The maximal geometric CM subvariety $C_A$ is defined over $F$, since the rational central idempotent for the union of the CM classes is Galois invariant. Take the image of an integral multiple. Apply [the audited construction, §§1.7–1.8](astra63_w20_sextic_and_abelian_cm_lang_silverman.md#L223-L290) to $C_A$ with the larger dimension allowance $g$. In particular for each simple CM type of dimension $a$ we have an everywhere-good maximal-order source $X_j$, a marked action and a symmetric Poincaré line $L_j$, defined over a field $B_j$ containing its reflex field $E_j^*$. Write $\Delta_j$ for the CM field discriminant in absolute value. The facts needed here are
\[
 \Delta_j\le U,\quad h_{\rm D}(X_j)\le U,\quad
 \rho_j=\chi(L_j)\le U^2,\quad
 B_j\subseteq F_0 E_j^*(X_j[15])\ \cap\ E_j^*(15\mathcal O_{E_j^*}).
\]
Here $F_0$ is **one** preliminary endomorphism field of $C_A$, degree $\le D3^{4g^4}$. In the first containment the level field refers to the preliminary model. These are two containments of one marked object's field, so the first controls degree and the second ramification. In particular, after base change to $F$ the ramification support is above $15\prod\Delta_j$. The full level kills the polarized automorphism ambiguity and makes the potentially good CM reduction good also above 3 and 5.

Let $X_C$ be the product of these CM models with their multiplicities and $X=X_C\times\prod E_i^{m_i}$. Take $B_0=k\prod B_j$, then $L/B_0$ the Galois field of the full Hom lattice from $A$ to $X$. Rank is $\le2g^2$, so
\[
 d=[L:\mathbb Q]\le D U^g3^{8g^4}2^g15^{4g^2}
 \le U^{g+2}=:W_0 .
\]
The endomorphisms of $X$ are over $B_0$. Every map in both directions is defined over $L$. **No ramification of $F_0$ is charged.** We use only the relative polynomial tests of §1.2 for $F_i/F$ and the ray containment for $B_j$. No universal estimate for the absolute discriminant of $F$ has been assumed.

**Getting the bounded map.** In the first alternative let $c'$ be the given degree. The restriction $C_A\to C'$ is surjective of degree $\le c'$, since cross Hom vanishes. Its scalar reverse has degree $\le(c')^{2g-1}$. Use the audited map $C_A\to X_C$ of degree $\le U$ on the CM part. Composition gives $f:A\to X$ of degree $C\le(c')^{2g}U\le V$ regardless of any field originally defining $C'$. This *composite* is over $L$. In the second alternative use (3) on $X/L$, of stable height $\le2gU$. In the third use §1.4 below. Take the scalar reverse $\phi$ in all cases.

**Heights.** For the elliptic blocks (5) applies unchanged. On the CM sources use [`ee7233d` (19)–(22)](astra63_w20_sextic_and_abelian_cm_lang_silverman.md#L292-L354) with the numerical parameter enlarged from $U$ to $W_0$. This substitution is in the good-reduction determinant estimates only. Their inputs are precisely $d\le W_0$, $\rho_j\le W_0^2$, $\Delta_j,h_{\rm D}(X_j)\le W_0$ and the integral trace lattice. Thus, for $h_j=\widehat h_{L_j}$,
\[
 \begin{split}
 h_j(R)&\ge W_0^{-95a^2}\quad(R\text{ nontorsion}),&
 \#X_j(L)_{\rm tors}&\le W_0^{92a^3},\\
 \sum_{w} e_w(R)\log Nw
 &\le 4W_0^{-5}\big(W_0^{6+20a}h_j(R)+W_0^2+8a\log W_0\big)
 &&(R\text{ nontorsion}).                                                \tag{6}
 \end{split}
\]
Here $e_w(R)$ is depth of reduction to zero. The last estimate is (20) with $r\ge W_0^6$. The CM rows of §1.10 there have squared norm $\le W_0^{11g}$ before paying for the scalar composite. In particular their pairing dual is $(2\mathfrak D_j^{-1})^{m_j}$ for the real half-trace pairing. With (5) the chosen directions therefore all have height at most $V^3 h_A(P)$ since $W_0^{11g}\le V$ and $C\le V$. They have finite joint kernel. It follows, with room, that
\[
 G=V^{110g^2},\qquad T_0=V^{100g^3}
\]
work **without** generation, counting torsion through $f$ with $\#\ker f=C$. For a generating set, $t\ge1/G$ and $1+H_i\le V^{24}t$ for each non-CM type by §1.2.

**Original field.** To the two elliptic charges of §1.2 add $D\log(15\prod\Delta_j)$. For each nonidentity element of $\operatorname{Gal}(L/B_0)$ the very same intertwining proof gives one nontorsion difference in a chosen row, of height $\le4V^3t$. The elliptic pole bound or (6), multiplied by at most $d$ choices, now pays for all remaining inertia by one upper prime per downstairs prime. Explicitly an upper bound for the total discarded log weight is
\[
 \begin{split}
 W={}&D\log(15\prod\Delta_j)+20D\sum_i [F_i:F]^2(1+H_i)
   +10^3d\sum_i(1+H_i)\\
 &+d^2(8V^3t+10^5\max_i(1+H_i))\\
 &+4dW_0^{-5}\big(4W_0^{6+20g}V^3t+W_0^2+8g\log W_0\big)
 \ \le\ V^{40g}(1+t).
 \end{split}
\]
The maxima and sums over absent types are zero. Off this set $A$ has good reduction. The extension $L(X[15])$ has absolute degree $\le V$ and adds no ramification outside it. Using (2), $\log(V!)\le V^2$ and stable isogeny comparison gives
\[
 M_A\le V^{46g}(1+t)\le V^{157g^2}t.
\]
Now (1) proves the claimed simultaneous result. In particular one never charges a preliminary field against the height of a point that need not exist.


### 1.4 Integral separation, the sharp row cost and a height minimizer

**S04 [implication | independent_audit | class].** I checked [the supplied S04 argument, lines 26–40](astra63_w20_56pro_scouts_s01_s12_cherrypick_triage.md#L26-L40). Let $E/\mathbb Q$ have adelic index $I$, let $[K:\mathbb Q]=d$, and let $B/K$ be $K$-isogenous to $E^m$. For a finite Galois-stable torsion subgroup $T$ on which Galois acts through an abelian image,
\[
 |T|\le(dI)^{4m}.
\]
Indeed the image over $K$ has index $\le dI$. Among the first $dI+1$ powers starting at zero of each elementary upper or lower unipotent with entry 1, two occupy one coset. This gives lifts $\sigma,\tau$ acting as $U(a),L(b)$ with $1\le a,b\le dI$. On the rational Tate spaces the **difference** $D_0=\sigma\tau-\tau\sigma$ is conjugate to $\mathrm{diag}(ab,-ab)^{\oplus m}$. It kills $T$ and preserves the actual integral Tate lattice. Thus its kernel on $V_\ell B/T_\ell B$ has order $\ell^{2m v_\ell(ab)}$ by Smith form. Multiplication over $\ell$ proves the claim. Its square is $(ab)^2$ on the actual lattice. Scalar $ab$ need not annihilate the full difference kernel. An intersection with a CM block qualifies when the CM action is defined over $K$, since the centralizer of a rank-one commutative semisimple action is commutative. This result uses a $K$-isogeny and a bound on the index. Neither follows with the same constants just from a geometric isogeny.

**Whole product [theorem | unchecked | class].** Use the fields and models of §1.3. Pull periods of $A$ back along any $L$-isogeny from $X$ to an overlattice $\Lambda$ of the product lattice, in rational homology. In a non-CM block write the periods as two columns of length $m_i$ in a fixed integral basis of $H_1(E_i,\mathbb Z)$. Let $M_i\subset\mathbb Q^{m_i}$ be the sum of the two projected column lattices of $\Lambda$. Put
\[
 N_i=\{z:\ (z,0),(0,z)\text{ both lie purely in block }i\text{ in }\Lambda\},
 \qquad c_i=\exp(M_i/N_i).
\]
These are full lattices with $\mathbb Z^{m_i}\subseteq N_i\subseteq M_i$. If the original kernel has exponent $c$, then $c_i\mid c$. More intrinsically $c_i$ is the least positive integer whose product with each of the four matrix units on this block, zero elsewhere, preserves $\Lambda$. This description follows by projecting each column into each slot. It is invariant under changing the integral period basis and under rational changes of multiplicity coordinates for this fixed elliptic representative.

In the adelic alternative of §1.3 the index after restriction to $G_L$ is at most $dU\le U^{g+3}=W_1$. For each $i$ take the same two unipotents supported just on $i$, possible in the common-determinant group. They commute on the CM block by the defined CM action. Thus $D_0$ above vanishes off $i$. On $i$, $D_0(\sigma-1)=a^2b\,e_{12}$, $D_0(\tau-1)=-ab^2 e_{21}$, and right multiplication by the opposite difference gives $\pm a^2b^2 e_{11}$ or $\pm a^2b^2 e_{22}$. These integral combinations preserve the actual completed lattice, including at primes dividing $ab$. Use the adelic bases coming from the integral period bases. The same rational matrix-unit multiples act at every prime by comparison with torsion. Intersecting the local lattices shows $c_i\mid(ab)^2$.

More generally it suffices that $\prod c_i\le W_1^{4g}$. Enlarge $\Lambda$ to
\[
 \Lambda'=\mathrm{pr}_{C}\Lambda\ \oplus\ \bigoplus_i (M_i\oplus M_i).
\]
Writing $r=\prod c_i$ gives $r\Lambda'\subseteq\Lambda$, on the CM projection by subtracting the other projections. The resulting quotient is a geometric product of some CM partner and $E_i^{m_i}$, since a rational basis of $M_i$ taken as a lattice basis identifies the two columns simultaneously. Its kernel has order $\le r^{2g}\le U^{8g^2(g+3)}\le U^{64g^4}$. All these period computations give algebraic maps over $\overline{\mathbb Q}$ by finite torsion quotients and the comparison of geometric Hom with complex Hom. This proves the third alternative. For a single rational source the hypothesis follows from a bound on its ordinary index after the indicated field restriction. For multiple sources individual index bounds alone are not substituted for joint control.

**Linear transfer [theorem | unchecked | class].** Write $P_i$ for the positive symmetric polarization block pulled back along the original map $q:X\to A$. Integral pairing of $\Lambda$ with the two pure copies of $N_i$ gives $P_iM_i\subset N_i^\#$ for the ordinary dot dual. Consequently
\[
 z^tP_i z\ \ge\ 1/c_i\quad(0\ne z\in M_i).
\]
Indeed $c_i z\in N_i$. The rows giving maps $A\to E_i$ are exactly $M_i^\#$, by integrality of both period coordinates. Applying the transference calculation of §1.2 to this dual pair gives $m_i$ independent maps $u$ with
\[
 \widehat h_{E_i}(uP)\le m_i^{2m_i}c_i\,h_A(P).                            \tag{7}
\]
Pull the comparison back by $q$ to check it, and use surjectivity on geometric points. This is linear in the kernel exponent, including for gluing between blocks. The examples below show that even allowing the target elliptic representative to vary cannot eliminate this factor in general by a single homomorphism estimate.

**Cyclic and rank-two graphs.** For nonisogenous elliptics glued by the graph of an isomorphism $H_1\simeq H_2$, $H_i\simeq\mathbb Z/m\times\mathbb Z/N$ with $m\mid N$, the pullback form is diagonal $(a_1,a_2)$. Each $N\mid a_i$ since the graph belongs to the polarization kernel. The two maps to $E_i/H_i$ have cost $mN/a_i\le m$. In particular cyclic glue has cost at most 1 for either projection after changing targets. If the two source classes have integral $j$, the targets also do by potential good reduction. The same pole support persists under isogeny over a common field. We give the precise ground-field consequence after the intrinsic descent below.

**Three sharp tests [counterexample | unchecked | class].** Here cost means the least $K$ for which the target origin height is at most $K$ times the fixed domain height on all algebraic points. It equals the corresponding rank-one operator norm. Pull back to the product to see this by Cauchy–Schwarz and rational directions in the multiplicity space applied to a single nontorsion point. In the nonisogenous diagonal case simply use that factor. A principal polarization can be made very ample by tripling a representative after a field extension, which divides all costs by 3 and preserves unboundedness.

1. For nonisogenous non-CM $E_1,E_2$ take the graph of an anti-isometry on full $\ell$-torsion for odd prime $\ell$. It is maximal isotropic for $\ell$ times the product polarization, so the quotient has principal pullback matrix $\ell I_2$. A nonzero map to any elliptic target pulls back through only one class and kills its full $\ell$-torsion. Thus its degree on that factor is at least $\ell^2$ and its cost at least $\ell$. The row $[\ell]$ realizes equality.
2. For $E^g$, $g\ge2$, take the Lagrangian $\{(x,Sx):x\in\mathbb F_\ell^g\}$ in the two period directions, with $S$ symmetric having no eigenline over $\mathbb F_\ell$. For existence take multiplication by a field generator in $\mathbb F_{\ell^g}$, self-adjoint for $\mathrm{Tr}(cxy)$. The norm of $c$ ranges over all nonzero scalars, so the determinant can be made square. The finite-field classification of nondegenerate symmetric forms in odd characteristic then gives an orthonormal basis. Every primitive integer row maps this graph onto $E[\ell]$, since the row and its product with $S$ are independent mod $\ell$. For any isogenous target the Hom from $E$ is free of rank one. Factor a nonzero row as a primitive row followed by an isogeny. The latter must kill $E[\ell]$. Again the least cost for pullback $\ell I_g$ is exactly $\ell$.
3. In a genuine $\Gamma_0(N)$ pair take a cyclic isogeny $\phi:E\to E'$ of prime degree $N$ between non-CM curves. On $E\times E'$ use the positive principal matrix $\left(\begin{smallmatrix}a&\phi^\vee\\ \phi&d\end{smallmatrix}\right)$ with $ad=N+1$. Positivity and the integral inverse follow by the Schur complement. For a primitive row $r\,\mathrm{pr}_1+s\,\phi^\vee\mathrm{pr}_2$ the cost to $E$ is $d r^2-2Nrs+aNs^2$. Indeed in variables $(P,\phi^\vee P')$ the height matrix is $\left(\begin{smallmatrix}a&1\\1&d/N\end{smallmatrix}\right)$. The order of the component group of the row kernel is $\gcd(r,N)$, since in periods $\Gamma\subset\Gamma'$ of cyclic index $N$ the image is $r\Gamma+sN\Gamma'$ with elementary indices $\gcd(r,s)$ and $\gcd(r,Ns)$. Quotienting the connected kernel optimally therefore gives cost
\[
 \frac{r^2+N(r-as)^2}{a\gcd(r,N)}.
\]
Every target direction occurs this way by composing with an isogeny to $E$ and taking the primitive pair. Further maps out of the connected quotient only multiply its cost. For $N\ge a^2$ the minimum is $a$. If $N\nmid r$ use $r=as$ or $|r-as|\ge1$, and if $N\mid r$ use $r=0$ or $|r|\ge N$. The pair $(a,1)$ and projection to $E'$ attain it. Choose arbitrarily large $a$ and primes $N\equiv-1\bmod a$ by Dirichlet.

These are algebraic examples over suitable number fields. The elliptic heights can be arbitrarily large, e.g. one may start with rational nonintegral $j$ of large height. For distinct classes take disjoint nonempty pole supports. **No fixed-degree family with unbounded costs is asserted.** The examples obstruct a geometric operator estimate, not a degree-dependent rational-point inequality. In particular they do not prove that a positive power of height is necessary in the conjecture.

**Height-minimizing representative [theorem | unchecked | class].** Let $E/k$ be non-CM with adelic index $I$ (finite by Serre). Every geometric isogenous target is $E/C$ for a cyclic kernel after removing the full multiplication part. For $N=|C|$,
\[
 h_{\rm st}(E/C)-h_{\rm st}(E)\ \ge\ \tfrac14\log N-2\log I-6.            \tag{8}
\]
In particular the absolute stable minimum exists, and a minimizing cyclic kernel has $N\le e^{24} I^8$. This is index dependent.

To prove (8), work over a common semistable field $K$ splitting all kernels. For the isogeny with kernel $C$ write $L(C)$ for the normalized sum of logs of the indices of pulled-back Néron differential lattices. The exact change of variables gives $h_{\rm st}(E/C)-h_{\rm st}(E)=\frac12\log N-L(C)$. Locally a formal parameter pulls back to a distinguished series times a unit, since composition with the reverse is $[N]$, nonconstant also on the semiabelian special identity group. The order of its derivative at zero equals the sum of depths of its nonzero formal kernel points by Weierstrass preparation. Torsion of order prime to the residue characteristic contributes nothing. At $w\mid p$, normalize depth by $v_w(p)$. Among all exact-order $p^j$ points the total normalized depth is 1 by subtracting the corresponding calculations for $[p^j]$ and $[p^{j-1}]$.

Choose $C$ uniformly among cyclic kernels of order $N$. For $p^e\parallel N$ let $x_j(C,w)$ be the total normalized depth at level $p^j$ of its unique subgroup of that order, counting just primitive points. Then $0\le x_j\le1$ and $\mathbb E x_j=1/(p^{j-1}(p+1))$ since the intermediate lines are uniform and partition the primitive points. Telescope the product, using $p^{x/2}-1\le x(\sqrt p-1)$ for $0\le x\le1$. This gives
\[
 \mathbb E\,p^{\sum_{j\le e}x_j/2}
 \le1+\frac{\sqrt p-1}{p+1}\sum_{j\ge1}p^{-(j-1)/2}
 =1+\frac{\sqrt p}{p+1}.
\]
Jensen gives the same bound after averaging the exponent over $w\mid p$ with weights $[K_w:\mathbb Q_p]/[K:\mathbb Q]$. Distinct primary choices are independent, so $\log\mathbb E\,e^{L(C)/2}\le 3+\frac18\log N$ using the six primes below 16 and $p^{-1/2}\le(\log p)/8$ above. Galois conjugates have identical loss, and the orbit is at least a $1/I$ fraction of all cyclic kernels by transitivity of the full adelic group. This proves (8). A finite search bound for the height minimum cannot by itself contradict any of the three row tests.

**Cyclic intermediate [theorem | unchecked | class].** At a potential multiplicative pole take a split semistable extension, with discriminant exponent $n$ there. For a cyclic kernel of order $N$ let $a_v$ be the order of its intersection with $\mu_N$ in the Tate uniformization. Quotienting first the toric part and then the periods gives exponent $na_v^2/N$. For $m=\prod_{\ell\mid N}\ell^{\lceil v_\ell(N)/2\rceil}$ the canonical intermediate kernel of order $m$ has toric intersection $\gcd(m,a_v)\ge m/n$ by integrality of $na_v^2/N$, prime by prime. More precisely $m/\gcd(m,a_v)\mid n$. Thus the intermediate pole mass is at least $m/n^2$ times the original. If the isogeny is defined over $k$ and its split semistable extension has relative degree $\le l$ (take $l=15^4$ for the source), the intermediate is defined over $k$. Writing $S=\sum d_v/n_v^2$ over $k$, (4) gives
\[
 \sqrt N\le m,\qquad m S/l^2\le h(j_{\rm mid})\le 48(1+H)+12\log m+100.
\]
So $S\ge(1+H)/U$ implies $m\le 160 l^2 U(1+\log m)$, e.g. $m\le(320 l^2 U)^2$ using $1+\log x\le2\sqrt x$. With $R=160l^2U$ the sharper $m\le4R\log(2R)$ follows by monotonicity of $x/(1+\log x)$ and substitution. This calculation controls a cyclic isogeny, not an arbitrary graph.


### 1.5 A conjugate trace test beyond (A5), including the diffuse degree-16 examples

**PROVED-FULL [theorem | unchecked | class].** The test below uses congruences at places where the curve can have good reduction. It applies even to the examples with a vanishing return from *all* weighted bad-place multiples in [B5, lines 371–411](astra63_w20_spar4_prym_genus3_higherg_bmy_and_rank6.md#L371-L411). It makes no assumption on the component phases or on the prescribed weak-approximation neighborhoods.

Let $j\in k$ be non-CM, $d_0=[k:\mathbb Q]$, $H=h(j)$, $J$ its archimedean part. Let $\tau$ be an automorphism of $k$ such that $E_j$ and $E_{\tau j}$ are geometrically nonisogenous. For a place $v$ let $w_v=[k_v:\mathbb Q_v]/d_0$ using absolute values extending the rational ones, and set
\[
 \begin{split}
 \mathcal R_\tau&=\frac1{d_0}\sum_{\substack{v\text{ finite},\ \tau v=v,\ \tau|_{\kappa(v)}=1\\ v(j)\le0}}\log Nv,\\
 \mathcal Z_\tau&=\frac13\sum_v w_v
       \max(\log^+|1/j|_v,\log^+|1/(\tau j)|_v).
 \end{split}
\]
Here $\kappa(v)$ denotes the residue field. In particular $H/3\le\mathcal Z_\tau\le2H/3$. Suppose
\[
                 \mathcal R_\tau\ge\mathcal Z_\tau+H/8.                    \tag{9}
\]
Choose a model $E_j/k$. For $s\ge1$ consider all points with $[k(x(P)):k]\le s$, allowing arbitrary ordinate. Define
\[
 b_s=(2s)!\,4^{2s},\quad m_s=2s b_s+1,\quad L=2^{12}s m_s,\quad
 W_s=2^{30}d_0s L .
\]
Then
\[
 \widehat h(P)\ge(1+H)W_s^{-21}\quad(P\text{ nontorsion}),\qquad
 \operatorname{ord}(P)\le W_s^9\quad(P\text{ torsion}).                  \tag{10}
\]
In fact if $H\ge256L$ and $J\le H/(64L)$, order $>L$ or infinite gives $\widehat h(P)\ge H/L^3$. The factorial dependence on $s$ is explicit. One cannot replace unbounded $s$ by a constant silently.

**Why a trace has small height.** Use the absolute invariant
\[
 Z(P)=(12x(P)+b_2)^2/c_4,
\]
where $b_2,c_4$ are the Weierstrass invariants. Numerator and denominator scale by the same fourth power under a change of variables. This function has only the order-four pole at zero. Work for the estimates over a split semistable extension. At a finite place normalized to extend the rational absolute value set $i_v$ equal to the nonnegative formal intersection with zero in log units. Then
\[
 \log^+|Z(P)|_v\le\tfrac13\log^+|1/j|_v+4i_v(P).
\]
Indeed on a minimal model the $x$-pole order in log units is $2i_v$, and $c_4$ is a unit at a multiplicative place and has $3v(c_4)=v(j)$ at good reduction. This includes residues 2 and 3.

At an embedding rescale a short equation to $|\Delta|=1$. There $|c_4|^3=|j|$, $|c_6|^2=|j-1728|$ and both $|A_4|,|A_6|\le\max(1,|j|)^{1/2}$. The adjugate estimate of §1.2, now local with determinant modulus one, gives
\[
 \lambda_\infty(P)\ge \tfrac12\log^+|x(P)|
        -\big(\log(8!\,8^7)+14\log^+|j|\big)/6 .
\]
Here the normalized local height is half the homogeneous duplication escape rate at $(x,1)$ minus $\log|\Delta|/12$. This follows also by the duplication relation and its limiting normalization at zero, as in [R6, lines 64–76](astra63_w20_lane4_r6_hostile_audit_w20_big3_salvage.md#L64-L76). Thus
\[
 \log^+|Z(P)|\le\tfrac13\log^+|1/j|
                  +4(\lambda_\infty(P)+8+3\log^+|j|).
\]
The last parenthesis is nonnegative. Denote the absolute weighted sum of the nonnegative errors on the right, including the factors 4 and the finite terms, by $R(P)$. The exact local height formula gives
\[
 R(P)=4\left(\widehat h(P)+8+3J
       -\tfrac12\sum_{v\ {\rm mult}}w_v\log^+|j|_v B_2(\theta_v(P))\right)       \tag{11}
\]
with weights now on the extension. Here $B_2(t)=\{t\}^2-\{t\}+1/6$ and $\theta_v$ is the Tate phase. No inference about a particular phase follows from dropping the last term.

**Producing a string of identities.** Assume $H\ge256L$, $J\le H/(64L)$, $\operatorname{ord}(P)>L$ or infinite, and $\widehat h(P)<H/L^3$. All $kP$, $1\le k<L$, are finite. With weights $2(L-k)/(L(L-1))$ the average of $k^2$ is $L(L+1)/6$ and the average of $B_2(k\theta)$ is at least $-1/(6(L-1))$ by nonnegative Fourier coefficients after including the diagonal. For $k\le L/2$ the weights are at least $1/(L-1)$. From (11),
\[
 \sum_{1\le k\le L/2} R(kP)
 \le4\left(\frac{L^3-L}{6}\widehat h(P)+(L-1)(8+3J)+H/12\right)<2H.
\]
At most $96s$ indices have $R(kP)>H/(48s)$. Since $L/2>(96s+1)m_s$, some $m_s$ consecutive indices all pass.

Let $B=k(x(P))$ of degree $u\le s$ over $k$ and take $T_k=\mathrm{Tr}_{B/k}Z(kP)$. Multiplication abscissae are rational functions of the original abscissa, so this trace makes sense even if the ordinate field is larger. At each place bound a trace by the largest summand times $u$ at infinity and just its largest summand at finite places. The common term $\tfrac13\log^+|1/j|_v$ is paid once. For the errors bound the maximum by their sum over conjugates, of global normalized cost at most $uR(kP)$, by extension of places. If desired take the positive part of $\log^+|Z|-\tfrac13\log^+|1/j|$ on the abscissa field first to avoid choosing any lifts of the local models. Thus
\[
 h(T_k-\tau T_k)\le\mathcal Z_\tau+2uR(kP)+\log(2u).
\]
At the places counted in $\mathcal R_\tau$ the common term is zero. Those at which $T_k$ has a pole cost at most $uR(kP)$ in normalized support. At all the others $T_k-\tau T_k$ vanishes modulo the prime. If nonzero its height is therefore at least $\mathcal R_\tau-uR(kP)$ by the product formula. This contradicts (9), as $3sR(kP)+\log(2s)<H/8$ for each passing index. Hence
\[
                        T_k=\tau T_k
 \quad\text{on the whole consecutive string}.                              \tag{12}
\]

**Why the identities cannot persist.** Lift the $u$ abscissa conjugates to points $P_i$ on $E_j$, and their $\tau$-transforms to points $P_i'$ on $E_{\tau j}$. Signs do not matter. On $X=E_j^u\times E_{\tau j}^u$ the tuple $Q=(P_i,P_i')$ has the order of $P$. Equation (12) puts $kQ$ on the divisor obtained by clearing the poles of
\[
 \sum_{i=1}^u Z(X_i)-\sum_{i=1}^u Z^\tau(X_i').
\]
All these points lie in the open $O$ where no coordinate is zero. The line of this divisor is the exterior product of $\mathcal O(4[0])$ on each factor and has top degree $b_u$.

No translate of a positive-dimensional abelian subvariety in this divisor can meet $O$. Indeed nonisogeny gives an elliptic direction supported on just one side by complete reducibility, and non-CM makes its maps to that side integer multiples $[n_i]$. On the translate choose an initial point in $O$. At a pole of any varying term, the leading coefficient in a common additive local parameter is a fixed nonzero constant times the sum of $n_i^{-4}$ over coincident poles, with a common sign. It cannot vanish. Constant coordinates are finite. This excludes the identity of rational functions on that direction.

Here are the boundary details of the zero estimate. Write $Z_0$ for the cleared divisor, $W_i=\bigcap_{0\le j<i}(Z_0-jQ)$ and $O_i=\bigcap_{0\le j<i}(O-jQ)$. Any intersection of translates of $Z_0$ has sum of reduced component degrees at most $b_u$ measured by its line. Cut successively. A contained component keeps its degree, a proper cut has the same total degree counting multiplicity by numerical equivalence, and a point survives or disappears. Use Noetherianity for arbitrary intersections. The first point of the string belongs to $W_i\cap O_i$ through $i=2u b_u+1$. Among the $2u$ steps of length $b_u$ starting at 1 one has $\dim(W_i\cap O_i)=\dim(W_{i+b_u}\cap O_{i+b_u})$. For a top component closure $C$ of the latter, each $C+jQ$ for $0\le j\le b_u$ is a top component of $W_i$ meeting $O_i$. Its stabilizer is finite by the preceding no-translate statement.

In the translator locus $\bigcap_{x\in C}(W_i-x)$ all these $jQ$ are isolated. Indeed having a translate that meets $O_i$ is open, and there such translates are among finitely many top components, each with finite stabilizer. The locus is itself an intersection of translates of $Z_0$. It therefore has at most $b_u$ isolated points, yet the $b_u+1$ indicated points are distinct. This contradiction handles possible extraneous components in the pole boundary as well.

**Other heights and application.** If $H<256L$ or $J>H/(64L)$ we have $1+H\le512L(1+J)$. For a single point the field of an ordinate has degree at most $2d_0s$. The archimedean part of §1.2 alone applies with $V$ replaced by $W_s$, since $10^4(2\cdot15^4 d_0s)^2(512L)<W_s^2$. This proves (10) in all cases. On any fixed field of points in scope the torsion count is at most $W_s^{18}$ by the exponent. If $W_s\le V$ for the relevant abscissae over the common Hom field, one may substitute (10) for (5) in the mixed argument. For the count use $V^{18}$ per elliptic copy instead of $V^9$, still within $V^{100g^3}$.

In B5 use $A_0=(\prod q_i)^p$, $A_0<Q_0<2A_0$ prime and $a^2-(2A_0-Q_0)a+A_0^2=0$. Take $k=\mathbb Q(a)$ imaginary quadratic, $j=1/a$ and $\tau$ conjugation. Both archimedean sizes of $a$ are $A_0$, it is integral, and $H=\log A_0$. Thus $\mathcal Z_\tau=H/3$. The prime $Q_0$ occurs exactly once in $Q_0(Q_0-4A_0)$ and $j$ is a unit above it. Hence $\mathcal R_\tau\ge\frac12\log Q_0>H/2$. At each $q_i$ there are two primes, only one a pole of $j$, and the other a pole of $\tau j$. Potential multiplicative versus potential good reduction proves the requisite nonisogeny. This verifies (9) even if there are many high-order poles and $J=0$.

For **every** elliptic curve of that invariant over a field of absolute degree 16 take $s=8$. A geometric isomorphism to the fixed model changes under Galois over that field only by sign, so the abscissae of its rational points are in the field. We have $W_8<(2D)^{64}<V$. This covers all the nontorsion weak-approximation examples and arbitrary other rational points, including twists. Use §1.2 with an isomorphism over at most a quadratic extension, (10) on its rational inputs and $T_0\le V^{18}$ for the count. Its subsequent inertia argument uses no point estimate on $R_\sigma$ other than the upper bound. This proves **all three** clauses with $B_{\rm A4}$ here, with no size condition on $p$. More generally for growing extensions take $s=[F:k]$ whenever the displayed budget on $W_s$ holds. This does not assert a polynomial bound for arbitrary growth of $s$.

The test pays for information absent from the local phase floors. It uses genuine congruence at the ramified *good* prime of the moduli field together with the full sequence of small denominators. Padding the point field by unrelated ramification does not create (9). The [R29 Legendre family](astra63_w20_lane4_r7_r29_noncm_ls_and_laurent_53130.md#L85-L166) has rational $j$, so the nonisogeny step fails there.


<a id="evaluation-determinant"></a>

### 1.6 A determinant with finite and archimedean gains

**PROVED-FULL [theorem | unchecked | class].** This section proves the estimate used below. The inputs are [Pazuki, Def. 3.1 and Thm 3.4](https://arxiv.org/abs/0907.1458v2) (Moret–Bailly models), [Gaudron–Rémond, §2.3 and Prop. 3.6](https://arxiv.org/abs/1105.1230v1), [de Jong–Shokrieh, §§5–10](https://arxiv.org/abs/1810.02637v3) (dJS) and [Foster–Rabinoff–Shokrieh–Soto](https://arxiv.org/abs/1705.08212v2) (FRSS). The finite argument uses all Fourier classes in a determinant. It needs neither a semisimple representation modulo the residue characteristic nor a theta-group projection integral at primes dividing the tensor power.

Let $Y/k$ be semistable, of dimension $a\ge1$, $d=[k:\mathbb Q]$, with symmetric rigidified ample line $L$. Put
\[
 \chi=h^0(L),\quad n\ge4,\quad 4\mid n,\quad R=n^a\chi,\qquad
 F_L=1+a^2+h_{\rm st}(Y)^++\log\deg_L Y,\quad
 C_L=64(a+1)^2(F_L+\log n).
\]
Here $h^+=\max(0,h)$ and $\deg_L Y=a!\chi$. Suppose $R$ points over $k$ give independent evaluations of $nL$ and have $\widehat h_L\le t$. Without extra assumptions one has
\[
 n t+C_L\ \ge\ \frac{n}{1024}\sum_{\substack{v:\ r_v>0\\l_v^2<n}}
              \frac{\log Nv}{d\,l_v^2}.                                    \tag{13}
\]
The toric rank is $r_v$ and $l_v$ is the shortest length of an integral torus character in the dual polarization metric defined below. In particular
\[
                 l_v^2\le r_v\,\#\Phi_v(Y)^{1/r_v}
\]
for the geometric component group. There are two alternative single-place versions with the same left side. Each requires one circle phase of *all* the chosen evaluations to have distance $\le1/16$ from zero. The right sides are respectively
\[
 \frac{n}{1024}\frac{\log Nv}{d\,\ell_v^2},
 \qquad
 \frac{n}{1024}\frac{1}{d\,\rho_\sigma^2}.                                 \tag{14}
\]
Here $\ell_v$ is the shortest length of a nonzero functional integral on the period lattice, $\rho_\sigma$ the shortest complex period length, and the phases are specified in the proof. We use a single alternative at a time.

**Global determinant.** Pass to a Moret–Bailly (MB) model of $(Y,nL)$ over $K$ containing the specified points and an arbitrary finite list of torsion points as sections, enlarged below. There is no degree bound on this auxiliary extension. For the lattice of global sections with probability-Haar $L^2$ norms, the normalized slope is
\[
 \mu=-\tfrac12h_{\rm D}(Y)+\tfrac14\log(R/(2\pi)^a).
\]
The evaluation line at $Q$ has normalized degree $n\widehat h_L(Q)$. Write $D_\sigma$ for determinant norm and $l_w^{\rm ev}$ for finite cokernel length. Taking the degree of the determinant section gives
\[
 \frac{\sum_w l_w^{\rm ev}\log Nw}{[K:\mathbb Q]}
 = n\sum_i\widehat h_L(P_i)-R\mu
       +\frac{\sum_\sigma\log D_\sigma}{[K:\mathbb Q]}.                    \tag{15}
\]
All finite lengths are nonnegative. No integral global basis has been assumed.

On a ball in the universal cover the invariant frame of $nL$ has norm $e^{-\pi n\|z\|^2/2}$ after centering. The lattice has real covolume $\chi$. The mean value inequality at radius $\min(1,\rho_\sigma/3)/\sqrt n$ bounds the pointwise norm of any unit section by
\[
 S_\sigma=e^{\pi/2}\sqrt{\chi/\nu_{2a}}\ n^{a/2}
               \max(1,3/\rho_\sigma)^a
\]
where $\nu_{2a}\ge(2/\sqrt{2a})^{2a}$ is the unit ball volume. Use
$\operatorname{mean}\rho_\sigma^{-2}\le11\max(1,h_{\rm D},\log\deg_L Y)$
and $\rho_\sigma^2\le 2a\chi^{1/a}$ by Minkowski. Hadamard on an orthonormal basis gives $D_\sigma\le(\sqrt R S_\sigma)^R$. Even allowing the additional factor $2+2\rho_\sigma/\sqrt n$ per column below,
\[
 -\mu+\operatorname{mean}_\sigma
    \log(\sqrt R S_\sigma(2+2\rho_\sigma/\sqrt n))\le C_L.
\]
For example use $\log^+(1/\rho)\le\rho^{-2}/2$, $\log(2+2\rho/\sqrt n)\le\log4+\frac12\log(2a)+(\log\chi)/(2a)$ and $\log\chi\le\log\deg_L Y$. This loose allowance has room for all normalizations in (15).

**Finite metric and integrality.** Fix $v$ of positive toric rank $r$. Use discrete valuation units on $k_v$, work after unramified splitting and then in the completed algebraic closure. Write $X$ for the character lattice, $Y_0$ for the period lattice of the Raynaud uniformization, $b:Y_0\hookrightarrow X^\vee$ for monodromy and $\varphi:Y_0\hookrightarrow X$ for the polarization map. Thus $|\det b|=\#\Phi_v(Y)$, the skeleton is $X^\vee_{\mathbb R}/bY_0$, and $k_v$-rational points have retraction in $X^\vee/bY_0$ by dJS Lemma 7.1 and Cor. 7.2. The form $Q=\varphi b^{-1}$ on $X^\vee_{\mathbb R}$ is symmetric positive definite by (6.9) of dJS. Use it for distances, and $Q^{-1}$ on real functionals. Thus $l_v$ is the minimum on $X\setminus0$ for $Q^{-1}$, and $\ell_v$ the minimum on $(bY_0)^\vee\setminus0$. By the inscribed cube,
\[
 l_v^2\le r\big(\#\Phi_v(Y)/|\det\varphi|\big)^{1/r}.
\]
For a principal line $\varphi$ is an isomorphism. In rank one with principal line and component order $h$, these two squared minima are $h$ and $1/h$, respectively.

Here are details allowing **nonprincipal** $L$, needed when restricting to stabilizers. Use the triple $(N,\varphi,c)$ on the good abelian part $B_0$ of the Raynaud extension, as in FRSS Thm 3.10. For $L\otimes[-1]^*L\simeq L^2$ use the product triple
\[
 (N\otimes[-1]^*N,\,2\varphi,\,c(y)c(-y)).
\]
By the cocycle at $(y,-y)$ its last coordinate is $t(y,\varphi y)$ in the canonical biextension identification. Indeed the left side of (6.7) of dJS there is $(c(y)c(-y))^{-1}$ and the right side is $t(y,\varphi y)^{-1}$. Its square is $t(y,2\varphi y)$. Taking the $n/2$ power gives symmetric abelian line $N_n$ and $c_n(2y)=c_n(y)^4$, $-\log\|c_n(y)\|=n\|by\|_Q^2/2$. For a lifted section $f$ at tropical coordinate $z$ the canonical negative log norm is
\[
                     n\|z\|_Q^2/2-\log\|f\|_{N_n}.                       \tag{16}
\]
To justify this extension of the computation of dJS Prop. 9.1, the automorphy factor of the triple changes the second term by exactly the negative of the change in the first, by the just computed cocycle and the pairing with $n\varphi y$. This defines a continuous rigidified metric on the quotient. The rigidified doubling isometry on the good abelian part descends, since $c_n(2y)=c_n(y)^4$ and the character factor is bilinear. Both the quadratic term and the pulled-back good metric obey the fourth-power rule. Uniqueness follows by iterating doubling on the bounded difference of two log metrics on the compact analytic quotient. This proves (16) directly. No principal-only translate statement for a general polarization is being invoked.

In FRSS (3.17.1) write $f=\sum_{u\in X}a_u e_u$. At the Gauss point of coordinate $z$ the second term of (16) is exactly
$\min_u(-\log\|a_u(\xi)\|+\langle u,z\rangle)$
by FRSS (4.1.1), Thm 4.10(1). Here $\xi$ is the good abelian generic reduction point. At an arbitrary point of that coordinate each individual term has negative log norm at least the corresponding expression, by the formal splitting and supremum formula of FRSS Rem. 3.18 and Lemma 4.2.

For every $u$ the center $z_u=-Q^{-1}u/n$ is killed modulo $bY_0$ by $n|\det\varphi|$. All rational points of that denominator on the skeleton lift to torsion of that order dividing the denominator. Indeed divide the corresponding period on the semiabelian uniformizing group over the algebraically closed field and project. Include all this torsion in the MB list, simultaneously at the finitely many places concerned. Thus each Gauss center belongs to a component present in the MB model over $K$. In detail, the semistable group model is open in the Néron model and contains the whole component of every extending section, by translation and equality of the identity components. Under base change the tropical coordinate and period lattice both scale by ramification in discrete units. The component is the one through the chosen torsion section by dJS Cor. 7.2. For an integral section at $w$ its canonical negative log norm at the component's Shilov point is the vertical order, hence nonnegative. This is the calculation of dJS Props. 10.1–10.3. It applies to the cubical $nL$ here: raise to twice a component exponent to extend cubically on the full Néron model, restrict back by uniqueness, and divide the intersection and vertical orders by that power. The rigidified doubling relation gives the canonical norm. Equivalently take the infimum over the algebraic points of the component tube, dense there. No statement about omitted components is required.

Applying the Gauss minimum formula at $z_u$ to each integral section bounds **each** $-\log\|a_u(\xi)\|$ below by $\|u\|_{Q^{-1}}^2/(2n)$. Completing the square in (16) shows that the part with index in the class of $u$ modulo $n\varphi Y_0$ has negative log norm at a point of coordinate $z$ at least
\[
               \tfrac n2\operatorname{dist}_Q(z+Q^{-1}u/n,bY_0)^2.         \tag{17}
\]
All valuations in (16)–(17) divide the integral orders at $w$ by $e(w/v)$. This is important at wild primes.

**Rank in the determinant.** For each class, one coefficient determines the entire subseries by FRSS Prop. 3.19. Its evaluation vectors span dimension at most $h^0(B_0,N_n)=n^{a-r}h^0(B_0,N)$, because the coefficient line differs from $N_n$ by a degree-zero twist. There are $n^r|\det\varphi|$ classes. The product is exactly $R$ by FRSS Thm 3.10. Expand each column of a local integral basis into the finite sum of its class columns. Any nonzero determinant summand must use *every* class with exactly the indicated multiplicity. The valuation lower bound follows from (17) and the ultrametric inequality on this expansion. No division by the order of a finite group occurs.

For (13) take a shortest $\alpha\in X$ in the dual metric. Then $\langle\alpha,z\rangle\in\mathbb Z$ for the evaluations. On the finite group of classes the phase
$\langle\alpha,Q^{-1}u/n\rangle\bmod1$
is a character and is nonzero when $l_v^2<n$, by $u=\alpha$. Its values are uniform on a cyclic group of order at least two. The mean squared distance to $\mathbb Z$ is at least $1/16$ (for odd order $q$ it is $(1-1/q^2)/12$, for even $q$ it is $(1+2/q^2)/12$). By dual Cauchy–Schwarz, (17) therefore gives at least $nR/(32l_v^2)$ in base valuation units. All extensions of $v$ give the same estimate. Summing in (15) uses $\sum ef=[K:k]$ and gives (13) with slack.

For the finite version of (14) take a shortest $\alpha\in(bY_0)^\vee$. It is primitive, so the center phases have order at least $n$, because the center group contains $(\tfrac1n bY_0)/bY_0$, meaning all **one-$n$th periods**. The phase of an evaluation is $\langle\alpha,z\rangle\bmod1$. With distances $\le1/16$, the average squared lower bound after subtracting $1/16$ and truncating at zero is still at least $1/64$. For example use $(x-y)_+^2\ge x^2/2-y^2$. Inequality (17) gives (14). Choose the same local data at every prolongation.

**Complex version.** Use a primitive shortest period $v$ of norm $\rho$ at one chosen embedding, and the Hermitian form $H$ linear in its first variable. The phase at $x$ is $\Im H(x,v)\bmod1$. In the Appell–Humbert frame the norm of a section is $|f(x)|e^{-\pi n\|x\|^2/2}$. The symmetric semicharacter disappears for even $n$. Restrict to the complex line using
\[
 F_x(w)= f(x+wv)\exp\{-\pi n(\|x\|^2/2+wH(x,v)+w^2\rho^2/2)\}.
\]
It is 1-periodic. At imaginary part $t'$ its modulus is at most $S_\sigma\exp(\pi n(\rho^2 t'^2+2t'\Im H(x,v)))$ for a unit section. The shift by $1/n$ is the action of a fixed unitary lift of translation by $v/n$ of order $n$, directly by the frame formula. Diagonalize it on the section space. All $n$ eigencharacters have dimension $R/n$ since the perfect theta-group commutator on the polarization kernel pairs this order-$n$ element with a primitive $n$th root, permuting the characters transitively. Equivalently for a principal line pair $v$ with a period of symplectic product 1.

For eigenindex $j$ only frequencies $k\equiv j\bmod n$ occur. Moving the coefficient integral to height $t'$ and minimizing gives
\[
 |\widehat F_x(k)|\le S_\sigma
             \exp(-\pi n(k/n+\Im H(x,v))^2/\rho^2).
\]
If the phase has distance at most $1/16$ and $1/4\le j/n\le3/4$, the distance in the square is at least $3/16$. Keep half the exponent and sum the rest by the Gaussian integral plus two terms, at most $2+2\rho/\sqrt n$. At least half the columns improve. Hadamard saves at least $nR/(1024\rho^2)$ in the logarithm beyond the already allowed overhead. Repeat above this embedding and use the nonnegative finite lengths in (15). This proves (14). The proof used the unrestricted auxiliary MB extension only after choosing points and phases over $k$.


<a id="intrinsic-descent"></a>

### 1.7 Intrinsic descent of the unnormalized bad support

**PROVED-FULL [implication | unchecked | universal].** For any $A/F$ of positive dimension, independently of simple type, if $S$ generates and $h_A\le t$ on $S$, then
\[
                 M_A\le V^2(1+h_{\rm st}(A)^++t).                        \tag{18}
\]
This isolates the passage from a stable-height estimate to the two original-field statements. It does not use a preliminary endomorphism field, a small isogeny or an absolute field discriminant.

**Two auxiliary facts.** Use the line-bundle version of Zarhin's trick [Gao–Gu, Appendix B, Lemma B.1](https://arxiv.org/abs/2608.22285v2). For a symmetric ample $L$ over the ground field on $B$, $Z(B)=B^4\times(B^\vee)^4$ has a principal symmetric $M$ and $\pi:B^8\to Z(B)$ over that field with $\pi^*M$ numerically $L^{\boxtimes8}$. Specifically for $X=B^4$, $D_L=h^0(L)$ and a four-square matrix $I$ with $I I^t=(D_L-1)1$, the map is $(x,y)\mapsto(Ix-y,\phi_{L^{\boxtimes4}}x)$. The cross term of the new line is the Poincaré pullback by $(-I^t,1)$ and the dual line uses $\phi_{L^\dagger}\phi_L=[D_L]$. Multiplication gives the stated pullback and $\deg\pi=D_L^8$ gives principality. In particular the first $B$ axis in $Z(B)$ has height $\widehat h_L$. The application here uses the line construction, not a conjectural uniformity statement.

For a semistable $B/k$ of dimension $a$, put $\Phi_v=\Phi_v(B)$ and use geometric component groups. The following estimate holds without a principal polarization on $B$:
\[
 \sum_{r_v>0}\#\Phi_v^{1/r_v}\frac{\log Nv}{[k:\mathbb Q]}
       \le 512\,(h_{\rm st}(B)^++a).                                      \tag{19}
\]
For a principally polarized variety, dJS Thms A, B and (1.7) bound the weighted sum of tropical moments by $h_{\rm st}+a\log(\pi\sqrt2)$, in the metric of (12.1) and Rem. 12.1 there. The Gram determinant of the period lattice in its polarization metric is $\#\Phi_v$ by principality and Cor. 7.2. At least half a Voronoi cell lies outside a ball of radius $\#\Phi_v^{1/(2r_v)}/4$ since the unit ball volume is at most $2^{r_v}$. Its mean squared distance is at least $\#\Phi_v^{1/r_v}/32$. Apply this to $Z(B)$. The monodromy matrix on the dual is the transpose by the biextension pairing, so component orders agree. On $Z(B)$ the rank is $8r_v$, the order $\#\Phi_v^8$, and the stable height $8h_{\rm st}(B)$ by duality. This proves (19). This direction of the moment bound is essential. A large stable height alone does not force a large moment by this formula.

**A frame over a bounded degree field.** Take $B=A$ and $L$ the symmetrization of §1.1, so on the first axis $\widehat h_M=2h_A$. Put $a=8g$, $H=4M$, $R=4^a$, $\Delta=a!R$, $m=4\Delta$, $K=F(Z(A)[m])$. This is Galois of absolute degree $d\le D m^{4a^2}\le U$. In this proof the finite set below $m$ costs $\le D\log m$. Places of positive potential toric rank cost at most
\[
             D15^{4g^2}\,512(h_{\rm st}(A)^++g)
\]
by (19) on $F(A[15])$ and one prime above each ground prime. At every remaining prime the variety has potential good reduction. Since $4\mid m$, over $K$ the finite inertia action on the 2-adic lattice is in the torsion-free level-4 kernel, giving good reduction there.

Use the complete very ample system $|H|$. Any hypersurface of degree $k$ not containing the image contains at most $k\Delta m^{2a-2}$ points of $Z(A)[m]$. Indeed cut the pulled-back divisor with $a-1$ general $[m]^*$ pullbacks of hyperplanes through zero. Their base locus is finite and all the indicated points survive. The intersection degree gives the bound. Since $m^2>\Delta^2\ge R\Delta$, successively avoid a hyperplane through the span of the points so far and then the $R$ coordinate hyperplanes. This chooses a projective frame $T_1,\ldots,T_R,T_*$ from this torsion. Normalize the embedding $\iota$ over $K$ by this frame (coordinate points and the all-ones point).

Let $D_0$ denote the first $R$ row evaluation determinant and $D_i(P)$ the one replacing row $i$ by $P$. The coordinates are
\[
                 W_i(P)=D_i(P)\prod_{j\ne i}D_j(T_*).
\]
Pass to a common MB extension with the sections in use. All the $W_i(P)$ belong to one line: there is one $H_P$, $R-1$ copies of each frame fibre including $H_{T_*}$, and $(\det H^0(H))^{-R}$. Its normalized degree is $4\widehat h_M(P)-R^2\mu$. Integral evaluation at finite places and the archimedean bounds of (15) give
\[
 h(\iota(P))\le4\widehat h_M(P)+R^2 C_M,\qquad
 \sum_{\text{frame failures }w\text{ good over }K}\log Nw
       \le (R+1)d\,R C_M,                                                   \tag{20}
\]
where $C_M$ is the §1.6 constant for $M,n=4$. For the second bound apply (15) to $D_0$ and each $D_i(T_*)$, all at torsion. At a good place over $K$ use the abelian scheme and unique rigidified cubical extension. The base change of this model to the auxiliary field is the good MB model there. The direct image commutes with base change by vanishing of higher cohomology of a fibrewise ample line on an abelian scheme. Lengths thus scale by the ramification index, even though the global MB field may be large. After discarding these failures the normalized projective map is a closed immersion on the special fibre: the first determinant is a unit and the last frame point has all coordinates units in that basis. This explains why merely choosing a basis of small generic height would not suffice.

**Detecting inertia.** At the remaining bad primes of $F$, choose an upper place and a nonidentity inertia element $\sigma\in\operatorname{Gal}(K/F)$. Such an element exists by good reduction over $K$ and the torsion criterion. For each possible $\sigma$ first test all tuples $\iota(T)$ for $T\in Z(A)[m]$. If one moves, fix that tuple for this element. Otherwise $\iota^\sigma(\sigma T)=\iota(T)$ for every such $T$, and the two projective images coincide. To justify this last step, a point outside a dimension-$a$ image of degree $\Delta$ can be separated from it by a hypersurface of degree at most $\Delta$. Project linearly to $\mathbb P^{a+1}$ with center disjoint from the image and with the fibre through that point missing the image, by the dimension count. Pull back the image hypersurface. The projection on the image is finite by ampleness and its degree bound follows by intersection. If the two images differed, the torsion intersection bound would give at most $\Delta^2m^{2a-2}<m^{2a}$ common marked points.

Consequently $u=\iota^{-1}\iota^\sigma$ is an automorphism preserving zero, hence a group automorphism. At the chosen good frame place lift $\sigma$ to absolute inertia. For every prime-to-residue-characteristic torsion point $T$, $\iota(u\sigma T)=\sigma\iota(T)$ has the same reduction as $\iota(T)$. The good immersion and torsion injection imply $u\sigma T=T$. It follows on this dense torsion that $u$ commutes with **every** $F$-endomorphism of $Z(A)$, and hence it commutes algebraically. If $u$ fixed every first-axis point from $S$, it would fix their whole $F$-endomorphism module on that axis. Its difference from the identity would kill the dense set after multiplication by the fixed generating witness, so it would vanish on that axis by connectedness. The $F$-defined permutations and the polarization isogeny from $A$ to $A^\vee$ then give $u=1$ everywhere. This contradicts the nontrivial action on the defining level $m$ (prime to the residue characteristic). Thus in this second case fix a first-axis point $P$ from $S$ for which $\sigma\iota(P)\ne\iota(P)$. This choice depends only on the element, not on how many places it charges.

For a moved projective tuple $x$ over $K$ the sum of $\log Nw$ where $\sigma$ is in inertia is at most $d(2h(x)+\log2)$. Use one nonzero minor of $(x,\sigma x)$, divide locally by the two sup norms, and use the product formula. At such places the reductions agree and the normalized minor has order at least one. Combining (20) with at most $d$ elements, the remaining charge is bounded by $d^2(16t+2R^2 C_M+\log2)$. This works for arbitrary generating sets. Since $C_M\le U(1+h_{\rm st}(A)^+)$, $R,d,m\le U$ and $D15^{4g^2}\le U$, all charges total at most $U^8(1+h_{\rm st}^++t)$. Equation (2) with level 15 proves (18). No such estimate of bad reduction from the stable height alone was used for a variety without generators.


### 1.8 Arbitrary kernels, unbounded heights and a support condition

**PROVED-FULL [theorem | unchecked | class].** Put
\[
 m=8g,\qquad K_*=2^{14}m^3,\qquad \beta=20K_*m^3,\qquad
                     B_{\rm supp}=V^{4\beta}.                            \tag{21}
\]
Suppose that over a semistable field $k/F$ of absolute degree $d\le V$ all geometric endomorphisms are defined and there is a $k$-isogeny to a product of powers of geometrically simple $Y_i/k$. Count each type once, with
\[
 S_i=\sum_{v\ {\rm toric\ for}\ Y_i/k}\log Nv/d,\qquad
                 h_{\rm st}(Y_i)\le V(1+S_i).                            \tag{22}
\]
Then all three assertions hold for $A/F$ with (21). **There is no isogeny degree in this hypothesis or conclusion.** The representative in (22) can be fixed before the kernel is chosen. The hypothesis concerns the toric support over this particular bounded-degree field, not an absolute discriminant.

In particular take the arbitrary CM block of §1.3 and any non-CM elliptic types as there with $[F_i:F]\le U$. Per elliptic type allow independently
\[
 1+H_i\le U
 \quad\text{or}\quad
 1+H_i\le U\sum_{v\ {\rm pole}}\frac{\log Nv}{[F_i:\mathbb Q]}.            \tag{23}
\]
This includes **the entire third branch** of (A5), since $n_v\ge1$. It even allows the first power of $n_v$ in the denominator of $d_v$ in place of its square. No ceiling on $H_i$ in the second alternative, no index assumption and no restriction on shared kernels. Indeed take $k=L(X[15])$ from §1.3, constructing the fields *without* the bounded map. The full Hom field defines the geometric isogeny and all endomorphisms. Then $d\le15^{4g^2}U^{g+2}$ and each lower support weight divided by $[k:F_i]$ is retained at least once in $S_i$. Use $h_{\rm st}(E_i)\le2(1+H_i)$ and $2Ud\le V$. The CM types satisfy (22) by the audited CM input with the dependency stated in §1.3. The same proof applies to non-CM higher-dimensional simple types satisfying (22).

**Uniformity on subquotients.** All geometric abelian subvarieties and the isotypic projections up to isogeny on powers and duals are defined over $k$. Use rational idempotents, complete reducibility and a ground polarization to identify duals rationally. Quotients and their powers retain the same property through the corresponding corners. For any positive-dimensional $Y$ so obtained of dimension $a\le m$ let $S_Y$ be its support as in (22). Its support is the union over its occurring simple types, by isogeny invariance of toric ranks. Write $X_Y$ for the corresponding product of representatives with their actual multiplicities. By (3) applied to $X_Y$ over $k$ and the isogeny height bound,
\[
 h_{\rm st}(Y)\le m V(1+S_Y)+\tfrac12\log b(X_Y/k)\le V^2(1+S_Y).          \tag{24}
\]
For the last inequality insert $d\le V$, $\log(1+S_Y)\le S_Y$ and $\log(14m)\le14m$ in (3). The same estimate applies to $Z(B)$ for a subquotient $B$ of $A$. No positive power of $b$ occurs in (24).

**Large support.** Set $n=V^{12}$, $\Delta_*=m!n^m$. For every symmetric ample $L$ with $\deg_{nL}Y\le\Delta_*$ and $S_Y\ge1$, (19), (24) and the $l_v$ estimate give
\[
 \sum_{r_v>0}l_v^2\frac{\log Nv}{d}
 \le512m(h_{\rm st}(Y)^++m)\le V^3 S_Y.
\]
Places with $l_v^2\ge n$ have weight at most $V^3 S_Y/n<S_Y/2$. Cauchy–Schwarz gives a retained weighted reciprocal sum at least $S_Y/(4V^3)\ge S_Y/V^4$. Since $C_L\le V^3 S_Y$ by the degree cap, (13) implies
\[
       \max_j\widehat h_L(P_j)\ge S_Y/V^5                                  \tag{25}
\]
for any full-rank selection. The number of bad places is unrestricted. When $S_Y<1$ and $L$ is principal, $\rho_\sigma^2\le2a$ and $d\le V$. The archimedean test (14) gives the lower bound $V^{-5}$ on a full-rank selection in its phase strip. Both estimates use only the maximum of the point heights.

**Torsion without a generating point.** First let $B$ be a geometrically simple subquotient of $A$ with $S_B\ge1$. Apply the following induction to $Z(B)$ with its principal $M$. Every nonzero abelian subvariety $Y$ has the same support as $B$ since it is isogenous to a positive power of $B$. For the restricted line $L$ and $\deg_{nL}Y\le\Delta_*$ we claim
\[
                       \#Y(k)_{\rm tors}\le\deg_{nL}Y.
\]
Write $\Gamma=Y(k)_{\rm tors}$. A full-rank evaluation on $\Gamma$ contradicts (25). Thus a nonzero section vanishes there. Intersect its divisor with all translates by $\Gamma$, obtaining a proper $\Gamma$-stable $W$ containing $\Gamma$. Take a top irreducible component $C$ and set $T=\bigcap_{x\in C}(W-x)$. This contains $\Gamma$ and is a union of cosets of $B_1=\mathrm{Stab}(C)^0$ since $C+y$ has to be a top component. The translate-intersection degree argument of §1.5 bounds $\deg_{nL}T$ by $\deg_{nL}Y$, including all components. Thus
\[
 |\Gamma|\le\frac{\deg_{nL}Y}{\deg_{nL} B_1}\,|B_1(k)_{\rm tors}|.
\]
The restriction to $B_1$ still meets the **same** degree cap and $B_1$ is over $k$. Induction, with degree 1 on a point, proves the claim. In particular $B(k)_{\rm tors}$ injects on the first axis of $Z(B)$ and has size $\le\Delta_*$. This avoids assuming that its order survives on a dual axis.

For $S_B<1$ take a small symmetric ample line on the simple $B$ by (3), with $\deg_L B\le V^{K_*}$ by (24). Put $n'=V^{2K_*}$, $b=\deg_{n'L}B\le V^{4K_*m}$ and $L_0=ab+1\le V^{5K_*m}$. Now $\rho^2\le2aV^{K_*}$, $C_L\le V^3$ with $n'$ in place of $n$. Thus the second bound of (14) is strictly larger than $C_L$. Given a point of order $>V^{10K_*m}$, choose $1\le s\le16L_0$ by circle pigeonhole so the first $L_0$ multiples of $sP$ are in the strip. Its order is still $>b$. These multiples impose full rank. Otherwise apply the translate-intersection proof of §1.5 with no boundary, dimension $a$, and $b$ as here. Every stabilizer of a proper component is finite by simplicity, and a plateau would give $b+1$ distinct translators. This contradicts (14) at height zero. The torsion count is therefore $\le V^{20K_*m^2}$ by exponent and dimension.

Take a flag with geometrically simple actual successive quotients for any quotient of $A$ over $k$. In an exact sequence of groups, torsion cardinality is at most the product of the two outer torsion cardinalities whenever they are finite. There are at most $g$ steps. Thus for every such quotient, including $A$ itself,
\[
                         \#(A/B)(k)_{\rm tors}\le V^\beta .               \tag{26}
\]

**Nontorsion and the grid.** For a nontorsion $P\in A(F)$ let $B$ be the identity component of the algebraic closure of its cyclic subgroup in the Zariski topology. This construction is over $F$. The image of $P$ modulo $B$ has order $r\le V^\beta$ by (26), and $rP$ is dense under multiples in $B$. Use the symmetric line of height $2h_A$ restricted to $B$ and the map $\pi:B^8\to Z(B)$ of §1.7. The images of the eight axis copies of $rP$ generate a dense group. Set $Y=Z(B)$, $a=\dim Y$, $b=\deg_{nM}Y\le\Delta_*\le V^{13m}$ and $L_0=ab+1\le V^{14m}$. If $S_Y<1$, use one archimedean phase of (14) and choose one scalar $1\le s\le(128L_0)^8\le V^{120m}$ by simultaneous pigeonhole on the eight circles so that all sums with each coefficient from 0 to $L_0$ are within $1/16$. If $S_Y\ge1$ take $s=1$.

The grid on these eight scaled generators imposes full rank. Indeed if a section vanished there, intersect translates by grids of widths $i=0,\ldots,ab$ starting with the divisor. All contain zero. At a dimension plateau of length $b$ a top component $C$ from the later intersection translates into top components of the earlier one by each of $0,\ldots,b$ multiples in **each** direction. There are at most $b$ such components by degree. A positive multiple of every generator therefore stabilizes $C$. Their group remains dense after a common nonzero multiplication, a contradiction. This proves the rank assertion without simplicity or a genericity assumption.

The grid heights are $\le16(sL_0r)^2 h_A(P)$ by exact pullback. Combining (25) or the archimedean bound with $S_Y=S_B$ gives
\[
                       1+S_B\le V^{3\beta}h_A(P).                        \tag{27}
\]
Here $2\beta+270m+6\le3\beta$. This proves the nontorsion gap independently of generation.

**Generating sets.** Choose a type maximizing $S_i$. Some $P$ of the generating set has nontorsion image in that isotypic block by the rational-module argument of §1.2, so $B$ in (27) contains its type. Then $S_A\le g S_B$ and (24) bounds $h_{\rm st}(A)$ by $V^2 g(1+S_B)$. Equations (18), (26), (27) give (1) with $G=V^{3\beta}$, $T_0=V^\beta$ and $Y=V^{3\beta+6}$. This proves (21).

**Further arbitrary glue in dimension two [theorem | unchecked | class].** Take geometrically nonisogenous elliptic subvarieties $E_1,E_2$ spanning $A$. Their addition kernel is a graph as in §1.4 with invariant factors $(m_0,N)$. Suppose $m_0\le U$ with $N$ arbitrary. Over a full endomorphism field $k/F$ of absolute degree $\le D3^{4g^4}$ the two axes, intersection subgroups and quotients $E_i/H_i$ are defined. If (A5) holds over $k$ for both axes and both quotients, all **non-CM**, the three clauses follow with $V^{100g}$. In particular this works for integral $j$, or at most $U-1$ poles per type counted over $k$, irrespective of their orders. The two quotient maps cost at most $m_0$ each by (7)'s graph calculation. They have finite joint kernel so (5) gives $G=V^{22}$ and for a generating set $1+h(j_{E_i/H_i})\le V^{22}t$. The exact flag $E_1\to A\to E_2/H_2$ gives torsion count $\le V^{18}$ without paying for the joint kernel. By (3) on the product of the two quotients, $h_{\rm st}(A)\le V^2\max_i(1+h(j_{E_i/H_i}))$ by the same log estimate as (24). Apply (18) and (1). Persistence of the pole support follows from invariance of potential good reduction. This separates cyclic graphs on two distinct types from the internal $\Gamma_0(N)$ row obstruction.


### 1.9 A single finite focus survives subquotients

**PROVED-FULL [theorem | unchecked | class].** Under the field and type hypotheses of §1.8, at a positive toric-rank place of $A/k$ let $c_v(A)$ be the gcd of the entries of its integral monodromy matrix $b$, equivalently the first Smith factor, **not** the largest factor. Define
\[
 R_i=\max\left(1+S_i,\,
       \max_{v:\ r_v(Y_i)>0} c_v(A)\frac{\log Nv}{d}\right).
\]
Then (21) still holds replacing (22) by
\[
                         h_{\rm st}(Y_i)\le V R_i.                        \tag{28}
\]
This is an intrinsic hypothesis on the given variety and its types. In toric rank one $c_v$ is the full component order. The result permits arbitrary polarizations, including inputs on a simple variety with no given principal polarization.

**Integral inheritance.** If $h$ divides the monodromy map of a semistable variety it divides the map on any connected abelian subquotient. To see this for an inclusion $B\hookrightarrow Z$, work over the completed algebraic closure. The lifted map of Raynaud extensions restricts to a torus homomorphism. It takes periods to periods and induces a commutative diagram $b_Z f_Y=i_* b_B$ with $i_*$ the map of cocharacters. These assertions follow from FRSS §3.23, Prop. 3.24 and the diagram in the proof of Prop. 4.7. For a general $f:B\to Z$ realize $f$ in the off-diagonal block of the homomorphism of the Poincaré pullback on $B\times Z^\vee$. Tensor by a sufficiently large product polarization and subtract its diagonal map to use just the ample case. Uniformization of products is componentwise and lifts fixing zero are unique.

The torus map of an inclusion is injective. A nontrivial kernel would contain a nonzero torsion point over the algebraically closed field of characteristic zero. This point projects nontrivially to $B$ since the period group is free, yet maps to zero in $Z$, which is impossible. Thus $i_*$ is saturated by the Smith description of split torus maps. This proves divisibility on $B$, including powers of the residue characteristic. Apply the dual inclusion and transpose monodromy for quotients. The same divisibility holds on powers and duals, and thus on every variety used in the grid and stabilizer inductions. At rank $r>0$ the Gram determinant on the periods is $|\det b|\,|\det\varphi|\ge h^r$ for *any* ample line. Hence
\[
                           \ell_v^2\le r/h                                \tag{29}
\]
by applying the inscribed cube to the dual lattice. Large component order by itself in higher toric rank does not give this divisibility on all subobjects.

**Proof of (28)'s sufficiency.** For a nonzero object $Y$ used in §1.8 write $R_Y$ for the largest $R_i$ occurring. The same log estimate as (24) gives $h_{\rm st}(Y)\le V^2 R_Y$. When $R_Y>2$ and the first term wins we have $S_Y\ge R_Y/2$, so the argument of (25) gives maximum height at least $R_Y/V^6$ (increase the Cauchy denominator by at most four). When the second term wins use the finite strip (14) and (29) with $h=c_v(A)$ at that place. Its weighted inverse squared length is at least $R_Y/m$. With $n=V^{12}$, $\deg_{nL}Y\le\Delta_*$ and $C_L\le V^3R_Y$ this again gives $R_Y/V^6$ for a full-rank selection in the strip. For $R_Y\le2$ use the low-height alternative of §1.8, with $h_{\rm st}\le2V^2$ as before.

In the high finite-focus case one extra step is needed for torsion. On the Zarhin product of a simple quotient of that type and then on any nonzero connected stabilizer, choose $q\le2m$ generators of the finite rational torsion group. If it is trivial stop. Take $b=\deg_{nL}Y\le V^{13m}$, $L_0=ab+1\le V^{14m}$. Dirichlet pigeonhole on the $q$ phases gives $s\le(16qL_0)^q\le V^{30m^2}$ putting the grid of width $L_0$ on the scaled generators in the strip. The grid cannot have full rank at height zero. As in §1.8, at a plateau some $1\le j_i\le b$ times each scaled generator stabilizes the selected top component. Its stabilizer has at most $b$ connected components, and its identity component $B_1$ has degree at most $b$, by the same translator-locus degree bound. Thus the torsion image modulo $B_1$ has order at most
\[
                          (s b^2)^q\le V^{112m^3}.
\]
Recurse on $B_1$ with the restricted line, keeping the same $n$ and degree cap. All nonzero subobjects have the same simple type and positive toric rank at the chosen place. The total per simple quotient is at most $V^{112m^4}\le V^{20K_*m^2}$. This proves (26) also in the focused case. For a nontorsion point use the eight-direction grid, now imposing the winning strip if necessary. This gives $R_B\le V^{3\beta}h_A(P)$ as in (27). A generating set sees a type with maximal $R_i$, so (18) and (1) finish the proof.

### 1.10 A geometrically simple non-CM surface with a rank-one torus

**PROVED-FULL [theorem | unchecked | class].** Put
\[
 C_u:\quad y^2+y=x^5+x^4+x^2+(u-1)/4,\qquad
 u\equiv1\bmod12,\quad u>1,\qquad J_u=\operatorname{Jac}(C_u).
\]
If $p\mid u$ and $p\notin\{2,3,31\}$ then $\operatorname{End}_{\overline{\mathbb Q}}J_u=\mathbb Z$. In particular these are genuinely simple non-CM surfaces. For $u=p^e$ in this range (e.g. **all $13^e$**, $e\ge1$), over every number field and for every geometric form of that surface the three printed clauses hold with (21). No bound on $e$ is used. For $u$ prime as above even arbitrary isogenies and powers of these simple types, mixed with the types of (23) and CM, are covered by (22) with the indicated common field below. The CM input, only if such types are used, is as in §1.3.

**Local calculation and absolute simplicity.** Completing the square gives $Y^2=u+4(x^5+x^4+x^2)$. The polynomial discriminant is
\[
                  256u(3125u^3+9024u^2-16448u+7936).
\]
For $u>1$ as here it is nonzero and the smooth projective model has genus two with a rational Weierstrass point at infinity. At $p$ the unique singularity is the split ordinary node at $x=Y=0$, with normalization $z^2=x^3+x^2+1$ of cubic discriminant $-31$. In the completion the two parameters $Y\pm2x\sqrt{1+x+x^3}$ multiply to $u$ and have invertible linear change. The thickness is $v_p(u)$. Resolving the node gives a cycle of that length, with one genus-one vertex. The generalized Jacobian has a rank-one split torus and this elliptic abelian part. By the semistable Jacobian monodromy pairing (cycle lattice with unit edge lengths on the regular model), its one-by-one matrix is $(v_p(u))$. Equivalently take the component group of the cycle by the graph Laplacian. Under ramification it becomes $(e_w v_p(u))$. This degeneration retains a positive-dimensional abelian part.

At 3 the reduction is smooth, and the counts over $\mathbb F_3,\mathbb F_9$ are $5,11$, including infinity. Thus the Frobenius polynomial is $X^4+X^3+X^2+3X+9$. For a root $\pi$ put $v=\pi+3/\pi$. Then $v^2+v-5=0$ and the norm of $v^2-12=-v-7$ from $\mathbb Q(\sqrt{21})$ is 37. This gives a quartic extension since the radicand is not a square. It is nonnormal: the two conjugate radicands have nonsquare product even over the real quadratic field. There is only one quadratic subfield, necessarily the real one. The Newton polygon has slopes giving valuations 0 and 1 with multiplicity two each. No $\pi^n$, $n>0$, can be real, since this would imply $\pi^{2n}=3^n$. Every power therefore has degree four. The Frobenius polynomial stays irreducible over every finite extension in the sense of replacing its roots by their powers. This excludes a geometric elliptic factor. By specialization at good reduction the characteristic-zero Jacobian is absolutely simple. Its rational endomorphism division algebra acts unitally on the one-dimensional rational torus character space at $p$ after taking a field defining all its endomorphisms. This gives an injection into $\mathbb Q$ (contravariance is harmless). The integral endomorphism order is $\mathbb Z$.

**Height bound with the ground lattice.** Use $\omega=dx/(2y+1)$ and $x\omega$. Under Abel–Jacobi pullback they form a basis. At every rational prime the integral Néron invariant differentials pull back to integral forms on the smooth affine locus by the Néron property. At its generic special point $x$ is transcendental and $2y+1$ is a unit. At odd primes the defining quadratic after completing the square has nonsquare odd-degree polynomial, and at 2 the Artin–Schreier relation has a pole of odd order at infinity, hence is irreducible. Consequently an integral pullback $(a+bx)\omega$ requires $a,b$ integral locally. The cotangent lattice is contained in the span of these two forms. This direction gives an **upper** bound for $h_N$.

By the Jacobian period relations the squared top norm in the product-area convention is the Gram determinant for the curve area pairing $(i/2)\int\omega_i\wedge\bar\omega_j$. Indeed normalize the $a$-cycles and apply the Riemann bilinear identities, obtaining $\det\Im\tau$ in both descriptions. On $|x|\le1$ both sheets have $|2y+1|^2\le u+12$. Integrating the two monomials on that disk gives Gram matrix at least $\frac2{u+12}\mathrm{diag}(\pi,\pi/2)$ in positive form order. Hence
\[
              h_{\rm st}(J_u)\le h_N(J_u/\mathbb Q)\le\log(u+12).
\]
For $u=p^e$ the principal moment at $p$ is $e/12$. The lower bound from dJS (1.7) after semistable extension is $\log u/12-2\log(\pi\sqrt2)$, so the stable heights really are unbounded.

For any form of $J_{p^e}$, pass to the isomorphism field (degree at most two since the automorphisms are $\{\pm1\}$), then to full level 15. At a place above $p$, $c_v(A)\log Nv/d\ge\log u/d$. The field has $d\le2D15^{16}$, so (28) follows. For prime $u$ already $S_i\ge\log u/d$ for the simple representative. In a product take the field of §1.3 with these rational models added, adjoining all Hom and their 15-torsion. The endomorphism and Hom ranks are still at most $2g^2$, the combined level cost at most $15^{4g^2}$, so $d\le15^{4g^2}U^{g+2}$ as before and (22) holds. This gives new examples beyond products of elliptics even if one uses only the support version. A general simple surface with large height, small support and no large intrinsic finite direction is outside this conclusion.


### 1.11 R29 via good-prime contact with an order-four graph

**PROVED-FULL [theorem | unchecked | class].** This addresses the rational-invariant family left out by §1.5. Use [R29 §§1.3–1.4](astra63_w20_lane4_r7_r29_noncm_ls_and_laurent_53130.md#L85-L178) with its own letters, in particular $D$ in this subsection is **discriminant weight**, not field degree. Let $p\ge11$ be odd, $4\mid M$, $M\ge16p$, $N=M+1$ and
\[
 \begin{gathered}
 S=4M^p-N^p=S_0 f^2,\quad S_0\text{ squarefree},\qquad
 \lambda=(1+\sqrt{-S/N^p})/2,\qquad F=\mathbb Q(\lambda),\\
 E:y^2=x(x-1)(x-\lambda),\qquad
 D_M=2p\log M-8\log2,\quad D_N=p\log N,\quad D=D_M+D_N=h(j)>159.
 \end{gathered}
\]
Let $P$ be **nontorsion** with $x(P)\in F$. Write $x(kP)=\alpha_k\lambda+\beta_k$ over $\mathbb Q$ and $B_k$ for the positive reduced denominator of $\alpha_k$, including $B_k=1$ if $\alpha_k=0$. Use exactly the good-prime intersection loss of R29,
\[
 G_k=(B_k,f),\quad
 X_k=\sum_{q\nmid2MN}\left(4\bar i_q(kP)-(v_q(B_k)-v_q(f))_+\right)\log q,\qquad
 Z_L=\sum_{k=1}^{L-1}\frac{2(L-k)}{L(L-1)}(\log G_k-X_k).
\]
Here $\bar i_q$ averages formal intersection orders over the two embeddings with $v_q(q)=1$, so $0\le X_k\le4 I_{\rm good}(kP)$ in log units as in R29. For every integer $L\ge2$,
\[
 \boxed{\quad
 \widehat h(P)\ \ge\,
 \frac{D}{2^{52}(L-1)^2}
 \min\left\{1,\left(\frac{\tfrac12\log S-Z_L}{D}\right)^3\right\}.
 \quad}                                                                  \tag{30}
\]
In particular this is the **same** $Z=Z_{48}$ even for $\alpha_k=1$. Taking $L=2$ already suffices for a square-part criterion. Since $Z_L\le\log f$, any fixed $\log S_0\ge\epsilon D$ gives a positive linear slope. The same holds for any fixed deficit $\tfrac12\log S-Z_L\ge\epsilon D$, with neither $M$ nor $N$ precision imposed. For $L=48$ the previous positivity limit before the finite averaging error was $D_M/6-4$ (asymptotically $D/9$). The new threshold is the ceiling $\tfrac12\log S$ (asymptotically $D/6$), with a cubic loss as the deficit tends to zero. This is a quantitative implication, not a proof that a fixed relative deficit always occurs.

**Measuring contact.** For $Q=kP$ use the semilinear involution $\sigma(x,y)=(1-\bar x,i\bar y)$ on complex points of $E$. Write $Q'=\sigma Q$. It respects addition, $\sigma^2=1$ and $\widehat h(Q')=\widehat h(Q)$. For each $q\mid S$ put $a_q=v_q(S)/2$. These are odd primes of good reduction prime to $MN$. At either embedding take
\[
 \nu_q=v_q(x(Q)-\overline{x(Q)})-\min(v_q(x(Q)),0)
                           -\min(v_q(\overline{x(Q)}),0),\qquad
 r_q=\min(a_q,\nu_q),\qquad R=\sum_{q\mid S}r_q\log q .
\]
Use $+\infty$ for the zero difference. The projective depth $\nu_q$ is unchanged on exchanging the embeddings. If $b_q=v_q(B_k)\le\lfloor a_q\rfloor$, the difference $\alpha_k(2\lambda-1)$ gives $r_q\ge a_q-b_q$. If $b_q>\lfloor a_q\rfloor$ and $a_q$ is half-odd-integral, $F$ is ramified at $q$. The two projective reductions coincide even at infinity, giving $\nu_q\ge1/2$. For integral $a_q$ in this last range just use zero. Therefore
\[
             \tfrac12\log S-\log G_k\le R\le\tfrac12\log S<D.
                                                                         \tag{31}
\]
When $R>0$ it is at least $\frac12\log3$, since all depths here are half-integral.

Pass to any common split semistable field containing both points, $\lambda$ and $i$. At a place $w\mid q$ write $e=e(w/q)$, $u=e r_q$. If $u>0$ then modulo $\pi^u$ we have $2\lambda=1$ and the order-four group automorphism
\[
                         \iota(x,y)=(1-x,iy),\qquad \iota^2=[-1].
\]
It is an origin-preserving isomorphism of the smooth elliptic scheme over this quotient ring. The $x$-images of $Q'$ and $\iota Q$ agree projectively modulo $\pi^u$. On the product of the good models the pullback of the diagonal under the Kummer coordinates is the sum of the diagonal and antidiagonal. This follows from the generic double cover by sign and flatness, with no vertical component since $x$ remains a degree-two map on the good fibre. It also holds at a branch point and after reduction to the quotient ring. In a local trivialization the two equations thus have orders summing to at least $u$ (orders clipped at $u$). Consequently for a single sign at $w$ we have
\[
                Q'\equiv\pm\iota Q\pmod{\pi^{t_w}},\qquad
                       t_w=\lceil u/2\rceil .
\]
Write $\psi=\pm\iota$ for the choice at that place. Since $\psi^2=-1$, the **same graph** over this thickening contains both
\[
                        U_1=(Q,Q'),\qquad U_2=(-Q',Q)
\]
and their entire integral span. The sign can vary with the place.

**Length from a thickened graph.** Assume $R>0$ and put $n=4\lceil2^{16}D/R\rceil$. Then $2^{18}D/R\le n\le2^{19}D/R$, $\log n<D$. On $E^2$ use the product principal line $\mathcal M$. At $w$ take the ideal $I$ of the graph over the length-$t_w$ base in the smooth surface model over the DVR. It is a regular immersion of codimension two, cut locally by $\pi^{t_w}$ and a lift of a graph equation. On the graph the conormal is an extension of the trivial line by the trivial line, by the base divisor and the invariant differential of the elliptic quotient. Thus $I^j/I^{j+1}$ has a filtration by $j+1$ copies of the graph structure sheaf. The restriction of $n\mathcal M$ has relative degree $2n$ on that graph. By Riemann–Roch and vanishing of $H^1$ on its fibres, sections of the restriction to the subscheme cut out by $I^h$ have length at most
\[
              \sum_{j<h}2nt_w(j+1)=nt_w h(h+1).
\]
All evaluations in the span factor through this restriction modulo $\pi^{ht_w}$. Thus for $n^2$ independent rows of evaluations the cokernel length is at least
\[
      t_w(hn^2-nh(h+1))\ \ge\ t_w n^3/8,\qquad h=n/2.
\]
Good abelian-scheme lengths scale on the MB extension as in (20). Summing, the left side of (15) is at least $n^3 R/16$, since $t_w\ge e r_q/2$. This gain uses the good reduction geometry, including prime powers.

In fact the length bound improves by $t_w h$ at $h=n/2$. Reduce the restriction target further to $h$ times the graph over the base $\mathcal O_w/\pi^{t_w}$. The map on sections onto this latter target is surjective from the $I^h$-thickening. Indeed on the graded pieces it is projection from $\operatorname{Sym}^j(I/I^2)$ onto the $j$-th power of the ordinary graph conormal over that base. The kernel has a filtration by trivial lines, so after tensoring by $n\mathcal M$ all these kernels have vanishing $H^1$. Both restriction targets therefore have lengths given by their graded sums, the latter length being $2nt_w h=n^2t_w$. On the other hand, over that base the maps $d(X,Y)=Y-\psi X$ and $a(X,Y)=Y+\psi X$ satisfy
\[
 n\mathcal M\simeq d^*\mathcal O(h[0])\otimes a^*\mathcal O(h[0])
\]
by the theorem of the square for the symmetric origin line. Multiplication by the canonical section of $h$ times the graph injects $a^*H^0(\mathcal O(h[0]))$ into the kernel of the last restriction from the surface. Pullback is injective by the section of $a$, and the graph is Cartier. This costs length at least $t_w h$ in the image of a source of length $n^2t_w$. Hence the sharper bound is
\[
                           t_w(n^3/4-n^2/2+n/2).
\]
Only the weaker one is needed below.

**The rotated grid.** Use all $jU_1+lU_2$ with $0\le j,l\le4n$. The grid has no repetitions since a nonzero integral relation would make $(j^2+l^2)Q=0$ by the adjugate. Its generating subgroup is Zariski dense. Otherwise a nonzero integral row would kill both generators after clearing the component group, by $\operatorname{End}_{\overline{\mathbb Q}}E=\mathbb Z$ (the invariant is rational nonintegral). Applying that row to the two vectors again gives a sum of two squares killing $Q$.

If these evaluations lacked full rank there would be a divisor $D_0$ of $n\mathcal M$ through the grid. Intersect its translates by negatives of the half-grid of width $2n$. The intersection contains that whole half-grid of $(2n+1)^2$ points, yet its degree in $n\mathcal M$ is at most $2n^2$ by §1.5. Thus it contains a curve $C$. All translates of $C$ by either of the two half-progressions are components of $D_0$. Each curve has $n\mathcal M$-degree at least $n$ by projection, so there are at most $2n$ such components. Some positive multiple of each generator stabilizes $C$, contradicting density. This also handles $Q'=\pm Q$ and all torsion translates of such relations. One progression alone would require a separate rank-deficient case.

The grid heights are $2(j^2+l^2)\widehat h(Q)\le64n^2\widehat h(Q)$ by cancellation of the two cross terms. The [R6 height calculation](astra63_w20_lane4_r6_hostile_audit_w20_big3_salvage.md#L102-L104) gives $h_{\rm st}(E^2)\le D/4$. Hence $C_{\mathcal M}\le1152D\le nR/32$. Using the full rank selection in (15) with the archimedean overhead of §1.6 gives
\[
           \widehat h(Q)\ge R/(2048n^2)\ge 2^{-49}R^3/D^2 .                 \tag{32}
\]
The last inequality includes $R=0$ by nonnegativity. The proof of (32) only needs the equal heights, the local graph congruences with their stated orders, non-CM and $Q$ nontorsion.

**Recovering the exact loss statistic.** If $\widehat h(Q)<D/2$, the minimum $-D/24$ at the bad places and the archimedean bound $-\log2$ of R6 give $I=I_{\rm good}(Q)<D$. When nonzero, $I\ge(\log3)/4$ by the pole order of the quadratic abscissa in the good model. Use Baker–Petsche on $N'=\lceil64D/I\rceil$ multiples of $Q$. All pair differences retain at least $I$ at the good places, and $\log N'<D$, so $(\frac12\log N'+D/12+16/5)/N'\le D/N'\le I/64$. Hence $\widehat h(Q)\ge I/(16(N')^2)\ge2^{-17}I^3/D^2$. This includes $I=0$ trivially. Put $\delta_k=\tfrac12\log S-\log G_k+X_k$. Since $X_k\le4I$ and $\tfrac12\log S-\log G_k\le R$, either $R\ge\delta_k/2$ or $I\ge\delta_k/8$. Thus
\[
 k^2\widehat h(P)\ge 2^{-52}D
 \min\{1,(\delta_k/D)^3\}.
\]
If $\widehat h(Q)\ge D/2$ this truncated inequality is automatic. Some index attains at least the weighted mean of the deficits, proving (30). No selection of a leading numerator residue at $M$ or $N$ has occurred.

For example the remaining region with $Z_{48}>D_M/6-4$ is now covered whenever $Z_{48}\le\frac12\log S-D/1024$. More precisely, a sequence of nontorsion points of this kind with $\widehat h(P)/D\to0$ must have $\log S_0=o(D)$, $\log(f/G_k)=o(D)$, $X_k=o(D)$ and $R(kP)=o(D)$ for **every fixed** $k$. This conclusion does not claim the existence of such a sequence. At a fixed relative deficit $\eta\le1$ the coefficient $2^{52}(L-1)^2\eta^{-3}$ suffices for $D/\widehat h(P)$, before the [R29 literal point conversion](astra63_w20_lane4_r7_r29_noncm_ls_and_laurent_53130.md#L172-L178). That conversion gives a `Below` multiplier $2^{52}(L-1)^2\eta^{-3}d/45$ on the stated split construction field of degree $d$ and further extensions. This is a point result. A hypothesis on one abscissa is not a torsion theorem or a hypothesis on every generating sublevel.



### 1.12 A period bound for the absolute gap with arbitrary kernels

**PROVED-FULL [theorem | unchecked | class].** Here we obtain the whole printed `HeightGap` assertion in a further unbounded-height regime, with all ranks and all subgroups. The projection used in its proof can cost a full power of height. The proof does not infer `Below` or `Over` with a linear multiplier from this gap.

Let $A/F$ be geometrically isogenous to a product of non-CM elliptics. Choose a field $k/F$ of absolute degree $d\le V^{1/16}$ over which all geometric endomorphisms are defined, with pairwise nonisogenous non-CM representatives $E_i/k$ and a $k$-isogeny. Such data always exist with $d\le D3^{g^4}$ by taking the endomorphism field and actual simple subvarieties. In this section set $H_i^*=1+h(j(E_i))$. Assume

* for **every** elliptic $k$-isogenous representative of each occurring type, (A5) holds with the local data taken over $k$, and
* $\max H_i^*\le V\min H_i^*$.

Then `HeightGap` holds for every embedding with $B_{\rm A4}$. In particular this is unconditional on **arbitrary geometric quotients of one non-CM elliptic power with integral $j$**, and more generally with at most $U-1$ potential multiplicative places over the stated $k$, with no restriction on their orders. For one type the comparison of different heights is empty. For varying representatives, integrality and the set of potential multiplicative places over $k$ are invariant under isogeny. One may count places over a bounded common field containing the original invariant and $k$, since the number can only drop on passage downwards. No bound on the original kernel, the image index or the height is made. The more precise inequality (36) below keeps track of unequal heights.

**A joint order.** For $s$ distinct $k$-representatives $C_i$ of different non-CM types let $T=\max_i(1+h(j(C_i)))$. Use integral period bases at a single complex embedding to identify $T_\ell C_i$ with $\mathbb Z_\ell^2$ by torsion comparison. Let $\mathcal O$ be the closed $\widehat{\mathbb Z}$-span of the simultaneous $G_k$-matrices in $\mathcal A=\prod_{i=1}^s M_2(\widehat{\mathbb Z})$. For each positive integer $q$ put $\mathcal O_q=\mathcal O+q\mathcal A$. Then
\[
                [\mathcal A:\mathcal O_q]^{1/(2s)}\le V T .               \tag{33}
\]
This is an **additive order index**, distinct from the adelic group index of §1.4. It controls congruences between different types too. The finite-level version suffices.

Indeed, in $X=\prod C_i^2$ identify the pair of period coordinates in each block with the two columns of a matrix. The sublattice $\Lambda_q$ corresponding to $\mathcal O_q$ contains $q$ times the full period lattice and is $G_k$-stable on finite torsion because left multiplication preserves the order. Thus there is a $k$-cover $f:Y\to X$ of index $I=[\mathcal A:\mathcal O_q]$ with this period image. Explicitly quotient $X$ by $(q^{-1}\Lambda_q)/\Lambda_X$ and use $[q]$ to map out. Take reduced bases $(\omega_i,\omega_i\tau_i)$ of the complex periods, and use these bases in the matrix identifications. Changing bases conjugates the order, preserving its index. The period vector $\Omega$ consisting of these pairs belongs to $\Lambda_q$ since it is the simultaneous identity matrix. Its smallest abelian subvariety in $Y$ is $Y$ itself. Otherwise its image in $X$ would satisfy an integral row relation on one pair by complete reducibility and non-CM, impossible for a period basis.

Write $a=2s$, $Y_0=2dT$, $y_i=\Im\tau_i$. In origin polarization the lengths squared of a basis are $1/y_i,|\tau_i|^2/y_i$. We have $\sqrt3/2\le y_i\le Y_0$ by §1.2, and $|\tau_i|^2\le 2y_i^2$. Pull back the product of the origin lines with coefficients
$\lceil Y_0 y_i\rceil,\lceil Y_0/y_i\rceil$
to a polarization $L$ on $Y$. Then
\[
 \|\Omega\|_L^2\le6sY_0,\qquad
 \deg_LY\ge I\,Y_0^a,\qquad
 h_{\rm st}(Y)\le 4s T+\tfrac12\log I.
\]
Use [Gaudron–Rémond, period theorem 1.3 on p. 3, §2.3 on p. 7 and §6.10.2 on p. 25](https://arxiv.org/abs/1105.1230v1). Here the period subvariety is the whole variety, defined over $k$, so the bound is
\[
 (\deg_L Y)^{1/a}\le195a^{2a+9}d\,\|\Omega\|_L^2
              \max(1,h_{\rm st}(Y),\log(d\|\Omega\|_L^2)).
\]
With $x=I^{1/a}$ and $C=2^{16}a^{2a+12}d^2$ this gives $x\le C(T+\log x)$ using $\log(12sd^2T)\le32sdT$. If $x>2CT$, then $x/2\le C\sqrt x$. Thus $x\le4C^2T\le VT$. This proves (33) without assuming an effective open-image theorem.

**Balancing the two columns.** Now let $B$ be an actual positive-dimensional connected abelian subvariety of $A$ over $k$, with types of multiplicities $m_1\ge\cdots\ge m_s>0$ and $b=\sum m_i$. Use any $k$-isogeny to identify its rational periods with the rational periods of $\prod E_i^{m_i}$, writing $\Lambda$ for its integral period lattice in these coordinates. For any choice of $k$-isogenous target elliptics $C_i$ use their integral period lattices in the same rational spaces and define $M_i$ by the two column projections as in §1.4. The integer
\[
                R=[\bigoplus_i(M_i\oplus M_i):\Lambda]
\]
has a minimum over these choices. Use a minimizing tuple. Such changes of target can be made prime by prime. A commensurable lattice stable at finite level corresponds after scalar multiplication to a $k$-rational torsion quotient, and a scalar change does not change $R$.

At a prime $\ell$ reduce each projection of $\Lambda$ modulo $\ell$ in $(M_i/\ell M_i)^2$, giving $W_i$. The sum of its two coordinate projections is $M_i/\ell M_i$. Every nonzero linear combination of the two rows of $W_i$ has image of dimension at least $m_i/2$. To prove this, make the combination the second projection, of rank $u$. If $u<m_i/2$, the action of $G_k$ on the two period coordinates preserves the first line modulo $\ell$. Indeed a matrix with nonzero lower left entry would force the first projected space into the second by stability of $W_i$, contradicting spanning. Thus replacing the second period basis vector by $\ell$ times itself gives a stable adjacent lattice, an allowed change of target. The new $M_i$ is the sum of the former first projection and $\ell^{-1}$ times the second, enlarging $M_i$ by index $\ell^u$. The ambient two-column lattice then changes volume by $\ell^{m_i-2u}$ in index units, so $R$ is multiplied by $\ell^{2u-m_i}<1$. This proves the assertion.

For **any** linear subspace $U_0\subset M_2(\mathbb F_\ell)$,
\[
                \dim\langle U_0W_i\rangle\ge (m_i/2)\dim U_0.            \tag{34}
\]
Filter by first-row projection and its kernel supported in the second row. A row space of dimension 0, 1 or 2 gives respectively at least $0,m_i/2,m_i$ independent vectors in its output coordinate. The kernel contributes in the kernel of the first output projection, so these lower bounds add. This simple filtration avoids any semisimplicity assertion in residue characteristic.

**Adding the indices.** Choose $q$ killing the quotient in $R$ so that $\mathcal O_q$ acts on $\Lambda$ at all finite primes. Let $I_j$ be the index of the projection of this order to the first $j$ blocks, $I_0=1$. In block $i$ let $D_i$ be the image of elements of the order zero on the earlier blocks. Its index in the matrix ring is $I_i/I_{i-1}$. In the same fashion let $N_i'$ be the image in block $i$ of vectors of $\Lambda$ zero on the earlier blocks. Its index in $M_i^2$ contributes multiplicatively to $R$.

For any full sublattice $D\subset Z$ of $\mathbb Z_\ell$-lattices write $D[j]$ for the reduction of $\ell^{-j}D\cap Z$ in $Z/\ell Z$. The sum for $j\ge0$ of the codimensions is the index valuation by Smith form. The span of $D_i[j]W_i$ lies in $N_i'[j]$, by applying matrices zero on the earlier blocks to lifts of the projected vectors. Hence (34) and summation over primes give, with $m_{s+1}=0$ and $T_i=1+h(j(C_i))$,
\[
 \begin{split}
 R &\le\prod_{i=1}^s(I_i/I_{i-1})^{m_i/2}
     =\prod_{i=1}^s I_i^{(m_i-m_{i+1})/2}\\
   &\le\prod_{i=1}^s\left(V\max_{j\le i}T_j\right)^{i(m_i-m_{i+1})}
    \le (V\max T_j)^b.                                                   \tag{35}
 \end{split}
\]
The prefix bounds follow from (33) applied to the projected orders, themselves the orders at level $q$ for the projected tuples.

**A cheap direction on the actual cyclic closure.** Use bases of $M_i$ and the corresponding origin height on $C_i$. In these rational product coordinates the polarization of the restricted embedding is represented by positive symmetric rational matrices $P_i$. The alternating form is integral on $\Lambda$. Its determinant in a lattice basis is $(R\prod\det P_i)^2$, hence $\prod\det(P_i^{-1})\le R$. Every integral row in these multiplicity bases gives a map $B\to C_i$ since it respects periods. It is over $k$ by the full Hom property. The squared norm is $u P_i^{-1}u^t$ as in (7), also for rational identifications by clearing denominators. Let $K_i$ be the least cost in block $i$. Minkowski gives $K_i\le m_i\det(P_i^{-1})^{1/m_i}$. Thus
\[
              \max_i\frac{T_i}{K_i}
       \ \ge\ \frac{(\prod T_i^{m_i})^{1/b}}{gV\max_i T_i}.
\]

For a nontorsion $P\in A(F)$ take $B$ to be its connected cyclic closure as in §1.8. A simple flag over $k$ and (5) give torsion order at most $V^{9g}$ on every quotient, using the hypothesis on **all** $k$-representatives. Thus for some $r\le V^{9g}$, $rP$ generates a dense group in $B$. Every nonzero row there takes $rP$ to a nontorsion point. Applying (5) to the best ratio gives
\[
              h_A(P)\ge V^{-23-18g}
                \frac{(\prod T_i^{m_i})^{1/b}}{\max T_i}.                \tag{36}
\]
In particular no joint short basis on the full $A$ is needed.

The heights of two $k$-isogenous elliptics in the same type satisfy $H_i^*/V\le T_i\le VH_i^*$. Indeed [Gaudron–Rémond, elliptic Thm 1.4](https://arxiv.org/abs/1105.1230v1) gives an isogeny of degree $\le10^{13}d^2\max(1,h_{\rm st}(E_i),\log d)^2$. Use (4), the isogeny height inequality and $h_{\rm st}(E_i)\le2H_i^*$ to bound $T_i$ by $2^{12}d H_i^*$, and exchange the sources. Thus under the comparison hypothesis the ratio in (36) is at least $V^{-3}$. Taking $G=V^{26+18g}$ and $T_0=V^{9g}$ in the gap and packing part of (1) proves the assertion. Even without comparison, the torsion count is unchanged. Formula (36) exhibits the remaining loss for disparate heights. It says nothing about a linear-in-height generating-set bound by itself.



<a id="kodaira-audit"></a>

### 1.13 Independent audit of Seat 5, with corrections

The later input is [Carbon Ultra B Seat 5](carbon_w20_ultrab_seat5_noncm_ls_diffuse_poles_and_surfaces.md), SHA-256 `a2ddf031da7d19b2a015e9cdb21dc90741f22b330042dc274504ec85c6bf3486`. I separate the statements that survive from steps that need a different proof.

**Theorem 1.1, conclusion verified [theorem | independent_audit | class].** [Lines 27–38](carbon_w20_ultrab_seat5_noncm_ls_diffuse_poles_and_surfaces.md#L27-L38). Use the actual elliptic model over the actual point field $L$ of degree $d\le V^{1/16}$. Write $H=h(j)$, $X=1+H$, $\mathcal S$ for the split multiplicative places, $D_{\rm ns}$ for the normalized log minimal discriminant away from $\mathcal S$, and put
\[
 M^+=\max\{1+J,D_{\rm ns},\max_{w\in\mathcal S}d_w,
                    \sum_{w\in\mathcal S}d_w/n_w^2\},\qquad
                       X\le U M^+.                                        \tag{A5+}
\]
Here $d_w=n_w\log Nw/d$ at split poles. The field is taken **before** full level. Neither the set of split poles nor $D_{\rm ns}$ is invariant under an arbitrary extension at this step. The following proof also works with $4U$ in place of $U$ and with $X+D_{\rm ns}$ in place of $X$ in (5).

Apply $[12]$ to the small points. At good places, nonsplit multiplicative places and additive places the rational component group has exponent dividing 12, by the Kodaira table (nonsplit $I_n$ has at most two rational components, and additive types at most four). Consequently all nonzero differences of the images are on the smooth identity component there. For the origin divisor the minimal-equation local formula on that component is the nonnegative intersection plus $v(\Delta_{\min})/12$ in discrete units. This follows from the Néron local height formula, e.g. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, VI §4, with local normalization fixed by the logarithmic singularity at the origin. In particular wild excess is retained. The bound loses at most 144 original points per image. At a split pole use the usual nonnegative intersection and diagonal-included circle discrepancy $\mathcal D_w$. For $N=V^8$ distinct images $R_i$ we get
\[
 \begin{split}
 4\max_i\widehat h(R_i)&+
  (\tfrac12\log N+H/12+16/5)/N\\
 &\ge (1-1/N)D_{\rm ns}/12+\mathcal D_\infty+
                \sum_{w\in\mathcal S}\frac{[L_w:\mathbb Q_p]}d\,\mathcal D_w .
 \end{split}                                                             \tag{37}
\]
Here $\mathcal D_\infty$ includes the archimedean weights. This uses [Baker–Petsche, Prop. 4 and (30)](https://arxiv.org/abs/math/0507228v1) locally and the pair identity. Only the split and infinite diagonals cost $H/12N$ or less. The omitted nonsplit diagonal is already in $1-1/N$.

Take $X_+=X+D_{\rm ns}$. From $6\cdot144 N$ original points of height $\le X_+V^{-3}$ we can choose the $N$ images with the winning sector of §1.2 if needed. The right side of (37) is at least $M^+/(10^4d)$, since at split places the integer mode $n_w$ is available over $L$ itself. The left side is $<X_+/V^2$, impossible as $X_+\le(4U+1)M^+$. Taking multiples costs $(864V^8)^2$, absorbed by $V^{18}$. Thus
\[
       \#E(L)_{\rm tors}\le V^9,\qquad
       \widehat h(Q)\ge X_+ V^{-21}\quad(Q\text{ nontorsion}).            \tag{38}
\]
This gives Theorem 1.1 by the rest of §1.2. For an **actual curve** $E/F$, with (A5+) on $E/F$ itself, one does not have to replace it by a short model with a different twist. Directly $W_E\le D(H+D_{\rm ns})$ and $h_N(E/F)\le 2X_+$ by the same modular formula as §1.2 with the original minimal discriminant. Every archived polarization has positive integral degree. Thus (38) and (1) suffice with $B_{\rm A4}$.

**Correction at residue characteristic two.** [Line 36](carbon_w20_ultrab_seat5_noncm_ls_diffuse_poles_and_surfaces.md#L36) must use the actual Kodaira subscript in $I_m^*$, not set it equal to $-v(j)$. For the very short model used there, $j=448$, $a=7/20$, PARI gives $I_3^*$ at 2, $v_2(j)=6$, $v_2(\Delta_{\min})=12$, conductor exponent 5. This is potentially good. There can also be potentially multiplicative additive reduction which stays multiplicative on passage to semistable level. With the actual subscript the fork corrections $1/2,(m+4)/8,(m+4)/8$ are correct, from the diagonal entries of the inverse finite $D_{m+4}$ matrix after deleting the identity node. The class pair computation gives the stated lower bound, since the wild term is added to *every* pair and the identity coset has extra $1/2$ before the diagonal subtraction. For the fixed additive types the nonidentity corrections are at most the tame discriminant divided by 12, and the equal-coset share is at least $1/4$. For nonsplit $I_n$, opposite classes cost $-n/24$, equal classes pay $n/12$, opposite probability at most $1/2$. Hence the weaker floor $1/192$ minus the diagonal is valid. Formula (37) bypasses all fork indexing and any global short-discriminant bound.

**Theorem 1.2 [implication | independent_audit | class] with threshold guards.** [Lines 40–46](carbon_w20_ultrab_seat5_noncm_ls_diffuse_poles_and_surfaces.md#L40-L46).

* The four necessary conditions in part 1 hold. If $X>R\max\{1+J,\max d,\sum d/n^2\}$ then the finite mass is $>(1-1/R)X$, the small-order part $n<\sqrt{R/2}$ has mass $<X/2$, and dividing by the single-place bound gives the two place counts there. Cauchy gives the stated radical bound. These are necessary conditions, not an equivalence. Bounded multiplicity $n\le K$ on half the finite mass gives the explicit sufficient threshold $1+2K^2$. An arbitrarily large unspecified fixed $K$ need not fit a prescribed $U$. For $n=1$ everywhere, 2 suffices.
* For part 2, $j=1/B_0$ on the stated $M\ge3U$ distinct dyadic-window primes with common exponent $n\ge\sqrt{2U}$ fails (A5). Indeed $J=0$, $\max d_w/H\le2/M$ and $\sum d_w/n^2=H/n^2$. At $p\mid1728B_0-1$, $k=4q+r$, $1\le r\le4$, the indicated scaling gives minimal order $12-3r$ because it is integral of discriminant order below 12. These primes are at least 5. Odd $k$ forces bad additive reduction for any twist, by the invariant involving $c_6$. The fourth-power-free part $C_4=\prod p^{k\bmod4}$ gives $D_{\rm ns}\ge\log C_4$, and **not** in general $3\log C_4$ by that local calculation. At $r=3$ the ratio to $r$ is 1. The stated $C_4\ge B_0^{1/(3U)}$ therefore suffices for (38) with $4U$ here. For the exact (A5+) with $U$ one can require $\log C_4\ge(1+H)/U$. The example $385^3$ checks scaling and mass only, since its three primes do not meet $M\ge3U$.
* **Unconditional strict separation [theorem | unchecked | class].** Choose all the primes in this window congruent to $2\bmod3$, possible in arbitrary finite number by the prime number theorem in progressions. At each such prime $a\equiv-1$, the reduction is $y^2=(x+1)^2(x-2)$, and the two tangents require $\sqrt{-3}$. Thus all these poles are nonsplit, $D_{\rm ns}\ge H$, and (A5+) holds over $\mathbb Q$ on the specified model with no fourth-power-free test. This is a separation at the actual large threshold.
* For part 3 let $\mathfrak n$ be the normalized log conductor. Ogg's formula $f=v(\Delta_{\min})+1-\#\{\text{geometric components of the minimal regular fibre}\}$ gives, including at 2 and 3,
\[
                  \mathfrak n\le D_{\rm ns}+\sqrt{H M^+}.                \tag{39}
\]
At split fibres use $f=1$ and Cauchy. For the prescribed short models $D_{\rm ns}\le101 X$. To see the denominator detail, at integral $a$ the local minimal discriminant order is at most that of $-1728a^2(a+1)$. The positive part on these places totals at most $\log1728+2h(a)+h(a+1)$. At an $a$-pole of order $b$, scaling by valuation $-\lceil b/4\rceil$ suffices for integrality. The resulting discriminant order is at most $v(1728)+9$ there. Using $h(a)\le2H+\log3456$ crudely for all terms would waste constants at small $H$. Instead use $h(a)\le H+\log1729$ by the projective fractional linear transformation and $h(a+1)\le h(a)+\log2$. Together these give the single bound $\log1728+12(H+\log1729)+\log2<101X$. Thus $\mathfrak n\le(1+\sqrt{101})\sqrt{XM^+}<12\sqrt{XM^+}$, stronger than the proposed 25. This proves `CS-Sharp` when $\mathfrak n>0$. Use the cross-multiplied version at zero conductor height.

**Corollary 1.3, corrected quantitative implication [implication | unchecked | class].** The large-height sentence at [line 49](carbon_w20_ultrab_seat5_noncm_ls_diffuse_poles_and_surfaces.md#L49) needs an archimedean split. Write $W_0$ for the normalized log minimal discriminant and suppose $W_0\le\kappa\mathfrak n+c$, $c=\kappa d_L+C_\kappa$, with the notation of that line. For **any** elliptic model, including twists,
\[
     \frac{1+H}{M^+}\le \max\{4(c+1),16\kappa^2\}.                         \tag{40}
\]
Indeed if $M^+\ge X/4$ or $X\le4(c+1)$ this is immediate. Otherwise $W_0\ge H-J>3X/4$, so $\mathfrak n>X/(2\kappa)$. By (39) and $M^+<X$, $\mathfrak n\le2\sqrt{XM^+}$. This proves (40) including the case $\mathfrak n=0$. If the right side of (40) is at most $4U$, the three clauses follow on the actual curve, and for Theorem 1.1 products when applied over its actual Hom field with its kernel or height condition. In particular this works over $\mathbb Q$ under that explicit numerical version of Szpiro. No assertion that arbitrary conjectural constants fit a specified integer follows merely from their finiteness. A twist of the chosen short curve need not have trivial Hom field, even over $\mathbb Q$. The direct curve argument avoids this issue.

**Theorem 1.4, scope [implication | independent_audit | class].** The nonnegative Fourier truncation ceiling in [lines 51–55](carbon_w20_ultrab_seat5_noncm_ls_diffuse_poles_and_surfaces.md#L51-L55) is valid for the Bernoulli part with its diagonal removed, using the stated $4\overline{L^2}$ upper comparison. Use $N\ge2$ for strict negativity in the short window. For a raw nonnegative weighted average of individual $B(l)$ divided by its squared-multiplier cost the sharp ceiling is $H/(12p^2)$, attained by $l=p$, **not** $H/(24p^2)$. The factor 24 belongs to that pair comparison. Neither ceiling yields a fixed positive relative slope. Formal intersections are a different quantity, and §1.5 uses a good-place congruence. This correction leaves the bad-place obstruction intact.



### 1.14 Seat 5 mixed and bounded-source results

**Lemma 2.0 and Theorem 2.1 verified [implication | independent_audit | universal].** The [filtration in lines 65–67](carbon_w20_ultrab_seat5_noncm_ls_diffuse_poles_and_surfaces.md#L65-L67) uses the actual quotient $B_i/B_{i-1}$, retaining the finite-subgroup guard. Restricting the adelic image from $F_i$ to $L$ costs at most $[L:F_i]$. Apply §1.4 to each quotient of the torsion filtration, with factor 1 for a zero quotient. This proves the product bound with no disjointness hypothesis. It is the **individual** indices that suffice here, in contrast to separating arbitrary non-CM-to-non-CM glue by four matrix units.

For [lines 69–74](carbon_w20_ultrab_seat5_noncm_ls_diffuse_poles_and_surfaces.md#L69-L74), write $C=|\ker\mu|$ and $e$ for its exponent. Factoring $[e]$ gives $\nu:A\to A_1\times A_2$ with both composites $[e]$. The chart restriction and the exact height identity
\[
               h_1(\nu_1 P)+h_2(\nu_2 P)=e^2 h_A(P)
\]
follow by base change of the charts and vanishing of the cross polarization. The two subvarieties are preserved by each $F$-endomorphism, by rational decomposition and connectedness. Thus $\nu_i$ intertwines with the actual restrictions, since the maps agree after composing with the surjection $\mu$. A generating set maps to a generating set with the same witness, by inverse images of opens under $\nu_i$. This includes a generating singleton. A proper sublevel inclusion also preserves generation upwards.

Isogeny over $F$ gives the union of bad supports. The original differential-lattice bound follows by pulling back along both maps. For example $\mu^*$ on Néron top lattices has index norm at most $e^{gD}$ by the composite, and archimedean top norm scales by $\sqrt C$. This gives $h_N(A)\le h_N(A_1)+h_N(A_2)+g\log e$, and the stable version follows over a common semistable extension. With $B_i\ge1$ as there the gap is $1/G$, $G=e^2\max B_i$, and torsion is bounded by $(e^{2g}/C)B_1 B_2$ using the kernel of $\nu$. For a generating set of height at most $t$, $\max(1,h_N(A))\le2Gt+g\log e\le(2+g\log e)Gt$. Here $Gt\ge1$. For a **singleton** the analogous bound also controls the stable threshold and the bad support, using `Below` on both singletons. One does not need the bad support of an arbitrary nonsingleton set from the two `Over` clauses. Apply the minima and packing arguments of §1.1 with this distinction. The proposed $16g C^{2g+4}B_1B_2$ suffices, without doubling the rank. Finally each factor map of any $\phi_0$ into $A$ has zero rational projection onto the other factor, so its image lies in the given subvariety by connectedness. The resulting two endomorphisms are unique and isogenies, proving $C\mid\deg\phi_0$.

**Theorem 2.2 verified with its displayed hypotheses [theorem | independent_audit | class].** [Regime A](carbon_w20_ultrab_seat5_noncm_ls_diffuse_poles_and_surfaces.md#L78) is exactly a case of §1.3. Alternatively one first bounds the two stable heights via (3) on the small sources, then uses (3) on their product and the divisibility just proved. In [Regime B, line 79](carbon_w20_ultrab_seat5_noncm_ls_diffuse_poles_and_surfaces.md#L79), impose (A5+) over the **non-CM Hom field** $L_{\rm non}$ on the indicated models and retain the stated bound $U$ on the map out of the non-CM block. Apply (38) there and finish §1.2 with the original, larger $g$ in all budgets. It would be incorrect to move (A5+) freely to the later CM compositum. The latter is used only for the finite subgroup. Its degree is $\le U^{g+2}$ by the rank estimates in §§1.2–1.3. The CM action there is abelian on torsion, so Lemma 2.0 gives
\[
             C\le U^{4g(g+3)}\le V.
\]
The all-CM theorem with its §1.3 analytic input has coefficient $\le V$, and the non-CM coefficient is $\le V^{100g}$. Theorem 2.1 therefore gives $B_{\rm mix}$ or less. No independent estimate of the preliminary CM ramification is needed. The mixed kernel in this statement is unrestricted as an input and bounded as a conclusion. The statement is not a closure for all unbounded non-CM products.

**Theorem 2.3, statement recovered by a different proof [theorem | unchecked | class].** [Lines 81–88](carbon_w20_ultrab_seat5_noncm_ls_diffuse_poles_and_surfaces.md#L81-L88). The Minkowski calculations do work in the actual orders. In RM the box volume is $4\sqrt{2\Delta}\sqrt{N(\alpha_c)}$ against covolume $\sqrt\Delta$. In the real matrix coordinates where Rosati is transpose, a Euclidean four-ball of radius $4\operatorname{covol}(\mathcal O)^{1/4}$ has volume $128\pi^2\operatorname{covol}(\mathcal O)$, greater than the required $16\operatorname{covol}(\mathcal O)/\det S_c$ after the indicated linear change. The operator norm is at most the Frobenius norm. These comparisons use the discriminant and covolume of the **actual** order. This does not supply the missing uniform numerical bounds in the proposed proof. Also a basis normalized only over the generic field need not work integrally at the primes in question, and a bad prime downstairs can ramify in the original $F_0/F$ before any Hom extension. Bounded extension degree alone does not bound this support. I do not promote that argument.

Here is a height lemma avoiding these issues. For any smooth hyperelliptic curve $C:y^2=f(x)$ of genus $a\ge1$ over a number field, of degree $2a+1$ or $2a+2$, let $h(f)$ be the absolute logarithmic **projective** height of all the coefficients. Then
\[
 h_{\rm st}(\operatorname{Jac}C)
   \le \frac a2 h(f)+a\log2+\frac a2\log\frac{2(2a+3)}{\pi}
                                      +\frac12\log(a!).                  \tag{41}
\]
At each finite place use the basis $x^j\omega$, $0\le j<a$, $\omega=dx/(2y)$. Let $m_v$ be the least coefficient valuation. Over an unramified extension choose $a$ integral $b$ with distinct residues and $v(f(b))=m_v$ by avoiding the roots of the primitive reduction. Enlarge further for $\lambda^2=f(b)$, a base point of $C$ and semistable reduction, scaling valuations consistently. A smooth chart testing the Jacobian differential at $t=z=0$ is
\[
  x=b+4t,\quad y=\lambda(1+2z),\qquad
                   z^2+z=\frac{f(b+4t)/f(b)-1}{4}.
\]
The right side is integral and the derivative in $z$ is 1 there, also at 2. Compose the generic map with Abel–Jacobi and extend on the smooth neighborhood by the Néron property. The pullback of $\omega$ at the test section is $2\,dt/\lambda$. Thus the coefficients of each integral invariant differential have valuations at least $m_v/2-v(2)$ by the unit Vandermonde. Testing after further extension is legitimate by stability of the semistable lattice. Equivalently these are inclusions of the Néron cotangent lattice in the stated scaled coefficient lattice. They bound the finite contribution from above.

At infinity put $M_\sigma=\max |f_j|_\sigma$. Both sheets over the unit disk have $|y|^2\le(2a+3)M_\sigma$. As in §1.10 the squared top norm is at least the determinant of the diagonal matrix with entries $\pi/(2(2a+3)(j+1)M_\sigma)$. Adding minus half its log and the finite bound gives (41) by the projective height formula. Rescaling $f$ changes neither side. This also proves the required upper bound if an affine tuple height was intended.

For the genus-two source this is $\le h(f)+4$. Given $[F_0:F]\le U_2=(2D)^{2^{24}}$ and $h(f)\le U_2$ as at line 82, adjoin the full Hom and endomorphism fields and level 15 over $F_0$. The ranks for any dimension-two object are at most 16 by homology, so one may take absolute degree $\le D U_2 3^{512}15^{16}\le V$. Rational inversion supplies all maps. Equation (22) is automatic for this simple representative. Sections 1.7–1.8 prove all three clauses for arbitrary twists, polarizations and kernels with (21). The proof actually needs no RM/QM classification or coefficient bound on an order. It works for every simple higher-genus hyperelliptic Jacobian satisfying the analogous budgets from (41) as well.



<a id="good-diagonal"></a>

### 1.15 A good-reduction diagonal test through arbitrary kernels

**PROVED-FULL [theorem | unchecked | class].** A relative intersection can supply the positive term that the single-fibre slope in (15) lacks. The local hypothesis below involves only reductions of varieties and homomorphisms. There is no hypothesis on a point or on its field of abscissae.

Use the semistable field and full Hom assumptions of §1.8, now with $d=[k:\mathbb Q]\le V^{1/16}$. Use any one $k$-model $Y_i$ per geometric simple type. Choose for that type an embedding $\tau:k\hookrightarrow\overline{\mathbb Q}$, allowed to vary with the type, and set $k_\tau=k\,\tau(k)$. At a finite place $w$ of $k_\tau$ suppose the two maps $k\to k_\tau$ give the same place $v$ on $k$ and induce the same map of residue fields. If $Y_i$ has good reduction there, we have a natural identification
\[
             \iota_w:\ (Y_i^\tau)_{\bar w}\ \simeq\ (Y_i)_{\bar w}
\]
by reduction from the same good model over $k_v$. Count $w$ only if
\[
 \boxed{\quad \text{there is no }u\in\operatorname{Hom}^0_{\overline{\mathbb Q}}
      (Y_i,Y_i^\tau)\ \text{with}\ \iota_w\bar u=1.\quad}                 \tag{42}
\]
Here a bar is specialization after any further extension defining $u$. This does not depend on the choice of a prolongation because the whole geometric Hom space is tested. Specialization of an isogeny remains invertible in rational Hom, including in residue characteristics dividing its degree, by specializing a scalar reverse. The test is automatic for geometrically nonisogenous conjugates. It can also hold for **isomorphic** conjugates. This will be crucial below.

Let $G_i$ be any sum of $\log Nw/[k_\tau:\mathbb Q]$ over such places for that *one* embedding, with zero allowed. Put
\[
 \begin{split}
 A_i^{\rm loc}&=\max\left(1+S_i,\,
       \max_{v:\ r_v(Y_i)>0}c_v(A)\frac{\log Nv}{d},\ G_i\right),\\
 m&=16g,\qquad \alpha=2^{20}m^6,\qquad B_{\rm diag}=V^{4\alpha}.
 \end{split}
\]
If individually
\[
                        h_{\rm st}(Y_i)\le V A_i^{\rm loc},               \tag{43}
\]
then all three literal assertions for $A/F$ hold with $B_{\rm diag}$. The same theorem applies simultaneously to products of the classes below, to the CM classes of §1.3 with the explicit analytic input there, and to the support and focus classes, with arbitrary isogeny kernels. For focus the first Smith factor is still measured on the actual $A$. In the good-place test no kernel or index bound appears.

**Local estimate.** Let $B$ be a positive-dimensional subquotient of $A$ over $k$. Use a symmetric ample line on $B$, its Zarhin product $Z=Z(B)$ with principal line $M_Z$, and
\[
                      X=Z\times Z^\tau,\qquad
                      M=M_Z\boxtimes M_Z^\tau .
\]
Work over a common field $K$ containing $k_\tau$ and all geometric endomorphisms of $X$. We may take $[K:\mathbb Q]\le d^2 3^{16m^4}\le V$. Every abelian subvariety of $X$ is over $K$, by rational idempotents. At a place $w$ as above where $B$ is good, both $Z$ and $Z^\tau$ have good reduction. Their special fibres are identified by $\iota_w^Z$ including the polarizations, since every construction on $B$ is conjugated together with $B$. Use identifications on the abelian schemes and their homomorphisms, which commute with good base change. The reductions of $(P,P^\tau)$ for $P\in Z(k)$ lie on this graph. This last assertion uses the equality of residue maps on the point field $k$.

Let $Y\subset X$ be a connected abelian subvariety, $a=\dim Y>0$, and $L=M|_Y$. Suppose the map of special fibres
\[
          f=\operatorname{pr}_1-\iota_w^Z\operatorname{pr}_2:
                              Y_{\bar w}\longrightarrow Z_{\bar w}
\]
has positive rank $r=\dim\operatorname{im} f$. Here and below the projections on $Y$ include the inclusion, specialized as a morphism. At a good place of $X$, $Y$ is good by the Tate criterion. Its inclusion need only have finite kernel on the special fibre, as is also seen by specializing a rational retraction. Degrees are computed with the specialized ample line. Denote the reduced kernel by $H$. By the parallelogram law of line bundles $f^*M_Z\le 2L$ in nef order. Thus
\[
 \deg_L H\ \le\ (L^{a-r}(f^*M_Z)^r|_{Y_{\bar w}})
                         \ \le\ 2^r\deg_L Y .                             \tag{44}
\]
Indeed the middle intersection is the degree of the image times the $L$-degree of the scheme kernel, by flatness onto the image and the projection formula. Reduction can only decrease the kernel degree. This handles inseparability as well as disconnected kernels.

Let $n=V^{12}$ and $R=n^a\chi(L)$. For $R$ independent rows of $nL$ evaluations reducing into $H$, at each prime of $K$ over $w$ the good-model evaluation cokernel has length at least
\[
                                  nR/(64a).                               \tag{45}
\]
To verify this one may split the components by unramified extension. Over a perfect residue field the reduced kernel is a disjoint union of smooth translates of an abelian subvariety. Its ideal $I$ in the good model is a regular immersion ideal of codimension $r+1$. The conormal is an extension of trivial bundles of ranks $r$ and 1, by the ordinary conormal of the translates in the abelian special fibre and the base uniformizer. Its symmetric powers have filtrations with the indicated total number of trivial factors. At $h=\lfloor n/(16a)\rfloor$, the length of the image modulo $\pi^h$ is at most the section length on the subscheme cut out by $I^h$, hence at most
\[
 \sum_{j<h}\binom{j+r}{r}\frac{n^{a-r}\deg_L H}{(a-r)!}
 \le \binom{h+r}{r+1} R (2a/n)^r
 \le hR\,\big(2a(h+r)/n\big)^r\le hR/2 .
\]
Use (44), Riemann–Roch on every translate (degree one on a point), $r\le a$ and $n\ge32a^2$. The target modulo $\pi^h$ has length $hR$, giving (45). The estimate was made over $K$ before the auxiliary MB extension, so lengths scale as in (20).

**Why the difference has positive rank.** Suppose $B$ has type $i$ and choose a nonzero $k$-map $p:B\to Y_i$. This is surjective. If the projection $Y\to B$ onto the **first** $B$ axis of $Z$ is surjective, write $u_1,u_2$ for the maps of $Y$ to $Y_i,Y_i^\tau$ using $p$ and $p^\tau$ on the corresponding axes. If $f=0$, compatibility of specializations gives $\bar u_1=\iota_w\bar u_2$. Compose with the specialization of a rational right inverse of $u_1$, supplied by complete reducibility. This contradicts (42). There is no need to control the degree of the right inverse. Other types of $B$, even when permuted by $\tau$, cannot cancel the chosen direction in this test.

**Global bound on selections.** Write $A_B^{\rm loc}$ for the largest $A_i^{\rm loc}$ among the types of $B$. For every $Y$ in this construction,
\[
                    h_{\rm st}(Y)\le V^2 A_B^{\rm loc}
\]
by the proof of (24) with dimension bound $m$, since the representatives and their conjugates have the same stable heights. In particular $C_L\le V^3 A_B^{\rm loc}$ for $\deg_{nL}Y\le b_0=m! n^m$. Suppose the maximum is $G_i>2$, and $S_B<G_i/2$. The weight in $k_\tau$ of discarded places bad for $B$ is at most $S_B$ by semistability and the extension formula. Of the remaining weight at least $G_i/(2V)$ survives over $K$, even keeping only one prime per lower prime. Applying (45) and (15) to any such full-rank selection in $Y$ gives
\[
         n\max_j\widehat h_L(P_j)+C_L\ \ge\ \frac{nG_i}{128mV},
       \qquad \max_j\widehat h_L(P_j)\ge G_i/V^6.                          \tag{46}
\]
It suffices that the reductions of the points in $X$ are on the graph and that $Y\to B$ is surjective. None of these points need be selected in advance of the rank argument.

**Rank descent preserving the degree cap.** For $Q\in Y(K)$ put $b=\deg_{nL}Y\le b_0$. If the first $ab+1$ multiples do not have full rank, apply the translate-intersection argument of §1.5 with no boundary. At a plateau of length $b$ some $1\le j\le b$ times $Q$ stabilizes a top component $C$. To spell out the degree issue, the locus $\bigcap_{x\in C}(W_i-x)$ of translators of $C$ into the earlier intersection is a union of finitely many cosets of $\mathrm{Stab}(C)$ and has degree at most $b$, being another intersection of translates of the original divisor. Thus the number of connected components of $\mathrm{Stab}(C)$ is at most $b$, and its identity component has $nL$-degree at most $b$. It is a **proper** abelian subvariety over $K$. Some $1\le s\le b^2$ therefore takes $Q$ into this smaller subvariety. The same $n$ and the same upper cap work there. Iterate at most $m$ times. Either $Q$ has order $\le b_0^{2m}$, or there is a full-rank selection of multiples of $Q$ of indices at most
\[
              (m b_0+1)b_0^{2m}\le V^{14m+26m^2},\qquad b_0\le V^{13m}.
\]
All multiples stay on the local graph after reduction. A nonzero multiple with nonzero projection to a simple first axis forces surjectivity onto that axis. For a projection generating a dense cyclic subgroup of a general first axis, density persists on every nonzero multiple. This gives exactly the surjectivity needed throughout the descent.

**Closing the three clauses.** On a simple actual quotient $B$ in a flag take $Q$ to be an arbitrary torsion point in the first $B$ axis paired with its conjugate in the other first axis. Use any symmetric ample $k$-line on $B$. In the case of (46), full rank would contradict height zero, so each order is at most $b_0^{2m}$. This yields at most $V^{52m^3}$ torsion points. In the other cases use §§1.8–1.9. More explicitly, for $A_B^{\rm loc}\le2$ the stable height is $\le2V^2$ and the small-degree polarization argument applies. For a larger winning support or $S_B\ge A_B^{\rm loc}/2$, (25) applies with the factor-four allowance of §1.9. For a winning first Smith factor use (29) and the finite strip argument. These alternatives give at most the previous $V^{20K_* (8g)^2}$ per simple factor, using the $K_*$ of §1.8. The product over a flag gives $\le V^\alpha$ torsion on *each* quotient of $A$ over $k$.

For nontorsion $P$ let $B$ be the connected cyclic closure and $r\le V^\alpha$ the order in $A/B$. Use the symmetrization of the input line on $B$. In (46) take $Q$ from $rP$ in the first axis and its conjugate. Its product height is $4r^2 h_A(P)$, and the projection generates a dense subgroup. Rank descent now gives
\[
                     A_B^{\rm loc}\le V^{3\alpha} h_A(P) .                \tag{47}
\]
Indeed $2\alpha+28m+52m^2+8\le3\alpha$. In the three other alternatives the eight-direction grid of §§1.8–1.9 gives the same bound with $r\le V^\alpha$. This proves the gap without generation. For a generating set, one of its points sees a type of maximal $A_i^{\rm loc}$, so $h_{\rm st}(A)\le V^2\max_i A_i^{\rm loc}\le V^{3\alpha+2}t$. Apply (18) and (1) as before. The adjusted bounds in (1) are $V^{3\alpha},V^\alpha,V^{3\alpha+6}$. This proves (43)'s sufficiency.

This argument uses the good-place **diagonal in a fibre product** before taking the determinant. It does not reverse the sign of the Faltings height in the single-fibre slope formula. The gain in (45) is of order $n$ per section, whereas the height term is independent of $n$ up to the logarithm.


### 1.16 Inertia, B5 in all degrees, and elliptic contacts

**PROVED-FULL [theorem | unchecked | class].** Here are applications of (43). Continue to allow arbitrary kernels. A support input below can be required of just one representative of a simple type, even when that representative is absent as an actual subvariety.

**Grouping places.** Let $k$ contain the fields of the chosen models, their required structure, and any parameter fields $k_0$. At each prime $v$ of a specified finite set in $k_0$, choose a prolongation and an element $\sigma_v$ of absolute inertia over $(k_0)_v$ with property (42) for its restriction to $k$. At most $d$ embeddings occur. Distinct lower primes give distinct primes of the relevant compositum. Since $[k_\tau:\mathbb Q]\le d^2$, one choice gives
\[
                        G_i\ge d^{-3}\sum_v\log Nv .                      \tag{48}
\]
Absolute inertia supplies both equalities needed on places and residue maps. It suffices more generally to take a set of distinct rational primes, with a suitable inertia element over $\mathbb Q$ at each. This is a polynomial degree cost in a field used **for points**. No term involving the discriminant of this field enters (18).

For clarity about degrees, take a list of at most $g$ models with fields of definition and parameter fields together of degree $\le U$ per type over $F$, then take full Hom and level 15 on their product (with multiplicities) and on $A$. One may use the level field on the product with $A$ of relative degree $\le15^{16g^2}$, by the full-level criterion for endomorphisms. Equivalently adjoin all endomorphisms using the finite Galois action on the endomorphism lattice, then the level. In the latter prescription the further factor is $\le3^{16(2g)^4}$. Hence $d\le D U^g 15^{16g^2}3^{16(2g)^4}\le V^{1/16}$. In particular the explicit sufficient condition
\[
                   h_{\rm st}(Y_i)\le U\left(1+\sum_v\log Nv\right)       \tag{49}
\]
implies (43), using $2Ud^3\le V$. For the CM part take the marked maximal-order sources $X_j$ of §1.3. Each $FB_j/F$ has degree $\le3^{4g^4}2^g\cdot15^{4g^2}\le U$ by its first containment, and $h_{\rm st}(X_j)\le U$. No ramification of the preliminary endomorphism field is charged.

**Diffuse B5.** In §1.5 choose absolute inertia above $Q_0$ acting nontrivially on the quadratic parameter field. It exists by ramification. The two simple representatives are nonisogenous by the pole argument there. They have good reduction over $k$ at this prime by semistability and integrality. A single $w$ gives $G_i\ge\log Q_0/d^2$, and $h_{\rm st}(E)\le2(1+\log A_0)$. Thus **all three clauses hold with $B_{\rm diag}$ for all number field degrees and all geometric powers, twists, quotients and mixtures** of these types with the other types allowed by (43). In particular there is no longer a factorial dependence on an abscissa degree. One can let the pole exponent, the number of poles, the field degree and the isogeny degree grow together. This uses a good prime of the parameter field. The phases alone retain the obstruction of §1.13.

**The two exceptional elliptic invariants.** For a non-CM $j\in k_0$ use any model over $k_0$ and count places of residue characteristic at least five satisfying
\[
   v(j)>0,\quad 3\nmid v(j)
   \qquad\text{or}\qquad
   v(j-1728)>0,\quad 2\nmid v(j-1728),                                     \tag{50}
\]
in integer units of $k_0$. These are places for (48), even if the eventual point field already gives good reduction. Indeed use an integral short model at $v$, with discriminant order $b$. Then $v(j)=3v(c_4)-b$, $v(j-1728)=2v(c_6)-b$. The scale taking this model to a good short model has valuation $b/12$, whose reduced denominator $e$ is prime to the residue characteristic and exceeds two. Such a model exists over the chosen good field locally, by completing the square and cube. In a strict henselian extension the ratio of the scale to an appropriate power of an $e$-th root of a uniformizer is a unit in the algebraic closure, on whose residue inertia is trivial. Choose tame inertia rotating that root primitively. The transport of the conjugate good model back to the good model, induced by the identity of the original curve, acts on the reduced invariant differential by a root of order $e$. If (42) failed, composing the putative rational lift with this transport in characteristic zero would be rational scalar multiplication. Its reduction would be the automorphism just computed. A rational scalar of degree one is $\pm1$, impossible. Thus (49) using (50) suffices. For example it applies whenever $1+h(j)\le(U/2)(1+\sum_{(50)}\log Nv)$. This is a way of retaining information at the special invariants **through** arbitrary isogenies. It is separate from counting additive places on a fixed short model after the point field has been chosen.

The same argument with (48) works for any simple type whenever the indicated residue identification fails to lift. One does not need inertia to move a coarse moduli coordinate. The next application exploits this distinction on a proper curve.


### 1.17 The compact quaternionic curve of discriminant six

**PROVED-FULL [theorem | unchecked | class].** Let $B_6/\mathbb Q$ be the indefinite quaternion division algebra of discriminant 6, $\mathcal O$ a fixed maximal order and $X$ the coarse curve for the $\mathcal O$-action. Use its compatible principal polarization (Rosati $a\mapsto\mu^{-1}\bar a\mu$, $\mu^2=-6$, quaternionic conjugation here). Work now on the **rational quotient** $X^*=X/\langle w_2,w_3\rangle$. Write $j_6$ for the [Baba–Granath (BG) coordinate, Proposition 3.6](https://doi.org/10.4153/CJM-2008-033-7), and put
\[
 t=1+27j_6/16,\qquad k_0=\mathbb Q(t),\qquad h=h(t).
\]
This $t$ is the $2,4,6$ order convention at $0,1,\infty$ in [Chen §2.3](https://arxiv.org/abs/2511.07814v1). Write $Y$ for a geometrically simple surface in this family. The three special parameters are CM, so they are excluded here. For the non-CM assertion use the unnormalized sum
\[
 \mathcal R_6(t)=\sum_v\log Nv,\qquad
 \begin{cases}
 v(t)>0,\quad 2\nmid v(t), &\text{or}\\
 v(t-1)>0,\quad 4\nmid v(t-1), &\text{or}\\
 v(t)<0,\quad 6\nmid v(t),
 \end{cases}                                                               \tag{51}
\]
over places of $k_0$ above rational primes $>3$. Count each once and use integer orders on $k_0$. Then a sufficient condition on this type is
\[
                   1+h(t)\le (U/32)(1+\mathcal R_6(t)),
                  \qquad [F k_0:F]\le U^{1/2}.                           \tag{52}
\]
The three clauses hold with $B_{\rm diag}$ for arbitrary forms of arbitrary geometric powers and isogenous varieties, and in all the mixtures of §1.15. In particular (52) covers a density-one family of rational parameters, with **unbounded** stable height and no boundary degeneration, as proved below. This theorem and its proof through (52) do not assume any arithmetic Vojta or abc estimate.

**Moduli facts used.** The fixed stack, its action, the isogeny quotient defining $w_d$ and the CM alternatives are in [Hill–Lawson, Theorems 2.8, 2.11, Proposition 2.14 and §§3.1–3.3](https://arxiv.org/abs/0902.2603v2). The principal polarizations, quotient and explicit equations are in BG §§2, 3 and [Chen §§2.1–2.3](https://arxiv.org/abs/2511.07814v1). The coarse curve $X$ is a conic, with the involutions changing signs as in BG Theorem 3.10 and Corollary 3.11. A lift has projective coordinates
\[
                    [\,4:3\sqrt{j_6}:\sqrt{-(27j_6+16)}\,],
                    \qquad x^2+3y^2+z^2=0.
\]
In particular a prime of odd order of $j_6$ or of $27j_6+16$ moves the marked point by inertia. This last conclusion does not depend on the numerical choice between the two candidate coordinates in BG Proposition 3.9. Indeed $X\to X^*$ is the Klein four cover ramified at the three values $j_6=0,\infty,-16/27$. The latter is fixed by BG Proposition 3.7, and the first two are the non-Jacobian points by Proposition 3.6. Equivalently the three square classes are, up to constants supported at 2 and 3, those of $j_6,27j_6+16$ and their product. The possible reciprocal change $j_6\mapsto(16/27)^2/j_6$ generates the same two-dimensional span at all primes in use. In the next arguments at *even* contacts the equation is taken in the algebraic Igusa coordinate of Proposition 3.6 itself.

For a simple $Y$ one has $\operatorname{End}^0_{\bar{\mathbb Q}}Y=B_6$ since the division algebra acts on a rational homology space of dimension four. Every geometric polarized automorphism is $\pm1$. In fact its reduced norm is $\pm1$ by integrality of the unit and its inverse. For norm one the Rosati identity forces commutation with $\mu$, and $\mathbb Q(\mu)$ has only the two roots of unity. For norm minus one it forces anticommutation, hence trace zero and square one, impossible for such an element in a division algebra. Here the norm-one element is a unit in an imaginary quadratic order. These arguments use the given compatible principal polarization only for the chosen **source**.

The explicit sextic of BG Theorem 3.14, in the scaled form on p. 748, is
\[
 \begin{split}
 s^2&=-6j_6=-32(t-1)/9,\qquad u^2=9s^2-32=-32t,\\
 A(x)&=x^6-21x^4-21x^2+1,\qquad B(x)=x^6+9x^4-9x^2-1,\\
 C(x)&=x(3x^4-2x^2+3),\qquad f(x)=-4A(x)+3sB(x)+2u C(x).
 \end{split}                                                               \tag{53}
\]
Use $Y=\operatorname{Jac}(y^2=f(x))$. The sextic discriminant is $2^{39}3^{12}s^6$ as a binary form. When a leading coefficient vanishes the form gives a quintic chart. The CM exceptional curves in BG Proposition 3.12 are not in the simple case. The field of (53) has relative degree $\le4$ over $k_0$. Include the $\mathcal O$-marking via the endomorphism field and include level 15 as in §1.16. The height of $(1,s,u)$ is at most $(h+\log288)/2$ by the equations for their squares. At infinity the largest coefficient of $f$ is bounded by $111\max(1,|s|,|u|)$, with constant 1 at all finite places. Thus (41) gives
\[
                       h_{\rm st}(Y)\le h/2+12 .                           \tag{54}
\]
All potential toric ranks vanish. Indeed a positive toric rank would give a rational unital $B_6$-module on a character space of dimension 1 or 2 in semistable reduction (using the opposite algebra if necessary). Such a module has dimension a multiple of four. Hence at the places being tested $Y$ has good reduction over the chosen $k$. The archimedean images for the fixed polarized sources stay in a compact subset of the open moduli space by properness. Neither assertion forces a positive relative price by a boundary estimate.

**The test for a moved marking.** Take an absolute inertia element $\sigma$ at the place in question, and set $\tau=\sigma|_k$. If it moves the lift on $X$, the two $\mathcal O$-marked objects are related by a $w_l$ for $l=2,3$ or $6$. There is an $\mathcal O$-linear isogeny $\phi:Y^\tau\to Y$ of degree $l^2$ by the invariant subgroup of order $l^2$ in Hill–Lawson §2.3. This isogeny need only be geometric. The canonical reduction identification $\iota_w$ respects the two actions, because each endomorphism is conjugated along with the good model. If (42) fails, the reduction of $\phi\circ u_0$ for a proposed lift $u_0$ is $\bar\phi\iota_w^{-1}$, which centralizes the entire specialized $\mathcal O$. Specialization is injective on rational Hom by prime-to-characteristic torsion. Hence $\phi\circ u_0$ lies in the center $\mathbb Q$. But its degree would be $l^2$, by specialization, and the degree of a scalar in dimension two is a rational fourth power. This is impossible. This handles every odd order in (51).

**The test when only the branch points move.** At even nonzero order of $j_6$ the quantities $s,u$ are in the maximal unramified local extension, by (53). We exhibit inertia moving a root of $f$. It then acts nontrivially on $Y[2]$. Indeed the fifteen nonzero classes correspond to pairs of the six branch points (even subsets modulo complement), on which the permutation action is faithful. If the chosen inertia moves the marking use the preceding paragraph. Otherwise take $\phi$ to be an $\mathcal O$-linear isomorphism, preserving the compatible polarization by uniqueness. Since inertia fixes (53), $\phi$ differs by at most sign from the identity identification of these two equations. Its reduction composed with $\iota_w^{-1}$ cannot be $\pm1$. On the special 2-torsion it acts, up to inversion of the permutation convention, by the nonidentity permutation just detected. To see this directly, for $T\in Y[2]$ the canonical identification sends the reduction of $\sigma T$ to the reduction of $T$. Transport back by $\phi$ gives the reduction of the conjugated point on the fixed equation. Good reduction and residue characteristic $>3$ give injection on this torsion. A lift as before would have to be central of degree one, hence $\pm1$, a contradiction.


Here are the two local computations, with normalized integer valuation still on $k_0$ and unramified extensions.

* If $a=v(s)>0$ is odd, choose $r^2=-2$ so that $u_0=4r$ has $v(u-u_0)=2a$. With $d(x)=x^2-2rx+1$ one has
  \[
     -4A+2u_0 C=-4d^3,\qquad B=(x^2-1)d(x)d(-x).
  \]
  At each root of $d$ the other factors are units, by the discriminant $-12$ and the resultants with $x^2-1$ and $x$, whose absolute values are 12 and 1. Thus the translated polynomial has constant order $\ge2a$, linear coefficient of order $a$, quadratic order $\ge a$ and cubic order zero. Its Newton polygon has a segment of length two and slope $-a/2$. Two roots have nonintegral distance valuation to that unramified root.
* If $a=v(1/s)>0$, $3\nmid a$, write $u/s=3\epsilon+O(s^{-2})$ with $\epsilon=\pm1$. Then
  \[
       f/s=3(x^2+2\epsilon x-1)^3-4A/s+O(s^{-2}).
  \]
  At each root of $e(x)=x^2+2\epsilon x-1$, $A=-16x^2(x^2+1)$ is a unit (the resultants with $x$ and $x^2+1$ are $-1,8$). The discriminant of $e$ is 8. Translation gives orders $a,\ge a,\ge a,0$ in degrees zero through three. The segment has length three and slope $-a/3$.

In both cases all higher coefficients are integral. A root outside the maximal unramified extension supplies the required inertia element. These two tests account for exactly the even orders remaining in (51). By (48), $G_i\ge d^{-3}\mathcal R_6(t)$. Equations (52), (54) give (49), proving the claim.

**Unboundedness and density.** There are only finitely many CM points here of any fixed bounded degree in $t$. For a surface admitting $B_6$ which is not simple, the only possible geometric splitting is a CM elliptic square up to isogeny. Indeed a division algebra of dimension four cannot act unitally on an elliptic factor or embed into $M_2(\mathbb Q)$. The fixed-degree lifts have bounded stable height in the CM case by §1.3 and isogeny comparison (the same analytic dependency there). Faltings Northcott for principally polarized abelian varieties now gives finiteness of these moduli, and there are finitely many lifts since the forgetful map from the proper marked curve is nonconstant. Alternatively for rational $t$ use the rational CM list of BG §5. The same Northcott argument shows that the stable heights of distinct parameters of bounded degree tend to infinity. No CM theorem is needed for the implication (52) on a specified simple source.

For rational $t=a/b$, take primitive pairs with $0<|a|,b\le R$ and $b>0$, omitting $a=b$. The uniform box has $\gg R^2$ primitive pairs by the convergent Euler product or by the union bound $\sum_{p}1/p^2<1$. On these pairs the expected loss
\[
 \sum_{p^m\parallel a,\ m\ge2} m\log p+\sum_{p\mid 6}v_p(a)\log p
\]
is bounded uniformly. Indeed $m\mathbf1_{m\ge2}\le2\sum_{j=2}^m1$ and the count of nonzero multiples of $p^j$ is $\le2R/p^j$. Sum the convergent series and divide by the primitive proportion. Except on $o(R^2)$ pairs, $|a|\ge R^{3/4}$ and the loss is $\le(\log R)/4$ by Markov. The primes of order one in $a$ alone give $\mathcal R_6(t)\ge(\log R)/2\ge h(t)/2$. This proves density one in the usual rational height ordering. It also works directly for each sufficiently large rational prime $t$.

There is a similar conclusion directly on $X_{\mathbb Q(i)}\simeq\mathbb P^1$ from [Seat 5, lines 89–94](carbon_w20_ultrab_seat5_noncm_ls_diffuse_poles_and_surfaces.md#L89-L94). Choose a coordinate $z$ over $\mathbb Q(i)$ taking the two order-two points to $0,\infty$. Their images on $X^*$ have ramification index two for $X\to X^*$. In the convention of BG they lie above $t=1$. Outside a fixed finite set of primes, a nonzero odd valuation of $z$ gives $v(t-1)=2|v(z)|$ on $\mathbb Q(i)$. These are still contacts of (51) on $\mathbb Q(t)$ after excluding primes over 2. The height satisfies $h(t)\le4h(z)+O(1)$ by the fixed degree-four map. For primitive Gaussian pairs $z=a/b$ of moduli at most $R$, with units identified, $h(z)=\log\max(|a|,|b|)$. Each nonzero ideal of norm $N$ divides $O(R^2/N)$ nonzero possible numerators by rotation and dilation of the square lattice. The primitive pairs have positive limiting proportion by the Euler product, first imposing coprimality at finitely many primes, then using the convergent tail $\sum_{\mathfrak p}(N\mathfrak p)^{-2}$. The same expectation argument gives a bounded mean log loss for prime powers of exponent at least two and for the fixed exceptions. Off $o(R^4)$ pairs the nonexceptional numerator primes of order one have log sum at least $\log R$, since $|a|\ge R^{3/4}$. Passage down to $k_0$ costs at most a factor two in this sum. This proves (52) for density one on this marked conic as well. The proof uses the relative diagonal on the universal family and its conjugate after specializing to a good fibre. It requires no positivity assertion for a single-fibre slope.


<a id="marked-line"></a>

### 1.18 Working backwards from the three literal clauses

**PROVED-FULL [implication | unchecked | class].** The remaining arithmetic input for the following types can be reduced to one inequality on the three-marked line. No inference from the mere computability of a degree-dependent constant is valid here. Set
\[
 T_0(x)=x,\quad T_{j+1}(x)=2^{T_j(x)},\qquad
 \mathscr C=T_8(10^{40}).
\]
For a number field $K$ let $\delta_K=\log|\operatorname{Disc}K|/[K:\mathbb Q]$ and let $R_K(x)$ be the sum of $\log Nv/[K:\mathbb Q]$ over the **finite** contacts of $x$ with $0,1,\infty$, including small primes. The needed input, with explicit slack, is
\[
 \boxed{\quad
 \frac{47}{48}h(x)\le R_K(x)+
          \mathscr C(2[K:\mathbb Q])^{1000}(1+\delta_K)
 \quad (x\in K\setminus\{0,1\}).\quad}                                    \tag{55}
\]
In fact it suffices to use $K=\mathbb Q(x)$. Below I give a proposed paper derivation from the ATG inputs with the imports specified separately. This subsection proves the implication from (55) independently of that derivation.

**Consequence.** Suppose the simple geometric types of $A$ all belong to the following list.

* CM of any dimension, with the audited input of §1.3.
* Non-CM elliptic, with arbitrary invariant.
* Simple surfaces with geometric endomorphism algebra the indefinite division quaternion algebra of discriminant six, with arbitrary endomorphism order.

Under (55) all three literal assertions hold, **without** (A5), (A5+), an adelic index, a specified field for a geometric product, bounds on heights, or restrictions on geometric isogeny degree, including all mixed and internal kernels. One can use
\[
                B_{\rm line}=(2D)^{2^{94}\mathscr C^2 g^{20}} .             \tag{56}
\]
This is the sufficiency theorem, not a claim that the inputs of the following ATG argument have been independently certified.

**Representatives.** Take the full endomorphism field of $A$, relative degree $\le3^{16g^4}$ by the torsion-free principal congruence subgroup and the action on a lattice of rank $\le4g^2$. All geometric subvarieties are defined there, so pick an actual simple representative of each non-CM type. For the quaternionic one we may pass to a maximal order over the same field. Indeed fix the rational action of $B_6$ and take the lattice $\mathcal O\Lambda$ generated by $\Lambda=H_1(Y,\mathbb Z)$ under a maximal order. It is a finite overlattice. Modulo $\Lambda$ it is a Galois-stable torsion subgroup, since it is the sum of the images of $Y[n]$ by $n a$ for a basis $a$ of the order and a common denominator $n$. The quotient has the indicated lattice and the descended integral $\mathcal O$-action, hence exactly that endomorphism ring. Use the fixed order via a rational algebra identification. The unique compatible principal polarization homomorphism is defined over the field by uniqueness. Thus $t$ of §1.17 is defined there as well. For elliptic types put $t=j/1728$. We can use the fixed equations for these $t$, including (53), over extensions of degree at most four. Isogenies or identifications with these models need only be geometric at this point.

Take the CM representatives of §1.3 and a common full Hom and semistable field $k$ as in §1.16. We can take $d=[k:\mathbb Q]\le U^{g+4}$ using the original $U$. Indeed the extra factors $D3^{32g^4}4^g15^{16g^2}$ fit within $U^4$. In §§1.15–1.16 now enlarge $M$ to $\mathscr C M$ and $U,V$ accordingly, denoting the new bounds by $\widetilde U,\widetilde V$. Increasing this parameter preserves all estimates, with $n$, the caps and grid sizes taken at their enlarged values. The CM height input still uses the smaller bound. We need only show (43) with $\widetilde V$ on the remaining types. For each type separately choose $G_i$ to be the **largest** available sum over a single embedding in (42), and write $L_i=\max(1+S_i,G_i)$. This maximum exists. A nonidentity embedding can agree in residue only at finitely many places, by a single integral element on which it differs. The identity embedding never passes (42).

**Charging the moduli-field different.** Write $K=\mathbb Q(t)$, $d_0=[K:\mathbb Q]$, $H=h(t)$ and $Y=Y_i$. For each rational prime ramifying in $K$ choose a place and absolute inertia moving $t$ (use a ramified completion). Restriction to $k$ gives one of at most $d$ embeddings $\tau$. Where $Y$ is bad the sum of the log primes is at most $dS_i$. Where it is good and (42) holds the sum is at most $d^3G_i$ by (48).

There is a third possibility, which cannot be omitted for isogenous conjugates. Fix once per $\tau$ for which the varieties are isogenous a geometric isogeny $f:Y\to Y^\tau$ of degree at most $b(Y/k_\tau)$ from (3). If $u_0$ lifts $\iota_w^{-1}$, it is a quasi-isogeny and has degree one by specialization. The rational endomorphism $u_0^{-1} f$ specializes to the **integral** endomorphism $\iota_w\bar f$. The inverse image of the special endomorphism ring inside $\operatorname{End}^0(Y)$ is an order, by injectivity and finite generation, containing $\operatorname{End}(Y)$. Maximality makes it the original order. Consequently
\[
                 a=u_0^{-1}f\in\operatorname{End}(Y),\quad
                 \deg a=\deg f,\qquad u_0=f a^{-1}.
\]
Thus a denominator for $u_0$ divides $\deg f$. At every prime $l$ different from the residue characteristic $p$, the rational map $u_0$ is integral on $T_l$, by good specialization and its reduction being an isomorphism. This removes all denominator factors at $l$: if $l^e$ divides a clearing integer, the cleared morphism kills $Y[l^e]$ and factors through $[l^e]$. If $p\nmid\deg f$, $u_0$ is therefore an actual degree-one isomorphism. It respects the given polarizations and markings by specialization injectivity because the canonical identification does. This would give $\tau(t)=t$, a contradiction. All primes in this third case thus divide the **one** degree chosen per embedding.

Using (54) or $h_{\rm st}(E)\le2(1+h(j))$, $h(j)\le H+\log1728$, formula (3) gives $\log\deg f\le2^{40}(1+d+\log(2+H))$, since the dimension is at most two and $[k_\tau:\mathbb Q]\le d^2$. Apply the local different bound of (2) to $K/\mathbb Q$. Combining all three cases gives
\[
 \delta_K\le\sum_{p\ {\rm ramified}}\log p+\log(d_0!)
     \le 2^{44}d^3\big(L_i+\log(2+H)\big).                                 \tag{57}
\]
This uses neither a lift across a prime dividing an isogeny degree nor an estimate on the discriminant of the point field. In particular ramification from a twist or from adding arbitrary points is not charged to a moduli height.

**Truncating the three marks.** At residue characteristics $>3$, the missing contacts of (51) have multiplicities at least $2,4,6$ respectively. The missing ones of (50) have multiplicities at least $3,2$, and all poles are retained as toric support. The sum of the integer orders with weights $\log Nv/d_0$ at each mark is at most $H+\log2$ by the height formula. The small primes cost at most $\log6$. Grouping the retained good contacts as in (48) and retaining one toric place for every pole gives
\[
 R_K(t)\le \tfrac{11}{12}H+4+d^3 G_i+d S_i .                               \tag{58}
\]
For the elliptic case one can use $5/6$ in place of $11/12$. The coefficient in (58) is the reason a weak bound with a large factor multiplying the radical would not suffice.

Subtracting (58) from (55) leaves $H/16$. By (57),
\[
 H\le P\big(L_i+\log(2+H)\big),\qquad
 P=2^{52}\mathscr C(2d)^{1003},\qquad
 1+H\le 32P^2 L_i .
\]
For the last step use $\log(2+H)\le2\sqrt{1+H}$ and solve the quadratic inequality. Thus $h_{\rm st}(Y_i)\le\widetilde V L_i$ since $d\le U^{g+4}$ and $\widetilde V=U^{\mathscr C^2 M}$. The hypotheses of §1.15 are now met. Applying it to torsion on *every* quotient, then to the connected cyclic closure of each point, and finally using (18) and (1), proves (56). In particular the different in (57) is not being absorbed into a lower bound that itself presupposes a generator.


### 1.19 The ATG input and a proposed polynomial degree extension

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | universal], relative to the enumerated external paper lemmas.** I obtain (55) by modifying the one-target argument. The new steps are the three simultaneous archimedean choices with a nonvanishing correction, and a polynomial mask calculation allowing algebraic integers without paying a channel per rational coordinate. This section through §1.24 is one proof. It is a candidate for adversarial review, **not** a completed cross-family audit of the imported papers, the extension or (56).

For reproducibility the letters below denote the December 11 editions at [`openai/math` commit `0a7d702ba75db81ba09de7600adeefcd637588c1`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). Line references are in each `build/main.tex`. I checked the four distinct source blobs in the public checkout. None is an input from a generated solution to the archived statement.

| Letter | Paper and Git blob | Imported statement or use |
|---|---|---|
| AT | Arithmetic tensor geometry, `0a77d073455e0aad605714aed0fc009598b633a6` | Supporting route for AC in the [R9 audit](astra63_w20_lane4_r9_adelic_a1_and_abc_tower3.md#L7-L52). |
| AC | Adelic comparison for tensors and Hodge filtrations, `c9f3e651efefe398c041b98ee0825b394d040f81` | A.1(1–3) on totally imaginary fields, at the common-functional normalization of W §9. |
| W | The abc conjecture, `c6e8f56d4b1fc5666b332365ca69c2824d4130ac` | Witt substitution, count and translated divisibility (§§2–3). Polarization, packet and interpolation lemmas (§§5–7). Choice, residue comparison and copying/rectangle rules (§§9–10). |
| VJ | Vojta's conjecture and strong Bombieri–Lang, `4db3eaad8ae5815550a79cc4557238422d28d919` | The derivative ideal identity at 3383–3543 and the interpolation, comparison and certificate calculations at 1659–1867, 2145–2818 and 4124–4274 with the changes detailed below. |

**What must change.** VJ:304–330 has a computable $C(b,\eta)$, and W:166–209 has an unspecified coefficient of $1+\delta_K$. Neither statement by itself gives (55). VJ:7888–8228 gives a more than adequate *rational* cutoff here. The tower-three issue for the different rational archive of [R9 §1.9](astra63_w20_lane4_r9_adelic_a1_and_abc_tower3.md#L272-L343) is irrelevant to (56). For a field of growing degree $d$, replacing each integer digit by $d$ integer coordinates and using VJ unchanged is too costly. The number $n$ of channels there must be a positive multiple of $Q^2$, $Q$ at least the label length. Its helper count is at least $\exp(900nB)$. Even the count of positive integers up to the prescribed helper bound forces $H_{\rm obs}\ge900nB\exp(399nB)$. This is not polynomial in $d$ for that substitution.

Here we allow **algebraic** labels and transports. The analysis at a certificate prime uses a degree-one completion. Higher Witt slots are retained by the central entry of a unipotent matrix, while only elementary, first-superdiagonal shifts are interpolated as functions of their ordinary residues. The number of channels and both external mask alphabets are fixed before $d$. The much larger internal list length will cost a logarithm $\le H_{\rm obs}^{3/2}$ in a budget of order $H_{\rm obs}^2$. A computation on a single flattening, even the exterior-height improvement of [R9 §1.10](astra63_w20_lane4_r9_adelic_a1_and_abc_tower3.md#L344-L361), cannot replace the four positions here. Scaling a matrix by an arbitrarily large integer changes neither of the two array heights in that gap. The contact cost below is recovered by comparing **different** probes with matching reductions. The spectral rank and Hodge transport deductions of [R9](astra63_w20_lane4_r9_adelic_a1_and_abc_tower3.md#L70-L89) and [H.1](astra63_w20_hodge_h1_and_3exports_audit.md#L56-L90) are not assumed to supply arithmetic contacts. AC(4), H.1 and the full arithmetic Vojta theorem are not premises of the calculation.

**Parameters.** In §§1.19–1.24 only, $K$ is the field in (55), $d=[K:\mathbb Q]$, $H=h(x)$, and letters for constants are local to this proof. Suppose (55) fails, so that
\[
 H>\mathscr C(2d)^{1000}(1+\delta_K),\qquad R_K(x)<47H/48 .
\]
Take the following deliberately loose constants, all independent of $K$.
\[
 \begin{gathered}
 E=10^6,\quad \epsilon=1/E,\quad s=2^{10^{15}},\quad A=s^6,\quad
 L=2^{2^{s^2}},\quad M=L^2,\quad c=L^{-10},\quad \delta=L^{-20},\\
 C=L^{100},\quad C_*=C+4,\quad \rho=\zeta=L^{-200},\quad
 R=L^{s^{20}},\quad B=2^{2^{s^4}},\quad k=2^{B^6},\\
 Q=k^2,\quad n=k^{20},\quad X=nB,\quad H_o=(C+1)H,\quad T=\lceil H_o\rceil .
 \end{gathered}                                                              \tag{59}
\]
In particular $B>R^{1000}$, $H_o>H>e^{X^4}(2d)^{1000}(1+\delta_K)$, $H_o\le T\le2H_o$. To compare the towers, $s^4+10<T_1(10^{40})$, $B^7<T_3(10^{40})$, $X^5<T_4(10^{40})$ by taking binary logarithms, and $e^{X^4}<T_5(10^{40})$. Set
\[
 \Delta=10^5 E^4(2d)^{12}(1+\delta_K),\quad
                      (2d)^{100}\Delta<e^{-X^3}H .                         \tag{60}
\]
When using this slack below, factors $R^{100}$, $k^{100}$ or $e^{1000X}$ can be absorbed by replacing $X^3$ by $X^2$.

**Small algebraic coefficients.** For an ideal $I$, possibly fractional, use $\nu(I)=d^{-1}\log NI$. For any targets $t_v$ at infinity with mean $\nu(I)$, choose $0\ne b\in I$ with
\[
    t_v-2d(1+\delta_K)\le\log|b|_v\le t_v+2(1+\delta_K),\qquad
    0\le \nu((b)I^{-1})\le2(1+\delta_K).
\]
Use Minkowski on the product of intervals or disks of radii $2e^{t_v+\delta_K/2}$, as in W:5200–5229. The lower bounds follow by averaging the upper errors and using the product formula. Norms $\|\cdot\|_\infty$ on field elements below denote the largest modulus of any embedding, with the same convention entrywise on arrays.

Fix a nonzero integral primitive element $\xi$ and a positive integer $J_0$ with $J_0\mathcal O_K\subset\mathbb Z[\xi]$. We may take
\[
 \log^+\|\xi\|_\infty+\log J_0\le \Delta/(100d^2).
\]
Indeed in the Euclidean embedding with doubled complex weights the first minimum of $\mathcal O_K$ is at least 1. Minkowski II and the inscribed cube give $d$ independent integers of norm at most $d^{d/2}|\operatorname{Disc}K|^{1/2}$, using the Euclidean covolume $|\operatorname{Disc} K|^{1/2}$. Avoid the $\binom d2$ conjugate-equality hyperplanes with coefficients in $\{0,\ldots,\binom d2\}$, taking $\xi=1$ for $d=1$. Take $J_0$ the absolute discriminant of the power basis and use the product of squared root differences. Rounding the coefficients in that basis approximates any point in the real embedding space by an integer with maximum error $\le e^\Delta$. By the inverse Vandermonde matrix or Lagrange interpolation, every $a\in\mathcal O_K$ has a unique expression
\[
      a=J_0^{-1}\sum_{j<d}a_j\xi^j,\qquad a_j\in\mathbb Z,\quad
          \max |a_j|\le e^\Delta\max(1,\|a\|_\infty).                       \tag{61}
\]
For the inverse determinant use $|\operatorname{disc}(\xi)|^{1/2}\ge1$ and bound the cofactors by $d!\max(1,\|\xi\|_\infty)^{d^2}$. Congruence modulo $m\mathcal O_K$ implies coordinatewise congruence modulo $m$ by this **additive** representation. A representation chosen independently at every place would not suffice.


### 1.20 Three marks, transference and algebraic labels

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | class], continuation of §1.19.** We construct the input to the obstruction over $K$. All means at infinity use $n_v=[K_v:\mathbb R]/d$. At finite places use absolute values extending the rational ones and weights $[K_v:\mathbb Q_p]/d$.

**Nominal degrees and actual sizes.** Use the balanced ideal estimate of §1.19 on the inverse of the coordinate ideal of $(x,1-x,1)$, with targets equal to its projective height minus the local maximum log modulus. This height is in $[H,H+\log2]$. We get $a_1+a_2=a_3$ in $\mathcal O_K$, with $(a_1:a_3)=(x:1)$, common ideal $\mathfrak g$ of $\nu$-value at most $2(1+\delta_K)$. Write
\[
 x_{jv}=\log|a_j|_v-\nu(\mathfrak g),\quad
 H'=H+10d(1+\delta_K),\quad L_j=\nu((a_j)/\mathfrak g),\quad
 m_v=\min_j x_{jv}.
\]
Every $x_{jv}\le H'$. The two largest are at least $H-10d(1+\delta_K)$ by the triangle inequality. The mean of $x_{jv}$ is $L_j\in[0,H']$, so
\[
       \sum_j(H'-L_j)\le\sum_{v\mid\infty} n_v(H'-m_v)+40d(1+\delta_K).   \tag{62}
\]
Factor $(a_j)/\mathfrak g=\prod_{e=1}^E I_{je}^e$ as in W:5299–5324. A prime of order $qE+r$, $0\le r<E$, contributes its $q$th power at $E$ and one copy at $r$ if $r>0$. For **different** $j$ the supports are disjoint. The support union is exactly the finite contact set of $x$. Thus $\sum_{j,e}\nu(I_{je})\le R_K(x)+\sum_j L_j/E$.

Apply the balanced estimate to $I_{je}$. For $e<E$ take constant target $\nu(I_{je})$, and for $e=E$ take $\nu(I_{jE})+(x_{jv}-L_j)/E$. Call the resulting elements $g_{je}$ and the integral excess ideals $\mathfrak b_{je}=(g_{je})I_{je}^{-1}$. The nominal digit sizes and exponents are
\[
 w_{je}=\frac{\nu(I_{je})+\mathbf1_{e=E}(H'-L_j)/E}{H},\qquad
 b_e=\max(0,\lfloor(e-1-3\epsilon e)A\rfloor),\qquad
 D_g=\sum_{j,e} b_e w_{je}.
\]
In particular $E w_{jE}$ is padded even when *every* embedding of the $j$th mark has small modulus. We have
\[
 \begin{split}
 \sum_e e w_{je}&=H'/H,\qquad
 \sum_{j,e} w_{je}\le R_K(x)/H+3H'/(EH),\\
 (2+1/64)A&\le D_g\le4A,\\
 \log|g_{je}|_v&\le w_{je}H+2(1+\delta_K)
                    -\mathbf1_{e=E}(H'-x_{jv})/E \quad(v\mid\infty).
 \end{split}                                                              \tag{63}
\]
For the lower bound use $b_e/A\ge e-1-3\epsilon e-1/A$, giving at least $(3-9\epsilon)H'/H-(1+1/A)(47/48+3H'/(EH))$. The factorization and the last inequality are the two different uses of $g_{je}$.

Let $b_0=\prod_{j,e}N(\mathfrak b_{je})^e$. This integer clears the denominators of $a_j/\prod_e g_{je}^e$. Its log is at most $6dE^2(1+\delta_K)$, and
\[
             \log\left\| b_0a_j/\prod_e g_{je}^e\right\|_\infty\le\Delta .
\]
Indeed the target logs with coefficients $e$ sum to $x_{jv}$ and the total error is bounded by $2dE^2(1+\delta_K)$ for each $j$.

**A simultaneous choice of short rows.** Choose a nonzero integer of $K$, $\mu$, with $\log\|\mu\|_\infty\le H/E$ such that
\[
 X_j=\mu b_0a_j=c_j\prod_e g_{je}^e,\qquad c_j\in\mathcal O_K,
\]
has no nonzero relation in $(X_1,X_2)$ of degree $\le L$ with integral coefficients of sup norm $\le e^{4cH}$. To prove existence, a homogeneous part of a relation vanishing on the whole line gives a polynomial for $a_1/a_2$ of that coefficient bound. The usual root-height bound by the local coefficient maxima, with factor $L+1$ at infinity, gives height $\le4cH+\log(L+1)$, impossible since $h(a_1/a_2)\ge H-\log2$. Every other polynomial forbids at most $L$ scalars. By (61) with $l=\binom{L+2}2\le L^2$ there are at most $\exp(5cHdl)$ such polynomials. The box of possible scalars has at least $\exp(dH/(2E))$ elements by taking independent integer combinations of $1,\xi,\ldots,\xi^{d-1}$ with coefficients of absolute value $\le e^{H/E-\Delta}/(2d)$. This proves the assertion by (59)–(60).

Set $\theta=\lceil e^{H/k}\rceil$, $t_0=\theta^{kM}$, so $MH\le\log t_0\le MH+1$. For $\mathbf a=(X_1^{i}X_2^{j})_{i+j\le L}$ the lattice
\[
                 \Lambda=\mathcal O_K\mathbf a+t_0\mathcal O_K^l
\]
has $l$ rows independent **over $K$**, of form
\[
 v_\beta=u\mathbf a_\beta+t_0 w'_\beta,\quad
   u,w'_\beta\in\mathcal O_K,\qquad
            \log^+\|v_\beta\|_\infty\le(M-c)H .                            \tag{64}
\]
Indeed in the Euclidean embedding the dual, up to complex conjugation, consists of $\mathbf b/t_0$ with $\mathbf b$ in the codifferent to the $l$th direct power and $\mathbf b\cdot\mathbf a$ in $t_0$ times the codifferent. Clear by $|\operatorname{Disc}K|$. If $\mathbf b$ has Euclidean length $<e^{3cH}$ the cleared coefficients have sup norms $<e^{4cH}$ and the cleared dot product has sup norm at most $l e^{(2L+4c)H}<t_0$, since $\log\|X_j\|_\infty\le 2H$. Divisibility makes it zero by the product formula, contradicting avoidance unless $\mathbf b=0$. The product of the last minimum and the dual first minimum is at most $(dl)^{dl}$ by Minkowski II as in VJ:3600–3618, and $dl\log(dl)<cH$. Real independence in dimension $dl$ supplies $l$ rows independent over $K$. This proves (64), taking $u$ modulo $t_0$ with $\|u\|_\infty\le t_0e^\Delta$ by rounding. Thus $\log^+\|w'_\beta\|_\infty\le3LH$. The auxiliary prime will be taken after these rows, so their nonzero determinant survives.

**Digits.** Encode the $g_{je},c_j$ and all entries $v_\beta,u,w'_\beta$ with separate digits, each digit being a single algebraic integer. Assign respective weights
\[
           w_{je},\quad 1/E,\quad M-c,\quad M,\quad 3L .
\]
For weight $w$ use $\lceil kw\rceil+1$ digits in base $\theta$, including initial zeros as needed. This suffices with digit moduli bounded by $\theta e^{4\Delta}$ at **all** embeddings. Indeed the input moduli are at most $e^{wH+2\Delta}$. Starting with $a$, choose the next quotient $a'$ within $e^\Delta$ of $a/\theta$ at all embeddings and use the difference $a-\theta a'$ as a digit. Iterating leaves the claimed last digit bound. This also covers a weight zero. The entire label $z_*$ consists of $\theta$ and these digits. It has length $f_0\le kL^{10}<Q$ by $l\le L^2$. The digit polynomials have integer coefficients, degree at most $kw+2$, and are linear in the digits when $\theta$ is fixed. The same letters will denote the polynomials. Do not encode $X_j$ independently. Use $X_j=c_j\prod g_{je}^e$ of degree at most $(1+2/E)k$ by (63) and the rounding cost $2(1+E^2)$. Define
\[
 d_j=\prod_e g_{je}^{b_e},\qquad d_*=\prod_j d_j,\qquad D_0=M+D_g .
\]
Then $\deg d_*\le kD_g+L$, $\deg t_0=kM$ and all these degrees survive reduction. Every label will satisfy the equations $X_1+X_2=X_3$ and (64)'s row identities. The smallness and independence in (64) concern only the target.


### 1.21 Helpers and six representatives of one Witt jet

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | class], continuation of §1.20.**

**Simulation primes.** Choose $\lceil e^{901X}\rceil$ distinct rational primes $\ell$ with
\[
                   e^{-400X}H_o\le\log\ell\le e^{-399X}H_o
\]
not dividing any $N_{K/\mathbb Q}(g_{je})$ or $J_0$. By (63) and the excess ideals, the excluded log product is $\le5dH$. Thus at most $5d e^{400X}$ primes are lost. The interval contains more than $e^{1000X}(d+1)$ primes by Bertrand on disjoint binary intervals and (60). In particular we do not require any prescribed splitting for $\ell$.

At each of these primes form one helper $z_\ell$ with
\[
 z_\ell\equiv z_*\pmod{\ell^s\mathcal O_K},\qquad
       \log^+\|z_\ell\|_\infty\le k^{20}\log\ell\le e^{-390X}H_o.             \tag{65}
\]
To construct it, every class modulo $\ell^s$ has a lift of sup norm at most $\ell^s e^\Delta$ by rounding. Lift the $g_{je}$ this way, adding a common rational multiple of $\ell^s$ large enough to give **every** modulus at least one, with maximum at most $5\ell^s e^\Delta$. They remain units modulo $\ell$. For their product $P_0$ with exponents $e$, lift $X_1,X_2$ as multiples of $P_0$ by lifting their quotients modulo $\ell^s$. Use $X_3=X_1+X_2$ and define the new $c_j$ by division. All required congruences hold. Lift $\theta,u,w'_\beta$ and define $v_\beta$ by the row equation. Last, lift all higher digits and correct the units digit for each resulting entry. These are exact identities over $\mathcal O_K$. To check sizes, in units of $\log\ell$ the lifts of $g_{je}$ cost at most $2s$, their product with exponents costs $\le6sE^2<L$, and each $c_j$ costs $\le2L$. The new row entries cost $\le4L^2+3skM$, including $t_0$. There are at most $kL^{10}$ digits with individual higher digit and base costs $\le2s$, so the corrected digit cost is $\le k^{20}$. No Bézout identity for nonprincipal ideals is required.

**Certificate primes.** After fixing all characteristic-zero data use arbitrarily large $p$ with an unramified degree-one place in $K(i)$. For example take prime divisors of values of the minimal polynomial of an integral primitive element, omitting its discriminant and index. Infinitely many occur by Schur's elementary argument (translate to nonzero constant $a$ and evaluate at $a$ times multiples of the product of any proposed finite set). For the chosen completion the map $\mathcal O_K\to W_s(\mathbb F_p)$ is reduction modulo $p^s$ in $\mathbb Z_p$, with $W_s$ the length-$s$ $p$-typical Witt ring. Put $P=p^{s-1}$. Scalar polynomials are over $\overline{\mathbb F}_p$ in all slots of $Z$, a tuple of $f_0$ Witt vectors. Slot $h$ has degree $p^h$ and energy $hp^h$. Use $\equiv$ for equality after **Witt translation** at every label through increment weight $P/2$. The tuple $U=Z_0^P$ is constant there since all residue coordinates lie in $\mathbb F_p$. Thus the label equations hold at $U$ on these jets. Ordinary coordinate differences in the higher slots need not have the increment weights of Witt differences.

**Auxiliary polynomial.** Use the simultaneous count W:1026–1189, precisely its pre-target version as used in VJ:7977–8004, on
\[
                (X_1,X_2),\qquad(X_2,X_1),\qquad(X_1+X_2,X_2).
\]
The degree parameter is $2A\ge s^6$, $s\ge 2^{\lceil 10^6/\epsilon\rceil}$, and the fraction excluded per system is $<1/100$. We get one nonzero $f$ of degree $\le2AP$. In each direction, upon writing the first coordinate as $G^e Y$, divisibility in $G_0$ is at least $(e-1-2\epsilon e)AP$ for $1\le e\le E$. Indeed the count is for $G^e$, and a Witt unit $Y$ has an $e$th root over the algebraic closure for $p>E$ by lifting its base. Use density of units for the polynomial identity. We make **no** assumption of nonvanishing at the prescribed label.

For $f_\alpha=\partial^{[\alpha]} f$ in the original coordinates, $\mathrm{wt}(\alpha)\le4sP$, the same substitutions with an additional Witt increment $\Delta'$ on the first coordinate retain divisibility by $G_0^{b_eP}$ on coefficients of $\Delta'$ through weight $P$. In detail the Teichmüller vector $[G_0]^{2E+s}$ is divisible by $G^e$ in the Witt polynomial ring by expanding $G-(G-[G_0])$ and using nilpotence of the zero-base ideal. Scale both increments by that vector before extracting coefficients. Unscaling costs at most $(2E+s)(4s+1)P<\epsilon AP$, as in VJ:3354–3381. Invariant derivatives lower degree, and the substitution and energy estimates used below are W:851–954.

For $j=1,2$ take $F_{\alpha j}=f_\alpha(X_1(Z),X_2(Z))$. For $j=3$ take the expansion of
\[
 f_\alpha(X_3-X_2+\Delta',X_2)
\]
through weight $P$ in $\Delta'$ and substitute $\Delta'=X_1(Z)+X_2(Z)-X_3(Z)$, all operations Witt. The omitted terms have index $>P$ at every label by the Witt difference rule. In each case use $g_{je}$ as $G$ and the remaining factors of $X_j$ as $Y$. This gives **polynomial**, not just numerical, divisibility by $g_{je}(U)^{b_e}$. The factors for different $e$ are relatively prime as polynomials, since their units digits are separate variables occurring monically and the digit sets are disjoint. We obtain
\[
 F_{\alpha j}\equiv f_\alpha(X_1(Z),X_2(Z)),\qquad
 d_j(U)\mid F_{\alpha j},\qquad
 \deg F_{\alpha j}\le (2+4/E)AkP,\quad
 \operatorname{energy} F_{\alpha j}\le2AsP.                               \tag{66}
\]
In the third case first do the linear change and truncation in independent variables, then the digit substitutions. This order is important for the degree bound.

**Eliminating a base zero.** VJ:3383–3543, the identity in the derivative ideal with $m=2,a=2A$, gives a nonzero ordinary polynomial $B_{\rm el}$ of degree $\le L$ and multipliers $R_\alpha$ of degree $\le LP$ such that
\[
            B_{\rm el}(X_0^P)=\sum_{\mathrm{wt}(\alpha)\le4sP}R_\alpha(X) f_\alpha(X)
\]
in two Witt variables. Here the recurrence starts at $2A$ and has $2(s-1)$ steps $u\mapsto u(1+u)$, so both bounds follow from $2s((4A)^{2^{2s}}+2)<L$. The following are six representatives, two per mark, agreeing on the specified jets. Set $m_{aj}=d_j,\ m_{bj}=t_0d_j$. We claim
\[
 \begin{array}{c|c|c|c}
    &\text{divisor}&\text{degree bound}&\text{energy bound}\\ \hline
 F_{aj}&m_{aj}(U)&k(D_0-\delta)P&CP\\
 F_{bj}&m_{bj}(U)&k(C-1)P&CP
 \end{array}                                                               \tag{67}
\]
with common nonzero value at $z_*$. Omit finitely many $p$ to preserve the target factors and the determinant in (64). If some $f_\alpha$ is nonzero at the target, use $t_0(U)F_{\alpha j}$ for both representatives, by (63) and (66).

Otherwise write $B_{\rm el}=\sum\lambda_\beta X^\beta$ and choose a row of (64) with $\sum\lambda_\beta \bar v_\beta\ne0$ at the target. Put $V_0=\sum\lambda_\beta v_\beta(U)$ and $W'=\sum\lambda_\beta w'_\beta(U)$. The row equations and the derivative identity imply, for **each** $j$,
\[
        d_*(U)V_0-t_0(U)d_*(U)W'\equiv\sum_\alpha T_\alpha F_{\alpha j},
\qquad T_\alpha=d_*(U)u(U)R_\alpha(X_1(Z),X_2(Z)).
\]
All that is needed here is a common value on jets. Split
$T_\alpha=A_\alpha+t_0(U) C_\alpha$ by the exponent $kMP$ of the base slot of $\theta$, with lower exponents in $A_\alpha$. Set
\[
 \begin{split}
 F_{aj}&=d_*(U)V_0-\sum_\alpha A_\alpha F_{\alpha j},\\
 F_{bj}&=t_0(U)\left(d_*(U)W'+\sum_\alpha C_\alpha F_{\alpha j}\right).
 \end{split}
\]
The low representatives all agree since the multipliers are common. They take the stated nonzero value since the subtracted derivatives vanish there. Divisibility follows from (66) and $d_j\mid d_*$. This is why three different high representatives can replace the one common high divisor in VJ.

Here $\deg T_\alpha\le kL^4P$, $\operatorname{energy} T_\alpha\le sLP$, using the substitution rule. In $A_\alpha$ positive slots of $\theta$ cost at most that energy. With the slots of $\theta$ fixed, $X_j$ has ordinary degree in the digits at most $1+E^2$, and $d_*u$ at most $1+\sum_{j,e}b_e<L$. Hence $\deg A_\alpha\le(kM+L^3)P$. Also $\deg(d_*V_0)\le(k(D_0-c)+L+2)P$ by (64). Equations (63) and (66) now give the low bound in (67), including its $\delta$ saving. The high bound and both energy bounds follow by addition of degree and energy under products. The exponents used for (67) are ordinary polynomials in a **fixed** number of digits before passing to slots. The number of derivatives makes no contribution to these degree bounds.


### 1.22 The six matrices and their saving

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | class], continuation of §1.21.** Let $\nu$ index $(a,j),(b,j)$, with the first probe numbered 1. Use
\[
 D_a=D_0-\delta/2,\quad D_b=C,\quad
 J=\lfloor\rho T\rfloor,\quad j_0=\lfloor J/2\rfloor,\quad
 h_\nu=m_\nu^{T-4J},\quad l_\nu=\lceil kD_{a\ {\rm or}\ b}T\rceil+J-\deg h_\nu .
\]
One has $J\le l_\nu\le k^2 T$ since $\deg d_j\le 2kA+L$ and $D_0\ge M$. At each label $z$ use disjoint row blocks with entries
\[
 S_{z,\nu}[(\nu,I),R']=[u^{R'}]\big(h_\nu(z+u)(z+u)^I\big),
          \qquad |I|\le l_\nu,\quad |R'|\le J                                      \tag{68}
\]
and zero elsewhere. Write $S_\nu$ for the target blocks restricted to $|R'|\le j_0$. The full row count $r$ and restricted column count $b_1$ satisfy
\[
 r=\sum_\nu\binom{f_0+l_\nu}{f_0},\quad b_1=\binom{f_0+j_0}{f_0},\quad
        \log r\le H_o,\quad \log(r/b_1)<n.
\]
Indeed $f_0\le k^2$, $j_0\ge\rho T/3$ and $r/b_1\le6(3k^2/\rho)^{k^2}$. Each $S_\nu$ has rank $b_1$, by translated monomials and $h_\nu(z_*)\ne0$. The ordinary and Witt increments are independent.

**Target saving.** For any embedding, the crude bound on the log norm in (68) is
\[
   \log^+\|S_{z,\nu}\|_v
       \le (kD_{a\ {\rm or}\ b}+1)T\log^+\|z\|_v+k^5T.                     \tag{69}
\]
Here matrix norms are maxima of entry norms. The coefficient sum of $m_\nu$ is $\le(kL^{10})^L$ from the digit factors and the single monomial $t_0$. Translation costs a further factor $2$ per degree beyond the power of the maximum modulus. In particular the target costs $\le3TH_o$ by the digit bound. Write $l_{je}=\deg g_{je}=\lceil kw_{je}\rceil+1$. In a term of Taylor order $\le J$ at least $T-5J$ complete copies of $m_\nu$ can be left intact. This assertion is termwise even when some local modulus is below one. At infinity retaining the copies of $g_{jE}$ from those factors improves (69) on the low block to
\[
 \frac1T\log\|S_{aj}\|_v
   \le (D_a+2/k)H
        -(1-5\rho)\frac{b_E}{E}(H'-x_{jv}).                               \tag{70}
\]
Indeed reserve $(T-5J)b_E$ factors at their constant values before taking absolute values. The remaining degree is reduced by $(T-5J)b_E l_{jE}$. The original coefficient sum and binomial count still bound the residual expressions (or expand the factors and use the bound on the number of subsets). Use $l_{jE}H/k\ge w_{jE}H$ and (63). The overhead beyond $(kD_a+1)TH/k$ per $T$ is $\le k^5+(kC+1)(4\Delta+1)+2b_E(1+\delta_K)<H/k$ by (60).

At each finite place choose the high block for the mark supported there, or any high block elsewhere. The common power of $t_0$ and the disjoint supports across marks give the upper bound
\[
 \frac1T\sum_{v\ {\rm finite}}n_v\min_\nu\log\|S_\nu\|_v
 \le -(1-5\rho)\left(MH+\sum_{j,e}b_e\nu(I_{je})\right).
\]
Here $\nu(I_{je})$ denotes the normalized log of the ideal norm as before. No excess ideal is needed in the saving. At infinity choose the low block for an index attaining $m_v$. Since
\[
 D_g H-\sum_{j,e} b_e\nu(I_{je})
    =\frac{b_E}{E}\sum_j(H'-L_j),
\]
(62) makes the archimedean and finite estimates add to
\[
 \frac{1}{TH}\sum_v n_v\min_\nu\log\|S_\nu\|_v
  \le-\delta/2+2/k+5\rho D_0+40Ad(1+\delta_K)/H
  \le -(C+1)\zeta .                                                        \tag{71}
\]
This is the required $\zeta TH_o$ saving. In particular the loss from archimedean places approaching *different* marks was not silently set to zero.

**Simulating all differences.** For each $\ell$ take five helpers with the same center $z_\ell$. Put $b_s=\lfloor e^{-10X}T\rfloor$. In the matrix indexed by $|R'|\le J$, $|\alpha|\le j_0$, lift
\[
              \binom{R'}{\alpha}(z_*-z_\ell)^{R'-\alpha}
                        \pmod{\ell^{b_s}\mathcal O_K}
\]
(with zero for noncomparable exponents unless $R'\ge\alpha$) to integers of $K$ of sup norm $\le\ell^{b_s} e^\Delta$. Call it $M_\ell$. For $\nu\ne1$ set
\[
            D_{\ell,\nu}=(S_{z_\ell,1}-S_{z_\ell,\nu})M_\ell .
\]
Then $D_{\ell,\nu}\equiv S_1-S_\nu\bmod\ell^{b_s}$ by ordinary Taylor translation, since omitted terms are divisible by $\ell^{s(J+1-j_0)}$ by (65). Equations (65), (69) give $\log^+\|D_{\ell,\nu}\|_\infty\le k^{30}T\log\ell\le e^{-150X}T H_o$, including the summation over at most $r$ columns. There are at most $e^{999X}$ helpers.

**One certificate for all blocks.** For each of (67) use
\[
      \Phi_\nu=\sum_{0\le j\le J}
             \binom Tj F_\nu^{T-j}(F_1-F_\nu)^j .
\]
Equations (66) and (67) hold through every weight **strictly below $P$**. Thus omitted terms have index at least $(J+1)P>\rho TP$. These six polynomials agree with $F_1^T$ on the required jets at all labels. Each is divisible by $m_\nu(U)^{T-J}$, in particular by $m_\nu(U)^{T-2J}$. The degrees are at most $kD_{a\ {\rm or}\ b}TP$ by $\rho C<\delta/2$, the energies at most $CTP$.

For precision, the stronger index assertion follows because $U$ is constant in weights $<P$ and the terms omitted in the third mark have weight $>P$, by the Witt difference rule. All other identities are polynomial identities or consequences of those congruences by multiplication and addition. There is no division by a jet vanishing at the target.

Apply the separation in VJ:4221–4266 to each $\Phi_\nu$. First remove the $T-2J$ factors. In each monomial divide the base exponents by $P$ with remainder, restoring those factors in the ordinary polynomial in $U$. The leftover Witt degree is at most $CTP+f_0(P-1)\le(C+1)TP$ by energy. For independent ordinary variables $Z'$ replace each ordinary polynomial at $U$ by its Taylor expansion around $Z'$ through order $2J$. On the product of jets of Witt weight $\rho TP$ and ordinary order $J$, $U-Z'$ becomes $\xi_0^P-u$ for the two increments. Thus the omitted terms vanish. The new polynomials $\Psi_\nu$ are divisible by $h_\nu(Z')$, have ordinary degree $\le k D_{a\ {\rm or}\ b} T$, Witt degree $\le(C+2)TP$, and common product jet $\Omega_z$ which is a unit at $z_*$. Translation and truncation of the ordinary polynomials can only lose $2J$ intact factors, explaining the fourth $J$ in $h_\nu$.

For each $|\alpha|\le j_0$, translate the truncated quotient $u^\alpha/\Omega_{z_*}$ back to $Z,Z'$ to obtain $V_\alpha$ of Witt degree $\le\rho TP$ and ordinary degree $\le J$. As in VJ:4140–4200 set
\[
 G[\alpha,(\nu,I)]=[(Z')^I]\big(V_\alpha\Psi_\nu/h_\nu(Z')\big).
\]
The polynomial quotient has ordinary degree $\le l_\nu$, since $\deg h_\nu$ survives reduction. Multiplication by (68) now extracts $[u^{R'}](V_\alpha\Omega_z)$ in each block, independent of $\nu$. This proves on the required Witt jets
\[
               GS_\nu\equiv I_{b_1}\quad(z_*),\qquad
               GD_{\ell,\nu}\equiv0\quad(z_\ell).                          \tag{72}
\]
The equations for $G$ are linear over $\mathbb F_p$, so solvability descends there. The degree bound is $(C+2+\rho)TP\le C_*TP$. All the matrices in characteristic zero were fixed **before** choosing $p$.


### 1.23 Algebraic transport with a fixed number of channels

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | universal], continuation of §1.22.** This is the change to VJ:1505–2143 which keeps the degree dependence polynomial. In this subsection a list has length $D'$ (unrelated to a field degree). Its **labels** are the target and the helpers, indexed by $i$. Heights of a family of transport matrices mean the sum, with absolute weights, of log-plus of the *maximum over the family* of entry norms at finite places and maximum absolute row sums at infinity. This is subadditive under products, including products aligned over the labels. Write
\[
 \begin{gathered}
 \gamma=10^{-4}/(4C_*),\quad q=\lfloor T/(\gamma n)\rfloor,\quad
 a=\rho\gamma/4,\quad L_0=4s^2,\quad W_0=\binom{s+2}{3},
 \quad\beta=a/L_0,\quad C_{\dim}=(2L_0/a)^{W_0},\quad\kappa=10^4/\beta,\\
 r_0=1+1/(20s),\quad A_w=w+w^2/(20s^2),\quad
 D_{\min}=100s,\quad D_{\max}=\max(D_{\min},d),\quad
 W=100s^3(1+sD_{\min})^2,\\
 \lambda=1/(10^6s^2W),\qquad L_-=B/(2W),\qquad
 C_m=\min\{r_0^j:j\ge0,\ j\in\mathbb Z,\ \lambda r_0^j\ge\kappa+1\},
 \qquad L_+=C_mL_- .
 \end{gathered}                                                            \tag{73}
\]
Each of $W,\lambda^{-1},C_{\dim},C_m,\beta^{-1},\kappa,\gamma^{-1},s^{100s}$ is $<R$ by (59). In particular $B/(2R)\le L_-\le L_+\le RB$ and $100RB<X$. We will use $L_-,L_+$ only for the two alphabets whose symbols are copied to the outside vertices in §1.24.

**Packet input.** Use W, Lemmas 5.1–5.2, 6.1–6.3 and 7.2–7.3, as in VJ:1659–1820. To make the hypotheses and conclusions explicit, take its sign matrix $\mathcal A$ with $n$ rows and $f_0$ columns, possible since $f_0\le Q$ and $Q^2\mid n$. Write $y_{ij}=(\mathcal A z_i)_j$. Its formal lift will be as specified below. The central translations are $\tau_{ij}=1+y_{ij}E_{1,s+1}$ in the upper unitriangular group. In a certificate completion we have a ring map to $W_s(\mathbb F_p)$ for every coefficient used, inverting $J_0$ if necessary. We use the full Witt images, not just base slots. Polarizing $G$ is allowed since $C_*TP\le10^{-4}nqP$. The extension commutes with Witt translations, preserves the grading, and has channel degree $\le sqP$. Thus (72) holds at the encoded labels through weight $\rho TP$ also for independent increments of the channels.

For a mask $g$ the packet at $g$ has dimension $b$. It has a section $F_g:\mathbb F_p^b\to V$ of a common projection $\pi$, with $V$ the dual of the Carnot degree $\le L_0qP$ polynomials on normal forms. Here $d_V=\dim V$ is polynomially bounded in $p$ and $1\le d_V/b\le C_{\dim}$. The packet uses coefficients in the normal-form increment up to weight $aqP$, and $\pi$ tests the monomials of that weight range. In a first-superdiagonal direction $e(t)=1+tE_{u,u+1}$ the packet of $g e(t)$ depends only on $t\bmod p$ by the right stabilizer. For a fixed tuple of output masks $\boldsymbol\delta$ substitute the central entries of $N(\delta_j^{-1}L_j)$ into the extension, where $N$ denotes normal form and $L_j$ are independent variables. Pair the result times each monomial test of $\pi^{\otimes n}$ against $V^{\otimes n}$. The per-channel degree is at most $(s^2+sa)qP\le L_0qP$. This defines a decoder on $V^{\otimes n}\otimes\mathbb F_p^r$. On a pure tensor $v$ with all but at most $\beta n$ factors in the corresponding packets at $\tau_{ij}\delta_j$, and a vector $x'\in\mathbb F_p^{b_1}$, it gives
\[
 \begin{array}{ll}
 \pi^{\otimes n}(v)\otimes x' &\text{on } v\otimes S_1 x'\quad(i=*),\\
 0 &\text{on } v\otimes D_i x'\quad(i\ne *) .
 \end{array}
\]
Indeed centrality gives the prescribed increments at the encoded point. The unrestricted factors use weights at most $L_0qP$ by invertibility of translation, so the total is $\le(a+\beta L_0)nqP<\rho TP$. No extension of the finite field in this decoder is required.

**Transport claim.** We construct $R_{ij}\in\mathrm{GL}_{D'}(K)$, independent of $p$, for all labels and channels, with $\log D'\le H_o^{3/2}$. The common uniform lists of input and output masks have alphabet sizes $m_-,m_+$ with $\log m_-\le B,\log m_+\le C_mB$. At label $i$ and channel $j$ the output masks are left translated by $\tau_{ij}$. Integrality holds at each simulation prime, and
\[
 \begin{split}
 R_{ij}&\equiv R_{*j}\pmod{\ell^{b_s}}\quad(i\in I_\ell),\\
 \sum_j h(R_{*j})&\le\zeta TH_o/4,\qquad
 \sum_j h(\{R_{ij}:i\ne *\})\le e^{-200X}TH_o.                              \tag{74}
 \end{split}
\]
For a matrix $R'$ taking one list to another use the discrepancy
\[
 \mathcal E(R')=(R'\otimes 1_V)\mathbf F^- -
                     \mathbf F^+(R'\otimes 1_b)
\]
at a sufficiently large certificate prime, where the bold maps are the lists of sections in block diagonal form. Leakage is its rank divided by list length times $b$, with the whole product in the denominator. We need
\[
 \mathcal E(R_{ij})=E_{ij}+E'_{ij},\qquad
 \operatorname{codim}\bigcap_i\ker E_{ij}\le e^{-\lambda B}D'b,\qquad
                \operatorname{rank} E'_{ij}\le e^{-\kappa B}D'b.            \tag{75}
\]
Leakage is subadditive by expanding the product, invariant under inversion and common left translation by packet equivariance and the common projection, and averages on direct sums. A permutation costs at most its mismatch fraction. For distributions on the **formal** masks below we may therefore charge total variation distance, matching uniform lists after repetition. Coincidence of different masks on evaluation only helps.

**Hermite layers.** For $W_0/q\le\sigma\le1/4$ with $2W_0\sigma/a\le1$, set
\[
 \nu=\lfloor\sigma q\rfloor,\qquad
 m=\left\lceil L_0 q/(\sigma\nu)\right\rceil\le3L_0/\sigma^2,\qquad
                         m\nu\le3L_0q/\sigma .
\]
Use the matrix $R_t$ of polynomial translation by $t$ on degrees $<m\nu$ sampled at $0,\ldots,m-1$ through order $\nu-1$. It transports $g e(j)$ to $g e(t+j)$ for $0\le j<m$, $\nu$ copies per node, with leakage $\le C_a\sigma$ where $C_a=2+8W_0/a$. VJ:1783–1820 only uses the reduction of $t$ for this rank estimate, so it holds over $K$. We also use a scaled line $g e(\alpha j)\to g e(\alpha(t+j))$ with the **same** matrix $R_t$ for any fixed $\alpha\ne0$ in $K$, excluding finitely many certificate primes. In W:2764–2897 replace the packet polynomial $w(X')$ by $w(\bar\alpha X')$ at the scaled nodes. Its degree is unchanged and the Taylor coefficients are multiplied by $\bar\alpha^h$. The aperture and dimension losses are unchanged. Thus a large $\alpha$ need not be charged in the matrix height.

For a common $m,\nu$ and shifts with archimedean moduli $\le S$ and common clearing denominator $J_0^u$, ordinary and inverse layers have height at most
\[
                    30m\nu(\log(2+m+S)+u\log J_0).                      \tag{76}
\]
For $t\equiv t_*\pmod\ell$ at the simulation prime of a helper, use instead
\[
          \widetilde R_t=\sum_{h<b_s} c_h[Z^h]R_{t+Z},\qquad
 c_0=1,\quad c_h\in\mathcal O_K,\quad c_h\equiv(t_*-t)^h\pmod{\ell^{b_s}},
 \quad \|c_h\|_\infty\le e^\Delta\ell^{b_s}.
\]
This is possible by (61) and rounding since $\ell\nmid J_0$. The matrix is unitriangular in monomial coordinates, is integral at all simulation primes ($m<\ell$ for all), and agrees with $R_{t_*}$ modulo $\ell^{b_s}$. The bound (76) now has the additional term $b_s e^{-399X}H_o+\Delta$, even for a layer with varying assigned primes. Indeed the cardinal polynomials have coefficient sums at most $(m+1)^{(m+1)\nu}4^{m\nu}$ and common denominator $(m!)^{2\nu}$ by W:2895–2916. Specializing $t$ costs a further common denominator $J_0^{um\nu}$ and archimedean factor at most $(2+m+S)^{m\nu}$. The $c_h$ cost nothing at finite places. This proves (76) and its variant by bounding row sums. At each node the coefficient $[Z^h]$ in row order $a'$ is $\binom{a'+h}h$ times row $a'+h$ of $R_t$ if $a'+h<\nu$. The output mask is constant within this node. Thus the additional leakage is $\le C_{\dim} b_s/\nu\le e^{-8X}$ when $\sigma\ge e^{-X}$, exactly as in VJ:1848–1857. We never interpolate an entire Witt vector as a function of its residue.


**Formal masks.** Work over $\mathbb Z[Z_1,Z_2]$ with specialization $(Z_1,Z_2)=(\xi,1/J_0)$. Represent each $y_{ij}$ by $Z_2\sum_{a<d} y_{ij,a} Z_1^a$ from (61). The lifts satisfy
\[
 \log^+\max_a|y_{*j,a}|\le3H_o/k,\qquad
 \log^+\max_a|y_{ij,a}|\le e^{-389X}H_o\ (i\ne *),\qquad
             y_{ij}\equiv y_{*j}\pmod{\ell^s}
\]
coefficientwise in the last congruence. This follows by additivity, (60), (65) and $f_0\le Q$. These formal representatives are used only in masks. In particular powers of $Z_1$ are **never** reduced by a minimal polynomial.

On the grid $L' = r_0 L_{\rm old}$ starting at $L_-$ take a box of upper unitriangular masks with independent entries. At scale $L_{\rm old}$ and integer parameter $D_c$ the entry of step $w$ is uniform in the polynomials of bidegrees at most $(wD_c,wD_c)$ with each coefficient an integer of modulus at most $e^{A_wL_{\rm old}}$. We use equal numbers of all choices. At the two external scales $D_c=D_{\min}$, and their log cardinalities are bounded by $WL_\pm$ by counting coefficients. Write $L'$ for the next scale and $D_c'$ for its parameter. Keep $D_c=D_{\min}$ through $L_+$ and until the current scale is at least $100s D_{\max}\Delta$. Afterwards put $D_c'=\min(D_{\max},\lfloor r_0D_c\rfloor)$. Use the following two rules.

* At the initial steps with $D_c'=D_c=D_{\min}$, one can use monomial directions with integer shifts, the scaled lines above. If $D_{\max}=D_{\min}$, switch to the second rule as soon as the threshold and $L_+$ are reached.
* At all other steps use ordinary directions and polynomial shifts. Then $D_c'\le r_0D_c$ and the specialization of a shift of bidegrees $\le D_c'$ and coefficient log bound $2L'$ has all log moduli $\le4L_{\rm old}$ and a clearing denominator $J_0^{D_c'}$ with log $\le L_{\rm old}$, by (60)–(61).

We have $D_c=D_{\max}$ already at the first grid point $L_{\rm sk}\ge e^{-388X}H_o$. Indeed before the cap the increase factor of $D_c$ is at least $1+1/(25s)$ except on the last step. The scale at which it reaches the cap is at most
\[
       4\max(L_+,100sD_{\max}\Delta)(D_{\max}/D_{\min})^2
                           <e^{-389X}H_o
\]
by (60). In particular on all steps involving the nonconstant $D_c$ the combinatorial costs from bidegrees are negligible compared with $L_{\rm old}$. Quantitatively use $L_{\rm old}\ge B/(2R)$ throughout, and when $D_c'>D_{\min}$ also use $L_{\rm old}\ge100sD_{\max}\Delta$. In either case
\[
        10s^2\log(10R(1+sD_c')^2)< L_{\rm old}/(10^4s^2).                  \tag{77}
\]
This bound will also cover $s$-fold convolutions of coefficients.

**One step of expansion.** Update the entries one at a time in order of *decreasing step*, breaking ties in any fixed order. At an intermediate stage use the independent product law with already updated entries at the new bounds and all others at the old ones. For an entry $(i,j)$ of step $w$, start with $g$ of this mixed law and choose independently a polynomial $P'$ uniform in the new box for that entry. Transport by right multiplication by $1+P'E_{ij}$, then match to the next mixed law. Here and below we repeat lists to have the required independence.

For the last match, condition on the entries outside column $j$ and on the old entry at $(i,j)$. The latter is independent of the new $P'$, and adding it to $P'$ changes the law of the new entry by total variation at most
\[
       (1+sD_c')^2 e^{-A_w(L'-L_{\rm old})}.
\]
For each $h<i$ the other change is $g_{hi}P'$ in entry $(h,j)$ of step $q'=j-h>w$, **already updated**. Its bidegrees are at most $q'D_c'$, and its coefficient log bound is at most
\[
 (A_{q'-w}+A_w)L'+2\log(1+sD_c')
              \le A_{q'}L'-L'/(10s^2)+2\log(1+sD_c').
\]
Conditional on $P'$ these entries are still independent uniform variables before the shifts. Translating first these entries, then replacing the law of the one new entry, therefore costs in total at most $e^{-L_{\rm old}/(40s^2)}$ by (77). These variation bounds use that an interval of $2\lfloor e^b\rfloor+1$ consecutive integers loses at most $|u|e^{-b}$ of its mass under translation by $u$, and the union bound over coefficients. Conditioning on the unshifted entries in this order avoids treating $P'$ as independent of its own output.

To perform the move write $P'$ as a sum of products of $w$ first-superdiagonal parameters. In the first rule treat its at most $(1+sD_{\min})^2$ monomials separately. Split each of the two exponents as a sum of $w$ exponents at most $D_{\min}$, and the coefficient in $w$ digits of base $\lfloor e^{A_w L'/w}\rfloor+1$. For one digit term put the digit on one monomial and the appropriate number of base multipliers on the other monomials. The shifts in scaled coordinates are rational integers of log-plus at most $A_w L'/w+1$. In the second rule split the support into $w^2$ rectangles by splitting each interval $[0,wD_c']$ into consecutive pieces starting at $aD_c'$ for $0\le a<w$, the last containing the upper endpoint. Each rectangle is a monomial times a polynomial of bidegrees $\le D_c'$. The monomial is a product of $w-1$ monomials of bidegrees $\le D_c'$. Apply the same digit expansion coefficientwise to the residual polynomial, again using at most $w$ products of $w$ factors per rectangle, with log coefficients at most $A_w L'/w+1$. This works with signed coefficients and for $w=1$. Each product is realized by iterating
\[
       [1+xE_{ab},1+yE_{bc}]=1+xyE_{ac}\quad(a<b<c)
\]
along the consecutive indices. There are fewer than $3\cdot 2^w$ elementary moves per product. Pad with zero shifts, so the number of layers is fixed across all choices. It is $\le R$ for the entire grid step, by (73). All prefixes stay within the interval of indices $[i,j]$.

**Offsets in a mixed box.** For a prefix $F$ of this word, a node at $a'$ in the next elementary direction $e$ inserts the translation
\[
                  F e(a'\alpha) F^{-1}
\]
on the right of $g$, where $\alpha$ is the corresponding monomial in the first rule and 1 in the second. This accounts for the permutation from the list at $gF$ to the offset list and the reverse permutation at the output. In a step $l$ entry of this conjugate each term contains the node and at most $l-1$ other shifts. Its bidegrees are $\le lD_c$ in both rules, since $(l-1)D_c'\le lD_c$ in the second. For $m\le3L_0 e^{L_{\rm old}/32}$ the coefficient log bound at this entry is
\[
     (l-1)(1+1/(20s))^2 L_{\rm old}
               +L_{\rm old}/16+10s^2\log(10R(1+sD_c')^2)
                       \le (l-1/2)L_{\rm old}.                             \tag{78}
\]
Indeed expand both $F$ and its inverse as words of length at most $R$. The two sides of a matrix unit have total step $l-1$, giving at most $(2R+2)^{2s}$ terms and at most $(1+sD_c')^{2s}$ coefficient choices per term, covered by (77). For $l=1$ there are no other shifts.

For the induced displacement of an entry of $g$ of step $q'$, if it is still old, all its contributing factors from $g$ of strictly smaller step are old too. If new, use the new bounds for them all. With $A_0=0$, in either case the slack in the coefficient log bound is at least $L_{\rm old}/2$ before summing products, since $A_{q'}-A_{q'-l}\ge l$. Bidegrees remain in range. Thus by (77) the boundary loss for each offset permutation is at most $e^{-L_{\rm old}/4}$. This uses injectivity of translation for a fixed prefix and node and independence of $g$ from the chosen word, so the good partial bijection may be completed arbitrarily. It applies also to removal of the offsets, since the node and the shift in one direction commute. In particular there is no large multiplicative loss from the number of algebraic coordinates in this estimate.


**Paths.** Use an anchor $L_a=L_-$ for the first expansion to $L_+$, otherwise $L_a=L_+$. For a path from any grid point $\ge L_a$ to a larger grid point $L_e\le20H_o$ take on its steps
\[
 \sigma=e^{-L_{\rm old}/64}
              +e^{-L_a/64}\sqrt{L_{\rm old}/L_e}+\eta ,
\]
where $\eta=0$ except $\eta=e^{-X}$ on the path from $L_{\rm sk}$ to the first point $L_{\rm end}\ge10H_o/k$. This last path has at most $500X/\log r_0$ steps. We have $W_0/q\le\sigma$ since $q\ge H_o/(2\gamma n)$ and the second term is $\ge e^{-RB/64}/\sqrt{20H_o}$. Also $\sigma\le a/(2W_0)$, $\sigma\le1/4$ and $m\le3L_0 e^{L_{\rm old}/32}$. In addition $m\le60 L_0 e^{RB/32}H_o$ and $\log(m\nu)\le4\log H_o$, so every simulation prime exceeds every $m$ by (60). Thus the ordinary interpolations satisfy all the conditions above. The total path leakage and height are bounded respectively by
\[
          e^{-L_a/(10^4s^2)},\qquad R^5 e^{L_a/64}q L_e .                \tag{79}
\]
For leakage sum $\le R(C_a\sigma+2e^{-L_{\rm old}/4}+e^{-L_{\rm old}/(40s^2)})$ per step, using zero for a path of length zero. Each exponential in $L_{\rm old}$ sums to at most twice its first term. The square roots sum to at most $1/(\sqrt{r_0}-1)\le 60s$, and $500X e^{-X}/\log r_0\le e^{-X/2}$. These bounds give the first inequality by (59) and $L_a\ge B/(2R)$. For height each step uses at most $R$ layers of cost $\le 10^3 L_0 q L_{\rm old}/\sigma$ by (76) and the bounds on specialized parameters. Sum using the square root term.

One can realize all simultaneous laws by multiplying lengths. For one entry update use the product of the old mixed box size, the number of choices for $P'$, the next mixed box size and $m\nu$. This suffices for the initial independent choices, all the offsets, and matching the endpoint with its uniform list. Reuse the multiplicity during the word and take products across updates and paths. The log of any intermediate box size at scale $L'$ is $\le100s^3(1+sD_{\max})^2 L'$. Since $\sum L'\le 100s L_e$ and there are at most $60s\log H_o$ grid steps, the log of the total length for a path is $\le R^{10}((2d)^2 L_e+\log^2 H_o)$, including an endpoint for a zero-length path. This is where a polynomial cost in $d$ is permitted.

**Congruent correction along the middle path.** Let $L_b$ be the first grid point $\ge e^{-300X}H_o$. Then $L_{\rm sk}\le L_b/2<L_{\rm end}$ and all three boxes have parameter $D_{\max}$. Use (79) to reach $L_+$ by a matrix $P_0$ common to all labels and channels, then expand to $L_b$. Write $\mu$ with the scale as subscript for each box law. Match $\mu_b$ to the law of $hg$ with independent $h,g$ of laws $\mu_b,\mu_{\rm sk}$. The mismatch is $\le e^{-L_b/4}$ by the same boundary estimate, since the log coefficient bounds of $g$ are $\le A_w L_b/2$. For each $h$ left translate a copy of the following path. Expand $\mu_{\rm sk}$ to $\mu_{\rm end}$, match to $\tau_{*j}\mu_{\rm end}$, and go back via the translated reverse expansion. The central matching loss is $\le e^{-H_o/k}$, since only the central entry changes, within the degree cap, by coefficients of log-plus $\le3H_o/k$, and $L_{\rm end}\ge10H_o/k$. At output, undo the matching to the law at $L_b$ and the expansion from $L_+$ with all masks left translated by $\tau_{*j}$. The recipes at the ends work for **every** $\tau_{ij}$, with the same matrices. Only the middle from $hg$ to $\tau_{ij}hg$ needs a modification. This is VJ:1942–1990 with the new box estimates.

Write this middle before buffering by $h$ as alternating permutation and Hermite layers, starting and ending with permutations. Reverse layers are forward layers with negated shift. For helper $i\in I_\ell$ reduce the starting mask of each interpolation block and its shift coefficientwise into $[0,\ell^s)$. Keep the nodes, orders and directions unchanged, and use the corrected matrix with $t_*$ the original shift. All skeleton shifts use the second rule. The new lists on both sides agree coefficientwise with the old ones modulo $\ell^s$. Prescribe the original input masks at the entrance and the translated output masks with $\tau_{ij}$ in place of $\tau_{*j}$ at the exit. Before buffering, these masks and all block endpoints have step-$w$ bidegrees $\le wD_{\max}$ and log coefficients $\le e^{-380X}H_o$. Indeed the input and output use $L_{\rm sk}$ and the helper size bound, while the other endpoints use the reduced parameters, the node bound $m\le3L_0 e^{2X}$ and at most one elementary multiplication. The coefficient bound follows from (59)–(60), including factors $(1+sD_{\max})^{2s}$.

Keep every permutation edge which was a mismatch, charging its original loss. For a formerly matched edge from $u$ to $v$ we have $u\equiv v\bmod\ell^s$ coefficientwise. Write $u^{-1}v$ in one-entry factors in descending row order, so there are no cross terms. A step-$w$ polynomial is divisible coefficientwise by $\ell^s$. Split it into the $w^2$ rectangles above. Each term is a product of $w-1$ monomials times a residual polynomial, all of bidegrees $\le D_{\max}$. Multiply each monomial by $\ell$, dividing the residual polynomial by $\ell^{w-1}$. All $w$ factors are still divisible by $\ell$. Thus the commutator word uses at most $R$ elementary moves, each divisible by $\ell$. Every intermediate mask $u_0$ has step-$w$ bidegrees $\le wD_{\max}$ and log coefficients $\le e^{-370X}H_o$. To see the last bound expand inversion and products through step $s$. The log coefficient bounds multiply by at most $R^5$ after adding $1+\log (1+s D_{\max})^2+s\log\ell$, covered by (60). Specialization and clearing denominators of the shifts cost at most a further $2D_{\max}\Delta+2\log(1+D_{\max})$.

Use the same additional repetition $m\nu$ with $\sigma=e^{-X}$ throughout. For a move $u_0\mapsto u_0e(t)$ take at $hu_0$ the corrected matrix with $t_*=0$. Insert the offsets by matching $h$ on the offset side to $h'=hu_0 e(j')u_0^{-1}$ on the other side for each node $j'$. This is injective and the identical match works on the output side. Step-$w$ bidegrees of the conjugate are at most $(w-1)D_{\max}$ off the diagonal and log coefficients $\le L_b/2$ by the bound on $u_0$. Each boundary loss is thus $\le e^{-L_b/4}$. Complete one permutation and use its inverse at the other side, **also on the unmatched part**. The whole move is congruent to the identity modulo $\ell^{b_s}$, with leakage $\le C_a e^{-X}+e^{-8X}+2e^{-L_b/4}$. Compose and perform the repairs on disjoint edges in parallel, reusing the repetitions. This realizes precisely the target permutation modulo $\ell^{b_s}$ and the additional cost per layer is at most $R$ times the last leakage. This argument would fail if the helper labels agreed only in their evaluated residues and the matches had to be repaired by formal polynomials. The additive lifts (61) avoid that problem.

**Totals.** The number of middle layers including repairs is $\le R^6 X$, counting all their sublayers. Their parameters $m,\nu$ are common within each layer, padding by identities. Use identical endpoint numberings for all labels and channels after removing the left translates, as in VJ:2089–2100. The paths, buffer box and additional repetition together give
\[
           \log D'\le R^{20}\big((2d)^2 H_o+\log^2 H_o\big)\le H_o^{3/2}.
\]
The matrices are invertible, integral at all simulation primes and have the asserted congruences by composition. In (79) the $P_0$ leakage is $\le e^{-\lambda B}$. For the part following it, four paths cost at most $4e^{-(\kappa+1)B}$ and the extra costs are at most
\[
      2e^{-L_b/4}+e^{-H_o/k}
        +R^6 X(C_a e^{-X}+2e^{-8X}+2e^{-L_b/4}).
\]
Together these are $\le e^{-\kappa B}$ since $X=nB$, $n=k^{20}$, $\kappa<R$, $H>e^{X^4}$. The two terms in the discrepancy of this composition give (75). In the first term the kernel of the discrepancy of $P_0$ works simultaneously for every label.

Finally the target total height is at most
\[
     \gamma^{-1} T R^5 e^{L_+/64}(L_++2L_b+2L_{\rm end})
                  \le\zeta TH_o/4
\]
by $nq\le T/\gamma$, $k>e^{B^5}$ and $L_+<RB$. For the helpers the exterior part has the same bound without $2L_{\rm end}$. For each middle layer use (76) with its correction, $\sigma\ge e^{-X}$, $u\le D_{\max}$ and $\log^+ S\le e^{-369X}H_o$. The joint height bound is $\le q e^{-360X}H_o$, since $b_s\le2\gamma nq e^{-10X}$ and $D_{\max}\Delta+\Delta<e^{-X^2}H_o$. Thus the helper sum is $\le e^{-200X}TH_o$. The denominators are shared bounds **per layer**, independent of the number of different shifts, primes or embeddings. This proves (74)–(75).


### 1.24 Adelic comparison and conclusion for the three marks

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | universal], conclusion of §1.19.** Work over $K(i)$, totally imaginary, where here $i^2=-1$. Normalized local weights sum to one above each rational prime. The bounds (71) and (74) persist. The following gives the comparison in detail to isolate its dependence on coefficient field, number of alternative matrices and internal list length. It uses the functional and comparison lemmas specified in §1.19. Write $\mathcal H$ for the common geometric functional. It adds on tensor products, is nonincreasing under restrictions (linear operations at individual vertices), and for a direct sum on points of planar width $w$ gives $w\log\sum_j\exp(\mathcal H_j/w)$. Thus this expression bounds ordinary sums above. A wire of size $b'$ on two vertices has value their distance times $\log b'$. Use $F_v$ for the maximum norm at finite places and Euclidean norm at infinity, and $\mathcal L$ for sums of log-plus maximum norms at **all** places.

**The four vertices.** Use VJ:2293–2326 with
\[
 \begin{gathered}
 J_c=1000,\quad l=1/100,\quad G_0=2C_m,\quad c_0=l\beta\lambda/100,
 \quad t=c_0/(100(J_c+C_m+5)),\\
 A'=(-1,0),\quad L'=(0,t),\quad M'=(l,t),\quad T'=(l+G_0,0),\\
 S=|A'T'|,\quad w=(|A'L'|+l+|M'T'|+S)/2,\qquad e_{\rm gap}=w-S .
 \end{gathered}
\]
Here $w$ is half the perimeter, $t^2/6\le e_{\rm gap}\le t^2/2$, $100e_{\rm gap}\le c_0$,
\[
   (|A'L'|-1)+C_m(|M'T'|-G_0)\le5e_{\rm gap},\qquad
                  |A'L'|+l-|A'M'|\le e_{\rm gap}/10.
\]
These follow by rationalizing $\sqrt{x^2+t^2}-x$ and differentiating for the last detour. Put
\[
 h=TH_o,\quad N=\lceil e^{J_cX}\rceil,\quad m_*=\lceil e^{100X}\rceil,
 \quad\sigma_0=\zeta/2,\quad\alpha_0=\sigma_0/(2(\sigma_0+20)),
 \quad L_c=1+w\log(3/(2^{\alpha_0}-1)).
\]
By (59), (73), $w,S,|M'T'|\le4R$, $c_0^{-1}\le R^3$, $t^{-1}\le R^5$, $e_{\rm gap}^{-1}\le R^{11}$ for the reciprocal excess, and $L_c\le R^3$. In particular the explicit thresholds are
\[
 \begin{gathered}
 \log4<\beta\lambda B/4,\qquad G_0\log C_{\dim}+|M'T'|<19c_0B,\\
       L_c+|M'T'|+S\log C_{\dim}+(2w+e_{\rm gap})\log 2<85e_{\rm gap}B.                        \tag{80}
 \end{gathered}
\]

**Stack and local comparison.** Use the product matrix $\bigotimes_j R_{ij}$ with $n$-tuple input $x$ at $L'$ and output $y$ at $M'$. Copy their respective mask symbols to $A',T'$ before the left translations. Thus the tensor $W_i$ has the product entries at these copied symbols and zero elsewhere. Place each probe column index at $M'$ and row index at $T'$. Stack the $W_i\otimes D_i$ over all helpers, with their tag only at $M'$, obtaining $U$. Adjoin **all five** blocks $W_*\otimes (S_1-S_\nu)$ with $\nu\ne1$, to obtain $U'$. This is nonzero by disjoint support and invertibility. By (74) and the probe bounds
\[
 \mathcal L(W_*)\le\zeta h/4,\qquad
 \mathcal L(U)\le (e^{-200X}+e^{-150X})h,\qquad
 \mathcal L(U')\le4h .
\]
There is no sum of five target heights here, since a common bound works at every archimedean place and the probes are integral. The log entry count of $U'$ is at most
\[
              \log N+4n\log D'+2\log r\le10X H_o^{3/2},                  \tag{81}
\]
as $D'$ is a multiple of both alphabet sizes and there are $<N$ total tags. In particular $\sum_v n_v\log^+ F_v(U')\le5h$.

At each place above a simulation prime append the corresponding five helper blocks by a single linear map at $M'$, retaining the original blocks. The resulting tensor agrees with $U'$ through precision $b_s\log\ell\ge e^{-410X}h/2$ in log units by (74) and the simultaneous probe congruences. Thus the local approximation lemma VJ:2232–2278 gives
\[
       U\ne0,\qquad m_*(\mathcal H(U')-\mathcal H(U))<1.                    \tag{82}
\]
Indeed the sum of weights is at least $e^{900X}$, so the ratio $u$ of positive height to total precision is $\le10e^{-102X}$. For clarity, with $\Lambda$ the positive height, $R'$ the weight sum and $a'$ the common log precision, apply AC to the appended tensor and the residual. The first has geometric value at most $\mathcal H(U)$ and finite norm at most 1, the second is also a restriction at $M'$ of $U'$ and has finite norm at most $e^{-a'}$. For any $z>0$ take the AC parameter $\theta=wz/a'$. Outside these places the weighted upper error is $\le\theta\Lambda$. The sum rule gives
\[
     \exp((\mathcal H(U)-\mathcal H(U'))/w)\ge \exp(-uz)-\exp(-z).
\]
The common $\mathcal H$ for all $\theta$ is needed. Optimizing gives the upper bound $wu(1-\log u)/(1-u)$ for the difference, by continuity also for $u=0$. This proves (82).

Write $H_0=\mathcal H(U)$ and $C'=W_*\otimes S_1$ with a fixed tag at $M'$ in the format of $U$. Stack the $m$ words containing $C'$ in one position and $U$ in all others, tagging that position at $M'$, to obtain $X_m$. At each place choose the least probe in (71). Inserting $S_\nu$ and $S_1-S_\nu$ separately decomposes this tensor into $E_v+Y_v$. The second term is zero or a restriction at $M'$ of $(U')^{\otimes m}$ by retaining exactly one specified new tag and otherwise helper tags. Its value is at most $mH_0+1$ for $1\le m\le m_*$. With the first term nonzero, tags give the identity for maximum norms
\[
 \log\|E_v\|_v=(m-1)\log\|U\|_v+\log\|W_*\|_v+\min_\nu\log\|S_\nu\|_v .
\]
We have $m_*\mathcal L(U)\le\zeta h/8$. By (81) the Euclidean correction is at most $(\log m+10mXH_o^{3/2})/2\le\zeta h/8$ as $H_o>e^{X^4}$. These are the two uses of the relaxed length bound. Therefore the weighted sum of $\log F_v(E_v)$ is at most $-\sigma_0h$, while both positive log sums are at most $10h$ by the common $3h$ probe bound. W, Prop. 9.3 (finite list of decompositions, $h>2\log(2)/\sigma_0$), yields
\[
                            \mathcal H(X_m)\le mH_0+L_c.                   \tag{83}
\]

**Testing a position.** Define
\[
 P_0'=|A'L'| n\log m_-+l n\log D'
                +|M'T'|(n\log m_++\log b_1),\qquad
                     P_{\rm id}=P_0'+S n\log b .
\]
The comparison at VJ:2424–2463 gives
\[
 H_0\le P_0'+|M'T'|n,\qquad
   \mathcal H(W_*)+|M'T'|\log b_1\ge P_0'-5e_{\rm gap}X.                             \tag{84}
\]
In the upper construction start with a $(D')^n$-wire between $L',M'$, create the helper tag, probe row and column and output at $M'$, and send just the mask copies and row to the outside. The row excess is $|M'T'|\log(r/b_1)\le |M'T'|n$. For the lower construction on $W_*$ first place $L',M'$ at ordinate zero. Send the two within-fibre indices of sizes $(D'/m_\pm)^n$ outwards, recovering the invertible matrix on the outside. Subtracting these two wire costs gives equality at zero in the upper wire bound without the probe. By joint convexity (W, Prop. 10.1) and the upper bound's zero derivative there, the value at $t$ is at least that at zero. The mask detour is $\le5e_{\rm gap}X$.

Use W, Prop. 9.4 and Cor. 10.3 over $K(i)$ at the chosen unramified degree-one places. The fixed list is $U,W_*,X_{m_*},X_{m_*-1}$. All formats in the following finite calculation have bounded widths and polynomial size in $p$, since $d_V$ has that bound and $m_*,n$ are fixed **before** $p$. Thus the geometric rules hold for $H_p$ up to $o(1)$ with agreement on the fixed list. No uniform rate in $d$ is required. With a $d_V^n$-wire from $A'$ to $T'$ apply the transposes of the input sections at $A'$ controlled by the input symbols and the decoder at $T'$ controlled by the output symbols, retaining both symbols. Call this operation $\operatorname{Act}$. Its ideal outputs are zero on $U$ and $C_{\rm id}$ on $C'$, the latter being $W_*$ times a $b_1$-wire on $M'T'$ and a $b^n$-wire on $A'T'$ with fixed tag. In particular $H_p(C_{\rm id})\ge P_{\rm id}-5e_{\rm gap}X+o(1)$.

For both errors the bound is $P_{\rm id}-c_0X+o(1)$. Here is the rank calculation, to specify why no dimension dependent on the field has been dropped. Expand each channel into transported output sections and discrepancies. With at most $\beta n$ discrepancies the decoder gives the asserted ideal term, since $\pi$ kills a discrepancy. For more discrepancies form the stack of their expansions before masks, probe or decoding, with list indices at $L',M'$ and packet indices at $(0,0),(l,0)$. Put the label at $M'$, using just the target for the second error. In the horizontal rank cut split the discrepancies by (75). A pattern with $u$ common and $v$ individual errors has rank at most
\[
             (D'b)^n e^{-\lambda B u}\min(1,N e^{-\kappa B v}).
\]
The first factor of decay uses the quotient by the common kernel simultaneously for the stack. For the second sum ranks per label. Since $u+v>\beta n$, either $u\ge\beta n/2$ or $N e^{-\kappa Bv}\le2e^{-4J_c X}$. Summing at most $3^n$ patterns gives log rank $\le n\log(D'b)-\beta\lambda X/4$ by (80). In the vertical cut return to **unsplit** discrepancies. Each packet slice for a fixed label is in the tensor product of spans of $m_-+m_+$ sections per channel. The rank is at most $N(m_-+m_+)^n$. The rectangle bound of W, Cor. 10.3 now gives value at most $ln\log(D'b)-20c_0X+o(1)$, where $ln$ here means $l\cdot n$. Indeed $l\beta\lambda/4=25c_0$ and $t(J_c+C_m+5)\le c_0$. Moving packet indices outward, sending mask copies, forming the probes at $M'$ and sending just their rows to $T'$ for decoding costs at most
\[
 n\log b+G_0 n\log d_V+|A'L'| n\log m_-
                   +|M'T'|(n\log m_++\log r)+o(1).
\]
After adding $l n\log(D'b)$ the excess above $P_{\rm id}$ is $\le n(G_0\log C_{\dim}+|M'T'|)+o(1)$, proving the error bound by (80).

Finally take $m=m_*$ and share a test position at $A',T'$ by an $m$-wire. Test only this position of $X_m$, keeping the inserted position at $M'$. Call the result $Y$, its ideal version $Y_*$ and put $Z=(m-1)H_0+P_{\rm id}+S\log m$. By (83)–(84),
\[
 H_p(Y)\le Z+L_c+n(|M'T'|+S\log C_{\dim})+o(1).
\]
In $Y_*$ the surviving test position equals the inserted one. Copy it from $A',M'$ to $L'$ for a cost at most $(e_{\rm gap}/10)\log m+o(1)$ by W, Cor. 10.3. This gives a direct sum with all four tags. Thus $H_p(Y_*)\ge Z-5e_{\rm gap}X+(9/10)e_{\rm gap}\log m+o(1)\ge Z+85e_{\rm gap}X+o(1)$. For each fixed test position group the errors as the products of the target error with $U^{\otimes(m-1)}$ and the helper error with $X_{m-1}$, up to local reordering. Hence there are only $2m$ terms and
\[
 H_p(Y-Y_*)\le Z+L_c-c_0X+e_{\rm gap}\log m+w\log 2+o(1)
                \le Z+L_c+(w+e_{\rm gap})\log 2+o(1).
\]
The sum bound on $Y_*=Y-(Y-Y_*)$ contradicts (80) after cancellation and passage to the limit. This proves the claimed implication from the listed ATG inputs to (55), and thence by §1.18 to (56). The proof is on paper. In particular, a check of the supplied finite examples would not independently validate the imported tensor theorems or the new extension to algebraic labels.


### 1.25 The general problem, sizes and the role of a moving point

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | universal] for the reduction below.** The single modular function in §1.18 has no immediate analogue on an arbitrary Siegel variety. A different use of §1.23 is possible. The three required conclusions reduce by §1.15 to the following height bound on **one** representative per simple type. For a fixed dimension bound $g\ge1$ we seek fields and constants with
\[
 [k:\mathbb Q]\le F(g)D,\qquad
                h_{\rm st}(Y)\le F(g)(2D)^{c}\max(1+S_Y,G_Y).            \tag{85}
\]
The representatives and fields must allow the simultaneous construction of §1.15, and we must give an actual upper bound on $F$ and $c$. Here $G_Y$ is the largest good-diagonal sum of that section. There is no assumption that the original input has a generating point. In particular, using the discriminant of $F$ in (85) would leave a gap.

The argument in the next sections uses many **points in the same fibre** to extract a positive contribution from its invariant differential. Their purpose is to test a logarithmic Jacobian on the total space. The points can have height zero in the fibre. This requires a quantitative statement on avoiding low-degree relations and a separate estimate on derivatives of theta coordinates. A slope estimate on just the original point would do neither job.

**Size convention.** To make the comparison with the printed bound explicit, use integers $x\ge 10^6$ and set
\[
   F_0(x)=2^{(2x)^{100}},\qquad
   F_{j+1}(x)=F_j^{\circ x}(x),\qquad x_g=10^6(g+1)^2.                      \tag{86}
\]
The letter $F_j$ now denotes a function, not a ground field. These are majorants, and the choice of the power 100 is inessential. We spell out how to use them, in particular which recursions can be taken **before** a field degree is known.

* An algebraic description of size $x$ has at most $x$ scalar variables, coefficients, symbols of operations and logical connectives, polynomials of total degree at most $x$, and lists of length at most $x$ in expanded form. Where a matrix or rectangular list is given by its side bounds, expansion with at most $x$ indices of range $x$ is allowed at the expense of one $F_0$ step. Heights of coefficients are bounded by the absolute affine height $h(1,\text{entries})$, or equivalently for our upper bounds by the sum of the individual heights. When size is increased to $b$, a starting coefficient height $h_0$ is allowed to become $b(1+h_0)$. This convention is **linear** in $h_0$. Absolute heights, never the largest log modulus of an unbalanced coefficient, are used for data of small height.
* At size $x$, $x$ successive field operations, each on available entries, change rational-function degrees by at most $2^x$ times the input maximum. For heights use $h(ab), h(a/b)\le h(a)+h(b)$ and $h(a+b)\le h(a)+h(b)+\log 2$. For polynomial coefficient lists use convolution and the archimedean factor given by the number of terms. Equivalently keep pairs of expanded polynomials throughout and bound their coefficient sums at infinity by multiplying sums for products and adding sums for additions. A determinant, resultant, implicit differentiation where the derivative is nonzero, and a univariate gcd over a rational function field by the division algorithm all cost less than $F_0^{\circ 6}(x)$ in sizes and height multipliers. For example divisions of two degree-$x$ polynomials use at most $4(x+1)^2$ coefficient operations each and there are at most $x+1$ divisions in the gcd. Computing a determinant by permutation expansion uses at most $(2x+2)!$ operations for sizes up to $2x$. Clearing a list of denominators by their product and expanding in at most $x$ variables costs at most two more $F_0$ steps. The same bounds cover the height of the exceptional constants for a nonzero minor, leading coefficient or denominator. For a root of a nonzero degree-$b$ polynomial use the coefficient height plus $\log(b+1)$ by the local root bound. A nonzero constant $c$ contributes at most $2h(c)$ to the normalized weight of primes at which it is not a unit.
* We use elementary elimination over algebraically closed fields of characteristic zero, with the following numerical allowance. A formula of size $x$ can be tested by Boolean combinations of polynomial equalities with size and height multipliers $\le F_2(x)$. Indeed for one existential variable use disjunctive normal form and take the product of inequations. Branch on vanishing leading coefficients. For a nonzero equation take the monic gcd of all equations and remove its repeated factors using the derivative. Check that its degree is positive and it does not divide the product of inequations. With no nonzero equation, test that the product is not identically zero. Include zero denominators in the case splits, and handle universals by negation. In a single elimination, forming the disjunctions costs $\le 2^{2x}$ branches before the gcd tests. Even taking every possible degree sequence in $\le (2x+2)^4$ divisions of degrees $\le (2x+2)^3$ costs $<(2x+2)^{(2x+2)^6}$ more branches per disjunct. The divisions and clearing use the preceding arithmetic bounds. Thus one elimination costs at most $F_0^{\circ 30}(x)$, and iterating at most $x$ times with prenex conversion fits $F_2(x)$. Counts of a specified finite number $b$ of distinct solutions may be expressed with $b+1$ copies and equality tests, charging for their expanded input first. If a constructible condition with free variables $T$ is tested at independent indeterminates and at values of $T$ avoiding the nonzero polynomials of the test, it gives the same answer. We need no height bound for solutions of an arbitrary system.
* For later real sign tests one can use $F_2^{\circ 2}(x)$. Here is one elementary implementation to specify the quantitative input. In eliminating a real variable, branch on zero polynomials and take the squarefree part $P$ of the product of the remaining nonconstant ones. Every attainable sign pattern occurs at a real root of $P$, one of $P'$ or at one of the two infinities by Rolle's theorem. Use leading terms at infinity. At the roots of a squarefree polynomial $Q$ (take the squarefree part for the derivative), the signature of the trace form with weight $f$ on $\mathbb R[Z]/Q$ counts $\sum_{Q(t)=0,\ t\ {\rm real}}\operatorname{sign} f(t)$. Indeed a real factor contributes its sign and a complex pair contributes zero. Use the products of the input polynomials with exponents $0,1,2$ as weights. The three sign tests $1,s,s^2$ on $\{-1,0,1\}$ have invertible evaluation matrix, so the tensor product gives all pattern counts. Compute the signatures by symmetric elimination, using the sum of two basis vectors for a nonzero off-diagonal pivot if necessary. Branch on signs and clear denominators. This uses at most $3^x$ forms of dimension $\le(x+1)^2$ in one step, with at most $3^{(2x+2)^{10}3^x}$ sign branches and at most $(2x+2)^{12}3^x$ scalar operations per branch before expansion. Even $F_0^{\circ 50}(x)$ per variable suffices. Repeated elimination therefore fits the stated bound.
* We will repeatedly increase the size and a **linear** height multiplier together. For $j\ge1$ and $x\ge10^6$, a loop of length at most $x$ with at most 100 applications of $F_j$ per pass and ordinary polynomial costs between passes is bounded by $F_{j+2}(x)$. More generally a loop of length at most $F_j(x)$ and starting values at most $F_j(x)$ has the same allowance. Indeed first enlarge the argument to $F_{j+1}(x)$ and use one more $F_{j+1}$, absorbing products in one extra $F_j$ per pass. A fixed chain of at most 100 such costs of level $j$ fits $F_{j+1}$. We use the bounds also for lower inputs by increasing the argument to $10^6$. In particular **depth of recursion** and **number of marks or matrix entries** need separate accounting. None of these loops will have length equal to the varying number field degree.

For comparison with the archive, write $A_j(t)=\operatorname{ack}(j,t)$ with $A_0(t)=t+1,\ A_{j+1}(0)=A_j(1),\ A_{j+1}(t+1)=A_j(A_{j+1}(t))$. For $x\ge10^6$,
\[
                       F_j(x)< A_{j+4}(2x).
\]
For $j=0$ use $A_3(t)=2^{t+3}-3$ and the recursion for $A_4$. In the step, $A_{j+4}(2t)\le A_{j+4}^{\circ 2}(t)$, and $A_{j+5}(2x)$ starts from 1, so one must also allow for reaching $x$. A convenient stronger induction is $2 F_j(x)< A_{j+4}(2x)$. Starting at $2x$, iterating $A_{j+4}$ just $x$ times already exceeds $2F_{j+1}(x)$ by monotonicity and this strengthened bound. The other $x+1$ iterations from 1 more than reach $2x$. This proves the comparison. In particular $F_{22}(x_g)<A_{32}(g)$ for $g\ge1$, since $A_{31}(g-1)\ge A_4(g+2)>2x_g$ and $A_{32}(g)=A_{31}(A_{32}(g-1))$. We give the costs with slack below this threshold.


### 1.26 Several moving marked lines over a number field

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | universal], using the paper inputs of §1.19.** We need a stronger feature than the single line (55). Simultaneous contacts on different factors must cost **one** prime. I give the extension because the degree of the field will not be fixed in the height argument.

For integers $u\ge x\ge10^6$, say that $y\in K^r$ passes $(b,u)$ at scale $H$ if no nonzero polynomial over $K$ of degree $\le b$ and affine coefficient height $\le H/u$ vanishes at $y$. Write $d=[K:\mathbb Q]$. Assume
\[
 \begin{gathered}
 H\ge F_2(x+u)(2d)^{1000}(1+\delta_K),\qquad
 h(y_i)\le xH,\qquad 1\le r\le x,\\
 2\le d_i\le x,\qquad
 \mathcal M_i\subset\mathbb P^1(K),\quad
 |\mathcal M_i|=d_i,\qquad h(M)\le H/F_2(x+u)\quad(M\in\mathcal M_i),\\
                         y\text{ passes }(F_2(x),u).
 \end{gathered}
\]
Let $N$ be the sum of $\log Nv/d$ over finite places meeting **any** mark on the corresponding factor. Then
\[
                       \sum_i(d_i-2)h(y_i)\le N+H/x.                      \tag{87}
\]
Note the different arguments $x$ and $x+u$ of $F_2$. In particular increasing $u$ does **not** increase the required degree of algebraic avoidance.

**Constants and sizes.** Suppose otherwise. For this proof change the parameters of (59) as follows, retaining all definitions not replaced.
\[
 \begin{gathered}
 E=x^{40},\quad \epsilon=1/E,\quad s=2^{2^{x^{1000}}},\quad A=s^6,\quad
       L_{\rm el}=2^{2^{s^2}},\quad L=(L_{\rm el}u)^{10x},\quad B=2^{R^{2000}}.
 \end{gathered}
\]
Thus $M,c,\delta,C,\rho,\zeta,R$ are obtained from the new $L$, then $k,Q,n,X,H_o,T$ from the new $B$ and $C$. All inequalities of (60) still hold. For example $L_{\rm el}<F_0^{\circ 8}(x)$, the new $L,R,B,k,X,\exp(X^4)$ in order are bounded by $F_0^{\circ j}(x+u)$ at $j=12,14,16,18,20,22$, respectively. In particular $\Delta$ and all the mark heights are $\le e^{-X^3}H$. These inequalities also give all numerical hypotheses of §§1.23–1.24, independently of $u$. Below a pattern refers to the finite list of exponent vectors and choices of marks, not to a choice of a prime of $K$.

**Contact data.** Put $h_i=h(y_i)$. By §1.19 take integral representatives $z_i=(z_{i1},z_{i2})$ of the pairs $(y_i,1)$ and integral linear forms $M_{ij}$ cutting out the marks. Their coordinate ideals $\mathfrak g_i,\mathfrak c_{ij}$ have normalized log norms $\le2(1+\delta_K)$. At every infinity the log sup norms differ from the corresponding projective heights by at most $4d(1+\delta_K)$. Write
\[
 \begin{gathered}
  H_i'=h_i+e^{-X^2/2}H,\quad w_i=H_i'/H,\quad
  x_{ijv}=\log|M_{ij}(z_i)|_v-\nu(\mathfrak g_i\mathfrak c_{ij}),\\
  \mathfrak a_{ij}=(M_{ij}(z_i))/(\mathfrak g_i\mathfrak c_{ij}),
  \qquad L_{ij}=\nu(\mathfrak a_{ij})=\sum_{v\mid\infty} n_v x_{ijv}.
 \end{gathered}
\]
The values are nonzero by the test on $y$, and $0\le L_{ij}\le H_i'$, $x_{ijv}\le H_i'$. For each $i,v$ choose $j(i,v)$ minimizing $x_{ijv}$. Then
\[
 0\le \sum_{ij}(H_i'-L_{ij})
       -\sum_{v\mid\infty} n_v\sum_i(H_i'-x_{i,j(i,v),v})
                              \le 4x^2 e^{-X^2/2} H.                     \tag{88}
\]
In fact for two marks, the larger form value is bounded below by the norm of $z_i$ times their absolute determinant divided by twice the larger coefficient norm. Over all embeddings the negative log parts of each nonzero integral determinant cost at most its positive log parts by the product formula. They total less than $e^{-X^2}H$ even summed over all pairs. The normalization ideals can be included in this allowance. This proves (88) by pairing each other mark with the minimizer. No common archimedean minimizer is assumed.

At every finite place in $N$ take the maximum order $v_i$ among the $\mathfrak a_{ij}$ on each factor, choosing one maximizing mark. The unselected orders are bounded by those of pairwise determinants, by the adjugate identity with a locally primitive pair. Thus with $S=\sum_v (\sum_i v_i)\log Nv/d$,
\[
                  \sum_{ij} L_{ij}-e^{-X^2}H\le S\le 2x^3 H.
\]
Use VJ:3040–3079 with $a_v=\max(1,\lfloor\max_i v_i/E\rfloor)$ and $e_i=\lfloor v_i/a_v\rfloor\le 2E$. Group by the vector of exponents and the selected marks for all nonzero exponents, writing $I_\nu=\prod v^{a_v}$ for the resulting pairwise disjoint ideals. With $e_\nu^*=\sum_i e_{\nu i}$ this gives
\[
              \sum_\nu(e_\nu^*-1)\nu(I_\nu)
                       \ge S-N-(r+1)S/E .                                \tag{89}
\]
Indeed the loss is zero for $a_v=1$, and otherwise at most $(r+1)a_v$ in valuation units. For every individual mark include its remaining ideal with a private pattern of exponent 1, whether or not it shares primes with the main patterns. It will earn no finite saving. For each mark add one more private pattern with ideal $(1)$ and exponent $E$ on just that mark. Call these last patterns the padding. There are at most $(1+2Ex)^x+2x^2<s$ patterns. Each has at most one marked form with positive exponent per factor. Denote its exponent on mark $(i,j)$ by $e_{\nu,ij}$, zero when absent. Then
\[
     \mathfrak a_{ij}=\prod_\nu I_\nu^{e_{\nu,ij}},\qquad
 w_\nu=\nu(I_\nu)/H+
   \begin{cases}
      (H_i'-L_{ij})/(EH)&\text{for padding at }(i,j),\\
      0&\text{otherwise},
    \end{cases}
 \qquad\sum_\nu e_{\nu,ij}w_\nu=w_i .                                     \tag{90}
\]
Here and below the index $\nu$ and the normalized ideal norm function $\nu(\cdot)$ are distinguished by the argument. Set
\[
  b_\nu=\max(0,\lfloor(e_\nu^*-1-\epsilon)A\rfloor),\quad
  D_g=\sum b_\nu w_\nu,\qquad D_0=M+D_g.
\]
We have
\[
                  2\sum_i w_i+1/(2x)\le D_g/A\le 2x^3.                   \tag{91}
\]
The upper bound follows by summing (90). For the lower, (89) and the padding give at least $(\sum d_i H_i'-N)/H-20x^5\epsilon$, using $1/A\le\epsilon$, $\sum w_\nu\le 2x^3$ and $b_{\rm pad}/(EA)\ge1-3\epsilon$. The strict failure of (87) gives (91).

**Integral labels.** Use §1.19 to choose a generator $g_\nu\in I_\nu$ with constant archimedean targets $\nu(I_\nu)$, except that the padding target is $(x_{ijv}-L_{ij})/E$ at $v$. Thus for each mark the sum of targets with multiplicities $e_{\nu,ij}$ equals $x_{ijv}$. We have $\log\|g_\nu\|_\infty\le w_\nu H+2(1+\delta_K)$ and for padding the individual bound improves by $(H_i'-x_{ijv})/E$. Multiply all pairs by a positive rational integer $b_0$ clearing the excess ideals, taking the product of the norms of $(g_\nu)I_\nu^{-1}$ to exponents $e_\nu^*$. Its log is at most $4dsEx(1+\delta_K)$. All
\[
                b_0 M_{ij}(z_i)\Big/\prod_\nu g_\nu^{e_{\nu,ij}}
\]
are integral with log sup norm $\le e^{-X^2}H$ by the balanced targets and (60).

For the $m=2r$ entries of $X_i=b_0\mu_i z_i$, take $\mu_i\in\mathcal O_K\setminus0$ of sup norm $\le\exp(\epsilon H)$ such that there is no relation of degree $\le L_{\rm el}$ with integral coefficients of sup norm $\le e^{4cH}$. Indeed an identically vanishing relation in these $r$ scalars gives, from a nonzero multihomogeneous part, a nonzero relation in $y$ of degree $\le L_{\rm el}$ and affine height $\le4cH<H/u$. The dehomogenized monomials in each such part remain distinct. Otherwise it excludes at most $L_{\rm el}|\mathcal S|^{r-1}$ choices from a common box $\mathcal S$ of possible scalars, by the polynomial grid bound. Use the box of §1.20 with $|\mathcal S|\ge\exp(d\epsilon H/2)$. There are $\le\exp(5cdH l)$ possible polynomials by (61), with $l=\binom{L_{\rm el}+m}m<L$. Their total exclusion is smaller than the grid. Thus the labels satisfy the exact identities
\[
                       M_{ij}(X_i)=c_{ij}\prod_\nu g_\nu^{e_{\nu,ij}},
           \qquad c_{ij}\in\mathcal O_K,\quad
                      \log\|c_{ij}\|_\infty\le2\epsilon H.                 \tag{92}
\]
Use (64) with the $l$ monomials of total degree at most $L_{\rm el}$ in these $m$ entries. The transference proof applies since $h_i\le xH$, $\log^+\|X_i\|_\infty\le(x+2)H$ and $(x+2)L_{\rm el}<L$. Use the degree weights $w_i+2\epsilon$ for **both** entries of $X_i$, $w_\nu$ for $g_\nu$, $2\epsilon$ for $c_{ij}$ and the same weights for the independent rows, row multipliers and corrections as in §1.20. Use the same base, length and digit rules. The label length is $<kL^{10}$. The linear forms are fixed coefficients for every label, not digit variables. In (65) exclude primes dividing the norms of any $g_\nu$ or $J_0$, of total log weight $\le 5dx^3H$. Lift the $g_\nu$ first as there, then lift **each** entry of every $X_i$ to a multiple of $\prod_\nu g_\nu^{e_\nu^*}$ using the new generators and the old congruences. Define $c_{ij}$ by (92), which preserves all congruences. Lift the remaining rows and digits as before. In units of $\log\ell$ the common product costs at most $4s^2Ex<L$, the new $c_{ij}$ at most $2L$ (the fixed form costs $<1$), and the row corrections at most $5L^2+3skM$. Thus the bound $k^{20}\log\ell$ in (65) persists.


**One divisor per pattern.** For each tuple $\sigma$ of one mark per factor use a linear pair of coordinates $(U_i,V_i)$ with $U_i=M_{i,\sigma_i}$ and $V_i$ one of the original coordinates making the pair invertible. At certificate primes larger than a finite excluded set these changes are invertible over $W_s(\mathbb F_p)$. Call $\nu$ compatible if every positive exponent of the pattern is on a selected mark. Apply the argument VJ:3188–3381 to all these pair coordinates and, for each compatible pattern, to the substitution
\[
                            U_i=G^{e_{\nu i}}Y_i .
\]
This is a **single** $G$ for all $i$. We record the parameter check and the effect of constants. Impose the original, changed and substituted conditions on one polynomial, setting one $Y_i=1$ with $e_{\nu i}>0$ in each substituted condition. Thus every expression still has $m$ variables. The number of expressions is at most $1+x^x(1+(1+2Ex)^x+2x^2)<2^{x^3}$. Use $D'=AP,\ \tau=x^{-100}$ temporarily in VJ:3247–3333, so $m\tau\le\epsilon$ and $\tau e_\nu^*+\tau/(4m)<\epsilon/2$. For $u_s=\sum_{j<s,\ j>0}1/j,\ \Lambda=(m(s-1)+1)/u_s$, use the total degree cut $(m+\tau)D'$ and energy cut $\Lambda D'$. The atypical fraction in that count is at most
\[
 (1+m(s-1)^2/(A\Lambda))^{m(s-1)}\,128m^3/(\tau^2 u_s^2)
    \le 256m^3/(\tau^2 u_s^2).
\]
Indeed the log of the first factor is $\le m^2s^3/A<1/2$ and $2m(s-1)^2/A<\tau/(8m)$. Since $u_s\ge\log s$, multiplying this fraction by $2^{x^3}((2E+1)(m+1)+1)^m$ gives less than $\tfrac12(\tau/(2m))^m$. Thus the imposed coefficient conditions have positive-dimensional kernel. The degree and energy argument uses linear forms with **constant Witt coefficients**, for which the substitution rules follow from W:886–920 by specializing variables. This includes the inverses of the pair changes. Lower degrees from specializations cannot increase the number of atypical terms that need to be set to zero.

The resulting nonzero $f$ has total degree at most $(m+1)AP$ and in each original or pair-coordinate variable at most $(1+\epsilon)AP$, by the typical positive-slot degrees in all the unscaled expressions. In every compatible substitution the exponent of $G_0$ is at least $(e_\nu^*-1-\epsilon/2)AP$ before differentiation. This uses bihomogeneity in each independent $U_i$ at substitution and the upper bound on the **one** positive-slot contribution for $G$. Restoring the omitted variable by a Witt-unit root and taking derivatives of weight $\le2msP$ and increments of weight $\le P$ costs at most $(2E+s)(2ms+1)P<\epsilon AP/2$ by the calculation of §1.21. Thus $G_0^{b_\nu P}$ divides all retained coefficients.

For each $\sigma$ make all substitutions (92) for its selected first coordinates, with a separate increment on each, retaining total increment weight $\le P$. Restore the increments by substituting the differences of the two sides of (92) as Witt vectors. For each compatible $\nu$ the other factors are an allowed specialization of the $Y_i$, so we obtain one representative $F_{\alpha\sigma}$ divisible by
\[
            d_\sigma(U),\qquad d_\sigma=\prod_{\nu\ {\rm compatible}}g_\nu^{b_\nu},
                   \qquad U=Z_0^P
\]
in the digits. Individual polynomial divisibilities combine by the separate monic units digits. For all labels $F_{\alpha\sigma}$ agrees with $f_\alpha(X)$ through weights $<P$. The per-factor cap on the degree of the substituted first coordinate and its increment is $k(w_i+3\epsilon)$ by (90), (92) and $(1+2sE)2<k\epsilon$. The complement has the same cap. The original-coordinate invariant derivative does not increase any pair-coordinate bound, since addition of the original increments becomes addition of a constant linear transform of them. Consequently
\[
 \deg F_{\alpha\sigma}\le 2(1+\epsilon)AkP\sum_i(w_i+3\epsilon)
             \le k(D_g-A/(4x))P,\qquad
 \operatorname{energy} F_{\alpha\sigma}\le(m+1)AsP .                    \tag{93}
\]
One may first truncate in independent first-coordinate values and increments. Their joint weighted degree per factor is bounded by that of the original first coordinate, by homogeneity of Witt addition. Only afterwards substitute the digit polynomials.

**Nonvanishing and probes.** With $a=(m+1)A$ in VJ:3383–3543, the bounds in the derivative ideal identity are $\le L_{\rm el}$ and $\le L_{\rm el}P$. Indeed $ms((2a)^{2^{ms}}+2)<L_{\rm el}$. Put $d_*=\prod_\nu g_\nu^{b_\nu}$. Use §1.21's correction with the $l$ rows and $d_\sigma$ in place of $d_j$. In the multiplier $d_*(U)u_{\rm row}(U)R_\alpha(X)$ the degree in all digits other than the base, at a fixed Witt base variable $\theta$, is $\le(L_{\rm el}+1+\sum b_\nu)P<L^2P$, as the $X_i$ have their own linear digit variables. The energy is at most $s L_{\rm el}P$. Therefore the low part after division by $t_0(U)$ has degree $\le(kM+L^3)P$, as before. Here “low part” means the remainder. Also $\deg d_*\le kD_g+L$ and the full multiplier has degree $\le kL^4P$. With (93), the two representatives per tuple satisfy (67) with the same $D_0=M+D_g$ convention, and common nonzero target value. The degree $L_{\rm el}$ in the avoidance hypothesis was fixed *before* using the possibly very large $u$.

Use (68)–(72) with all these pairs of alternatives. The number of probes is at most $2x^x$, so $\log(r_{\rm rows}/b_1)<n$ still follows from $2x^x(3k^2/\rho)^{k^2}$, where $r_{\rm rows}$ denotes the row count. All divisor degrees fit since $D_g\le2x^3 A\ll M$. Their coefficient sums are bounded by $(kL^{10})^L$ since $\sum b_\nu<L$. At each finite place choose a high probe compatible with its main pattern, or any if absent. This saves the main finite log sum plus $MH$ with the factor $1-5\rho$ of §1.22. All remaining finite ideals have exponent $b_\nu=0$ or norm one. At infinity choose a low probe compatible with the $r$ minimizing marks. Each of their padding factors is available. The improvement in (70) is now
\[
                   (1-5\rho)\frac{b_{\rm pad}}E
                       \sum_i (H_i'-x_{i,j(i,v),v}).
\]

The precision in (88) matters. Replacing $e^{-X^2/2}$ in $H_i'$ by $\epsilon$ would be harmless in (91) but could overwhelm the **final** saving $\delta H$. We can use the much smaller padding here because the scalar choices $\mu_i$ are outside the contact bookkeeping. The degree and digit allowances $w_i+2\epsilon$ for the actual coordinates and $2\epsilon$ for $c_{ij}$ still suffice. The right side of (71) before its final inequality becomes
\[
                  -\delta/2+2/k+5\rho D_0+4x^2 A e^{-X^2/2}
                       \le -(C+1)\zeta .
\]
In particular one cannot pay the precision cost just by making the exponents $e_{\nu i}$ large.

For each simulation prime use one helper per alternative after the first. The total is $\le e^{999X}$, and the same ordinary Taylor matrix works for all the differences. Append all these blocks in §1.24 at the **single** vertex $M'$. They obey the common bounds of (81), with $N$ there still $\lceil e^{1000X}\rceil$. There is no modification of the rank cuts, as they use the total number of helpers and one target. All the remaining hypotheses of §§1.22–1.24 have been checked. Their contradiction proves (87).


### 1.27 A quantitative logarithmic Jacobian inequality

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | universal] from §1.26.** This is the other arithmetic statement we will use. It is important that the small parameters are in the same number field as the coordinates, and that different embeddings may use different maximizing charts.

Take $u\ge x\ge10^6$, $r\le x$ and $z\in K^r$ with $h(z_i)\le xH$ passing $(F_{11}(x),u)$ at scale $H$. Assume
\[
                H\ge F_{11}(x+u)(2d)^{1000}(1+\delta_K).
\]
Let $\mathcal S$ contain all infinite places and all places of nonintegrality of $z$, with $s(\mathcal S)=\sum_{v\in\mathcal S,\ v\ {\rm finite}}\log Nv/d\le xH$. A chart is a list of $r$ nonzero algebraic functions $f_i$ of indeterminates $Z=(Z_i)$ over $K$, on any branches at $z$, specified by polynomials over $K[Z]$. Use squarefree equations in the last variable, or replace by squarefree parts. We allow rational functions and compatible choices in a common extension. The list of charts has size $\le x$ and its coefficients have joint affine height $h_0\le H/F_{11}(x+u)$. Use branches with all logarithmic arguments nonzero and derivatives defined. With
\[
          J_f=\frac{\bigwedge_i d\log f_i}{\bigwedge_i dZ_i}
\]
we have, for arbitrary prolongations of the absolute values,
\[
        \boxed{\qquad\sum_{v\in\mathcal S} n_v
                     \log\max_f |J_f(z)|_v\le s(\mathcal S)+H/x.\qquad}    \tag{94}
\]
One may take the maximum over branches as well. A zero maximum at any included place makes the upper bound automatic. Here $n_v$ still denotes the absolute weight, so $n_v\log|\pi_v|_v^{-1}=\log Nv/d$.

I detail the changes to VJ:4275–4836. Their nonstandard small field is replaced by bounded polynomial tests. In this proof put
\[
        P_1=F_7(x),\qquad D_1=F_3(P_1),\qquad
                             \eta=1/(100P_1^2).
\]
We give the size checks below. Exceptional constants of total log height $\le P_1(1+h_0)$, including archimedean counting factors, have cost $<\eta H$. The proof takes place over $K$ even when a root used in a local comparison is outside $K$.

**Separated charts.** Suppose first each $f_i$ is a rational function in just $Z_i$. Use the reduced marking consisting of $\infty$ and all finite zeros and poles used on that coordinate. Write $F_i$ for the monic polynomial on the finite marks and $d_i=1+\deg F_i$. Add 0 if necessary to have $d_i\ge2$. Then $F_i f_i'/f_i$ is polynomial of degree $\le d_i-2$ since the logarithmic derivative has only simple finite poles and vanishes at infinity. Up to the coefficient costs, $\log\max_f |J_f|_v$ is bounded by
\[
       U_v=\sum_i\big((d_i-2)\log^+|z_i|_v-\log |F_i(z_i)|_v\big).
\]
The total over all places is $\sum_i(d_i-2)h(z_i)$ by the product formula. Outside $\mathcal S$ this is a sum of nonnegative local terms except for the coefficient costs, and each good prime of contact supplies at least one unit $\log Nv/d$.

To apply (87) without extending $K$, use the polynomial step of Belyi's construction on each line as in VJ:4325–4358. If there are $b>0$ geometric nonsplit marks, take the monic polynomial with just those roots, carry forward all marks and add the branch values. The only remaining nonsplit marks are among at most $b-1$ finite branch values. Continue until all split. Write $R_i$ for the resulting map and $S_i$ for its final marks, adding split marks if needed. For $E_i=(R_i^* S_i)_{\rm red}$ the formula
\[
                  \deg E_i-2=(\deg R_i)(|S_i|-2)
\]
follows by Riemann–Hurwitz, since the final marks include every branch value. The initial marking is contained in $E_i$. At good primes any extra contact with $S_i$ meets one of the extra preimages. Their weight is at most $\sum_i(\deg E_i-d_i)h(z_i)$ plus coefficient costs by applying the height bound to the product of the extra linear factors in homogeneous coordinates, defined over $K$. More explicitly, normalize a pair locally to unit maximum. The positive valuation of the normalized homogeneous value, summed with log weights, is at most the degree times the projective height plus the coefficient height and log number of terms, by the product formula. At excluded primes charge their weight from the coefficients and resultants ensuring the reduction identities. Also $h(R_i(z_i))=(\deg R_i)h(z_i)$ up to the coefficient costs. For the lower bound at a place compare the leading term to the others when the argument exceeds twice the sum of their normalized moduli at infinity or their normalized maximum at a finite place. At smaller arguments charge this threshold times the degree in log units. This proves the needed height comparison with the stated kind of error.

Apply (87) to the image tuple. After cancelling the extra preimages we may subtract the lower bounds for the $U_v$ outside $\mathcal S$. This gives (94) for separated charts, with the error of (87) plus the coefficient costs. This step uses the **union** of contacts on the image product. In particular there is only one copy of $s(\mathcal S)$ even if different factors meet marks at a common prime.

**Algebraic to generated charts.** Use the following generators on ordered subtuples, leaving the other entries fixed. At level one use $U\mapsto e+c(U-e)$ with $c\ne0$, and $(X_1,\ldots,X_l)\mapsto(1/X_1,X_2/X_1,\ldots,X_l/X_1)$. At level $b\ge2$ replace one variable by a monic polynomial of degree $b$ in it with polynomial coefficients in the other variables. A generated chart is a separated chart after a word in the generators. Translations are products of reflections. The change of chart on two variables followed by inversion divides one by the other. Its inverse is available by reversing the two involutions. Thus conjugating translations gives polynomial shears, and these operations also give all invertible linear changes.

Here is the domination by finitely many generated charts, with constants of small total height. In one algebraic argument $f$, take a squarefree polynomial $P$ over $K(Z)$ of degree $b$ annihilating it. For $b>1$ choose $\alpha$ among zero and the roots of $P'$ nearest to $f$ at this place. Put $r'=|f-\alpha|_v\le |f|_v$. In $P(\alpha+T)=\sum_i c_iT^i$,
\[
 |c_i|_v (r')^i\le C_v |P'(f)|_v r',\qquad
 C_v=\begin{cases}2^{2b}&v\mid\infty,\\
                \max_{1\le j\le b}|1/j|_v&v\ {\rm finite}.\end{cases}
\]
Expand $P'(f+T)$ as the product with roots at distances $\ge r'$, integrate with constant zero, and translate by $\alpha-f$. It follows by differentiation that
\[
         d\log f=(\alpha/f)d\log\alpha
              -\sum_i\frac{c_i(f-\alpha)^i}{P'(f)f}\,d\log c_i .
\]
Omit zero arguments. All coefficients have the indicated bounds with a factor at most 2 at infinity for the first. The new arguments have equations of degree at most $b-1$ over $K(Z)$ by eliminating a root of $P'$ with a resultant. Use squarefree parts, removing factors corresponding to identically zero arguments. One can also use the expression at $\alpha=0$ directly. Specializations preserve the required simple roots and nonzero denominators by the polynomial tests. Consequently wedging, and iterating on $b$, reduces the estimate to rational wedges. The bounds do not involve the height of the selected algebraic root as an element of a new number field.

For a rational wedge choose a linear change with small integer coefficients making all nonconstant numerators and denominators monic up to constants in the last variable $U$. Choose its last direction outside the top homogeneous zeros by the polynomial grid bound and complete by coordinate directions. Factor them as products of $U-\alpha$ over the algebraic closure of the function field in the other variables. Repeatedly use
\[
 d\log s\wedge d\log t=(d\log s-d\log t)\wedge d\log(t-s)
 \qquad(s=U-\alpha,\ t=U-\beta).
\]
Repeated roots in a wedge give zero. The surviving terms have one factor $1/(U-\alpha)$ times an algebraic Jacobian on the base, since the $d\alpha$ part drops out. Equations for root differences are given by resultants. In the last factor use the original monic polynomial $P(U)$ having that root. Taylor expansion at the argument gives
\[
 \max_{j<\deg P}\left|P^{(j+1)}(U)/P^{(j)}(U)\right|_v
      \ge c_v/|U-\alpha|_v ,
 \quad c_\infty=1/2,\quad c_v=\min_{1\le j\le\deg P}|j!|_v^{1/j}
     \text{ at finite }v .
\]
Indeed if the displayed maximum were smaller, the nonconstant terms in $P(\alpha)/P(U)$ could not sum to $-1$. The derivatives in the denominators are nonzero by the tests. Normalize $P^{(j)}$ to be monic, apply the corresponding generator or shear, then act on the base. This gives the required generated charts by induction on dimension, as in VJ:4645–4770. The ordinary Jacobian of the initial linear change occurs on both sides in the same way. At finite places the coefficients for sums cost only their maximum. The total over all places of the log losses, including factorials and the number of terms, is included in the coefficient allowance.


**Deleting a generator.** Take a first generator $b$ in one word and write the charts as $\theta_j\circ b_{\tau_j}$ where $b_1=b,b_0=1$ (identity), with just the chosen word using 1. Include the identity-coordinate chart among those using 0. At primes where the original tuple is integral this chart contributes a nonnegative log, so we may include all excluded finite primes for this operation in $\mathcal S$, including those over 2, for their small weight. Select a maximizing $j(v)$ at every place of $\mathcal S$. Use the interpolations in VJ:4423–4548 with
\[
           \lambda_0(t)=4t/(1+t)^2,\qquad
           \lambda_1(t)=t^2/(2-t)^2 .
\]
Choose the subscript $a=1$ if any archimedean choice uses 1 and $a=0$ otherwise. These maps have values $0,1,a$ at $0,1,\infty$. Write $Y=g_t(Z)$ for the interpolated map, $\Delta_t$ for its ordinary Jacobian in $Z$. At $0,1$ the map specializes to $b_0,b_1$ and at infinity to $b_a$. The map $(Z,t)\mapsto(Y,t)$ is dominant because at zero the Jacobian is nonzero.

For use over $K$ we give the local verification of the new-prime cancellation. Outside the enlarged $\mathcal S$, where $z,t$ are integral, if $Y=g_t(z)$ is nonintegral or $\Delta_t$ is not a unit, the additional charts $\psi$ below satisfy
\[
                  \max_\psi|\Delta_t J_\psi(Y,t)|_v\ge|\pi_v|_v^{-1}.     \tag{95}
\]
They use only strictly lower levels. Include unchanged coordinates as logarithmic factors, contributing norms at least one. A required zero of a fixed polynomial of $t$ is detected by the last slot its squarefree part, whose derivative is a unit at the good primes concerned. This is a separated slot. For other last slots use $t$.

1. For a homothety put $Y=e+(1+(c-1)\lambda_a)(U-e)$. Use $Y-e$ and detect the numerator or denominator of $1+(c-1)\lambda_a$. The pulled-back coefficient of $dU$ in $d\log(Y-e)$ is $1/(U-e)$.
2. For an affine chart put $\lambda_a=A/D$ reduced, $L_0=D-A+AZ_1$, $M_0=A+(D-A)Z_1$. Use $Y_1=M_0/L_0$ and $Y_i=DZ_i/L_0$ on the rest of the block. New primes require a zero of $D(D-2A)L_0$. The logarithmic tuple $(Y_1-s',Y_2,\ldots)$ pulls back, modulo $dt$, with coefficient
\[
                 \frac{D(D-2A)}{L_0(M_0-s'L_0)}
                          \prod_{i=2}^{l}Z_i^{-1}.
\]
If $D$ or $D-2A$ vanishes in residue, use $s'=-1$ or $1$ respectively to cancel that factor, and detect it in the last slot. The other factor is a unit. If only $L_0$ vanishes use $s'=0$.
3. For a monic change of degree $b'\ge2$ put $Y=G(U)=(1-\lambda_a)U+\lambda_a F(U)$, so $\Delta_t=G'(U)$. A new prime requires $|\lambda_a|\ge1$. If $|G'(U)|=|\lambda_a|$, use $Y$ and detect the denominator of $\lambda_a$ since a new prime requires $|\lambda_a|>1$. Otherwise take a nearest root $\alpha$ of $G'$ and $r'=|U-\alpha|<1$, by the factorization with leading coefficient $b'\lambda_a$ and exclusion of small primes. Expanding $G'$ and integrating gives $|Y-G(\alpha)|\le|G'(U)|r'$. Apply the Taylor bound above to the degree-$b'-1$ polynomial $\prod_{G'(\xi)=0}(V-G(\xi))$ with multiplicities. For some positive-degree derivative $P_j$ (order zero allowed) one obtains
\[
                         |G'(U) P'_j(Y)/P_j(Y)|_v\ge 1/r'>1 .
\]
This belongs to $K$ and thus gives at least $|\pi_v|_v^{-1}$, including when $\alpha$ belongs only to an extension. The normalized monic $P_j$ has coefficients polynomial in the unchanged variables and in $t$ after clearing a denominator $Q(t)$ split over $K$, since the only denominators come from constants and zeros and poles of $\lambda_a$. Scale $Y$ by $Q(t)$ using level one. Apply the monic polynomial $Q(t)^{\deg P_j} P_j(V/Q(t))$ to this variable, after normalization. Its degree in the moving variable has dropped, and the added logarithmic $dt$ term disappears in the wedge. This proves (95).

**Simultaneous interpolation at the embeddings.** Write
\[
           I_j(t)=\Delta_t J_{\theta_j}(g_t(z)).
\]
At $t=\tau_j$ this is the original Jacobian. At finite $v\in\mathcal S$ require $t\equiv\tau_{j(v)}\bmod v^{m_v}$ with $m_v\log|\pi_v|^{-1}$ the least positive multiple strictly exceeding all log-plus norms of the nonconstant coefficients of numerator and denominator of $I_{j(v)}$ expanded at the prescribed endpoint and separately divided by their constant terms. The chosen constant terms are nonzero, by the identity chart and the tests. This ensures exact equality of norms. The modulus ideal $I$ has
\[
              \nu(I)\le s(\mathcal S)+\sum_{\rm coefficients} h(c).
\]
At infinity use large $|t|$ for $\tau_{j(v)}=1$ or $a=0$, small $|t|$ for $\tau_{j(v)}=0$ when $a=1$. Thus there is always a nonempty large group. Expand in $1/t$ or $t$ respectively to get the desired norm within a factor of 2. It suffices to have $\log|t|$ above $q_v$ or below $-q_v$, respectively, with $q_v$ equal to the maximum of the local log-plus normalized coefficients plus $\log(100 P_1)$, using the finite list of expansions. The weighted sum of $q_v$ is bounded by the sum of their coefficient heights plus the constant. It is the **weighted sum** that matters, not $d$ times the maximum.

Increase the modulus at all places over 2, by multiplying by a common power of 2 and retaining the same prescribed residues to the increased precisions. Choose the least such power making $\nu(I)\ge\sum_{v\mid\infty} n_v(q_v+5)$. Choose reals $b_v$ equal to $-q_v-5$ on the small group and at least $q_v+5$ on the large group, with
\[
                     \sum_{v\mid\infty} n_v b_v=\nu(I)+\eta H .
\]
Their weighted absolute sum is at most $\nu(I)+\eta H+2\sum n_v(q_v+5)$. In particular the subsequent height bound is independent of how few large places there are.

There are at least $\exp(d\eta H/4)$ integral Chinese-remainder choices with
\[
                    e^{b_v}/4\le |t|_v\le e^{b_v}
                  \quad\text{at every infinite place}.
\]
Indeed choose $b\in I\setminus0$ by §1.19 with targets $b_v-\eta H$. In any solution coset, translate by $b\,\mathbb Z[\xi]$. Round to the point of real part $e^{b_v}/2$ and imaginary part zero in each archimedean component. The coordinatewise error relative to $e^{b_v}$ is at most $\exp(2\Delta-\eta H)$. One can still add arbitrary integral coefficients of modulus $\le e^{\eta H/3}$ times the $d$ basis vectors $b\xi^j$, proving the count. For every such choice,
\[
        \sum_{v\in\mathcal S} -n_v\log|t-\tau_{j(v)}|_v
                         \ge \nu(I)-\sum_{v\mid\infty}n_v b_v-\log 2
                         \ge-\eta H-\log2 .                               \tag{96}
\]
This handles the case where different embeddings attain their maxima on *different* words. For a small place in the archimedean group the subtracted endpoint is necessarily zero.

Use the charts $(\theta_j(Y),t-\tau_j)$ and the auxiliary charts of (95) on $(Y,t)$. Enlarge $\mathcal S$ to include the primes where $Y$ is not integral or $\Delta_t$ is not a unit. Multiply the Jacobians by $\Delta_t$ with zero log cost by the product formula. At the added primes (95) cancels their full new weight, and on the old set (96) gives the comparison with the original maximum at cost $\le\eta H+2\log 2$. This proves one deletion. All auxiliary charts are defined by the word and the chosen interpolation, before the value of $t$ is chosen.

**Finiteness, tests and error accounting.** For clarity here are explicit upper bounds on the computation behind this proof. In particular the recursion on words does not require an Ackermann index depending on their degrees.

* In the algebraic domination step, creating all successors of one current argument uses resultants, squarefree parts, and expansions of polynomials and wedges. For current size $b$ there are at most $b+1$ choices of the nearest argument and $b+2$ terms per expression, all degrees before expansion bounded by $(2b+2)^4$ for one resultant. Simultaneous processing of all arguments, including the list of exceptional coefficients, costs $\le F_0^{\circ 60}(b)$ per generation by §1.25, allowing the use of all formal root choices. The root equations can be taken to be the **same** resultant independently of which root is selected. Taking rational charts from all possible terminal arguments need only enumerate all ordered lists of length $r$ from the resulting list. The degree in the last algebraic variable drops at every generation and the initial degree is at most $b$. For rational wedges, expanding into linear factors and applying the exterior identity costs at most $(2b+2)^{4b}$ terms before the next dimension, and differences of roots use one resultant each. Integer linear changes can use entries $\le 2b^3+1$ by the polynomial grid argument, or after expanding the current lists increase $b$ to their size. Thus passing down one dimension costs at most $F_2(b)$. There are at most $x$ dimensions, giving $\le F_3(x)$.
* Deleting a generator leaves the remaining old words unchanged, except for adding a separated slot. The new nontrivial words involve just the active variables of that generator and one new variable. **They do not involve the active variables of other words.** For a generator described at size $b$ the list of its descendants in one step, including both possible interpolations, has size at most $F_0^{\circ 80}(b)$. Indeed only one critical-value resultant, its derivatives, clearing the indicated powers of linear factors, and shears are used. A polynomial shear is a product over monomials, each using at most $10(1+\deg)$ level-one moves and constants. A level-one generator has no nontrivial descendants. The degrees of the moving slots strictly drop along every path, so the entire forest of possible deletions, counted with multiplicities, has size $\le F_2(F_3(x))$ by processing it a generation at a time. This is stronger than termination by a lexicographic ordering.
* During the resulting actual path, expand the rational functions as functions of the **initial tuple and the new independent parameters**, recording all minors, exceptional constants and intermediate denominators. All compositions are dominant. At one step, including the height bounds on $q_v,\nu(I),h(t),s(\mathcal S)$, the current size and the multiplier of $1+h_0$ or $H$ increase to at most $F_0^{\circ 100}(b)$ from size $b$. For instance the total finite weight added is bounded by the sum of the new coordinate heights and $2h(\Delta_t)$, the archimedean contribution to $h(t)$ is bounded just after (96) by the weighted absolute sum there, and all evaluated coefficient heights follow by the arithmetic rules in §1.25. These estimates count every distinct expression in the enlarged list before taking a maximum. Hence even $F_5(x)$ suffices by the forest bound. The marking procedure has at most the current number of nonsplit marks in successive steps per line. It uses division by the split factors (their roots have the local root height bound), resultants for the critical values and squarefree images, and compositions, again at most $F_0^{\circ 100}(b)$ per stage. This gives the asserted common bound $P_1$, including all accumulated height multipliers and the number of deletions. If necessary test either interpolation choice when forming the bounds. Actual use requires just one per deletion.
* To guarantee the algebraic tests, keep the initial tuple and the first $j$ **parameters** free of relations of degree $\le D_1$ and height $\le H/u_j$, where $u_j=(D_1^{3D_1})^j u$. This starts by hypothesis. To count elements of $K$ of absolute height at most $A\ge0$, their denominator ideals have norm $\le e^{dA}$, giving at most $e^{2dA}\zeta(2)^d$ possibilities by the ideal series at 2. Round up the infinite log-plus moduli to integers of weighted sum $\le A+1$. There are at most $2^{\lceil d(A+2)\rceil+1}$ resulting tuples by stars and bars. In a fixed box divide the archimedean radii out. Two different elements now have sup distance at least $e^{-2A-1}$ by the denominator ideal and product formula. Volume packing gives at most $(1+2e^{2A+1})^d$ elements. Thus $e^{12d(A+1)}$ is an upper bound, with no $d^2 A$ in the exponent. With $A=H/u_{j+1}$ and at most $(2D_1)^{D_1}$ coefficients, each nonzero polynomial forbids at most $D_1$ choices of the new parameter by the previous test. The total excluded is less than $\exp(d\eta H/4)$ since $u_{j+1}/u_j=D_1^{3D_1}$ and $H>u_{j+1}$. This proves that each CRT choice can be made with the tests.
* In (87) use $x'=P_1^4,\ u'=D_1^2 u_{P_1+1}$. A relation in the final image coordinates of degree $\le F_2(x')$ pulls back nontrivially by dominance after clearing denominators, with degree $\le D_1$ and height $\le D_1(1+h_0+H/u')$. This follows by expanding with at most $(1+F_2(x'))^{P_1}$ monomials up to a factor $2^{P_1}$, and the determinant and arithmetic bounds. All earlier tests of nonzero polynomials are smaller. Since $F_2(P_1^4+u')D_1^4u_{P_1+1}^2<F_{11}(x+u)$, the pullback height is $\le H/u_{P_1}$ and every required small coefficient and height bound holds. For this comparison one can first replace $P_1$ by $F_7(x+u)$, then $D_1$ and $u'$ are bounded by three iterations of $F_7$ on $x+u$. In particular the **degree** $D_1$ of a test on the original tuple does not involve $u$.
* The paid error is at most $H/P_1^4+P_1(\eta H+2\log 2)+P_1(1+h_0)\le H/x$. The field degree has entered only via the absolute-height normalization, the box count and the explicit polynomial threshold on $H$. This finishes (94).


### 1.28 Relative first jets in theta coordinates

**Bucket 2 · CONDITIONAL-PREPRINT for the application.** The auxiliary argument below can be checked separately under its explicit hypotheses.

**CONDITIONAL [implication | unchecked | universal].** Here is a lower bound for a determinant independent of the marked-line argument. We will use it in a family, but prove it on a single principally polarized fibre. It is important to bound the **first jets at a point**, not the volume of the whole vector space of sections.

Let $B$ have dimension $a\ge1$, with symmetric principal line $\Theta$ over $\overline{\mathbb Q}$. Put
\[
 H=1+h_{\rm st}(B)^+,\quad C_a=2^{1000(a+1)^4},\quad
 n=2^{10^6(a+1)^6},\quad R=n^a .
\]
Use the complete system of $n\Theta$ in a projective theta basis $s_i$ indexed by $(\mathbb Z/n)^a$. This means that translations by an ordered symplectic basis of $B[n]$ act projectively by the standard shifts and character multipliers, with a fixed primitive $n$th root of unity. We can also use the system translated by a torsion point. Write $\varphi$ for the resulting embedding. Use the Néron lattice after semistable extension and the product-area metric of §1.1 on the invariant top-form line, translated to any point. At $P$ with all coordinates nonzero put
\[
  J_v(P)=\max_{i_0,\ldots,i_a}
      \left\|\bigwedge_{j=1}^a d\log(s_{i_j}/s_{i_0})(P)\right\|_v .
\]
For each torsion $P$ we have the first assertion below, and for each $P$ with all coordinates nonzero the second. A number field of definition and semistable reduction is understood in the sums. The estimate also holds for a subset of places by using the positive parts as written.
\[
 \begin{split}
  |h(\varphi P)-h_{\rm st}(B)/2|&\le E_a(H),\\
  \sum_v n_v\log^+(1/J_v(P))&\le E_a(H),\\
  E_a(H)&= C_a\{H/n+\log(n(2+H))\}.                                   \tag{97}
 \end{split}
\]
In particular $E_a(H)\le H/100$ for $H\ge n^{10}$. A translated system has the same estimates by translating $P$ and using the isometry of the invariant differential line. No bound on the order of $P$ enters.

**Metric and basis.** We give details since a loss comparable with $H$ here could destroy the argument. Work on a common MB extension as in (15) for $n\Theta$, with $B[n]$ among the sections. Each of the indicated generators admits a lift of order $n$ to the line action by rescaling. Their commutators are given by the polarized Weil pairing (choose dual generators with the sign of the section action). The first isotropic subgroup acts diagonally, and the complementary shifts permute its character spaces transitively. As there are $R$ characters and $R$ dimensions, each space is a line. Shifting one vector gives the required basis. Two projective choices with the same ordered action differ by a projective translation by an element of $B[n]$. Indeed a projective centralizer multiplies the lifted generators under conjugation by a character, which can be realized by a translation since the pairing is perfect. The linear centralizer is scalar by the diagonal and shift description.

The lifts preserve the local cubical norms. For a lift over translation by $T$, compare with $[n+1]$ on both sides. This commutes on points, and the two resulting line isomorphisms using the symmetric power law differ by a scalar. The log norm ratio at $[n+1]P$ is $(n+1)^2$ times that at $P$ plus a constant. Iterating on a compact analytic variety forces the ratio to be constant, and the finite order makes it 1. At infinity we may therefore multiply the $s_i$ by one local common scalar $c_v$ to get an orthonormal basis $e_i$. At finite places normalize them by the common scalar giving sup norm 1. Such scalars can be taken over extensions. In fact a cubical section is integral exactly when its supremum is $\le1$. For the forward implication use the centers in (17) and the Gauss minimum on all Fourier classes. For the reverse, a pole at a generic point of a vertical component would be detected on its tube by the model metric, and the model is smooth. The good case uses just the abelian scheme. Equivalently use the sup norm of the finitely many coefficients, after the center scalings below. Its values lie in the divisible value group. If $\mathcal M_v$ is the integral lattice then
\[
                 n^a\mathcal M_v\ \subseteq\ \sum_i\mathcal O_v e_i
                                    \ \subseteq\ \mathcal M_v .            \tag{98}
\]
Indeed the unnormalized character sums of the diagonal actions on $\mathcal M_v$ give $n^a$ times the individual projections. This estimates the loss even when the residue characteristic divides $n$.

Let $\ell_v=R^{-1}\log\|\det(e_i)\|_v$ in the determinant of sections. At infinity it is zero and at finite places $a\log|n|_v\le\ell_v\le0$. Thus with $\mu$ in (15),
\[
  \sum_v n_v\log|c_v|_v=\mu+\sum_v n_v\ell_v,\qquad
  h(\varphi P)=n\widehat h_\Theta(P)-\sum_v n_v\log|c_v|_v
                    +\sum_v n_v\log\max_i\|e_i(P)\|_v.                    \tag{99}
\]
The signs follow by applying the degree formula to $\det(s_i)$ and to the point fibre separately. The $e_i$ need not come from a single global basis. At infinity the positive part of the log of the last maximum has mean $\le 100(a+1)^3\log(n(2+H))$ by the ball bound in (15), the matrix lemma and concavity of the log. At finite places the positive part vanishes.

For a local frame write the sections as functions $f_i$. The minor with rows $(f_i,df_i)$ of size $a+1$ equals, up to sign,
\[
       \Big(\prod_{j=0}^a f_{i_j}\Big)
                  \bigwedge_{j=1}^a d\log(f_{i_j}/f_{i_0}) .
\]
Thus it is intrinsically a tensor in the $(a+1)$st power of the point fibre times the top cotangent. Changing the derivative of the frame adds multiples of the first column. For a lower bound on the maximum absolute minor we can use arbitrary integral sections at finite places with a loss of $|n|_v^{a(a+1)}$ by (98). At infinity any orthonormal basis works with loss at most $R^{a+1}$ by multilinearity. We use the analogous comparisons with one row for values. These comparisons do not require that the test sections have nonzero values.

**Nearest frequencies.** In a Euclidean lattice of rank $b\le a$ choose a size-reduced LLL basis $e'_1,\ldots,e'_b$ with Gram–Schmidt vectors $e_j^*$ and $\|e_i^*\|^2\le 2\|e_{i+1}^*\|^2$. Such a basis exists also for a real scalar product by the usual volume descent in the exterior lattices. The last nonzero coordinate $j$ of $x$ gives $\|x\|\ge\|e_j^*\|$. Projecting each $e_i'$ onto the first $j$ Gram–Schmidt vectors therefore gives
\[
 |\langle e_i',x\rangle|\le\sqrt{a2^a}\,\|x\|^2,\qquad
                 \sum\|e_i'\|^2\le a^2 2^a\|e_b^*\|^2 .
\]
For a residual vector $r_0$ at a nearest lattice point, $2|\langle r_0,x\rangle|\le\|x\|^2$. Its squared length is at most $a\sum\|e_i'\|^2$ by rounding. Put $r_i=r_0+e_i'$ for $1\le i\le b$. For every nonzero lattice vector $x$ we obtain
\[
 \|r_i+nx\|^2-\|r_i\|^2\ge n^2\|x\|^2/2
 \quad(0\le i\le b),\qquad
 \|r_i\|^2\le 2^{10(a+1)}\|e_b^*\|^2.                                   \tag{100}
\]
In rank zero only $r_0=0$ is needed.

**Finite first jets.** Use §1.6 with $\Theta$ and the lattice $X$ with metric $Q^{-1}$ of rank $r$. Now $Q$ identifies the period lattice isometrically with $X$. If $I_v$ is its mean squared distance on the real quotient torus, then $\|e_r^*\|^2\le12 I_v$. Indeed projection onto the last Gram–Schmidt direction modulo $\|e_r^*\|$ gives the circle bound with uniform measure. For a point of tropical coordinate $z$ use the nearest $u$ to $-nQz$, then $u+e_i'$ for the other representatives. They have distinct classes mod $nX$.

Here are the coefficient choices giving a minor. For each representative $u_i$ use sections supported on that class only. The coefficient at $u_i$ may be any section of $N_n\otimes E_{u_i}$ on the good part, since the injective map to the direct sum of coefficient spaces is surjective by the dimension calculation of §1.6. Multiply an integral section with nonzero reduction there by a scalar of valuation $\|u_i\|_{Q^{-1}}^2/(2n)$ in base units. The other coefficients of that class have the corresponding normalization: their sup norms change by the cocycle in FRSS (3.19.1), Cor. 3.21, namely the change of $\|u\|^2/(2n)$ in negative logs. The resulting section has supremum $\le1$ by (16), so is integral. At $z$ the leading term has the scale of negative log norm $\|r_i\|^2/(2n)$ in these units, where $r_i=u_i+nQz$. All the other frequencies have strictly larger negative log norm before evaluation, by (100).

The strict inequality also holds in the integral **first-jet comparison**. Indeed, by dJS §6 just after (6.1) the formal completions along the identity component of the Raynaud model and the Néron identity model agree. Translate the identity neighborhood in the uniformizing group by a lift of $P$. In the formal trivializations of FRSS §3.3 and Rem. 3.18 a term is a good-base coefficient times a character. Its scalar at the translating torus coordinate accounts for $\langle u_i,z\rangle$, and the quadratic metric term in (16) is common on this translated tube. More explicitly the pushout torsor for each character in dJS (6.3) is a group extension. Multiplication by the value at the translating lift identifies its local frames with the translated frames up to a formal unit after removing that scalar. Thus after the leading scale is divided out, both the function and its derivatives in the integral local coordinates are integral, and higher terms and their derivatives reduce to zero. The Gaussian gap tends to infinity with the frequency, so the same assertion holds after summation. The reduced leading term is the chosen good-base section times a base unit and a torus monomial of exponent $u_i$. In particular differentiating in the torus variables gives that exponent in logarithmic coordinates.

The twisted good line separates values and first jets because its polarization is $n$ times principal and $n\ge3$. This is the very ampleness theorem for the third and higher powers on an abelian variety, with a degree-zero twist absorbed by translation. Sections lift over the valuation ring by vanishing of higher cohomology and base change. For $u$ choose one unit value and $a-r$ zero values whose derivatives span on the good part. For the other $r$ frequencies choose unit values. In the reduced minor, subtract multiples of the first row from the last $r$ rows. The torus block becomes the integral basis $(e_i')$, of determinant a unit even in small characteristic. This gives a unit minor after dividing each row by its leading scale. There is also a unit value after scaling the first row. When $r=0$ just use the same very ampleness on the good fibre.

Consequently the loss in the negative logs for the minor and for a value, before (98), is at most $2^{20(a+1)} I_v/n$ in base valuation units. These losses sum with weights $\log Nv/[k:\mathbb Q]$ to at most $2^{20(a+1)}(H+2a)/n$ by the principally polarized estimate before (19). All conversions to and from an auxiliary extension here use the ramification index, including at primes dividing $n$.


**Archimedean first jets.** Write the torus as $\mathbb C^a/(\mathbb Z^a+\tau\mathbb Z^a)$ with $Y=\Im\tau$ and $z=x+\tau y$. Choose the real Lagrangian in a symplectic basis to have minimal covolume, which exists by discreteness in the exterior lattice. Then every primitive $l\in\mathbb Z^a$ satisfies $l^tYl\ge\sqrt3/2$. Indeed make it the first complementary direction by a unimodular change, and subtract an integer from $\Re\tau_{11}$ to get absolute value at most $1/2$. Replacing the first real vector by that complementary vector multiplies the covolume by $|\tau_{11}|$, since on a Lagrangian the Hermitian Gram matrix is real. Hence $|\tau_{11}|\ge1$. In particular $\det Y\ge (4a)^{-a}$ by Minkowski. The integer frequency lattice with metric $Y$ has $\|e_a^*\|^2\le\rho_\sigma^{-2}$: the last dual vector has squared length $\|e_a^*\|^{-2}$ and gives a nonzero real period in the dual metric $Y^{-1}$.

Use the usual theta series in the $n$-fold standard theta line, one per residue class,
\[
        \sum_{l\equiv j\bmod n}
               \exp(\pi i\,l^t\tau l/n+2\pi i\,l^t z).
\]
All symmetric representatives give the same $n$th power since $n$ is even. These series have the required automorphy by reindexing. For an orthonormal basis the modulus of the term at $l$, including the metric, is
\[
       (2n)^{a/4}\det(Y)^{1/4}\exp(-\pi\|l+ny\|_Y^2/n).
\]
Indeed the metric in this frame is a constant times $\exp(-n\pi y^tY y)$ by the invariant curvature. Integrate first over $x$ and then over $y$ using the Gaussian integral to normalize. The norm of $dz_1\wedge\cdots\wedge dz_a$ is $\sqrt{\det Y}$ by the product-area convention.

Take the nearest $l_0$ to $-ny$ and $l_i=l_0+e_i'$ as in (100). Divide each jet row by the complex leading term, divide derivative columns by $2\pi i$, subtract $l_0$ times the value column and change frequency coordinates by the unimodular basis $(e_i')$. The leading matrix has first column all ones, first row otherwise zero, and remaining block the identity. For a frequency $l_i+n\lambda$ the error relative to its leading term has modulus at most $e^{-\pi n\|\lambda\|^2/2}$. In these coordinates the derivative multiplier is at most $1+n2^{5(a+1)^2}\|\lambda\|$. Indeed the Gram–Schmidt lengths are at least $2^{-(a+1)/2}$ from the bound on the first length, and back substitution in the size-reduced upper triangle costs at most $2^{a+1}$ per coordinate in sup norm. Balls about lattice points of radius $1/3$ are disjoint. Thus each entry error is at most
\[
  \sum_{j\ge1}(4j+7)^a(2+n 2^{5(a+1)^2}(j+1))
                                e^{-\pi n j^2/8}<1/(100(a+1)^2)
\]
by shells $j/2\le\|\lambda\|<(j+1)/2$ and a geometric series. The determinant has modulus at least $1/2$ by applying the inverse leading matrix of row norm at most 2, then bounding the eigenvalues of the error by the row norm. The first value has the same lower ratio. By (100) the total negative log loss for either, allowing for the powers of $\det Y$ and all constant factors, is at most
\[
                2^{20(a+1)}(\rho_\sigma^{-2}/n+\log(2a+2)).
\]

The matrix lemma in §1.6 bounds the average of $\rho_\sigma^{-2}$ by $100(a+1)^2 H$. Combining these estimates, (98)–(99), the section sup bound and the minor identity proves both assertions of (97). In particular, for the second assertion we subtract **at most** $a+1$ times the positive log sup from the log of the minor. For the first assertion we use $\widehat h_\Theta(P)=0$. The sign in the ensuing Jacobian application will be positive because division by a global invariant top form contributes its degree.


### 1.29 A finite record of a fibre and the field it generates

**Bucket 2 · CONDITIONAL-PREPRINT for the application.** The auxiliary argument below can be checked separately under its explicit hypotheses.

**CONDITIONAL [implication | unchecked | universal].** We now construct the fields for (85) without using an effective compactification of a moduli space. All bounds below for the initial data, including lengths of lists and linear multipliers on heights, may be taken $\le F_3(x_g)$. We give more detail than needed for these sizes in order to specify which data must survive specialization.

Take the full endomorphism field of $A$ as in §1.18, then adjoin level 15 on $A$. Choose an actual simple factor of each type there, and replace it by $Y$ with maximal endomorphism order, using the same lattice construction as in §1.18 for a maximal order containing its endomorphism order. This only uses the existence of maximal orders in finite-dimensional semisimple rational algebras. Explicitly a common denominator times a basis acts on torsion as there, so the quotient and the map are over the same field. All rational Hom between the varieties made in this way are still defined there by the idempotent description. All have semistable reduction. For each $Y$ take a symmetric ample line over that field and use §1.7 to form the principally polarized
\[
                   B=Z(Y),\qquad a=8\dim Y,\qquad h_{\rm st}(B)=8h_{\rm st}(Y).
\]
In particular **every** simple constituent of $B$ is of the one type. Use the principal symmetric line given by this construction. Keep $n,R,H$ from §1.28 for this $B$. Put
\[
             \Delta=(2a)!(3n)^{2a},\qquad M_0=12n(\Delta+1).
\]
Choose a labelling of all $B[M_0]$ by the standard free module, giving on the $n$-part an ordered symplectic basis for the chosen root $\zeta_n$. This is possible by the usual symplectic basis theorem or by periods. Choose the projective theta embedding of §1.28, and let $k$ be a common field containing the preceding field, the labelled points, root and embeddings for all types. We may take
\[
        d_k=[k:\mathbb Q]\le D\,3^{16g^4}15^{4g^2}
                             \prod_Y M_0^{4a^2}n^{2a+1}\le F_1(x_g)D .
\]
Indeed after the torsion and root, the embedding has at most $n^{2a}$ conjugates by the projective centralizer. A projective linear map with fixed conjugacy here descends as a point of the open of matrices modulo scalar, by using coordinate ratios. We take $S_Y,G_Y$ over this $k$ and put $L_Y=\max(1+S_Y,G_Y)$ as in §§1.15 and 1.18. From here on a separate construction may be made for each $Y$.

**The record $y$.** Include $\zeta_n$ and the projective coordinates of all labelled points, with each tuple divided by its first nonzero coordinate in a fixed order. Include equations of the embedded variety and its addition graph in the triple Segre embedding. Use the canonical reduced row echelon bases of the complete spaces of homogeneous equations of degree $\Delta$. The degree of the variety is $a!n^a$. The degree of the graph is at most $\Delta$ since on $B^2$ the line of the graph is the sum of the two pullbacks and the addition pullback of the embedding line. This is at most three times the sum of the two pullbacks in the nef order, by the parallelogram identity. A degree-$\Delta$ form vanishing on all the labelled points, respectively all labelled pairs on the graph, vanishes identically there. Indeed apply the intersection count of §1.7 to the variety or to $B^2$ embedded by the graph, noting that $M_0^2>\Delta^2$. Thus the extra entries are obtained by linear algebra over the field of the first entries. In particular
\[
 K_0=\mathbb Q(y)\subseteq k,\quad
        h(1,y)\le F_1(x_g)H .                                               \tag{101}
\]
For a direct size check, the numbers $n,R,\Delta,M_0$ and the tensor coordinates and monomial lists (at most $(R^3+\Delta+1)^{\Delta+1}$ monomials per tuple) fit in five $F_0$ steps on $x_g$. Use (97), $h(x_i/x_j)\le h([x])$ for a projective tuple, and the determinant estimates of §1.25 on the torsion evaluations. The matrices, lists of equations, and height multipliers, including all types, use fewer than 100 such steps.

Here are details of two facts about these equations. First, a smooth variety of dimension $b$ and degree $e$ in $\mathbb P^l$ is cut out, including the conormal spaces at its points, by its forms of degree $e$, and hence in each larger degree. For separation of an outside point use §1.7. For a tangent direction outside the tangent space at $x$, project to $\mathbb P^{b+1}$ so that the fibre through $x$ meets the variety just there, transversely in the sense of having zero relative tangent space, and the direction is still outside the projected tangent. To see existence, in the space of lines through $x$ the closure of directions to other points has dimension at most $b$. The projectivized tangent with the extra direction spanned in has dimension $b$ as well. Avoid both by a general projective $(l-b-2)$-plane of directions. Take a projection center inside the corresponding fibre missing $x$. This also works with empty center in codimension one. The projection is finite and a local isomorphism onto its image at $x$ by Nakayama applied to the unique reduced point fibre. The image hypersurface has degree $\le e$ and its differential detects that direction. Multiply up by forms nonzero at $x$. In codimension zero nothing needs to be cut out.

Second, the following tests on a record are first order over algebraically closed fields of characteristic zero with sizes $\le F_1(x_g)$ before elimination. They all hold on the indicated record. They suffice for our use on **other** records.
* The projective zero set is irreducible of dimension $a$, the defining Jacobian has the required rank at each point on the affine charts, the variety spans, and its degree is $a!n^a$. To express irreducibility, the sum of the degrees of the components of a set cut out by $q$ forms of degree $\le e$ is at most $(e+1)^q$ by successive Bézout, retaining components on which the next form vanishes. Reducibility is equivalent to coverage by two hypersurfaces of at most this degree, neither containing the set. Indeed choose a component and the union of the rest. Use outside-point separation by projections for the individual components, taking products to separate the unions. For dimension use incidence with linear spaces of complementary and one lower dimension. For degree require a transverse complementary linear section with exactly the stated number of points. Such sections exist by Bertini, and the count equals the degree by proper transverse intersection. These tests can be made also when a list is much longer than the dimensions. Even the coefficient lists for the two auxiliary hypersurfaces cost fewer than ten further $F_0$ steps after the equations.
* The graph restricted to the triple product gives a unique output at every pair, with the abelian group identities, inverses and identity as marked. This is a group variety: the reduced graph is projective and bijective onto the smooth product. The map is finite and birational by characteristic zero, hence an isomorphism. One can impose the same test for the inverse graph by setting the output equal to the origin. The resulting smooth connected projective group is an abelian variety. Require the inverse to be induced by a projective linear map (symmetry of the line).
* The labels are distinct and additive with the specified zero and the ordered $n$-translations act on projective coordinates by the prescribed monomial matrices with the specified primitive root. They give all level-$M_0$ torsion by the degree of multiplication. The embedding line $L$ has $B[n]$ in its polarization kernel. By degree the kernel is exactly this, since $\chi(L)=n^a$. Thus $\lambda_L$ factors through $[n]$ with the remaining map a principal polarization. Indeed it is symmetric and positive as can also be seen on the integral Riemann form over $\mathbb C$ by dividing by $n$. Choose a symmetric principal representative $\Theta'$. The line $L$ differs from $n\Theta'$ by a two-torsion twist and so is a translate by $2n$-torsion. The embedding is complete by dimension and spanning. It has the theta normalization by the prescribed action and the centralizer argument in §1.28. In particular (97) holds for these records as well.

In a smooth connected parameter variety on which the tests hold, including geometrically at the generic point, the family so defined is smooth and proper. Indeed the closure of the generic fibre dominates properly and at every closed point of the base its intersection with the fibre has dimension at least $a$ by the dimension theorem. Irreducibility gives the entire fibre. Its dimension at a closed point of the total space is therefore the base dimension plus $a$, and the relative Jacobian has the asserted rank. The tangent-space criterion gives smoothness of the total space and surjectivity of the differential to the base, also ruling out nilpotents by regularity. The graph argument now works over the base, using normality of the fibre product and taking the reduced graph. The group identities hold as morphism identities by density. The labels are sections and the line gives a relative polarization. We can therefore use either the family of complex tori or its finite étale torsion schemes. No moduli identification up to a finite ambiguity is needed.

**Different of the record.** For later use let $N_*=3^{2b_*}$ for any integer $b_*\ge1$ and let $K=K_0(B[N_*])$, using the embedded model over $K_0$. Then
\[
 \begin{split}
 [K:\mathbb Q]&\le d_k N_*^{4a^2},\\
 1+\delta_K&\le F_2(x_g+N_*)\, d_k^4\big(L_Y+\log(2+H)\big).              \tag{102}
 \end{split}
\]
At a rational prime ramifying in $K_0$ pick absolute inertia moving $y$. Use $\tau$ on $k$ as in (57). The primes below $M_0$, the bad places of $Y$ and the good places satisfying (42) cost at most $\log M_0+d_k S_Y+d_k^3 G_Y$ in log sum. In the remaining case apply the maximal-order calculation of §1.18. For each embedding with a geometric isogeny fix one of degree $\le b(Y/k_\tau)$ as in (3). Primes dividing the chosen degrees cost in all at most $2^{40}(g+1)^{10}d_k^2(1+\log(2+H))$, by taking logs in (3), using $[k_\tau:\mathbb Q]\le d_k^2$. Else the lift $u_0:Y\to Y^\tau$ of the canonical reduction identification is an actual isomorphism.

It induces an isomorphism $B\to B^\tau$ using $u_0$ and the inverse dual. It reduces to the canonical identification. It preserves the principal polarization by injectivity of specialization, and therefore the even embedding power of the symmetric line. It matches each marked point by injectivity of prime-to-$p$ specialization and the agreement of residue maps. The roots of unity agree as well. Thus the two embeddings under this isomorphism differ by a projective $n$-translation. At this prime both reduce to closed immersions with the indicated coordinates, by (98) at good reduction away from $n$ and very ampleness on the abelian scheme. Their values at zero agree after reduction since inertia was used. This forces the translation to specialize to zero, hence to be zero. All coordinates in the record are consequently unchanged, including the canonical equation lists. This contradicts the choice of inertia.

This accounts for $\delta_{K_0}$ by the local different bound in (57). Over $K_0$, off $M_0$ and the rational primes below the toric support, the embedded variety has good reduction. It has potential good reduction by its base change to $k$, and the full level makes the finite inertia trivial (use level 3 or 4 prime to the residue characteristic). The $N_*$-level extension is therefore unramified there. Use the same different bound relatively, with extra cost at most $\log M_0+d_k S_Y+\log((N_*^{4a^2})!)$. This gives (102). In particular neither $K$ nor the argument requires adding the original point field to $K_0$.


### 1.30 Separating torsion on a varying fibre

**Bucket 2 · CONDITIONAL-PREPRINT for the application.** The auxiliary argument below can be checked separately under its explicit hypotheses.

**CONDITIONAL [implication | unchecked | universal].** We need genericity only to a *fixed degree*. Infinite Zariski density, or a large Galois image with an ineffective field-dependent index, would not suffice. Here is an effective topological substitute.

Consider a family as in §1.29 over a smooth complex variety $Z$, finite étale over an open of an affine space, and a fibre $B$ on one connected component. Let $m,e\ge1$. On $B^m$ use the external product of the embedding lines, denoted $L_m$. Suppose the total family (one copy, all components allowed), including its parameter domain, has an algebraic description of size $\le x$ in the sense of §1.25, $x\ge a,m,e,n,10^6$. We allow coordinate projections of explicitly given sets. There are two alternatives.

1. $B$ has a common simple isogeny factor with a fibre at **any** prescribed point of the same connected component.
2. For some $b$ with $3^{2b}\le F_6(x)$ there is a tuple in $B[3^{2b}]^m$ whose geometric monodromy orbit is not contained in the zero divisor of any nonzero section of $eL_m$. The level can be fixed using just the upper bounds. Only the existence of one such tuple is required, and even a different divisor for every possible tuple is allowed in the negation.

The first alternative will be used with a specialization of small height. We give the proof including the bound on the torsion in the relevant homology group.

**Topological size.** The order of the torsion subgroup of integral $H_1$ of the total family is $\le E=F_5(x)$. Here is a direct justification with deliberately loose constants. Represent complex projective coordinates by their rank-one Hermitian projectors of trace 1, testing by existence of homogeneous coordinates. Together with affine coordinates this gives a homeomorphic real set. Place the real affine space into the open unit ball by $u\mapsto u/\sqrt{1+\|u\|^2}$ and include the boundary in the list of tests. Use real elimination in §1.25. This costs at most $F_3(x)$ including expansion. Triangulate the closed ball respecting the signs in these tests, as follows.

In a real space of dimension $l$ make the highest-degree forms of all the nonzero nonconstant polynomials nonzero on the last axis by an orthogonal change. This preserves the ball. Each polynomial is then monic up to a constant in the last coordinate. Include the ball polynomial. Over the base ball in dimension $l-1$ form the ordered list of the **real parts of all complex roots**, with multiplicity, of all the polynomials in that coordinate. This is a continuous list since roots vary continuously as a multiset and leading coefficients do not vanish. Use sign tests on the base giving every equality of successive entries and, for each slot, membership in the real roots of each polynomial. These tests exist by writing full factorizations into linear factors over $\mathbb C$ with real and imaginary coordinates and ordering the real parts, then using real elimination. Ties require no labelling choice. In particular the two ball endpoints are recognized, including a coincident pair. By induction triangulate the base respecting these tests, starting with a point.

After barycentric subdivision interpolate the root-position functions on that polyhedral base affinely on each simplex using their vertex values. All strict orders and ties on open simplices are preserved: the largest face in a flag has its barycenter as a vertex, and a strict inequality in its interior is strict at that vertex. Map each vertical line by the increasing piecewise linear homeomorphism sending the old slots to the new ones, using translations outside the extremes. The map and inverse are continuous even at ties, since a shrinking interval with coincident limiting endpoints has a shrinking image and conversely. Between the two ball endpoints we now have a finite polytopal complex of graphs and slabs over the simplices. On a common face the ordered lists restrict to the same list, possibly with collapses, so the subdivisions agree. Each sign is constant on each open cell, by the root tests and continuity. Subdivision by flags of faces triangulates this complex. The represented set is a union of open simplices. It deformation retracts onto the subcomplex of the barycentric subdivision spanned by the selected simplices: delete barycentric weights of unselected faces and renormalize, using the straight-line homotopy. The maximal face carrying positive weight at a point of the set is selected, so the homotopy stays in the set.

For size, at current bound $w$ there are at most $(w+1)^2$ slots. The factorization and order tests before elimination, including comparisons for all slots, cost less than $F_0^{\circ 10}(w)$. Elimination and the list for the next dimension cost at most $F_2^{\circ 4}(w)$. At the return from the induction the simplices, graphs, slabs and their faces and flags are bounded by $F_0^{\circ 10}(w')$ with $w'$ enlarged to the current triangulation size. For example a slab has at most $l+2$ facets before taking faces, and a flag has length at most $l+2$. There are no more than $F_3(x)$ dimensions even including all coordinate expansions. These two loops use fewer than ten iterations of $F_4$ on $x$ by (86). The torsion of $H_1$ injects into the torsion of the cokernel of the simplicial boundary from dimension two. Each column has norm at most $\sqrt3$, so a nonzero maximal-rank minor bounds that order by $3^{f_2/2}$ with $f_2$ the number of triangles (use 1 in rank zero). This gives the stated $E$ also for every component. No coefficient sizes or number field degrees occur.

**Fixed part and coinvariants.** On the component through the fibre set $\Lambda=H_1(B,\mathbb Z)$ and write $\Gamma$ for the image of its fundamental group on $\Lambda$. By the smooth proper fibration theorem and the zero section, the fundamental group of the total space is a split extension of that of the base by $\Lambda$. Indeed the boundary from $\pi_2$ vanishes since every based sphere lifts by the section. Abelianization makes
\[
                      \Lambda_\Gamma=\Lambda/\sum_{\gamma\in\Gamma}
                                                (\gamma-1)\Lambda
\]
a direct summand of the total $H_1$. If it has nonzero rational rank then $H^1(B,\mathbb Q)^\Gamma\ne0$. Use the global invariant cycle theorem (Deligne, *Théorie de Hodge II*, §4.1) for the smooth projective family over the smooth connected base. Specifically these invariants are the image of $H^1$ of a smooth projective compactification of the total space. This is a constant rational Hodge substructure of the fibres: the restriction maps are maps of Hodge structures and are flat on the underlying local system, with the same kernel under transport. By polarizability and the weight-one equivalence for complex abelian varieties up to isogeny, any two fibres share a nonzero factor up to isogeny. If the two fibres are over $\overline{\mathbb Q}$ the homomorphisms descend to it by rigidity. This proves the first alternative in this case. The only use of compactification and Hodge theory here is qualitative.

Otherwise $q=|\Lambda_\Gamma|\le E$. The full marked level makes $\gamma\equiv1\bmod 3$. For $b\ge1$ let
\[
   M_\gamma=\frac{\gamma^{3^b}-1}{3^b}
        =(\gamma-1)\left(1+\sum_{j=2}^{3^b}
                  \binom{3^b-1}{j-1}(\gamma-1)^{j-1}/j\right).
\]
The parenthesis is integral and invertible over $\mathbb Z_3$ since $j-1-v_3(j)\ge1$. The sum of the images of $M_\gamma$ on $\Lambda_3=\Lambda\otimes\mathbb Z_3$ contains $q\Lambda_3$. This remains true on the full power $\Lambda_3^m$ with diagonal action, by taking input vectors supported in a single copy. For any $v$ modulo $3^{2b}$ the orbit contains
\[
                  v+U_v,\qquad
                  U_v=\langle 3^b M_\gamma v:\gamma\in\Gamma\rangle.       \tag{103}
\]
Indeed multiplication of the corresponding group elements adds the increments modulo $3^{2b}$. We identify torsion with the lattice quotient by the analytic uniformization.

**Avoiding proper abelian subvarieties.** Put $l=am$ and $Q=e^l\deg_{L_m}B^m=e^l l!n^l$. If a divisor as in the second alternative contains $v+U_v$, intersect all its $U_v$-translates to get a nonempty proper locus $W$. Every intersection of translates of that divisor has total component weight $\sum_C e^{\dim C}\deg_{L_m}C\le Q$. Indeed this holds for the whole variety, and each cut retains contained components and uses the degree formula on all the others. For an arbitrary intersection take a finite subintersection by Noetherianity. Choose a top component $C$ of $W$. Its orbit under $U_v$ has size at most $Q$. The locus $\bigcap_{x\in C}(W-x)$ is a finite union of cosets of $\mathrm{Stab}(C)$, since a translate of $C$ in $W$ is a top component. This locus too is an intersection of translates of the original divisor. Hence the identity component $J$ of the stabilizer has degree at most $Q$ and the component group has order at most $Q$. It follows that
\[
                    c\,U_v\subset J,\qquad 1\le c\le Q^2                  \tag{104}
\]
for some integer $c$ and some **proper** connected abelian subvariety $J$, allowing dimension zero.

There are at most $T=(1+4l Q^2)^{4l^2}$ such $J$. The Rosati-orthogonal rational projector to $J$ is given by the inclusion, inverse restricted polarization and the polarized projection. It becomes integral on multiplication by the degree of the restricted polarization, at most $Q^2$. The resulting endomorphism has image $J$ and trace norm $\sqrt{\operatorname{Tr}(f^\dagger f)}\le Q^2\sqrt{2l}$ on rational homology. Include the zero map for $J=0$. The integral endomorphism lattice has rank at most $4l^2$ and squared minimum at least 1 by positivity and integral trace. Ball packing gives $T$.

For each such $J$, the map of integral homology to the quotient by $J$ is surjective. Some entry of the composite with some diagonal $M_\gamma$ has 3-adic valuation at most $v_3(q)$ by the image bound. For uniform $v$ modulo $3^{2b}$ the probability of (104) for this $J,c$ is at most $cq/3^b$, by fixing all but that coordinate. Take the least $b\ge1$ with $3^b>2TEQ^4$. The union bound is less than 1, so some tuple avoids (104) for every $J,c$. Its orbit has the required property. The level fits $F_6(x)$ by the displayed bounds. This proves the alternatives.


### 1.31 Paying for the projection primes

**Bucket 2 · CONDITIONAL-PREPRINT for the application.** The auxiliary argument below can be checked separately under its explicit hypotheses.

**CONDITIONAL [implication | unchecked | universal].** We first choose the number of fibre copies and all the rational functions needed on a single fibre. These choices must precede the tests for low-degree relations. Put
\[
                 C=F_3(x_g),\qquad m=10C .
\]
Write $X_0,\ldots,X_{R-1}$ for the projective coordinates, ordering so that $X_0$ is nonzero at the origin. Choose $a$ ratios $z_i=X_{l_i}/X_0$ giving an étale projection $z$ at that point. Such coordinates exist by the closed immersion. Keep as tests in §1.29 both nonvanishing at the origin and this rank, witnessed by a fixed minor using the equations. Thus $z$ is dominant and generically étale in every retained fibre.

Work over any $K$ of (102). The following set $\mathcal S_0$ includes all archimedean places. Its finite weight is at most $CH$ **independently of $m$ and of the level $N_*$**.

* Include the bad primes of $B/K$, those over $M_0$ and those of residue characteristic $\le 2R\Delta^2$. Full level makes $B/K$ semistable. Use (19) for the first set and bound the log sum of the small rational primes by $(2R\Delta^2)^2$.
* Include all places where a nonzero record entry is not a unit, and failures of the chosen nonzero origin minor. Include failures of one maximal-rank nonzero minor of the degree-$\Delta$ evaluation matrix on the labelled torsion points of the fibre, allowing the empty minor. Use the height bound (101) on individual entries and the determinant bounds of §1.25. The projective coordinates of the labels used in these minors are the normalized tuples of §1.29.

At all remaining places there is a good embedded model, by (98), over a further extension if necessary. Its coordinate image and equations may be considered over the algebraic residue field. The reduction is a closed immersion and the torsion labels remain distinct. The degree-$\Delta$ equations still span all equations of that degree: their echelon basis retains its rank, and the torsion minor bounds the dimension of the kernel from above by the generic dimension. The reduced equations vanish on the entire fibre by integral extension from the generic fibre. Hence they cut all conormal spaces by §1.29. In using a good model after extension the invariant lattice is obtained by scalar extension, so all resulting norm statements hold in the original units. In particular $X_0$ and the projection have the asserted properties at the reduction of zero.

Here is a list $\mathcal R$ of rational functions relative to the base. We use all ratios $X_i/X_j$ with $i\ne j$. In each such affine patch use all choices of a local étale set $s$ of $a$ coordinate ratios in that patch, made by choosing $R-1-a$ of the defining equations and inverting their Jacobian minor in the other coordinates. Only invert where it is nonzero. In the patch $X_0\ne0$ include as functions $D$ all determinants formed by stacking the rows of the chosen equations with the $a$ rows of $dz$, in the $R-1$ affine variables. For each such $D$ and for $X_0/X_j$ in the other patches include their partial derivatives along $s$ through order $R\Delta^2$, computed by implicit differentiation and the chain rule. These are rational expressions with coefficients over the record, including the nonzero minors as needed.

Take the numerator and denominator lists, homogenized in the projective coordinates, including all coordinates and minors. Discard tests vanishing identically on the actual fibre and expressions with such a denominator or identically zero numerator. When differentiating one may first form the list formally on every chart with nonzero minor. In particular the expressions required on a chart that is valid in reduction are retained whenever their reductions there are nonzero as functions. The expanded list sizes, degrees, and heights of the evaluated numerators and denominators at torsion in the indicated projective patches are bounded respectively by $C,C,CH$, also for sums of the individual heights of the values in affine charts where defined. Indeed the orders and initial lists fit in $F_1(x_g)$, each differentiation uses only minors, field operations and polynomial partial derivatives. One round on a current list of size $w$ costs $\le F_0^{\circ 50}(w)$, including all successors and linear height multipliers. The loop fits $F_2^{\circ 3}(x_g)$, and the evaluation costs use (97). These bounds include the prices for $\mathcal S_0$ above. No equations defining a varying locus for the base have been used.

Suppose $P\in B(K)$ is torsion, avoids the zeros of every retained homogeneous test, and $z$ is étale there. Outside $\mathcal S_0$ include in $\mathcal S_P$ just those places where $X_0$ vanishes in reduction or $dz_1\wedge\cdots\wedge dz_a$ fails to generate the invariant lattice in the $X_0$ patch. Then
\[
  s(\mathcal S_P)\le CH,\qquad
  \max_{f_1,\ldots,f_a\in\mathcal R}
      \left\|\bigwedge d\log f_i(P)\right\|_v
    \ \ge\,
     \begin{cases}
       |\pi_v|_v^{-1}& v\in\mathcal S_P,\\
       1& v\notin\mathcal S_P\cup\mathcal S_0 .
     \end{cases}                                                          \tag{105}
\]
For the weight bound, the first condition gives a positive order of a ratio $X_0/X_j$ with $X_j$ nonzero in reduction. The second gives one of a nonzero determinant $D$, since the chosen determinant of the implicit system in $s$ is a unit. In fact $D$ on that patch is the latter minor times the relative Jacobian of $z$ in $s$ up to sign. It is nonzero as a function even in reduction, since the implicit chart meets the dense étale locus of $z$ by irreducibility and the origin test. Use the sum of heights just bounded, and use that a positive order of a $K$-value contributes at least $\log Nv/[K:\mathbb Q]$ in the original field.

For the norm estimate pick the corresponding patch and implicit chart at the reduction. The coordinate ratios $s$ are integral with unit differential determinant, so their logarithmic wedge already has norm at least 1. In either exceptional case we have a regular function with zero value in reduction, nonzero on the special fibre as a function. Its order there at the reduced point is at most $R\Delta^2$. Indeed its degree is at most $R\Delta$ and a general linear slice through the point of codimension $a-1$ detects the initial nonzero homogeneous term and gives the bound by Bézout. For this one may work over the algebraic residue field, choosing a tangent direction outside that term's zero set and the slice otherwise general for proper intersection. In the étale parameters $s$ at a point of order $j$, some partial derivative of order $j-1$ vanishes simply, by the exclusion of small residue characteristics. The derivative lifts integrally on this chart by its defining unit minor. Its $K$-value is nonzero by avoidance, with positive order. Its differential together with $a-1$ of the $ds_i$ gives a unit top form. Divide by the values of these functions to get the gain in (105). This is **one full prime** even if the zero found by differentiation started with large multiplicity. At places in $\mathcal S_0$ the same list contains the theta ratio wedges in (97).


### 1.32 Choosing the base and the tuple, in that order

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | universal].** Suppose for a contradiction that
\[
                       H> F_{20}(x_g)(2D)^{4000}L_Y.                       \tag{106}
\]
We will produce an input to (94) in the field $K$ of (102), with the same $H$, allowing the independent coordinates $t$ of the base record to vary together with $m$ copies of the fibre. The selection of the field and the meaning of independence require some care.

Let $s$ be the length of $y$ and choose integers
\[
 \begin{array}{ll}
   w_0=F_4(x_g),\quad w_{j+1}=F_{15}(w_j)&(0\le j\le s),\\
   W=w_{s+1},\qquad x_j=F_5(w_j),\qquad e_j=F_{11}(x_j),\\
   N_*=\text{least }3^{2b_*}\ge W,\qquad K=K_0(B[N_*]),\\
   \epsilon_{s+1}=W^{-20},\qquad
   u_j=W^{20}/\epsilon_{j+1},\qquad \epsilon_j=F_{12}(W+u_j)^{-20}
                                  &(j=s,s-1,\ldots,0).
 \end{array}                                                               \tag{107}
\]
The $u_j$ are integers. This is a degree sequence going forwards and then a precision sequence going backwards. In particular the field is fixed before testing for relations, even though the useful torsion level will depend on the test result.

Here and below the following numerical consequences suffice:
\[
 \begin{split}
 W&\le F_{17}(x_g),\qquad
 \max_j(\epsilon_j^{-1},u_j,F_{11}(x_j+u_j)),\,
 [K:\mathbb Q]/D\le F_{18}(x_g),\\
 H&\ge F_{11}(x_j+u_j)(2[K:\mathbb Q])^{1000}(1+\delta_K),\\
 W(1+\epsilon_j H+H/u_j)&<\epsilon_{j+1}H,\qquad
       x_j(1+\epsilon_j H)<H/F_{11}(x_j+u_j).
                                                                            \tag{108}
 \end{split}
\]
For the first line use $s+1<w_0$, so $W\le F_{16}(w_0)$. The backward loop takes fewer than $W$ iterations of at most four $F_{12}$ steps each. The degree estimate uses $N_*<9W$. In the second line (102) bounds the required right side by $F_{19}(x_g)(2D)^{1004}(L_Y+\log(2+H))$. Use (106) on the first term and its square root on the second since $\log(2+H)\le\sqrt H$ here. The last line follows from the inverse powers of 20 and $H>F_{18}(x_g)^{100}$. In particular the quantitative accounting never applies any $F_i$ to $D$.

For each $j$ take the maximal length of a subtuple of $y$ without any nonzero relation over $K$ of degree at most $w_j$ and affine coefficient height at most $\epsilon_j H$. The empty tuple qualifies. These lengths are nonincreasing, so two consecutive ones coincide. Fix such $j$ and a tuple $t$ attaining the **stronger** test $j+1$. Set $w=w_j,\ x=x_j,\ e=e_j,\ u=u_j$. Write $T$ for indeterminates corresponding to $t$. Each remaining coordinate of $y$ satisfies
\[
          P_i(t,y_i)=0,\quad \deg P_i\le w,\quad h(1,\operatorname{coeff}P_i)
                                                          \le\epsilon_j H.  \tag{109}
\]
Indeed appending it fails the $j$ test, and no nonzero coefficient polynomial in $T$ alone of these bounds vanishes at $t$. Thus there is actual dependence on the new variable.

**A finite étale parameter space.** Replace each $P_i$ by its squarefree part in the last variable over $K(T)$ and clear denominators. Discard the zero loci of the leading coefficients, denominators and discriminants, including the denominators in the divisions giving the same root set. We obtain a finite étale product of root lists over a principal open in the affine $T$-space. Projecting to $T$ and inserting $T$ into the specified slots identifies each root tuple with a record. The tests in §§1.29–1.31 for *validity* of the record, including the fixed projection at the origin, are Boolean combinations of polynomial equalities by §1.25. For each polynomial test count the root tuples on which it vanishes. Compute the generic count over $\overline{K(T)}$ and retain a possibly smaller principal open on which each count is generic. To be precise, use the first-order tests for the counts, and exclude the zeros of all nonzero polynomials in $T$ occurring after elimination. All excluded equations have degrees $\le w_{j+1}$ and coefficient height $\le W(1+\epsilon_jH)$ by the size checks below. Consequently the open still contains $t$ by (108).

On a finite étale cover of a connected smooth domain the generic number of zeros of a regular function is contributed by the geometric components on which it vanishes identically. These are finite étale of constant degree. At every other place of the base they still supply all those zeros, counted as distinct points. An accidental zero on any other component strictly increases the count. This proves that on the retained open every test polynomial has constant truth value on each geometric connected component of the cover. Take the union $Z$ of the components satisfying the record tests. It is described by the root equations and the tests, and is defined over $K$. The actual record belongs to it. We have the smooth proper family of §1.29 on $Z$, with the chosen generically étale projection on every fibre.

**Ruling out a fixed part.** Each geometric connected component contains a fibre $B'$ whose record is defined over an extension of $K$ of degree $\le W$ and height at most $W(1+\epsilon_j H)$. Indeed the component maps onto the retained open. Use an integer tuple in that open with entries between 0 and the degree of its defining nonzero polynomial by the grid bound. Then apply the univariate degree and root height bounds to all the $P_i$ on that fibre. This argument covers a zero-dimensional base too. Apply (97) to the labelled origin on $B'$ to get
\[
                   h_{\rm st}(B')\le n^{10}+4W(1+\epsilon_j H).
\]
If $B'$ and $B$ have a common simple factor then $B'$ admits a geometric surjection to $Y$ since $B$ is isotypic. Use a field containing $k$, the field of the chosen record and all endomorphisms of $B'\times Y$. It has absolute degree at most $d_k[K:\mathbb Q] W 3^{16(2a)^4}$. The map and connected kernel $C'$ are then defined there and $B'$ is isogenous to $Y\times C'$. Apply (3) with **source $B'$**, the isogeny height inequality and the lower bound $h_{\rm st}(C')\ge-2a$ (also by (19)'s principally polarized input on $Z(C')$). This gives
\[
       H\le W^4(1+\epsilon_j H+\log(2D)+\log(2+H)),
\]
using $\log d_k\le F_1(x_g)+\log D$, $N_*<9W$, and the first bound for $[K:\mathbb Q]$ in (102). This is impossible by (106)–(108). This also rules out a base consisting of a single geometric point in the component in question.


**The actual high-level tuple.** Apply §1.30 with degree $e$, $m$ copies, and size parameter $e$ (the family description is much smaller). This gives a level $N=3^{2b}\le F_6(e)<w_{j+1}$ dividing $N_*$, and a tuple $(P_1,\ldots,P_m)\in B[N]^m$ whose geometric orbit avoids containment in any such divisor. The points are all defined over $K$ in the recorded coordinates. We claim that each point satisfies the avoidance in §1.31, that $z$ is étale at each, and that
\[
                     \mathbf w=(t,z(P_1),\ldots,z(P_m))
                  \quad\text{passes }(e,u)\text{ at scale }H.             \tag{110}
\]

To prove the claim, over $Z$ take the full finite étale cover of **all** ordered $m$-tuples of level-$N$ points, with repetitions. Composed with $Z$ over the open in $T$ it is still finite étale. For each retained nonvanishing condition of §1.31 use its homogenized zero test on the corresponding point. Include a numerator and denominator giving étaleness of $z$, for example the fixed stacked determinant at zero and its patch. Also, for any proposed nonzero relation $\Omega$ on $\mathbf w$ of degree $\le e$ and height $\le H/u$, homogenize $\Omega(T,z_1,\ldots,z_m)$ to degree $e$ separately in the coordinates of each fibre point using $X_0$. For a test of smaller degree we can also multiply by powers of $X_0$ to that multidegree. Each test is a closed zero condition on this cover. For $\Omega$ it is a polynomial in the point coordinates and $T$, and for the menu it can involve the record as well.

As in the construction of $Z$, count the geometric points satisfying a given zero condition, now on the whole cover over the open in $T$. The count at $t$ must equal the generic count: the elimination polynomials have degree $\le w_{j+1}$ and affine coefficient height $\le W(1+\epsilon_jH+H/u)$, so the stronger test on $t$ applies. Therefore if the chosen tuple met the condition, the whole geometric component of the cover through that tuple would satisfy it. In particular the entire monodromy orbit over the actual base record would satisfy it. But the specialized test is a **nonzero** section of $eL_m$ on the actual fibre power. This holds by retention for the menu. For $\Omega$, at least one of its coefficients as a polynomial in the $z_i$ remains nonzero at $t$ by the test on $t$, and the projection is dominant. Thus orbit containment contradicts §1.30. This proves (110) and all the claimed avoidance. The argument is uniform over the proposed relations even though their coefficients can belong to the enlarged torsion field. It does not assume that the actual tuple is a generic Galois orbit of that field.

**The functions in the independent coordinates.** Use the base coordinates $T$ themselves, and in each fibre slot the functions of §1.31. Consider all lists with these base functions followed by $a$ such functions per fibre slot in every possible way. They are algebraic functions in the independent variables $(T,z_1,\ldots,z_m)$, on the chosen branches. Indeed the root space is finite étale over $T$ and the maps $z$ are generically étale on the fibres and étale at the chosen points. The coefficients in their equations must be small, even though the recorded equations of the *actual* fibre can have height comparable with $H$. Here is why.

For each expression use the graph on its domain of definition in the family of fibre powers over $Z$, together with the projection to $(T,z_1,\ldots,z_m)$. Eliminate all variables except these and the single output $V$. At the generic point of the projected space only finitely many values of $V$ are possible. In the resulting Boolean test a permitted value must be a root of at least one nonzero polynomial of positive $V$-degree: off all such roots the truth value is constant, and there are infinitely many nonroots. Take the product of these polynomials and its squarefree part over the function field. It annihilates the expression on each dominating branch. The branch at our tuple is one of them, by étaleness there. The identity holds on the domain after clearing denominators. For all expressions in use, the nonzero denominators, leading coefficients and discriminants in this procedure are nonzero at $\mathbf w$ by (110) and the size estimates below. Thus the algebraic derivatives in (94) are the derivatives on this actual chart. This works also when the full system of equations has other sheets. Only the selected nonzero branches are needed.

**Size check.** We record bounds on the preceding procedures to remove a possible circularity in the choice of $e$. The only starting constants of positive height in the *equations* are the coefficients of (109), and in a test for $\Omega$ also its coefficients. The entries of the record and the torsion coordinates are variables. All other tests need just small integers, with $\zeta_n$ also in the record.

* With $w=w_j$ the polynomial lists in (109), including the number of monomials and all denominators from taking squarefree parts, fit $F_0^{\circ 50}(w)$. The initial validity tests with their projections, the root counts of size at most $w^s$, and the simultaneous choice of the open require at most ten successive applications of $F_2$ after this expansion. In detail eliminate the record tests first, take one copy of the product of the root lists per counted solution, eliminate the two counts bounding the number for each equality, and multiply the nonzero exclusion polynomials. There are at most the current list size of tests and each uses at most $w^s+1$ root tuples. All lists can be processed at once with one extra $F_0$ step per replication. The total space and open, their degrees, the integer test tuple and the degree and height multiplier of the small specialization thus fit $F_3^{\circ 2}(w)$.
* Making $m$ copies, including the full menu with at most $C^{am}$ choices of lists, is bounded by one more $F_3$ step. For the graph projection eliminate once per expression, form products, squarefree parts, leading coefficients, denominators and discriminants, using §1.25. Their expanded sizes, total height multipliers and number of entries, including the lists for (94), are bounded by $x=F_5(w)$. The bounds also include $s+mCH/H+C$ and the weights and heights needed in (94). The small-coefficient bound is $x(1+\epsilon_j H)$ by linearity in the starting heights. Thus (108) applies. **No high-level torsion equations are used in these charts.**
* Only now is the degree $e=F_{11}(x)$ needed for monodromy and the tests of (110). We can pay $F_6(e)$ for the level. To describe the points of order dividing it one can even use $N$ successive additions in the group graph, with auxiliary variables. The number of distinct points to count over each $T$ is at most $w^s N^{2am}$. In expressing this count use equality of the records and normalized point coordinates, not equality of auxiliary witnesses. Homogenization of $\Omega$ has at most $(1+e)^{s+am}$ terms before coefficients are combined, and all normalized chart choices can be enumerated. Forming these formulas, performing elimination on them and including the arithmetic costs uses at most ten applications of $F_3$ to $F_6(e)$. These outputs including the coefficient height multipliers are $\le F_{15}(w)=w_{j+1}$, since the composition $F_3^{\circ 10}\circ F_6\circ F_{11}\circ F_5$ is bounded already by $F_{12}$ on this range. The number $u$ does not increase polynomial degree anywhere in these steps.

These bounds justify the use of the two adjacent tests and of the field chosen in (107). This completes the construction of (110).


### 1.33 Pairing the two Jacobian bounds and returning to the archive

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | universal], with the inputs in §§1.1, 1.6, 1.19 and 1.30.** In particular the following is a proposed paper implication from specified external lemmas. The steps extending the arithmetic argument to growing field degree and moving marks in §§1.19–1.27 are new obligations for independent scrutiny. The geometric implication from (94) can be checked separately from them.

Use (110), the charts of §1.32 and
\[
                   \mathcal S=\mathcal S_0\ \cup\,
                                      \bigcup_{\nu=1}^m\mathcal S_{P_\nu}.
\]
Each coordinate outside $\mathcal S$ is integral and each $t_i$ is a unit there. The heights, size and weight bounds for (94) hold by (97), (101), (105) and the last size check. So do the genericity and precision hypotheses by (108)–(110).

In a chart the base factors $d\log T_i$ occur first. Modulo them the remaining differentials are the **vertical** ones at the $m$ points. The ordinary Jacobian denominator uses the base $dT_i$ and the same $m$ copies of the $dz$ coordinates. Thus the maximum log Jacobian at each place is at least
\[
 -\sum_i\log|t_i|_v
 +\sum_{\nu=1}^m
       \left(\log\max_{f_1,\ldots,f_a\in\mathcal R}
                \left\|\bigwedge d\log f_i(P_\nu)\right\|_v
                 -\log\left\|\bigwedge dz_i(P_\nu)\right\|_v\right).
\]
All combinations of slot choices are allowed. In particular this computation is insensitive to horizontal derivatives of the fibre coordinates or of the defining equations. The first sum contributes zero globally on $\mathcal S$. For each $\nu$, the denominator is a nonzero $K$-vector of the invariant top line by translation. It is a generator outside $\mathcal S$ by construction. Hence its **negative** log norm summed on $\mathcal S$ is exactly $h_{\rm st}(B)$, without any choices of a global integral generator. The numerator on $\mathcal S_0$ loses at most $E_a(H)$ per slot by (97). On $\mathcal S\setminus\mathcal S_0$ at least one slot pays for the prime by (105), and all other slots have nonnegative logs. Consequently
\[
 \begin{split}
 s(\mathcal S)+H/x
 &\ \ge\ \sum_{v\in\mathcal S}n_v\log\max_f |J_f(\mathbf w)|_v\\
 &\ \ge\ s(\mathcal S)-s(\mathcal S_0)+m(h_{\rm st}(B)-E_a(H))\\
 &\ \ge\ s(\mathcal S)-CH+10C(H-1-H/100).
 \end{split}                                                               \tag{111}
\]
This is impossible. In particular the base cost occurs **once** and the differential degree occurs **$m$ times**. Using an independent base for each slot, or invoking a bound that sums a prime once per mark, would lose precisely the feature used here.

We have proved from (94) and the stated geometric inputs that
\[
    1+h_{\rm st}(Z(Y))^+\le F_{20}(x_g)(2D)^{4000}
                                           \max(1+S_Y,G_Y)                \tag{112}
\]
for each representative with the *same* field $k$ from §1.29. This includes the compact quaternionic case even if $S_Y=0$. The torsion used in (111) is geometric over the auxiliary level field, not a lower bound on rational torsion on the original variety. The original point field's discriminant has disappeared by (102), while the loss $G_Y$ is available as an actual source of good intersections in (45).

Enlarge the parameter $M$ of §1.2 to $F_{21}(x_g)$ and take $U,V$ accordingly for the application of §1.15. Then $d_k\le V^{1/16}$ and (112) gives (43) without its focus term, using $h_{\rm st}(Z(Y))=8h_{\rm st}(Y)$. The full Hom, isogeny and semistability conditions have already been arranged. With $\alpha=2^{20}(16g)^6$ this gives (1) with $G=V^{3\alpha},\ T_0=V^\alpha,\ Y_{\rm bound}=V^{3\alpha+6}$. Equivalently one may take
\[
  B_{\rm paper}=(2D)^{4\alpha F_{21}(x_g)^2}
             \ \le\ (2D)^{F_{22}(x_g)}
             \ <\ (2D)^{\operatorname{ack}(32,g)}\qquad (g\ge1)           \tag{113}
\]
by §1.25. This is a bound on the **exponent in the prescribed base**, not just computability in $(D,g)$. For $g=0$ use §1.1 directly. The substitution in (1) then verifies the singleton and full-sublevel thresholds, the independent-list regulator with $r^r$, and the integer subgroup count in [the three conjunctions](../../statements_only/statements_only/LangSilvermanConjecture.lean#L352-L377) with the printed $B$. The archived statement itself is unchanged.

The route (94) $\Rightarrow$ (112) $\Rightarrow$ (113) never uses (A5), a uniform index bound for adelic Galois images, a decomposition of the input with bounded kernel, or a classification of the simple types. It also does not require the CM or quaternionic special calculations as imports. Their smaller class results and the explicit contacts in §§1.2–1.18 are independent checks on intermediate goals. In particular (55) alone was used for (56), not for the passage from (94) to (112).


### 1.34 What the same comparison gives for Height and BMY

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | universal], weak height estimate from (94).** For a variety with good reduction off $S$ over $F$ of degree $D$, put $s_F=\sum_{v\in S}\log Nv/D$. The same comparison yields
\[
           h_{\rm st}(A)\le F_{21}(x_g)(2D)^{4000}(1+\delta_F+s_F).        \tag{114}
\]
To see this directly use the representatives of §1.29. The endomorphism field is unramified outside $S$ and 3: the action fixing $A[3]$ is trivial on the endomorphism lattice modulo 3 by factoring through multiplication, and its finite image in the level kernel is trivial. Level 15 has the same assertion off 15. The representatives and their Zarhin products are good wherever $A$ is good, by the rational Tate module. The extension by the labels and the root is unramified there off $M_0$. So is the extension by the projective theta embedding. Indeed for inertia fixing the labels the centralizer is a translation, and the reductions at zero force that translation to be trivial just as in §1.29. Include the needed $N_*$ levels over $k$. This compositum $k'$ contains $K$ and has relative degree at most $F_{18}(x_g)$ by (107) and the level bounds (one can work separately for each type). It is unramified outside $S$ and the fixed rational primes of the levels. Consequently
\[
         \delta_K\le\delta_{k'}\le\delta_F+s_F+ F_{19}(x_g)
\]
by the relative different formula. More precisely the constant in the last inequality is bounded by $\sum_Y\log(15 M_0)+\log([k':F]!)$, which fits even ten $F_0$ steps on the degree bound plus $F_1(x_g)$. In (106) use $1+\delta_F+s_F$ for $L_Y$. The second line of (108) follows since the logarithms and products here, including the degree to power 1000, cost less than $F_{20}(x_g)$. No other step from (106) to (111) uses $L_Y$. Sum the resulting stable height bounds on representatives with multiplicities and use (3) from their product over $k$ to $A$ as in (24). The logarithmic isogeny cost fits (114). This also gives a family of effective height estimates on each fixed degree and dimension with a polynomial dependence on degree.

The [exact Height upper clauses](../../statements_only/statements_only/HeightConjecture.lean#L217-L232) require coefficient $g/2+1/(n+1)$ on $\delta_F+s_F$ and the specified additive term. In (114) the large constant multiplies the entire support. The loss is localized: (94) assumes $H\gg_x d^{1000}(1+\delta_K)$ and the auxiliary level field itself can ramify at the original bad primes. It is incorrect to count this as a sharp slope argument by sending $m$ to infinity. The field, the genericity bound and the arithmetic threshold all depend on $m$.

**CORRECTION [counterexample | independent_audit | instance] and [implication | independent_audit | class].** There is a normalization error in the genus-two comparison of [Seat 8, commit `713ca43`, lines 44–54](carbon_w20_ultrab_seat8_kausz_bmy_es_bc_and_hodge_deductions.md#L44-L54). The implication for BMY (2) with the same proposed constant survives. We detail the correction because it uses exactly the top-form sign checked in (111).

Grant the stable divisor calculation and Thomae formula in that argument. For $\Xi=\Delta_{\rm Liu}(\omega_1\wedge\omega_2)^{10}$, $Y=\Im\Omega$ and the period matrix $\Pi_1$, lines 47–48 give
\[
 \begin{split}
 |\Theta_{10}|&=2^{-8}\pi^{-20}|\det\Pi_1|^{10}|\Delta_{\rm Liu}|,\\
 \|\Xi\|&=|\Delta_{\rm Liu}|\,|\det\Pi_1|^{10}(\det Y)^5
                 =2^8\pi^{20}(\det Y)^5|\Theta_{10}|.
 \end{split}                                                               \tag{115}
\]
Thus the local archimedean summand in line 53 must **multiply** by $2^8\pi^{20}$ inside the log. The change is $2\log(2^8\pi^{20})$. The negative bound on the quotient in line 50 is not a bound on this summand. Also the fourth-power Thomae products give $\Theta_{10}^2$ with the stated multiplicity four per root pair. At $p=5$ the proposed witness $y^2=x^5-1$ is singular modulo 5. The same $x^6+x+2$ sextic used at 3 has $\Delta_{\rm Liu}=-381405952$, a unit at both 3 and 5. This repairs the witness without changing the stable divisor argument.

For an explicit test of the sign take $\Omega=i\left(\begin{smallmatrix}1&1/2\\1/2&1\end{smallmatrix}\right)$. For even characteristics $(a,b;c,d)$ the theta values are sums over $r\equiv a,\ t\equiv b\bmod2$ of
\[
                   (-1)^{(rc+td)/2}\,q^{r^2+rt+t^2},
                       \qquad q=e^{-\pi/4}.
\]
Use $4559/10^4<q<4560/10^4$ by Taylor bounds. Outside $[-10,10]^2$ the absolute tail is at most
$4(7/10)^{121}(1+2(7/10)/(1-7/10))/(1-7/10)<10^{-15}$ by the half-square bound on the form. In lexicographic order the ten lower bounds in thousandths are
\[
                  1259,913,913,913,1119,707,1119,707,1119,707 .
\]
Using $\pi>3$ and $\det Y=3/4$ gives $\|\Xi\|>47\,000\,000\,000$. This refutes a negative universal upper bound on the **corrected** log expression. For the positive upper bound on a Siegel fundamental domain, use the Gaussian splitting in line 49. In one dimension $y\ge\sqrt3/2$ gives $e^{-\pi y/2}<1/3$, so the two sums are at most $2$ and $3e^{-\pi y/8}$ by geometric series. Since $y^5e^{-\pi y}\le1$, (115) gives $\log\|\Xi\|<110$ from $2^8\pi^{20}(2^{12}3^8)^2$. The product formula therefore gives
\[
              \frac{\mathrm{nodeSum}(f)}{[E:F]}
                        \le 10D h_{\rm st}(J)+110D .
\]

Here is an exact repair at the proposed $A_2$, even with this weaker bound. Apply [Height](../../statements_only/statements_only/HeightConjecture.lean#L303-L310) to **$J^2$** at index $5n+4$, where $J$ is the genus-two Jacobian. Good reduction off the indicated curve support persists, and stable height is additive with the same product-area normalization. Thus multiplying the height bound on the square by $5D$ gives coefficient $10+1/(n+1)$ and additive term
\[
         5D\,\operatorname{ack}(28,5n+D+13)+110D
                     \le 10d\,\operatorname{ack}(28,10n+d+16)\quad(D\le d).
\]
This proves the indicated implication for [the second inequality only](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L280-L289) using the stated stable inputs. It requires the dimension-four Height upper estimate. If only the dimension-two estimate is allowed, use index $10n+9$ on $J$ and add $110d$ to the old intercept.


<a id="theta-regulator"></a>

### 1.35 The endpoint on the universal theta surface

**PROVED-FULL [theorem | unchecked | class].** In the setting of [Paid 1, Theorem 1.2, lines 30–38](carbon_w20_paid1_qm_x6_arakelov_and_b5_goodplace.md#L30-L38), the exact bigness threshold on the surface is **$1/2$**. There is also an endpoint height bound with an explicit geometric exception. Neither assertion needs a Diophantine approximation conjecture.

Work in characteristic zero over a smooth projective base curve $Y'$ after the indicated étale level change. More generally take an abelian scheme of principally polarized surfaces there with generically smooth symmetric theta divisor $C$, and $d=\deg\omega>0$ for the determinant Hodge line $\omega$. On a resolution $f:\widetilde C\to Y'$ write $L$ for the restriction and pullback of the rigidified symmetric line, $F=f^*\omega$. Write $W=\sum_{i=1}^6 W_i$ for the six Weierstrass sections, labelling all two-torsion after an étale cover if necessary. In $\operatorname{Pic}(\widetilde C)\otimes\mathbb Q$,
\[
                 W=3L-\tfrac32 F.                                         \tag{116}
\]

Indeed the cube calculation and GRR of lines 32–33 work in the rational Chow group of the base, not only in degree. For clarity, $\pi_*c_1(\mathcal L_{\rm NT})^3=0$ there by pushing forward under multiplication by two, since $64\ne16$. The relative effective theta divisor is a generator on every fibre. Its line therefore differs from the rigidification by the inverse of the pushforward line, of class $\omega/2$. Relative adjunction near the six sections gives $\omega_{C/Y'}=L+3F/2$. The six sections stay smooth and disjoint everywhere. In a product fibre the divisor is a pair of translated axes. The six odd characteristics are the three odd-even and three even-odd possibilities in the two elliptic factors. They lie three on each component away from the node, whose characteristic is odd-odd, hence even. Equivalently the theta function factors there and its gradient is nonzero at the six points. Thus no resolution over the nodes changes these computations.

On the generic fibre $L=K_C$ by adjunction. Riemann–Hurwitz for the canonical double cover gives $W\sim3K_C$. Hence $W-3L$ is represented by a vertical divisor, by extending the rational function on the generic fibre. Its intersection with every fibre component is zero. This follows on the axes from $3-3\cdot1=0$, on exceptional curves by contraction and on smooth fibres by degree. The intersection matrix of a connected fibre is negative semidefinite with kernel the total fibre, so the divisor is pulled back from the base over $\mathbb Q$ coefficients. Restrict to a section $W_i$. The rigidified line pulls back to a torsion class there by the multiplication formula. Disjointness and adjunction give
\[
         W_i^*\mathcal O(W)=N_{W_i/C}=(W_i^*\omega_{C/Y'})^{-1},
           \qquad [N_{W_i/C}]=-\tfrac32\omega .
\]
This identifies the pullback and proves (116). It also gives $W^2=-9d$, $L\cdot W=0$, $F\cdot W=6d$.

The rigidified line is nef. For example, on the abelian scheme first add a sufficiently ample pullback from the curve, then pull back by $[n]$, divide by $n^2$ and pass to the limit. GRR and restriction give $L^2=d,\ L\cdot F=2d,\ F^2=0$. Thus $L$ is nef and big. For $0\le\beta\le1/2$ the Zariski decomposition is exactly
\[
             L-\beta F=(1-2\beta)L+\tfrac{2\beta}{3}W,
                 \qquad \operatorname{vol}(L-\beta F)=(1-2\beta)^2d.       \tag{117}
\]
The negative components are disjoint with strictly negative self-intersection and perpendicular to the nef part. For $\beta>1/2$ the intersection with $L$ is negative, excluding even pseudoeffectivity. For negative $\beta$ one adds a nef class to a big class. In particular at $1/4$ the square vanishes **and the volume is $d/4$**. The implication from vanishing square to failure of bigness at line 36 fails. On the étale cover of the specified Shimura curve one also has $K_{Y'}=q'^*K_Y=\omega$ in rational classes for $q':Y'\to Y$. Thus the canonical class on the minimal crepant resolution is $L+5F/2$, of square $11d$. Here near a node the local equation is $xy=t^a$ up to a unit, with the usual rational double point resolution when $a>1$.

For all algebraic $P_y\in C_y$ outside the six sections, including on product fibres, (116) gives
\[
                 \widehat h_\Theta(P_y)\ \ge\ \tfrac12 h_{\rm st}(A_y)-O(1).
                                                                            \tag{118}
\]
In fact an effective divisor height is bounded below off its support. Take a lift to the resolution. The rigidified height agrees up to bounded error with the fibre canonical height by telescoping the global multiplication identity on a projective scheme. The Hodge height on the fixed compact base agrees up to bounded error with the stable Faltings height. To see the latter comparison, use the Hodge extension on a proper toroidal compactification with level, or the graph of the stable genus-two family in the proper stack of stable curves. The specialization lattice after a finite extension is the determinant of the Hodge lattice of a stable curve, also the invariant lattice of its semistable Jacobian. The fixed projective model metrics differ at finite places by a bounded amount, zero off finitely many primes, by extension to a common graph. The complex period norm is continuous on this compact family of abelian varieties. Product fibres are of compact type. This proves the uniform $O(1)$ assertion and does not specify a numerical intercept. At the six sections themselves the left side vanishes.

This result concerns a **divisor**. On the whole $m$-fold fibre power, for $N$ the summed rigidified class one has $N^{2m+1}=0$ and $N^{2m}\cdot\pi_m^*\omega>0$. The intersection $N^{2m}\cdot(N-\varepsilon\pi_m^*\omega)$ is strictly negative for $\varepsilon>0$ and $N$ is nef. That proves the full-power obstruction directly. No conversion of density of torsion into a statement about the movable cone is needed. Formula (118) cannot be applied to a decomposition $P=Q_1+Q_2$ without a bound on cancellation in the canonical pairing. The conjugate diagonal and the tangent-space determinant in §§1.15 and 1.33 use different data.


### 1.36 Two different tests on diffuse quadratic examples

**PROVED-FULL [implication | independent_audit | class] with a factor correction.** In [Paid 1, lines 47–69](carbon_w20_paid1_qm_x6_arakelov_and_b5_goodplace.md#L47-L69) keep the hypotheses of Theorem 2.1, including the component condition at **all** the indicated places and $m<q_1$. Write $H=\log A$, $s=\sqrt{1-1728a}$, and use the normalized heights of that theorem. The trace calculation gives
\[
        \widehat h_{\rm good}(P)+\widehat h_\infty(P)
        \ \ge\ \frac{H/3-\mathcal Q_2(1-1728a)}{4m}-4 .                  \tag{119}
\]
The proof given there with $2m$ in the denominator misses a factor at two separate steps. This qualification concerns the method, not a counterexample to the larger final floor. For the three literal clauses on the original B5 family §1.16 already treats every $Q$ without these component hypotheses.

Here are details to track the normalization. Over $M_0=\mathbb Q(a,i)$ the square root $s$ defines a quadratic extension $K_1$. Its norm-square obstruction is $(1728 A-1)^2+1728Q$ strictly between $(1728A-1)^2$ and $(1728A)^2$ since $A<Q\le2A-1$. An element of $\mathbb Q(a)$ which becomes a square on adjoining $i$ is a square or the negative of a square there. Both alternatives are excluded by the norm. Let $\tau$ be the involution over $M_0$ and put $z=\operatorname{Tr}_{K/K_1}(x(P))/m$ and $\eta=(z-\tau z)/(2s)$. At the two branches above the first pole the nodal abscissae are $0,-1/6$. The component condition forces reduction to the node in both, by the smooth-locus test on a minimal multiplicative Weierstrass cubic. Both roots occur since $s^2\equiv1$ there. Reduction of the average is unchanged since $m$ is a unit. Thus $\eta\ne0$. This step only needs nonidentity components, not the higher orders in line 55.

For the archimedean bound, normalize as in line 57. With $H>43$ one has $|48u^4|^{-1}<2\cdot10^{-9}$. The asserted $10^{-12}$ does not follow from this cutoff. On the unit maximum sphere the two degree-seven identities in line 58 at $B=1/864$ give a minimum of at least $36 B^2/(5+9B)=1/104000+1/103896000$ for the maximum duplication norm. The perturbation in either form is at most $8\cdot10^{-9}$, from the terms $-2A_w X^2 Z^2+A_w^2 Z^4$ and $4A_w X Z^3$. Thus the $1/104000$ bound survives. The scaled absolute discriminant is $\le1/1727$. Telescoping gives $\lambda_w\ge\frac12\log^+|X|-1.32$ since $\log(104000)/6-\log(1727)/12<1.32$. Also $|x|e^{-H/6}\le(18/5)\max(1,|X|)$. Bound each trace by a maximum. At a fixed complex embedding of $M_0$ there are **$2m$** lifts, including both branches. Consequently
\[
     \log|\eta|_v\le-H/3+4+\max_{w\mid v}2\lambda_w
               \le-H/3+4+\sum_{w\mid v}2(\lambda_w+1.32),
\]
where the last sum counts embeddings. After normalization this costs $4m(\widehat h_\infty+1.32)$, since $\lambda_w$ already has the factor $1/2$.

At a good finite place $w$ of $K$ let $r_w$ be intersection order with zero. Then $-\operatorname{ord}_w x\le 2r_w+\operatorname{ord}_w6$. Indeed one of $t=(-1+s)/864$ and $-1/432-t$ is integral at 2 and 3 by choosing the square root close to 1, using $(-1+s)/864=-2a/(s+1)$. The change of abscissa is $x\mapsto -x-1/6$, and the good equation has unit discriminant. At a bad place the phase hypothesis gives no pole. At $v$ of $M_0$ take $R_v=\max_{w\mid v}r_w$ with zero at bad places. For $k_v=\operatorname{ord}_v(1-1728a)$ use the integral valuation of $\eta$ in $M_0$ and bound each summand in the numerator over an algebraic closure, with valuation extending $\operatorname{ord}_v$. This yields
\[
        -\operatorname{ord}_v\eta
             \le\lfloor k_v/2\rfloor+2R_v+\operatorname{ord}_v(12m).
\]
Here $k_v=0$ at $v\mid6$. The floor simply uses integrality and works also at a ramified odd-order zero. Summing, $\sum_v R_v\log Nv/[M_0:\mathbb Q]\le2m\widehat h_{\rm good}$. At a split $v$ a single pole on one branch already costs twice what is allowed by the last inequality of line 62. Finally the finite terms in the log product formula are **minus** the orders. Together these bounds give (119), since $1.32+(4+\log(12m))/(4m)<4$.

The elementary counting conclusion survives in the following form. If $S_2$ is the square part of the rational norm, $\mathcal Q_2\le(\log S_2)/4$ by summing the integer floors in $\mathbb Q(a)$, since the extension by $i$ is unramified off 2. In the interval of length $1728A$ for the norm, count multiples of $M^2$ for $A^{1/12}\le M\le A^{3/4}$ by $O(A^{11/12})$. For larger $M$ the complementary factor is $\le1729^2\sqrt A$, and each such factor gives an interval of length $<1$ for $M$ by subtracting the square roots. Thus outside $O(A^{11/12})$ exceptional integers $Q$,
\[
                   \widehat h_{\rm good}+\widehat h_\infty
                          \ge 7H/(96m)-4 .                                 \tag{120}
\]
This gives $7/192$ at $m=2$. The two bounds in (119) are worst-case trace estimates. I have not ruled out a stronger inequality using additional relations among the conjugate points.

**PROVED-FULL [theorem | unchecked | class], real quadratic variant.** The proposed [real family at lines 112–116](carbon_w20_paid1_qm_x6_arakelov_and_b5_goodplace.md#L112-L116) can be made infinite with the stated prime windows, a genuine quadratic field, and exact asymmetric pole orders. The discriminant claim has a separate dependency, set out below. Write $b=1727=11\cdot157$, $I=\sqrt{-b}$, $A=(\prod_{i=1}^{p-1}q_i)^p$, $H=\log A$, and suppose
\[
 \begin{gathered}
        q_i=x_i^2+b y_i^2,\qquad 2^{p^2+i}<q_i<2^{p^2+i+1},\quad q_i\nmid 6b,\\
        \pm\prod_i(x_i+y_i I)^{2p}=X\pm U I,\qquad
        X=bV-1,\quad U>0,\quad X^2+bU^2=A^2,\\
        D_\beta=(1728U)^2-4(1728V-1)>0,\qquad
        D_\beta,\ bD_\beta\text{ nonsquares},\quad
        (2+1728X,\prod q_i)=1.
 \end{gathered}                                                             \tag{121}
\]
Take $\beta^2-1728U\beta+1728V-1=0$, $K_0=\mathbb Q(\beta)$, $a=-X+bU\beta$. Direct substitution gives
\[
 \begin{split}
 1-1728a&=-b\beta^2,\quad {\rm N}(a)=A^2,\quad
 bD_\beta=(1728A)^2-(1728X+2)^2,\\
 {\rm Tr}(a)&=-2X+1728bU^2\equiv-X(2+1728X)\pmod{q_i}.
 \end{split}                                                               \tag{122}
\]
Since the chosen prime element occurs without its conjugate at $q_i$, neither $X$ nor $U$ vanishes modulo $q_i$. The trace is a unit, so exactly one prime above $q_i$ divides $a$ and has order $2p$, with the other prime absent. In particular $1/a$ and its conjugate have different pole supports. The curve has split multiplicative reduction at these primes in the indicated extension of degree eight over $\mathbb Q$ by adjoining $i$ and $\sqrt b$, and good reduction elsewhere by the integral-branch calculation above. The order at a pole is unchanged in that extension. At both real embeddings $a\ge 1/1728$ and their product is $A^2$, so the archimedean part of $h(1/a)=H+J$ satisfies $J\le(\log1728)/2$.

The correct square-part expression in $M_0=K_0(i)$ is
\[
                  \mathcal Q_2=\tfrac12\log|1728V-1|+O(1).               \tag{123}
\]
Indeed $\beta$ is a unit above 6, and the fixed $b$ costs at most $\tfrac12\log b$. A height of $\beta$ with a tiny conjugate need not equal this norm expression. If $|X|\gg A$ then (123) is $H/2+O(1)$, enough to defeat the proposed one-coordinate lower bound. The large polynomial discriminant in (122) does not alone control the field discriminant.

The proposed $p=3$ second prime $240197$ is outside $(2048,4096)$. In fact the only possibilities with positive coordinates are $(12,1)$ in the first window and $(36,1),(42,1)$ in the second. Neither gives the necessary sixth power congruent to $\pm1$ modulo 1727. A replacement at $p=5$ is
\[
       (x_i,y_i)=(8232,1),(11589,2),(16419,2),(23235,8)
\]
with norms $67767551,134311829,269590469,539975753$. Use the minus sign for the real part. The exact test in the companion verifies (121), including a nonsquare check at 29.

Here is an existence proof, with no need for effective lower bounds on the least member. Take sufficiently large primes $p\equiv1\bmod 360$. In the imaginary quadratic ring of integers choose prime generators $\alpha_i=x_i+y_iI$ in fixed residue classes. Require $\alpha_i\equiv1\bmod 2b\mathcal O$ and take $\alpha_i\equiv1\bmod19\mathcal O$ except $\alpha_1\equiv1+I\bmod19\mathcal O$. This forces integral coordinates. All residues are units at the modulus. The prime ideal theorem in fixed ray classes gives $\gg T/\log T$ choices of prime norm in each window $(T,2T)$, since degree-two prime ideals contribute $O(\sqrt T)$. An ideal in the prescribed class of a principal ideal admits such a generator by the ray equivalence. Use the minus sign. Then $X\equiv-1\bmod b$, and modulo 19 we obtain $A=18$, $X=16$, $D_\beta=12$. Indeed $I^2=2$ there, so the nonzero residues lie in $\mathbb F_{19^2}^\times$ of order 360. Here $b$ is a square and 12 is a nonsquare.

Choose the generators independently and uniformly from those finite lists. The following two exclusions leave positive probability.

* For any $i$ vary one other $\alpha_j$ with the rest fixed. At the prime over $q_i$ **not** dividing $\alpha_i$, $2X$ is minus the product of the indicated powers, as the conjugate term vanishes. The condition $q_i\mid2+1728X$ therefore confines $\alpha_j$ to at most $2p$ residue classes modulo that prime ideal. Each class contains $O(1+T_j/q_i)$ lattice points in the disk of squared radius $2T_j$, by the minimum distance $\sqrt{q_i}$. Summing the resulting probabilities over $i$ gives $O(p^2 \max_j(\log T_j)/\min_j T_j)=o(1)$.
* With all but the last generator fixed, the exceptional angles for $|X|<c A$ or $\sqrt b U<c A$ form $O(p)$ sectors of total angle $O(c)$ for $0<c<1/4$. The number of prime generators there is $O(cT/\log T)+o(T/\log T)$ with an absolute implied constant for this fixed field. To verify uniformity, count lattice points in those sectors in an integral ideal $\mathfrak d$. The main term is area divided by the covolume of $\mathcal O$ and by $N\mathfrak d$. The error is $O(p(1+\sqrt{T/N\mathfrak d}))$, by the fixed finite set of ideal shapes up to similarity and the boundary length bound. Apply the Selberg upper sieve with squarefree ideals of norm $\le z=T^{1/10}$. In detail, majorize the prime indicator on this annulus by $(\sum_{\mathfrak d\mid(\alpha)}\lambda_{\mathfrak d})^2$ with $\lambda_1=1$. The quadratic main coefficient is $\sum_{\mathfrak r}\varphi(\mathfrak r)(\sum_{\mathfrak r\mid\mathfrak d}\lambda_{\mathfrak d}/N\mathfrak d)^2$, using $N(\mathfrak d,\mathfrak e)=\sum_{\mathfrak r\mid(\mathfrak d,\mathfrak e)}\varphi(\mathfrak r)$. Set each inner sum to $\mu(\mathfrak r)/(\varphi(\mathfrak r)G)$ on the squarefree range, $G=\sum_{N\mathfrak r\le z}\mu^2(\mathfrak r)/\varphi(\mathfrak r)$. Inversion gives $\lambda_1=1$, $|\lambda_{\mathfrak d}|\le1$ since adjoining all divisors of $\mathfrak d$ to the coprime complementary indices contributes $N\mathfrak d/\varphi(\mathfrak d)$ in $G$. The main coefficient is $1/G\ll1/\log z$ by the positive density of squarefree ideals (ideal counting and Möbius inversion). The total error is $O(pz^2\sqrt T)=o(T/\log T)$. This proves the bound.

Take $c$ small and fixed. Now $D_\beta>0$ for large $p$, (121) holds and (123) has the stated linear main term. In particular these examples do defeat the trace floor even after repairing its arithmetic hypotheses.

**How they enter the literal problem.** Write $K_0=\mathbb Q(1/a)$ as above. If $\delta_{K_0}\ge H/C_1$ for a fixed $C_1\ge1$, then $\delta_{K_0}\le dS_i+d^3G_i+\log2$ by (48) and the different estimate. In fact a nontrivial conjugate here is nonisogenous by (122), so there is no third case in (57). Thus $1+H\le4C_1d^3L_i$. This yields all three clauses through arbitrary kernels for $C_1\le\mathscr C^2$ within (56), taking the parameter in (43) large as in §1.18. For larger fixed $C_1$ use $\max(\mathscr C,C_1)$ instead of $\mathscr C$ before comparing to the archive. This argument uses the **true** field discriminant. It is independent of the polynomial discriminant claim.

Conversely, grant (55) **only for degree two** and apply it to $x=1728a$. Here $h(x)=H+\log1728$, exactly, and
\[
  R_{K_0}(x)\le H/p+\tfrac12\log|1728V-1|+\log(6b)
           \le (1/p+1/2)H+12 .
\]
The gap in (55) is at least $7H/48$ before constants. Thus $H\le 2^{2010}\mathscr C(1+\delta_{K_0})$. This supplies the missing lower estimate asymptotically under the named arithmetic import. The converse upper bound $\delta_{K_0}\le H+10$ follows from (122). In particular **all** such real examples, with no lower discriminant assumption, are accounted for by (56) conditional on the degree-two input. The proof does not assume that the trace floor is a necessary condition for small points.


### 1.37 The quaternionic orbit, its correct regulator and two local lower bounds

**CORRECTION [counterexample | independent_audit | class].** The discriminant $36$ in [Paid 3, lines 90–98](carbon_w20_paid3_common_theory_duality_and_bridge_a.md#L90-L98) is correct. The matrix and the regulator identity are not. Continue with $i^2=-1,j^2=3,k=ij,\mu=3i+j$ in the quaternion algebra, in this paragraph using $k$ for an algebra element. Then $i^*=-2i-j,\ j^*=3i+2j,\ k^*=k$. In the specified basis
\[
       1,\ i,\ (1+i+j+k)/2,\ (-1+i+j-k)/2
\]
the half-trace matrix actually is
\[
 G=\tfrac12\operatorname{Trd}(e_a^*e_b)_{ab}
  =\begin{pmatrix}
    1&0&1/2&-1/2\\
    0&2&-1/2&-1/2\\
    1/2&-1/2&3/2&-1/2\\
    -1/2&-1/2&-1/2&3/2
    \end{pmatrix}.
\]
Its leading minors are $1,2,9/4,9/4$. In the original basis $1,i,j,k$ the middle block is $\left(\begin{smallmatrix}2&-3\\-3&6\end{smallmatrix}\right)$, and the first and last diagonal entries are $1,3$. This gives the displayed matrix by direct multiplication. The given lattice contains $j=e_2+e_3-i$ and $k=e_2-e_3-1$. It is the order $\mathcal O$ of discriminant six (closure can be checked on the four basis vectors, and the trace discriminant is $-36$).

Independently, $u=2+j$ is a unit with inverse $2-j$. The marked bases $e_a u^m P$ and $e_aP$ of the orbit have the **same determinant** for every integer $m$, since right multiplication is unimodular. For every nontorsion algebraic $P$ the points $u^m P$ are distinct: $u$ has eigenvalues $2\pm\sqrt3$, and any nonzero element in the division algebra acts by an isogeny after clearing denominators. They are in one number field, so their heights are unbounded by Northcott. Nontorsion algebraic points exist, for instance by varying the values of a finite projective projection of the variety, giving points of bounded degree and unbounded height. Thus even a change of the asserted constant cannot give an all-point identity with the fourth power of height.

**PROVED-FULL [theorem | unchecked | class], replacement.** Let $A$ be a polarized surface with this action respecting the indicated Rosati involution. For an algebraic point $P$ write $h(P)=\widehat h_\Theta(P)$, use the half-pairing $b(P,Q)=(h(P+Q)-h(P)-h(Q))/2$ of the archive and write $\mathcal R(P)=\det(b(e_aP,e_bP))$. The determinant in the convention of Paid 3 is $16\mathcal R(P)$. In the real splitting of the quaternion algebra put $*$ in transpose form by a choice of Euclidean basis. For nontorsion $P$ there is a unique positive definite symmetric real matrix $S_P$ such that
\[
 \begin{split}
 b(\alpha P,\beta P)&=\tfrac12\operatorname{tr}(S_P\alpha^*\beta),\qquad
 h(P)=\tfrac12\operatorname{tr}S_P,\qquad S_{\alpha P}=\alpha S_P\alpha^*,\\
 \mathcal R(P)&=\tfrac94(\det S_P)^2\le\tfrac94 h(P)^4 .                  \tag{124}
 \end{split}
\]
In particular $16\mathcal R(P)\le36h(P)^4$, with equality exactly at a scalar $S_P$. Indeed the Rosati adjoint identity for the height pairing gives the functional $X\mapsto b(P,XP)$ on the rational algebra, invariant under $*$. Extend by real linearity and use the nondegenerate trace form. The four orbit vectors are integrally independent modulo torsion since any nonzero rational quaternion is invertible. The canonical height on the real span of the Mordell–Weil lattice is positive definite, so the trace representation forces $S_P>0$ by testing rank-one matrices. This positivity uses real extension of the pairing, not an algebraic endomorphism of rank one. The transformation rule is cyclic invariance of trace. Right multiplication by $S_P$ on the matrix algebra has determinant $(\det S_P)^2$, giving (124). At torsion take $S_P=0$. This argument with the division action does not actually need the fibre to be simple.

There is a useful exact reduction to units. Put $\lambda(P)=\min_{0\ne\alpha\in\mathcal O} h(\alpha P)$. Then
\[
 \sqrt{\det S_P}\ \le\ \lambda(P)\ \le\,
          \frac6\pi\sqrt{\det S_P},\qquad
        \lambda(P)=\min_{\alpha\in\mathcal O^\times}h(\alpha P).            \tag{125}
\]
For the lower bound use arithmetic-geometric mean on $\alpha S_P\alpha^*$, retaining the factor $|\operatorname{Nrd}\alpha|\ge1$. For the upper bound the lattice with quadratic form $h(\alpha P)$ has covolume $(3/2)\det S_P$ and squared minimum $\lambda(P)$. The Blichfeldt weight $(1-2\|x\|^2/\lambda(P))_+$ has sum at most 1 in every lattice translate. Indeed for $l$ points in the support, $l\sum\|x_j\|^2\ge\sum_{i<j}\|x_i-x_j\|^2\ge l(l-1)\lambda(P)/2$. Integrate over a fundamental domain. The integral of the weight in dimension four is $\pi^2\lambda(P)^2/24$, giving (125). Since $6/\pi<2$, a shortest element has norm $\pm1$ and hence is a unit. Its inverse is in the order by the reduced quadratic equation. In particular all four heights $h(e_a Q)$ at a shortest $Q$ are at most $4\lambda(P)$, by $\|e_a\|_{\rm op}^2\le\operatorname{Trd}(e_a^*e_a)\le4$. For every $P$ the shortest and largest squared successive minima of the orbit lie between $\lambda(P)$ and $4\lambda(P)$ for nontorsion. This is an intrinsic uniform comparison despite arbitrarily skew **marked** bases.

**A determinant test on the full surface [theorem | unchecked | class].** Now assume the geometric fibre is simple, with a symmetric principal theta line and the marked action defined over a number field $k$. Choose either one of the following weights $G>0$.

1. Use the weight $G$ in (42) for the surface $A$ itself and one $\tau$, over $k_\tau$. No hypothesis on the point is needed for this test.
2. For a particular $Q\in A(k)$, take the sum of $\log Nv/[k:\mathbb Q]$ over good reductions admitting a polarized automorphism $J_v$ over the algebraic residue field such that
   \[
   J_v^2=-1,\quad J_v\text{ commutes with }\bar{\mathcal O},\qquad
                         \bar i\,\bar Q=J_v\bar Q .                        \tag{126}
   \]
   Any finite subcollection will do. This is a special-fibre test, applicable also to supersingular reductions. The last condition is material. An extra endomorphism on the reduction by itself is insufficient.

Use
\[
 L=\max(1,h_{\rm st}(A)^+,G,\log(2+1/G)),\qquad
                         n=4\lceil 2^{32}L/G\rceil .
\]
Then for $Q$ nontorsion, using its own weight in case 2,
\[
                        h(Q)\ \ge\ 2^{-94}G^3/L^2 .                       \tag{127}
\]
In case 1 this yields for **every** nontorsion $P\in A(k)$
\[
                  \mathcal R(P)^{1/4}\ge 2^{-95}G^3/L^2 .                 \tag{128}
\]
It holds in case 2 as well if (126) is tested on a shortest $Q=uP$. In either case for a torsion $Q$ under the indicated test, $\operatorname{ord}(Q)\le2^{10}n^2$. Thus case 1 gives $\#A(k)_{\rm tors}\le(2^{10}n^2)^4$. In particular a fixed fraction of large height in these weights gives a linear point bound. Unlike an absolute bound on a power of a height, the determinant estimate here has the scaling of the proposed regulator test.

**Case 1.** In (44)–(45) use $X=A\times A^\tau$, $M=\Theta\boxtimes\Theta^\tau$ directly. Take a field defining all its geometric endomorphisms by adjoining just the field of the action on the endomorphism lattice to $k_\tau$. It is unramified at every good prime of $X$ by the faithful injection into the endomorphisms of any prime-to-residue-characteristic Tate module. Thus the full weight $G$ is retained after summation over all the upper primes. Use $T=3n$ and
\[
           \Gamma=\{(\alpha Q,\alpha^\tau Q^\tau):
                         \ \alpha=\sum x_i e_i,\quad 0\le x_i\le T\}.
\]
Except when $Q$ already has torsion order $\le2^{10}n^2$ the elements are distinct in their first coordinates. For a nonzero difference $\alpha$, $0<|\operatorname{Nrd}\alpha|\le G_{\rm tr}(\alpha,\alpha)\le32T^2$, where $G_{\rm tr}$ is the half-trace matrix in (124), by the triangle inequality. The reduced conjugate is integral. A collision would therefore force the order to divide a nonzero integer $\le32T^2$.

We give the size argument explicitly, since applying a one-variable zero lemma to this regulator would lose a large power. Put $b=\deg_{nM}X=24n^4$. We have $|\Gamma|>b$. If fourfold sums from $\Gamma$ give full evaluation rank, use them in $X$. Otherwise let $D$ be a nonzero section divisor of $nM$ containing the fourfold sums, and intersect translates $D-x$ for $x$ in the $j$-fold sums, $0\le j\le4$, starting at $D$. These intersections contain zero and decrease because $0\in\Gamma$. A dimension plateau occurs. For a top component $C$ of the later intersection, the locus of its translators into the earlier one contains $\Gamma$. By the argument of §1.15 it is a union of cosets of $Y=\mathrm{Stab}(C)^0$ of total $nM$-degree $\le b$. Thus $Y$ has positive dimension and some coset contains **more than** $b_Y=\deg_{nM}Y$ grid points. By simplicity $Y$ is a surface, and its projection to the first surface is surjective since the first coordinates in that coset are distinct. Subtract one fixed point of this coset from its selected grid points, obtaining $\Gamma'\subset Y$ of size $>b_Y$.

On a simple surface with such a set, the pair sums already have full rank for the restricted line. Otherwise intersect the translates by negatives of the set of a section divisor containing those sums. The intersection contains the set, so has a curve component by the degree bound. Its translators into the divisor include the whole set, yet there are at most $b_Y$ by the same bound since a proper curve has finite stabilizer. This proves the assertion. Thus either on $X$ or on $Y$ we have independent evaluations, all reducing to the diagonal graph and with first projection of the subvariety surjective. They all have coefficient magnitudes at most $4T$ in the indicated two-axis construction. Their heights for the restricted $M$ are at most $2048T^2 h(Q)$ by the triangle inequality and the four operator bounds after (125).

In dimension $a\le4$ and degree $\deg_{nM}\le b$, the $C_L$ of (13) for the restricted line is $\le2^{19} L$: use $h_{\rm st}(X)=2h_{\rm st}(A)$, and for a proper $Y$ use the finite projection of degree at most $b$ by intersection with the first pullback and the isogeny height inequality. In both cases $\log n\le27 L$. By (42), (44)–(45) and (15) this gives
\[
           n\cdot2048T^2 h(Q)+2^{19}L\ \ge\ nG/256 .
\]
Since $2^{34}L/G\le n\le2^{35}L/G$, the torsion contradiction and (127) follow. Apply (125) to a shortest $Q$ and use $\mathcal R(P)^{1/4}=\sqrt{3/2}\sqrt{\det S_P}\ge\lambda(P)/2$ for (128).

**Case 2.** In the special fibre $\psi=\bar i-J_v$ is a nonzero nonisogeny, since $(\bar i-J_v)(\bar i+J_v)=0$ and $\bar i$ does not centralize the specialized quaternion action. Hence its reduced kernel is a union of elliptic translates, stable under $\bar i$. Its total theta degree is at most
\[
 \Theta\cdot\psi^*\Theta\le2\Theta\cdot(\bar i^*\Theta+J_v^*\Theta)
                               =2(4+2)=12 .
\]
Here $\Theta\cdot i^*\Theta=\operatorname{Trd}(i^*i)$ by the characteristic polynomial on homology, or by comparing the term linear in $t$ in $\chi(\Theta+t\,i^*\Theta)=\operatorname{Nrd}(1+t\,i^*i)$. The latter follows by squaring and using that the degree of an endomorphism is its reduced norm squared. The intersection is preserved in good specialization. The estimate includes inseparable kernels by the argument of (44).

Use now the two-dimensional coefficient grid $(a+bi)Q$ with $0\le a,b\le T$. It is distinct unless the claimed torsion bound holds, and $|\Gamma|>2n^2$. The pair sums have full rank on the simple surface by the preceding argument, and reduce to this kernel for each tested place. The same conormal filtration as in (45) at $h=\lfloor n/48\rfloor$ has length at most $12n\binom{h+1}{2}\le h n^2/2$ for the image modulo the $h$th power of the uniformizer. Thus the evaluation length is at least $n^3/256$. The grid heights are bounded by the same $2048T^2 h(Q)$. This gives the same last determinant inequality on $A$ directly and proves (127).

This answers the marked-orbit comparison in a form compatible with the archived pairing. On the compact family (51) supplies the first test without assumptions on a point. At an order-two orbifold lift a square root of $-1$ commuting with the action is part of the marked stabilizer, and the test (126) additionally asks for a point intersection. Even on such a fibre, two nonzero rank-one kernels of $i\mp J_v$ do not cover the surface. The test does not assert that every supersingular prime contributes.


### 1.38 What the torsion estimate proves and a stronger finite configuration lemma

**PROVED-FULL [theorem | independent_audit | class] with a scope correction.** [Seat 12, lines 129–139](carbon_w20_ultrab_seat12_erh_classgroups_fable_r2_and_ls_g2.md#L129-L139) charges the full degree of the extension for good reduction. Even that exponential estimate, if granted, would not give the printed bound. [Lines 352–359](../../statements_only/statements_only/LangSilvermanConjecture.lean#L352-L359) have exponent $\operatorname{ack}(32,2)$ **independent of $D$** for surfaces. For every fixed $C>0$, $2^{cD}/(2D)^C\to\infty$ when $c>0$. The three literal predicates are given in §1.1. There are no `QuasiIntegralPoints` or `IntegralPoints` conjuncts. Likewise the existence of a computable coefficient in a Vojta argument does not give the polynomial comparison. The ramification upper estimate of line 141 on lifting to fine level is not an equality for each specialization.

There is a useful sharpening requiring no polarization over the local field. If $A/K$ of dimension $g$ has potential good reduction at two places $v_i$ over different rational primes, $q_i=Nv_i$, then
\[
                     \#A(K)_{\rm tors}
                         \le ((1+\sqrt{q_1})(1+\sqrt{q_2}))^{2g}.         \tag{129}
\]
In fact the required local extensions can be totally ramified. In the absolute Galois group of the completion take the kernel of the finite inertia action on a prime-to-residue-characteristic Tate module, **inside inertia**. It is closed normal in the local Galois group. In the quotient choose a lift of a topological generator of the unramified quotient $\widehat{\mathbb Z}$. The closed procyclic group it generates maps isomorphically onto $\widehat{\mathbb Z}$, since the map from the free procyclic group to this lift is a section on projection. Its inverse image is open because the remaining inertia is finite. The corresponding extension has residue degree one and trivial inertia action on that Tate module. Apply Néron–Ogg–Shafarevich, torsion specialization and the Weil bounds. Charge the prime-to-first part at the first prime, and the remaining primary part at the second. This proves (129). It also avoids using a nondegenerate alternating form modulo a specified prime for an arbitrary unpolarized input.

For instance with potential good reduction everywhere, choose places over 2 and 3. The bound becomes $\le 2^{g(4+3D)}$. If instead $q_1,q_2\le(2D)^C$ one has $\le(2D)^{2g(C+2)}$, a genuine polynomial estimate, including all multiquadratic fields with $C=4$ by residue degrees at most two. Requiring this last norm condition on every field would be incorrect. For any finite list of rational primes and integer $D>1$ one can choose a monic degree-$D$ integer polynomial reducing to an irreducible polynomial of that degree at each by CRT. It defines a field in which each listed prime has residue degree $D$ by separability and the unit discriminants at those primes. This is a limit on the inference from (129), not a counterexample to polynomial torsion.

**PROVED-FULL [theorem | unchecked | universal].** The grid step of §1.37 has the following form independent of quaternionic multiplication. It also shortens the rank descent used in §1.15. Let $X$ have dimension $a>0$, let $L$ be ample and symmetric and $\Gamma$ a finite set containing zero with $|\Gamma|>\deg_L X$. Then there exist a positive-dimensional abelian subvariety $Y$ with $\deg_LY\le\deg_L X$ and independent evaluations of $L|_Y$ of full rank on sums of at most $a$ points of $\Gamma-\gamma_0$ in $Y$ for **one** $\gamma_0\in\Gamma$. Moreover one can retain a set $\Gamma'\subset(\Gamma-\gamma_0)\cap Y$ of size $>\deg_LY$ containing zero with the evaluations on its sums. Indeed if the $a$-fold sums do not give full rank, the same plateau in the $a+1$ intersections produces a proper positive-dimensional $Y_1$ and one coset meeting $\Gamma$ in more than $\deg_LY_1$ points. Subtract one of those points. Repeat inside $Y_1$ with the restricted line. Subtracting a point of a previously translated subset simply replaces the initial translating point. Induction in the dimension proves the assertion, with full rank automatic in dimension one by degree.

In (46) for a simple $B$ one can therefore use a set of paired torsion points of cardinality $>b_0$ directly. Distinct first coordinates persist after translation, and two distinct projections suffice for surjectivity onto a simple variety. The reduction graph is a subgroup, so all sums still qualify. This bounds cardinality by $b_0$ in this case. For a dense cyclic first coordinate choose the multiples $0,\ldots,b_0$ to bound all final indices by $m b_0$ in absolute value. A nonzero projected difference forces surjectivity by density. This proof uses neither concentration of a single orbit basis nor any inference from an exponential function of $D$. It sharpens those particular losses in (47), leaving its stated uniform budgets valid.


### 1.39 The coefficient one on the discriminant from rational Jacobians

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | universal], assuming (94) only over $\mathbb Q$.** Here the constant is allowed to grow quickly with degree, unlike (55). The benefit is a sharp coefficient of the field discriminant, including when it varies along with the support. If $D\ge1$, $L\ge10^6(D+1)^2$ is an integer and $[F:\mathbb Q]\le D$, then
\[
 \boxed{\quad(1-1/L)h(\xi)\le \delta_F+R_F(\xi)+F_{19}(L),
                          \qquad \xi\in F\setminus\{0,1\}.\quad}          \tag{130}
\]
This provides a second route from the ATG comparison. It avoids the arithmetic extension to large fields in (94). It does **not** give the polynomial-in-$D$ constant in (55). We give details because charging the discriminant of a splitting field, or just paying for every rational prime under a contact, will not give (130).

It suffices to prove this with $E=\mathbb Q(\xi)$ in place of $F$. For a finite extension the loss of normalized contact weight at a prime is bounded by the relative log different there. Indeed at primes above a contact the orders $e-1$ suffice to fill the difference between $\sum f$ and $\sum ef$, and the contact condition is unchanged. The discriminant formula proves the assertion. The same observation will apply to any specified set of primes lifted from below.

**Rational parameters.** Put $H=h(\xi)$ and suppose $H>F_{19}(L)$. Let $d=[E:\mathbb Q]$ and let $y$ consist of the $d$ rational coefficients other than the leading 1 of the monic minimal polynomial $P$. The joint affine height is $\le dH+d\log2$ by multiplication of the linear factors. Also $H\le h(1,y)+\log(d+1)$ by the root bound. Use (107) with $s=d,\ x_g$ replaced by $L$, omitting both $N_*$ and the extension. Use **rational coefficients** for both adjacent tests. As in (108),
\[
  H>2^{1000}F_{11}(x_j+u_j),\qquad
  W(1+\epsilon_j H+H/u_j)<\epsilon_{j+1}H,\qquad
  x_j(1+\epsilon_j H)<H/F_{11}(x_j+u_j).
\]
Indeed the forward and backward loops fit $F_{18}(L)$, and the initial $F_{19}(L)$ allows its hundredth power. Choose $j,t,T,w,x,e,u$ as in §1.32. Here $t\in\mathbb Q^r$. We have $r>0$, since otherwise (109) and the root bound applied to each coefficient give $H\le d(\epsilon_jH+\log(w+1))+\log(d+1)$. The tuple $t$ passes $(F_{11}(x),u)$, by the stronger test and $1/u\le\epsilon_{j+1}$.

Use the finite étale choices for the remaining $y$ in (109). Retain the branches with $P$ separable and $P(0)P(1)\ne0$, and take their full finite étale cover of ordered roots $X_1,\ldots,X_d$. Here and below we may shrink the $T$-open about $t$ as justified below. At the actual point write $\xi_i=X_i(t)$ and $X_I=(X_i)_{i\in I}$ for ordered $r$-subsets. The differentials of the $X_i$ span the $r$-space since the $T$ are coefficients of $P$, hence signed elementary symmetric functions of the roots. Choose $I$ with
\[
                   J_I=\det(\partial X_I/\partial T)\ne0
\]
at the actual point. Take its orbit $\mathcal I$ under the splitting group over $\mathbb Q$. The actual branches of the $y$ have rational values and rational first derivatives at $t$, by implicit differentiation of (109). Therefore all conjugate determinants in the orbit are nonzero. Every $i$ is included with probability $r/d$ for the uniform orbit measure by transitivity.

Let $\mathcal S$ consist of infinity and the rational primes at which some member of the following list is not a unit under a chosen prolongation:
\[
                t_i,\qquad \xi_i,\qquad 1-\xi_i,\qquad
                              J_I(t)\quad(I\in\mathcal I).                \tag{131}
\]
All entries used are nonzero. The list as a set is Galois invariant up to signs. Its finite weight is at most $xH$. In fact all values have height at most $F_2(w)(1+H)$ by the determinant formulas, and there are at most $4(d+1)!$ values. A nonunit of height $h$ and degree $b$ costs at most $2bh$ in rational log primes, and $b\le d!$ here. The same $x$ bounds all coordinate heights divided by $H$.

**Charts for the primes missed by a basis.** For each basis $I$ and entry $b$ of (131) construct a relation
\[
                   \sum_{k=0}^l A_k(X_I)b^k=0                             \tag{132}
\]
with integral polynomial coefficients and both end coefficients nonzero as polynomials and at the actual point. Take $l>0$. We explain carefully the smallness and nonvanishing assertions used here.

1. The $b$ are expressions on the ordered root cover with small rational defining coefficients, taking the corresponding functions of $T$ in (131). On the locus $J_I\ne0$, projection to $X_I$ is étale, in particular dominant on each component and quasi-finite. Keep $b\ne0$. Eliminate all variables except $X_I$ and $b$ on the graph of this expression, as in §1.32. Over the generic $X_I$ a finite nonempty set is obtained. The product of the nonzero positive-last-degree equations in the Boolean test, stripped of every factor equal to the last variable and cleared of denominators, has the required form. Its identity holds on the entire locus on which the expression is regular by dominance and density.
2. For each of its two nonzero end polynomials, take also every nonzero partial derivative of every order. Each of these functions of $X_I$ is nonzero on every component with $J_I\ne0$, by dominance there. All are nonzero at the actual point. To justify this specialization apply the root-count construction in §1.32 to the discriminant and marking tests first, then on the ordered root cover to the numerators of the determinants and of these polynomials. Keep the counts at their generic values over $T$. At a point of this open only components with identical vanishing can give a zero. This also justifies the first selection of the separable branches. One can work with **all** $I$ and all nonempty loci above, independently of the actual group. Thus the exclusions in $T$ have rational coefficients.
3. Normalize each end polynomial **separately** to a primitive integral polynomial $A$ for taking derivatives. Scaling does not affect logarithmic derivatives. For (132) itself use a common integral normalization for all coefficients. In the menu of (94) include, for each slot of $I$, the three functions $X_i,1-X_i,X_i/(X_i-1)$, in all combinations. Also allow replacement in any one slot by any nonzero partial derivative, including order zero, of an $A$ in item 2. Use the actual branches. Their equations over $T$ are obtained by projection to $T$ and the single output, with squarefree parts as in §1.32. The nonzero denominators and discriminants in $T$ are included in the exclusions.

For numerical detail all starting lists in (109), including the coefficient tests, ordered roots, determinants and the number of branches $\le w^d d!$, fit $F_1(w)$ by §1.25. The initial root counts, graph eliminations for (132), products, partial derivative lists, subsequent root counts and the output equations require fewer than twenty successive applications of $F_2$ after expansion. Replicating a tuple, passing from rational lists to primitive integral polynomials by common denominators, and expanding a derivative list of a degree-$c$ polynomial in $r$ variables cost at most four additional $F_0$ steps per operation on its expanded size. For the derivative list use $(c+1)^r$ indices and factors at most $c!$. For a rational list of joint height $h$ the primitive integer representative has maximum modulus $\le e^h$ when 1 is included. These costs, the simultaneous menu and the squared maximum degree of the end polynomials fit $F_4(w)<x=F_5(w)$ in both description size and linear height multipliers. In particular the exclusions on $T$ are legitimate by the stronger test on $t$, and all chart coefficients have height $\le x(1+\epsilon_jH)<H/F_{11}(x+u)$. This verifies the asserted hypotheses of (94). We can charge all rational primes $\le$ the maximum end degree as an error $\le x$ below.

**The local comparison.** With one absolute value chosen at each rational place, let
\[
 B_{I,p}=\log|J_I(t)|_p+
             \sum_{i\in I}\log\frac{\max(1,|\xi_i|_p,|1-\xi_i|_p)}
                                          {|\xi_i|_p|1-\xi_i|_p}.
\]
This is the maximum log Jacobian for the three choices independently in the slots of $I$. Its mean over $I$, summed on $\mathcal S$, is at least $rH$. Indeed outside $\mathcal S$ every term is zero, and the orbit average enforces the product formula for the determinant and denominators and gives the usual absolute height lower bound for the numerator. At any finite $p$ give a root over $v$ of $E$ the charge
\[
              c_i=\begin{cases}1&\text{at a contact},\\
                                1-1/e_v&\text{otherwise}.
                    \end{cases}
\]
Here $e_v=e(v/p)$. For $p\in\mathcal S$ above the degree cutoff the full menu has log maximum at least
\[
                       B_{I,p}+(1-\textstyle\sum_{i\in I}c_i)\log p.      \tag{133}
\]
Indeed a contact among the selected roots suffices by the original menu. Otherwise $\xi_i,1-\xi_i$ are all units for $i\in I$. Some $b$ in (131) is a nonunit. If $|b|_p<1$, the constant term of (132) vanishes in residue. If $|b|_p>1$ use its leading term after dividing by $b^l$. There is a detail concerning the common normalization: exclude primes dividing the contents of either end polynomial in any of the common primitive relations. Their total log cost is at most $x(1+\epsilon_jH)$ by the same bounds. At all remaining primes the corresponding primitive $A$ therefore vanishes in residue. It is nonzero as a polynomial in residue, and since $p$ exceeds its degree some partial derivative $Q$ of order one less than its order of vanishing at the reduced tuple has zero value and a unit first partial there. It is nonzero at the actual tuple by item 2. Replace that slot of $d\log X_I$ by $d\log Q$. The ratio in absolute value is at least $p^{1/e_I}$, where $e_I$ is the ramification index of $\mathbb Q_p(\xi_i:i\in I)$. Only this **local** compositum occurs, since $Q$ has rational coefficients. If at most one selected completion ramifies, unramified base change preserves its index. If at least two ramify their charges already sum to at least one. Thus $1-1/e_I\le\sum_{i\in I} c_i$, proving (133).

For each $p$ the mean of the total charges in (133) is
\[
                     \frac rd\sum_{v\mid p} f_v
                                     (e_v-1+\mathbf1_{\rm contact}),
\]
since $e_v f_v$ roots induce $v$. The different exponent is at least $e_v-1$ also in wild residue characteristic. Consequently by (94) and (133), including the unenhanced menu at excluded primes,
\[
 rH+s(\mathcal S)-r(\delta_E+R_E(\xi))-2x(1+\epsilon_j H)
                     \le s(\mathcal S)+H/x.
\]
The combined errors are $<H/L$ by the displayed bounds at the start and $x=F_5(w)$. This proves (130). The integer cost at a contact and the fractional cost at a ramified noncontact are important. Replacing the latter throughout by 1 would give an extra discriminant loss.


### 1.40 A sharp upper height on the compact family

**PROVED-FULL [theorem | unchecked | class].** The coefficient in (54) can be divided by six at the cost of an absolute constant. With $t,s,u,f$ as in (53),
\[
                      h_{\rm st}(Y)\le h(t)/12+40 .                        \tag{134}
\]
This uses no conjectural height or logarithmic Jacobian estimate. The gain comes from taking two differential measurements in **shrinking** disks. It also explains why (53) works in the absence of toric degeneration.

At each place normalize absolute values as usual over $\mathbb Q$. Put $M=\max(1,|s|)$ and
\[
 \rho=\begin{cases}|s|^{1/2}& |s|\le1,\\ |s|^{-1/3}&|s|>1.\end{cases}
\]
The following estimates hold over an algebraic closure, on both disks of radius $\rho$ about the indicated quadratic roots $b_1^0,b_2^0$:
\[
 |f(x)|\le C_v M\rho^3,\quad
 C_v=\begin{cases}|24|_v^{-1}&v\text{ finite},\\2^{24}&v\text{ infinite}.\end{cases}   \tag{135}
\]
At a finite place the estimate holds in Gauss norm too.

* For $|s|\le1$ take $r^2=-2$ with $u$ nearer $4r$ than $-4r$, allowing equality. Then $|u-4r|\le |9s^2|/|8r|$ at a finite place, and $\le 9|s|^2/(4\sqrt2)$ at infinity. Use the roots of $d=x^2-2rx+1$. The identities under (54) give $f=-4d^3+3s(x^2-1)d(x)d(-x)+2(u-4r)C(x)$. At finite places $|d(x)|\le\rho$ and the other integral factors are bounded by 1. For the last term $|18/(8r)|_v\le |24|_v^{-1}$, also at 2. At infinity $|x|\le5,\ |d(x)|\le10\rho$, $|d(-x)|\le42$, $|C(x)|\le10^4$. These imply (135).
* For $|s|>1$ choose the nearer sign $3\epsilon$ to $u/s$. The error is at most $|32/s^2|/|6|$ at a finite place and $32/(3|s|^2)$ at infinity. Use the roots of $b=x^2+2\epsilon x-1$ and $f/s=3b^3-4A/s+2(u/s-3\epsilon)C$. Again $|b|\le\rho$ at finite places. At infinity $|x|\le5,\ |b|\le10\rho,\ |A|\le3\cdot10^4$. This proves the second estimate.

Write $\omega=dx/(2y)$. At a finite place choose $\alpha$ of modulus $|12|_v\rho$. In the two disks of this smaller radius choose $b_i$ with $|f(b_i)|$ the respective Gauss norm on each smaller disk and $|b_1-b_2|=|b_1^0-b_2^0|$. This follows by avoiding finitely many residues after scaling and taking a sufficiently large residue field. Indeed the smaller radius is at most the distance between the centres, whose square has modulus $|12|_v$ or $|8|_v$. If the radii equal the distance choose the residues distinct. For the second case at 2, $|12|_2\le|8|_2^{1/2}$. Test as in (41), now with $x=b_i+4\alpha T$. Gauss maximality makes $(f(b_i+4\alpha T)/f(b_i)-1)/4$ integral. For an integral invariant differential $(c_0+c_1x)\omega$ the section gives
\[
                   |c_0+c_1 b_i|\le
                         |\sqrt{f(b_i)}|/(|2|_v|\alpha|).
\]
Thus the determinant of the coefficients of an integral basis, relative to $\omega,x\omega$, has modulus at most
\[
 \frac{C_v M\rho^3}{|2|_v^2|\alpha|^2 |b_1-b_2|}
                    \le M\rho\,|2^2 12^2 24^2|_v^{-1}.
\]
The finite contribution is its **log**, since the reference top form is the inverse determinant times a Néron generator.

At infinity use the two disjoint disks of radius $\rho/4$. The square of the norm of the same differential is at least
\[
             \frac{\pi}{32\cdot 2^{24} M\rho}
                      \sum_{i=1}^2 |c_0+c_1 b_i^0|^2.
\]
Here the two sheets give the factor $1/2$ with $dx/(2y)$, and the average of a squared linear polynomial dominates its central value. The product-area norm of the top wedge on the Jacobian is the square root of the Gram determinant. The two centres are separated by more than 2. The negative log is therefore at most $\log(M\rho)+29\log2$. The finite constants together cost $\log(2^2 12^2 24^2)$ globally. Finally by the product formula
\[
             \sum_v n_v\log(M\rho)=
                        (1-1/2-1/3)h(s)=h(s)/6,\qquad
                      2h(s)\le h(t)+\log64 .
\]
Summing proves (134). One can perform the finite tests independently after local extensions of a common semistable field. The resulting inequalities refer to the original absolute units, by semistable invariance. The proof also works when $f$ is of degree five in this chart.


### 1.41 The printed Height inequality for mixtures

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | class], assuming rational (94), and §1.3 for the CM estimates.** Let $A/F$ be as in §1.18, all orders and kernels allowed, $D=[F:\mathbb Q]$, $S$ any finite set off which it has good reduction. For every $n\ge0$,
\[
 h_{\rm st}(A)\le
     \left(\frac g2+\frac1{n+1}\right)(\delta_F+s_F)
                 +\operatorname{ack}(28,g+n+D+5).                         \tag{136}
\]
In particular this covers all elliptic curves and the whole compact discriminant-six family. It is a different use of the arithmetic inequality than (112).

Let $g\ge1$, put $P=\delta_F+s_F,\ q=g+n+D+5,\ x_0=10^6 q^2$ and set
\[
        M=3^{16g^4}15^{4g^2},\qquad L=10^6(DM+q)^2.
\]
Use $k$ obtained from $F$ by the full endomorphism field and $A[15]$. Its relative degree is $\le M$. It is unramified outside $S$ and the primes over 15 by the argument for (114). Write $S'$ for the places of $k$ over $S$ and over 30. With $s_k(S')$ normalized on $k$,
\[
                    \delta_k+s_k(S')\le P+\log30+\log(M!).               \tag{137}
\]
Indeed the tame bound $e-1$ in the different **together with** the lifted support costs only $e$, and $e\,v(e)$ in the remaining bound is paid by $M!$. This accounts for every prime of $k$ once. The simple non-CM representatives in §1.18, including the maximal-order surfaces, are over $k$, and have good reduction outside $S'$ by the rational Tate module criterion. Their marked parameters are in $k$. There is no need here to adjoin an isomorphism with (53) or the elliptic model.

* For an elliptic representative use $t=j/1728$. Outside $S'$ there are no poles of $t$. Its positive orders are multiples of 3 and those of $1-t$ multiples of 2 by the two invariants of a good equation. Thus $R_k(t)\le s_k(S')+(5/6)h(t)+\log2$. Also $12h_{\rm st}(Y)\le h(t)+20$ by the modular formula and the two ranges for $q_\sigma$ in §1.2.
* For a surface take $t$ from §1.17. The marked lift is fixed by $G_k$ since the action is defined and the compatible polarization is unique. The odd orders in (51) are therefore impossible outside $S'$. At a remaining forbidden even order, the equation (53) is defined over the maximal unramified local extension, and the Newton polygons of §1.17 give nontrivial inertia action on its 2-torsion. The good surface over $k$ with this geometric polarized isomorphism class has the same action on inertia on 2-torsion. Indeed the two identifications differ by an automorphism preserving the polarization, necessarily $\pm1$. This contradicts good reduction. Thus outside $S'$ all three types of contacts are divisible by their indicated orders $2,4,6$. Hence
\[
       R_k(t)\le s_k(S')+(1/2+1/4+1/6)h(t)+\log2 .
\]
Here we used $h(t-1)\le h(t)+\log2$ and paid for a pole by its actual order divided by six. Use (134) on the geometric curve.

For a type of dimension $a=1,2$ we conclude by (130) and (137) that
\[
  (2/a-12/L)\,h_{\rm st}(Y)\le P+
                    F_{19}(L)+\log(M!)+1000.
\]
Indeed the coefficient on $h(t)$ before the height comparison is $1/(6a)-1/L$. Its reciprocal after multiplying by 12 is at most $a/2+24/L$. For CM use only the bounded-height models of §1.3. Their fields need not be included in (137). Sum with multiplicities to get an upper estimate for the resulting geometric product $X$,
\[
                h_{\rm st}(X)\le (g/2+1/(2n+2))P+F_{20}(L).
\]
A common field defining $A$ and $X$ of degree at most $F_1(L)$ suffices, by §1.3 and the construction of $k$. Use (3) with source $X$ for the geometric isogeny. For clarity the cost from half its log is bounded by
\[
                 F_2(L)\big(1+\log(F_{20}(L)+2)+\log(1+P)\big)
                         \le F_{21}(L)+P/(2n+2),
\]
using $\log(1+P)\le2\sqrt P$ and completing the square. Since $L<F_1(x_0)$, the sum of the two additive constants is $<F_{22}(x_0)<A_{28}(q)$ by §1.25 and $A_{27}(q-1)>2x_0$. This proves (136), with the zero-dimensional case immediate.

By the [five-clause comparison](astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md#L294-L313) and §1.1 this gives both upper clauses of [Height](../../statements_only/statements_only/HeightConjecture.lean#L303-L310) on this class, with all models, and with the actual intercept. The other three clauses use the general comparison and Legendre examples of that reference. For genus-two curves whose Jacobians are in the class, their squares are also in it. Thus the corrected argument in §1.34 applies to BMY (2) on that class, conditional on the same arithmetic and stable divisor inputs. This is not a claim about BMY (1) or the slope in arbitrary dimension from (114).


### 1.42 Four tests on the minimized point

**PROVED-FULL [theorem | independent_audit | class] for the sharper lattice bound, [theorem | unchecked | class] for the combined local test.** The [four-unit calculation](astra63_w20_common_theory_of_integers_unification.md#L490-L540) sharpens (125) and gives a practical stopping rule. Its normalized matrix is $S_P/h(P)$ in (124). Write it as $1+x(i+j)+yk$. The two extra terms are self-adjoint, traceless, anticommute and have squares $2,3$. For a nontorsion point $Q$ all four
\[
      v_{\pm,\pm}=(1\pm(i+j)\pm k)/2
\]
are integral self-adjoint units of norm $-1$. The four ratios $h(vQ)/h(Q)=3/2\pm x\pm3y/2$ imply
\[
 \begin{split}
    Q\text{ shortest in its order orbit}
       &\quad\Longleftrightarrow\quad 2|x|+3|y|\le1,\\
        9\lambda(P)^4&\le16\mathcal R(P)\le36\lambda(P)^4 .                \tag{138}
 \end{split}
\]
Indeed the forward direction is immediate. At the vertices $(\pm1/2,0),(0,\pm1/3)$ the matrix $2b(e_iQ,e_jQ)/h(Q)$ has integral entries and even diagonal by substitution in (124), and it is positive definite since $2x^2+3y^2\le1/2$. Hence every nonzero integral vector has half-value at least 1. Convexity proves the converse. At a shortest unit translate the same diamond follows from the four comparisons. Its determinant bound, with the determinant unchanged for units, proves (138). Both extreme ratios can be approached by integral orbit points by approximating invertible real matrices up to a scalar with rational quaternions. The positive lattice minimum is continuous there by local finiteness of candidate vectors. Strictly decreasing height moves using the four units terminate by Northcott over the point and action field.

At that $Q$, $i^*i=2+k$ gives the **actual** four height bounds
\[
        (h(Q),h(iQ),h(e_2Q),h(e_3Q))\le (1,3,2,2)\lambda(P).
\]
The last two vectors are signed members of the four-unit list. In the paired grid of §1.37 this reduces the height cost from $2048T^2$ to $1024T^2$ at $Q$, since $(1+\sqrt3+2\sqrt2)^2<32$. The triangle inequality applies also to the conjugate grid.

For a point-dependent variant let $G$ now be the normalized weight of a finite union of good primes where (126) holds for **at least one** of these four points, with the index and $J_v$ allowed to vary. If $G>0$ put
\[
          L'=\max(1,h_{\rm st}(A)^+,G,\log(2+4/G)).
\]
Some one index has weight $G'\ge G/4$. Equation (127) on that point, whose height is at most $3\lambda(P)$, gives
\[
                    \mathcal R(P)^{1/4}
                             \ge 2^{-102}G^3/(L')^2.                       \tag{139}
\]
Indeed $\mathcal R(P)^{1/4}\ge(\sqrt3/2)\lambda(P)$ and $(\sqrt3/2)/192>1/256$. This permits four concrete point comparisons on the reduced orbit. Neither a bare supersingularity count nor the unweighted determinant alone supplies $G$.


### 1.43 A second arithmetic route and its finite data

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | universal] for the reductions in §§1.43–1.51.** I now give a proposed route to the sharp coefficient in (136) in general. It uses (94) **over the rationals only**. This is a separate argument from the polynomial dependence on field degree in (112). The new point is that an arithmetic degree on exterior powers can be tested on a **nested list** of projections to tuples of rational functions. At any one time only the differentials in this list must admit simultaneous local coordinates. This avoids an effectiveness assumption about resolutions, degrees of foliations, or the constants of an arithmetic Vojta theorem. The general argument needs its own independent review even if the three-mark calculation of §1.39 is accepted.

The order of the arguments matters. Write $K=\mathbb Q(T_1,\ldots,T_r)$ for a rational function field, $r>0$, and use $\overline K$ for an algebraic closure. Use $t\in\mathbb Q^r$ for the actual parameters. The coefficient and degree tests at $t$ will come from (107) as in §1.39. We use the following four steps.

1. Form finite algebraic lists in $\overline K$, including a finite collection of subspaces of $\Omega=\Omega^1_{K/\mathbb Q}$. Some subspaces may initially be over a finite extension. No metric is chosen yet. Carry out the operations in §§1.47–1.48 at this stage. The only scalar product formulas needed will be for a finite list of explicitly bounded expressions.
2. For a nested family of rational subspaces spanned by differentials of rational functions, choose independent rational functions $f_1,\ldots,f_r$ so each member is spanned by an initial part of $df$. For a smaller member keep an independent list already obtained there, and extend it by a subset of the generating list of the next one. Complete by a subset of the $T_i$. Thus $K$ is finite over $\mathbb Q(f)$. Apply (94) to each nonempty initial tuple needed, with a menu of algebraic functions specified below. This step need only work for this **one** chain, which will be selected by purely algebraic operations before evaluation.
3. Realize the required local orders by geometric divisorial valuations adapted to $f$. At ordinary primes keep the integer scale and charge an ordinary differential in place of a logarithmic differential in one direction. Use only log differentials at excluded primes and infinity. All but finitely many valuations are trivial. On the resulting differential spaces, the algebraic operations of step 1 give a universal inequality. The upper bounds on the members of the chain now supply an upper bound on the original differential degrees.
4. A section on a geometric parameter variety supplies a lower bound on these same degrees. In this step one needs a bound on the complexity of the section as a rational expression, including its **coefficient height**. An existence proof on a resolution without such a bound would not suffice. We give this step in §1.49. In particular the resolution itself does not enter any arithmetic size bound.

Here and in what follows use the majorants (86) and the counting rules of §1.25. We describe precisely the finite data conventions used in enlarging lists. A list of size $b$ has, in addition to the bounds of §1.25, algebraic constants in a number field of degree at most $b$, and any finite extensions of the rational function field given by a separable primitive polynomial and coordinates in the power basis, with degrees and expanded sizes bounded by $b$. Several extensions can instead be given by labelled root lists. Use $h_0$ for the joint affine coefficient height. The bounds on enlargements will always cover the sizes **and** the multiplier of $1+h_0$. Exceptional tests on the rational parameters are nonzero rational polynomials, not inequalities at one archimedean embedding. An algebraic scalar expression on a selected branch specializes by the same operations, with nonzero expressions staying nonzero.

Here are elementary ways to implement the algebraic operations used below.

* A finite cover of degree $\le c$ over independent parameters specified by a constructible graph with generically finite fibres can be encoded by a single primitive coordinate. A linear form with integer coefficients in $[0,c^2]$ separates the generic points by the grid bound. Use elimination for its possible values, taking the product of the nonzero equations of positive last degree as in §1.32, and take squarefree parts. Keep precisely the factors with generic values on the graph. For several components take the particular factor needed or their product. The other coordinates are obtained by interpolation on the distinct values. For example eliminate on pairs of the primitive value and one coordinate, or evaluate the graph on the finite product of root lists of the coordinate equations. In the latter method retain a coefficient of the interpolating polynomial by specifying its value as an output of the finite graph of ordered lists and eliminating. If the list is defined over the coefficient field the output is a rational function there, detected by a linear factor of the eliminant. The same procedure works for the coefficients of a uniquely specified vector or reduced row space over a function field, by using its normalized coordinates. Exclude the leading coefficients, denominators and discriminants and apply the count tests of §1.32 to all Boolean choices. This ensures the actual labelled branch and the intended specialization, without bounding the height of the actual point by the height of a small coefficient.
* We use factors after clearing denominators. A primitive factor of a polynomial in $l$ variables of degree $c$ has projective height at most the input projective height plus $2l(c+1)\log2+\log(\#\text{monomials})$. At finite places use multiplicativity of the coefficient maximum. At infinity use multiplicativity of Mahler measure by integration on the product circles. The measure is at most the sum norm. Each coefficient is at most $2^{lc}$ times the measure, by the elementary one-variable factor bound from Jensen's formula, applied successively to coefficients in each variable. The same bound on a nonzero coefficient gives a lower bound for the measure of the complementary factor. Summing proves the assertion, also after extension of the constants. A factor normalized by a nonzero coefficient has affine height bounded by this projective height. A geometric factor has at most $c$ conjugates after normalization. Finite sets of constants, their conjugates and the products used for norms are therefore bounded by the degree and factorial costs. For a rational function in independent variables, coprime numerator and denominator can be recovered up to common scalar by factoring a polynomial linear in the output.
* One can pass to all conjugate sheets of finitely many finite extensions by listing all distinct roots of the defining polynomials and taking the finite graph of ordered tuples. The same construction applies to the conjugates of a specified subspace, using echelon coordinates as functions on that finite graph. For a component corresponding to a normal closure the actions are permutations on this graph. Quantifying over the finite choices is harmless. To pass from the generic $f$ of step 2 back to $T$ or conversely, use the graph $f=f(T)$, finite at the generic point since its Jacobian has full rank. A uniform bound for an isolated-fibre count is the product of the defining degrees with one added to each, by the successive intersection argument of §1.29. On a cover generically finite over an open one can work entirely with the primitive presentation there. Equations for charts, such as algebraic roots of polynomials over a prefix of $f$, are pulled back by the independent functions in that prefix. Taking a nonzero polynomial on that prefix gives a nonzero rational function on $T$ by dominance. All exclusions on $T$ can finally be made rational by field norm, including those coming from a chosen geometric component.
* These operations on a list of size $b$ cost $\le F_3(b)$ for a single such conversion, inclusive of the exceptional tests. Indeed the simultaneous graph for the ordered tuples adds at most the product of the factorials of the root degrees in possible choices, each made with a number of variables at most quadratic in the total lengths before replication. Eliminate first for the coordinate equations, then for the labelled values and the interpolating entries. The elimination of a Boolean formula costs $F_2$ by §1.25. Taking the products, factoring, computing each required interpolation, forming the norm or changing basis by a linear system uses at most a hundred successive $F_0$ steps between these eliminations on the current size. If working with constants defined by an isolated polynomial, the element coordinates and arithmetic of the number field are given by the same interpolation, or directly by polynomial reduction. Fewer than twenty $F_2$ steps suffice in all. For selecting algebraic **constants** satisfying a nonempty constructible formula use the one-variable projections of §1.25. Descending through the projections choose a root of a nonzero specialized polynomial, or an integer between 0 and the sum of the degrees of exclusions if there are only exclusions. The local root bound, products of degrees and the height inequalities give $\le F_3(b)$ for this selection too. No effective choice on a Hilbert scheme of unknown degree is included in this convention.

A finite extension of $K$ can be specialized at $t$ under the nonvanishing tests just stated. When a branch is fixed, a finite collection of values at a place of $\mathbb Q$ means the values for one common prolongation. To use the product formula with such lists, use the average over **all** embeddings of the finite number field of specialized values at that place. This average can equivalently be taken over the embeddings of any finite overfield. We will assign one valuation per such choice with the same averaging weights. Thus a fixed nonzero specialized scalar contributes zero in the sum of its actual log absolute values. There is no assumption that a prescribed local branch by itself satisfies a product formula.


### 1.44 Finite control of divisorial valuations

**Bucket 2 · CONDITIONAL-PREPRINT for the application.** The auxiliary argument below can be checked separately under its explicit hypotheses.

**PROVED-FULL [theorem | unchecked | universal].** This subsection supplies the local algebra. All geometric ground fields in it have characteristic zero, and geometric valuations are trivial on the constants. Divisorial valuations can have a positive real scaling. In the applications their weights before multiplying by a positive local scale will be rational and commensurable. We allow the trivial valuation as well. For a list of nonzero functions use the convention that positive order means small absolute value.

**Joint orders on finite covers.** Let $U_1,\ldots,U_l$ be independent and work over the field of rational functions in them. On any finite cover described as in §1.43 we can require the simultaneous orders of a finite list of functions at a sheet by imposing finitely many orders of nonzero polynomials in $U$. More precisely, matching the latter orders in two valued fields matches the possible joint order vectors on sheets, provided both fibres and their tests are generic. We use a version allowing errors as well.

Partition the list of sheets into classes according to which expressions vanish identically, and use the nonzero entries of each class. These are finite graph tests. For a class with $m$ nonzero entries and $b$ sheets form the monic characteristic polynomials of
\[
                  Y_1Y_2^j Y_3^{j^2}\cdots Y_m^{j^{m-1}}
                       \qquad (1\le j\le mb+1)
\]
over the sheets, including multiplicities. The coefficients are rational functions on the base by symmetry, or by the unique-output construction of §1.43. Keep their nonzero numerators and denominators. For a monic polynomial of degree $b$ with nonzero constant, orders $a_i$ of the coefficients of $Z^i$ and orders $z_i$ of the roots, the graph
\[
           \min_{0\le i\le b}(a_i+iu)=\sum_{i=1}^b\min(z_i,u)
\]
follows from the weighted Gauss norm at finite places. At an archimedean place use negative logs instead of orders. Then the two sides differ by at most $b\log2+\log(b+1)$ by Jensen's formula on a circle of radius $e^{-u}$ and the coefficient bounds. Infinite coefficient orders are omitted. The sum of the $k$ smallest root orders is the supremum of the right side minus $(b-k)u$. Thus agreement of coefficient orders to error $\gamma$ gives agreement of each ordered root list to error at most $2\gamma$ in the exact nonarchimedean comparison, with the displayed extra error included in $\gamma$ for an archimedean comparison. Given one sheet on the first side, for at least $m$ distinct $j$ the same matching sheet on the second side occurs, by the pigeonhole principle. Invert this Vandermonde matrix. Its inverse entries are bounded by $m!(mb+1)^{m^2}$ by cofactors and the nonzero integral determinant. This proves the assertion on joint vectors, with error at most $2m\,m!(mb+1)^{m^2}\gamma$. An empty vector imposes no condition. This argument needs no labelling of roots by angular components. Include the *whole tuple* as a single sheet if there are several correlated algebraic choices.

**Which roots are in the unramified field.** Suppose a finite set of distinct roots is the root set of a polynomial over a henselian discretely valued field with algebraically closed residue field. For a number field place we work over the completed maximal unramified extension. Use only root sets of size smaller than the residue characteristic, or residue characteristic zero. In the tree of clusters, split a cluster of at least two roots at the least order $a$ of a difference of its members. Children are the equivalence classes for order strictly greater than $a$. Starting from the full set, for any cluster stable under inertia take the average $\alpha$ of its members, which belongs to the base field.
* If $a$ belongs to the base value group, every child is stable. Subtract $\alpha$, divide by a base element of order $a$ and use the distinct residues of the children.
* Otherwise at most the child with order $>a$ from $\alpha$ is stable, and that child, when present, is stable. Indeed any stable child has its average in the field, at distance of order $>a$ from each member. If the distance of those members to $\alpha$ had order $a$ this would put $a$ in the value group. The converse follows from the definition.
A singleton is in the field exactly when the path to it is stable. The tests use only differences of roots and distances from averages of subsets, including any zero distances. They also compare the tests after extending to value group $(1/e)\mathbb Z$ over a group normalized to $\mathbb Z$. For instance any element of a number field completion of index $e$ prime to the residue characteristic is fixed after this extension of the maximal unramified base: a uniformizer can be scaled to have $e$th power the base uniformizer by Hensel lifting a root of the unit, and the degree over the unramified base is $e$. At geometric valuations we can always make the corresponding extension by a root of a uniformizer.

**The triangular construction.** Start with finitely many nonzero polynomials in $U$. They are evaluated either at actual algebraic numbers with all generic tests nonzero, or under an existing geometric valuation. We construct a new valuation matching all their orders, allowing controlled errors only in the comparison at excluded arithmetic places. Write $U'=(U_1,\ldots,U_{l-1})$. Add the polynomial $U_l$, take the distinct roots in $U_l$ of the list over the algebraic closure of the lower field, and use the leading coefficients and multiplicities. Include in the lower tests:
* the nonzero leading coefficients and all tests for preserved degrees and distinct roots,
* joint orders on the ordered root lists of every root difference and difference from every subset average, by the preceding construction.

The last-coordinate centres available at the end are 0, roots and all subset averages. Include the exclusions for their differences from $U_l$. No such difference vanishes generically since $U_l$ is independent of $U'$. Descend recursively to the first variable. Upon ascending, choose a matching lower sheet and then the order of a final scale
\[
                  s_l=U_l-\alpha_l(U'),                                   \tag{140}
\]
as follows.

At a nonarchimedean place with integer scale where the input $U$ belongs to the base field of value group $\mathbb Z$, take all nearest roots to $U_l$ in the combined list. They are a stable cluster, possibly a singleton or the whole set. To see the assertion, for maximum closeness $a$ these are exactly the roots within order $\ge a$ of any one of the nearest roots. Take their average $\alpha_l$. Then $v(s_l)$ is an integer and $v(s_l)\ge a$. This applies in particular to the rational arithmetic values and to a normalized geometric valuation on a field containing all the $U$. For the other comparisons take any nearest root as $\alpha_l$. Set the scale order equal to the input order, rounding with error $\le1$ to a rational number when needed at an excluded place. Give $s_l$ the **Gauss** valuation of that weight over the valued algebraic lower field. This means that the value of a polynomial in $s_l$ is the minimum of the term values. For any root $\beta$ the resulting order of $U_l-\beta$ equals
\[
                       \min(v(s_l),v(\alpha_l-\beta)).
\]
In the integer-scale comparison this equals the original order: a strict rise from that minimum in the input would exceed the maximal closeness $a$. In the version with a single nearest root the same proof works at all finite places. At infinity, using a nearest root, the original distance to $\beta$ is between half and twice the maximum of the distance to the nearest root and the distance between the two roots, by the triangle inequality and minimality. Thus this step introduces at most an additional $\log2$ per factor. Adding the leading coefficient and all factors gives the required comparison for every polynomial. The choices of centres may be algebraic over lower variables. They give algebraic functions in (94), with
\[
       \frac{\bigwedge_{i\le j}d\log s_i}{\bigwedge_{i\le j}dU_i}
                                =\prod_{i\le j}s_i^{-1}
                     \qquad(1\le j\le l).                                \tag{141}
\]
In particular in the arithmetic comparison the chart **on the actual branch**, with the centres used on the input side, gives this value, independently of the sheets used in building the new valuation.

The Gauss choices give a monomial valuation on the independent $s_i$. The ambient field after the choices is algebraic over their field. All weights zero give the trivial valuation. Otherwise take a unimodular change of monomials sending their rationally proportional integer orders to $(m,0,\ldots,0)$ after a common scaling. The last $l-1$ monomials have algebraically independent residues. The valuation is divisorial on every finite intermediate field of transcendence degree $l$, by the equality case in the elementary valuation dimension bound. Explicitly take $l-1$ elements with independent residues and one with positive value. The field is finite over the field they generate. Normalization of the divisor of the last parameter in that finite extension gives the asserted divisorial model. Differentials $d\log s_i$ give a basis of the logarithmic differential lattice after scalar extension: in the monomial coordinates use the parameter and the independent residues. Under any further finite extension in characteristic zero the residue extension is separable and multiplication of the log parameter by the ramification index on residues is a unit. The same statement holds for **every prefix** in its own field and after mapping to the total space. This follows either from the same monomial argument or by retaining the corresponding subset of the full log basis.

For finite sheet data over $U$, first require the polynomial orders for their joint vectors as above. Include, for each desired primitive algebraic element, the root cloud of its equation over $U$ and all the differences and subset averages for the test of unramifiedness. After building the Gauss valuation on the base choose the matching sheet. Equivalently extend the valuation to the original abstract field by an embedding realizing that sheet. One may work throughout over an algebraic closure of the constant field, choosing the **geometric component** and its labellings before the construction. At an ordinary arithmetic place use the maximal unramified local constants for this component, excluding primes ramifying in the finite field of constants. If the geometric base value group is a nonzero subgroup $m\mathbb Z$, first enlarge it to $\mathbb Z$ by a ramified extension with algebraically closed residue field. If a chosen generator on the original sheet belongs to an input field of index $e$, the cluster tests show that its new value field lies in the extension with group $(1/e)\mathbb Z$. In particular this holds for every element in the field generated by that generator over the base. For several specified subfields it suffices to include generators for each, with their individual $e$. We use this for the original $T$, which are rational at the actual point, and for records on different conjugate sheets. It is essential not to substitute the ramification of a common splitting field for these separate indices. If the new valuation is trivial there is no order loss.

Here are two quantitative qualifications.
1. When the input is an arithmetic point use actual orders at ordinary primes, with weight $\log p$. Use negative natural logs at infinity and at excluded primes. At these latter places the constant-field inputs to the comparison with a geometrically trivial valuation can introduce errors bounded at each place by the sum of the absolute log norms of all nonzero constants used plus the archimedean and rounding allowances. The sum of the errors **after averaging** over the chosen embeddings is bounded using $\sum n_v|\log|c|_v|=2h(c)$ and the number of excluded primes. At ordinary primes we require only that the finitely many such constants be units, the constant field be unramified and the residue characteristic exceed the root counts and the specified small degree bounds. Their exceptions have log weight bounded in terms of list size and linearly in $1+h_0$. For ramification, take a primitive element formed by a separating integer linear form on constant tuples, clear its denominators, and use the discriminant of its monic integral polynomial. Bound the clearing cost by the product of the denominators of the rational coefficients of its monic equation, and the discriminant by the determinant rules. To charge all rational primes under a nonunit of a degree-$b$ number use $2b h(c)$.
2. Starting with a list of size $b$, a bound $F_5(b)$ covers all projections, chart sizes, exceptional polynomials, arithmetic error multipliers and constant-field exclusions in this subsection. At one variable the lists of subset averages have length at most $2^c$ at root count $c$. One can use a graph of all ordered roots of the product, with multiplicity tests after squarefree division, and order-vector projections of degree at most $(mc!+2)^{m+1}$ for vector length $m$. Coefficient tests for all projections and all zero patterns are made by §1.43. Include sums and products in clearing denominators, Vandermonde bounds, and at most the product of the current degrees for propagation of errors. Each step costs at most ten $F_3$ applications. There are at most $b$ variables. All auxiliary lists and degrees are thus bounded using (86). The comparison is independent of the size of the **orders** of the input functions.

We will also use the following consequence over an algebraically closed constant field. For a fixed list of polynomials with variable constant coefficients, the possible profiles of the orders under geometric valuations, with the Gauss construction just described, are determined by finitely many **polynomial zero tests on the coefficients**. This statement includes the possible choices of centres and integer scale orders, the joint orders of specified functions on a sheet, and membership in a valued extension of group $\mathbb Z$ for a designated generator when the base weights are integers. To verify it, branch in the reduction on vanishing coefficients, degree sequences, zero expressions, root identifications and all Boolean choices in §1.43. These are tests over the lower rational function field, hence tests on its polynomial coefficients. At the last step all nonzero constants have order zero. Reconstruct the lists upwards for any given choices of scale weights. In a Gauss extension every new polynomial order is a leading coefficient order plus the sum of the stated minima. The multiset of joint vectors on a sheet is determined by the projection argument above, now with zero error, and the cluster test for a generator uses these orders alone. Conversely every such choice can be realized by successive Gauss extensions and the designated sheet. The same data control both existence and universal tests over **all** these profiles. There is no need to bound or enumerate the possible integer weights. For this statement the centres may be chosen from **all** the indicated subset averages, with arbitrary integer weights. The nearest-centre rule is needed to realize an input profile, not to impose restrictions on this larger set. These coefficient tests have the preceding bounds with an extra $F_3$ step if the coefficients are free parameters. One may equivalently keep all valid root lists by testing their multiplicities, so that a permutation of root names cannot affect the assertions.


### 1.45 Differential degrees and chains

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | universal] using rational (94).** Fix the finite lists in step 1 of §1.43. We can enlarge them by any finite collections of scalars needed for a change of basis in an exterior power, a determinant identity, or a polynomial evaluation, **before** applying §1.44. For this subsection suppose the lists, the parameter maps and the subspaces for one chain have size $\le b$. Include presentations over $f$ by §1.43. Put $B_*=F_7(b)$ for the bounds in this subsection and $\mathcal E=B_*(1+h_0)$. We suppose the nonvanishing tests hold on the actual branch. Further hypotheses are specified at (144).

Use the valuations of §1.44 with $U=f$. At ordinary places the valuations are in order units with weight $\log p$. At excluded places, including infinity, they are in natural log units with weight 1. In each case use the averages over the embeddings specified in §1.43. Write $\sum_\nu$ for this weighted sum. For a nonzero scalar $a$ retained on the lists,
\[
  \left|\sum_\nu \nu(a)\right|\le\mathcal E.                               \tag{142}
\]
More precisely the sum of the absolute errors comparing to the actual local orders is at most $\mathcal E$. Ordinary orders are exact. Positive parts, negative parts and minima in a retained list can be compared as well since these operations are 1-Lipschitz in the maximum norm. The same bound can include the total discrepancies of the whole list. In applying this convention use $F_7$ to cover all finite basis and coefficient costs of the subsection, each $<F_6(b)$ before addition. Indeed §1.44 uses $F_5$ after at most ten $F_3$ conversions of §1.43, and at most the product of the list lengths for matrix and coordinate counts. Any further prescribed finite list can instead be included in the starting $b$. At almost every ordinary place all the required scales are units and the valuation is trivial.

For a nontrivial valuation at an ordinary place take a local extension of the geometric discrete valuation on $\overline{\mathbb Q}(T)$ with uniformizer of value 1. This exists since its value group is a subgroup of $\mathbb Z$ by the root tests for $T$. To be explicit, if the group is $m\mathbb Z$ take an $m$th root of a uniformizer. This choice of **unit 1**, not $m$, is important. Use its ordinary cotangent lattice over the constants, with scalars extended to the chosen algebraic closure. At excluded valuations use the logarithmic cotangent lattice. For the ordinary lattice take differentials of a uniformizer and of lifts of a separating residue transcendence basis. For the logarithmic lattice replace the first differential by its logarithmic differential. These descriptions agree with the smooth local model in characteristic zero and are unchanged by unramified extension. A trivial valuation gives order zero for every nonzero vector. Use the resulting orders on tensors, subspaces and quotients, with the intersection and image lattices. The extension to algebraic vector coordinates means scalar extension of the chosen lattice, **not** taking a fresh lattice on a further ramified cover.

On an exterior power the ordinary order is between the logarithmic order minus 1 and the logarithmic order. Only one wedge factor can use the log parameter. In particular for a nonzero rational function $u$ one has $\operatorname{ord}(du)\ge -2\max(0,-\nu(u))$ at an ordinary place since $u$ has integral order, and $\ge-\max(0,-\nu(u))$ at an excluded place. In the first assertion the generating differentials are those of regular elements, so a unit incurs no loss. For a tuple of rational parameters with $\sum h(t_i)\le C H$ this gives, for the original coordinates,
\[
              \sum_\nu \min(0,\operatorname{ord}_\nu(dT_i))
                                  \ge -2h(t_i)-2\mathcal E .              \tag{143}
\]

For a subspace $W$ write $d(W)$ for the sum of the orders of the wedge of a specified basis, with $d(0)=0$. All algebraic choices of bases below can be made by echelon reduction. A change to any other specified basis costs at most $\mathcal E$ by (142) with the transition determinant. Use the same convention for the degree of a vector or tensor. Determinant degrees add along an exact sequence, with this error for using preset basis determinants. For sums and intersections
\[
           d(U)+d(V)\ \le\ d(U+V)+d(U\cap V)+4\mathcal E .
\]
Indeed locally divide by a common intersection basis and use that taking the wedge cannot decrease the sum of the orders. The determinant of a dual space has the opposite degree. These assertions apply to algebraic subspaces as well, with the same specified extension of scalars.

**Upper estimate on a nested list.** Complete the list by $\Omega$ itself. Assume the actual prefixes $f_{\le j}(t)$ and the menus (141) satisfy the height, size, independence and numerical hypotheses of (94), with parameters $x,u,H$ common to them and $K=\mathbb Q$ there. We may take $x\ge B_* (1+C)$ for these applications. Then for the subspace $W_j$ spanned by a required prefix of length $j$,
\[
                       d(W_j)\le H/x+5\mathcal E .                         \tag{144}
\]
For the proof fix one selection of embeddings, one at every place. Include in $\mathcal S_j$ all excluded places, and exactly those remaining primes at which at least one of the first $j$ scales has nonzero order. This contains the primes of nonintegrality of the prefix. Indeed when all its scales have order zero, the Gauss valuation on the prefix is trivial and the orders of $U_i$ agree. Include their orders at that stage of the triangular construction, by including the coordinate polynomials. The sum $s(\mathcal S_j)$ is bounded by $xH$ under the stated size allowances. For example use the algebraic root bound on the nonzero scale values, then $2b' h(s)$ to count rational primes for a scale of absolute degree $b'$. The sum of these heights times their degree factors is at most $F_6(b)(1+h_0+\sum h(t_i))$ by §§1.43–1.44, including all possible actual choices. We will have $1+h_0\le H$.

At a nontrivial Gauss valuation on this prefix the order of $\bigwedge_{i\le j}df_i$ is the sum of the first $j$ scale orders, with 1 **subtracted** at ordinary places. In fact the log wedge in (141) has log order zero. At least one member of that logarithmic basis has nonzero parameter residue, its own nonzero order in uniformizer units. Together with independence in log reduction this means the wedge has a unit term involving the log parameter. In ordinary coordinates this term has order $-1$. In the trivial-prefix case the log wedge uses only independent residue directions, and the order of the original differential wedge is zero. For instance the latter statement follows by the algebraic independence of the prefix in the residue field and characteristic zero. The same reasoning works after passing back from the monomial field to the chosen valuation over $K$ by scalar extension of the log lattice.

Thus the log of a Jacobian in (141) evaluated on the actual chart is at least the order being estimated, **plus one ordinary prime** at every included ordinary place, up to the summed comparison error at the excluded places. There is no correction for the other places, where the order is zero. We use (94) separately for each such selection and set. Subtract the ordinary-prime sum, charge the excluded finite weight and average over embeddings. This gives (144), including the change to the specified basis. There is no multiplication by the number of selections.

For **any** of the preset subspaces $W$, choose some of the $dT_i$ giving a basis of $\Omega/W$. The lower bound (143) for their images and (144) for the full space give
\[
                   d(W)\le H/x+2CH+(2r+8)\mathcal E .                    \tag{145}
\]
This estimate does not depend on the degree of a map defining $W$ apart from the additive error. It is useful for subspaces with small residual weight.

**A second use of the same valuation.** Let $V$ be a subfield of $\overline K$ over the algebraically closed constants of transcendence degree $c>0$ with prescribed generators. Put $W=\langle dV\rangle$. Its dimension is $c$. If the restriction of the chosen valuation is nontrivial, it is divisorial up to scaling: the extension of residue fields has transcendence degree at most $r-c$ since both value groups have rational rank one, while the full residue degree is $r-1$. Its log differential lattice embeds with full residual rank in the ambient log lattice. Use a parameter of the subfield and its independent residue parameters, completing the latter in the residue extension. Write $h_\nu>0$ for the positive generator of its value group in our units. For a top form $q$ in $V$ the ordinary order of $q$ in that subfield is its log order minus $h_\nu$. Consequently:
* an estimate below for the **log** order there transfers to the ambient order with loss at most 1 at ordinary places, and no loss at excluded places,
* an estimate below for its **ordinary** order there transfers with loss at most $1-1/e$ at ordinary places if its defining generators are realized over a field of local index $e$ as in §1.44. Indeed $h_\nu\ge1/e$.

For a trivial restriction the image has independent residue differentials, so the order is zero. These are estimates for exterior powers of one copy of the differential space. For its $k$th tensor power multiply the losses by $k$. This observation allows a genuine pluricanonical section to be used without losing its exponent in the prime count.


### 1.46 A tensor inequality with finite flags

**Bucket 2 · CONDITIONAL-PREPRINT for the application.** The auxiliary argument below can be checked separately under its explicit hypotheses.

**PROVED-FULL [theorem | unchecked | universal].** We need the following form of a tensor slope inequality. The spaces, tensors, flags and scalar identities are over the rational function field $K$. At each valuation use the ordinary or log lattices of §1.45, with their tensor, subspace, quotient and dual lattices. The same argument works with any such system of discrete lattices satisfying (142) for the required finite set. In particular the flags below are chosen **before** the valuations, without asking for an effective Harder–Narasimhan filtration.

Let $z\ne0$ be a tensor in $\bigotimes_j V_j^{\otimes l_j}$, $l_j>0$, $L=\sum l_j$. Use a single factor group for all occurrences of the same $V_j$. There is a flag of nonzero subspaces $V_{ji}\subseteq V_j$ and rational numbers $a_{ji}\ge0$ with $\sum_i a_{ji}=l_j$ for each $j$, such that
\[
                  \sum_\nu\operatorname{ord}_\nu z
                  \le \sum_{ji} a_{ji}\frac{d(V_{ji})}{\dim V_{ji}}
                                      +(2L+2)\mathcal E .                  \tag{146}
\]
Here the error convention includes the finitely many determinant identities, as well as one scalar evaluation. In particular one may prescribe an accuracy for their **total** by including them in the list. Neither the degrees of finite extensions used to realize a basis nor any metric norms of these bases are used on the right.

**Choosing flags.** In any bases over $\overline K$ take the finite set of multidegrees of nonzero tensor entries. A multidegree lists the number of occurrences of each basis index of each factor. Take the point $b$ of their convex hull nearest zero for the Euclidean norm. It has nonnegative rational entries with sums $l_j$ in the separate groups. Rationality follows by orthogonal projection onto the affine span of the smallest face containing it. Choose bases maximizing $\|b\|$. There are only finitely many possible supports. Index the axes within each factor with nonincreasing weights $b_i$. For these weighted flags every occurring multidegree $m$ satisfies
\[
                          b\cdot m\ge\|b\|^2 ,
\]
with equality for at least one. The least occurring weight is intrinsic to the filtration by spans of the higher-weight basis vectors. It is the largest filtration index containing $z$ for the tensor filtration, so is unchanged by any adapted change of bases. Conversely for any system of real weights $c$ the least weight divided by $\|c\|$ is at most the maximum $\|b\|$ by the convex hull inequality.

The weighted flags are unique. Two flags can be simultaneously split, by taking bases adapted to their intersections and successive quotients in each factor. In such bases, if the two weight vectors differed, their average would still give least weight at least $\|b\|^2$ and would have strictly smaller norm, contradicting maximality. They therefore descend to $K$ by uniqueness. Use a $K$-basis adapted to them. Let $z_0$ be the nonzero component of weight $\|b\|^2$ in the associated graded. It is intrinsic, and its order in the graded lattices is at least that of $z$. Indeed locally take an integral basis splitting the saturated flags, which exists by elementary divisors. In that basis the operation is simply discarding higher components.

**A polynomial nonzero on $z_0$.** Consider the product of general linear groups on the graded blocks. Use the subgroup $H$ cut out by
\[
                   \chi(g)=\prod_{\text{blocks }i}\det(g_i)^{B b_i}=1 ,
\]
where $b_i$ is constant on each block and $B$ clears the denominators. The orbit of $z_0$ under $H$ does not have zero in its closure. Here is a proof including the criterion used. If zero were in the closure, take a curve through zero with generic point in the orbit, by intersecting the closure with general hypersurfaces through zero on a component with dense orbit piece. Lift its generic point to a group element after a finite extension, using an algebraic closed point of the nonempty fibre, and take a DVR on the normalization over zero. In the block matrices factor this element as an invertible integral matrix, a diagonal of powers of a uniformizer with exponents $c$, and a second invertible integral matrix. One has $b\cdot c=0$. Reducing the right matrix on $z_0$ yields a tensor supported only on strictly positive $c$-weights, because the transformed tensor specializes to zero. Use this fixed reduction as a change within the blocks for $z$, which does not change the $b$-filtration. If an extension field was used, the same support conditions have a solution over the algebraic closure of $K$. Now $b+\epsilon c$ raises the least weight by at least $\epsilon$ for sufficiently small positive $\epsilon$, as the higher-weight terms have a positive gap. Its norm changes by only $O(\epsilon^2)$. This contradicts the maximum. This is the needed semistability argument, with no field-dependent separation constant.

There is thus a homogeneous $H$-invariant polynomial $P$ of some degree $l>0$, with **rational constant** coefficients, such that $P(z_0)\ne0$. For completeness, take a polynomial separating zero from the orbit closure, zero on the latter and 1 at the former. One can bound its degree by the sum of the degrees of the orbit components, using the projection separation argument of §1.29. These degrees are bounded by the product of one plus the degrees in the affine group graph with auxiliary inverse determinants: apply successive Bézout and linear projection (intersect the image by general linear spaces and cut positive-dimensional fibres by further general linear spaces). Embed the finitely generated data into $\mathbb C$. Average the polynomial over the compact unitary subgroup of $\ker\chi$. This preserves the two values and does not increase the degree. The compact subgroup is Zariski dense, as the special unitary factors are dense in the special linear groups and on the determinant torus unit-circle coordinates are dense including all components of the character kernel. Some positive-degree homogeneous part is nonzero at $z_0$. The invariant space is defined over $\mathbb Q$. In fact invariance on invertible matrices is the polynomial divisibility of $P(gZ)-P(Z)$ by $\chi(g)-1$. This polynomial is squarefree, by differentiating on the invertible locus, and no component is lost there since determinants are relatively prime to $\chi-1$. This test is a rational linear system, by division or by introducing the coefficients of the quotient. Consequently some rational basis element works. The embedding into $\mathbb C$ was needed only for the existence argument.

On tensors of the indicated grade the invariant satisfies
\[
                  P(g z_0)=\prod_i\det(g_i)^{l b_i}\,P(z_0).
\]
Indeed the central one-parameter subgroup of weights $B b_i$ acts on the tensor by the scalar of weight $B\|b\|^2$. Its character $\chi$ has weight $B^2\|b\|^2$. Together with the kernel it covers the group over an algebraic closure, giving the equality, or its equality of orders after extracting a root. The powers in the character are automatically integral for a nonzero invariant by restriction to diagonal matrices.

**Taking orders.** Use for $g_i$ the matrix writing the chosen basis of a graded block in a local lattice basis. Because the nonzero rational constant coefficients of $P$ have geometric order zero, the preceding formula gives
\[
       l\operatorname{ord}_\nu(z)
          \le\operatorname{ord}_\nu(P(z_0))
                        +l\sum_i b_i\nu(\det g_i).
\]
The first term on the right is the scalar evaluated in the **fixed** adapted basis. Sum and use (142). For each $j$ write the ordered weights, repeated by dimension, as $b_{j1},\ldots,b_{jn_j}$ and put $b_{j,n_j+1}=0$. Telescoping the graded determinants gives (146) with
\[
            a_{ji}=i(b_{ji}-b_{j,i+1})
\]
at each strict drop, including the final positive weight. The flag space there is the top $i$-space. The upper bound on the errors follows by changing basis once in its determinant and once in that of the graded decomposition, or by using compatible bases throughout. This construction applies to an exterior or symmetric tensor included in the indicated tensor product. Alternation and symmetrization with rational coefficients preserve the local integrality used here in geometric characteristic zero.

**Size.** With input, tensor length and expanded entries bounded by $b_0\ge10^6$ (enlarge for the expansion first), the flags, weights and all prescribed scalar tests fit $F_4(b_0)$. Indeed the entries of the multidegrees are at most $b_0$. Orthogonal projection uses a linearly independent subset of at most $1+\sum\dim V_j$ vectors in the face, so the rational weights and a common denominator have numerators and denominators bounded by $(2b_0+2)^{(2b_0+2)^4}$. Test each support by existential change-of-basis equations. For the maximizing support the normalized echelon coordinates of the flags are unique up to ordering equal weights, which does not change the flags. They are rational functions obtained by §1.43. For the invariant, the degree bound from the orbit graph uses the product of at most the expanded number of equations with degrees $\le2+L+B\sum b_{ji}$. The number of polynomial coefficients of that degree is bounded by the corresponding monomial count. Solve the invariant system by minors, retain a nonzero evaluation and clear all basis determinants. These operations use fewer than twenty $F_3$ steps after expansion, so the asserted bound follows. This gives finite prescriptions independent of which valuations will be used.


### 1.47 The finite derivative test

**Bucket 2 · CONDITIONAL-PREPRINT for the application.** The auxiliary argument below can be checked separately under its explicit hypotheses.

**PROVED-FULL [theorem | unchecked | universal].** Suppose $\sum_i h(t_i)\le CH$ with $C\ge1$, and take a rational $0<\theta<1$ with
\[
               \mathcal E\le\theta H/(10^4(r+1)^3).
\]
For each rational subspace $W\subset\Omega$ of dimension $0<h<r$, one of the following alternatives is available by finite algebraic calculations, independent of the valuation choices.
* There are $h$ rational functions with differentials forming a basis of $W$.
* There is a finite probability distribution on **proper** subspaces of $W$ and strict superspaces of $W$ (either collection can be empty if the conditions permit), with probability at least $1/(2r+1)$ on strict superspaces, for which
\[
                      d(W)\le\mathbb E\,d(W')+\theta H .                  \tag{147}
\]
Zero and $\Omega$ are allowed and have the first alternative. We only require a test giving one of these conclusions. A subspace admitting a very complicated set of first integrals need not be recognized by the first alternative.

Let $\mathcal F=\operatorname{ann}W\subset\operatorname{Der}_{\mathbb Q} K$, $s=\dim\mathcal F=r-h$, so $\mathcal F^\vee=\Omega/W$. The Lie bracket modulo $\mathcal F$ is a tensor in
\[
                           W^\vee\otimes(\mathcal F^\vee)^{\otimes2}.
\]
Its local orders are nonnegative. Indeed the ordinary vector fields dual to the ordinary lattice preserve the local ring, and the logarithmic ones also preserve the divisor ideal. Both are closed under Lie brackets. Use an integral basis of the saturated annihilator inside this lattice. Bracketing and reducing modulo the annihilator gives integral coefficients and is bilinear on this quotient calculation by the Leibniz rule. For the lattice with uniformizer of value 1 use the finite separable extension first, where the annihilator and bracket tensor are base changes by uniqueness of extension of derivations. All such calculations occur at geometric divisors in characteristic zero.

If the tensor is nonzero, apply (146). A subspace of $W^\vee$ of rank $k$ has degree $d(W^-)-d(W)$ to within the basis costs, where $W^-$ is its annihilator in $W$. A subspace of $\mathcal F^\vee$ of rank $l$ has degree $d(W^+)-d(W)$ to within those costs, for a strict superspace $W^+$ lifting it. Thus, with weights $a_k,b_l$ summing to 1 and 2 respectively,
\[
     0\le\sum_k\frac{a_k}{k}(d(W^-_k)-d(W))
          +\sum_l\frac{b_l}{l}(d(W^+_l)-d(W))+30\mathcal E .
\]
Divide by the sum of the coefficients. It is at least $1/r$, the weight from above is at least $2/r$ before division and that from below is at most 1. This gives (147).

Suppose instead that the annihilator is involutive. Use the integer and monomial lists
\[
 N=\left\lceil(10^5 r^2(C+1)/\theta)^{2r}\right\rceil,\qquad
  0\le j_i\le N\ \text{on any }s+1\text{ distinct }T_i,\quad
                              M=(N+1)^{s+1}.                              \tag{148}
\]
For each choice of variables let $g$ be the row of the $M$ monomials. Choose a basis of $\mathcal F$ over $K$. Form the row spaces spanned by applying to $g$ all words of length $\le j$ in these derivations, including the empty word. If no rank increases at a step the space is stable under the derivations by the product rule. Thus the final rank is known by step $M$. If it is $<M$, its reduced echelon basis has entries killed by every member of $\mathcal F$: differentiation carries each row into the row space and gives zeros in all pivot columns. Hence the kernel has a nonzero relation with coefficients in the common constant field, obtainable by minors. Its pairing with the original row gives a nonzero polynomial equation on this subset of variables over that field.

If this happens for every subset, let $K'$ be generated over $\mathbb Q$ by the finitely many relation coefficients. The transcendence degree of $K$ over $K'$ is at most $s$ since any $s+1$ of the given generators are dependent. Thus $\operatorname{trdeg}_{\mathbb Q}K'\ge h$. These coefficients are rational functions killed by $\mathcal F$ and so their differentials lie in $W$. Select $h$ independent ones by characteristic zero. This gives the first alternative with bounded expressions.

Otherwise choose a list for which the rank reaches $M$. Write $m_j$ for the increase in rank at order $j$, starting with $m_0=1$. Put $\mathcal L=\sum j m_j$. There is a nonzero tensor
\[
        z\in\bigotimes_{j=0}^M\bigwedge^{m_j}
                                \operatorname{Sym}^j(\mathcal F^\vee).
\]
Here is the construction and its normalization. Filter the column space $K^M$ by the kernels of the rows through order $j-1$. From this kernel take the map at order $j$ sending a vector of coefficients to the corresponding combination of the derivatives of $g$, differentiating **only $g$**. On that kernel it is multilinear in the derivations by the product rule and symmetric by involutivity, since interchanging two adjacent differentiations adds terms of lower order. Its kernel is the next space. Take determinants of these injections on the successive quotients and use the determinant identification of their product with $\det K^M$, using the original standard volume element. This is $z$. It is independent of the derivative basis. In particular
\[
 m_j\le\binom{j+s-1}{s-1},\qquad
                 \mathcal L\ge M(N+1)^{1+1/s}/8 .
\]
Indeed at orders below $J=\lfloor(N+1)^{1+1/s}/2\rfloor$ there are at most $J^s\le M/2$ possible multi-indices.

At a geometric valuation take a common multiplier for the $g_i$ to make the whole list integral. It can have order at most $N\sum_i\max(0,-\nu(T_i))$, using the product of the $T_i^{-N}$ for the entries of negative order. With integral input the tensor is integral: take saturated kernel lattices inside the standard column lattice and integral vector fields in $\mathcal F$. All derivatives of integral functions remain integral, and the product of bases of the saturated filtration has unit determinant. The tensor is multiplied by the $M$th power of the common multiplier, since differentiating it gives only lower rows. Therefore
\[
                \sum_\nu\operatorname{ord}_\nu z
                            \ge -MN(CH+r\mathcal E).
\]
No estimates on poles of the chosen rational derivative basis have been used. Taking high derivatives in a fixed nonintegral basis and charging it at every step could give a different, insufficient bound.

Apply (146) on $\mathcal F^\vee$ with tensor length $\mathcal L$, dividing by $\mathcal L$ after the inclusion by symmetrization and alternation. We obtain a probability distribution $p_l$ on subspaces of $\mathcal F^\vee$ of dimensions $l>0$ such that
\[
       \sum_l\frac{p_l}{l}(d(W_l^+)-d(W))
                   \ge -8(C+1)H(N+1)^{-1/s}-10\mathcal E .
\]
Since $\sum p_l/l\ge1/r$, (148) gives (147) with only strict superspaces. This proves the test.

For the size bound, if the starting space, $r,C,\theta^{-1}$ have size at most $b$ (use numerical upper bounds for the last two), $N,M,r^{M+1}$ and the expanded word lists fit four $F_0$ steps. Each differentiation on a current list, with its successors and denominators, takes at most $F_0^{\circ 40}$ by the ordinary sum, product and quotient rules. Iterate by word length to $M$ and form minors of the resulting matrices, including the filtration quotients. Expand the tensor as a sum using permutations, with at most $M^2$ factors before the flags construction. Even the explicit sum with all tensor entries fits $F_3(b)$ by the loop rule. The tensor inequality, its invariant and all of the new basis expressions then fit $F_5(b)$ by §1.46. The same bound applies to the bracket branch. The number $N$ does not depend on the degrees of any subsequent first integrals.


### 1.48 From conjugate subspaces to one nested list

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | universal] using (94) over $\mathbb Q$.** Start with a distribution on finitely many subspaces of $\overline K\otimes_K\Omega$, invariant under $\operatorname{Gal}(\overline K/K)$, with rational weights. Fix also any starting scalar, field and record lists for the local comparisons. Use $b\ge10^6$ bounding their sizes and $r,C,1/\epsilon$, where $0<\epsilon<1$ is rational and $\sum h(t_i)\le CH$. We claim there is a finite list of operations and one choice of local orders as above such that
\[
                              \mathbb E\,d(W)\le\epsilon H .               \tag{149}
\]
Importantly, the same orders retain the product comparisons and individual ramification tests from the initial lists.

For use with the adjacent tests take $x=F_9(b)$ and $u\ge x$. It is enough that all nonzero polynomials in $T$ of degree $\le F_{14}(b)$ and rational affine coefficient height $\le F_{14}(b)(1+h_0+H/u)$ be nonzero at $t$, and that
\[
        H\ge 2^{1000}F_{11}(x+u),\qquad
              x(1+h_0)\le H/F_{11}(x+u).                                 \tag{150}
\]
As in (109) the starting coefficient height bound $h_0$ is allowed to include a very small multiple of $H$. The actual coordinates in outputs such as scalar tests are variables, not starting coefficients.

**Redistribution.** Put
\[
    R_0=8(r+1),\quad P_0=R_0^r,\quad
    \rho=\frac{\epsilon}{10^3(r+1)(C+r+1)},\qquad
                                      \theta=\frac{\epsilon}{10^4P_0}.
\]
Keep on each subspace its preset basis. A terminal subspace is rational with an exhibited basis of differentials of rational functions, as in §1.47. We may use any such exhibition, including the empty or full one. At each step compute the alternatives on the rational spaces not yet classified. Denote the total nonterminal probability by $\alpha$. Denote by $\beta$ the probability that two independent draws are both terminal and incomparable under inclusion. If $\alpha+\beta\le\rho^2$, stop. Otherwise make the following replacements.

* For an orbit of nonrational spaces choose one member and a distinct conjugate, which exists since the subspace is not defined over $K$ (use echelon coordinates). Replace the uniform orbit by the equally weighted average of the orbits of the sum and the intersection. Equivalently make the two-space replacement on all simultaneous conjugates. The inequality before (144) shows that the old mean degree is at most the new one plus $2\mathcal E$ per unit of mass. We did **not** assume any invariance of the local degree on an orbit.
* For a rational nonterminal space apply the probability replacement in (147). Retain the scalar identities for that operation.
* For the terminal part use two independent draws from the original distribution. For an incomparable terminal pair replace the two by their sum and intersection, with equal probability. On the other pairs keep the first draw when terminal, and use the previous rules if the first draw is nonterminal. Equivalently one reserves the incomparable terminal pairs first and acts on all remaining first draws as indicated. This gives a probability distribution, since the first and second marginals on the reserved pairs agree. The same two-space inequality applies.

In each case the mean potential $R_0^{\dim W}$ increases by at least 1 per unit of replaced mass. For incomparable spaces the sum has dimension strictly larger than the greater dimension. For (147) the probability of a strict superspace is at least $1/(2r+1)$. These facts give the claimed increase even discarding all the other terms of the new potential. Thus the number of rounds is at most $1+P_0/\rho^2$ and the sum of the replaced masses is at most $P_0$. The loss on the degree inequality will be at most $P_0(\theta H+4\mathcal E)$ in total. All decisions so far used algebraic identities and probabilities, without evaluating any of these degrees.

At stopping, retain one heaviest terminal space at each dimension of terminal mass $>2\rho$. If that mass is $m$, the contribution to $\beta$ from distinct spaces of this dimension is at least $m(m-m_{\max})$. Hence $m-m_{\max}\le\rho/2$, and each retained atom has mass $>\rho$. Two such atoms are comparable, since otherwise $\beta>\rho^2$. The retained collection is a chain, with omitted mass $\le3(r+1)\rho+\rho^2$. Complete this chain by the full space. This choice by potential and concentration is needed because the two-space replacements can give very small individual probabilities and a very large number of distinct subspaces.

Choose the coordinates of §1.43 for that chain. Include in the finite lists all bases, tensors with their evaluative scalars, determinant changes and relations used in every actual step and in (143)–(145). Then choose the valuations of §1.45. By the bounds below, $\mathcal E\le\theta H/(10^4(r+1)^3)$ and $1/x\le\theta$. Apply (144) on the retained chain, (145) to the omitted mass, and all the replacement inequalities in reverse order. Explicitly the starting mean divided by $H$ is at most
\[
 P_0(\theta+4\mathcal E/H)+1/x+5\mathcal E/H
       +(3(r+1)\rho+\rho^2)(2C+(2r+8)\mathcal E/H).
\]
This is less than $\epsilon$ and proves (149).

**Verification of the hypotheses.** A round uses at most ten $F_5$ steps on the current size by §1.47 and the operations on finite graphs, including the sizes of conjugate lists, products of probability denominators and all basis choices. Ordered pairs and probabilities cost at most four $F_0$ steps for the whole new distribution besides the simultaneous tests on its members. The number of rounds and $\theta^{-1}$ are at most $F_0(b)$. Thus $F_7(b)$ bounds the complete lists through the choice of the chain, including the expansions of all basis determinants for all steps. For the local tests of §1.45 with that input, including all menus for the prefixes, the size and error multipliers are bounded by $F_7(F_7(b))$ with room for a further $F_7$ step. This is less than $F_8(b)$. These counts include total sums of coefficient heights before comparing with (150). In particular all the displayed error requirements hold and the hypotheses of (94) except possibly independence have been verified. For (94) any algebraic constants in chart equations can be removed by taking the product of conjugates and then the squarefree part. This does not change the derivative of an actual simple branch and is included in the bounds.

For independence, a nonzero polynomial on a prefix of degree $\le F_{11}(x)$ and height $\le H/u$ pulls back to a nonzero rational function of $T$ by algebraic independence. Expand and clear denominators. Its numerator has degree and coefficient height multiplier $<F_{14}(b)$ by §1.25: one starts with sizes at most $F_8(b)$, adds at most $(F_{11}(x)+1)^r$ monomials, and the elementary polynomial operations and powers cost fewer than ten $F_1$ steps on $F_{11}(x)$. This uses the bound on the **degree** in (94) that does not depend on $u$. The stipulated test on $t$ therefore suffices. All earlier nonvanishing tests are smaller. This proves (149) with (150).

The assertion just proved is about a chosen finite distribution of subspaces and an adapted system of valuations. It is not a bound on the minimum of the dual tangent lattice at every model. Its use below needs neither such a lattice theorem nor an upper bound on the complexity of the leaves of an arbitrary foliation.


### 1.49 A bounded section without a bound on a resolution

**Bucket 2 · CONDITIONAL-PREPRINT for the application.** The auxiliary argument below can be checked separately under its explicit hypotheses.

**PROVED-FULL [theorem | unchecked | universal] with the indicated geometric hypothesis.** We need to turn positivity into a lower bound on $d(W)$ which is valid for **every** choice of the valuations in §1.45 before using (149). In this subsection $Z$ is an integral projective parameter variety over $\overline{\mathbb Q}$ of positive dimension $c$, with very ample $A$ giving the presentation, and $L$ pulled back from another projective factor by a morphism. We can use a product embedding for $A$. Let $U$ be any constructible subset containing the generic point, distinguished by the tests on the projective coordinates. We assume a smooth projective modification $\pi:X\to Z$ with reduced strict normal crossings divisor $D$ disjoint from $\pi^{-1}U$, and a positive rational $q$ with
\[
                             K_X+D-q\pi^*L\quad\text{pseudoeffective}.      \tag{151}
\]
This hypothesis, including disjointness, is geometric over $\mathbb C$. Neither degrees of a presentation of $X$ nor coefficients of $\pi$ are used. Let $k>1$ be integral with $l=q(k-1)$ integral. Fix a nonzero hyperplane coordinate $z_0$ for $L$. We use $v(z_0)=\max_j\{-v(z_j/z_0)\}$ at a geometric valuation of the function field, including index 0 and omitting coordinates identically zero. This is order as a section. Use the same convention for $A$.

There are independent rational functions $u_1,\ldots,u_c$, a hyperplane $a_0$ for $A$ and a nonzero function $b$ on $Z$ such that for every normalized geometric divisorial valuation of its function field
\[
 \boxed{\quad v(b)+k\,\operatorname{ord}^{\log}_v(du_1\wedge\cdots\wedge du_c)
                      +(c+1)v(a_0)
                    \ \ge\ l v(z_0)+ k\,\mathbf1_{\{\mathrm{centre}\in U\}}.\quad}    \tag{152}
\]
The last indicator means that the centre on $Z$ lies in $U$. If $b_0\ge10^6$ bounds the size of the data $Z,A,L,U,k,l$ and $h_0$ is the starting coefficient height, one may take size and height multiplier $\le F_7(b_0)$ for all these outputs. For $Z$ a dense constructible presentation suffices, along with equations or the projective degree bound for its closure. The degree of such a closure is itself bounded by projection and the successive Bézout estimate in §1.43.

**Existence over $\mathbb C$.** Pullbacks to $X$ will be implicit. There is a nonzero section of
\[
         K_X+(k-1)(K_X+D-q L)+(c+1)A .
\]
Here is the needed nonvanishing argument. Give the middle integral line a metric with positive semidefinite curvature current by (151) and the positive current characterization of pseudoeffectivity. Give one copy of the big line $A$ a strictly positive singular metric smooth on a nonempty open, by a big-line decomposition as ample plus effective with rational coefficients. Choose a smooth point of the isomorphism open, avoiding the singularities of this latter metric and the support of the multiplier ideal of the former (meaning its nontrivial locus). The latter locus is proper by local integrability at a general point, equivalently the zero-Lelong-number criterion. On the other $c$ copies of $A$ take the metric with weight $c\log\sum_{i=1}^c|s_i|^2$ in a local trivialization, using hyperplanes cutting out that point transversely and in isolation nearby. This has nonnegative curvature current. Its multiplier ideal is nontrivial at the point by the integral in $c$ complex variables. For the product metric the point remains an isolated point of the support of the multiplier-ideal quotient: locally the other factors have trivial multiplier ideal and are smooth or bounded above in weight. By Nadel vanishing the sections of the displayed adjoint line surject onto the sections on that quotient, which has a nonzero isolated summand. This proves nonvanishing. This use of the analytic multiplier ideal requires strict positivity from the one copy of $A$. No multiple making a merely pseudoeffective line effective was presumed.

Write such a section rationally as
\[
               b\,(du_1\wedge\cdots\wedge du_c)^k
                                     \,a_0^{c+1}/z_0^l .
\]
It allows at most $(k-1)D$ in poles of the differential part. It therefore satisfies (152). Indeed the pullback of log volume forms with a simple crossings boundary has at most a logarithmic pole at every divisorial valuation. In the local parameters, each log differential has only a log parameter and regular factors, and a top wedge uses that parameter at most once. Off $D$ ordinary forms remain regular. These assertions can be checked directly at the valuation ring by properness of $X$. For a normalized divisorial valuation the log order of a top form is its ordinary order plus 1. This gives precisely the $k$ on the right for centres in $U$.

**A finite-dimensional expression for the coefficient.** Choose a projective linear projection to $\mathbb P^c$ with centre missing $Z$, in the embedding by $A$. The projection is finite since a positive-dimensional contracted projective variety cannot have ample trivial hyperplane line. Use the first linear form for $a_0$ and the remaining ratios for $u$. Choose a further linear ratio $V$ with the same denominator generating the function field over $\overline{\mathbb Q}(u)$, by separating the generic fibre. A trivial extension can use $V=1$. These choices have small presentations by elimination and §1.43. More explicitly the open of successful choices has nonzero polynomial exclusions by the base-point test and separation on the generic fibre, so an integer grid suffices. Work with the normalization on the affine part. The element $V$ is integral over the polynomial ring, hence has a monic irreducible equation there, of degree $d_0$ in $V$. The coefficients are polynomials by integral closedness and come from the graph elimination.

There is a nonzero polynomial $D_0(u)$ containing in its zero set the branch discriminant of this equation and the projected complementary locus of $U$ in this affine chart. The latter image is not dense, by generic membership and finite projection. One may take a product of nonzero polynomials in the Boolean projection test since every point of the image has some nontrivial equality in that test. If needed include also the complement of the dense graph presentation over which the inverse expressions for the coordinates are valid. This handles bad fibres at **unramified** primes of the function field as well. For each $0\le j<d_0$ put
\[
                  P_j(u)=D_0(u)^k\operatorname{Tr}(b V^j)
\]
using the finite field trace. These are polynomials of degree at most $k\deg D_0+c+1+d_0$. For a divisor in affine $u$-space and an extension of index $e$, the log order of the volume $du_1\wedge\cdots\wedge du_c$ is $e$ by tame parameter change. Thus (152) allows poles of $b$ of order at most $ke$, and no poles off $D_0$ since there $e=1$ and the fibre is good. Also $a_0$ has order zero there. This proves integrality of the trace after clearing. Above the hyperplane at infinity the log order of the volume is $-ce$, $v(a_0)=e$ and $v(V)\ge-e$. These give the degree bound by the same trace calculation, using only $v(z_0)\ge0$. Inverting the nonsingular trace pairing on $1,V,\ldots,V^{d_0-1}$ now gives a rational expression for $b$ with the coefficients of these bounded-degree $P_j$ as unknown **constants**. It even suffices to impose (152) for this expression instead of asking if it represents the original section.

**Bounding these constants.** Work first with any fixed choice of them giving $b\ne0$. On the finite extension of the $u$-field keep the values of $b$, the ratios for $a_0,z_0$, all $u_i$ and functions needed for the reduced projective-coordinate tests of $U$. These latter tests use just orders: choose a coordinate of minimal order in each projective tuple, divide by it, and test reduction of polynomials by the strict sign of their orders, including identically zero expressions separately. Use the triangular construction of §1.44 on $u$, including the primitive element $V$ and its cluster tests. Use **all** centre choices in that construction, with integer scale weights. Among the resulting profiles retain those on which the chosen generator $V$ is defined over the extension with value group $\mathbb Z$ (in the sense of the cluster test). The zero weight profile has all orders zero and can be omitted. On every other retained profile require
\[
           v(b)+k\sum_i v(s_i)+(c+1)v(a_0)
                                \ge l v(z_0)+k\mathbf1_{\{U\}} .           \tag{153}
\]
This is a necessary test. The value group on the function field is a nonzero subgroup of $\mathbb Z$, the corresponding valuation is divisorial, and the log order of the top differential in (152) is $\sum_i v(s_i)$ by (141). Rescaling (152) to these units gives at least the stated gain.

It is also sufficient for (152). Given a normalized divisorial valuation of the function field, use that field as input with value group $\mathbb Z$, after henselization and unramified residue extension. The construction in §1.44 gives an integer profile preserving all specified scalar orders including the reduced test. The generator qualifies by the cluster tests, since it belonged to the input field. For that **input** valuation, possibly not monomial, the log order of the top differential is at least $\sum_i v(s_i)$ by (141), because a log wedge of rational or algebraic functions is log integral after passing to a common field. Log orders in input units are unchanged by this extension. If the new profile is trivial, all listed nonzero functions are units in the input, so the ordinary wedge of the $du_i$ is integral already, which gives (152) in that case as well. This proves sufficiency.

By the final assertion of §1.44 the truth of (153) on the retained profiles is constant on each class of the finite polynomial zero tests on the unknown coefficients. Indeed the relevant projections, formula for the generator's root sets and all the reductions use exactly those joint order vectors. The allowable integer scale lists and the subfield test are independent of the coefficients within such a class. Thus we can retain a nonempty class on which (153) holds, using the complex solution above. Choose algebraic constants of bounded height in this class by §1.43. The resulting $b$ satisfies (152) over the algebraic ground field. This reasoning does not require the infinite set of integer scale weights to admit a small finite truncation.

For the explicit size bound, the projection choices, primitive equation and graph, discriminant, complementary image, trace matrices and the unknown coefficient arrays require at most twenty $F_3$ steps and at most the product of the starting degree bounds after each elimination for the counts. These fit $F_4(b_0)$. Apply §1.44 to this enlarged list with the coefficients as parameters, then use §1.43 for the choice in a nonempty class, including the products of nonzero exclusions. The operations on these outputs and all degree and height multipliers fit $F_7(b_0)$. There is no loop with length the degree of a divisor or number of blowups on the unknown resolution. This proves the section assertion.


### 1.50 The geometric comparison for abelian records

**Bucket 2 · CONDITIONAL-PREPRINT for the application.** The auxiliary argument below can be checked separately under its explicit hypotheses.

**PROVED-FULL [theorem | unchecked | class] for the geometric input to (151).** We give the comparison and the finite test for the good locus together. Use the record of §1.29 for an arbitrary principally polarized abelian variety $B$ of dimension $a$, with a symmetric embedding line giving $n$ times the principal polarization. The symbol $n$ in this subsection denotes an even theta level at least the value in §1.28. It can be any larger power of two. All bounds of (97) hold with that substitution since (100), the tail estimates and the coefficient construction require only lower bounds on $n$. The line may be translated by the indicated $2n$-torsion. Retain the notation $R,\Delta,M_0$.

**A projective record.** Use the product of the labelled projective tuples for all $B[M_0]$, the root of unity in a projective line, and one more projective point, the Chow form of the embedded $B$. Write $A_0$ for the hyperplane of the Segre embedding of these factors and $L$ for the hyperplane of just the labelled origin. A record is called valid if it arises from the tests of §1.29 and the Chow form agrees. In applying these tests recover the degree-$\Delta$ equations of the variety and the graph intrinsically from the labels, by the linear kernels there. To test the Chow form use the polynomial in $a+1$ hyperplanes, homogeneous of degree $a!n^a$ in each, whose vanishing is equivalent to common intersection with the variety. This specifies the point uniquely: the incidence is irreducible, has codimension one and has that multidegree by intersection with $a$ general hyperplanes and a pencil. This description and the tests of §1.29 are constructible over $\mathbb Q$. In particular the Chow point has a height bound from the finite data, by elimination with unique output as in §1.43.

Several properties are useful here.

1. The valid locus has finite fibres over complex principally polarized moduli. With the polarization fixed there are finitely many symmetric representatives for the embedding line, since its class is fixed and symmetry allows only two-torsion differences. There are only finitely many labellings, and projective choices of the embedding differ by the finite centralizer of §1.28. On a dense smooth open of any integral parameter locus generically valid, the equations and graphs are algebraic families by §1.29, after stratifying the linear kernels by rank. This gives the polarized variation, with full level. The map to the fine moduli space is generically immersive by finite fibres and characteristic zero. One can use the indicated symplectic $n$-part, fixing the primitive root on each geometric component.
2. At a prime of good reduction of the marked variety outside the primes dividing $M_0$, this projective record reduces to a valid one, using the same polynomial tests after excluding a further explicitly bounded set of rational primes. The theta embedding is a good embedding by (98) and the very ampleness on the special fibre. The labels remain distinct and respect the action. The density of the torsion evaluations and the conormal assertions used in the tests have the same proofs over an algebraic closure of the residue field: multiplication by $M_0$ is étale, and the projections in the conormal argument at a chosen smooth point separate its tangent direction. The graph of the good abelian scheme gives the required group identities. The Chow point specializes to the Chow point of the good fibre by flatness. For this last fact one can use the universal incidence of $a+1$ hyperplanes, a product of hyperplane bundles over the family, flat over the DVR. Its image by proper projection is the closure of the generic incidence, by flatness and properness. The primitive hypersurface equation of the generic incidence cuts out that closure. On the special fibre the incidence of the smooth variety has the same multidegree, so the primitive reduction has multiplicity one. The polynomial tests of §1.25 can be used also after reduction away from the finitely many denominator primes, and one may discard all characteristics up to the maximum degrees used in the univariate derivative tests. No height of an actual equation of the fibre is charged in this exception.
3. Let $Z$ be the projective closure of an integral locus of valid records, and $U$ the constructible subset of valid records in $Z$. The period map on the dense open extends on a smooth projective modification to a toroidal compactification with full level, and the reduced inverse boundary $D$ can be taken strict normal crossings. Crucially,
\[
                                 D\cap\pi^{-1}U=\varnothing .              \tag{154}
\]
To see this, dominate also the graph of the Hilbert point of the embedded variety. Its Hilbert polynomial is $(a!n^a)m^a/a!$ in the variable $m$ by Riemann–Roch for abelian varieties. Over a valid Chow point the flat limit has the indicated smooth integral variety as its top cycle. This follows by Hilbert-to-Chow specialization, or the incidence calculation on a trait for the top-dimensional cycle. The limit contains this variety scheme-theoretically, since its reduction contains it. The two Hilbert polynomials agree, so the kernel of the surjection of structure sheaves has zero Hilbert polynomial and is zero. Thus the family is smooth there by flatness. Equivalently one can test by a smooth pointed curve through the putative boundary point with generic point in the open. A smooth proper family with this abelian generic fibre has unramified homology and a pure polarized period limit in the interior. For example the Hodge filtration extends over this disk by smooth proper base change for the analytic family and the hyperplane polarization stays positive. The level extends since the disk has no monodromy. Separatedness of the compactification forces agreement with the given limit. This proves (154), including at points outside the original rank stratum. A choice of boundary containing every degeneracy of an auxiliary minor would not have this property.

**Curvature and theta weight.** Write $\lambda$ for the determinant of the Hodge bundle extended from a smooth toroidal model. We use the classical Siegel uniformization, toroidal extension of the Hodge bundle (Faltings–Chai, *Degeneration of Abelian Varieties*, Chapters IV–V), one-variable nilpotent orbit description and theta transformation law. We give the needed metric details, so that the powers in the comparison are specified. On the immersive part use the induced metric of
\[
               \omega=i\partial\bar\partial(-\log\det\Im \tau)
\]
where $\tau$ is the period matrix. Its holomorphic sectional curvature in a symmetric disk tangent $V$ is
\[
                -2\operatorname{tr}((VV^*)^2)/
                                   (\operatorname{tr}VV^*)^2\le-2/a .
\]
Indeed expand $-\log\det(I-ZZ^*)$ to order four at the origin. The mixed terms give nonpositive bisectional curvature by the trace pairing of positive semidefinite products, and the Gauss equation on the immersed submanifold subtracts a squared norm. Sum in an orthonormal frame starting with the given direction. This gives $-\operatorname{Ric}\ge(2/a)\omega$ for the induced metric. For its matrix $G$, a local defining equation $d$ of $D$ and a frame $e$ of $\lambda$, the weight
\[
               \log(\det G\,|d|^2)+(2/a)\log\|e\|_\lambda^2
\]
is plurisubharmonic on that open. This is the weight on $K_X+D-(2/a)\lambda$; in particular the second term has the **plus** sign. It is locally bounded above across interior rank drops. At a general point of a boundary component with local parameter $z$, lift locally to a punctured disk times disks. The disk Schwarz bound on the normal derivative and bounded disk estimates on tangential derivatives give $\det G\,|z|^2\ll|\log|z||^{-2}$ by Hadamard. These estimates hold uniformly on smaller tangential disks, by using the universal cover of the punctured disk and the bounded symmetric domain. The squared determinant Hodge norm is $O((1+|\log|z||)^a)$ in the extended frame. In fact in adapted cusp coordinates the period is $N\log z/(2\pi i)$ plus a bounded holomorphic term with $N$ positive semidefinite, and the extended invariant frame gives determinant norm squared $\det\Im\tau$ up to a bounded unit. This is the weight-one unipotent period expansion, or the toroidal local description. The two logarithmic exponents cancel. Extend the weights by the plurisubharmonic removable singularity theorem first at these general divisorial points, then across codimension at least two. The resulting positive current gives
\[
                                K_X+D-(2/a)\lambda\ \text{pseudoeffective}.
\]

For the labelled origin we have $\lambda-2L$ pseudoeffective as well. We detail why the coordinate is allowed to have base zeros at a cusp. On the period domain the vector of theta values in the basis of §1.28, evaluated at a torsion translate if necessary, gives the projective point. For a translate $z=x+\tau y$ with fixed rational $x,y$ of denominator dividing $2n$, multiply the whole vector by the common completion of the square. The resulting entries are, up to phases,
\[
          \sum_{u\equiv j\ (n)}
              \exp\!\left(\pi i(u+ny)^t\tau(u+ny)/n+2\pi i u^t x\right).
\]
They are holomorphic with weight $1/2$ and finite multiplier on a sufficiently fine fixed level. In detail these are theta constants with rational characteristics after the change $u=j+n l$ and period $n\tau$. The classical theta transformation formula (equivalently the prescription by integral symmetric translations, unimodular changes, and Poisson summation for inversion) gives a permutation of rational characteristics, a root of unity of bounded order and $\det(C\tau+D)^{1/2}$. For $n\tau$ restrict to the subgroup where the conjugated transformation is integral, with blocks $A,nB,C/n,D$. It has the same automorphy determinant. Fix the characteristics by a further congruence and raise to a common even power to remove the roots. The basis with the specified labelled shifts and multipliers differs from this basis by a fixed projective translation or a constant projective change for a different initial marking. The choices are locally constant by the centralizer calculation. Equivalently do the comparison on the finite cover fixing all these choices.

At a generic boundary component use an adapted symplectic basis for the cusp. The theta vector changes by a constant matrix and common weight factor under a change of basis: this follows from the translation law, unimodular reindexing and the discrete Fourier matrix in Poisson summation for the level-$n$ series. The series above are bounded in the invariant frame there. Indeed the imaginary part on the nondegenerating block stays positive definite and the degenerating block grows by the positive part of $N$ times $-\log|z|/(2\pi)$, with bounded other terms. Thus the least eigenvalue is bounded below locally and a uniform Gaussian sum suffices. The same statement holds on a finite ramified cover, using the pullback Hodge extension. Therefore the vector, or its common tensor power, gives a nonzero section of a power of $\lambda/2-L$ on the smooth compact model: on a patch divide by a nonzero projective coordinate in a local frame of $L$, using the corresponding entry of the vector. Such a coordinate exists at **every** point by the recorded projective morphism. Common zeros of the vector only give zeros of the section. Extend across codimension two by normality. If a finite cover was used take the norm or push the resulting effective divisor down and divide by the degree. This proves the claimed inequality of classes. This argument involves no value of a transcendental period at an arithmetic point.

Combining the two comparisons gives (151) with
\[
                       q=4/a,\quad A=A_0,\quad L=L_{\rm origin}.           \tag{155}
\]
In the record of a product $B=Z(A_{\rm given})$, the additional polarizations and endomorphisms of the input need not be preserved on the parameter locus. We only use its polarized abelian family and the finite fibres of the record over moduli.


### 1.51 The sharp slope on the entire abelian moduli problem

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | universal] from rational (94), the geometric inputs of §§1.28 and 1.49–1.50 and the model comparison.** This is the generalization of (136). It gives a proposed proof with the actual additive function for [Height](../../statements_only/statements_only/HeightConjecture.lean#L303-L310). It requires the finite projection, tensor and differential arguments above. It is independent of the extension of the ATG calculation to growing field degree, of the imaginary-quadratic estimate, and of the correction concerning a quaternionic regulator.

**The finite base variant of (149).** We first record a field point needed for the application. In §§1.43–1.48 we may replace $K=\mathbb Q(T)$ by a finite extension $K'/\mathbb Q(T)$ presented there, of size included in $b$, with a specified rational étale specialization at the given rational $t$. Use a connected component through that specialization. Its constant field is $\mathbb Q$: a constant in the finite extension is integral with integral inverse if nonzero, and on the normal étale open it specializes into $\mathbb Q$, so there can be no larger algebraic constant field. The geometric space is integral by regularity of the function field over the constants. Take distributions invariant over $K'$.

Here are all adjustments. Echelon coordinates, tensors, derivations, annihilators and tests for first integrals are over $K'$. The $dT_i$ remain a basis. In §1.47 the $T_i$ still generate up to an algebraic extension, so the transcendence degree argument is unchanged. The $f_i$ obtained for the chain now belong to $K'$, with rational evaluations by the chosen specialization. They still give a finite extension of $\mathbb Q(f)$. Include the generators of $K'$ in the root tests for index 1 along with $T$. The geometric rational functions in $K'$ thus have integral values of their orders at ordinary valuations. In particular the ordinary lattices and the bracket calculation apply over this field. Every further test for a nonzero element of $K'$ on the chosen branch can be enforced by a norm to $\mathbb Q(T)$ and a denominator test. For an independent prefix use that same norm on the pullback of the proposed relation in the last paragraph of §1.48. Polynomial remainders in the power basis, the norm determinant and the exceptional identifications are covered by §1.43, also for unique outputs over $K'$ (one may interpolate on its sheets). These extra operations use at most ten $F_3$ steps on the current sizes and fit the $F_{14}$ bound in §1.48. This proves the variant. It would be insufficient simply to take all conjugates over $\mathbb Q(T)$, as these may move the small defining sheet of the **rational** coefficient tuple.

**Input and tests.** For the given abelian variety $A/F$ of dimension $g>0$, use $D=[F:\mathbb Q]$, $P=\delta_F+s_F$ and $N\ge0$ for the index in the printed slope. Put
\[
 \begin{gathered}
 a=8g,\quad B=Z(A),\quad H=1+\max(0,h_{\rm st}(B)),\quad
       Q=g+N+D+5,\qquad X_*=10^6 Q^2,\\
 n=2^{10^6(a+N+1)^6},\qquad
       \gamma=\frac1{1000(a+1)^2(N+1)},\qquad C=F_3(X_*).
 \end{gathered}
\]
We have $h_{\rm st}(B)=8h_{\rm st}(A)$, and $B$ has good reduction off $S$. Take the projective record of §1.50. In the remainder it suffices to consider
\[
                                  H> F_{20}(X_*).                          \tag{156}
\]
Then $E_a(H)\le\gamma H$ in (97): the first term uses $C_a/n<\gamma/2$, and $\log(n(2+H))\le 2\sqrt H$ with $2C_a/\sqrt H<\gamma/2$ here. Write $E$ for the field of the record, $d=[E:\mathbb Q]$. The following bounds hold, writing $w$ for normalized coordinates in affine patches of its projective factors:
\[
 \begin{split}
      d&\le F_1(X_*),\qquad h_{A_0}(w)\le C H,\\
      h_L(w)&\ge (H-1)/2-\gamma H,\\
      \delta_E+s_E(\text{invalid reduction})&\le P+F_2(X_*).              \tag{157}
 \end{split}
\]
Use maximum-coordinate heights with the displayed systems for the two lines. For degree take over $F$ the $M_0$-torsion field, root and embedding as in §1.29. The field $k$ so obtained contains $E$ and has degree $\le D M_0^{4a^2} n^{2a+1}$. For the last assertion this field is unramified off $S$ and the primes dividing $M_0$. After the torsion extension an inertia conjugate of the embedding differs only by a projective $n$-translation, and equality of the reductions at the origin forces it to be trivial by (98). The Chow coordinate is uniquely determined. At all good primes outside the bounded exceptions of §1.50 the projective reduction is valid. Count the failures of the constructible condition, which is unchanged under residue extension. Now use the different comparison with the lifted set together, as at (137), and descend to $E$ as at (130). The log factorial of the relative degree, the prescribed small primes and the coefficient exceptions of the validity tests fit $F_2(X_*)$ by the bounds of §1.29 and §1.25. For the first two heights use (97), addition in the Segre embedding and the Chow output of §1.50. To be explicit, the labelled coordinates alone fit $F_1(X_*)$ in number and height multiplier. For the Chow test use the kernels of the evaluations, impose incidence by the hyperplanes and existence of a point, and compare with the universal polynomial. This uses a bounded number of eliminations at size $F_1(X_*)$. The resulting unique projective coordinate comparisons fit $F_3(X_*)$. A left multiplication by a fixed coordinate selection or omission of zero coordinates needs no height of a change-of-basis matrix.

To descend arithmetically, let $w_i$ run through the $d$ distinct tuples conjugate to $w$. We choose the same nonzero patch for all conjugates of each factor. Form the rational tuple $y$ of coefficients of
\[
                    \prod_{i=1}^d (Z_0+\textstyle\sum_j w_{ij} Z_j).
                                                                            \tag{158}
\]
It recovers the unordered tuple, including in families, by unique factorization. The number of entries and the sum of their heights are at most $C$ and $CH$, respectively, using the bounds just given **before** the final $F_3$ step. For instance there are at most $(1+\# w+d)^{d+1}$ coefficients, individually of height $\le d h(1,w)+d\log(1+\# w)$. If all the coefficient heights were $\le F_3(X_*)^2\epsilon_0 H$ plus a bounded constant of size $F_4(X_*)$, the root bounds from the one-coordinate restrictions of (158) would contradict the second line of (157). The same holds with $\epsilon_0$ replaced by any of the $\epsilon_j$ used below for the weaker test.

Take (107) with $s=\#y$, $X_*$ in place of $x_g$ and no torsion extension $N_*$. Use the two adjacent tests over **$\mathbb Q$** to get a nonempty $t$ and equations (109) for the remaining coefficients of (158). If $t$ were empty, each coefficient would have height $\le\epsilon_jH+\log(w_j+1)$ by the one-variable root bound, giving the contradiction just described. Write $w_*=w_j$. Take the rational sheet of the finite étale product of (109) through the actual coefficient point. More precisely take its connected component and its function field $K'$ as in the first paragraph. On a further finite étale cover order the distinct factors in (158), with an actual ordering at $t$.

Here is a construction of this last cover without using a generic splitting assertion at a singular point. Choose an integer linear combination of the coordinate slots separating the $d$ actual tuples by the grid bound, with coefficients $\le d^2$. Restrict (158) to that direction, obtaining a monic polynomial with distinct roots up to a common sign. On its ordered root cover each coordinate is given by implicit differentiation with respect to the direction variables, evaluated at the chosen direction. This just differentiates the corresponding linear factor, giving the required coordinate with its sign. Impose the whole identity (158), the projective validity tests and the nonzero patch conditions on these lists. The count and nonvanishing argument of §1.32 keeps all these tests generic on each retained component after shrinking. The actual branch consequently yields $d$ valid generic records $W_i$ in a finite normal extension of $K'$, permuted as a set by its Galois group. Here $W_i$ denotes a tuple of projective coordinates until the differential space is defined below.

For each $i$ take the projective closure $Z_i$ of the image on the corresponding geometric component. It is integral and generically valid. Its dimension $c_i$ is positive. Otherwise each coordinate would be an algebraic constant of bounded height by §1.43 applied to its image, hence have height $\le F_5(w_*)(1+\epsilon_j H)$ also at the actual point. This is too small for (157). The image and its field, all these tests, and the geometric components used in the sections can be specified in the sizes of §1.43. For example project the graph of the rational functions of a primitive point of the cover, taking a geometric factor of its equation and restricting to its open of definition. This gives a dense constructible presentation of $Z_i$ of degree bounded by the degree of the graph via Bézout, and the validity test on the reduced coordinates comes from §1.50. No actual record of height comparable to $H$ is an equation coefficient.

**Applying the differential estimate.** Use §1.49 on these images with (155),
\[
                  k_1=1+a C^4,\qquad l_1=4C^4 .
\]
For each image let $u_{i1},\ldots,u_{i c_i},b_i$ be its functions from that construction and let
\[
      V_i=\langle d W_i\rangle
                    =\langle du_{i1},\ldots,du_{i c_i}\rangle
                      \subset\overline K\otimes\Omega .
\]
Independence follows by dominant projection and separability. The distribution assigning mass $1/d$ to each $V_i$ with repetitions is invariant over $K'$. This does not require a chosen section on one image to be the conjugate of the section on another. Include all functions of (152), the coordinates of the records and polynomial tests defining their valid reductions in the list of §1.48. Include the generator tests on the field of each record, for instance on all its entries, which specialize into the corresponding copies of $E$. Keep the actual branch and all relevant choices of conjugates. Apply (149) with $\epsilon=\gamma$.

We specify the size budget for this application. The initial coefficient list in (109) has height $\le F_0(w_*)(1+\epsilon_jH)$ by the number of monomials and entries. The squarefree parts, removal of denominators, connected components, the graph for (158), the ordering procedure, the count tests and the image presentations use at most thirty $F_3$ steps, including the coefficient tests of §1.50, with sizes and linear height multipliers $<F_4(w_*)$. The rational specialization belongs to the selected component by the generic counts or the factorization on the étale open. The input for (152) includes $k_1,l_1,C$, each $<F_1(w_*)$. Taking the bounded expression of §1.49, forming the derivative matrices over the finite cover, including their conjugates and all local tests, uses at most ten $F_7$ steps on these data. We may thus begin (149) with $b=F_8(w_*)$, $h_0\le b(1+\epsilon_j H)$, $x=F_9(b)$. The required test degree $F_{14}(b)$ and multiplier $F_{14}(b)(2b+1)$ are smaller than $F_{15}(w_*)=w_{j+1}$. Use $u=u_j$ in (107). We have
\[
 \begin{gathered}
 W=w_{s+1}\le F_{17}(X_*),\qquad
        F_{11}(x+u),\epsilon_j^{-1},u\le F_{18}(X_*),\\
 F_{14}(b)(1+h_0+H/u)<\epsilon_{j+1}H,\qquad
                    x(1+h_0)\le H/F_{11}(x+u).
 \end{gathered}
\]
Indeed $x<F_{10}(w_*)<W$ and the forward and backward loops have the bounds of (108), with the extra size multipliers absorbed by $W$ before using the twentieth powers there. Equation (156) proves the other size inequality of (150). These observations justify all the shrinkings and the application of (149). The total errors in (142) including all scalar comparisons in (152) multiplied by $k_1,l_1,c_i+1$ can be taken $<\gamma H/10$, by the slack between $F_8(b)$ and $F_9(b)$ in §1.48 and (150).

**The local lower bound.** Fix $i$ and use the chosen system of valuations. At an ordinary place and one chosen embedding of the specialized values, let $v$ be the place it induces on the $i$th copy of $E$. Its local index is $e_v$. The order tests on the projective coordinates ensure that the geometric centre satisfies the validity test exactly when the arithmetic reduction does. This follows by scaling in each patch by a coordinate of minimal order, comparing the orders of the finite list of defining polynomials there, and using agreement of the constant tests in the residue field. By §1.44 the record functions lie in the local geometric extension with value group $(1/e_v)\mathbb Z$. Thus (152), multiplied by the positive generator of the restricted value group, and the last paragraph of §1.45 give
\[
 \begin{split}
 k_1\operatorname{ord}_\nu\!\left(\bigwedge_j du_{ij}\right)
       &\ge l_1\nu(z_0)-(c_i+1)\nu(a_0)-\nu(b_i)-k_1 c_{i,\nu},\\
 c_{i,\nu}&=\begin{cases}
  0&\text{at an excluded place},\\
  1-1/e_v&\text{at a valid ordinary reduction},\\
  1&\text{at an invalid ordinary reduction}.
 \end{cases}                                                              \tag{159}
 \end{split}
\]
At a trivial restriction this is immediate by the independence of the residue differentials, and at excluded places only the logarithmic inequality is used. The measured order of the hyperplane $a_0$ for $A_0$ uses a linear combination of the fixed coordinates. Its sum is the Segre height because the nonzero linear combination in the denominator has product formula. The same holds for $z_0$ and the origin. The affine ratios and the nonzero denominators are among the retained expressions. At the arithmetic point $b_i$ is nonzero by the tests, and hence costs only the accumulated comparison error.

Averaging over embeddings, each $v\mid p$ occurs with frequency $e_v f_v/d$. Thus the total charge for this $i$ is at most $\delta_E+s_E(\mathrm{invalid})$, using the different exponent $\ge e_v-1$. By (157) and (159),
\[
 \begin{split}
       d(V_i)&\ge \frac{4}{a}(1-1/k_1)
                       \big((H-1)/2-\gamma H\big)
           -\frac{(c_i+1)CH}{k_1}- P-F_2(X_*)-\gamma H\\
              &\ge (2/a-8\gamma)H-P-F_2(X_*) .
 \end{split}
\]
Here $c_i\le r\le C$, and (156) permits $1/H<\gamma$. The coefficient of the discriminant is exactly one. In particular the only field with a discriminant in this lower bound is the field of **one** specialized record, not the field splitting its conjugates. This is why the intermediate valuation and subspace arguments were needed.

**Conclusion.** The mean upper bound (149) gives
\[
                    (2/a-10\gamma)H\le P+F_2(X_*).
\]
Since $a=8g$ and $\gamma=1/(1000(a+1)^2(N+1))$,
\[
  \frac1{8(2/a-10\gamma)}
                  \le g/2+1/(N+1).
\]
Use also the case complementary to (156), where $H$ itself is bounded. By §1.25 the two possible additive costs fit $F_{21}(X_*)<\operatorname{ack}(28,Q)$. This proves, under the specified inputs,
\[
 \boxed{\quad h_{\rm st}(A)\le
  \left(\frac g2+\frac1{N+1}\right)
       \frac{\log|\operatorname{Disc}F|+\sum_{w\in S}\log Nw}{[F:\mathbb Q]}
             +\operatorname{ack}(28,g+N+D+5).\quad}                       \tag{160}
\]
Use the point in dimension zero. By the model and sharpness comparison cited at (136), (160) supplies both upper estimates, with all original and extended models, and the other three clauses retain their independent proofs there. In particular the argument of §1.34 on the square of a Jacobian gives the proposed BMY (2) comparison for every genus-two Jacobian with the indicated stable divisor and period inputs. There is **no** unconditional status upgrade here. In addition to the paper inputs, the effective replacement of the characteristic-zero valuation argument by finite lists and the finite-flag derivative step require independent audit.

The roles of the two arithmetic bounds are different. Using (160) in place of (112) for growing $D$ leaves an additive term depending on $D$ through an Ackermann function and also the cost of the field discriminant. Conversely (112) gives no sharp coefficient on the discriminant and support. Neither conclusion follows by monotonicity of the other bound.


### 1.52 A shorter independent return to Row 25

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | universal] from (94) over number fields, (152), (155), and §§1.1, 1.15, 1.29.** There is a way of using the last calculation that eliminates both the high torsion orbit in §1.30 and the tensor and derivative steps of §§1.46–1.48. The point of the latter steps was the coefficient one for a discriminant, over the rational field and with an unrestricted degree-dependent additive budget. For [Lang–Silverman](../../statements_only/statements_only/LangSilvermanConjecture.lean#L352-L377) we need a **polynomial** threshold but can give up that coefficient. The order of field choices changes accordingly.

Use the representatives and common field $k$ in §1.29, the given level $n$ there and the **single** record $w$ of §1.50 for $B=Z(Y)$. Put $K=\mathbb Q(w)$ and $d=[K:\mathbb Q]$. The Chow coordinate does not enlarge the field. It is uniquely determined by the labels and conversely the equations of §1.29 are recovered from the labels. Thus $K=K_0$ in (102). Put $P_K=s_K(\mathrm{invalid})$ and $H=1+h_{\rm st}(B)^+$. In the notation of (85) we have
\[
 \begin{split}
      d&\le d_k\le F_1(x_g)D,\\
      1+\delta_K+P_K&\le
               F_3(x_g)d_k^4\big(L_Y+\log(2+H)\big).                     \tag{161}
 \end{split}
\]
Use (102) with $N_*=9$ and monotonicity for the first two terms in the sum. For the last count use §1.50. Outside the bounded exceptions, a failed reduction pulls up to a bad prime of $B$ over $k$. Counting the underlying rational primes costs at most $d_k S_Y$ since $Y$ is semistable there. This estimate does not bound the discriminant of the original point field.

Assume for contradiction (106) with this $H$. Use $C=F_3(x_g)$ and the adjacent tests of §1.32 on the **entries of $w$** themselves over $K$, with (107) omitting the two field choices. We have
\[
    h_{A_0}(w),\ \sum_i h(w_i)\le CH,\qquad
                       h_L(w)\ge(H-1)/2-H/100
\]
by §§1.28 and 1.50. Use the nonzero projective patches of the actual point. The resulting $t$ has positive length $r$, by the same one-variable height test as in §1.51. The record branch of (109) over $T$ gives an integral generically valid parameter variety $Z$ of dimension $r$ in the product of projective spaces. Indeed it contains the independent $T_i$ among its coordinates, with the other coordinates algebraic over them. Use the validity tests on the finite étale cover and counts as in §1.32. Choose the component through the given point, which is $K$-rational on that cover. Its function field is regular over $K$. Apply (152) with (155) and $k_1=1+a C^4,\ l_1=4C^4$. Its output is an algebraic expression on this **same** record, of the bounded size in §1.51. In particular no equations for a high torsion tuple, no conjugate product (158) and no foliation test are involved.

Here are details of the one use of (144), to specify its dependence on $d$. Take as full prefix $T$ itself, so (94) is applied at $t\in K^r$. The proof of (144) with the triangular construction applies with the following replacements.

* Work at the places $v$ of $K$. At an ordinary finite place take integer orders over $K_v$ with weight $\log Nv/d$. At all other places take negative natural logs and the absolute degree weights $n_v$. Thus at an ordinary place the full correction for a nonzero prefix is **exactly** the corresponding summand in $s(\mathcal S)$. A place above a large rational prime can be used even if $K_v/\mathbb Q_p$ ramifies. In §1.44 use the completed maximal unramified extension of $K_v$ for the input, with the prime of $K_v$ as unit of order. All record entries have index 1 over this base.
* Count coefficient and degree sizes over $K$. For an algebraic constant of degree $c'$ **over $K$**, primes of $K$ under a nonunit cost at most $2c'h$ in normalized log weight. Indeed every positive order in the extension contributes at least the weight downstairs divided by $c'$, and likewise for the inverse. The same bound counts the primes detected by scales evaluated over $K$. The finitely many constant extensions can be taken unramified outside this kind of budget: use the nonzero coefficients and discriminant of each separable monic defining equation. Integrality and discriminant a unit imply étaleness there. For a tower use the same bound after pushing each set back with the relative degree factor. No absolute discriminant of a constant extension is charged. In the error comparisons use the product formula averaged over the chosen extensions of places of $K$ as in §1.43. Rounding at excluded finite places costs at most their normalized log weight times $d$ if one rounds a unit **natural logarithm** per place. To avoid this loss, take rational order weights in log units before multiplying by $\log|\pi_v|^{-1}$, approximating to absolute error at most 1 in order units. The actual exclusion cost is then at most the normalized log weight. No algebraic size bound on the denominators of these real approximations is needed for the geometric inequalities. At archimedean places the sum of the weights is one.
* Use $b=F_8(w_j)$, $x=F_9(b)$, $u=u_j$ as in §1.51. Every required chart has equations over $K$ by taking norms of the auxiliary algebraic coefficient extensions and squarefree parts. The degree is bounded by the relative degree factor. The argument for (150) and all tests over this field is unchanged. For the one different threshold in (94),
\[
 F_{11}(x+u)(2d)^{1000}(1+\delta_K)
             \le F_{19}(x_g)(2D)^{1004}(L_Y+\log(2+H))<H
\]
by (161) and (106), as in (108). This is the only use of a field threshold in this argument.

The comparison (144) now gives $d(\Omega)\le H/x+5\mathcal E$ for the determinant of the $dT_i$. By the determinant of the change of variables it gives the same upper estimate with an added $\mathcal E$ for the top wedge of the $du_i$ from (152), since the two transcendence bases are separable. Compare with (159) for this single record. At a valid ordinary prime the charge is zero, since the entry index is 1. At an invalid one pay its normalized weight. Thus
\[
     H/x+6\mathcal E
        \ \ge\ \frac4a(1-1/k_1)\big((H-1)/2-H/100\big)
                         -\frac{(r+1)CH}{k_1}-P_K- H/(100a)
        \ \ge\ H/a-P_K .
\]
The slack in (107) covers the stated errors, with $\mathcal E<H/(100a)$ and $x>100a$. By (161) and (106), $P_K<H/(10a)$, impossible. This proves (112) again and hence (113) by §1.15, including every model and count in §1.1. This second route uses only the **height** statement of (97), not the first-jet bound. It still requires a polynomial-in-degree version of (94). The use of a single projection in this argument is possible because the subfield with the record and the base coordinates can be taken as the arithmetic ground field in (94). It would be invalid to do this while insisting on the sharp slope in (160).


<a id="relative-different"></a>

### 1.53 Relative discriminants with the torsion pairs removed

**PROVED-FULL [theorem | independent_audit | universal] for [DS-C, DS-RD, DS-RM and DS-Phi](fable52_bedrock_w20_dream_seat_41file_breakthroughs.md#L29-L85) with the guards below. PROVED-FULL [theorem | unchecked | universal] for the strengthened estimates (162)–(165).** These estimates complement (42). Here the variety is **fixed** by the embeddings at issue. The field of the point can have a much larger discriminant than the field of the variety.

Use a polarized abelian variety $(A,L)$ defined over $k$, a point $P$, $F=k(P)$, $r=[F:k]$ and the $r$ distinct conjugates $P_i$ over $k$. Calculate in a finite normal closure, using absolute height weights. Write $g(R)$ for the sum, above places of $k$ of good reduction, of $c_w(R)\log Nw/[K:\mathbb Q]$ in any common upper field $K$, where $c_w$ is the largest nonnegative integral depth of congruence to the identity on the abelian scheme. Use this for $R\ne0$. These sums are invariant under enlargement. For an elliptic curve the local contribution before weighting in absolute logs is $\tfrac12\log^+|x|_w$ in a minimal equation. **Use the formal parameter $z=-x/y$ only inside the kernel of reduction.** The unqualified equality at [line 30](fable52_bedrock_w20_dream_seat_41file_breakthroughs.md#L30) with $\max(0,-\log|z|)$ is false. For example $(3,5)$ on $y^2=x^3-x+1$ is integral and away from zero at the good prime 3 but $z=-3/5$. This correction does not affect the intersection proof.

Set $F^\flat=\bigcap_{N\ge1}k(NP)$, $f=[F^\flat:k]$ and $b=r/f$. One common multiple of all the orders of the torsion differences $P_i-P_j$ realizes this intersection. Indeed its stabilizer is precisely the set sending $P$ to $P$ plus torsion, and contains each individual stabilizer. Thus the $r$ labels split into $f$ blocks of size $b$. Distinct blocks correspond exactly to nontorsion differences. Write $\delta_g(E/k)$ for the part of the relative log root discriminant $\delta_E-\delta_k$ above the good primes of $A/k$. Then
\[
 \begin{split}
   \sum_{j\ne i}g(P_j-P_i)&\ge\delta_g(F/k),\\
   \sum_{j:\,P_j-P_i\ {\rm nontorsion}}g(P_j-P_i)
        &\ge D_g:=\max\{\delta_g(F^\flat/k),\,
                                 \delta_g(F/k)-(b-1)\log 2\}.              \tag{162}
 \end{split}
\]
The discriminants of conjugate fields in these formulas are the same after summing over places. In particular the first entry of $D_g$ has **no** torsion subtraction.

To see this, fix the embedding $i$ and a prolongation of a good place $v$ of $k$ to $w$ of $F$ and then to $K$. Over $k_v$ the ring of integers of $F_w$ has a single generator $\theta$. One construction starts with a lift of a primitive residue generator of the maximal unramified subextension and adds a uniformizer of $F_w$. The residue generator can be taken of finite multiplicative order and recovered by taking convergent powers in the complete finite base algebra, leaving the uniformizer. Equivalently use the usual monogenicity theorem for finite extensions of local fields. For every other embedding of this *completion* the two integral maps agree modulo $\sigma\theta-\theta$. By properness the two points therefore agree modulo this difference. Summing the orders over these embeddings gives the exact order of the different by the derivative of the minimal polynomial. Remaining global embeddings contribute nonnegative depths.

Among the local embeddings just used, those preserving the given embedding of $(F^\flat)_{w|F^\flat}$ are precisely the labels in the same block that occur locally. The **same** $\theta$ generates over that intermediate ring. Subtract their sum of orders **before** using the depth inequality. What remains is exactly the order of the extension of $\mathfrak D_{(F^\flat)_{w|F^\flat}/k_v}$ by transitivity of the different. This proves the first entry in $D_g$ including wild ramification. Summing in $K$ uses the full weights $\sum_{W\mid w}[K_W:\mathbb Q_p]/[K:\mathbb Q]=[F_w:\mathbb Q_p]/[F:\mathbb Q]$. There is no normal-closure degree loss.

For the other entry, a nonzero torsion point has positive formal depth only if its order is a power of the residue prime $p$. In units $v(p)=1$ the depth is then at most $1/(p-1)$. Indeed the linear term of $[p]$ strictly dominates at greater depth, since all terms of degrees $2,\ldots,p-1$ have coefficients divisible by $p$ and terms of degree $\ge p$ are integral. For the divisibility, the pullback by $[p]$ of the invariant differentials is $p$ times the original list, so the Jacobian vanishes modulo $p$ and the indicated monomials have a derivative coefficient a unit. At greater depth multiplication by $p$ consequently raises the depth by one and never kills a nonzero vector. Units act invertibly in the formal group. Thus $g(T)\le\log p/(p-1)\le\log2$ and (162) follows. The same proof works for arbitrary relative dimension. A local formula using $z$ away from the formal patch was never needed.

**Elliptic consequence.** Now take an elliptic curve with its origin height, $f>1$, and write $H=h(j)$. For an unordered pair across blocks put $R=P_j-P_i$ and let $m_{ij}$ be the absolute log pole mass of the places of the normal closure over multiplicative places of $k$ where the two labels belong to one inertia orbit. Write $H^\flat_{\rm ram}$ for the corresponding pole mass over $k$ at places ramified somewhere in $F^\flat$. Then some such pair satisfies
\[
        g(R)+m_{ij}/12\ \ge\,
        Z:=\frac{D_g+H^\flat_{\rm ram}/(6f)}{r-b}.                           \tag{163}
\]
In fact there are $r(r-b)/2$ pairs. Equation (162) supplies total good mass $\ge rD_g/2$. At every prolongation of a prime counted in $H^\flat_{\rm ram}$ some inertia element moves a block to a different block, matching **all $b$** labels in the first block with distinct labels in the other. Thus the total of the $m_{ij}$ is at least $bH^\flat_{\rm ram}$. This argument includes nonnormal $F^\flat/k$.

At a counted pole, the unramified splitting extension in the nonsplit case does not change inertia. Tate uniformization gives $\sigma(u)/u$ of phase zero for the difference. Every nonzero multiple of this nontorsion point therefore contributes at least $\log|j|_w/12$. A local statement allowing a zero multiple must use $+\infty$ there or exclude it. At additive potentially multiplicative primes one must insert the splitting character before taking the difference. At a potentially good prime the semilinear descent action extends by the Néron property, and inertia induces a finite-order group automorphism of the reduction. Its rational algebra is a field of degree $\le2$ by the endomorphism classification of elliptic curves. Its order $e$ lies in $\{1,2,3,4,6\}$, giving $\Phi_e(\sigma)P$ in the formal group. This last fact by itself gives no positive bound when the resulting point is torsion.

For each integer $l\ge2$ the ordered pair sum on $R,2R,\ldots,lR$ gives
\[
 \boxed{\quad
 \widehat h(P)\ \ge\ \frac{3}{2l(l+1)}
            \left(Z-\frac{H/12+(\log l)/2+16/5}{l-1}\right).\quad}          \tag{164}
\]
The good-prime depth persists for every difference. At uncounted poles use the positive Fourier series in §1.2 and remove the diagonal at cost $l\log|j|_w/12$. At the infinite places the cited [Baker–Petsche v1, Proposition 4, (18)](https://arxiv.org/abs/math/0507228v1) gives exactly the other terms after dropping the positive discrepancy. One may first pass to a semistable extension for these estimates. The sum of squared differences of the indices is $l^2(l^2-1)/6$ and $\widehat h(R)\le4\widehat h(P)$. These facts give (164). If $0<\eta\le1,\ Z\ge\eta H,\ H\ge44+6\log(1/\eta)$, choose $l=1+\lceil1/(3\eta)\rceil$. Then $l\le7/(3\eta)$, $l(l+1)\le70/(9\eta^2)$ and
\[
       3\big(\tfrac12\log(7/3)+16/5\big)<11 .
\]
The bracket is at least $\eta H/2$, so $\widehat h(P)\ge27\eta^3H/280>\eta^3H/11$. This verifies the quoted constant **with its stated size hypothesis**. For $f=1$ the distinct-block assertion is empty and no division by $r-b$ is permitted. In particular division points of a ground-field point do not create a positive ramified-pole term here.

**Surface and higher-dimensional consequence.** Let $A$ be geometrically simple of dimension $a\ge1$, $f>1$, $Z=D_g/(r-b)>0$. For a symmetric ample $L/k$ set $m=8a$ and
\[
 \begin{gathered}
 H_0=\max\{1+m^2+8h_{\rm st}(A)^++\log(m!),\ Z,\ \log(2+1/Z)\},\\
 n=4\lceil 2^{20}(m+1)^4H_0/Z\rceil,\qquad
                   l=m\,m!n^m+1 .
 \end{gathered}
\]
We have the independent of polarization degree estimate
\[
                 \widehat h_L(P)\ge Z/(256l^2).
\]
For the principally polarized quaternionic surface of §1.37 with the order over $k$ we obtain instead
\[
 \boxed{\quad \widehat h_\Theta(P)\ \ge\ 2^{-46}Z^2/H_0,\qquad
             \mathcal R(P)^{1/4}\ \ge\ 2^{-47}Z^2/H_0,\quad}              \tag{165}
\]
where now use $m=2$ in $H_0,n$. Both bounds are proportional to stable height when $Z$ is at least a fixed positive fraction of large height. The second tests the actual orbit determinant. The estimate on $D_g$ concerns relative ramification of this **point**, not of the Shimura parameter.

To prove the claims choose a nontorsion difference $R$ with $g(R)\ge Z$ by (162). At a good prime suppose $N=n^m$ independent evaluations for $nM$ on a principally polarized variety of dimension $m$ are all congruent to the identity at depth $c$. Modulo $\pi^{ch}$ with $h=n/4$, the evaluation image is generated by the values of the $<h$-degree monomials in formal parameters, using a single formal trivialization. There are $\binom{h+m-1}{m}\le h^m\le N/4$ of them. Thus the cokernel length is at least $3chN/4\ge cnN/8$. This calculation can be made on an auxiliary model after extension, scaling $c$ by ramification. In (15) every original normalized depth survives. With the $H_0$ above, $\log n\le24H_0$, so $C_M\le1600(m+1)^2H_0\le nZ/16$. Apply (15) to a semistable extension, using only the already good primes for the gain. Hence some evaluation has height at least $Z/16$.

For the first assertion use $Z(A)$ with the principal line of §1.7. The images under $\pi$ of the eight-axis grid of multiples of $R$ up to $l$ impose full rank by §1.8, since each cyclic group is dense on its axis. They are congruent at every depth counted in $g(R)$ by functoriality on abelian schemes. Their heights are $\le8l^2\widehat h_L(R)\le32l^2\widehat h_L(P)$. With these constants the lower bound from the preceding paragraph is $Z/(512l^2)$. In fact the jet calculation gives $3nZ/16$ before subtracting $C_M$, hence $Z/8$ after subtraction, giving the asserted $Z/(256l^2)$.

For (165) use $A$ directly. Take the four-dimensional coefficient box of §1.37 on $R$ with $T=\lceil 2\sqrt n\rceil$. The $(T+1)^4>2n^2$ points are distinct and their pair sums impose full rank by simplicity and §1.38. All order elements extend at good reduction. Each sum has height $\le(14T)^2\widehat h_\Theta(R)\le 2^{11}n\widehat h_\Theta(R)$ by the four operator bounds and $T\le3\sqrt n$. Thus $\widehat h_\Theta(P)\ge Z/(2^{16}n)$, and $n\le2^{30}H_0/Z$. For a shortest unit translate the fields, blocks and heights of the variety in this calculation are unchanged, and the same estimate holds. Use (138), in the archive's half-pairing convention, to conclude (165).

This supplies a proportional good-prime result on the **full** quaternionic surface without choosing an odd theta divisor through the identity, and works with varying $k$. It does not assign relative different to a point already defined over $k$.


### 1.54 The real quadratic examples, including the remaining descent of one point

**EXACT-COMPUTED [theorem | independent_audit | instance] for the indicated input of [LS-T5](fable52_bedrock_w20_dream_seat_41file_breakthroughs.md#L262).** Use (121)–(123). For the two choices $(12,1),(483,\pm2)$ at $p=3$, both outside the prescribed second prime window, the two values of $D_\beta/4$ have the following factorizations, in order of the sign.
\[
 \begin{split}
   &5\cdot13\cdot127\cdot251\cdot32829835021\cdot90118450619
                 \cdot5883330636191\cdot37520076658861,\\
   &5\cdot1236857339\cdot70047120783136883
                 \cdot1443927537876335069775341837 .
 \end{split}
\]
Both are squarefree, $1$ modulo $4$, and $>A^2$. Both field indices are therefore 2 in the sense $[\mathcal O_{K_0}:\mathbb Z[\beta]]=2$. All displayed primes avoid $A$ and ramify, and all are good on the indicated model after extension. For the actual $p=5$ witness in §1.36, the prime factors $5,17519,135599$ have valuation one in $D_\beta$ and are prime to $6A$. Their product to the seventeenth power exceeds $A$. Thus $\delta_{K_0}\ge H/34$ for all three examples. In the last case **only a lower bound** is claimed. Two large residual factors in a partial factorization are composite. Their squarefree parts are unnecessary. Formula (122) gives nonisogenous conjugates in all three cases. The sufficient test at the end of §1.36 applies with $C_1=34$, without (55), for all point fields, kernel sizes, phases and mixtures there.

**PROVED-FULL [theorem | unchecked | class].** There is also a direct result on *all* the real examples with the simultaneous phase prescription of the original B5 problem. This one requires no lower bound on the field discriminant and no counting of square factors. Write $I=\sqrt{-1727}$, $i^2=-1$, $s=I\beta$, $K_1=K_0(i,I)$. Let $P=(x,y)$ be a point over any finite extension of $K_1$ on the displayed B5 equation, and use
\[
                u=12x+1,\qquad v=y+x/2,\qquad
                  1728v^2=u^3-3u+2s .
\]
Suppose at every place above the pole associated with $q_j$ the Tate phase of $P$ has distance $\min(j,p-j)/p$ to zero. Then **either**
\[
 \widehat h_{\rm good}(P)+\widehat h_\infty(P)\ge H/48-22,\qquad
                         \widehat h(P)\ge H/512-23,                       \tag{166}
\]
**or** both of the following hold.
\[
 \begin{split}
   u&=I z,\qquad z\in K_0,\qquad
              1728v^2=I(2\beta-3z-1727z^3),\\
   K_1(P)&=K_1(v)\text{ is quadratic over }K_1
                \text{ and dihedral of order eight over }K_0 .            \tag{167}
 \end{split}
\]
Thus (166) always holds for the aligned points of odd relative degree, and over abelian extensions of $K_0$ containing $K_1$. For degree 16 the exception requires the precise dihedral field in (167). The sign choices of the phases can vary independently at the primes.

Here is the proof. Work in a common normal field over $K_0$. For any automorphism $\sigma$ over $K_0$ put $\epsilon=\sigma(s)/s=\pm1$. At a pole over $q_j$ set $r_j=\min(j,p-j)/p$. In valuation units of the lower pole, the shifted coordinate is congruent to $s$ to depth $2p r_j$. To see this, at $s\equiv1$ the Tate abscissa has first terms $z_T/(1-z_T)^2+q_T/z_T(1-q_T/z_T)^{-2}$ with tail of order at least $2p$, where $z_T$ is the uniformizing parameter and $q_T$ the Tate parameter. The orders of the two terms differ for odd $p$. The scale squared of the change with $b_2=1$ is $1$ modulo $q_T$ by comparison of $c_6/c_4$, and the shift has order at least $2p$. At $s\equiv-1$ use $(u,v)\mapsto(-u,iv)$. These are precisely the branch calculations at [Paid 1, line 55](carbon_w20_paid1_qm_x6_arakelov_and_b5_goodplace.md#L55). Alternatively use $1728v^2$ in the displayed equation at the two nodes. Hence
\[
                    u-\epsilon\sigma(u)
\]
vanishes to at least that same depth at **every** such place. The common lower pole is fixed because $\sigma$ fixes $K_0$. If this difference is nonzero, the log weight of the zeros is at least
\[
   \sum_{j=1}^{p-1}\min(j,p-j)\log q_j
   \ \ge\ H\,\frac{p^2}{p^2+p}
          \frac{p^2-1}{4p(p-1)}=H/4 .
\]
This zero count uses both signs together. In particular there is no division by $\beta$ and no denominator supported on its zero set.

At good finite places $\log^+|u|$ is at most twice the formal intersection in log units by §1.5 since its invariant $Z$ there is $u^2$. At an infinite place the same estimate there gives
\[
       \log^+|u|\le\tfrac16\log^+|a|+
                 2(\lambda_\infty(P)+8+3\log^+|1/a|).
\]
The parenthesis is nonnegative. For the difference use the maximum of the two estimates, paying the common first term only once, and bound the maximum of the two nonnegative errors by their sum. The conjugate contributions sum to the original ones by reindexing. This gives
\[
 H/4\le(H+J)/6+4(\widehat h_{\rm good}+\widehat h_\infty)+32+12J+\log2,
             \qquad J\le(\log1728)/2<4 ,
\]
which proves the first bound in (166). For the second, the log-weighted mean of $B_2(j/p)$ is at least $-1/(6p)-1/(12p^2)$. Indeed the weights in binary logs are $p^2+j+t_j$ with $0<t_j<1$. The symmetric mean with weights $p^2+j$ equals the unweighted mean, and $B_2\ge-1/12$. Multiply by $H/2$ for the contribution. For $p\ge5$ we have $1/48-1/(12p)-1/(24p^2)>1/512$. The case $p=3$ in the windows is vacuous by §1.36.

Otherwise every such difference is zero. This implies $u/I\in K_0$. We have $v\ne0$, since a two-torsion point cannot have the prescribed phases of odd order $p$. The extension $K_1/K_0$ is biquadratic by (121) and reality. Its element negating $I$ and fixing $i$ would have to send $v$ to $\pm iv$ if $v$ belonged to $K_1$. Its square would then negate $v$. Thus $[K_1(v):K_1]=2$. The element just described lifts by $v\mapsto iv$, to order four. The element negating $i$ and fixing $I$ lifts by fixing $v$, to order two. It conjugates the first lift to its inverse. This proves (167).

The algebraic exception cannot simply be suppressed. Indeed one can prescribe $u=Iz$ with $z\in K_0$ by weak approximation, requiring $v_{\mathfrak q_j}(z-\beta)=2\min(j,p-j)$ at the indicated poles. Here $I$ is a local unit and $s^2\equiv1$ modulo the full pole power. At such a place this condition forces nonidentity reduction at the node, since the ordinate in the short chart has positive order. In the Tate expansion the order of $u-s$ is the smaller of the two parameter orders unless those orders agree, in which case it is at least $p$. The prescribed order is $<p$, so the phase is as specified. Adjoin $v$ by (167); the order-two case is excluded by the same phases. Varying $z$ gives infinitely many such points of degree at most 16, only finitely many torsion for the fixed curve by Northcott. This is an example of the field and phases in (167), **not** of small canonical height. When (167) holds the only possible nonzero new relative discriminant over $K_1$ is that of the ordinate. Formula (164) tests it at good primes. For instance if that part exceeds $\log2+\eta h(j)$ one obtains the bound in §1.53 with its size guard. At the specified poles the ordinate extension is unramified since the order of $v^2$ is even there.

One can therefore separate four claims about this family. The failure of the original single-coordinate trace floor survives. The two $p=3$ examples and the in-window $p=5$ example satisfy the full diagonal criterion. Formula (166) is an independent positive result on the prescribed phase pattern, including all cases outside (167). For the whole family, (55) in degree two suffices without any point prescription by §1.36. Neither the three examples nor (162) alone proves a proportional field discriminant on the full family.


<a id="price"></a>

### 1.55 What the power argument costs on the compact quaternionic curve

**PROVED-FULL [implication | independent_audit | class].** I confirm the bounded-degree, free-coefficient implication in [QM_PUSH, lines 1489–1575](astra63_w20_trusted_imports_closer2_r3_priced_obs_domino_and_audits.md#L1489-L1575). For clarity about imports, here and in §§1.56–1.57 use the following exact dictionary, with the *listed scope of 383* *(pinned Tier-1 external import)*. These are grants of statements for implications. The comparator declarations in this checkout end in `sorry`.

* TV is [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.truncated_height_inequality], *281–291* *(pinned Tier-1 external import)*.
* EV0 is [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct], *954–1026 and 1048–1053* *(pinned Tier-1 external import)*, with [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.coverage] for existence of an encoding. Effectivity below presumes the actual fixed presentations.
* UV is [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality], *262–299* *(pinned Tier-1 external import)*.
* HA is [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc], *13–64* *(pinned Tier-1 external import)*.

In the notation of that argument, $Y$ is a smooth complete fine base with ample $K_Y$, $B/Y$ an abelian scheme of relative dimension two and $\lambda\simeq K_Y$ on a fixed extension. A fixed symmetric rigidified relatively ample line can be powered to make it relatively very ample. Write $M=L+c\pi^*(3K_Y)$ very ample, $H=h_{3K_Y}$, $\widehat h=\widehat h_L$. The uniform error $|h_M-cH-\widehat h|\le C_0$ follows on the complete total space by telescoping with $[2]$. If the degree of $F=k(y,Q)$ is at most $r$, primitive-element separation in the projective entries of $Q$ and the fixed constants gives
\[
 \delta_F\le C_1(r)(1+H+\widehat h).
\]
Specifically avoid the $\binom r2$ equality planes on the grid $\{0,\ldots,r^2\}$ and use $\delta_F\le\log r+2(r-1)h(\alpha)$ for the chosen primitive element. One can obtain this discriminant bound by using primitive binary minimal polynomials and their discriminants, or directly by the congruence of integral projective coordinates of conjugates. All tuples of multiples are over this **same** field.

Choose $m\ge12(C_1+1)$ with $3\mid m+1$. The $m$-fold relative power is smooth projective with canonical line $\pi_m^*K_Y^{m+1}$, by the determinant of the relative cotangent bundle. Take the unit ideal as boundary (the empty product in `Crossing`), the sum of the $m$ pullbacks of $M$ as the ample error line and $\eta=1/(12c)$. This is a TV application to a single integral power **before** any diagonal is chosen. The count is zero. In EV0 one can take the identity modification, the indicated tensor generating systems for the heights and an empty contact test. This gives one proper exceptional set for a prescribed constant. A fixed multiplier diagonal could lie entirely in the cut.

If a degree-$b$ equation of the cut is nonzero on the fibre and $v=M_y^2$, its nontrivial one-slot restrictions have divisor class $bM_y$. At most $bv$ components occur. For each ordered pair of components at most one multiple of the nontorsion $Q$ takes one to the other by translation, by the density of the cyclic group on the simple surface. Thus one of the first $(bv)^2+1$ translates meets properly, at most $b^2v$ times. A string of $N=(bv)^2+b^2v+3$ multiples would yield more. Equivalently §1.38 applied to a set of multiples and its pair sums gives the variant $N=4b^2v+3$ for $b>0$. Applying the one-slot assertion successively gives an escaping tuple. The entire-fibre failures lie over a finite set by properness of the base curve and openness of the smooth projection of the nonvanishing locus. With EV0 and fixed encoded input this set can be bounded by elimination.

The resulting inequality, suppressing only the additive presentation cost, is
\[
    ((m+1)/3-m/12-C_1)H
                 \ \le\ C_1+mC_0/(12c)
                              +(C_1+mN^2/(12c))\widehat h .
\]
The left coefficient is positive. The finite excluded base set and the bounded remainder can use a Northcott count of **distinct multiples**. This proves the free result. The supplied transfer under a geometric isomorphism uses a genuine simple fibre and a maximal order. With fixed positive integer $h$ clearing the denominator of the inverse fixed polarization, $h^2\det S\ge1$ for the relative polarization matrix, and right multiplication by $S^{-1/2}$ in the two-row matrix space has determinant $1/\det S$. This justifies the Minkowski bound despite arbitrary input polarizations. The map taking the original nontorsion point to its image descends to the compositum of the original field and the image record field, since a nonzero difference of maps between simple isogenous surfaces would be an isogeny. The different bound in §1.1, or (18), then handles the ground lattice. In the bounded-height isogenous variant one may use (3) over the common Hom field. The two-place torsion estimate in §1.38 gives the stated $<2^{14D}$ for surfaces since $2(4+3D)\le14D$, with strict slack in the original factors.

**Where the numerical price would be needed.** With the one-slot improvement the large-height point cost is of order $1+b^4v^2$, with constants depending also on the explicit degree and family parameters. The omitted fibres need a height bound on the *coefficients* of the equation or a separate numerical argument. A Northcott count exponential in their heights is not a polynomial substitute. Neither *TV* *(pinned Tier-1 external import)* nor *EV0* *(pinned Tier-1 external import)* gives the required magnitude bounds. The toric, age, and ambient non-bigness objections do not invalidate the power proof. It uses a big **error** line, gives up the numerical bound and does not imply the needed degree estimate. We can bypass the whole price of these power cuts.

**PROVED-FULL [implication | unchecked | class], direct alternative.** In HA take $n=2$, $b=1$, $\epsilon=1/47$, $F=E=K$, $(x,1-x,-1)$ and $u=1$. The exceptional polynomial is 1. The ratio field has relative degree one, the charge vanishes, the radical is exactly $R_K(x)$ since the last coordinate is a unit, and the tuple height is at least $h(x)$. Thus
\[
         (47/48)h(x)\le R_K(x)+C_0'[K:\mathbb Q](1+\delta_K) .             \tag{168}
\]
Here $C_0'\ge1$ is absolute but unspecified. In particular the argument after (123) gives a **family-level** proportional lower bound for the true quadratic discriminants at large $H$, under HA. It uses only (168) for degree two. For (56) in all degrees it would suffice to prove $C_0'\le\mathscr C$ for the particular choices above, or to price (55) separately as in §§1.19–1.24. Without that estimate the same deduction gives (56) with the factor $C_0'$ absorbed in the **base**, for instance $(2D\lceil C_0'\rceil)^{2^{94}g^{20}}$ by using §1.18 with $\mathscr C=1$ and enlarging the base in $U,V$. The extra powers of $U$ there absorb the factor $C_0'$ in the estimate following (58). This works on every geometric isogeny class in §1.18. No power of the Shimura curve or bound on its exceptional set is needed. The next two subsections give a more general statement, for *all* abelian varieties.


### 1.56 The two Vojta statements on abelian moduli

**PROVED-FULL [implication | unchecked | universal] from UV or TV as indicated.** This is a separate deduction that needs neither the proposed arithmetic estimates (55), (87), (94) nor any quantitative compactification. In particular it allows an independent audit of the qualitative geometry of (160). Write $D=[F:\mathbb Q]$, $s_F(S)=D^{-1}\sum_{w\in S}\log Nw$, and let $A/F$ have dimension $g>0$ and good reduction off $S$. For all $\epsilon,u>0$ we obtain
\[
 \begin{array}{ll}
 {\rm UV:}&
 h_{\rm st}(A)\le(g/2+\epsilon)s_F(S)
            +C(g,\epsilon,u)D^u(1+\delta_F),\\[2pt]
 {\rm TV:}&
 h_{\rm st}(A)\le(g/2+\epsilon)(s_F(S)+\delta_F)
            +C(g,\epsilon,D).
 \end{array}                                                              \tag{169}
\]
Use the two rows independently. In the TV row one may use any fixed upper bound for $D$ in the additive constant. The distinction between coefficient and additive constant is important here.

**On the fine space.** First consider principally polarized dimension $a$ with full symplectic level 15 and a chosen primitive fifteenth root, over the field of the point or any field $K$ carrying that data. Take all components if necessary. We use the standard fine Siegel moduli scheme, its projective Satake compactification and a smooth projective toroidal compactification over fixed number fields. The Hodge determinant $\lambda$ is the pullback of an ample rational line on Satake. These are the usual full-level constructions of Baily–Borel and Faltings–Chai, *Degeneration of Abelian Varieties*, Chapters IV–V. We use the **big** line condition at *UV 288* *(pinned Tier-1 external import)* and *TV 285* *(pinned Tier-1 external import)*. The line need not be ample on the toroidal compactification. In particular this avoids the [boundary-fibre obstruction](carbon_w20_paid3_common_theory_duality_and_bridge_a.md).

The following two geometric bounds suffice.

* For an irreducible positive-dimensional subvariety of the interior, take a smooth projective resolution $X$ of its closure dominating the toroidal image. Let $D_X$ be the reduced inverse boundary, chosen to have strict normal crossings, including all divisors over the boundary and **no** exceptional divisor mapping into the interior. The pulled-back $\lambda$ is big by generic finiteness onto its Satake image. The curvature calculation of §1.50 gives $K_X+D_X-(2/a)\lambda$ pseudoeffective. Here there is no issue of validity of a degenerating projective record. We apply the calculation on the actual fine space. At a general boundary point the normal Poincaré derivative contributes $|z|^{-2}|\log|z||^{-2}$ to the determinant upper bound, while the squared Hodge norm to the power $2/a$ contributes at most $O(|\log|z||^2)$. The removable singularity argument is for this product. The construction involves a resolution in characteristic zero with no claim about its degree.
* On the interior one has $h_{\rm st}\le h_\lambda+O_a(1)$ in product-area normalization. Here is one justification. Use the theta nulls of fixed even level $r=4$ in [Pazuki, Definition 2.6 and Theorem 1.1](https://arxiv.org/abs/0907.1458v2), choosing a symmetric representative over an extension. Its comparison on reduced period matrices gives $h_{\rm st}\le2h_\Theta+O_a(1)$ since the determinant of the reduced imaginary part has a positive lower bound in fixed dimension. Indeed the shortest value on the integral lattice is bounded below by the Siegel fundamental domain conditions and then the lower determinant bound follows by Minkowski. The constant change of Faltings normalization is immaterial here. On a fixed finer level the finitely many characteristics give sections of a power of $\lambda$ after taking a common even power of the nulls to kill the finite multipliers. They have half Hodge weight and extend at the cusps by the expansion in §1.50, or by the usual extension theorem for Siegel modular forms. There is no common zero in the interior by the theta embedding. For a projective system of sections of a line bundle, the image height is at most the line height plus a constant on its domain: use the maximum norm of the sections locally, bounded on the compact complex space and integral outside finitely many primes. Equivalently resolve the base locus and subtract its effective divisor. Thus $2h_\Theta\le h_\lambda+O_a(1)$. The finite cover for this argument does not have to be added to the point field. Both heights are absolute. An alternative adequate for (169) uses the first height estimate of (97) and half weight in §1.50 with an arbitrarily small relative error and a fixed larger level.

Choose $0<\rho<1/a$. The bundle $K_X+D_X-(2/a-\rho)\lambda$ is big for rational $\rho$ by the first bound. Take a nonzero section of a positive multiple, defined over some fixed extension. Away from its support the corresponding height is bounded below by a constant, so
\[
                (2/a-\rho)h_\lambda\le h_{K_X+D_X}+O(1).
\]
Use a positive integral multiple of $\lambda$ as the big error bundle in UV with the tolerance divided by that multiple, for cost $\rho h_\lambda$. This line has the growth of sections required by the definition of `Big` by the generically finite map and the Hilbert polynomial on the image. One can use projective Weil heights by writing each line as a difference of globally generated lines, with integral presentations over a proper model after a modification if necessary. Their multiplicative model norms and continuous infinite norms give the presentation in `Weil`. A model for counting is obtained by taking projective closure and excluding a fixed finite set of primes.

We spell out the field and prime costs. Work on the open where the birational modification of the chosen subvariety is an isomorphism. Let $k'$ be a fixed number field over which the component, the open, the presentation, divisor and comparisons are defined. In UV use both varying fields equal to $K'=Kk'$. The relative point field is then of degree 1 and the relative charge is zero. Use $b=1$. Thus the cut is independent of $K$ and its degree. One has
\[
 [K':\mathbb Q]\le [k':\mathbb Q][K:\mathbb Q],\qquad
                         \delta_{K'}\le\delta_K+\delta_{k'}.
\]
For the discriminant, locally an integral generator of $\mathcal O_{k'_v}$ over $\mathbb Z_p$ has minimal polynomial factoring over the completion of $K$. The local compositum is generated by the same element and its different divides the derivative of its monic factor. This derivative divides the original derivative at that root, since the complementary factor is integral. Sum and use transitivity. This argument covers non-disjoint fields and ramified primes.

Spread all maps and the support containment $D_X\to\partial$ over a fixed localization. At a good prime away from the excluded set the polarized abelian scheme with its level extends over the valuation ring. Indeed the homomorphism and its inverse extend by the Néron property, and the polarization stays principal (extend an ample representative on an abelian scheme after local extension and use invariance of the polarization, or use the abelian-scheme polarization criterion). The prime-to-characteristic torsion marking extends by finite étaleness. The map of the lifted point to the proper moduli compactification then reduces in the interior by separatedness. In particular a specialization in the closure of $D_X$ is impossible there, even if the point reduces to the exceptional locus of the resolution. Thus for the original set $S_K$ containing the bad primes the truncated count is at most $s_K(S_K)+O(1)$, since extension replaces each $\log Nv$ by a sum of residue-degree multiples divided by the new degree. This uses no bound on the multiplicity of contact.

UV gives on the open off its cut
\[
      (2/a-2\rho)h_\lambda\le s_K(S_K)
                     +C[K:\mathbb Q]^u(1+\delta_K).
\]
For TV, use the same fields, a relative degree cap at least $[K:\mathbb Q][k':\mathbb Q]$ bounded in advance, and replace the last term by $\delta_K+C$. Every excluded interior point belongs to a proper closed subset of the original subvariety after shrinking the birational open. Take its finitely many geometric components and repeat the argument, including new fixed fields where needed. Dimension strictly decreases. At dimension zero use the finite set of heights. This gives one bound on the whole interior, with constants depending only on the indicated fixed data. This induction is essential since the cut can contain an entire special subvariety. For UV the entire induction is independent of $[K:\mathbb Q]$. For TV it uses the prescribed degree bound. Choose $\rho$ small to obtain any desired excess over $a/2$.

**Removing level and polarization.** For $A/F$ take $B=Z(A)$, $a=8g$, $K=F(B[15])$, $n=[K:F]\le15^{4a^2}$. This supplies the marking. It is unramified off $S$ and the primes over 15. For the first row of (169), we require that multiplying the discriminant by $D^u$ does not also multiply $s_F(S)$ in the stated coefficient. We therefore apply UV on the level space with **base $F$**, in the following precise variant of the preceding argument.

Use $F'=Fk'$ as the varying base and $K'=KF'$ as the upper field on each fixed component. The relative point field degree is at most $15^{4a^2}$, so fix this as $b$ **before** taking the cut and repeat the same induction. The previous good reduction argument applies on $K'$. Above any $v$ of $F'$ under a prime of $S$ or over 15 (meaning $v$ lies above the chosen ground set), the sum of the count and the relative charge is bounded by
\[
           \frac1{[K':\mathbb Q]}
                        \sum_{w\mid v}\big(1+e(w/v)-1\big)\log Nw
                           =\frac{\log Nv}{[F':\mathbb Q]} .
\]
At all other primes outside the finite model exceptions both terms vanish by unramified base change. Thus this sum costs $\le s_F(S)+O(1)$. The base cost now depends only on $[F':\mathbb Q]^u(1+\delta_{F'})\le C' D^u(1+\delta_F)$ by the compositum estimate. In TV one instead adds the **different** of $K/F$ to the count over $K$. By (2) its part beyond the index minus one contributes at most $\log(n!)$. The further compositum costs at most $\delta_{k'}$ and cannot increase the count above a fixed ground prime. Equivalently,
\[
      \delta_{K'}+s_{K'}(S\cup\{v\mid15\})
                          \le \delta_F+s_F(S)+\log15+\log(n!)+\delta_{k'} .
\]
The argument is valid for a nonminimal ground field too. Divide the resulting bounds by eight using stable duality, and take $1/(2/a-2\rho)<a/2+8\epsilon$. This proves (169). For the first row the support coefficient remains bounded as $D$ grows. The second row retains the coefficient of the different as well but has an unspecified additive dependence on the degree. Neither row alone is the literal [Height conjecture](../../statements_only/statements_only/HeightConjecture.lean#L303-L310).


### 1.57 Reducing all three clauses to one numerical price, with no theta record

**PROVED-FULL [implication | unchecked | universal].** This is the short route to a degree-polynomial result under **UV**. In particular it does not use the long extension in §§1.19–1.33 or §§1.43–1.52. It also isolates the numerical implication needed if an independent estimate for the same cost is found.

For $g\ge1$ suppose an integer $C_g\ge1$ has the following property. In dimensions $a=8,16,\ldots,8g$ consider only principally polarized varieties $B_0/K$ with full level 15 over their **minimal marked moduli field**, geometrically of a single simple type. It suffices to test those arising by the construction just below. Put $s_{K}=s_K(\mathrm{bad}(B_0))$. Require
\[
 \boxed{\qquad
    1+h_{\rm st}(B_0)^+\le C_g(2[K:\mathbb Q])^{1000}
                                          (1+\delta_K+s_K).\qquad}          \tag{170}
\]
The exponent 1000 may be replaced by 1 if using UV. There is no sharp coefficient requirement. Then for **every** $A/F$ of dimension $g$,
\[
        \text{all three assertions with }\quad
          B_*=(2DC_g)^{\,2^{94} g^{20}}\quad\text{hold}.                  \tag{171}
\]
Moreover whenever $C_g\le F_{20}(x_g)(2D)^{1000}$ they hold with the **printed** $B$. These conclusions depend on §1.1 and the determinant and descent argument of §§1.6–1.9, 1.15. In particular the first row of (169) with $u=1$ implies **there exists** such a $C_g$ independent of degree. Consequently under UV the printed assertion holds in each fixed dimension for *all sufficiently large degrees*, and the polynomial with an unspecified dimension multiplier holds in **all** degrees. No effectivity property for the UV constant is assumed. The estimates below apply as well to an upper bound for (170) needed at a single $D$, provided it covers all the corresponding representative fields.

**Minimal fields.** Pass as in §1.29 to the full endomorphism and level-15 field of $A$. Choose one actual simple subvariety of each type, and enlarge its order to a maximal order by the lattice construction there. Denote the resulting representative by $Y$. It has semistable reduction. Use an arbitrary symmetric ground line to form $B=Z(Y)$ with the principal polarization of §1.7. Over a common further field $k$ adjoin all $B[15]$ and mark them by symplectic bases. Thus
\[
 d=[k:\mathbb Q]\le D\, 3^{16g^4}15^{4g^2+256g^2}\le 2^{1100g^4}D .
\]
The bound uses $\sum(\dim Y)^2\le g^2$. The conditions of §1.15 on Hom, semistability and isogenies hold. Use $K$ generated over $\mathbb Q$ by the point of the full-level fine space of $B$ (including the primitive root). The point supplies its abelian variety $B_0/K$ with polarization and level. After extension to $k$ it is isomorphic to the specified marked $B$. In particular $[K:\mathbb Q]\le d$. This does not assert descent of a symmetric principal *line* or a marked endomorphism order on $Y$ to $K$. Neither is needed.

Set $H=1+h_{\rm st}(B)^+$ and $L_Y=\max(1+S_Y,G_Y)$ for the support and maximal single-embedding good-diagonal weight of §1.15 over this $k$. We claim that
\[
         1+\delta_K+s_K\ \le\,
             2^{40}(g+1)^{10}d^3\big(L_Y+\log(2+H)\big).                  \tag{172}
\]
For bad places use the rational primes under the toric support over $k$, of log sum $\le dS_Y$, and the primes dividing 15. Off these primes $B_0$ has potential good reduction and full level prime to the residue characteristic, so has good reduction. A fixed rational prime costs at most its log in $s_K$.

At each rational prime ramifying in $K$ take an absolute inertia element moving the moduli point, and let $\tau$ be its restriction to $k$. Off the same exceptional set the support satisfying (42) costs $\le d^3G_Y$ by (48). If (42) fails, a rational lift $u_0:Y\to Y^\tau$ of the canonical residue identification exists. Use the proof of (57) with a fixed geometric isogeny $f_\tau$ of degree at most $b(Y/k_\tau)$. The specialization of $u_0^{-1}f_\tau$ is integral, so by maximality it is integral on $Y$. Its degree is $\deg f_\tau$ since specialization of $u_0$ has degree one. Thus denominators of $u_0$ divide $\deg f_\tau$, and prime-to-residue-characteristic denominators can be removed by good specialization of torsion. Away from primes dividing $\deg f_\tau$ the lift is an actual isomorphism. Its four copies together with four copies of the inverse dual give an isomorphism $B\to B^\tau$ reducing to the canonical identification. The two polarization maps under this identification agree by specialization injectivity on Hom. The level points agree by injectivity of specialization on 15-torsion, and likewise the roots agree. The two marked moduli points are therefore equal. This contradicts the choice of inertia.

There are at most $d$ chosen degrees. By (3), $[k_\tau:\mathbb Q]\le d^2$ and $h_{\rm st}(Y)\le H$, each has
\[
                 \log\deg f_\tau\le 2^{24}(g+1)^7(d+\log(2+H)).
\]
For instance take logs in (3), then use $\log(14g)\le14g$ and $\max(1,2\log d,H)\le2d(2+H)$. Add the local different excess $\log(d!)\le d^2$ as in (57). This proves (172). The marked field in this proof needs only the moduli point. In particular, no theta basis, first jet or point with positive height is involved in charging the discriminant.

**Polynomial transfer.** Applying (170) and (172), write
\[
             P=2^{42}(g+1)^{10} C_g(2d)^{1003}.
\]
Then $H\le P(L_Y+\log(2+H))$ and $H\le32P^2 L_Y$, by the quadratic inequality at (58). We have
\[
       \log_2(32P^2)\le 2^{23}g^4\log_2(2D)+2\log_2 C_g .
\]
Take $M=2^{24}g^7$, $U=(2DC_g)^M$, $V=U^M$. This gives (43) and $d\le V^{1/16}$. Applying §1.15 yields (1) with $G=V^{3\alpha}$, $T_0=V^\alpha$, $Y_{\rm bound}=V^{3\alpha+6}$, $\alpha=2^{20}(16g)^6$. Hence $4\alpha M^2=2^{94}g^{20}$ proves (171). In particular, for $D\ge C_g$ the base $2D$ and exponent $2^{95}g^{20}$ suffice. More generally, if $C_g\le F_{20}(x_g)(2D)^{1000}$, retain the base $2D$, replace $M$ by $F_{21}(x_g)$, and the last log estimate gives (43) again. Use the comparison (113) to get the archived exponent. Positive dimension was used only after handling the point case of §1.1.

For a *fixed* $g$, the one scalar whose size remains to be verified on this short route can thus be taken to be
\[
 \sup_{B_0/K}\,
   \frac{1+h_{\rm st}(B_0)^+}
        {(2[K:\mathbb Q])^{1000}(1+\delta_K+s_K)}
\]
on the stated marked, geometrically isotypic locus. UV establishes finiteness by (169), and in fact with denominator exponent 1. The stronger denominator is deliberate. Substituting an unspecified finite number into an Ackermann formula as though it were an upper bound would not establish the claim at every $D$. The routes of §§1.33 and 1.52 aim to prove the numerical estimate **on the required fibres** by (112), which is enough even without estimating this supremum on any larger locus.



### 1.58 A separate price for rational Jacobians using the original two probes

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | universal] from VJ's finite obstruction and auxiliary algebra.** There is an independent way to obtain (87) and (94) when the input field is $\mathbb Q$. It bypasses the modifications of the transport and comparison in §§1.23–1.24. This is useful even for a question about arbitrary number fields. The parameter of (121) always has degree **two**, regardless of the degree of the point or of an isogeny. The result also provides a test of the fixed-degree part of the moduli calculation. The grants in this subsection are the **paper** results in the VJ source identified in §1.19, not the comparator stubs and not just termination of its proof search.

In detail use the obstruction at VJ:1354–1420 with its **numerical** sufficient threshold at VJ:2788–2957. In its units the height is $H_o$, and the constants are those of §1.26. Use also the finite Witt ring and derivative calculations VJ:3144–3543 and W:851–954. We give the reduction to those grants, including the bounds on the labels, with no nonstandard fixed-size convention.

Assume (87) fails over $\mathbb Q$. Put $h_0=H/F_2(x+u)$ for the allowed mark height. On line $i$ take a primitive pair and the primitive integral forms of the marks. Write $l_i$ for the least log absolute value of a form on that pair. No value is zero by the test on $y$. Complete a minimizing form to a matrix of determinant one by the two-integer Bézout identity with entries of modulus at most $2e^{h_0}$. The transformed coordinates are nonzero by the same test, of log sizes $l_i$ and at most $h_i+h_0+\log4$. The transformed forms have coefficients of log-plus size at most $2h_0+\log4$. The other form values on the primitive pair have log sizes at least $h_i-h_0-\log2$ by solving the system of the minimizing form and the given one. At a finite place discard all but a maximum contact per line. The total excess discarded is at most $x^3(2h_0+\log2)$ by the pair determinants and primitivity. Thus in (89), with the actual rational primes,
\[
       S-N\ge\sum_i(h_i+l_i)+H/x-4x^3(h_0+1),\qquad S\le2x^3H.
\]
Use only the main patterns of (89), positive integers $g_\nu=\prod_{p\ {\rm in}\ \nu}p^{a_p}$, and $w_\nu=\log(g_\nu)/H$. They are pairwise coprime. Use $b_\nu$ as below (90). With $D_g=\sum_\nu b_\nu w_\nu$ this time there is neither padding nor an ideal class.

Choose positive integers $\mu_i\le e^{\epsilon H}$ and multiply the transformed pairs by them, getting a list $X$ of length $m=2r$. We can ensure that there is no nonzero integral relation of degree $\le L_{\rm el}$ with coefficients bounded by $e^{4cH}$. Indeed if a proposed polynomial vanishes identically in the scalars, undo the unimodular maps on a nonzero multihomogeneous part and put the second coordinate in each pair equal to 1. This gives a nonzero polynomial in $y$ with log coefficient height at most
\[
 4cH+\log\binom{L_{\rm el}+m}{m}+ L_{\rm el}(h_0+\log4)<H/u .
\]
Its degree is below $F_2(x)$. Otherwise the grid exclusion proof of §1.26 works verbatim. Write $w_j=\log|X_j|/H$. The rounding in (89) and the losses in $b_\nu$ now give
\[
 \frac{D_g}{A}\ge\sum_j w_j+\frac{1}{2x},\qquad
 \frac{D_g}{A}\le 2x^3.                                                     \tag{173}
\]
Indeed losses in units of $H$ are bounded by $6x^3(h_0+1)/H+2r\epsilon+(r+1)2x^3/E+2x^3(\epsilon+1/A)<1/(2x)$. In particular there is at least one main pattern.

Record $X$, all $g_\nu$, the quotients $Y_{\nu i}$ for positive exponents, and coefficients $q_\nu$ with
\[
 M_{\nu i}(X)=g_\nu^{e_{\nu i}}Y_{\nu i},\qquad
             \sum_\nu q_\nu \prod_{\mu\ne\nu}g_\mu^{b_\mu}=1,              \tag{174}
\]
where the forms are in the new coordinates. The quotients have log-plus size $\le(x+2)H$. The complementary products have gcd 1, since a prime can divide only one $g_\nu$. Iterating the two-integer identity gives log-plus size at most $s D_g H<LH$ for the coefficients. Include the short rows (64) for the monomials of degree $\le L_{\rm el}$ in $X$. The dual argument for (64) applies because $(x+2)L_{\rm el}<L$ and the number of monomials is at most $L$. As in §1.20 write $t_0=\theta^{kM}$. Give each entry its **own** digits in this base $\theta$, with at most $kw+2$ digits for an entry of log-plus size $\le wH$ (use $\lceil kw\rceil+1$). For the coordinates and divisors take the actual $w_j,w_\nu$. For the quotients and Bézout coefficients $L$ suffices. For the three kinds of row entries take $M-c,M,3L$. The length is $\le kL^{10}<Q$. The target size is at most $\theta\le\exp(2H_o/k)$. In particular $X$ is now linear in its digits with $\theta$ fixed. Put $d_*=\prod_\nu g_\nu^{b_\nu}$, $m_0=t_0d_*$ and $D_0=M+D_g$. The monic digit convention gives
\[
              \deg m_0\le kD_0+L,\qquad
                         \log|m_0(z_*)|\ge D_0H .
\]

For each simulation prime of §1.21 avoiding $\prod g_\nu$ we need just one helper satisfying (174), the row equations and the residue conditions. At most $2x^3 e^{400X_{\rm num}}$ primes are lost, where $X_{\rm num}=nB$ denotes the numerical parameter called $X$ in (59). Choose $\lceil e^{901X_{\rm num}}\rceil$ good primes in the stated intervals. Lift the $g_\nu$ successively to positive integers, matching the old residues modulo $\ell^s$ and imposing 1 modulo the preceding product. In units of $\log\ell$ the new log product is at most $s(2^s-1)<L$. Lift each $X_j$ to a multiple of this product to the power $2E$ with its prescribed residue. This costs at most $2EL+s<L^2$ and gives integral quotients with the prescribed residues. The mark coefficients cost less than 1 in these units. For the new complementary products $P_\nu$ choose $c_\nu$ with $\sum P_\nu c_\nu=1$ as before. Replace arbitrary small residue lifts $q_\nu^0$ by
\[
                   q_\nu^0+(1-\sum P_\mu q_\mu^0)c_\nu .
\]
This costs less than $L^4$ since $\sum b_\nu<L$. Lift $\theta$, the row scalars and the $w'_\beta$ in (64) by residues and compute $v_\beta$ by the equations, costing at most $3skM+L^4$. For every recorded entry choose the higher digits by their residues and the units digit by exact subtraction. This costs less than $k^{20}$ in these units. Thus (65) holds with literal integer labels. In particular no gcd of independently lifted representatives has been assumed to remain one.

For the certificate use the coefficient count of §1.26 with just one pair change for each main pattern, choosing a complement to each selected form and leaving unused pairs unchanged. Its bound with all mark choices was larger. By (173) the derivative $f_\alpha$ evaluated on the independent polynomials $X(Z)$ has
\[
 \deg f_\alpha\le(1+\epsilon)AP\sum_j(kw_j+2)
                           \le kP(D_g-A/(4x)).
\]
For a given pattern substitute $U_i=G^{e_{\nu i}}Y_i+\Delta_i$ in the selected slots, truncate the increments through weight $P$, divide out $G_0^{b_\nu P}$ and substitute the corresponding digit polynomials, with $\Delta_i$ the Witt difference in (174). For zero exponents one can leave the first slot unchanged. On jets of weight $<P$ this gives
\[
             f_\alpha\equiv g_\nu(U)^{b_\nu}L_{\alpha\nu},\qquad
             f_\alpha\equiv d_*(U)L_\alpha,\quad
                       L_\alpha=\sum_\nu q_\nu(U)L_{\alpha\nu}.
\]
Here $U=Z_0^P$. The second identity uses (174) at **every** label, since these $U$ are constant to the stated precision. The first division is a polynomial division by a monomial before digit substitution. The weighted degree before substitution is $\le (2E+2)(m+1)AP$, after it $\le k L^4P$ including the $q_\nu$ since every substituted ring polynomial has degree $\le k L^2$. Energy is $\le (m+1)AsP$ by the ring rule, truncation, and the fact that the removed power has energy zero.

Apply the row correction in §1.21, now with low divisor 1 and high divisor $m_0$. If a derivative is nonzero at the target take $t_0(U)f_\alpha$ and $m_0(U)L_\alpha$. Otherwise use the identity in the derivative ideal and the same polynomial splitting of $T_\alpha$. The two representatives are
\[
        d_*(U)V_0-\sum_\alpha A_\alpha f_\alpha,\qquad
        m_0(U)\left(W'+\sum_\alpha C_\alpha L_\alpha\right).
\]
They have the same jet and a nonzero value at the target. The low remainder has degree $\le(kM+L^3)P$ by linearity of $X$ in its digits at fixed base. Thus the low representative has degree $\le k(D_0-\delta)P$ by (173) and $\deg(d_*V_0)\le(k(D_0-c)+L+2)P$. The high degree is $\le k(C-1)P$ and both energies are $\le CP$ by the preceding bounds and the multiplier estimate of §1.26.

Now use (68)–(72) with these **two** probes and row and column parameters of §1.22. All the probes are integral. The low block at infinity costs at most $(D_0-\delta/2+2/k)TH$ by (69). At the finite places the high block saves at least $(1-5\rho)D_0 TH$ by the value of $m_0$ above. Their sum is at most $-\zeta TH_o$. The two ranks are $b_1$, the row supports are disjoint, and the crude archimedean norm bound is $3TH_o$ in logs. Translation uses the same polynomial rows at the helper and the target, and (72) supplies the required identity and zero at every sufficiently large prime congruent to 1 modulo 4.

For the numerical obstruction at VJ:2788–2957 one can use $M_{\rm thr}=R$ of §1.26. In its notation $U_s=3s^3 2^s$, $\lambda^{-1}=128sW_0$, and $C_{\rm mask}\le2(\kappa+1)/\lambda$. In particular the listed parameters are $<L^{s^{20}}$, including $C_{\dim}\le(32s^2/(\rho\gamma))^{W_0}$ with $\gamma=10^{-4}/(4C_*)$. We have $B>R^{1000}, k>2^{B^4}, Q=k^2$ a power of two, $n=k^{20}>k$ divisible by $Q^2$, and $H_o>2^{X_{\rm num}^2}$. Thus the data contradict the original finite obstruction. This proves the rational instance of (87). Applying the independent proof in §1.27 over $\mathbb Q$ gives the rational instance of (94). In particular **neither** algebraic labels nor the external claim of a numerical value of a relative Vojta constant is required for this implication.


### 1.59 Consequences with the rational obstruction only

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | class].** Here are two uses of §1.58, with quite different prerequisites. They do not use TV, UV, HA, a proof of the numerical value of an unspecified constant, or the algebraic transport of §1.23. All the constants below are explicit. Set
\[
                       Z_g=F_{17}(x_g).
\]
This large bound is on a **moduli degree**, not on the degree $D$ of the point field. In the following assertions the point field, isogeny degree, polarization and heights are unrestricted.

**The line case.** Use (130) with §1.58 and $L=10^6(d_0+1)^2$ for $d_0=[\mathbb Q(t):\mathbb Q]\le Z_g$. This gives
\[
     (47/48)h(t)\le R_{\mathbb Q(t)}(t)+\delta_{\mathbb Q(t)}+F_{19}(L).
                                                                            \tag{175}
\]
In §§1.17–1.18 take $t=j/1728$ or the indicated coarse invariant of the quaternionic representative. Because $F_{19}(L)<F_{20}(x_g)$, (175) and (57)–(58) imply (43) with $M=F_{21}(x_g)$ used in $U,V$. To check the substitution, use the smaller preliminary fields in §1.18, so $d\le ((2D)^{2^{24}g^7})^{g+4}$. After subtracting (58) one has
\[
 H\le 2^{52} F_{19}(L)(2d)^3(L_i+\log(2+H)).
\]
Use the last estimate there with this multiplier and the stable comparison (54) or (4). Two $F_{19}$ steps from $x_g$ cover $F_{19}(L)$ since $L<F_{18}(x_g)$. This fits the enlarged $V$ including the square, the preliminary field degree powers and the numerical comparison factors. Thus all three printed clauses follow by (113) for any mixture of these types and the CM types. This deduction uses the arithmetic steps in §§1.25–1.27, 1.32's adjacent tests, 1.39 and 1.58, **without** the geometric section theorem (152), flags, torsion monodromy or estimates of the degree of a cut on a power.

In particular (175) with $\xi=1728a$ in place of $t$ and **$L=9\,000\,000$** gives, on every member of (121),
\[
          \delta_{K_0}\ge (7/48)H-12-F_{19}(9\,000\,000).                \tag{176}
\]
This uses $1/p+1/2\le5/6$ in §1.36. It is a bound on the actual quadratic field, including after removing the square factors of the polynomial discriminant. Once $H\ge 16(12+F_{19}(9\,000\,000))$ it gives $\delta_{K_0}\ge H/12$. Below that cutoff use (43)'s term 1 with the enlarged $V$. Thus the entire real family, including (167), has the three asserted conclusions under the stated rational paper grants, **with no point hypotheses**. The dependence on those grants for this general discriminant claim must be distinguished from the unconditional three individual computations and (166).

**All simple types by using one product.** In (170) let the minimal marked moduli fields of the representatives have degrees $\le Z_g$. Then the three literal conclusions follow under the rational obstruction, using additionally §§1.43–1.45, 1.49–1.50 with the height part of (97). The following direct calculation does not need §§1.46–1.48, the first-jet part of (97) or any Galois orbit estimate for a growing torsion group. We give this variant to isolate the role of the sharp slope in Height.

Take a single $B_0/K$ in (170) of dimension $a\le8g$, $d_0=[K:\mathbb Q]$. Put
\[
 z=10^6(8g+d_0+2)^2,\quad C=F_3(z),\quad
        H=1+h_{\rm st}(B_0)^+,\quad P=1+\delta_K+s_K .
\]
We claim the weak estimate
\[
                                 H\le F_{19}(z)P.                           \tag{177}
\]
Form the record $w$ of §1.50 and let $E=\mathbb Q(w)$, $d=[E:\mathbb Q]$. A symmetric principal representative need not be defined over $K$. One may use the even power, unique in its class among the indicated powers. More explicitly, choices of symmetric representatives form a torsor under the dual two-torsion, and two choices differ by a line killed by $n$. The theta maps after adjoining the marked torsion and the root have at most $n^{2a}$ conjugates by §1.28. One can also first adjoin a symmetric representative, of class field degree at most $2^{2a}$, realizing its line by rigidification at zero. At good places of odd residue characteristic this step is unramified: the fixed points of inversion on the torsor of representatives of the extended polarization form a finite étale torsor under the dual two-torsion. In detail the component of the relative Picard scheme is a torsor under the dual abelian scheme and inversion there acts by minus on the translation group. Solving the fixed equation étale locally is therefore an equation for multiplication by 2. Alternatively, use the even power and apply (98) directly. The degree and ramification estimates of (157) now give
\[
 d\le F_1(z),\qquad \delta_E+s_E(\mathrm{invalid})\le P+F_2(z).
\]
The same estimates on heights and size hold with $C$ in place of $F_3(X_*)$ and $\gamma=1/100$. Indeed take $H>F_{19}(z)P$ in seeking a contradiction. The allowance for taking conjugates and the corresponding sums of the individual heights fits $C$ as in (158).

Form (158), use (107) with rational tests and no torsion extension, and take the actual ordering on its finite étale cover as in §1.51. This construction through (158) and the subsequent paragraph only needs $H>F_{19}(z)$, exactly as in §1.39. In particular the independent rational tuple $t$ has positive length $r$ and the corresponding $T$ occurs among the coefficients of (158). Now take **one** geometric image $Z$ of the ordered list of all $d$ records together on the chosen component. It has dimension exactly $r$, since from these records one recovers $T$ and the extension over $T$ is finite. Use the Segre product of all $A_0$ as $A$, the Segre product of the origins as $L$ and simultaneous validity as $U$. Then
\[
              h_A\le CH,\qquad h_L\ge d((H-1)/2-H/100).
\]
The geometric hypothesis (151) holds for $q=4/(ad)$. On the open each of the $d$ period maps is available and their **product** is generically immersive by the finite fibres property in §1.50. Apply the curvature proof there to the sum of the Kähler forms. The holomorphic sectional curvature is at most $-2/(ad)$, since $\sum h_i^2\ge(\sum h_i)^2/d$ for the squared lengths in the factors. The bisectional estimate is unchanged. The squared norm on the product of determinant Hodge lines grows by at most $O((1+|\log|z'||)^{ad})$ in a boundary parameter $z'$. Thus the same removable-singularity proof works with coefficient $2/(ad)$. Use a common modification of the graphs, with reduced inverse union of boundaries, disjoint from the inverse image of $U$ by (154) applied to each factor. The origin comparisons add. This proves the claim about (151) without descending a Hodge line under a finite quotient.

Take $k_1=1+ad C^4$, $l_1=4C^4$ in (152), and use (144) on the full space only, with the rational prefix $T$ and no other prefixes. Here are the size and index details of the comparison.

* The equations for the ordered list are the same as those at (158). Project the whole list instead of a single factor to give the integral locus on the chosen geometric component. Forming Segre coordinates uses at most a product of the previous sizes. The initial dimensions, constants $k_1,l_1$ and tests fit $w_0=F_4(z)$. In the notation of (107) the graph description, factor choice, validity tests and simultaneous record have size at most $F_4(w_j)$ by the eliminations of §§1.32, 1.43. The functions in (152) and the change-of-volume determinant are then bounded by $b=F_8(w_j)$, including the lists of every coordinate and of the tests for reduced validity. Start the full-space comparison of §§1.44–1.45 at this $b$ and take $x=F_9(b)$, $u=u_j$. The resulting bounds are $\le F_7(b)(1+\epsilon_j H)$ for errors and coefficients in that comparison. This uses fewer than ten extra $F_3$ operations on the bounded section data to pass to primitive equations, include conjugates and take norms of the nonzero tests to the $T$-space. Thus $F_{11}(x)<w_{j+1}$, and (108) with these choices follows by the same two loops, since $x<W$ and $H>F_{19}(z)$. In particular the normalized errors in (142), (144) and the change of basis together are $<H/(100a)$, allowing a factor $100(C+1)^2$. The sole arithmetic inequality used for (144) has ground field $\mathbb Q$.
* For the loss in (159) take 1 at every ordinary rational prime under an invalid reduction in $E$ **or** ramified anywhere in $E$, and 0 at the other ordinary primes. Indeed at the latter primes all the conjugate records are unramified simultaneously. The compositum of unramified extensions of a local field is unramified. The tests of §1.44 therefore put all the generators of the joint record in the geometric extension with integral value group. The residual validity tests hold on every factor. The last paragraph of §1.45 gives zero loss for this single top wedge. At excluded places use just the logarithmic estimate as there. The total ordinary loss is at most $d(\delta_E+s_E(\mathrm{invalid}))$ because each rational prime used contributes at least $\log p/d$ to one of the two terms. This is the deliberate price of avoiding subspace comparisons. It is too large for a sharp Height slope.

The upper bound of (144), applied to the volume basis from (152) by (142), and the lower bound just proved give
\[
 \frac Hx+\frac H{100a}\ \ge\,
      \frac4{ad}(1-1/k_1)d((H-1)/2-H/100)
         -\frac{(r+1)CH}{k_1}
         -d(P+F_2(z))-\frac H{100a}.
\]
This is impossible since $r\le C$ and $d(P+F_2(z))<H/(100a)$. This proves (177). As $d_0\le Z_g$, $z<F_{18}(x_g)$ and $F_{19}(z)<F_{20}(x_g)$. Apply (170)–(172) on precisely these fields. This proves the second assertion.

The two applications of the rational obstruction have different scopes. The first is enough for every degree-two example of (121) with arbitrary ambient factors satisfying the indicated tests. The second allows **all types** subject only to the marked moduli degree condition. For any input already having a full-level principally polarized source of given absolute degree, the relevant degree for (177) is that of its presentation, or the smaller minimal marked degree. In applying (172) to transport the result one must still use the maximal-order representatives or supply the liftability argument separately. None of these assertions turns a function of growing moduli degree such as $F_{19}(z)$ into a polynomial in $D$.


### 1.60 Fixed theta level and the price of the marked field

**Bucket 2 · CONDITIONAL-PREPRINT for the application.** The auxiliary argument below can be checked separately under its explicit hypotheses.

**CONDITIONAL [implication | unchecked | universal].** The following replacement works in §§1.51, 1.52 and the second half of §1.59. Use the ordinary theta-null theorem, with no first-jet comparison and no assertion about nonzero sections evaluated at general nontorsion points. In particular the nominal level $n$ of the equation record can be reduced to **16** in arbitrary dimension.

Let $B$ be principally polarized of dimension $a\ge1$ and $H=1+h_{\rm st}(B)^+$. Use $n=r^2$, $r$ even, $r\ge 2$. In one complex period basis let $F^n_j(z)$ denote the series in §1.28 with $l\equiv j\bmod n$. The associated projective system is algebraic over $\overline{\mathbb Q}$. For clarity, choose the level using this symplectic basis, fix a symmetric representative of the principal polarization, and use its $n$th power. Changing a symmetric representative does not change this power. The series have the prescribed projective action of the marked torsion by their transformation rule. The algebraic eigenbasis and centralizer argument in the first paragraph of the metric calculation in §1.28 now apply. Thus even a change of the projective basis preserving this action contributes just a shift and roots of unity to the coordinates. It is enough to do the comparison at one embedding, because the resulting linear maps between the projective vectors will have algebraic coefficients. We do not choose a new height normalization at each complex place.

Write $h$ for projective sup height. At the origin put $z_n=[F^n_j(0)]$. We have
\[
 \tfrac12h_{\rm st}(B)-C(a,r)
 \ \le\ h(z_n)\ \le\,
 \tfrac12h_{\rm st}(B)+ C(a,r)\log(2+H),\qquad
                   C(a,r)=2^{12}(a+1)^4 r^{2a+2}.                       \tag{178}
\]
Here is the normalization check. [Pazuki, *Theta height and Faltings height*, v2](https://arxiv.org/abs/0907.1458v2), Thm 1.1, §2.2, Def. 2.6 and pp. 9–10, uses the Deligne height $h_{\rm D}$ and Euclidean projective height of the $r^{2a}$ theta constants of characteristics $(b/r,c/r)$. For $0\le b_i,c_i<r$ these are the entries
\[
             \sum_{v\bmod r}\zeta_{r^2}^{(b+rv)^tc} F^n_{b+rv}(0).
\]
Indeed in the defining series write the summation vector after scaling as $b+rl$ and group $l$ modulo $r$. The inverse sum uses the conjugate phases and common scalar $r^{-a}$. Projectively this scalar is immaterial. The absolute difference between the two sup heights is at most $a\log r$, by integral matrix entries of archimedean modulus one in both directions. Converting the first vector to Euclidean height adds at most $a\log r$.

The theorem bounds the remaining difference from
\[
             \tfrac12 h_{\rm D}(B)+\tfrac14
                           \operatorname{mean}_\sigma\log\det Y_\sigma
\]
in absolute value by $10(a+1)^3 r^{2a}\log(2r)$, using its displayed $m(r,a), M(r,a)$, where $Y_\sigma$ is the reduced imaginary part. We have $\det Y_\sigma\ge(4a)^{-a}$ by the first paragraph of the archimedean argument in §1.28. For the upper estimate $\det Y_\sigma\le(a/\rho_\sigma^2)^a$ by the inscribed cube bound on the real period sublattice with Gram matrix $Y_\sigma^{-1}$. The mean of $\rho_\sigma^{-2}$ is at most $100(a+1)^2 H$ by §1.6. Jensen thus suffices. Combining these estimates with $h_{\rm D}-h_{\rm st}=(a/2)\log\pi$ proves (178).

For a labelled point $P$ of order dividing $M$ write $z(P)=(X+\tau Y)/M$ in this basis with integral $X,Y$. One has the explicit projective equality
\[
 [F^n_j(z(P))]_j=
 \left[
   \sum_{\substack{l\bmod nM\\ l\equiv j\bmod n}}
      \zeta_M^{\,l^t X}\, F^{nM^2}_{Ml+nY}(0)
 \right]_j.                                                                \tag{179}
\]
Indeed complete the square using
\[
 \frac{(Ml+nY)^t\tau(Ml+nY)}{nM^2}
       =\frac{l^t\tau l}n +2\frac{l^t\tau Y}{M}
                                 +\frac{nY^t\tau Y}{M^2}.
\]
The last term is common. A class modulo $nM$ maps bijectively to its entire class modulo $nM^2$ under the affine change. The phases are constant on the first class. Each row of (179) has $M^a$ terms, so
\[
                 h(\varphi(P))\le h(z_{nM^2})+a\log M .                   \tag{180}
\]
This calculation needs no arithmetic bound for a modular transformation matrix of a reduced basis at another place. If desired an embedding translated by a $2n$-torsion point can be used in (180) by replacing $M$ by $2nM$. Choose the unshifted system for the lower bound in (178).

Take $r=4$, $n=16$, $\Delta=(2a)!(48)^{2a}$, $M=M_0=192(\Delta+1)$ as in §1.29. Use the following inputs for the short route.

1. The upper bounds for all labels in (101) follow from (178)–(180) at $rM_0$. The lower bound for the origin, at $r=4$, is at least $(H-1)/2-C(a,4)$ by (178) and nonnegativity of projective height. The new errors and linear multipliers fit $F_1(x_g)$ already. In (156) they fit the required relative errors since the thresholds there contain $N$ too. All the equation-degree and conormal arguments of §1.29 only require very ampleness, $n$ even, $n\mid M_0$ and $M_0^2>\Delta^2$. The same is true for the good-fibre tests in §1.50. The geometric comparison of that section uses only the weight of the theta vector and the level.
2. At good places off $M_0$, after extension if necessary, use the abelian scheme and a rigidified extension of the symmetric principal line. A line on the generic fibre extends on the regular scheme by divisor closure, uniquely after rigidification up to unique isomorphism, since the special fibre is integral. The polarization extends and stays principal. The finite order lifts of the level action on the $n$th power preserve the section lattice. In fact an isomorphism over the generic fibre differs from an integral line isomorphism by a scalar, since the two extensions differ by a vertical divisor. Its vertical order has to vanish because its iterate is the identity and translation preserves the special fibre. The diagonal projections are integral as $n$ is a unit, and the shifts permute the eigenlines transitively. Scaling a generator of one such line and using its translates gives a basis of the whole lattice, with the prescribed projective map. This proves precisely the good-place part of (98) used in (102) and (157). Base change of sections follows from higher cohomology vanishing. There is no need here for the full bad-place jet assertion of §1.28.
3. A marked principally polarized variety with full level 15 over $K$ can be given this record over an extension of degree $\le 2^{2a} M_0^{4a^2}n^{2a+1}$, unramified away from $M_0$ and the bad primes. Indeed the line choice is covered by the étale torsor in §1.59. After adjoining level $M_0$ and the primitive root the residual projective ambiguity is $n$-torsion. Inertia at a remaining good prime would change a projective basis by translation. The integral immersion just proved shows at the origin that this translation reduces to zero, so is zero. This is exactly the comparison of the two projective maps in (102).

In particular one can combine the price calculation of §1.52 with the marked field in §1.57 in **two separate steps**. First take any principally polarized dimension $a\le8g$ over a degree-$d_0$ field $K$ with full level 15. Set $P=1+\delta_K+s_K$. The field $E$ of the projective record constructed above satisfies
\[
  [E:\mathbb Q]\le F_1(x_g)d_0,\qquad
           1+\delta_E+s_E(\mathrm{invalid})\le F_3(x_g)P .
\]
For the latter inequality take the common level extension $K'/K$ just described. Apply the estimate for the relative different in (2) to the sum of the different and the lifted support, as in (157). This bounds $\delta_{K'}+s_{K'}(\mathrm{invalid})$ by $\delta_K+s_K+F_2(x_g)$. To pass from $K'$ to $E$, invalidity of the reduced polynomial tests persists under residue field extension outside the explicitly excluded characteristics. At each remaining invalid prime the loss of normalized support on passage up is at most the relative different, by the calculation at (130). Hence $\delta_E+s_E(\mathrm{invalid})\le\delta_{K'}+s_{K'}(\mathrm{invalid})$ with an allowance $F_2(x_g)$ for the exclusions. Neither the degree of $K'/E$ nor a ramification condition on the original point field is needed. One can also apply (94) over $K'$ directly.

Consequently the argument of §1.52, using (94) and the geometric tests but **before** any use of (42), gives
\[
               1+h_{\rm st}(B)^+
                   \le F_{19}(x_g)(2d_0)^{1000}(1+\delta_K+s_K).         \tag{181}
\]
Indeed supposing the reverse strict inequality in (181) gives all of (108) on this extension. The two loops of (107) fit $F_{18}(x_g)$, the new field and different factors are at most $F_3(x_g)^{1002}$, and $P_E<H/(10a)$ in the contradiction at (161). The calculation uses the actual entry heights and the one full prefix over the extension. In particular $d_0$ is outside all $F_j$ arguments. Next apply **only** the geometric and numerical implications of §1.57, with $C_g=F_{19}(x_g)$. This gives the proposed printed polynomial for all three assertions. It separates the quantitative height problem for principally polarized varieties from the treatment of unbounded kernels, bad reduction over the ground field and the absence of a generating point in the gap assertion. Formula (181) still depends on the new number-field arithmetic argument and the bounded-section comparison. It is not an inference from the unspecified UV constant.


### 1.61 A near-maximal discriminant for the real family from two rational coordinates

**Bucket 2 · CONDITIONAL-PREPRINT.** The arithmetic application below is conditional. Independent implications and corrections retain their stated scope.

**CONDITIONAL [implication | unchecked | class] using only (87) over $\mathbb Q$.** There is a shorter and quantitatively stronger answer to the question in §1.54 about the *whole* family. This gives another test of the new arithmetic input. It uses §1.58 or the rational case of §1.26. No algebraic labels, nonseparated Jacobians, height of an abelian moduli space, field-discriminant comparison for varying ground fields, or hypothesis on a point is used to obtain the discriminant estimate.

For (121), let $p$ be as there, $K_0=\mathbb Q(\beta)$ and $z\ge10^6$ an integer. Then
\[
 \boxed{\quad H\ge F_{12}(z)\quad\Longrightarrow\quad
           \delta_{K_0}\ge(1-1/p-1/z)H-9 .\quad}                          \tag{182}
\]
In particular $\delta_{K_0}/H\to1$ along the family by (122). The logarithmic size $H$ here is that of $A$, **before** any point or field extension is chosen. With $z=10^6$, (182), (48) and the bounded remainder prove all three clauses with (56) using $F_{13}(10^6)$ instead of $\mathscr C$ and the comparison (113). These constants also allow arbitrary products of these types with the bounded and local classes of §1.15. The conclusion covers the dihedral alternative (167). Equation (182) is stronger than the positive lower fraction needed for this application.

**Two rational numbers.** Write
\[
  \prod_i(x_i+Iy_i)^p=W+IZ,\quad A=W^2+bZ^2,\quad X=e(W^2-bZ^2),
  \qquad e=\pm1 .
\]
Thus $WZ\ne0$ and $(W,bZ)=1$ by the prime restrictions and (122). Put
\[
   u_0=1728 W^2,\quad v_0=1728 bZ^2,\quad
   Q_0=(u_0+e)(v_0-e)=bD_\beta/4.
\]
The two factors of $Q_0$ are coprime. Indeed a common prime would divide $1728A$, cannot divide 6, and at that prime $1728X+2=e(u_0-v_0)+2$ would vanish. Now take
\[
  x=\frac{u_0}{u_0+v_0},\qquad y=\frac{u_0+e}{u_0+v_0},\qquad
            R=\frac{y(1-x)}{x(1-y)}
                     =\frac{(u_0+e)v_0}{u_0(v_0-e)}.
\]
Both $x,y$ are in $(0,1)$ with $|x-y|=(1728A)^{-1}$. The gcd in the last fraction is exactly 1728. Its **reduced** numerator minus denominator equals $e A$. We have
\[
 \begin{split}
 h(x)&=H,\qquad
 2\log|WZ|+\log(1728b)\le h(R)\le 2H+\log 3456,\\
 N(x)&\le \log|WZ|+\log b+H/p\ \le H+\log b+H/p,\\
 N(x,R)&\le \log|WZ|+\log b+H/p+\log\operatorname{rad}(Q_0)\\
       &\le h(R)+H/p+\delta_{K_0}+9 .                                     \tag{183}
 \end{split}
\]
Here $N$ is the weight of the **union** of finite contacts with $0,1,\infty$. For the last line use $\operatorname{rad}(Q_0)^2\le Q_0\,\operatorname{sqf}(Q_0)$ where $\operatorname{sqf}$ retains primes of odd order. Since $K_0=\mathbb Q(\sqrt{D_\beta})$, $\operatorname{sqf}(Q_0)\le b|\operatorname{Disc}K_0|$. Also $Q_0\le 2\cdot1728^2 b W^2 Z^2$. These prove (183), including when one of $|W|,|Z|$ is small. The growth of $h(R)$ cancels with the same term in the radical estimate. Estimating the two radicals separately would lose the needed gain.

If $(x,R)$ passes $(F_2(z),F_8(z))$ at scale $H$, use (87) with these two triples of marks, size $z$ and $u=F_8(z)$. Its height threshold is met since $F_{12}(z)>2^{1000} F_2(z+F_8(z))$. Together with (183) this proves (182). We prove next that a failure of the test is impossible. The following elementary observation about the windows is useful:
\[
                      H<p^4,\qquad H\ge F_{12}(z)\Longrightarrow p>F_5(z).
\]

**The small relation creates an extra contact.** Put $D'=F_2(z)$, $c=F_5(z)$ and $u=F_8(z)$. Suppose a nonzero polynomial of degree $\le D'$ and affine coefficient height $\le H/u$ vanishes at $(x,R)$. Clear denominators and take primitive integer coefficients, of modulus $\le e^{H/u}$. Replace the second variable by $Y(1-X)/(X(1-Y))$ and clear by $(X(1-Y))^{D'}$. The result is nonzero by dominance, of degree at most $3D'$ since a monomial $X^a R^j$ contributes degree at most $a+2D'$. Remove all powers of $Y-X$. The remaining polynomial $P(X,Y)$ still vanishes at $(x,y)$ and $P_0(X)=P(X,X)$ is nonzero. Its degree is $\le 3D'$. The log of the coefficient sum of $P$ is at most $2H/u$. Indeed expanding the substitution costs at most $3D'\log2+2\log(D'+1)$, and in division by $Y-X$ each new coefficient is a sum of at most $3D'+1$ old ones by synthetic division. Even $(3D'+1)^3$ in log units covers all divisions. With the height hypothesis this is less than $H/u$.

The rational root theorem excludes $P_0(x)=0$ since the denominator $A$ of $x$ exceeds the coefficient maximum. Yet
\[
             0<|P_0(x)|\le 3D' e^{2H/u}|x-y|\le e^{-3H/4}.
\]
Thus $P_0$ has a root $\alpha$ with $|x-\alpha|\le e^{-H/(4D')}$. The integer leading coefficient has absolute value at least one. Let $G$ be the primitive squarefree polynomial on the distinct roots other than 0 and 1, with $m=\deg G$ and $G=1$ allowed. Its coefficient height is at most $3H/u$ by the factor bound of §1.43. Write $N_+$ for all finite contacts of $x$ with $\{0,1,\infty\}$ and these $m$ roots, counted over $\mathbb Q$ by the primitive homogeneous equation for the union. Then
\[
                  N_+\le (m+1)H+H/p-H/(8D')+5H/u+\log b .                \tag{184}
\]
In fact the extra primes divide the nonzero integer $A^m G(W^2/A)$. Its log modulus is at most $mH+5H/u$. If $\alpha\notin\{0,1\}$ subtract $H/(4D')$ from this upper bound, since one linear factor is that small at infinity and the leading coefficient times the product of $\max(1,|\alpha'|)$ over the other roots is at most the coefficient sum by Jensen. The factor $2^m$ for evaluating the other linear factors is allowed. If $\alpha=0$ or 1, instead $|WZ|\le A e^{-H/(8D')}$ from $x$ or $1-x$. Use the first bound for $N(x)$ in (183). This proves (184) in all cases.

**Only the separated rational estimate is needed.** The univariate polynomial step in §1.27, applied to these $m+3$ marks, gives
\[
                          (m+1)H\le N_+ + H/c .                            \tag{185}
\]
Here are direct size details so that no part of the Jacobian theorem needs to be granted for (185). Iterate the monic polynomial on the currently nonsplit roots, adjoining the branch values and carrying the images of all marks to the next set. Denote the composite by $T$ and the final split set by $S$. There are at most $3D'$ steps since the nonsplit count strictly decreases. The reduced preimage contains the original marks and has cardinality $2+\deg T\,(|S|-2)$ by Riemann–Hurwitz. All polynomial sizes, degree bounds, counts and total multipliers of $1+3H/u$ in the bounds on coefficient heights and exceptional primes are at most $c$. To see this, at each step use the univariate factor bound, the resultants for the images and critical values and squarefree parts, composition and the linear coefficient-height rules of §1.25. One step costs fewer than 100 applications of $F_0$ on the current size. A starting size $(3D'+10)^5$, the loop of length $3D'$ and the last preimage and coefficient tests fit $F_5(z)$. In particular the primes where the homogeneous reduction of $T$ or the factorization of the preimage fails are covered by this bound, using the nonzero coefficients, denominators and resultants. Extra preimages of cardinality $j$ cost at most $jH+c(1+3H/u)$ in finite weight by their homogeneous product over $\mathbb Q$. The height of $T(x)$ differs from $\deg T\cdot H$ by at most $c(1+3H/u)$ by the leading-term estimate of §1.27.

Apply (87) with just this split set, size and precision parameters $x'=u'=c^4$. We have
\[
  c(1+3H/u)<H/F_2(2c^4),\qquad 2^{1000} F_2(2c^4)<H,\qquad
                H/2\le h(T(x))\le c^4 H.
\]
The rational number $T(x)$ passes the required test by the root-height inequality, since $H/c^4+\log(1+F_2(c^4))<H/2$. Thus it also avoids all marks. Subtracting the extra-preimage cost and using $j=\deg T\,(|S|-2)-(m+1)$ proves (185), since $H/c^4+(c+3)c(1+3H/u)<H/c$. Now (184) contradicts (185) by $p>c$ and $c>100D'$. This finishes (182).

The large-degree term in this argument is confined to a rational auxiliary polynomial. The height parameter $H$ has no field-degree dependence at this step. In particular the argument does not require a squarefree-value conjecture about a polynomial of degree tending to infinity with $p$.


**A separate asymptotic assertion [implication | unchecked | class] from TV alone.** Under TV of §1.55 the same limit $\delta_{K_0}/H\to1$ holds without a numerical threshold. Apply it over $\mathbb Q$ in degree one to $\mathbb P^1\times\mathbb P^1$ with the three fixed vertical and three fixed horizontal lines. This is a simple crossings divisor, $K+D$ has class $(1,1)$ and the count on the integral product model is exactly $N(x,R)$ outside a fixed set. As $h(x)+h(R)\le3H+O(1)$, any prescribed positive loss proportional to $H$ can be used. The cut is contained on the affine patch in the zero set of a fixed nonzero polynomial, over $\mathbb Q$ by taking conjugates. On that cut the substitution above gives a **fixed** polynomial $P_0$, hence fixed extra marks. Rational zeros of $P_0$ have bounded height. For all other points of the cut the calculation of (184) gives a loss at least $H/(8D')$ with fixed $D'$ and additive $O(1)$, unless the cut has no such points. Apply TV to the line with this reduced divisor of degree $m+3$, using the ample line $\mathcal O(1)$ and tolerance $1/(32D')$. The possible additional cut on the line is finite and the count is $N_++O(1)$ after spreading out. Thus $p\to\infty$ rules out the original cut. The resulting off-cut estimate and (183) give the limit by making the tolerance arbitrarily small. This uses the order of quantifiers in TV twice. It does not bound the exceptional finite range in (182).


<a id="kernel-tests"></a>

### 1.62 The absolute gap with one varying elliptic axis

**PROVED-FULL [theorem | unchecked | class].** In §1.12 the comparison of heights can be dropped for two distinct non-CM classes of multiplicity one. It can also be dropped in two larger cases, including one with **arbitrary CM part and no index hypothesis**. The following statement concerns the whole of `HeightGap` only. It makes no inference from an absolute lower bound to the other two clauses.

Let $g>0$ and use the original $U,V$ of §1.2. Take a common field $k/F$, $d=[k:\mathbb Q]\le U^{g+4}$ carrying all the Hom identifications and endomorphisms as in §1.12 and, when needed, the sources and actions of §1.3 for the maximal CM part. Such a field can always be used by taking actual subvarieties over the full endomorphism field of $A$, then adjoining the marked CM models and their Hom field. Indeed $D3^{16g^4}$ bounds the first degree and $3^{4g^4}2^g15^{4g^2}3^{16g^4}$ suffices for the further factors, by the two containments in §1.3 and the full homology rank bound. There is no semistability condition in the proof except for the last local observation. Use (A5) or (A5+) for **each actual $k$-isogenous elliptic representative of the non-CM types**, evaluated over $k$, so (5) or (38) holds there. This includes integral $j$, and more generally at most $U-1$ pole places per type over $k$ with unrestricted orders. Assume one of the following.

1. There are two geometrically distinct non-CM elliptic types and no others. One type has multiplicity one and representatives of these types over $k$ satisfy $1+h(j_2)\le V(1+h(j_1))$, the first being the single type. The second multiplicity is arbitrary. In particular, if both multiplicities are one, label them in order of decreasing height. There is **no** lower bound required on the height of the second type.
2. There is one non-CM elliptic type of multiplicity one and all other simple types are CM of arbitrary dimensions, multiplicities and orders. Use the CM input of §1.3.

Set $\vartheta=2^{12}g^5$. Then the gap and all counts hold with
\[
                               B=V^{4\vartheta}.                             \tag{186}
\]
In particular, together with §§1.3 and 1.12 this covers every geometrically elliptic product surface with integral invariants, with arbitrary polarizations and isogenies, for this clause. Comparing (186) with the printed bound uses only the elementary growth in §1.25.

**A graph on the cyclic closure.** For any $k$-subquotient take its flag with simple quotients. Each CM quotient has both the point gap denominator and the torsion bound at most $(2d)^{2684354560g^{10}}$, by the all-CM result on its own field. For a gap on an actual CM subvariety use the restriction of the original line. The elliptic torsion bound is $V^9$. Their product over any flag is at most $V^\vartheta$, since
\[
       2684354560g^{10}(g+5)/M=160(g+5)g^3,\qquad M=2^{24}g^7 .
\]
For a nontorsion point $P$ let $B'$ be its connected cyclic closure. Some $1\le r\le V^\vartheta$ makes $rP$ dense under multiples there. A pure CM closure uses the preceding gap. A closure with just one non-CM type and no CM factor uses (36) **on that closure**, with the one-type ratio equal to 1, or the height comparison of §1.12. The same proof with (38) is valid. Thus suppose both the first elliptic and a complementary type occur.

Write $E\hookrightarrow B'$ for the actual first elliptic subvariety and $C$ for the actual complementary subvariety. They are over $k$ by the idempotents. Put $T=E\cap C$ with invariant factors $(m,N)$, $m\mid N$, allowing 1. Then $E[m]\subset C$ as Galois modules, since $T[m]$ already has $m^2$ elements. The quotient $E'=B'/C=E/T$ is over $k$. Under addition the polarization on $B'$ pulls back to a product, and on $E$ its degree $a$ is divisible by $N$, since $(t,-t)$ is in the polarization kernel for all $t\in T$. Hence
\[
      \widehat h_{E'}(\operatorname{pr} Q)\le m h_A(Q)\qquad(Q\in B').
                                                                            \tag{187}
\]
Indeed the pullback on the first axis has degree $mN$ and on the complement is zero. This proof uses no estimate of $N$.

**One other non-CM type.** Set $T_E=1+h(j(E))$, $T'=1+h(j(E'))$. In (33) take $E$ and the specified representative of the second type. For the simultaneous closed order, every element whose second projection vanishes acts as zero on the rational Tate spaces of $C$, and hence on their actual lattices. To see this, use any fixed rational isogeny to identify the representation with copies of the second one. Conjugation by that isogeny is continuous, even at primes dividing its degree. Consequently the first projection of this kernel acts as zero on $E[m]$. The same conclusion holds modulo $m$ for the projection kernel of the order enlarged by $q\mathcal A$ provided $q$ is a sufficiently divisible multiple of $m$. Explicitly one may take $q=m\deg(f)$ with $f:C\to E_2^{\dim C}$ an isogeny over $k$. If the second projection of the original element is a multiple of $q$, conjugation and a scalar reverse make the action on $C$ a multiple of $m$. The added first projection is also zero on $E[m]$. Thus
\[
          m^4\ \le\ [\mathcal A:\mathcal O_q],\qquad
          m\le V\max(T_E,1+h(j_2))\le V^3 T'.                             \tag{188}
\]
Use (33) with $s=2$ and the comparison of $k$-isogenous representatives in §1.12. The level $q$ in (33) is arbitrary. This avoids a lattice identification modulo a prime dividing the unknown isogeny.

**Any CM complement.** Let $f:C\to C_0$ have degree $c\le V$, where $C_0$ is the corresponding product of the marked maximal-order models of §1.3 with the multiplicities in $C$. Apply (3) with source $C_0$, of stable height $\le gU$, and use the common Hom property. Put
\[
                     J=c\prod_j \Delta_j\le V^2 .
\]
We claim for the one elliptic order at level $m$ that
\[
         [M_2(\widehat{\mathbb Z}):\mathcal O_m]\ge (m/J^2)^2,
                     \qquad m\le J^2 V T_E\le V^6 T'.                    \tag{189}
\]
The second assertion follows from the first by (33) for $s=1$. Abelian image **alone** is not the index calculation.

Fix $\ell^h\parallel m$. Use the integers $\mathcal R$ of a finite local splitting field of the CM algebras and normalize valuations by $v(\ell)=1$. The marked product Tate module admits an integral map to a direct sum of one-dimensional character lattices with inverse denominators dividing $\prod\Delta_j$. Indeed on a simple maximal-order source its Tate lattice is free of rank one locally over the product of the local maximal orders, by its rational rank one and torsion-freeness. The action of $G_k$ commutes with this order. Evaluate a basis in the embeddings of each CM field. The square of its determinant is the discriminant up to a unit. The adjugate therefore gives the asserted, deliberately weaker denominator even at ramified primes. Use a block diagonal map for repetitions. Composition with $T_\ell f$ has a left inverse after multiplication by $J$, by the scalar reverse.

Lift the injection $E[\ell^h]\hookrightarrow C[\ell^h]$ to a matrix on the two free Tate bases. It has integral left inverse: reduction modulo $\ell$ has rank two by the restriction to $\ell$-torsion. After the composition just described let its matrix be $D$. There is an integral $L$ with $LD=J I_2$. By Cauchy–Binet some two rows $D_0$ have determinant of valuation $\le2v(J)$. For every $\sigma\in G_k$,
\[
 D_0\rho_E(\sigma)\equiv
    \operatorname{diag}(\chi_1(\sigma),\chi_2(\sigma))D_0
                                            \pmod{\ell^h\mathcal R}.
\]
In particular if $h>2v(J)$ the conjugated additive order
$D_0(\mathcal O_m\otimes\mathcal R)D_0^{-1}$, taking the $\ell$ component before scalar extension, is integral and diagonal modulo $\ell^{h-2v(J)}$. This holds for the added $\ell^h$ matrix terms by the same adjugate estimate. Conjugation on the four-dimensional matrix space has determinant one, so the original index valuation is at least $2(h-2v(J))$. Lengths over $\mathcal R$ are divided by its ramification degree in these units. At smaller $h$ the same lower bound is automatic. Multiply over the primes of $m$ to prove (189). When $m=1$ the claim is immediate. This argument uses the **entire** small CM product, without assuming that the torsion injection into any one simple factor is injective.

Now the image of $rP$ on $E'$ is nontorsion. Equations (187)–(189) and (5) or (38) imply $h_A(P)\ge V^{-27-2\vartheta}$ in both mixed cases. In the pure cases above $V^{-3\vartheta}$ suffices as well. Apply the counting part of (1) with $G=V^{3\vartheta}$ and $T_0=V^\vartheta$. This proves (186). The distinction between $m$ and $N$ is essential. A cyclic intersection gives $m=1$ even for arbitrarily large $N$.

**A local restriction on $m$ [theorem | unchecked | class].** In the CM case, after passing to a common field $k'$ of good reduction of $C$ and split semistable reduction of $E$, at every pole with exponent $n_w$ one has
\[
                         m/\gcd(m,n_w)\le 2[k':\mathbb Q].                \tag{190}
\]
For the prime-to-residue-characteristic part good reduction kills inertia on $E[m]$ through the inclusion. In the Tate sequence over the maximal unramified field the relevant roots of unity are present. An $l$th root of the Tate parameter can be fixed there only if $l\mid n_w$, for each such prime power $l\mid m$. For $p^h\parallel m$ at residue characteristic $p$, write the Tate action in upper triangular form with diagonal $(\chi,1)$ and upper entry $a_\sigma$, a Kummer cocycle in $\mu_{p^h}$. The action is abelian since all CM endomorphisms are defined over $k'$ and the rational centralizer of the full CM action is commutative. Thus
\[
              (\chi(\sigma)-1)a_\tau=(\chi(\tau)-1)a_\sigma .
\]
For fixed $\sigma$ the right side is a coboundary in $\tau$. Hence the Kummer class of the parameter is killed by $\chi(\sigma)-1$, so $p^h\mid(\chi(\sigma)-1)n_w$ by taking valuations. If the smallest $p$-adic order of $\chi(\sigma)-1$ is $s$, using the full cyclotomic character over the completion, $\mu_{p^s}$ lies in that completion. Consequently $p^s\le 2[k':\mathbb Q]$ by total ramification of the local cyclotomic extension, also when $p=2$. This proves (190). In particular a single pole of bounded order bounds the mixed row cost even if the other orders and the two heights are unbounded.


### 1.63 Independent pole tests on several axes, with all three conclusions

**PROVED-FULL [theorem | unchecked | class].** One can apply (187) and (190) without any period bound. This gives an arbitrary-kernel theorem with unbounded heights of several types at once. The small orders below are on the *actual embedded axes*. The heights in the discrepancy test are on the indicated *quotients*. Neither can simply be exchanged with a convenient isogenous curve.

Use the semistable field $k$, $d\le V^{1/16}$ and parameters $m,\alpha,B_{\rm diag}$ of §1.15. Among the geometric types choose any set $I$ of non-CM elliptic types of multiplicity one. Write $E_i\subset A$ for those elliptic subvarieties, $C$ for the sum of the remaining types and $C_i$ for the sum of all types except $i$. This notation refers to connected abelian subvarieties over $k$. Require the following.

* Each type of $C$ satisfies (43), testing any first Smith factor on the original $A$. This admits arbitrary CM factors with the §1.3 input, as well as the other classes of §1.15.
* For each $i$ there are **two** poles of $E_i$ of different residue characteristics, of orders at most $V$, where $C_i$ has good reduction. If $C_i$ is CM, it suffices to have **one** such pole, provided the CM actions are defined and reduction is split semistable for $E_i$ there. Equivalently for the proof one can replace either pole test by the first invariant factor of $E_i\cap C_i$ being at most $V^3$.
* In $\overline A=A/C$ let $A_J$ be the sum of the images of axes for $j\in J\subseteq I$. Use (A5) or (A5+) over $k$ on the finitely many elliptic curves
\[
                A_J/A_{J\setminus\{i\}}\qquad(i\in J\subseteq I).
\]
For $|I|=1$ this is only $A/C$. For more axes one may use just the last quotients $E_i'=A/C_i$ and the quotients on one ascending chain from each $J$ to $I$.

Then **all three literal assertions** hold with $B_{\rm diag}$. There is no hypothesis on an adelic index, the order of a cyclic gluing subgroup, the height ratio of any two types, a degree of isogeny or the arithmetic discriminant of the input field.

Indeed let $m_i$ be the first invariant of $E_i\cap C_i$. The prime-to-residue-characteristic argument in (190) at the two poles gives $m_i\mid n_1 n_2$ since the residue characteristics differ. Unramified quadratic splitting of a nonsplit torus does not change these orders. In the CM alternative (190) gives $m_i\le2dV\le V^3$. Therefore
\[
       \widehat h_{E_i'}(\operatorname{pr}_i P)\le V^3 h_A(P),\quad
       1+h(j(E_i'))\le V^{24}h_A(P)
                     \quad\text{if }\operatorname{pr}_i P\text{ is nontorsion}.    \tag{191}
\]
For the second inequality apply (5) or (38). No successive use of projections multiplying losses is necessary.

For any connected abelian subvariety $B'$ of $A$, its image in $\overline A$ is some $A_J$, since the simple types there are distinct and have multiplicity one. Thus $A/B'$ is an extension of $\overline A/A_J$ by the image of $C$. Even if $C\cap B'$ is disconnected, its image is an actual subquotient of $A$. Apply the simple torsion result of §1.15 to a flag in that image, and the elliptic bound $V^9$ to the chain from $J$ to $I$. These are at most $g$ simple steps in total, each within the per-step allowance of §1.15, so $\#(A/B')(k)_{\rm tors}\le V^\alpha$. This proves the required quotient torsion assertion even without any generators.

For a nontorsion point $P$ use its connected cyclic closure $B'$ and $r\le V^\alpha$ as in §1.15. If at least one elliptic projection is nontorsion, (191) gives the gap. Otherwise $B'\subset C$ because the map $\overline A\to\prod E_i'$ is an isogeny. Thus (47) or its support, focus or small-height case gives the gap $V^{-3\alpha}$ on $P$. This use of the complementary proof is on a restriction of the *actual* polarization.

For a generating set of height at most $t$ put
\[
       L=\max\big(\{1\}\cup\{A_j^{\rm loc}:Y_j\text{ a type of }C\}
                          \cup\{1+h(j(E_i')):i\in I\}\big).
\]
Use $E_i'$ as the isogeny representatives together with the $Y_j$. Their stable heights are at most $VL$. Hence $h_{\rm st}(A)\le V^2 L$ by (24), and likewise on all the subvarieties of the Zarhin products and their conjugate products used in (46), with the same dimension and field bounds as there. Each elliptic projection sees a nontorsion point of the set. Thus $L\le V^{24}t$ if such a term wins. If $L\le2$ use the gap. In the remaining case a point of the set sees a maximizing complementary type. Its cyclic closure may include some of the elliptic axes, so the following check is needed.

On this closure $B'$ use the same upper bound $V^2 L$. If $S_{B'}\ge L/2$, use the grid of §1.8 on $Z(B')$. The weighted sum of $l_v^2$ is $\le V^3 L$, so the retained reciprocal sum in (13) is at least $L/(16V^3)$ by Cauchy–Schwarz after discarding $l_v^2\ge n$. If instead a finite focus wins, its integer divides monodromy on all these subquotients by §1.9, and the maximizing type is present. If a good diagonal wins and $S_{B'}<L/2$, (45)–(46) apply exactly as stated using the surjection to the selected complementary type. These estimates require only the common upper bound and the winning lower contribution. Thus in all cases $L\le 2V^{3\alpha}t$. Use (18) and (1) to conclude, with the factor two absorbed by $B_{\rm diag}$.

For a concrete class, take distinct rational primes $q_i,r_i,s_i>3$ (all distinct across the list), and take the embedded non-CM axes to have rational invariants
\[
                        j_i=\frac1{q_i r_i s_i^{\,a_i}},\qquad a_i\ge1.
\]
Add any CM complement. The axes are non-CM and pairwise nonisogenous by their pole supports. Allow any geometric quotient of the product whose kernel meets each such axis trivially. This condition retains the indicated embedded curves. The field $k$ obtained by taking the full endomorphism field, the CM fields and Hom as in §1.62 and level 15 on $A$ and representatives can be taken of degree $\le D3^{48g^4}2^g15^{16g^2}<U/4$. The two orders over $q_i,r_i$ are at most $d$, the complementary reductions there are good by semistability, and there are at most $3d$ pole places for any elliptic flag quotient. Hence the hypotheses hold. The unbounded orders at $s_i$ contribute no cost in the coefficient. The argument gives the stated conclusion for every such input field and every actual gluing that occurs. It does not assert that a sequence of prescribed large gluing subgroups occurs over fields of bounded degree.

### 1.64 One pole suffices on a single axis, including the residue prime

**PROVED-FULL [theorem | unchecked | class].** The two-pole hypothesis of §1.63 can be replaced by **one pole of order at most $V^3$**, without a condition on the geometric types of the good complement. There is also a version with arbitrarily large pole orders. The gcd of any nonempty list of the orders on that axis at poles good for the complement need only be at most $V^3$. All the other hypotheses and conclusions of §1.63 persist.

The local fact is as follows. Over a finite extension $K$ of a $p$-adic field of characteristic zero, let $E$ have multiplicative reduction and $C$ good reduction. If there is a Galois-equivariant injection $E[m]\to C[m]$ over $K$, then in integer valuation units
\[
                              m\mid -v(j(E)).                              \tag{192}
\]
Neither $p\nmid m$ nor commutativity of the image is needed. Pass to an unramified quadratic extension if necessary to split the torus. For the Tate parameter $q$ one has $-v(j(E))=v(q)$. Let $R$ be the local integer ring. Take the scheme closure $H$ of the image in the finite flat group $C_R[m]$. Here $C_R$ denotes the abelian scheme. The closure is finite flat since its coordinate ring is torsion free over a DVR, and the group maps restrict by schematic density. Let $H_1$ be the closure in it of the Tate $\mu_m$. It too is finite flat. The fppf quotient $H_2=H/H_1$ is finite flat by the quotient theorem for finite locally free commutative group schemes, with generic fibre the labelled constant $\mathbb Z/m$. The generic section $1$ of $H_2$ extends by properness. Its inverse image is an $H_1$-torsor over $R$.

There is a map $H_1\to\mu_{m,R}$ inducing the given identification generically. Indeed the dual of that identification is a generator of the generic Cartier dual of $H_1$. It extends as a section of this **finite** dual over $R$. Multiplication by $m$ kills that section by separatedness, giving a homomorphism out of the constant group $\mathbb Z/m$. Dualize. Push out the torsor by the resulting map, with no assertion that the map is an isomorphism over $R$. This gives a class in
\[
       H^1_{\rm fppf}(R,\mu_m)=R^\times/(R^\times)^m
\]
by the flat Kummer sequence and $\operatorname{Pic} R=0$. Its restriction to $K$ is the Tate fibre over $1$, the torsor of $m$th roots of $q$. Hence $v(q)$ is a multiple of $m$, proving (192). Using the étale Kummer sequence over $R$ here would lose the residue part.

Now apply (192) to $E_i[m_i]\hookrightarrow C_i[m_i]$ in the proof of §1.63. This proves the improvement including the gcd version, and gives $m\mid n_w$ in (190) even when the complement is non-CM. It controls the **smaller invariant**, allowing unbounded cyclic glue on the same axis. It also applies when $C$ has dimension zero, in which case the injection already forces $m=1$.

For example in the explicit family ending §1.63 the exponent at $r_i$ can be arbitrary as well, using just the pole over $q_i$. Alternatively on the embedded axes take the two orders $a_i$ and $a_i+1$ over distinct rational primes, allowing both to grow. After the common field extension the gcd of a pair of the lifted orders divides the product of the two ramification indices. Both give all three clauses with the same constants. The single-axis test uses actual elliptic subvarieties. The next argument removes that requirement and the multiplicity-one condition together under a different, still explicit hypothesis.


### 1.65 A local endomorphism of Tate lattices through arbitrary gluing

**PROVED-FULL [theorem | unchecked | class].** We use the projective direction of a Tate torus and **both** left and right Galois translates. Let $k$ carry a fixed isogeny
\[
                  \prod_{i=1}^s E_i^{m_i}\times C\longrightarrow A,
\]
with the $E_i$ pairwise geometrically nonisogenous non-CM elliptics and $C$ containing none of those types. We may take the last map on the $C$ factor to be inclusion of the actual complementary abelian subvariety. All objects are semistable over $k$. On a pole of a specified elliptic type use $n_{iv}=-v(j_i)$ in integer units. Use $c_i$ of §1.4 with positions in the product corresponding to these representatives. In particular $c_i$ concerns the actual integral lattice of $A$ in the rational identification, including the effect of glue within the $i$th type.

First consider one place $v$. Choose a prolongation and split all tori by an unramified extension. There is a map on the integral $\ell$-adic Tate lattice of any semistable variety $B$ over the completion, after a choice of compatible roots of unity, given by
\[
     T_\ell B\longrightarrow Y_B\otimes\mathbb Z_\ell
       \xrightarrow{\ b_B\ } X_*(T_B)\otimes\mathbb Z_\ell
       \ \simeq\ X_*(T_B)\otimes\mathbb Z_\ell(1)
       \longrightarrow T_\ell B .                                        \tag{193}
\]
Here $Y_B$ is the period group in the Raynaud uniformization, $T_B$ the torus and $b_B$ the integral valuation map of §1.9. This is a lattice operation. At $\ell=p$ it is **not** being identified with the action of an inertia element. The construction works also at $\ell=p$ as follows.

Over the completed algebraic closure the analytic uniformization is the quotient of the Raynaud extension by its free discrete period group. For a geometric $\ell^a$-torsion point, lift it and multiply by $\ell^a$ to get a period, taken modulo $\ell^a Y_B$. This defines the first arrow on the inverse limit. It is onto since the semiabelian extension is divisible on these points. Its kernel is the Tate module of that extension, and the torus torsion embeds since the period group is torsion free. This uses torsion over an algebraically closed field of **characteristic zero**. All torus and period maps are integral, with the base valuation unchanged by the unramified splitting. They commute with homomorphisms by the same lift and valuation diagrams as in §1.9. Choose the twist trivialization once for the given $\ell$ and place, identically on all the factors. Thus on rational Tate modules (193) is compatible with every isogeny and rational inverse. On a good factor (193) vanishes. On a Tate elliptic factor, in a basis starting with the toric direction $e$ and ending in a compatible lift of the period generator, it is
\[
                              n_{iv} e_{12}.                               \tag{194}
\]
The same two-dimensional matrix acts on each repetition. The choice of a lift of the period generator does not affect the operator.

For a fixed $E_i,v,\ell$ define the local integer $t_{\ell v}$ by
\[
 \langle \rho_\ell(G_k)e\rangle_{\mathbb Z_\ell}
                  =\mathbb Z_\ell e+\ell^{t_{\ell v}}\mathbb Z_\ell f ,
\]
where $f$ is the other basis vector. Initially allow the zero second summand, corresponding to infinite $t_{\ell v}$. Equivalently $t_{\ell v}$ is the largest depth for which the cyclic subgroup of Tate roots of unity of that order is stable under the **global** $G_k$. A different prolongation conjugates the test. In particular the product of any finitely many allowed prime powers is the degree of a cyclic $k$-isogeny with locally toric kernel at $v$. For degree $a$ the quotient has pole order $a n_{iv}$ there, by the Tate quotient $z\mapsto z^a$. These degrees are bounded, since
\[
      a n_{iv}\frac{\log Nv}{[k:\mathbb Q]}
       \le h(j(E_i/H_a))
       \le 48(1+h(j_i))+12\log a+100
\]
by (4) and stable isogeny comparison. This proves finiteness and actual attainment of
\[
                              b_{iv}=\prod_\ell\ell^{t_{\ell v}} .
\]

Suppose the indices of the elliptic types have been ordered. Let $L_{i-1}=\operatorname{lcm}_{j<i}c_j$, with $L_0=1$. At a pole of type $i$ require that $C$ and the types $j>i$ be good. The types $j<i$ may have **arbitrary** reduction among the semistable types. Then
\[
                \boxed{\qquad c_i\mid L_{i-1}\,n_{iv}\, b_{iv}^2.\qquad} \tag{195}
\]
Indeed multiply (193) for $A$ by $L_{i-1}$ and subtract all its earlier blocks. They preserve the lattice individually by the defining property of $c_j$, since each block of (193) on the chosen representative is integral. The surviving pure operator is (194) times $L_{i-1}$. Both left and right products by the Galois action on the full lattice preserve it. Their only possible nonzero block is now a multiple of the outer product of a column $\rho_\ell(\sigma)e$ and a row $f^*\rho_\ell(\tau)$ with $\sigma,\tau$ **independently chosen**. Here $f^*$ denotes the row extracting the second coordinate. The column span contains $\ell^{t_{\ell v}}\mathbb Z_\ell^2$. The row span has the same property by the alternating pairing, since in dimension two each invertible matrix is a similitude of unit multiplier. The span of the outer products therefore contains $\ell^{2t_{\ell v}}M_2(\mathbb Z_\ell)$. This proves the local divisibility of (195), at every prime including the residue characteristic. The definition of $c_i$ by matrix units is independent of the chosen integral basis at each $\ell$. This proves (195) globally.

This argument only uses the torus at a prime of a **representative**. In particular the isogeny used to compare the lattices need not have degree prime to that prime or to any prime under the orders $n_{iv}$. It also shows why a single element of a commutative algebra acting on the entire product would in general give less information than (193).


### 1.66 A gcd condition on groups of poles, for arbitrary elliptic powers

**PROVED-FULL [theorem | unchecked | class].** Here is a quantitative consequence of (195) for the height and kernel question. It treats elliptic powers and gluing between distinct types in the same argument. It needs neither the new ATG estimates nor an open-image index bound, even in the presence of CM gluing. In particular there is an explicit family with unbounded $j$-heights, arbitrarily high orders at **every** pole, arbitrary multiplicities and arbitrary isogenies.

Take the fields and hypotheses of §1.65, with all Hom defined as in §1.15, $d=[k:\mathbb Q]\le V^{1/16}$. Retain the meanings of $U,V$ from §1.2 and $\alpha,B_{\rm diag}$ from §1.15. For the types of the actual complement $C$ assume (43), with any first Smith test on the original $A$. Write
\[
     X_i=1+h(j_i),\qquad d_{iv}=n_{iv}\log Nv/d.
\]
Assume (5) on each of the stated $E_i/k$, for instance by (A5) or (A5+) over $k$. The discrepancy proof of (5) over a field of this degree is unchanged since even $15^4d\le V^{1/8}$ suffices in the three estimates of §1.2. **No test on further isogenous representatives** is required.

For each $i$ take $1\le r_i\le g+2$ nonempty finite sets $\mathcal P_{ij}$ of its poles. They can overlap. At all these poles the complement and all the types **later** in the order must be good. For such a set $\mathcal P$ define an integer $D(\mathcal P)$ by
\[
 \begin{split}
  W(\mathcal P)&=\sum_{v\in\mathcal P}d_{iv},\\
  v_\ell(D(\mathcal P))&=\max\left(\{0\}\cup
   \left\{h\ge1:\ \sum_{\substack{v\in\mathcal P\\\ell^h\mid n_{iv}}} d_{iv}
                                      \ \ge\ W(\mathcal P)/4\right\}\right).
 \end{split}
\]
Thus $D(\{v\})=n_{iv}$. Require
\[
     W(\mathcal P_{ij})\ge X_i/V\quad\text{for every }j,\qquad
                       \gcd_j D(\mathcal P_{ij})\le V.                    \tag{196}
\]
Then **all three clauses hold with $B_{\rm diag}$**. In particular two individual poles carrying at least $X_i/V$ each and having orders of gcd $\le V$ suffice in (196). The discrepancy hypothesis can in that case be dropped. Indeed for (5) using a single pole the lower bound is $X_i/(10^4 d' V)>X_i/V^2$ with $d'\le V^{1/8}$. The power on the pole fraction in (196) is intentionally weaker than in (A5).

**Cyclic isogenies.** Fix a type and drop $i$. Let $N$ be the degree of *any* cyclic $k$-isogeny from $E$. Put $m=\prod_{\ell\mid N}\ell^{\lceil v_\ell(N)/2\rceil}$. For every $q\mid m$ the unique intermediate kernel of order $q$ is $k$-rational as a subgroup. At any of the specified places let $a_v$ be the order of the intersection of the kernel of degree $N$ with the toric roots of unity. The pole order of the final quotient is $n_v a_v^2/N$, an integer. The same order on the intermediate quotient is $n_v\gcd(q,a_v)^2/q$. These identities follow from first dividing the toric part and then the cyclic subgroup injecting into the period coordinate. They hold after an unramified splitting as well. For every prime $\ell$ write $h=v_\ell(N)$, $b=v_\ell(n_v)$ and $t=v_\ell(q)$. Since $2v_\ell(a_v)\ge h-b$ and $t\le\lceil h/2\rceil$,
\[
  \max(0,t-v_\ell(a_v))\le\min(t,b),\qquad
                    q/\gcd(q,a_v)\mid\gcd(q,n_v).
\]
In particular, by the comparison of heights of $k$-isogenous elliptics at the end of §1.12, for **each** $\mathcal P=\mathcal P_{ij}$,
\[
               q\sum_{v\in\mathcal P}\frac{d_v}{\gcd(q,n_v)^2}
                      \le h(j(E/H_q))\le V X.                            \tag{197}
\]
This is valid for every divisor of $m$ without a sum over such divisors.

For each prime of $m$ put $u_\ell=\min_j v_\ell(D(\mathcal P_{ij}))$. Discard from $m$ the full prime powers with $v_\ell(m)\le8u_\ell$. Their product is at most $V^8$ by (196). Assign each remaining full prime power to any $j$ attaining its minimum. Write $q_j$ for the product assigned there, with empty product 1. With probability weights $d_v/W$ on that set and $q=q_j$, one has
\[
 \begin{split}
 \mathbb E\log\gcd(q,n_v)
  &=\sum_{\ell\mid q}\log\ell\sum_{a=1}^{v_\ell(q)}
                                      \Pr(\ell^a\mid n_v)\\
  &\le\sum_{\ell\mid q}\log\ell\big(u_\ell+v_\ell(q)/4\big)
    \le (3/8)\log q .
 \end{split}
\]
The bound at levels above $u_\ell$ uses the **assigned** set. Jensen applied to the negative exponential now gives $q\,\mathbb E(\gcd(q,n_v)^{-2})\ge q^{1/4}$. Thus $q_j\le V^8$ by (197), since $W\ge X/V$. We have proved
\[
             m\le V^{8+8r_i},\qquad N\le V^{16+16r_i}.                    \tag{198}
\]
The bound is for cyclic isogenies on a representative. The original geometric isogeny to $A$ can have a kernel of arbitrary shape. To see the role of testing *all divisors*, a large $m$ could have different large prime powers supported almost entirely on different pole sets. Testing $q=m$ just once need not give the estimate for the individual products.

**Integral separation.** For each $i$ let $B_i$ be the lcm of the finitely many $b_{iv}$ of (195) on the given sets. This lcm is itself attained as a degree of a cyclic $k$-isogeny. For each rational prime take a primary subgroup at a place attaining the largest depth there and sum those primary subgroups. Their orders are coprime, and each subgroup is stable. Consequently $B_i\le V^{16+16r_i}$ by (198). The gcd of the $n_{iv}$ on the union divides each $D(\mathcal P_{ij})$. Taking the gcd of (195) over those places gives
\[
  c_i\mid L_{i-1} B_i^2\gcd_{v} n_{iv},\qquad
   L_i=\operatorname{lcm}(L_{i-1},c_i)\le L_{i-1} V^{33+32r_i},
          \qquad L_s\le V^{129g^2}.                                      \tag{199}
\]
Here $33+32(g+2)\le129g$. In particular $c_i\le L_s$ simultaneously. A calculation with individual upper bounds on $b_{iv}$ and no lcm control would not justify (199) for a large union of poles.

**Returning to all the quantifiers.** Write $L=L_s$. The rational projector to the actual complementary subvariety $C$, multiplied by $L$, is an integral homomorphism $p_C:A\to C$ over $k$. Indeed subtract all the pure elliptic projectors times $L$ from $[L]$ by (199) and the matrix-unit criterion of §1.4. The height on $C$ is the restriction of the input height. Pythagorean decomposition after pullback gives $h_C(p_CP)\le L^2h_A(P)$. On each elliptic type take the rows of a basis of $M_i^\#$ for the torsion count. They define maps $p_i$ to $E_i^{m_i}$ over $k$. The common kernel of all $p_i,p_C$ is killed by $L$. In the period description, the projected columns on the elliptic factors of any lift of a point of this kernel lie in $M_i$. Their $L$-multiples belong to the pure part of the period lattice. The remaining $C$ part times $L$ is an actual period since $p_C$ kills the point. This proves the claim, including the case $C=0$. For the height argument take instead the independent short rows (7), whose images together with $p_C$ have finite joint kernel. Each costs at most $V L$. There is no need for the short rows to be a basis of the integral dual lattice.

Use (47) and the torsion argument there on $C$. The possible first Smith factors pass to $C$ by §1.9, and the good and support tests refer to the same representatives and field. Thus for $P\in A(F)$ nontorsion at least one of the short-row images or the $C$ image is nontorsion. By (5) and (47), the following constants work in (1):
\[
        G=V^{3\alpha+258g^2+22},\qquad
        T_0=V^{\alpha+258g^3+9g}.
\]
For torsion use the integral basis maps, $\#A[L]=L^{2g}$ and the actual count on $C(k)$, with no generation assumption.

For a generating set, some member has a nontorsion short-row image for each elliptic type. Then $X_i\le V^{22}L t$. Similarly every geometric type of $C$ occurs in the cyclic closure of some $p_C P$ with $P$ in the set. Otherwise the corresponding projection, after clearing its denominators, would be killed on the dense set by the original division witness and torsion exponent as in §1.2. Therefore the largest of the complementary $A_i^{\rm loc}$ is at most $V^{3\alpha}L^2 t$ by (47). Put $R'$ equal to the maximum of 1, the $X_i$ and these complementary quantities. The comparison (24) on the original variety gives $h_{\rm st}(A)\le V^2 R'$, and $R'\le Gt$. Equation (18) gives $Y=V^6 G$. Now $16G,T_0,Y\le V^{4\alpha}=B_{\rm diag}$. Apply (1), including the natural square root, arbitrary ranks, the original field and its unnormalized bad support. This finishes the proof.

**Concrete family independent of any auxiliary Vojta statement.** Take distinct rational primes $q_i,r_i>3$, disjoint across pairs, with $q_i<r_i<2q_i$, and
\[
                      j_i=(q_i^{a_i} r_i^{a_i+1})^{-1},
                         \qquad a_i\in\mathbb Z_{\ge1}.                   \tag{200}
\]
Any geometric product of positive powers of these elliptics, with any CM part as in §1.3, can be used as source for **any geometric isogeny to the given $A/F$**. The heights may grow at unrelated rates. The non-CM types are distinct by their pole supports. The models can be taken over $\mathbb Q$ and the common Hom and level field as in §1.16, of degree $\le V^{1/16}$. A pole above each of $q_i,r_i$ has mass at least $X_i/(10d)$, by the displayed sizes and the local degree. Their orders are $e_1 a_i,e_2(a_i+1)$ with gcd dividing $e_1e_2\le d^2$. The other types are good there after semistable base change. This proves all three assertions for (200) by the singleton case of (196). The absence of a CM part removes even the CM analytic dependency. One can replace the exponents in (200) by any pair with the stated lower fractions and bounded gcd after extension. Unlike the example of §1.63, the kernels need not meet any of the original axes trivially.

The arithmetic condition in (196) has a genuine limitation. If every pole order is divisible by one large integer $r$, then $r$ divides every $D(\mathcal P)$, even for very large sets. The equal-order, varying-prime diffuse examples do not acquire an unconditional height fraction from this test. The good diagonal in §1.16 is independent of that test.


### 1.67 One place for a pair, including the residue prime

**PROVED-FULL [theorem | unchecked | class].** There is a version of §1.66 with **no ordering of the types**, including examples with identical pole supports. We can also separate two potentially good types using only one finite field. One must retain the nilpotents in the reduction of geometric points for this argument.

[Closer 3 R2, §§1.5.10–11](astra63_w20_closer3_r2_ls_g1_and_41row_matrix.md#L581-L648) independently uses a toric transvection and gives two pairwise separation tests. Those use two residue characteristics or an exclusion of divisors of an initial isogeny. I use the elementary scalar extraction there, with (193) valid also at the residue prime. A different argument using $F+V$ below works for good factors. Neither the transvection nor that Frobenius operation here has to be a global Galois-algebra element on the product. This calls for an extra argument about **quotients**.

**A local bound.** Let $K$ be a local number field, $\pi_K$ a uniformizer, $p$ the residue characteristic, $q$ the residue cardinality and $e=v_K(p)$. Put
\[
 u=u(p,e)=\min\{p^j:j\ge0,\ p^j>e/(p-1)\}\le 2e .
\]
For a good abelian variety, over **any** finite extension $L/K$ the torsion in the kernel of reduction of integral points modulo $\pi_K\mathcal O_L$ is killed by $u$. Indeed in formal coordinates its minimum depth $t$, in units with $v(p)=1$, starts at least $1/e$. Multiplying by $p$ gives depth at least $\min(pt,1+t)$. To check the latter bound take invariant differentials in a formal chart. Pullback by $[p]$ multiplies those by $p$, so the full Jacobian matrix has coefficients divisible by $p$. Every monomial of positive degree $<p$ has a unit exponent in some variable. Its coefficient is therefore divisible by $p$. At $t>1/(p-1)$ the linear term $pX$ gives exactly $t+1$ on a nonzero input, and multiplication by a unit integer preserves depth throughout the formal group. This proves the assertion by iteration. Replacing the ideal with the maximal ideal of $L$ would lose this uniformity.

For a good $C/K$ of dimension $a$ denote by $Q_C$ the monic Weil polynomial of its reduction and write
\[
 Q_C(X)=X^a P_C(X+q/X).
\]
The real Weil polynomial $P_C$ is integral and monic by reciprocity and triangular subtraction. Its roots lie in $[-2\sqrt q,2\sqrt q]$. On the special fibre the $q$-power Frobenius $F_q$ and the Verschiebung $V_q$ satisfy
\[
                           P_C(F_q+V_q)=0 .
\]
Indeed $F_q V_q=[q]$, $F_q$ is invertible in rational endomorphisms, and $Q_C(F_q)=0$ there by the faithful prime-to-$p$ Tate representation and Cayley–Hamilton. Hom groups have no torsion. This is an equality of **morphisms** and holds on points over the nonreduced algebra $\mathcal O_L/\pi_K\mathcal O_L$. Both maps commute with all homomorphisms over the residue field, the second assertion following by rational inversion and integrality. One can use any monic integral annihilating polynomial for the sum, in particular that of a good representative on any $K$-isogenous power. This last assertion follows by specializing an isogeny and scalar reverse.

Let $H$ be an arbitrary finite Galois module embedded over $K$ in both $C$ and $D$, two good abelian varieties. Then
\[
       u\,|\operatorname{Res}(P_C,P_D)|\quad\text{kills }H.                 \tag{201}
\]
Form the quotient of $C\times D$ by the graph with a minus sign. The quotient has good reduction by isogeny invariance, and the two inclusions extend by the Néron property. A shared geometric point has two **equal** images in this quotient. Reduce these images modulo $\pi_K\mathcal O_L$ over any field of definition $L$ of the points. The two polynomial annihilators act there on the common image by the preceding functoriality. Their resultant is an integral polynomial combination of them by the Sylvester identity, so its multiple of the common point in the quotient lies in the indicated formal kernel. Apply $u$, then use the generic injection of either factor. No special-fibre injectivity assumption, even on geometric points of the kernel, occurs. A zero resultant supplies no bound.

For good elliptic representatives of traces $a_1,a_2$ the price on their $K$-isogenous powers is just $u|a_1-a_2|$. For example when $e<p-1$ and traces differ by 1 no common module exists. The ordinary resultant of the two quadratic polynomials would include a superfluous $q$ and square the difference. These assertions include supersingular reductions.

**One good and one toric type.** Suppose $C$ is good and $D$ is split totally toric over $K$. Then
\[
                      \big(u\,|P_C(q+1)|\big)^2
                              \quad\text{kills }H.                         \tag{202}
\]
Use the integral torsion sequence as in (193), at any exponent killing $H$. The intersection $H_0$ with the split torus has constant Cartier dual, and $H/H_0$ is constant as a subgroup of the period quotient. In the good variety $C/H_0$ the latter subgroup is rational. In its dual, the kernel of the dual isogeny to $C^\vee$ is $H_0^\vee$, also rational. Both varieties have the same Weil polynomial as $C$. On residue-field points $F_q=1$, $V_q=q$, so the local bound kills each subgroup by $u|P_C(q+1)|$. Cartier duality gives the same exponent for $H_0$. Multiplication of the two prices gives (202). For a single nonsplit multiplicative elliptic one may first use an unramified quadratic extension.

Here is a version keeping the residue field fixed even with nonsplit tori. For semistable $D$ let $T,Y,D_0$ denote its torus, period lattice and good abelian part. Filter $H$ by the torus and the Raynaud semiabelian extension, taking the intersections inside the torsion sequence. The dual of the bottom term and the top quotient are subquotients of the constant-over-an-unramified-extension lattices
$X^*(T),Y$ modulo the exponent. Use their respective integral characteristic polynomials $\chi_1,\chi_2$ of arithmetic Frobenius. On those unramified geometric points inside the dual of a good quotient and a good quotient, respectively, residue-field Frobenius acts after reduction as arithmetic Frobenius on points. Therefore the Sylvester identity and the formal bound give the two prices
\[
                 u\,|\operatorname{Res}(Q_C,\chi_j)|,\qquad j=1,2 .
\]
The resultants are nonzero since the roots of $\chi_j$ have absolute value one. The remaining middle quotient embeds both in $D_0$ and in $C/H_0$. Use (201) for it, whenever the real polynomials are disjoint. Multiply the prices for nonzero layers. The torus and period lattices are defined over an unramified extension by semistability and the period lattice is dual to the corresponding dual torus character data. All the rational polynomials used here are unchanged by $K$-isogeny. This argument allows a good factor of $D$ even in the presence of arbitrarily large period indices.

**One pole of an elliptic power.** Over the global field $k$ of §1.65, take any two varieties there isogenous to $E_i^{m_i}$ and to a complementary type good at a place $v$ of multiplicative reduction of $E_i$. A common $G_k$-module $H$ is killed by
\[
                                 n_{iv} b_{iv}.                            \tag{203}
\]
Again take the quotient by the negative graph. On its integral Tate lattices the operator (193) restricts rationally to $n_{iv}e_{12}$ and zero on the pair. For each $\ell$ take a Galois matrix $M=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ of minimizing $v_\ell(c)=t_{\ell v}$. On this pair
\[
 (e_{12}M-d e_{12})+(M e_{12}-a e_{12})=cI .
\]
Both products use the actual full Galois action on the quotient and the same integral operator (193), with the multiplicity coordinates trivial in the rational identification. This gives preservation of its lattice by $n_{iv} b_{iv}$ times the first rational projector. Apply the torsion factorization criterion of §1.4. On the shared subgroup this integral map is at once multiplication by that integer and zero, proving (203) including $\ell=p$. In contrast with (195) we only need the scalar, saving one power of $b_{iv}$.

**Taking pairs over a smaller field.** In the following paragraph write $A_i$ for the actual geometric isotypic elliptic-power summands of $A$, and optionally include a single additional block equal to their whole complementary $C$. Work over any common field $F_0\subseteq k$ containing $F$ defining these subvarieties individually. For each unordered pair $i,j$ one may take the gcd $b_{ij}$ of any nonempty collection of positive prices in (201)–(203), their extensions above, or any other integers proved to annihilate every finite shared module on **all $F_0$-isogenous copies** of $A_i,A_j$. The tests can use different extensions of $F_0$, since a shared module over $F_0$ remains one after extension. For (203) still use the $k$ of §1.65. For (201) one can often use a much smaller residue cardinality as follows.

At a place of $F_0$ one can always obtain semistability of $A$ over a **totally ramified** local extension of degree $\le15^{4g^2}$. Indeed in the local Galois group take $I_0$ to be the intersection of inertia with the kernel of the level-15 action. It is normal. In the quotient by $I_0$ the closed subgroup generated by a lift of arithmetic Frobenius maps isomorphically to $\widehat{\mathbb Z}$. The section is given by continuous powering of that lift, so there is no finite kernel. Its inverse image upstairs has index $[I:I_0]$ and maps onto the residue Galois group. Use the corresponding extension. The inertia criterion gives semistability there and good reduction on each potentially good summand. This applies to any $F_0$-isogenous copy and keeps the residue field fixed. If two potential good specializations over the algebraic closure of the residue field have no common simple type, the Weil polynomials over this residue field are coprime by the finite-field isogeny theorem. It suffices of course to check disjointness directly over the given residue field. With $[F_0:\mathbb Q]\le V^{1/16}$, $q\le V$ we have
\[
  u\le 2\cdot15^{4g^2}[F_0:\mathbb Q]\le V,\qquad
    |{\rm Res}(P_{A_i},P_{A_j})|\le(4\sqrt q)^{\dim A_i\dim A_j}\le V^{g^2}.
\]
Using $q$ **after** extending to a large full Hom and level field without a bound on the residue degree could cost an exponential in $D$.

**From pairwise prices to an arbitrary quotient.** For each $i$ set
\[
                     r_i'=\prod_{j\ne i} b_{ij}.
\]
Then $r_i'$ times the central rational projector onto $A_i$ is integral. Indeed for a subset $J$ of the other indices take a point $P\in A_i\cap\sum_{j\in J}A_j$. Choose $j\in J$ and quotient the sum including $A_i$ by $\sum_{h\in J\setminus\{j\}} A_h$. The images of $A_i,A_j$ are $F_0$-isogenous copies, since the relevant kernels are finite by the disjointness of geometric types. The image of the full intersection is a finite shared module, killed by $b_{ij}$. Thus $b_{ij}P\in A_i\cap\sum_{h\in J\setminus\{j\}} A_h$. Iteration proves the assertion on the full intersection. This is exactly the descent of $[r_i']$ on the first block and zero on the others through the addition isogeny. Testing just the intersections in the given $A$ would be invalid. For instance quotient three factors by a diagonal copy of a cyclic group of prime order. Their embedded pairwise intersections are zero, while the first meets the sum of the others in a group of that order.

In §1.66 drop every ordering and goodness requirement on the pole sets and replace them by
\[
                  b_{ij}\le V^{129g^2}\quad\text{for each pair}.           \tag{204}
\]
Keep (196), (5) and the other hypotheses there. Then **all three clauses still hold with $B_{\rm diag}$**. Indeed use (195)–(199) on just $A_i$, with all other types absent, to get $c_i(A_i)\le V^{129g}$. On $A$ we have $c_i(A)\mid r_i' c_i(A_i)$, by first projecting with the integral scaled projector and then using the pure matrix units. This gives $c_i(A)\le V^{129g^3}$ and $\operatorname{lcm}_i c_i(A)\le V^{129g^4}$. In the final paragraph of that proof take $G=V^{3\alpha+258g^4+22}$ and $T_0=V^{\alpha+258g^5+9g}$. Again $16G,T_0,V^6 G\le V^{4\alpha}$. One may also use just the separate projector for the whole complement, with its inherent good or support tests as before.

**Equal supports, unbounded exponents.** For a concrete example fix any $a,b\ge1$, independently tending to infinity, and take
\[
           j_1=5/(7^a13^{a+1}),\qquad j_2=1/(7^b13^{b+1}).               \tag{205}
\]
Use arbitrary powers, an arbitrary CM part and arbitrary geometric kernels. It suffices here that $F$ have a place over 5 of norm $\le V$, in particular $F=\mathbb Q$ works. Nonintegrality rules out CM. At 5 both have potential good reduction, the first supersingular, the second ordinary. Indeed in characteristic 5 the coefficient of $x^4$ in $(x^3+Ax+B)^2$ is $2A$, vanishing just at $j=0$ for smooth curves. Hence these types cannot be geometrically isogenous. Their individual isotypic subvarieties and the entire complementary CM block are defined over $F$ by Galois invariance of the simple types. Take $F_0=F$ and use (201) in the totally ramified construction at 5. At 7 and 13 use singleton sets as in (200), over the common $k$. For each elliptic type the two orders still have gcd $\le d^2$ and each mass is $\ge X_i/(10d)$. The CM block is good there, so for this pair the gcd of (203) is bounded by $d^2 B_i$, using the lcm $B_i$ of §1.66. Thus (204) holds for every pair. This example has no separating pole for the two non-CM types and every order can grow. It uses no hypothesis on the point, on an open-image index, on a mean height over an isogeny class, or on a Vojta inequality.


### 1.68 Descending a pair to one small residue field, with no bound on the input residue degrees

**PROVED-FULL [theorem | unchecked | class].** In (205) **drop the condition on $F$ entirely**. The conclusion holds in every degree, with arbitrary powers, CM part, polarizations, heights and geometric isogenies as stated there. The following more general result explains why one can sometimes test a small prime of a field of representatives even when the points, Hom and gluing live very far up a tower.

For each pair of elliptic representatives satisfying (196) suppose they have models over some common $k_0\subseteq k$, not required to contain $F$. One can take different $k_0$ for different pairs. At one place of $k_0$ suppose both have good reduction over a common finite **local** extension $K$, with absolute ramification $e\le V$, residue size $q\le V$, and traces $a_1,a_2$ over that residue field satisfying
\[
                                \Delta=a_1^2-a_2^2\ne0.                    \tag{206}
\]
We continue to use the actual representatives over $k$, so the specified models base change to them. Then a price $\le V^{960g}$ annihilates every common $G_k$-submodule on any two $k$-isogenous copies of their powers. No conditions on places of $k$ above the chosen small place are required. Each pair may alternatively use any other price of §1.67. In (204) we allow $V^{1024g^2}$ in place of $V^{129g^2}$, replacing $258$ by $2048$ in the last two exponents. The same comparison with $V^{4\alpha}$ works. In (205) take $k_0=\mathbb Q$ and obtain good reduction at 5 over a totally ramified field as in §1.67. One trace is zero and the other prime to 5. The CM prices use (203) as before.

**Uniform matrix bounds over double composita.** We need integers $T_i(L)$, one per field and per type $i=1,2$, for $L\supseteq k$ of relative degree $t\le d=[k:\mathbb Q]$. At each $\ell$, on the standard Tate module of $E_i$ take the closed $\mathbb Z_\ell$-algebra generated by $G_L$ and the operations (193) at all chosen places over the pole sets. This algebra contains
\[
              T_i(L)M_2(\mathbb Z_\ell),\qquad
          T_i(k)\le V^{129g},\qquad T_i(L)\le V^{150g}.                  \tag{207}
\]
Each integer works at all primes together. Every $G_L$-stable finite subgroup in any power is preserved by this algebra acting simultaneously on its copies. Indeed the quotient by such a subgroup is semistable and its pulled-back Tate lattice is stable under (193). Reduce the lattice inclusion modulo the smaller lattice. The same observation applied to graphs shows that every $G_L$-equivariant endomorphism of $E_i[\ell^j]$ commutes with this algebra modulo $\ell^j$. It is important to add the operations (193) only in ways justified by this functoriality.

For a proof of (207) suppress $i$, and put $r=r_i$. For an $L$-cyclic isogeny and each intermediate $q'$ of §1.66, at $w\mid v$ the orders are $e(w/v)n_v$ and the masses over $w$ sum to the original mass over $v$. Since $\gcd(q',e(w/v)n_v)\le t\gcd(q',n_v)$, (197) over the original sets holds with upper bound $t^2 V X$. The comparison uses $[L:\mathbb Q]\le V^{1/8}$ in the bound $2^{12}[L:\mathbb Q] X$ of §1.12. Thus the same assignment by the **original** $D(\mathcal P)$ gives $q_j\le(t^2 V^2)^4\le V^9$ and $N\le V^{16+18r}$. The lcm of toric stable cyclic orders over $L$ is bounded by the latter integer in size, by the primary assembly of §1.66.

Let $n_*$ be the gcd of all the lifted pole orders in these sets. With $u_\ell=\min_j v_\ell D(\mathcal P_{ij})$, assign each prime with $v_\ell(n_*)>u_\ell$ to a minimizing group $j$. For a mass fraction $>3/4$ of that group the original order has valuation $\le u_\ell$. Hence at **all** places above that fraction the ramification index is divisible by $\ell^{v_\ell(n_*)-u_\ell}$. Summing with the lifted mass weights on each group gives
\[
                \log n_*\le \log V+(4r/3)\log t .
\]
This avoids bounding an lcm of unrelated ramification indices by the degree. The two independent translates in (195), here acting on one type, yield (207) with $T_i(L)$ equal to this gcd times the square of the lcm of toric stable orders. Indeed $33+(36+1/12)(g+2)\le150g$, and for $L=k$ we use (199).

**Extracting a primitive map.** Abbreviate $T_i=T_i(k)$ and fix a prime $\ell$. Put $b_i=v_\ell(T_i)$. Let $H$ be a finite shared $G_k$-module on any two $k$-isogenous copies of the specified powers and let its $\ell$-part have exponent $\ell^h$. Each copy has a $k$-map to the standard power with kernel killed by $T_i$. To see this, use the period lattice enlargement of §1.4. Applied to one type, (207) makes $T_i$ times every matrix unit preserve its actual lattice. The resulting basis of $M_i^\#$ gives the map. It is over $k$ since the rational isogeny identification is over $k$. Denote the two restrictions to the primary part by $f_i$.

Put $S=f_1(H[\ell^\infty])\subset E_1[\ell^h]^{m_1}$. There is a well-defined $G_k$-map
\[
                  f_1(x)\longmapsto [\ell^{b_1}]f_2(x)
\]
to $E_2[\ell^h]^{m_2}$, with image of exponent at least $\ell^{h-b_1-b_2}$ when the latter exponent is positive. Choose a point attaining that order or higher and a target coordinate doing so. On $S$ we may apply $\ell^{b_1}$ times any matrix unit by (207). Write the chosen source point as the two rows of multiplicity coordinates, that is $e_1\otimes z_1+e_2\otimes z_2$ for a basis $e_1,e_2$ of $E_1[\ell^h]$. For either $z_j$, the map $x\mapsto \ell^{b_1}x\otimes z_j$ lands in $S$ and is equivariant. One composite to the chosen target coordinate thus has image of exponent $\ell^n$ with $n\ge h-2b_1-b_2$, provided the lower bound is positive. This follows by adding the values on $e_1,e_2$. Divide the matrix by its common $\ell^{h-n}$ and reduce at depth $n$. We obtain a **primitive** intertwiner
\[
              W:E_1[\ell^n]\longrightarrow E_2[\ell^n]
                   \quad\text{over }k,                                   \tag{208}
\]
meaning that at least one matrix entry is a unit. This does not require the initial shared group to be free of rank two.

If $n>b_1$, then $v_\ell(\det W)\le b_1$. In fact Smith reduction gives a cyclic kernel of order $\ell^{\min(n,v_\ell(\det W))}$. This kernel is stable under $\ell^{b_1}M_2$ by (207), impossible for a cyclic line of order greater than $\ell^{b_1}$ since the second coordinate direction would occur. The assertion includes $\det W=0$ modulo $\ell^n$ in that exclusion.

**Only one conjugate away from the residue prime.** For $\sigma\in G_{k_0}$ let $L_\sigma=k\sigma(k)$ and use $b_\sigma=v_\ell(T_1(L_\sigma))$. On (208) write
\[
         W_\sigma=\rho_2(\sigma) W\rho_1(\sigma)^{-1}.
\]
It is another primitive intertwiner over $L_\sigma$. Its determinant equals that of $W$ since both determinant characters are cyclotomic. Also $\operatorname{adj}(W)$ intertwines in reverse by the same determinant equality, valid for singular matrices as well by the two-dimensional adjugate formula. By (207) the product $\operatorname{adj}(W)W_\sigma$ commutes with $\ell^{b_\sigma}M_2$, hence is scalar modulo $\ell^{n-b_\sigma}$ when this precision is positive. Multiply by $W$. If $n>b_\sigma+b_1$, the two primitive matrices and the valuation of the determinant force the scalar coefficient to have exactly $v_\ell(\det W)$. Division gives
\[
           W_\sigma\equiv c W\pmod{\ell^{n-b_\sigma-b_1}}
\]
for a unit $c$. Compare determinants again. Then $c^2=1$ modulo $\ell^{n-b_\sigma-2b_1}$ when positive. Since $\gcd(c-1,c+1)$ divides 2, we have
\[
        W_\sigma\equiv \pm W\pmod{\ell^{h-4b_1-b_2-b_\sigma-v_\ell(2)}}.   \tag{209}
\]
Read a nonpositive precision as empty. This convention also covers all the smaller cases above.

Let $p$ be the residue characteristic in (206). Choose one lift $\sigma$ of arithmetic Frobenius in the local subgroup $G_K\subset G_{k_0}$. For every $\ell\ne p$ use this **same** $\sigma$. At positive precision in (209), $\rho_2(\sigma) W=\pm W\rho_1(\sigma)$. Applying the quadratic characteristic polynomials, whose common determinant term is $q$, gives $(a_2\mp a_1)\rho_2(\sigma)W=0$ at that precision. The matrix multiplying the scalar has a unit entry. Hence that power of $\ell$ divides $|\Delta|$. The cost of the compositum in the product over all such $\ell$ is bounded by **one** $T_1(L_\sigma)$. Taking different conjugates at every auxiliary prime would not prove the same bound.

**At $p$.** Here use every $\sigma\in G_K$ and put $b_*=\max_\sigma v_p T_1(L_\sigma)$, so $p^{b_*}\le V^{150g}$ regardless of the number of conjugates. Set $z=h-4b_1-b_2-b_*-v_p(2)$. If $z>v_p(2)$ the sign in (209) is unique modulo $p^z$ because $W$ has a unit entry. The conjugation action on the matrix makes this a continuous character on $G_K$. Over its kernel field $K'/K$ of degree at most two, $W$ modulo $p^z$ is therefore an actual intertwiner. Its image of exponent $p^z$ embeds in $E_2$ and in $E_1/\ker W$ at this precision. Both are good over $K'$. Their trace difference over the residue field is $a_2-a_1$ at residue degree one and $a_2^2-a_1^2$ at residue degree two. Use (201) and $u(p,e(K'))\le 4e$. Hence the price at $p$ beyond $p^{4b_1+b_2+b_*+2v_p(2)}$ divides $u_* |\Delta|$, where $u_*$ is the largest $p$-power $\le4e$. For $z\le v_p(2)$ that price is 1. No use was made of a characteristic polynomial of a Galois Frobenius acting on the $p$-adic Tate module in good reduction.

Combining both estimates, an integer working for **all** the given copies and all $H$ is
\[
              4\,T_1^4 T_2 T_1(L_\sigma)\,p^{b_*}\,u_*\,|\Delta| .        \tag{210}
\]
Here $\sigma$ is the one chosen Frobenius. By (207), $u_*\le4e$, $|\Delta|\le4q$ and $e,q\le V$, this is $\le V^{960g}$. This proves the claim. In particular a single small prime of the field of the two representatives can be used without adjoining a normal closure or imposing an upper bound on the residue degrees in the input field. The cost is polynomial even when $G_k$ is a nonnormal subgroup of very large index.


### 1.69 A torsion bound polynomial in the extension degree, uniform across isogenies

**PROVED-FULL [theorem | unchecked | universal] under the displayed source hypotheses.** Here is a consequence of the lattice and good-place ideas which does not use a height estimate at all. The point field may have very large residue degrees at every small prime. It need not be normal over the field of the model. In particular this gives a polynomial version of the torsion assertion on $X^6$ with **bounded degree of the coarse parameter**, including all rational parameters, without an upper bound on the height, a bound on the root discriminant, ERH or any Vojta statement.

Let $Y/K$ be a semistable abelian variety of dimension $a>0$, $b=[K:\mathbb Q]$, and suppose $Y$ has good reduction at **at least one** place over the rational prime $p$. Let $L/K$ be any extension of degree $d$ and $A/L$ any abelian variety $L$-isogenous to $Y_L$. Write
\[
 \begin{split}
 r&=2a,\qquad \Lambda_r=(2r^2)^r r^{2r^2},\qquad D_r=(2r+1)^r,\\
 C(r,b,p)&=(2b)^{4b^2}(2p^{rb})^{2r^{rb+1}} .
 \end{split}
\]
Then the **exponent** $N$ of $A(L)_{\rm tors}$ and its order satisfy
\[
 \boxed{\qquad
 N\le\big(C(r,b,p)d^{4D_r}\big)^{\Lambda_r},\qquad
                       \#A(L)_{\rm tors}\le N^r .\qquad}                  \tag{211}
\]
The exponential dependence inside $C$ is on the degree of a field of the **source**, outside the exponent of $d$. For example a fixed small $p$ is enough for every abelian variety over a bounded-degree field having potential good reduction everywhere, by passing to level 15. Distinct sources need not have a common good place for the extension to mixtures below.

The proof uses a finite family of places of good or semistable reduction, but does not require any prime to split in a large torsion field. We will prove a statement for any finite collection of primes $\ell$ on which arbitrary stable lattices have invariant classes. This also allows application to the successive factors of one rational Tate space.

**An elementary lattice lemma.** Write $G=G_K$, $H=G_L$. For a prime $\ell$ take $T=T_\ell Y$ of rank $r$ over $\mathbb Z_\ell$, $V_\ell=\mathbb Q_\ell T$. Suppose a full $H$-stable lattice $\Gamma\subset V_\ell$ has a class of order $\ell^{n_\ell}$ in $(V_\ell/\Gamma)^H$. Take $n_\ell>0$ for just finitely many $\ell$. The lattices may be chosen separately. We claim that there exist a single open subgroup $H_*\subset H$ of index
\[
                          [G:H_*]\le d^{D_r}
\]
and, at a subset of those primes, $G$-stable subquotients $W_\ell$ of $T_\ell Y/\ell^{j_\ell}T_\ell Y$, for suitable positive $j_\ell$, with the following properties:
\[
 \begin{gathered}
 W_\ell\simeq(\mathbb Z/\ell^{m_\ell})^{a_\ell},\quad
                   1\le a_\ell\le r,\quad m_\ell>0,\qquad
                       H_*\text{ acts trivially on }W_\ell,\\
         \sum_{\ell\ {\rm retained}}m_\ell\log\ell
                    \ge\Lambda_r^{-1}\sum_{\ell}n_\ell\log\ell .          \tag{212}
 \end{gathered}
\]
The isomorphism displayed here is of modules, with no triviality asserted for $G$. An empty input is allowed. Retaining a fraction of *logarithmic* orders will permit all the descent fields to be bounded simultaneously.

We first give a filtration operation. Suppose a subgroup $J$ preserves a free module $T'$ of rank $c$ over $\mathbb Z_\ell$ or over $\mathbb Z/\ell^h$, and a submodule $U\subset T'$ with a $J$-invariant surjection $f$ onto $\mathbb Z/\ell^u$, $u>0$. Then in $T'/\ell^m T'$ there is a $J$-stable free direct summand $B$ of positive rank with invariant surjection to $\mathbb Z/\ell^m$, for some $m\ge u/c$. Here direct summand refers to the underlying module. In the finite case $m\le h$. Use Smith coordinates on $T'$, so $U$ has generators $\ell^{b_i} e_i$, omitting zero directions. Put $u_i=\log_\ell\operatorname{ord}(f(\ell^{b_i}e_i))$. The length of the image under $f$ of $U\cap\ell^j T'$ is
\[
                \max\big(\{0\}\cup\{u_i-\max(0,j-b_i)\}_i\big).
\]
It decreases from $u$ to zero. Between successive distinct $b_i$ starting at the least and ending at $h$ or at the final drop, this is a maximum of a constant and a line of slope $-1$. Thus it has a run of $m\ge u/c$ successive drops by 1 with no $b_i$ strictly inside the run, beginning at $j_0$. In
$\ell^{j_0} T'/\ell^{j_0+m}T'\simeq T'/\ell^m T'$ the image of $U\cap\ell^{j_0}T'$ is a coordinate summand, and the quotient of its two $f$-images gives the desired map. All operations defining the image and map are invariant, regardless of the Smith basis.

For the initial application, the preimage of the cyclic subgroup generated by the invariant class is an $H$-stable lattice containing $\Gamma$ with invariant quotient of length $n_\ell$. Scale both lattices by a common power of $\ell$ to put them inside $T$. Apply the operation with $J=H$, $T'=T$. It gives $m\ge n_\ell/r$ and the following state:
\[
 B\subset T/\ell^m T\ \text{a free summand,}\qquad
 f:B\twoheadrightarrow\mathbb Z/\ell^m,\qquad C_0=\ker f .
\]
Both $B,C_0$ are $J$-stable and $f$ is invariant. The kernel is a free summand of rank one less than $B$, also a summand of the ambient module.

Form the two $G$-stable modules
\[
                   S=\sum_{g\in G}gB,\qquad C=\sum_{g\in G}gC_0 .
\]
Two batches of $r$ elements of $G$ can generate these sums by their respective translates. In fact independent uniform choices do so with probability at least $r^{-2r}$. To see this, in $S/\ell S$ the translates of the image of $B$ span a space of dimension $\le r$ by the elementary divisor theorem. Take at most $r$ translates spanning it. Given any proper subspace, translating this spanning list by a common uniform element leaves a spanning list. Thus a uniform translate of $B$ fails to lie in the subspace with probability at least $1/r$. Choose $r$ times and use Nakayama, with the same argument for $C$. The zero module costs no choice. The uniform choices can always be made in a common finite quotient for all currently considered modules.

For a successful choice replace $J$ by $J'$ equal to its intersection with these $2r$ conjugates of itself. Then $J'$ acts trivially on $S/C$, since the selected translates of $B$ generate $S$ and their invariants are taken modulo translates of $C_0$. Write $\ell^t$ for the exponent of $S/C$.

* If $t\ge m/2$, the descending list of its elementary lengths, ending with zero, has a gap $h_1-h_2\ge t/r$ between consecutive lengths. For $D'=S/C$ take $\ell^{h_2}D'/\ell^{h_1}D'$. It is free over $\mathbb Z/\ell^{h_1-h_2}$, nonzero, $G$-stable and fixed by $J'$. Keep it as $W_\ell$.
* If $t<m/2$, the image of $B\cap C$ under $f$ has length at least $m-t$, since $\ell^t B\subset C$. Filter $C$ by partial sums $C_i$ of the selected $r$ translates of $C_0$, starting at zero. Some $f(B\cap C_i)/f(B\cap C_{i-1})$ has length $u\ge(m-t)/r$. It is a trivial cyclic quotient for $J'$ of a submodule of the $i$th translate $g_iC_0$. Indeed take the elements $x$ of this translate admitting $y\in C_{i-1}$ with $x+y\in B$, and send $x$ to the class of $f(x+y)$. This is well-defined and onto. Apply the filtration operation with $T'=g_iC_0$. The resulting summand modulo the new depth $m'\ge m/(2r^2)$ is again a free direct summand in $T/\ell^{m'}T$, because $T'$ was a direct summand before reduction. Its rank is strictly smaller than that of $B$. Continue with $J'$.

There are at most $r$ rounds, since the second case is impossible at rank one. The retained depth is at least $n_\ell/(2r^2)^r$. For simultaneity start all primes together and at each round choose the same two lists, discarding primes still active for which they fail. Each active prime survives conditionally with probability at least $r^{-2r}$, and a finished prime stays finished. The same $J'$ works at every prime and has index at most $[G:J]^{2r+1}$. Taking expectations of the retained weighted sum proves existence in (212). This avoids both a field compositum over all the primes and a factorial-size normal closure.

**Inertia on the retained modules.** Write $\mathcal G$ for the joint image on the $W_\ell$ and $M=|\mathcal G|\le d^{D_r}$. At each retained prime this module embeds in the geometric torsion of a $K$-isogenous copy $Y'$ of $Y$. Indeed take the preimage of its denominator submodule in $Y[\ell^{j_\ell}]$ and quotient $Y$ by it. This construction is over $K$ since the subquotients are $G$-stable. It uses no bound on the isogeny degree. At a place of residue characteristic $q'\ne\ell$, inertia on $W_\ell$ has $\ell$-group image and $(\sigma-1)^2=0$. This follows from the semistable torsion sequence. The period lattice is unramified and the prime-to-$q'$ torsion of the Raynaud extension is unramified by the torus and good abelian schemes. This also follows from the semistable inertia criterion. Each unipotent matrix of this form over a finite $\ell$-power ring has $\ell$-power order, so the group assertion follows by Cauchy's theorem.

At each $v\mid\ell$ of $K$ use the map to the period quotient of $Y'$, then on its kernel the reduction map for the Raynaud semiabelian extension. Let $U_v\subset W_\ell$ be the kernel of both steps. Concretely the first map is to $Y_{\rm per}/\ell^{m_\ell}Y_{\rm per}$ in the torsion sequence. An element in its kernel lifts uniquely to torsion of the Raynaud extension. Such torsion is integral in its semiabelian scheme over a field of definition: multiplication has finite flat kernel there by the extension of the abelian scheme by a torus, or extend by properness on this finite kernel. The last kernel lies in the formal group. Since inertia acts trivially on the period quotient and on the geometric residue points,
\[
    (\sigma-1)^2 W_\ell\subset U_v\quad(\sigma\in I_v),\qquad
    f_\ell=\max_{v\mid\ell}\log_\ell\exp U_v\le m_\ell .
\]
Choose one maximizing $v$ and write $I_\ell$ for the order of its inertia image on $W_\ell$. A point in $U_v$ of order $\ell^{f_\ell}>1$ has initial formal depth at least $1/(b I_\ell)$ in units with $v(\ell)=1$. Indeed the local field killing the entire action on $W_\ell$ has this relative ramification index $I_\ell$. One may split the torus unramifiedly, and the lift to the Raynaud torsion is unique. The depth argument at (201), valid for any smooth commutative formal group, gives
\[
                   \varphi(\ell^{f_\ell})\le b I_\ell .                  \tag{213}
\]
Indeed an initial depth greater than $1/(\ell^{f_\ell-1}(\ell-1))$ reaches the strict torsion-free radius after at most $f_\ell-1$ multiplications. For $f_\ell=0$ use $\varphi(1)=1$.

The simultaneous bound is
\[
                      \prod_\ell I_\ell\le M^2 .                          \tag{214}
\]
Fix any prime $q'$ and project $\mathcal G$ off its $q'$-coordinate if present. For each $\ell\ne q'$ take a $q'$-Sylow subgroup of the image in $\mathcal G$ of the chosen inertia over $\ell$. Its projection to the $\ell$-coordinate has order the $q'$-part of $I_\ell$, by surjectivity there. All its other projections apart from the deleted coordinate are trivial by the preceding semistable assertion. Thus the product of these $q'$-parts divides $M$, as the projected subgroups have disjoint supports. The $q'$-part of $I_{q'}$ also divides $M$. Multiply over $q'$. For $\ell>(2b)^2$ and positive $f_\ell$, (213) gives $\ell^{f_\ell}\le2b I_\ell\le\ell^{f_\ell/2} I_\ell$. Pay a factor $2b$ per smaller prime using (213) directly. This proves
\[
                     \prod_\ell\ell^{f_\ell}\le (2b)^{4b^2}M^4 .           \tag{215}
\]

**Unramified determinants.** Put $s_\ell=\lceil(m_\ell-f_\ell)/2\rceil$ and omit zero $s_\ell$ for this step. The determinant character on $W_\ell$ modulo $\ell^{s_\ell}$ is unramified at **all finite places**. Indeed $(\sigma-1)^2$ vanishes modulo $\ell^{m_\ell-f_\ell}$ at each inertia, using freeness to write $W_\ell[\ell^{f_\ell}]=\ell^{m_\ell-f_\ell}W_\ell$. For any matrix lift $B$ of $\sigma-1$, all eigenvalues of $B^2$ have valuation at least $m_\ell-f_\ell$ since every entry does. Thus the product of $1+$ the eigenvalues of $B$ differs from 1 by valuation at least $(m_\ell-f_\ell)/2$. The determinant belongs to $\mathbb Z_\ell$. This proves the assertion even in small characteristic.

Use the principal ideal $(p)$ of $K$, with **totally positive** generator. Global Artin reciprocity, or its unramified narrow class group consequence, gives
\[
                \prod_{v\mid p}\det(F_v|W_\ell)^{e_v}
                                   \equiv1\pmod{\ell^{s_\ell}},            \tag{216}
\]
where $e_v=v(p)$, $F_v$ is any arithmetic Frobenius lift. There is no class-number factor. We verify that the possible determinants in (216) obey a common polynomial test even when $\ell=p$.

For each $v\mid p$ take the integral monic polynomial $Q_v$ of degree $r$ which is the product of the Frobenius polynomials of the period lattice, the good abelian part, and the torus character-dual lattice twisted by 1. The last roots are $Nv$ times roots of unity. The first have modulus 1 and the middle ones modulus $\sqrt{Nv}$. These rational polynomials are invariant under $K$-isogeny, by the uniformization and good reduction comparison. They have no dependence on $\ell$ or its subquotient. On $W_\ell$ modulo $\ell^{s_\ell}$ we have $Q_v(F_v)=0$. For $\ell\ne p$ use the torsion filtration and ordinary Cayley–Hamilton. For $\ell=p$ the first factor carries the points into Raynaud torsion. The good factor kills the image after reduction in the good abelian part by the **morphism** identity for its Frobenius. Over the algebraic residue field the torus has no geometric $p$-power torsion, so the resulting points are in $U_v$. This gives the claimed congruence by freeness. Equivalently one can apply the two factors on the period and reduced semiabelian quotients directly. No $p$-adic good-reduction Galois eigenvalue assertion is being used.

For $1\le j\le r$ form the monic polynomial with roots
\[
              \prod_{v\mid p}\ \prod_{i=1}^j \alpha_{vi}^{e_v},
                      \qquad Q_v(\alpha_{vi})=0 ,
\]
taking all ordered choices with repetitions, each root listed with multiplicity. Call it $P_j$. This is integral and has degree at most $r^{rb}$. It annihilates the product in (216) for $j=a_\ell$. In fact take the tensor of the free algebras $\mathbb Z[X]/Q_v$, with $j$ copies per $v$. Multiplication by the product of the indicated powers of their variables has this characteristic polynomial, by triangularization over $\mathbb C$. Apply its Cayley–Hamilton identity to the tensor of the Frobenius operators on $j$ copies of the free module at each place, then pass to the top exterior quotient on each group of $j$ copies. This is valid over $\mathbb Z/\ell^{s_\ell}$, even when $j!$ is not a unit or a modular root has no characteristic-zero lift. Consequently $\ell^{s_\ell}\mid P_{a_\ell}(1)$.

Every complex root of $P_j$ has modulus strictly greater than one, by the single good place, and at most $p^{jb}$. Therefore
\[
                  \prod_\ell\ell^{s_\ell}\le\prod_{j=1}^r |P_j(1)|
                                       \le(2p^{rb})^{r^{rb+1}} .           \tag{217}
\]
Combine (212), (215), (217) and $m_\ell\le f_\ell+2s_\ell$. This proves the exponent estimate in (211) for any given choices of the original invariant classes. For the stated application use the $H$-stable lattice pulled back from $T_\ell A$ under a rational isogeny identification and a class of maximal primary order in each factor of the finite group $A(L)_{\rm tors}$. Finally $A[N]$ has order $N^r$.

Several protections in this proof are essential. Using a different collection of conjugates for each $\ell$ in (212) can introduce a product of unrelated degree costs. In (214) linear disjointness of all the individual ramification fields is not assumed. In (216) applying reciprocity only to a single prime over $p$ need not give one. In (217) even one weight-zero choice at **every** place can allow $P_j(1)=0$ if the good-place hypothesis is dropped.


### 1.70 Consequences for the subgroup count and the quaternionic family

**PROVED-FULL [theorem | unchecked | class].** One can take different source fields and different good primes for every simple type, or even specify a geometric product without factoring it. Here is a quantitative version. Let $g>0$ and
\[
     A_{\overline{\mathbb Q}}\sim
        \prod_{i=1}^{s}(Y_i)_{\overline{\mathbb Q}},\qquad
       Y_i/K_i,\quad 1\le a_i=\dim Y_i,\quad [K_i:\mathbb Q]\le b_0 .
\]
Repetitions are allowed. Assume only that each $Y_i$ has potential good reduction at one place over a rational prime $p_i\le P$. Put
\[
 r=2g,\quad b=b_0\,15^{4g^2},\qquad d_*=D\, b^g 3^{16g^4},\qquad
              T_*=(C(r,b,P)d_*^{4D_r})^{rg\Lambda_r}.
\]
For $A/F$ as in §1.1,
\[
                              \#A(F)_{\rm tors}\le T_* .                   \tag{218}
\]
The same bound holds for every $F$-subquotient. In particular whenever $T_*\le(2D)^{\operatorname{ack}(32,g)}$, this proves the literal subgroup count for **every** $r_{\rm list}$ at $T=0$ and for **every** $T$ at $r_{\rm list}=0$. It does not require any analytic lower bound or the existence of a generating point.

Indeed take the compositum of $F$ and the fields $K_i(Y_i[15])$, then adjoin the field of the geometric Hom lattice of the product to $A$. Rank at most $4g^2$ and the mod-three torsion-free kernel give absolute degree at most $d_*$. Write $L$ for this field. The sources are semistable over their respective level fields and good at each prolongation of the selected place by the potential good reduction criterion. On $V_\ell A$ order the rational factors of the product isogeny over $L$. For each factor the intersection of the actual Tate lattice with the earlier partial sum, or its projection modulo that sum, is a full stable lattice on the corresponding rational space. The successive quotients of the divisible group by this filtration are the rational factors modulo those lattices. An invariant class of order $\ell^n$ projects to an invariant class on the last factor of some order $\ell^u$, allowing $u=0$. Its $\ell^u$-multiple is an invariant class of order $\ell^{n-u}$ on the kernel. Iterate downwards. Apply (211) **simultaneously over the primes within each factor** with its own level field for $K$ and the common $L$. This bounds the product of primary orders for that factor by $(C(r,b,P)d_*^{4D_r})^{\Lambda_r}$. Multiplication over $s\le g$ gives the exponent bound and raising to $r$ gives (218).

For a subquotient, one can use a rational splitting over $L$ because the endomorphisms are defined there by rational inversion of the isogeny. Under an equivariant rational projection onto this subquotient add any stable lattice on a complementary summand. This extends its lattice and the invariant classes to the same product of source spaces. This argument works independently of the degree of the original inclusion, quotient or the isogenies used in making a flag.

**An explicit range.** For example, with $w=\log_2(2D)$ one may use
\[
 b\le 2^{26g^2}+\frac{\log_2 w}{64g^2},\qquad
 \log_2 P\le 2^{2^{10g^2}}\sqrt w
 \quad\Longrightarrow\quad
               T_*\le(2D)^{\,2^{\,2^{40g^4}}}.                           \tag{219}
\]
In particular $b_0\le2^{10g^2}$ works for fixed small primes. Here are explicit size checks. We have $\log_2 r\le g$, $\log_2\Lambda_r\le 16g^3+8g^2$, $\log_2 D_r\le 6g^2$, $r^{rb+1}\le 2^{2^{30g^2}}w^{1/32}$. The last bound follows by multiplying the displayed bound on $b$ by $2g^2$. Also $b\le 2^{26g^2+2} w^{1/8}$ by $\log_2 w\le 8 w^{1/8}$. Hence $4b^2\log_2(2b)\le 2^{100g^2}\sqrt w$ and
\[
        2 r^{rb+1}(1+rb\log_2 P)\le 2^{2^{32g^2}}w^{21/32}.
\]
The log of $d_*$ is at most $2^{32g^2}w$ in binary units. These estimates prove (219), with the final comparison to the printed exponent as in §1.25. The hypotheses in (219) are sufficient and deliberately conservative. For a fixed source one may use (218) itself. In this calculation $b$ can be replaced by the maximum **actual** degree of the separate semistable source fields used, changing the compositum bound accordingly.

For $X^6$ use (53), which costs at most four over the field of $t$. Potential good reduction at 2 follows from the division action as in §1.17. Thus (219) proves a genuine polynomial torsion bound, in particular at **every rational coarse parameter** of that section, for arbitrary twists, geometric powers, isogenies and point fields. There is no size condition on the rational parameter and no condition on the two smallest residue degrees in $F$. For a single surface take $g=2$, $b\le4\cdot15^{16}$ and $P=2$. In mixed applications one can allow any CM part as well, even if it does not have a small source field. First quotient by $C_A$ as in §1.3, then multiply (218) for the quotient by $(2D)^{2684354560g^{10}}$ from the all-CM theorem with the explicit analytic input of §1.3. With exponent $2^{2^{41g^4}}$ the same printed comparison holds. The elementary inequality (129) will usually give a smaller numerical bound at modest $D$. Unlike (129), (218) has a **fixed power of the point degree** with a constant depending on the source degree and a prime. No such fixed-power conclusion follows here for arbitrary growing parameter degree.

**Two refinements [theorem | unchecked | class].** When the source is everywhere good, the projection off the $q'$-coordinate in (214) is unnecessary, since the inertia subgroup for $\ell$ is supported on the $\ell$-coordinate alone. Thus one may replace $4D_r$ in (211) by $2D_r$. More generally, suppose a totally positive integral element has ideal $\prod_{v\in J}v^{e_v}$, with $J$ nonempty and containing at least one good place. There is no restriction on the residue characteristics. In the proof of (211) one may replace
\[
                 (2p^{rb})^{2r^{rb+1}}
       \quad\text{by}\quad
          (2Q^r)^{2r^{r|J|+1}},\qquad Q=\prod_{v\in J}(Nv)^{e_v}.         \tag{220}
\]
Use (216) with that generator. The same parameter $\ell$ may occur at some of its prime divisors. At those places the proof already takes the formal subgroup first. Thus a single principal good prime with a totally positive generator suffices, even if the other primes above its rational characteristic are all bad. The finite inertia term may be calculated with $b$ replaced by $\sup_{v\ {\rm finite}} e(v/\mathbb Q)$ in (213)–(215), since this is the only use of $b$ there. For example **bounded absolute ramification indices and one such principal good prime of norm polynomial in $D$** give polynomial torsion even for a growing semistable source degree in (218), provided the common field still has polynomial degree. No narrow class number estimate is being assumed.

<a id="rational-tests"></a>

### 1.71 Three rational evaluations instead of a varying-degree comparison

**PROVED-FULL [implication | unchecked | class].** The following gives a shorter route to the *printed* multiplier, including on the quaternionic surface. The only abc or Vojta input used in §§1.71–1.72 is [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.log_radical_bound], *lines 21–29 and 59–64* *(pinned Tier-1 external import)*, denoted by RA. It is an explicit rational input. No assertion of Lean verification is made. In particular none of the extensions of the transport argument and none of the unpriced constants in TV, UV, EV0 or HA is needed here.

For $x\notin\{0,1\}$ algebraic, let $K=\mathbb Q(x)$, $d=[K:\mathbb Q]$, $H=h(x)$ and $P(X,Y)$ the primitive integral binary minimal polynomial, unique up to sign, with root $[x:1]$. Use
\[
 \begin{split}
 a_0=P(0,1),\quad a_1=P(1,1),\quad a_\infty=P(1,0),\qquad
 H_3&=h(a_0:a_1:a_\infty),\\
                  C_{\mathbb Q}&=T_3(10^9).
 \end{split}
\]
The following are sufficient conditions for the indicated form of (55):
\[
 \begin{gathered}
  \text{some nonzero integers }l_0,l_1,l_\infty
        \text{ have }\ \sum l_i a_i=0,\quad
                 L=\log\max |l_i|,\\
      dH-H_3+3L\le dH/96+(2d)^{200}\\
       \Longrightarrow\qquad
       (47/48)H\le R_K(x)+C_{\mathbb Q}(2d)^{201}.                       \tag{221}
 \end{gathered}
\]
The implication includes the input RA. There is no discriminant term in this test. In particular it is unnecessary that the rational primes contributing to the radical split completely or be prime to the discriminant of the power basis.

Indeed at each rational prime $p$ the product of the primitive integral linear factors of $P$ over an algebraic closure of $\mathbb Q_p$ equals $P$ up to a scalar of valuation zero. This follows by the multiplicativity of the Gauss norm, or by reducing the factors normalized to have at least one unit coefficient. Thus if $p$ divides any $a_i$, some conjugate of $x$ reduces to the corresponding mark in $\mathbb P^1$, giving an actual place of $K$ over $p$ counted in $R_K$. There is no issue of an index of the order generated by $x$. Consequently
\[
                       \log\operatorname{rad}|a_0 a_1 a_\infty|
                                           \le d\,R_K(x).                 \tag{222}
\]
This is one charge per rational prime. If the same prime occurs at several different marks, the corresponding places must be different.

For a rational triple of nonzero signed integers with sum zero, divide by the gcd, change signs and permute so that two positive terms add to the third. Primitivity gives pairwise coprimality. The logarithm of the largest term is the original projective height. Invoke RA with $\eta=1/192$. Its displayed threshold is
\[
 2^{\,2^{\,3\cdot 2^{614400000}}}< C_{\mathbb Q}/2 .
\]
Below the threshold simply add this number to the upper bound for the radical. For a joint height and radical estimate divide the $a_i$ by their common gcd and separately divide the $l_i$ by theirs. Denote the resulting triples by $a'_i,l'_i$. Put $M=\operatorname{lcm}(|l'_i|)$ and $c=\gcd_i |l'_i a'_i|$. Then $c\mid M$ by choosing a unit $a'_i$ at each prime. New primes of the output radical, absent from all the $a_i$, divide $M$ but cannot divide $c$, by primitivity of the $l'_i$. Thus $c$ times the product of all new primes divides $M$. The primitive output has height at least $H_3-\log c$ by the archimedean bound $|l'_i|\ge1$. In all,
\[
       (191/192)H_3\le d R_K(x)+\log M+C_{\mathbb Q}/2
                       \le d R_K(x)+3L+C_{\mathbb Q}/2 .
\]
Substitute the hypothesis of (221). The total relative loss is at most $1/192+1/96<1/48$. This proves (221).

**Full fibres of arbitrary degree.** Let $\phi=[F:G]$ be a rational map over $\mathbb Q$ given by two homogeneous integral forms of the same degree $d$ without a common geometric zero. Suppose it permutes $0,1,\infty$ and
\[
 \phi(x)\in\mathbb P^1(\mathbb Q),\qquad [\mathbb Q(x):\mathbb Q]=d,\qquad
 h_0=\log\max|\text{coefficients of }F,G|\le H/2048+(2d)^{100}.           \tag{223}
\]
There is no ramification requirement and **no upper bound on $d$**. The conclusion of (221) holds.

To prove it write $\phi(x)=[A:B]$ in primitive coordinates. For homogeneous $F,G$ of degree $d$ one has
\[
             h(A:B)\ge dH-(2d-1)h_0-\log((2d)!).                         \tag{224}
\]
Indeed the $2d$ products by monomials of degree $d-1$ give the Sylvester matrix of determinant a nonzero integer. Apply its adjugate to bound that determinant times either coordinate to the power $2d-1$, paying at most $(2d)!\exp((2d-1)h_0)$ at infinity and 1 at the finite places, apart from the common local coordinate factor to the power $d-1$. The determinant drops out on summing. This proof works for any input and image degrees when the degree of the map in (224) is used.

The form $BF-AG$ is proportional to $P$ by the full-degree hypothesis. Its three evaluations, up to signs and a permutation, are
\[
                       u_0 A,\qquad u_1(B-A),\qquad u_\infty B
\]
with $u_i$ nonzero integers of log modulus at most $L_0=h_0+\log(d+1)$. None of $A,B,B-A$ vanishes: otherwise the fibre contains a mark in addition to $x$ and its conjugates, impossible in degree $d$. Multiplying by the two complementary $u$'s gives both a nonzero-coefficient relation of log size $\le 2L_0$ and $H_3\ge h(A:B)-2L_0$. Thus
\[
 dH-H_3+3L\le (2d-1)h_0+\log((2d)!)+8L_0\le dH/96+(2d)^{200}.
\]
Here $(2d+7)/2048\le d/96$ for all $d\ge1$. This proves (223)'s assertion. In particular it covers $x^d\in\mathbb Q$ with $X^d-x^d$ irreducible over $\mathbb Q$, such as **every** $d$th root of a rational prime, by Eisenstein. A family of maps with extra critical values is
\[
                 X\longmapsto (X^d+X)/2,\quad d\ge2.
\]
At a rational value $p/2$ the monic polynomial $X^d+X-p$ is irreducible whenever $p$ is prime and $p>2$ **and** every root has modulus $>1$. The latter follows from $|z|\le1\Rightarrow |z^d+z|\le2$, and irreducibility follows since any two nonconstant monic integral factors would each have constant coefficient of modulus greater than one. This example also shows that a three-branch cover is unnecessary.

Full degree cannot be omitted from this proof. For instance $x=2$ and $\phi(z)=z^5$ give a prime 31 in the image radical, absent from the three evaluations of $X-2Y$. The missing factor of the fibre, not an index of the minimal order, carries that prime. A useful supplement allows **any factor** of a fixed three-branch cover.

### 1.72 A second rational test and the mixed corollary

**PROVED-FULL [implication | unchecked | class] with RA.** Let $\phi=[F:G]$ now have degree $m\ge1$, with integral forms as above, and send each of $0,1,\infty$ into that set. They need not be permuted. Suppose that all geometric branch values are in the set, and $\phi(x)$ is rational, with no assumption on the degree $d$ of $x$ in this fibre. Put $H=h(x)$ and retain the notation $h_0$ for the coefficient bound. Then
\[
     (95/96)H\le R_K(x)+\delta_K+
              (2m+5)h_0+30m\log(2m)+T_3(4\cdot10^8 m).                 \tag{225}
\]
Here are the details of the different and support terms. The primitive squarefree part of $FG(F-G)$ has degree exactly $m+2$ by Riemann–Hurwitz, including the root at infinity. Factor it up to sign as $XY(X-Y)J(X,Y)$ with $\deg J=m-1$. The absolute content $c_0$ of the original product and the largest coefficient of the primitive integral $J$ satisfy
\[
          \log c_0+\log\|J\|_\infty
              \le 3h_0+3\log(m+1)+\log2+(m-1)\log2.
\]
For example dehomogenize at $Y=1$, leaving any factor $Y$ out of the univariate product. The logarithmic Mahler measure is additive and nonnegative on integral polynomials, and at most the log coefficient sum by integration on the circle. Each coefficient of $J$ is bounded by $2^{m-1}$ times its multiplicative Mahler measure by the root factorization. This proves the stated estimate even for repeated original factors. If $\phi(x)$ is a mark, (224) bounds $mH$ and (225) follows. Otherwise $J(x,1)\ne0$.

For every rational prime in the radical of $\phi(x)$ outside $c_0$, and **every** $v$ of $K$ above it, evaluate $F,G$ on primitive local coordinates of $x$. The output is a scalar times integral primitive coordinates of $\phi(x)$, with scalar integral at $v$. Therefore $FG(F-G)$ vanishes on the reduction. This holds even if both $F$ and $G$ vanish modulo the prime. Each such $v$ is a marked contact for $x$ or a zero of $J$ after reduction. The total normalized weight of the latter is at most $(m-1)H+\log(m\|J\|_\infty)$ by the product formula applied to $J(x,1)$ with the local normalizations of the input. Replacing a rational prime by all its upper places costs at most the sum of $(e_v-1)\log Nv/d$, hence at most $\delta_K$ over all primes. It follows that
\[
 R_{\mathbb Q}(\phi(x))\le R_K(x)+\delta_K+
            (m-1)H+\log(c_0 m\|J\|_\infty).
\]
Apply RA with $\eta=1/(96m)$ to a primitive triple for $\phi(x)$, with the below-threshold case as before. The cutoff is $<T_3(4\cdot10^8m)$. Use (224) with $m$ and subtract $(m-1)H$. This gives (225). For example $4x(1-x)\in\mathbb Q$ is allowed, including the degree-two parameters with trace one. The three evaluations in (221) can have a relation supported on just **two** entries here, which is insufficient for its proof.

**Mixed consequence.** Use the simple types, models and field cost of §1.18. Allow also any of the independent unconditional classes of §1.15 with the specified field bounds. For each non-CM parameter $x=j/1728$ or $t$ of §1.17 assume either the condition of (221) (in particular (223)), or the following bounds in (225):
\[
        m\le 2^{100g^2},\qquad h_0\le H/(2048m)+(2d)^{100}+2^{100g^2}.
\]
These alternatives are independent for each type. With
\[
             C_g^{\rm rat}=T_3(2^{128g^2}),\qquad
             B=(2D)^{\,2^{94}(C_g^{\rm rat})^2g^{20}}                    \tag{226}
\]
all three original assertions hold. The stated $B$ is less than the printed $B$ by §1.25. Indeed $(2m+5)/(2048m)<1/96$, so both (221) and (225) imply (55) on the required parameters with $C_g^{\rm rat}$ in place of $\mathscr C$. Take $K=\mathbb Q(x)$ in that argument and use (57)–(58), which also allow nontrivial conjugate isogenies. For a parameter supplied on a different chosen representative, it suffices that the extension and model bounds of §1.16 hold and the endomorphism order on the quaternionic source be maximal as in §1.18. The polynomial degree factors in that proof use the original common field before increasing $M$. All the resulting local tests feed (43) simultaneously. For CM factors the input is again §1.3, including the explicit imaginary-quadratic estimate. The rational case of both elliptic and quaternionic parameters already follows with $m=d=1$, $\phi$ the identity. In particular this handles rational parameters **without restricting the geometric kernels**, without a restriction on the degree of the points, and without bounding any equation of a Vojta cut on a power. It does not give (55) for arbitrary parameters of a given degree.

### 1.73 One maximal toric quotient per type and the absolute gap

**PROVED-FULL [theorem | unchecked | class].** There is a way to use (195) when **all the orders have an arbitrarily large common factor**. It proves the entire printed `HeightGap` assertion with arbitrarily disparate heights and arbitrary multiplicities in the following class. There is no need to bound the size of the original kernel, even on a single isotypic factor.

Use the semistable field $k$ and rational identifications of §1.65, all Hom defined, $d=[k:\mathbb Q]\le V^{1/16}$. Use the original $U,V$ and $m,\alpha,B_{\rm diag}$ of §1.15. The complement may be absent. Require (43) for its types, including the original first Smith test if used. In particular arbitrary CM types with the §1.3 input are allowed. Order the remaining non-CM elliptic types. For each $i$ take **one** pole $v_i$ where the complement and the **later** types are good. Form the quotient $E_i^+$ of $E_i$ by the $k$-stable toric subgroup of largest order $b_{iv_i}$ in §1.65. Put
\[
        h_i^+=1+h(j(E_i^+)),\qquad n_i^+=n_{iv_i} b_{iv_i}.
\]
Require (5) for $E_i^+/k$. This is supplied by (A5), (A5+) or, for example, $n_i^+\log Nv_i/d\ge h_i^+/V$ using the single-place argument of §1.66. For torsion require any one of the following per type.

* (5)'s torsion conclusion holds on all $k$-isogenous elliptic curves, as happens for at most $U-1$ poles over $k$.
* At the chosen place the number of roots of unity over the unramified splitting extension of $k_{v_i}$ of degree one or two is at most $V^3$. For example $Nv_i\le V$ suffices.
* A bound $V^{12}$ on the torsion order on each such curve is available by another test, e.g. (211) with the actual parameters if its numerical bound fits.

Then `HeightGap` holds with $B_{\rm diag}=V^{4\alpha}$. In particular, **one pole per type** on an arbitrary product of powers, these poles distinct, suffices with no hypothesis on their orders, on height ratios, on a residue cardinality, on (196), on the archimedean periods or on any adelic index. Here the one-pole example counts places over $k$. More generally it suffices that each type have at most $U-1$ poles there and the stated ordering. Thus, for instance, take rational
\[
                  j_i=q_i^{-a_i}\qquad
       (q_i>3\text{ distinct primes},\quad a_i\ge1)
\]
with arbitrary exponents, and any CM complement. Each rational prime may split very differently in the common field. The models and field of §1.66 give at most $d<U$ places over each prime. Distinct nonempty pole supports separate the types. The conclusion is about **every** geometric isogeny quotient defined over **every** $F$ in the problem, with the printed constant for its own degree and dimension.

**Choice of representative.** For a split Tate curve with parameter $q$ the quotient by $\mu_b$ is the Tate curve of parameter $q^b$, via $z\mapsto z^b$. Thus the pole order is $n_i^+$ as asserted. This computation is over the unramified splitting extension when necessary. In $E_i^+$ the new $b_{iv_i}$ is **one**. Otherwise the preimage of a larger toric kernel in $E_i$ would be a stable cyclic subgroup of order $b_{iv_i}$ times the new order, toric at that same place. The assertion about the preimage follows also from the degree and the inclusion of all roots of unity of that product order. All these statements are valid at the residue prime.

**Torsion after an arbitrary change of curve.** Given a $k$-isogenous curve $E''$, a $k$-isogeny $E_i^+\to E''$ can be made cyclic by removing a full multiplication subgroup. Indeed the lower invariant factor gives exactly such a subgroup in the kernel, and the quotient is identified over $k$ by the multiplication map. Let $N$ be the cyclic degree. Its kernel meets the Tate toric direction trivially. Otherwise the cyclic kernel would have a nontrivial subgroup of toric points, unique of that order, hence $k$-stable. In particular its projection to the period quotient has order $N$. The kernel of the reverse isogeny is precisely the local toric $\mu_N$ after splitting. To see this, the forward map takes the $N$ toric roots injectively into the reverse kernel, and that entire image is toric by functoriality. Consequently
\[
       \#E''(k)_{\rm tors}\le
            \#E_i^+(k)_{\rm tors}\cdot
               \#\mu_N(k_{v_i}^{\rm split}).                             \tag{227}
\]
The second factor is at most $2d((Nv_i)^2-1)$, since the prime-to-residue-characteristic roots inject into the residue field and the local cyclotomic extension of $p$-power order has degree given by Euler's function over $\mathbb Q_p$. The splitting extension is unramified. This proves the required $V^{12}$ allowance in the second case. More precisely a bound on the roots of unity of orders dividing the actual degrees $N$ suffices. No restriction on the prime factors of $N$ was needed.

Use a flag by actual simple quotients of any quotient over $k$ as in §1.15. Each elliptic step just considered costs at most $V^{12}$. Every remaining simple step has the bound there since the hypotheses on the complement retain their meaning on that step. Thus the total is at most $V^\alpha$. In particular, if $P$ is nontorsion and $B$ is its connected cyclic closure, there is $1\le r\le V^\alpha$ with $rP$ dense under multiples in $B$.

**A single row on this closure.** If $B$ contains none of the ordered types, use (47) or its other cases on $B$. Otherwise let $i$ be the **earliest occurring** one. Use $E_i^+$ as the representative in a rational identification for $B$. All other types of $B$ are good at $v_i$. In (195) on $B$ there are no earlier terms, so its matrix-unit denominator for this type divides $n_i^+$. By (7) a nonzero row $f:B\to E_i^+$, defined over $k$, has cost at most $g^{2g}n_i^+$. Since $f(rP)$ is nontorsion, we get
\[
      g^{2g} n_i^+ r^2 h_A(P)\ \ge\,
      \widehat h_{E_i^+}(f(rP))\ \ge\ V^{-21}h_i^+
           \ \ge\ V^{-21} n_i^+\log Nv_i/d .                            \tag{228}
\]
This cancels the order **exactly**, even if the pole supplies a tiny fraction of $h_i^+$, provided (5) holds. In particular $h_A(P)\ge V^{-3\alpha}$. Use (1)'s packing argument, including $T=0$ and $r_{\rm list}=0$, for the count. The comparison with the printed exponent follows from §1.25. It would be invalid to replace $h_i^+/n_i^+$ by $h_i^+$ for a generating point here.

**A simple strengthening giving all three assertions.** If instead each chosen $n_i^+\le V$, one needs (5) only on the selected $E_i^+$, with no additional torsion hypothesis. Apply (195) on the whole variety in the given order. Since the new toric indices are one, the successive lcm values divide $\prod_{j\le i} n_j^+$. Therefore the proof after (199) applies with $L\le V^g$, including the simultaneous maps and the torsion count via their kernel. This gives all three assertions with $B_{\rm diag}$. In this variant a single pole with a bounded maximal order suffices even when the pole is too small a fraction for the weight condition of (196). No assumption on other multiplicative places, apart from the displayed discrepancy test, is made.



### 1.74 A simultaneous degree bound for cyclic kernels at rational invariants

**PROVED-FULL [theorem | unchecked | class].** For a non-CM elliptic curve $E/\mathbb Q$ and **any** number field $L$ of degree $d$, put
\[
 N_E(L)=\prod_\ell\ell^{r_\ell(L)},\qquad
 r_\ell(L)=\max\{r:\text{some cyclic subgroup of order }\ell^r
                        \text{ is }G_L\text{-stable in }E\}.
\]
Then
\[
                            N_E(L)\le 2^{214}d^2.                         \tag{229}
\]
In particular the order of every cyclic isogeny kernel over $L$ **divides** the same integer. This is also true for any $L$-twist of the curve, since the twisting action is scalar. There is no uniformity assumption on the adelic index. This result will apply simultaneously to all toric directions in §1.65 and to all the other directions of the period lattice. We first prove the bound on the order $N$ of one such subgroup $C$. The same bound on every finite product of allowable prime powers gives the statement by primary assembly, including finiteness of the maxima.

**Inputs and scope.** I used [Rouse, Sutherland and Zureick-Brown, arXiv:2106.11141v6](https://arxiv.org/abs/2106.11141v6), Thm 1.1.6, Lemma 3.1.2 and Table 1, [Furio, arXiv:2412.10340v3](https://arxiv.org/abs/2412.10340v3), Thm 6.5, and [Furio–Lombardo, arXiv:2507.17967v3](https://arxiv.org/abs/2507.17967v3), Cor. 1.5. These are external paper inputs to (229), including the stated conclusions of their modular-curve calculations. The last two are used only at primes at most 37. The PDF SHA-256 digests, in that order, are `7b1ada8521a3a2d4be3b9ab88bc0badd9f8e5561d114722364f0ae2b8453927a`, `b78909f016a5b4516382e8765aa8de4adc01200124900d07d478ac58afe98da4` and `ab3fd381bc07a21774cc00162b7677c347ca98438bc6a4f4f7c6ac94855a8f1f`. I did not use the numerical uniformity assertion quoted from the statements archive in [Țurcaș, §1, A recent announcement](https://arxiv.org/abs/2612.13015v2), nor the conjectural finite classification of all degrees on $X_0(N)$ in [Terao](https://arxiv.org/abs/2507.13199v1). It is enough to control projective orbits, including when a Cartan normalizer persists to arbitrarily high level.

**Small primes.** For $p^a\Vert N$, $p\le37$, the $G_{\mathbb Q}$-orbit of the $p$-primary line has size divisible by $p^{\max(0,a-5)}$. Indeed the first two cases of RSZB give level exponent at most 5 by the stated lemma and table. The fourth case at 7 has level exponent at most two by Furio–Lombardo. In case (iii) use Furio's four alternatives for the lifted image. It either contains the nonsplit Cartan at all levels, contains the principal congruence kernel at level $p^2$, or, after possible adjunction of $-I$, has one of the listed levels $5,3,9$. Adjoining $-I$ has no effect on lines. The full Cartan acts transitively since in the unramified quadratic order every primitive vector is a unit. The number of lines is $(p+1)p^{a-1}$. The principal congruence kernel of level $p^5$ acts transitively on the $p^{a-5}$ lifts of each line of level $p^5$ when $a>5$, by choosing a basis and adding one multiple of $p^5$ in the other direction. The individual orbit sizes divide the simultaneous small-prime orbit size $s_0$ by the stabilizer inclusions. Taking only the indicated coprime parts gives
\[
                  N_{\le37}\le s_0\big(\prod_{p\le37}p\big)^5
                                    <2^{214}s_0 .
\]
This step uses divisibility. Taking the product of twelve separate upper bounds by $d$ would lose a power of $d$ per prime.

**Large primes in a nonsplit normalizer.** By the same RSZB result, for $p>37$ the image is either full or contained mod $p$ in the normalizer of a nonsplit Cartan. In the latter case its residual order is prime to $p$. Over a totally ramified extension of $\mathbb Q_p$ of degree $e\in\{1,2,3,4,6\}$ the curve becomes semistable. For potential good reduction use the short equation and a change of scale of valuation $v(\Delta_{\min})/12$ (the required denominator divides one of $1,2,3,4,6$ by the Kodaira table), and for potential multiplicative use the Tate twist. One can also work over the maximal unramified base. In the ordinary or multiplicative case inertia there has diagonal characters cyclotomic and 1. The first has order at least $(p-1)/e>2$ modulo $p$. A normalizer element with two eigenvalues in the prime field has ratio $1$ or $-1$ since a split element in the Cartan is scalar and an element in the other coset has trace zero. Thus the reduction is good supersingular over that extension.

Here is the ramification detail, to avoid imposing a bound on the level of the Cartan. Normalize $v(p)=1$. All $p$-torsion specializes to zero. In a formal parameter the series $[p](T)$ has linear coefficient $p$ and first unit coefficient at degree $p^2$. If its lower Newton polygon from $(1,1)$ to $(p^2,0)$ has an interior vertex, that vertex has abscissa $p$. In fact the roots of depth above any fixed noncritical positive threshold, including zero, form a subgroup, and the only intermediate cardinality is $p$. The vertex would have ordinate $b/e$ with $0<b<e$. The least positive depth would then be $b/(ep(p-1))$, with denominator divisible by $p$. This contradicts the prime-to-$p$ residual image, since the extension of good reduction has degree prime to $p$ as well. Thus every primitive $p$-torsion point has depth $1/(p^2-1)$. At smaller positive depth $x$ the unique term of least valuation in $[p]$ is the one of degree $p^2$, and at depth at least $1/(p^2-1)$ the output depth is strictly larger than $1/(p^2-1)$. It follows by induction that a point of order $p^a$ has depth
\[
                               \frac{1}{p^{2a-2}(p^2-1)} .
\]
Over the maximal unramified extension of the good field the ramification denominator forces an orbit of a generator of size at least $p^{2a-2}(p^2-1)/e$. Dividing by $\varphi(p^a)$ gives an orbit of its line of size at least
\[
                         (p+1)p^{a-1}/6\ \ge\ p^{a/2}.
\]
By good reduction this inertia acts trivially on **every other** primary part. Thus these lower bounds multiply, independently of the small-prime projection and one another. This argument requires only the residual normalizer containment, even at depths beyond those of a local comparison theorem.

**Large primes with full image.** For each such $p^a\Vert N$, the simultaneous image contains $\mathrm{SL}_2(\mathbb Z/p^a)$ supported solely at that prime. To check this, project the kernel of projection away from $p$ onto $p$. The quotient of the full $p$-image by that normal subgroup is a quotient of the other image. The latter has no composition factor $\mathrm{PSL}_2(\mathbb F_p)$. A subdirect product inherits only composition factors of its projections, by taking one projection at a time and using normality of the projected kernel. Small projections have order prime to $p$, the large normalizer cases are solvable and the other full images have distinct nonabelian simple factors. In the full $p$-image the special linear subgroup is perfect, since elementary generators are commutators with $\mathrm{diag}(2,1/2)$ and $2^2-1$ is a unit. Its surviving image would therefore have to have the missing simple factor. This proves the assertion. These subgroups act transitively on lines of their own levels. Combining the three parts, the orbit of $C$ has size at least $s_0\sqrt{N_{>37}}$, and at most $d$. This proves (229).

One immediate consequence is that on every elliptic isogeny class with a rational non-CM invariant, **all** the elliptic representatives with invariants in $L$ are obtainable from the rational one by cyclic kernels of order dividing (229), up to geometric isomorphism. Indeed a primitive generator of the rank-one geometric Hom from the rational source to an $L$-model has cyclic kernel and Galois acts on that generator by a sign. This statement alone would still leave the full-rank glue of §1.4.


### 1.75 From cyclic degrees to arbitrary stable lattices

**PROVED-FULL [theorem | unchecked | class].** Let $E/\mathbb Q$ be as above, $[L:\mathbb Q]=d$. Inside $M_2(\mathbb Z_\ell)$ write $\mathcal O_\ell$ for the closed $\mathbb Z_\ell$-span of $G_L$ on $T_\ell E$, and put
\[
 a_\ell=\min\{a:\ell^aM_2(\mathbb Z_\ell)\subseteq\mathcal O_\ell\},\qquad
                               T_E(L)=\prod_\ell\ell^{a_\ell}.
\]
These are finite by the open image theorem. This definition is unchanged by $\pm1$ twists. The following integers $M$ may be used, separately.

1. Use $M=1$ if $L$ contains no imaginary quadratic field. Having one real embedding suffices.
2. Use $M=\gcd_{q\,{\rm pole}}(q^2-1)$ if $j(E)$ has any rational prime poles. The orders, number and sizes of the individual poles are unrestricted.
3. Take a finite set $\mathcal R$ of good ordinary rational primes such that for **each** imaginary quadratic field in $L$ some $q\in\mathcal R$ is unramified and inert in that field. Use $M=\prod_{\mathcal R}|a_q(E)|$ where $a_q$ is the trace of arithmetic Frobenius on prime-to-$q$ Tate modules. The traces are nonzero. The same test can use different quadratic twists of $E$ at different $q$, since conjugation on the matrix ring is unchanged.

For each permitted choice we have
\[
 \boxed{\quad T_E(L)\ \le\,
       384 N_E(L)^3
           \left(\max_{\sigma\in G_{\mathbb Q}} N_E(L\,\sigma L)\right)^2 M
                 \ \le\ 2^{1080}d^{14}M .\quad}                          \tag{230}
\]
In fact the contributions from the displayed choices of $M$ can be combined by **gcd**. The first inequality uses no classification of Galois images. In particular the powers of an individual elliptic curve over number fields of odd degree are covered by the first test whenever the rational isogeny identification is defined there. The second test will apply over **every** field needed to split endomorphisms, even when it has many imaginary quadratic subfields.

**An annihilator of the matrix span.** Fix $\ell$ and use $v=v_\ell$, $\epsilon=v(2)$, $r=r_\ell(L)$, $H=G_L$, $a=a_\ell$. Suppress the Tate representation. Every primitive line vector $x$ has
\[
                    \min_{h\in H}v(\det(x,hx))\le r .                    \tag{231}
\]
Otherwise the line modulo $\ell^{r+1}$ would be stable. Conversely this criterion detects the maximal stable depth, by lifting a generator.

Suppose $a>2r$, the only case needing an argument. Smith form and perfectness of the trace pairing give a primitive integral matrix $C$ with $\mathrm{tr}(Ch)=0\bmod\ell^a$ for every $h\in H$. In particular $\mathrm{tr}(C)=0$ at that precision. Then $v(\det C)\le r$. Indeed otherwise, modulo $\ell^{r+1}$ the image and kernel of $C$ are free lines by Smith form. They are equal since $C^2=0$. In a basis with that first vector, $C$ is a unit times $e_{12}$, and the trace test makes this line stable, contrary to (231).

In dimension two the adjugate gives
\[
                 Ch=\operatorname{adj}(h)C\bmod\ell^a .
\]
Apply this to a product in the two possible ways. Since $\operatorname{adj}(xy)=\operatorname{adj}(y)\operatorname{adj}(x)$, the result is $(xy-yx)C=0\bmod\ell^a$ for $x,y\in H$. Thus all of $H$ commutes modulo $\ell^{a-r}$. Choose $x\in H$ whose scalar depth $t$ is at most $r$, possible by (231). Here scalar depth means the largest $t$ such that $x$ is scalar modulo $\ell^t$. Set $A=(x-x_{11}I)/\ell^t$. It is nonscalar modulo $\ell$ and
\[
                 hA=Ah\bmod\ell^m,\qquad m=a-2r,\qquad h\in H.             \tag{232}
\]
In any precision $s\ge1$ the centralizer of $A$ modulo $\ell^s$ consists precisely of $\alpha A+\beta I$. There is a vector $v_0$ with $(v_0,Av_0)$ a basis, since an operator fixing every line over the residue field is scalar. The image of $v_0$ determines a commuting matrix. This proof applies also to the residue field of order two.

If $m>r$, then in **every** integral basis $v(A_{21})\le r$, since otherwise (232) would give an invariant line at depth $r+1$. Also
\[
                          v(\mathrm{tr}(A)^2-4\det A)\le r+2\epsilon .    \tag{233}
\]
Indeed if the valuation were larger then $\mathrm{tr}(A)/2$ would be integral, including at 2, and a characteristic root modulo $\ell^{r+1}$. A primitive eigenvector exists in the cyclic basis above, for example $(\lambda-\mathrm{tr}(A),1)$ for a root $\lambda$. Equation (232) would again make its line stable.

**One simultaneous estimate over the double fields.** For $\sigma\in G_{\mathbb Q}$ let $A^\sigma=\sigma A\sigma^{-1}$ and $r_\sigma=r_\ell(L\,\sigma L)$. An element of $H\cap\sigma H\sigma^{-1}$ of scalar depth at most $r_\sigma$ commutes with both $A$ and $A^\sigma$ modulo $\ell^m$. Subtract its scalar and divide by its content. The same cyclic-basis argument gives, when $m>r_\sigma$,
\[
                         A^\sigma=\alpha A+\beta I\bmod\ell^{m-r_\sigma}
\]
with $\alpha$ a unit. Indeed both matrices are affine in the divided element, and both are nonscalar at the first level.

Let $j=j_\ell$ be the largest $0\le j\le m$ such that the line generated by $A$ modulo scalars is stable under **all** $G_{\mathbb Q}$ modulo $\ell^j$. Stability at zero is vacuous. Put $b_\ell=m-j$, taking $b_\ell=0$ in the case $a\le2r$. If $j<m$, the stabilizer at precision $j+1$ is a proper open subgroup. At least half of the Galois elements for normalized Haar measure therefore satisfy $r_\sigma\ge m-j$. It follows that
\[
                  \prod_\ell\ell^{b_\ell}\le
                  \left(\max_\sigma N_E(L\,\sigma L)\right)^2 .           \tag{234}
\]
Indeed sum $b_\ell\log\ell\le2\int r_\sigma\log\ell$ over $\ell$. The double fields range through a finite list and are of degree at most $d^2$. This is how the proof avoids a normal closure, a product of bounds over different auxiliary primes, or a separate large integer for each Frobenius.

**What can preserve the line.** It remains to show
\[
             j\ \le\ r+4\epsilon+v(24M).                                 \tag{235}
\]
We may assume $j>r+4\epsilon$. At precision $j$ write $A^\sigma=\alpha(\sigma) A+\beta(\sigma)I$. The first coefficient is a continuous multiplicative character, trivial on $H$. By (233) and invariance of the discriminant it satisfies $\alpha^2=1\bmod\ell^{j-r-2\epsilon}$. Put $z=j-r-3\epsilon>\epsilon$. The two signs being distinct at precision $z$, $\alpha$ induces a quadratic character $\chi$ modulo $\ell^z$ in the sense that $\alpha(\sigma)\equiv\chi(\sigma)\in\{\pm1\}$ there. This uses the common divisor bound on $\alpha-1,\alpha+1$.

If $\sigma$ is triangular in some integral basis with diagonal units $\lambda,\mu$, the lower left entry of the conjugation relation gives
\[
                   \mu/\lambda=\alpha(\sigma)\bmod\ell^{j-r}.            \tag{236}
\]
Here (233)'s preceding entry bound is what permits the division. Apply this to a complex conjugation using a primitive integral eigenvector as first basis vector. Its eigenvalues are $1,-1$. Even at 2 we need no integral eigenbasis. Thus $\chi$ is odd. Since it is trivial on $H$, it cuts out an imaginary quadratic field in $L$, which disposes of test 1.

At a rational pole $q\ne\ell$ use a lift of arithmetic Frobenius for the Tate representation, twisted by a common sign if necessary. The diagonal ratio in (236) is $q^{\pm1}$. Its square is 1 modulo $\ell^{j-r-2\epsilon}$. At a pole $q=\ell$ use instead an inertia element with cyclotomic value $u=2$ for odd $\ell$ and $u=3$ at 2. The valuation of $u^2-1$ is at most $v(24)$. Thus (235) holds with the gcd in test 2, **also if the residue prime itself divides the proposed conductor**.

In test 3 choose a detecting ordinary prime $q$ for the field of $\chi$. At $\ell=q$ the ordinary inertia filtration has the same diagonal ratios as above. For $\ell\ne q$ choose its arithmetic Frobenius matrix $S$ on the indicated good model, so $\chi(S)=-1$ in the notation for its Galois lift. The matrix $D_0=2A-\mathrm{tr}(A)I$ satisfies $SD_0+D_0S=0\bmod\ell^z$. The two-dimensional trace identity gives $SD_0+D_0S=\mathrm{tr}(S)D_0+\mathrm{tr}(SD_0)I$. Modulo scalars the class of $D_0$ is twice a primitive class, hence $v(a_q)\ge z-\epsilon$. This proves (235) in the last case as well. If several tests are used, (235) holds for the minimum valuation separately at each prime. Now $a\le 3r+b_\ell+4\epsilon+v(24M)$. Multiplication and (234) give (230), since $2^4\cdot24=384$ and $384(2^{214})^5<2^{1080}$.

**A general real-place version.** The proof through (232) applied to any non-CM $E/L$ with a real embedding gives $T_E(L)\le 2N_E(L)^3$ with its own cyclic degrees. Indeed take $c\in H$ a complex conjugation. If $m>r$, in a basis starting with a primitive eigenvector its commutation with $A$ gives $2A_{21}=0\bmod\ell^m$, whence $m\le r+\epsilon$. For this statement finiteness of the two integers also follows from open image over $L$. It does not give (229) for arbitrary number-field invariants. The odd-character obstruction in (235) also explains why it would be insufficient to apply this last argument over an arbitrary field just because the invariant is real.


### 1.76 Pairwise gcd of trace differences and the mixed theorem

**PROVED-FULL [theorem | unchecked | class].** The following gives a second way out of (196) for the case where every pole order is very large. In particular it gives the **linear** generating-set estimate missing after (228), for arbitrary kernels and unbounded heights, in the class specified here. It also works without any order condition at all at primes of potential good reduction.

Let the non-CM types of $A/F$ have representatives $E_i/\mathbb Q$ as above, with arbitrary multiplicities. Allow in addition the whole CM part of §1.3. Take a field $k_0\supset F$ over which the actual isotypic parts, the isogenies between the non-CM parts and the powers of the chosen representatives, and the endomorphisms of the CM part are defined. Take a further field $k$ as in §1.16 for the estimates (5), (43) and the intrinsic descent. Require $[k:\mathbb Q]\le V^{1/16}$. One can use $k_0=k$ unless applying a test lost on extending the field. Assume (5) over $k$ for the chosen representatives, for example (A5) over $\mathbb Q$ by the proof of §1.2 with $d'\le V^{1/8}$. Also (38) over a field of definition of the elliptic output points **before** level suffices if those points are counted there.

For each $i$ require $T_i=T_{E_i}(k_0)\le V^4$. For each pair $i,j$, with either choice of first index, require
\[
          \max_{\sigma\in G_{\mathbb Q}} T_{E_i}(k_0\,\sigma k_0)\le V^4.   \tag{237}
\]
By (230) both demands hold, for example, if every type has a nonempty pole set with $\gcd_{q\ {\rm pole}}(q^2-1)\le V$, or if $k_0$ is totally real. Indeed $[k_0\sigma k_0:\mathbb Q]\le V^{1/8}$. For a single type (237) is absent and a field $k_0$ having just one real embedding is sufficient for the conductor test. A choice of real field must genuinely define the stated actions and isogenies. No assertion of reality of a full level or CM action field is involved.

For each pair choose any nonempty set of rational primes $q$. Work over a common totally ramified extension of $\mathbb Q_q$ with semistable reduction for the two representatives. One can take absolute ramification at most $e_0=15^8$ by the construction in §1.67 using the two level-15 representations separately. Write $t_{iq}$ for the good trace there or $\pm(q+1)$ at a multiplicative place, with sign given by splitting. Require
\[
                 1\le \Delta_{ij}=\gcd_q |t_{iq}^2-t_{jq}^2|\le V .       \tag{238}
\]
This is empty for one type. All three literal clauses follow with $B_{\rm diag}$ from §1.15. Each of (237)–(238) can be replaced for a pair by a price $\le V^{40}$ valid for all copies as in §1.67. We show why these tests are simultaneous, including over nontotally-real fields and when no small residue degree is available in the splitting field.

**Local price with an arbitrary number of probes.** For the given pair take any finite shared $G_{k_0}$-module on any two $k_0$-isogenous copies of the indicated powers. At $\ell$ with shared exponent $\ell^h$ put
\[
 b_i=v_\ell T_i,\qquad b_j=v_\ell T_j,\quad
 B_\ell=\left\lfloor 2\int_{G_{\mathbb Q}}v_\ell T_{E_i}(k_0\,\sigma k_0)\,d\sigma\right\rfloor,
                   \qquad B=\prod_\ell\ell^{B_\ell}\le V^8 .
\]
Use normalized Haar measure. Equations (208)–(209) apply with just the Galois algebra for (207), since the hypothesis now holds for that algebra itself. In particular the integral maps used to extract the primitive intertwiner are over $k_0$, by the isogenies in the hypotheses and the rational multiplicity rows. For
\[
                    z=h-4b_i-b_j-B_\ell-v_\ell(2)>0
\]
the one primitive $W$ there satisfies $W^\sigma=\pm W\bmod\ell^z$ for **every** $\sigma\in G_{\mathbb Q}$. Indeed the set of elements satisfying this is a subgroup, and the set where the valuation in the integral is at most $B_\ell$ has measure strictly greater than half by the definition of the floor. On that set (209) applies. The subgroup is open by continuity, proving the assertion. Here $B$ is fixed before choosing any of the copies or the shared module.

Fix any $q$ in the test. For $\ell\ne q$ the argument of (209)–(210) using the local Frobenius gives $\ell^z\mid t_{iq}^2-t_{jq}^2$, since both determinant characters give $q$. This also works for the triangular Tate representation. For $\ell=q$, assume $z>v_\ell(2)$ so the sign is unique. As in §1.68 use the kernel of the sign on the local Galois group. The residue extension has degree at most two. In the case with one toric factor also split the torus by the unramified quadratic extension if needed. The final residue degree still divides two, since a degree-two residue extension already splits that torus. The ramification is at most $2e_0$. We may ignore the case with two toric factors or zero trace-square difference because it gives zero in the gcd.

At this precision the image of the primitive intertwiner is a shared subgroup of exponent $\ell^z$ on one curve and a quotient of the other. Good reduction and split multiplicative reduction respectively persist under local isogeny. For two good factors apply (201). The difference of traces is $t_{iq}-t_{jq}$ or $t_{iq}^2-t_{jq}^2$. For one good and one toric factor use (202). If the good trace was $t$, the price before the local multiplier and squaring is $q+1-t$ or $(q+1)^2-t^2$. In all cases the indicated difference divides the nonzero difference of squares. The local $u$ divides $U_0=(4e_0)!$. Therefore a simultaneous price on the pair is
\[
                 4T_i^4 T_j B\, U_0^2\,\Delta_{ij}^2\ \le\ V^{40}.        \tag{239}
\]
The extra 2-power covers $z\le v_\ell(2)$. For the size use $\log_2 U_0\le4e_0\log_2(4e_0)<2^{39}$, whereas $\log_2 V\ge2^{48}$. One can use the gcd over infinitely many probes by taking a finite subset realizing it. There is no appeal to an effective least separating prime.

**The CM pair and the return to the clauses.** On any copy of the CM part the rational Tate image over $k_0$ is commutative. On an elliptic part each of $T_i e_{12},T_i e_{21}$ is in the closed linear span of Galois on the representative. Use the same integral linear combinations on both copies, chosen at a prime at a time. On a copy isogenous over $k_0$ to a power the rational operators are the simultaneous ones on its repetitions, transported by the rational identification. Their commutator kills the common finite module on the CM side and squares to $T_i^4 I$ on the elliptic side. Passing to the limits is legitimate on both actual lattices, or use simultaneous approximation and compactness in the pair of integral endomorphism rings. Thus $T_i^4$ works for the CM pair. This step needs no uniform bound on the full adelic index.

Apply the subset induction of §1.67 with $F_0=k_0$. The individual conductor on the actual $i$th isotypic part divides $T_i$, by stability of its lattice. On the entire variety the matrix-unit denominators then satisfy $c_i(A)\le V^{4+40g}$ and $\operatorname{lcm}_i c_i(A)\le V^{44g^2}$. The proof following (199), with its more generous allowance $V^{129g^2}$, proves the assertion. If using just (38) on $k_0$ for the elliptic rows, use that field for the torsion count on those rows too. The complementary points can still be taken over $k$. This pays for all three clauses, including the maximal-height estimate on a generating set over the **original** field. No part of the absolute discriminant of $k_0$ or $k$ enters the price.

**Two examples.**

* Take arbitrary positive exponents in $j_i=q_i^{-a_i}$ with distinct rational primes $q_i\le U$ and use arbitrary powers, CM partner and geometric isogeny. The single pole gives (A5), $q_i^2-1\le V$, and for a pair $q_i$ itself gives a nonzero difference at most $(q_i+1)^2\le V$ by the Weil bound. This upgrades (228) to the linear height comparison, even with independently growing exponents divisible by an arbitrarily large common integer.
* In (205) replace the two denominators by $(7\cdot13)^a,(7\cdot13)^b$. All pole sets agree and (196) fails for fixed ground degree and sufficiently large $a,b$. Now the small-pole criterion of (230) and the same good traces at 5 give (237)–(238). This supplies all three conclusions for arbitrary kernels between the two powers, within either power and with the CM part, without a residue-degree condition at 5.

The unbounded-size version of the pole test can already be seen on a single axis with $j=(qr)^{-a}$ for distinct rational primes $q,r$. If their two squared residues minus one have bounded gcd, (230) works even with both primes unbounded. For a concrete choice take $q>5$ prime and choose $r$ by Dirichlet, congruent to $3\bmod 8$, to $2\bmod 9$, and to $2$ modulo every prime $p>3$ dividing $q^2-1$. Then $v_2(r^2-1)=3$, $v_3(r^2-1)=1$ and the gcd is 24. This has no restriction on $a$, apart from positivity.

### 1.77 Torsion for all the rational elliptic types without the pole tests

**PROVED-FULL [theorem | unchecked | class].** The torsion part of (1) needs none of (5), (237) and (238). Suppose the total dimension of the non-CM part is $m$ and it is geometrically isogenous to a product of $m$ elliptic curves of rational invariant. The remaining part may be any CM variety. Then, with $d=D3^{16g^4}$,
\[
       \#A(F)_{\rm tors}\le
          (2^{214}d^2)^{2m}\,(2D)^{2684354560(g-m)^{10}} .                \tag{240}
\]
This proves the two boundary cases of the count specified after (218) with the printed constant. In particular the non-CM torsion estimate here is independent of the sizes, number and even existence of poles.

Take the actual non-CM subvariety, defined over $F$ by invariance of its isotypic sum. Use the CM theorem on the quotient over $F$. Choose rational source models. Make their Hom to $A$ rational over one extension $L$ of absolute degree at most $d$ as in §1.70. The successive images of a product isogeny from those models give a flag, each successive quotient $Y$ elliptic and $L$-isogenous to one $E/\mathbb Q$. Dividing an $L$-isogeny by its largest multiplication factor gives an $L$-isogeny $f:E\to Y$ with cyclic kernel $C$. The following lattice argument avoids charging a further kernel size in counting rational torsion.

Put $G=f^{-1}(Y(L)_{\rm tors})$ and write its elementary divisors as $a\mid b$. It contains $E[a]$. For all $\sigma\in G_L$,
$(\sigma-1)G\subset C$. The cyclic intersection $C\cap E[a]$ lies on a free rank-one line in $E[a]$ by primary decomposition. **Any** such line is stable since differences land in that intersection. Thus $a\mid N_E(L)$. Also $|C|G$ is pointwise fixed and has exponent $b/|C|$, since $|C|\mid b$. Hence $b/|C|\mid N_E(L)$. It follows that
$\#Y(L)_{\rm tors}=a b/|C|\mid N_E(L)^2$.
Multiplying up the flag and applying (229) proves (240). This uses the total cardinality of the torsion in each quotient. Lifting individual torsion points through the flag over $L$ is unnecessary.

<a id="quartic-obstruction"></a>

### 1.78 An absolute obstruction on actual quartic points

**PROVED-FULL [counterexample | unchecked | class] to the indicated method for HeightGap.** Return to the first inequality of (1). At fixed degree one needs at least a positive *absolute* lower bound. The earlier $H/(12p^2)$ ceiling for the Bernoulli part can itself grow. Here even the supremum using the **whole local heights** at all bad and infinite places and a large prescribed set of good primes tends to zero in absolute units. This concerns a way of proving the inequality. The constructed global heights are large.

Let $N\to\infty$ through integers, $Z=N^{13/10}$ and $T=\exp Z$. Prescribe **any** finite set $S$ of rational primes with $\sum_{p\in S}\log p\le T$, before choosing the curve. There exist a quartic number field $K$, a semistable elliptic curve $E/K$ with all bad reduction split multiplicative, $j=1/A\in\mathbb Q$, $H=\log A\asymp N^2\log N$, and a nontorsion $P\in E(K)$ with the following properties. For $U$ consisting of all infinite places, all bad places, and all places over $S$, use absolute local weights $w_v=[K_v:\mathbb Q_v]/4$ with the usual convention at infinity. Write $\lambda_v$ for the discriminant-normalized Néron function with singularity $-\log|z|_v$ at zero, so the weighted sum is $\widehat h$. Then
\[
 0\le \sup_{a\in\mathbb Z\setminus\{0\}}
       {1\over a^2}\sum_{v\in U}w_v\lambda_v([a]P)
       \ll N^{-1/10}\log N=o(1),\qquad
 \widehat h(P)\asymp H+\sum_{p\in S}\log p.                              \tag{241}
\]
Every absolute Galois conjugate of the pointed curve, carried back by **any geometric group isomorphism**, gives $P$ or $-P$. Thus including all differences and integral combinations of such conjugates yields the same obstruction. A version for sets chosen *after* seeing $j$, with this last orbit condition dropped, is given below.

For example one may include all primes up to $\exp(Z/2)$. Or include all primes up to $N^2\log N$, in which case $\widehat h(P)\asymp H$. The primes are genuinely diffuse. In the notation of (A5) one has $J=0$, the largest pole weight is $o(H)$, and the sum of pole weights divided by the squares of their integral orders is $o(H)$. Every archimedean component stays in a compact subset of moduli. Although $A$ is rational, taking the bad set of a different twist over a smaller field would change this assertion.

#### Choice of orders and phases

For a large $N$ take $N$ distinct primes $q_i\equiv1\bmod4$ in a single one of $N^2$ equal intervals partitioning $[N^8,2N^8]$. This follows by pigeonholing the prime number theorem for the fixed progression. We will take $N\le r_i<N+L$, $L=\lfloor N^{1/5}\rfloor$, and $0<k_i<r_i/2$. Put
\[
 A_0=\prod_i q_i^{r_i},\quad H_0=\log A_0,\quad d_i=r_i\log q_i,\quad
 W(a)=\tfrac12\sum_i d_i B_2(a k_i/r_i),\quad
 \delta=N^{-7/10},\quad M_0=\lfloor1/(12\delta)\rfloor .
\]
The following two bounds hold for a simultaneous choice, with an absolute $c>0$,
\[
 W(a)\le-c\delta H_0\quad(1\le a\le M_0),\qquad
 \sup_{a>M_0}{W(a)\over a^2}\ll N^{-1/10}\log N.                         \tag{242}
\]

Start with uniform $r$ among the $L$ possible orders, then uniform $t$ on the $r$-grid modulo one. The Bernoulli distribution identity gives
\[
 \mathbb E B_2(at)=\frac1{6L}\sum_r\frac{\gcd(a,r)^2}{r^2}
 \le\frac{\tau(a)}{6N^2}\left(a+\frac{a^2}{L}\right).
\]
Indeed sum $u^2(L/u+1)$ over the divisors $u$ of $a$. Delete the arc $\|t\|<\delta$ and the atom at $1/2$, and renormalize. The discrepancy from length on every interval before deletion is $O(1/N)$. The arc has mass $2\delta+O(1/N)$, and its integrand is at least $1/12$ for $a\le M_0$. The singleton has mass $O(1/N)$. Since $\tau(a)=N^{o(1)}$ uniformly for $a\le N^2$, the conditional mean is at most $-c_1\delta$ up to $M_0$. For every $a\le N^2$ an upper bound is $O(\delta+\tau(a)(a+a^2/L)/N^2)$.

Sort the conditional law by $t$, splitting atoms as necessary into $N$ consecutive strata of equal mass. Each has diameter $O(1/N)$, since on the remaining interval $[\delta,1-\delta]$ its mass on any subinterval differs from length divided by the surviving mass by $O(1/N)$. Draw independently once in each stratum, keeping the denominator label. The range of $B_2(at)$ on a stratum is $O(a/N)$ by the periodic Lipschitz estimate. Hoeffding and a union bound give one sample whose empirical means differ from the conditional means by
$O(a\sqrt{\log N}/N^{3/2})$ simultaneously for $1\le a\le N^2$. Reflect each selected phase to $(0,1/2)$ if necessary, which preserves every test. The actual weights relative to their mean are $1+O(N^{-4/5})$. Both errors are $o(\delta)$ up to $M_0$. Above it, after multiplication by $H_0/a^2$, the four costs are bounded by constants times
\[
 \log N\left(
 {N^2\delta\over M_0^2}+
 N^{o(1)}(M_0^{-1}+L^{-1})+
 {N^{1/2}\sqrt{\log N}\over M_0}+
 {N^{6/5}\over M_0^2}\right).
\]
For $a>N^2$ use $H_0/(12a^2)$. This proves (242). In particular no exchange of a limit over fixed multiples with a supremum over growing multiples has occurred.

#### A model and its conjugates

Let $B_0=2\cdot3\cdot5\cdot7\cdot11\cdot13$. Choose $t$ a multiple of $B_0$ in $[T,2T]$ and put
\[
 b=t^2+1,\qquad A=A_0 b,\qquad \Delta_0=1-1728 A=s^2,\qquad K_0=\mathbb Q(s).
\]
We can arrange
\[
           (A_0,b)=1,\qquad
           \sum_{p\in S,\ p\mid\Delta_0}\log p\ll Z.                     \tag{243}
\]
For a random such $t$, each old prime divides $b$ with probability $O(1/q_i+1/T)$, so their union has probability $o(1)$. Off $B_0$ a prime divides $\Delta_0$ with probability $O(1/p+1/T)$ by counting at most two roots, or no roots if $p\mid A_0$. Sum using $\sum_{p\le T}\log p/p=O(\log T)$ by partial summation from Chebyshev, and $\sum_{p\in S}\log p\le T$ for the error and the tail. The primes dividing $B_0$ cost $O(1)$. Markov's inequality proves (243). All primes of $b$ are $1\bmod4$.

Consider
\[
 E:\ y^2+xy=x^3+(s-1)/864,\qquad
 X=x+1/12,\quad Y=y+x/2,\qquad
 Y^2=X^3-X/48+s/864.                                                        \tag{244}
\]
Its invariants are $c_4=1,\ c_6=-s,\ \Delta=A$. At $p>3$ this gives good reduction away from $A$ and multiplicative reduction at $p\mid A$. At the latter primes $s$ has both signs over $\mathbb Q_p$ and $-c_6\equiv\pm1$ is a square, so both branches are split. At 2 and 3 the two roots of $\Delta_0$ are in $\mathbb Q_p$. On the branch where $v_p(s-1)=v_p(864)$ the equation is integral and good. On the opposite branch change $(X,Y)$ to $(-X,iY)$ with $i^2=-1$ to get that good model. Indeed $v_2(1728)=6$, one factor $s\pm1$ has valuation 1 and the other 5, and at 3 the corresponding orders are 0 and 3. We will get $i$ locally where required.

Take $w\in\mathbb Q$ and set $x=s w-1/12$. Take either ordinate $y$, and put $K=K_0(y)$. Over the algebraic closure $(w,Y/s^{3/2})$ belongs to
\[
        E_0/\mathbb Q:\quad y_0^2=w^3-w/(48\Delta_0)+1/(864\Delta_0).       \tag{245}
\]
In particular, every conjugate transports to one of the two signs. The curve has no CM since $1/A$ is nonintegral, and its group automorphisms are exactly those signs. This also explains why the congruences at the two branches of every old prime can be prescribed by a **single** rational residue class of $w$.

#### Whole local functions at the poles

Take $q=q_i$, $r=r_i$, $k=k_i$ on the branch $s\equiv1$. The Tate parameter is $q_T=q^r c$ with $c$ a unit. Use a point of parameter $z=q^k u$ with $u$ a unit. Put $m=r/\gcd(r,k)$. Its $m$-multiple has unit parameter
$\eta=u^m/c^{k/\gcd(r,k)}$. Residues of $\eta$ run over a coset of size at least $(q-1)/m$, whereas at most $\sum_{j\le N^2} j$ residues have order at most $N^2$. Choose residue order $l>N^2$. Varying $u$ modulo $q^2$ we can arrange
$v_q(\eta^l-1)=1$ since $q\nmid ml$. The intersection with zero of the $a$-multiple in valuation units therefore equals
\[
                 {\bf1}_{ml\mid a}\,(1+v_q(a)).                         \tag{246}
\]
This follows first by the component and unit reductions and then by the lifting-the-exponent formula on $1+q\mathbb Z_q$. The other term of the Néron function is exactly $r B_2(ak/r)\log q/2$.

These prescriptions hold throughout one rational $w$-class modulo $q^{r+3}$. To check this explicitly, the Tate abscissa is the sum over $j\in\mathbb Z$ of $q_T^jz/(1-q_T^jz)^2$ minus $2\sum_{j>0}j q_T^j/(1-q_T^j)$. After division by $q^k$ it is $u+qF(u)$ with $F$ integral and 1-Lipschitz on the unit residue disc. Expand negative indices using the reciprocal. Their first order before division is $r-k>k$. The map is bijective on that disc onto its corresponding image disc by contraction, with differences preserving valuation. Two minimal equations at $q$ differ in abscissa by an integral shift and unit-square scale. The change to $w$ also has unit scale. Our precision thus retains $u\bmod q^2$. The two ordinates give the same functions since they differ by negation. On the other branch use $(-X,iY)$, which preserves $w$ with the changed sign of $s$, and $i\in\mathbb Q_q$. The sum of the intersection terms over the old poles is bounded by $O(N\log N+\log a)$ for $a\ge1$, and is actually zero through $N^2$.

At $p\mid b$ prescribe $v_p(w)=-2v_p(b)$. Here $X$ has that same valuation, so the formal depth of $P$ is $v_p(b)$. The local height of $[a]P$ in units of $\log p$ is $v_p(b)/12+v_p(b)+v_p(a)$. This costs $O(Z+\log a)$ altogether. At a formal depth $u>1/(p-1)$ in absolute units $v(p)=1$, the height of the formal parameter under multiplication is given by depth $u+v_p(a)$. This follows by the formal logarithm isometry on that open disc and applies to all the good-prime uses below as well.

#### Good primes, with exact depth and a count uniform in the curve

At $p\mid B_0$ and at $p\in S$ with $p\mid\Delta_0$, prescribe
$v_p(w)=-6-\lceil v_p(\Delta_0)/2\rceil$. The good model has abscissa of order $-6$ or $-13/2$, giving depth 3 or $13/4$. At 2 and 3 choose the unit so that on the good branch $p^6 s w\equiv1\bmod p^4$. The good abscissa $x_+$ then satisfies $p^6x_+\equiv1\bmod p^4$ since $p^6/12$ is divisible by $p^4$. The square of the completed ordinate on that model, times $p^{18}$, is a unit congruent to 1 modulo $p^4$, by
$x_+^3+x_+^2/4+(s_+-1)/864$. Thus the completed ordinate is nonzero and rational locally. On the opposite branch the completed ordinate is $i$ times such a value. This proves $K$ contains the required local $i$ and has **exactly** degree four, since $-1$ is nonsquare already in $\mathbb Q_2$ and $K_0$ is imaginary quadratic, split there. Formal depth at 2 proves nontorsion. The total cost at these primes is $O(Z+\log a)$ by (243).

It remains to prescribe $w$ at $p\in S$, $p\ge17$, $p\nmid A\Delta_0$. Equation (245) has good reduction and changes to (244) by a unit scale over an extension. Choose its reduction or its unramified quadratic twist so that the group order is prime to $p$, possible since the two orders add to $2(p+1)$. On the chosen group take a point whose order $n_p$ equals the exponent. Its invariant factors are $h_p\mid n_p$, hence $n_p\ge\sqrt p-1>2$. Both signs of the point have the same rational residue abscissa on (245), also in the twist case by using $d' y_0^2=f(w)$ for a nonsquare unit $d'$ and the cubic $f$ in (245). Lift the abscissa modulo $p^2$ so that $[n_p]$ has formal depth exactly 1. Indeed the abscissa is étale there and the differential of multiplication by $n_p$ is a unit. Exactly one of the $p$ lifts makes the depth exceed 1. The ordinate exists by Hensel over the indicated unramified extension for every chosen lift. Thus the local height in units of $\log p$ is
\[
                     {\bf1}_{n_p\mid a}\,(1+v_p(a)).                     \tag{247}
\]
All assertions concern the two signs and persist after field extension with the absolute normalization.

Here is a useful uniform count for (247), independent of the number of primes prescribed. For $p\in[R,2R)$ with $h_p>R^{3/10}$, write the order as $p+1-u=h_p n_p$. All $h_p$-torsion is rational on the chosen reduction, hence $h_p\mid p-1$ by the Weil pairing. Thus $u\equiv2\bmod h_p$ and $p\equiv u-1\bmod h_p^2$. By Hasse the number of possible primes in this range is
\[
 \ll\sum_{R^{3/10}<h\le3\sqrt R}(1+\sqrt R/h)(1+R/h^2)\ll R^{9/10}.       \tag{248}
\]
For the other primes $n_p\gg R^{7/10}$. If $n_p\le a$ then always $p\le(a+1)^2$, and in the latter case $p\ll a^{10/7}$. Summing dyadically, at most $O(a^{9/5})$ primes can contribute. The total of (247) with log weights is $O(a^{9/5}\log(2a))$, including at most $\log a$ from the extra valuations. This uses the order of a point of maximal order on each finite group. Hasse alone on an arbitrary point would not justify the count.

#### Archimedean control for all multiples and simultaneous realization

Take $s$ with positive imaginary part. At infinity use
\[
 \xi=X/A^{1/6},\quad \upsilon=2Y/A^{1/4},\qquad
 \upsilon^2=4\xi^3-\frac{\xi}{12A^{1/3}}+\frac{s}{216 A^{1/2}} .          \tag{249}
\]
The discriminant $g_2^3-27g_3^2$ is 1. The coefficients tend to a nonsingular limit. Use reduced period bases whose two lengths and inverse shortest length are bounded, by continuity on this compact family. The Néron functions are bounded below uniformly, and above by $C+\log^+(1/\operatorname{dist}(z,\Lambda))$ in the elliptic logarithm coordinate. This follows also from the compact product formula for the archimedean Green function after extracting the simple zero of theta. There is no $\log A$ term from a change of equation in the discriminant-normalized function.

Put $L_*=\lceil\exp(100Z)\rceil$. On $\xi=iu$, $1\le u\le2$, the square of $\upsilon$ is negative imaginary with absolute value bounded above and away from zero. On one continuous sheet the logarithm has derivative $i/\upsilon$ of constant argument and magnitude bounded above and below. Choose one bounded lift of the arc. For each $1\le a\le L_*$ the set on which the $a$-multiple is within $L_*^{-4}$ of the period lattice has length $O(a L_*^{-4})$. There are $O(a^2)$ possible lattice points, each cutting length $O(L_*^{-4}/a)$. Some $u$ therefore avoids all those sets. Approximating the target $\xi$ within $L_*^{-7}$ preserves half the separations for large $N$. This gives $\lambda_\infty([a]P)=O(Z)$ up to $L_*$ at every embedding by conjugation and negation.

To realize all finite and infinite targets together let $C$ be the product of the prescribed denominator prime powers for $w$, including $b^2$, and put
\[
 M=A^{10}B_0^4 C^4\prod_{p\in S}p^2,\qquad
             M^2<R_*<2M^2
\]
with $R_*$ prime. The congruences for $w=z_0/(C R_*)$ on the numerator $z_0$ use coprime prime powers dividing $M$. Where $C$ has a positive valuation require a unit numerator, with the extra four digits at 2 and 3. At the old poles and ordinary selected good primes the denominators are units. Choose a representative by CRT and add multiples of $M$ to approximate the real target $w_*=iu A^{1/6}/s$. Move by one further step if necessary to keep $R_*\nmid z_0$. The scaled error is $O(A^{1/3}M/(C R_*))< L_*^{-7}$ for large $N$ since $H/Z\to\infty$. Here
\[
 \log R_*\asymp H+\sum_{p\in S}\log p,\qquad
                  h(w),\ h(x),\ \widehat h(P)\ll\log R_* .               \tag{250}
\]
Indeed $\log C=O(H+Z)$ since primes with valuations from $\Delta_0$ contribute at most $O(\log|\Delta_0|)$ beyond the indicated bases and the latter cost (243). The numerator has size $O(C R_*)$. The last height estimate follows by iterating the upper height inequality for duplication on a Weierstrass cubic, whose coefficients have height $O(H)$ and degree bounded absolutely in the defining coefficients. At $R_*$ the good-prime contribution for $P$ is $(\log R_*)/2$, since the abscissa has valuation $-1$. All bad contributions together are at least $-H/24$, and all infinite contributions at least $-O(1)$. This proves the stated two-sided global comparison. In particular this realization does not require points of height larger than a constant times $H$ for the second example following (241).

For $a>L_*$ a fixed-curve linear forms bound with unspecified dependence on the curve would leave a gap. Use [S. David, *Minorations de formes linéaires de logarithmes elliptiques*, Mém. SMF 62 (1995), pp. 9–10, Th. 2.1](https://www.numdam.org/item/MSMF_1995_2_62__1_0.pdf#page=11), DOI 10.24033/msmf.376, PDF SHA-256 `bb0cd62482600fe471603881d9b4af9fc044104ed9a55c66058035a31cb1eb0b`. In the notation of that theorem use $k=3$ copies of (249), the bounded logarithm $z$ of the point and the two periods $\omega_1,\omega_2$. Poles of $\wp$ are expressly allowed. With nearest-lattice coefficients $b_1,b_2=O(a)$, the form
$a z+b_1\omega_1+b_2\omega_2$ is nonzero since $P$ is nontorsion. The field degree is at most $4\cdot12$ after adjoining $A^{1/12}$. His parameter $h$ is $O(1+H)$, and the point height in his projective cubic normalization is $O(1+\log R_*)$ by (250) or duplication in that normalization. Put
\[
 E_{\rm David}=e,\qquad
 \log V_i=C_1(1+\log R_*),\qquad
 \log B=C_2(1+\log R_*+\log a).
\]
For sufficiently large absolute $C_1$ then $C_2$ these satisfy his (1)–(4), since $|u_i|^2/(|\omega_1|^2\Im\tau)$ is bounded for the three chosen logarithms. The contrapositive bounds the negative log of the distance by
$O((1+\log R_*+\log a)^8)$, with powers $1,4,3$ from the three variable factors on p. 10. As $\log R_*\ll H+T$, this bound divided by $a^2$ is exponentially small in $Z$ for all $a>L_*$. Thus the use of the archimedean product formula really is uniform over the unbounded multiplier range.

Combining the estimates, for $a\le L_*$ the local sum in (241) is at most
\[
              W(a)+O\big(Z+N\log N+a^{9/5}\log(2a)\big).                  \tag{251}
\]
Up to $M_0$ the error is $o(H_0\delta)$ since $(7/10)(9/5)=63/50<13/10$. Above $M_0$ divide by $a^2$ and use (242), in particular $Z/M_0^2\ll N^{-1/10}$. Beyond $L_*$ the finite bounds continue to hold and the new infinite bound suffices. For the lower bound on the supremum the sum is always bounded below by $-H/24-O(1)$ independently of $a$. The diffuse assertions follow from $r_i\ge N$ and the total extra pole weight $O(Z)$. This proves (241).

### 1.79 Scope of the obstruction and the adaptive good primes

**PROVED-FULL [implication | unchecked | class].** Let $F_U(a)$ denote the local sum in (241). Every lower estimate obtained by retaining those places on nonzero multiples and taking a nonnegative combination divided by its exact squared-multiplier cost is at most the right side of (241). The coefficients and the multiples may depend on the point. For a finite probability distribution $\rho$ on distinct integers $n$ of positive variance the ordered pair version has exact denominator
$\sum_{n,m}\rho_n\rho_m(n-m)^2=2\operatorname{Var}_\rho(n)$.
The same conclusion holds for bad-place Fourier attenuation with the **full diagonal charged**. At phase $\theta$ the full energy of $B_2$ is
\[
   \sum_{k\ge1}{1\over\pi^2 k^2}
          \left|\sum_n\rho_n e^{2\pi i k n\theta}\right|^2 .
\]
Multiplying the individual summands independently at each place by any numbers in $[0,1]$ only decreases this. Subtracting $\sum_n\rho_n^2/6$ and multiplying by half the pole weight therefore gives at most the raw off-diagonal Bernoulli contribution. Keep the actual intersections and the other actual off-diagonal terms, or lower bounds for them, and apply (241). Replacing the charge by the diagonal of a truncated kernel, discarding selected negative local heights, or supplying extra places chosen from the numerator and denominator of a point would be a different argument. These distinctions matter even at fixed degree.

**Second order of quantifiers [counterexample | unchecked | class].** There is also a family of $j$'s for which, *for every* $S$ of the indicated budget chosen after seeing $j$, one obtains (241) with some $K,P$, without the condition on the transported orbit. Use $A=A_0$ and take $x$ in $K_0$ without requiring $w$ rational. At the old poles prescribe the same local abscissas as before separately on both branches. At $p\mid B_0$ prescribe absolute depth 3 as before, using $x_+=x$ or $-x-1/6$ on the indicated branches at 2 and 3. At every remaining selected good place, including those above $\Delta_0$, work on (244) over the actual residue field of order $p^f$, $f=1,2$. Choose the prime-to-$p$ group or twist as before and lift modulo the square of the maximal ideal. The initial depth is now $1/e\ge1/2>1/(p-1)$, so (247) is an upper bound. For $f=1$ use (248), allowing two places. For $f=2$ use $n_p\ge p-1$ so at most $a+1$ rational primes contribute. These estimates are unchanged on taking the two signs and extending by the ordinate.

Use $x=z_0/(B_0^6 R_*)$ with $z_0\in\mathcal O_{K_0}$, $M=A^{10} B_0^{28}\prod_{p\in S}p^2$ and $R_*$ as above. The CRT solution set contains a coset of $M\mathbb Z[s]$, even at primes dividing the index of that order, since CRT is performed first in the maximal order. Its two-dimensional approximation error before division is $O(M\sqrt A)$. Another at most two steps by $M$ keep the numerator a unit at all primes over $R_*$. This suffices for the same archimedean argument and (250). Both signs at the other embedding obey the complex-conjugate bound. This proves the alternate statement.

**Why the two quantifiers were separated.** In the rational-$w$ version, a prime $p\ge5$ with $v_p(\Delta_0)$ odd gives a useful adaptive test. The valuation of $X=s w$ is half-integral for $w\ne0$. If negative, $P$ already has formal depth at least $1/4$. If positive, the reduction has $X=Y=0$ by (244), a smooth point of order two. Here $v_p(Y)\ge1/4$ and $Y$ is a parameter near that two-torsion section by the unit $X$-derivative. Multiplication by 2 is étale. In either case
\[
                    \lambda_p([2]P)\ge\tfrac14\log p.                   \tag{252}
\]
This is an absolute local assertion at each prolongation. For example when the log sum of these odd primes is at least $H/4$, already $4\widehat h(P)\ge H/16-H/24-O(1)$ on (244), independently of their sizes. Their total mass **inside the preassigned set** was deliberately controlled by (243). In the adaptive version $w$ can move under conjugation and the half-integral argument no longer applies. Neither version excludes a proof using jointly the parameter field, the point orbit and good primes depending on both. The large contribution at $R_*$ itself is an explicit reminder of what was discarded.


### 1.80 Sharp dependence on the observed ramification, with the curve fixed first

**PROVED-FULL [theorem | unchecked | class].** The size restriction on $S$ can be removed entirely in the second order of quantifiers of §1.79. With the transported orbit retained there is a sharp replacement for that restriction. We give both assertions for one sequence of curves.

Choose the primes $q_i$ of §1.78, set $L=\lfloor N^{1/8}\rfloor$, and assign the $N$ integers $r_i$ from $[N,N+L)$ as evenly as possible, with counts differing by at most one. Fix
$A=\prod q_i^{r_i}$, $H=\log A$, $s^2=\Delta_0=1-1728A$ and (244) **before** choosing any primes to observe. For any finite set $S$ of rational primes, without a size bound, put
\[
      R_S=\sum_{\substack{p\in S,\ p\ge5\\v_p(\Delta_0)\ {\rm odd}}}\log p,
      \qquad F_S(P)=\sup_{a\ge1}a^{-2}
          \sum_{v\mid S,\ v\mid A,\ \text{or }v\mid\infty}^{\rm union}
                            w_v\lambda_v([a]P).
\]
Here and below the sum takes the union once. Vary $P$ among nontorsion points with $x\in K_0=\mathbb Q(s)$, $K=K_0(y)$ quartic and good reduction over $K$ at 2 and 3. In the first infimum require in addition $w=(x+1/12)/s\in\mathbb Q$. There are absolute positive $c,C$ such that, uniformly for **all** finite $S$,
\[
 \boxed{\quad c\,{(R_S-C)_+^3\over H^2}
       \ \le\ \inf_{w\in\mathbb Q}F_S(P)\,
       \le\ C\left({R_S^3\over H^2}+{1\over(\log N)^3}\right),\qquad
       0\ \le\ \inf_{x\in K_0}F_S(P)\,
       \le\ {C\over(\log N)^3}.\quad}                                      \tag{253}
\]
The upper realizations again have $\widehat h(P)\asymp H+\sum_{p\in S}\log p$. Even the semistable ground curve may be fixed before $S$ by working over $K_0(i)$ and allowing quadratic point extensions. Indeed $K$ splits over one of the two dyadic branches and contains $i$ locally over the other in the upper constructions. Thus $K$ and $K_0(i)$ are distinct quadratic extensions of $K_0$, and $K(i)$ has degree eight. Absolute local sums above a given set are unchanged by this enlargement.

In particular for the transported two-sign orbit the threshold for a positive absolute floor from this test is precisely $R_S\asymp H^{2/3}$ in the sense of the two one-sided bounds. A linear slope requires mass on the scale $H$. No claim about whether the full odd radical is small infinitely often is required. For unrestricted abscissas in $K_0$ even including all primes of $\Delta_0$ in the finite list need not help the test on the given cyclic subgroup. This last assertion leaves open differences with conjugates moving $x$.

**Lower bound.** On the rational-$w$ family the depths of (252) persist on all $[2a]P$. Over all infinite places the lower loss is at most a fixed $C_0$ by (249). On the first $l$ consecutive multiples of $2P$, $l\ge2$, use the ordered off-diagonal average as in §1.5. The average of the selected local sums on the differences is at least
$R_S/4-C_0-H/(12(l-1))$ and at most $4l^2 F_S(P)$. The nonnegativity of $F_S$ follows by the lower bound of §1.78. When $R_S>4C_0$, choose $l=1+\lceil H/(6(R_S-4C_0)/4)\rceil$. Use $R_S\le\log|\Delta_0|\le H+8$ to get the first inequality of (253). This argument also gives the same lower bound for $\widehat h(P)$ itself, since all omitted places are good.

**The simultaneous archimedean estimate.** Write $\Lambda_0=2+H+\sum_{p\in S}\log p$. In the arc construction of (249) avoid discs of radius $c_0 a^{-4}$ for each $a\ge1$, in place of the fixed radius. The excluded lengths sum to $O(c_0\sum a^{-3})$ so one sufficiently small absolute $c_0$ works. Up to $a\le\Lambda_0^{100}$ the approximation tolerance $c_0\Lambda_0^{-600}$ is enough for half the separations. Both CRT meshes used above after scaling are $O(\exp(-c_2\Lambda_0))$ with $c_2>0$ and both heights are $O(\Lambda_0)$. We get an archimedean upper bound $O(1+\log a)$ up to this cutoff, and $O((\Lambda_0+\log a)^8)$ thereafter by the identical David substitution. After division by $a^2$ the latter contributes $O(\Lambda_0^{-100})$. This is why an arbitrarily long finite list may be used, however large the resulting height of the constructed point.

**Realizing the residues.** For rational $w$ retain the prescriptions at the old poles and at $B_0$, and charge the exceptional forced depths at the selected odd-valuation primes by $O(1+R_S+\log a)$. At a remaining selected good prime with $v_p(\Delta_0)=2u$, replace $w$ by $w'=p^u w$ and $s$ by $s'=p^{-u}s$. Then $X=s'w'$ and the cubic in (244) becomes
\[
    Y^2=(s')^3\left((w')^3-\frac{w'}{48(s')^2}
                                 +\frac{p^u}{864(s')^2}\right).
\]
The cubic in parentheses is rational and integral at $p$, with unit discriminant there since the scale is a unit. Apply (247) to this cubic or its nonsquare-unit twist. Include $p^u$ in $C$ and prescribe the numerator modulo $p^2$ after cancelling this power in $w'$. It need not be a unit. The denominator cost remains $O(H)$ before the extra prime because the sum of all $v_p(\Delta_0)\log p$ is $\log|\Delta_0|$. This covers even the primes at which the earlier rational model (245) is bad. For the second infimum use the independent prescriptions over $K_0$ from §1.79. In that case replace $R_S$ throughout the upper proof by zero. Thus, up to the new archimedean cutoff, the error in addition to $W(a)$ is
\[
                    O\left(R_S+N\log N+a^{9/5}\log(2a)\right).           \tag{254}
\]
Beyond the cutoff the finite terms still satisfy (254).

**Fixed orders and adjustable deletion.** With a sufficiently large absolute $C_3$ use
\[
             \delta=C_3\left(R_S/H+H^{-1/3}/\log N\right).
\]
If $\delta\ge1/100$ then $R_S\gg H$ for large $N$. Take any allowed $k_i$ and apply $W(a)\le H/12$ and (254) to get the required $O(H)$ upper bound. Otherwise use the deletion of §1.78 separately within each order $r$. In each retained grid make as many equal-mass strata as there are primes already assigned that order. These strata have diameter $O(L/N)$ including the gaps of size $O(1/N)$ in the grid. Independent draws now give the simultaneous error
$O(a L\sqrt{\log N}/N^{3/2})$ up to $N^2$. The original full-grid average is at most twice the bound in §1.78, by the multiplicity of each order. The surviving proportions for each grid are $1-2\delta+O(1/N)$, so dividing by them changes the comparison with the common normalization by $O(1/N)$. Weight perturbation costs $O(L/N)$. For $a\le1/(12\delta)$, all positive errors are $o(\delta)$, uniformly, since
\[
 \frac{L\sqrt{\log N}}{N^{3/2}\delta^2}=o(1),\qquad
 \frac{N^{o(1)}}{N^2}\left(\delta^{-2}+L^{-1}\delta^{-3}\right)=o(1),
 \qquad\frac{L}{N\delta}=o(1).
\]
This gives $W(a)\le-c_3 H\delta$. For $1/(12\delta)<a\le N^2$ the very same three displays after division by $a^2$ give $W(a)/a^2\ll H\delta^3$, and the trivial tail suffices thereafter. The part of (254) other than $R_S$ is $o(H\delta)$ below the cutoff $1/(12\delta)$, since $H\delta^{14/5}/\log N\to\infty$ and $N\log N=o(H\delta)$. Above it that same part divided by $a^2$ is $O(H\delta^3)$. Choosing $C_3$ large absorbs the remaining $R_S$ in the negative window, and $R_S\delta^2\le H\delta^3$ elsewhere. This proves (253).

The comparison is an infimum of the **restricted** height tests over actual points, with the extra good prime outside the observer's finite list. Observing the field or denominator of the eventual point before selecting primes is outside the order of quantifiers. This distinction prevents reading (253) as a counterexample to either height conjecture.


<a id="spectral-regulator"></a>

### 1.81 A cubic polynomial on the matrix of local heights

**PROVED-FULL [theorem | unchecked | universal] for elliptic curves.** This is an unconditional route to a full range of the *last* inequality in `OverGround`. It requires neither a pole hypothesis nor a choice of generating point. Use any elliptic curve $E/F$, put $X=1+h(j)$, $D=[F:\mathbb Q]$, $T_E=\#E(F)_{\rm tors}$ **only in §§1.81–82**, and take any $r\ge1$ independent rational points $P_1,\ldots,P_r$. Write $\mathcal R$ for the determinant in the origin-height pairing with the half as in §1.1. Then
\[
 \boxed{\quad
       {r^r\mathcal R\over T_E^2}\ \ge\,
       (2D)^{-65536r}\ X^{\beta_r},\qquad
 \beta_1=-1,\qquad
 \beta_r={3r^2-2r-24\over 5r+14}\quad(r\ge2).
       \quad}                                                            \tag{255}
\]
The same inequality holds for the archived regulator, since an integral positive degree multiplies the quadratic form. The first five powers are $-1,-2/3,-3/29,8/17,41/39$. In particular the regulator part of `OverGround` holds for **every $r\ge5$**, with the printed constant, including on unbounded twists and diffuse split curves.

For comparison [Autissier–Hindry–Pazuki, *Regulators of elliptic curves*, Th. 1.1, arXiv:1805.03484v2](https://arxiv.org/abs/1805.03484v2), DOI 10.1093/imrn/rny285, have the power $(r-4)/3$ times $(\log(3\max(1,h(j))))^{(2r+2)/3}$ for the full Mordell–Weil regulator divided by torsion squared, with substantially better degree dependence. Their Blichfeldt argument applies to a sublattice too. Here the power of $X$ increases for every $r\ge3$. We make no priority claim. The change is to use the **second and third entrywise powers** of the same positive definite function on the whole configuration, instead of estimating one place at a time.

**The matrix.** Pass to $k=F(E[15])$ of degree $d\le15^4D$. At the multiplicative places put $n_v=-v(j)$ in discrete units and $b_v=n_v\log Nv/d$. At infinity use a reduced complex period ratio $\tau_v$, and put $b_v=2\pi\Im(\tau_v)[k_v:\mathbb R]/d$, counting each complex pair once. Use as $\theta_v$ the Tate component divided by $n_v$ or the coefficient of $\tau_v$ modulo one in the analytic uniformization. These are homomorphisms to the circle. Set
\[
 B_0=\sum b_v,\qquad \sigma^2=\sum b_v^2,\qquad
 F_0=\sum_{v\ {\rm mult}} b_v/n_v^2,\qquad
       f(P)=\sum_v b_v B_2(\theta_v(P))/2 .
\]
The notation $B_0$ is local to this proof. We have
\[
      X/4\le B_0\le7X,\qquad f(0)=B_0/12,\qquad
                     f(P)\le\widehat h(P)+2\quad(P\ne0).                 \tag{256}
\]
For the first use the bounds of §1.2 and $B_0\ge\pi\sqrt3$. The finite intersections are nonnegative. In the complex product choose a sign so that $|q|^{1/2}\le|z|\le1$. After the Bernoulli term the possible negative loss is bounded by $\log2+(|q|+\sqrt{|q|})/(1-|q|)<2$ by bounding $|1-u|\le1+|u|$ in each remaining factor. There is no archimedean diagonal of infinite size in $f$.

On any list of $M$ distinct points of $E(k)$ write $f_{ij}=f(Q_i-Q_j)$. The Fourier coefficients of $B_2/2$ away from zero are $1/(4\pi^2 n^2)$. All entrywise integral powers have nonnegative mean, since products of the characters are characters with nonnegative coefficients, and an ordered pair sum is a modulus squared. Furthermore
\[
       M^{-2}\sum f_{ij}^2\ge\sigma^2/720,\qquad
       M^{-2}\sum f_{ij}\ge F_0/12 .                                     \tag{257}
\]
For the first keep just the pairs of opposite frequencies from one place, using $\int_0^1(B_2/2)^2=1/720$. For the second keep all nonzero multiples of $n_v$ at each finite place. Coincidences between characters, including across different places, only add. These are **ordered pairs including the diagonal**. The bound for the cube only needs its nonnegative mean.

Let $M(t)$ count $E(k)$ points of height $\le t$. For $\sigma\ge256$, the off-diagonal entries for $t=\sigma/512$ are at most $s=\sigma/64$ by (256). Apply the polynomial
\[
                  (x-s)(x+2s)^2=x^3+3s x^2-4s^3 .
\]
Its mean on the matrix is at least $s\sigma^2(3/720-4/4096)>s\sigma^2/320$. Off the diagonal the polynomial is nonpositive, and on the diagonal it is at most $B_0^3$. Similarly when $F_0\ge256$ use (257) directly with the off-diagonal bound $F_0/64$. Hence
\[
 \begin{array}{ll}
 M(\sigma/512)\le2^{15}(B_0/\sigma)^3 &(\sigma\ge256),\\
 M(F_0/512)\le2 B_0/F_0 &(F_0\ge256).
 \end{array}                                                             \tag{258}
\]
For rank one a smaller radius works better. If $\sigma^2/B_0\ge2^{14}$, put $s=\sigma^2/(2048B_0)$, $t=s/8$. Then $4t+2\le s$, and use
\[
             (x-s)(x+B_0)^2=x^3+(2B_0-s)x^2+
                       (B_0^2-2sB_0)x-sB_0^2 .
\]
The mean is at least $B_0\sigma^2/1024$ by (257) and $s\le B_0/2048$. The diagonal is at most $2B_0^3$. This gives
\[
            M(\sigma^2/(2^{14}B_0))\le2^{11}(B_0/\sigma)^2.               \tag{259}
\]
The estimates do not assert that the actual local functions at nonzero differences have a positive third moment. The Fourier comparison on the finite matrix in (256), with the inequality in the displayed direction, allows this polynomial.

**Returning to the regulator.** In the real Euclidean space of the rank-$r$ lattice generated by the list modulo torsion use the cube of side $\sqrt{t/r}$. Differences in it have squared norm $\le t$. Averaging translates over a lattice domain, then including all torsion translates of the distinct differences from one chosen point in the cube, gives
\[
                {r^r\mathcal R\over T_E^2}\ge t^r/M(t)^2 .                \tag{260}
\]
This also follows by lifting each lattice vector into $E(F)$ and then counting its whole torsion coset. The count in $k$ includes these points. The determinant in (260) belongs to the **given** list, of arbitrary finite index in its saturation.

For $X>(2d)^{128}$ let
\[
              u_1=2/3,\qquad u_r=(3r+10)/(5r+14)\quad(r\ge2).
\]
If $\sigma\ge X^{u_r}/(64d)$ then (258) applies, and for $r=1$ even (259) applies since $\sigma^2/B_0\ge X^{1/3}/(7\cdot64^2d^2)$. The bounds in (260) are respectively
$2^{-9r-30}\sigma^{r+6}/B_0^6$ for $r\ge2$ and $2^{-36}\sigma^6/B_0^5$ for $r=1$. These have the powers in (255). Otherwise by Cauchy the archimedean weight is $\le\sqrt d\,\sigma$, so the finite weight is at least $X/2$ by §1.2. Hölder yields
\[
       \sigma^4 F_0\ \ge\,
       \left(\sum_{v\ {\rm mult}} b_v^{5/3} n_v^{-2/3}\right)^3
                      \ge {X^3\over32d^2}.                              \tag{261}
\]
Indeed $b_v/n_v\ge(\log2)/d$. Consequently $F_0\ge X^{3-4u_r}/(32d^2)\ge256$. The second bound of (258) gives $2^{-9r-2}F_0^{r+2}/B_0^2$, with power $(3-4u_r)(r+2)-2=\beta_r$. All the displayed losses in this range are at most $(2d)^{256r}$, including the use of $B_0\le7X$.

For $X\le(2d)^{128}$ put $N=(2d)^{1024}$. As in §1.2 the existence of $6N$ points of height $\le N^{-1/2}$ would give $N$ in one archimedean sector with discrepancy at least $1/(10^4d)$, whereas
$4N^{-1/2}+((\log N)/2+X/12+16/5)/N<1/(10^4d)$.
Use (260) with $t=N^{-1/2}$ and $M(t)<6N$. Since $\beta_r\le r$, the loss relative to $X^{\beta_r}$ is at most $(2d)^{3000r}$ in both ranges. Finally $2d\le(2D)^{17}$. This proves (255).

**The original Néron lattice.** Let $D_{\rm ns}$ be the minimal discriminant mass of §1.13 at additive and nonsplit places **over $F$**. For any nontorsion $Q\in E(F)$ the same local argument at $12Q$ gives
\[
    144\widehat h(Q)\ge D_{\rm ns}/12-h(j)/24-2-J/24-10/24.               \tag{262}
\]
Here it suffices to use $-b_v/24$ at the split and infinite places and (256) at infinity. At the other finite places use the identity component before base extension, as in (37). Thus $M_E\le 2^{14}D(X+\widehat h(Q))$ by $W_E\le D(h(j)+D_{\rm ns})$ and $h_N\le2(X+D_{\rm ns})$. Take a shortest nonzero vector in the given lattice and lift it to $Q$. If $\widehat h(Q)>X$, Minkowski II gives $r^r\mathcal R\ge\widehat h(Q)^r$. Otherwise use (255) and $\beta_r\ge1$ for $r\ge5$. In both cases the $\mathrm{Over}$ bound, and even $M_E$, is paid by
\[
                      ((2D)^{131072} r)^r\, c.\mathrm{reg}(P)
                      \qquad (r\ge5).                                   \tag{263}
\]
No generation hypothesis was used. This gives exactly the indicated ranks in [the last clause of line 372–374](../../statements_only/statements_only/LangSilvermanConjecture.lean#L372-L374). In particular a regulator estimate for the stable height alone would not have completed this step.


### 1.82 The absolute gap reduces to three degrees over the invariant

**PROVED-FULL [implication | unchecked | class].** Let $E/F$ be non-CM, $k=\mathbb Q(j)$, and $P\in E(F)$ nontorsion. Put $X=1+h(j)$ as above. One of the following holds.
\[
 \begin{array}{ll}
 {\rm (i)}&\displaystyle \widehat h(P)\ge (2D)^{-2^{20}} X^{2/17},\\[2mm]
 {\rm (ii)}& \exists\,L/k,\ [L:k]\le3,\ E'/L,\ j(E')=j,\ Q\in E'(L)
      \text{ nontorsion},\qquad
                    \widehat h_{E'}(Q)\le 4D^2\widehat h_E(P).
 \end{array}                                                             \tag{264}
\]
In (ii) $Q$ can be taken to have its **projective orbit** over $k$ of size at most three, meaning the orbit of the point modulo sign on a fixed $k$-model. This is a reduction of the gap in `HeightGap`. The exponent in (i) does not suffice for the linear comparison in `LangSilverman`.

On a short model over $k$ let $R$ be the transport of $P$. It is rational over an extension of $F$ of degree at most two. Let $V_P$ be the rational span of its conjugates over $k$ modulo torsion. Four independent conjugates are defined together over a field of absolute degree at most $(2D)^4$. Apply (255) with $r=4$ there and use Hadamard, since every diagonal equals $\widehat h_E(P)$. The lower bound is
$4^{-1}(2(2D)^4)^{-65536} X^{2/17}$, sufficient for (i). More generally $r$ independent conjugates give the power $\beta_r/r$ with loss $r(2(2D)^r)^{65536}$.

Here is the finite-group fact that handles the complementary case. Any finite rational linear group in dimension $\le3$ has a rational line with orbit of size at most three. Choose an invariant positive metric. In dimension two the rotation subgroup is cyclic of order $1,2,3,4$ or 6 by rationality. Its projective order is at most three. If reflections occur take the rational eigenline of one reflection. In dimension three replace each $g$ by $(\det g)g$, which acts the same on lines. For a nontrivial resulting rotation group of order $h$, count poles of rotation axes on the unit sphere. A pole stabilizer is cyclic. With one order $n_i$ per orbit of poles,
\[
                  \sum_i(1-1/n_i)=2-2/h
\]
by counting the two fixed poles per nonidentity rotation. With two orbits both have size one. With three, the possibilities in increasing order are $(2,2,n),(2,3,3),(2,3,4),(2,3,5)$ by summing reciprocals. The last is impossible since a rational matrix of order five would need a primitive fifth root and hence dimension at least four. In the first case the $n$-orbit has size two. In the middle cases the unique orbit of order two, respectively four, has size six and contains both poles of each such axis. This gives at most three lines. The axes are rational as eigenlines of the nonidentity rotations. Trivial groups and dimension one are immediate.

Apply this fact to $V_P$, on which Galois acts through a finite group. Let $G_L$ stabilize the chosen line with character $\chi:G_L\to\{\pm1\}$. Averaging $\chi(\gamma)\gamma$ over this subgroup gives a nonzero projection since it fixes the line. Some conjugate $R_i$ has nonzero projected class. Its actual stabilizer in $G_L$ must lie in $\ker\chi$, by right invariance of the average. Hence the sum
\[
          Q_0=\sum_{\gamma\in G_L/G_{L(R_i)}}\chi(\gamma)\gamma R_i
\]
is well defined, nontorsion and satisfies $\tau Q_0=\chi(\tau)Q_0$ **as actual points**. There are at most $2D$ terms. The norm inequality gives the stated height, and the sign twist over $L$ makes the point rational. No torsion denominator, permutation-group factorial or normal-closure degree enters the height transfer.

**Rational-invariant consequence.** Suppose the nontorsion height on all non-CM elliptics with $j\in\mathbb Q$ over fields of degree at most 3 is at least $c$, $0<c\le1$. For every elliptic curve over a degree-$D$ field geometrically isogenous to one with rational non-CM invariant, (264) and (229) give
\[
         \widehat h(P)\ge c(2D)^{-2^{21}},\qquad
         \#E(F)_{\rm tors}\le (2^{214}D^2)^2.                              \tag{265}
\]
Indeed a primitive geometric isogeny from the rational model is defined up to sign over $F$. Twist the source by that sign so the map is over $F$. Its degree divides $N_E(F)$ for the rational source, since the twisting action on cyclic subgroups is trivial. Apply (264) to the image of $P$ by the dual isogeny. Use the invariant-factor proof of (240) for the torsion. This proves, on these isogeny classes, the equivalence between a positive absolute gap in those three degrees and `HeightGap` with **some** fixed polynomial exponent for all degrees. For example if $c\ge2^{-a}$ one may take $B=(2D)^{2^{22}+a}$ by (1), including the exact subgroup packing. An unpriced $c$ alone does not certify the printed exponent at small $D$.

**One immediate sufficient condition over arbitrary $k$.** For $\ell=3,2$ respectively, let $R_\ell$ be $[k:\mathbb Q]^{-1}$ times the sum of $\log Nv$ in the first, respectively second, set in (50). For nonzero projected orbits of size $m\le3$ at least one of $2,3$ does not divide $m$. At each prime in that set some extension place over $L$ has ramification index not divisible by $\ell$, by the degree formula. There **every twist** is additive since good reduction forces $3\mid v(j)$ or $2\mid v(j-1728)$ in the respective cases, and multiplicative reduction is impossible. The additive mass of the twist is at least $R_\ell/3$. Applying the off-diagonal average on the multiples of $12Q$ as in the lower bound of (253), with (256) for the possible archimedean degeneration and pole mass, gives a lower bound of order $R_\ell^3/X^2$ once $R_\ell$ exceeds an absolute constant. To use (256) here include the archimedean Bernoulli terms in the nonnegative pair energy and charge the bounded remainder separately. The next section removes the need for both sets of primes and also treats large projective orbits.


### 1.83 A quadratic graph gives two directions from one point

**PROVED-FULL [theorem | unchecked | class].** Let $E/F$ be any non-CM elliptic curve, $k_0=\mathbb Q(j)$, $R=R_2+R_3$ as in §1.82, $X=1+h(j)$. At the other good contacts put
\[
 R'={1\over[k_0:\mathbb Q]}\sum_v\log Nv
\]
over those finite $v$ of $k_0$ at which $j$ is integral and some absolute inertia element at a prolongation sends $j$ to an invariant of a geometrically nonisogenous curve. For every nontorsion $P\in E(F)$,
\[
 \boxed{\qquad
 \widehat h(P)\ \ge\ (2D)^{-131072}
    \max\left\{X^{-1},\ \frac{(1+R)^3}{X^2},\,
                       \frac{(1+R')^5}{X^4}\right\} .
 \qquad}                                                                \tag{266}
\]
For $R'$ one can replace the fifth and fourth powers by the third and second when the orbit modulo torsion in §1.82 has rank at least two. For this display, and this replacement only, cap $R'$ at $X$ if it is larger. No cap is needed on $R$. In particular **either one** of the two special-invariant sets of normalized mass $\gg X^{2/3}$ suffices for an absolute gap, with polynomial losses in the degree and the reciprocal implied constant. This is a useful intermediate scale between (43) and no contact hypothesis. It also supplies a general lower counterpart to the good-prime part of (253). The latter concerned a test on the original cyclic subgroup. Here the proof uses two directions that can lie on different Galois conjugates.

**A surface evaluation lemma.** On the product of two elliptic curves use the product of the origin lines $M$ with degree $M^2=2$. Let $n\ge4$ and take a finite subset $\Gamma$ of this product in characteristic zero such that
\[
 |\Gamma|>2n^2,\quad
 |\operatorname{image}(\Gamma\to X_0/C)|>2n
 \quad\text{for every elliptic subvariety }C\subset X_0,                  \tag{267}
\]
where $X_0$ denotes the product. Then evaluations of $nM$ on $\Gamma+\Gamma$ have full rank $n^2$. If a nonzero section vanished there, its divisor $D_0$ would have all the translates $D_0-v$, $v\in\Gamma$, containing $\Gamma$. A zero-dimensional intersection has at most $2n^2$ geometric points. For example take two general divisors in their common numerical class if available, or argue directly as follows. Start with the curves in one translate. For each such irreducible curve $C$ choose another translate not containing it. The total number of points is at most $\sum_C n M.C\le2n^2$. This proof needs no linear equivalence of the translates.

Thus there is a common curve $C$, and $D_0$ contains $C+v$ for every $v\in\Gamma$. Write $a=M.C$. There are at most $2n/a$ different such curves. If the stabilizer is positive dimensional, $C$ is an elliptic translate, contradicting (267). Otherwise pick a difference of two points of $C$ outside its stabilizer. Its translate intersects $C$ in a set containing an orbit of the stabilizer, which therefore has size at most $C^2\le a^2/2$ by the Hodge index theorem. Then $|\Gamma|\le na\le2n^2$, a contradiction. This proves (267)'s assertion.

**The extra endomorphism on a reduction.** Use a fixed short model $E_0/k_0$ and transport $P$ to $P_0$ over an extension of $F$ of degree $\le2$. Adjoin $E_0[15]$, obtaining a field $k$ of degree $d\le2D15^4$. At each place counted by $R$, use the inertia element in §1.16. It acts on the good reduction via a group automorphism $\alpha_v$ of order $3,4$ or 6. To see the order precisely, the scale has reduced denominator dividing 12, prime to the residue characteristic. An automorphism of an elliptic curve in characteristic $>3$ fixing the origin acts faithfully on the differential and has order dividing 4 or 6. In particular the possible denominator greater than two is as claimed. Replacing the automorphism by its inverse does not change the argument. Its relation in endomorphisms is
\[
                         \alpha_v^2-t\alpha_v+1=0,\quad t=-1,0,1 .
\]
Indeed the order gives the corresponding cyclotomic relation since each nonzero endomorphism is an isogeny. In the same good model the reductions of $P_0,P_0^\tau$ are related by this automorphism, where $\tau$ is the chosen inertia embedding of $k$. Group by $t$ and $\tau$. As in (48), one choice on $k\tau k$ gives primes of weight $G\ge R/(3d^3)$. We can retain just one upper prime per selected lower prime, so also $G\le R\le12X$ by the heights of $j$ and $j-1728$.

On $E_0^2$ take
\[
        Z=(P_0,P_0^\tau),\qquad T(x,y)=(y,-x+t y),\qquad
        \Gamma=\{a Z+b TZ:0\le a,b\le2n\}.                                \tag{268}
\]
At all the chosen primes the graph of $\alpha_v$ is stable under $T$ by the quadratic relation. Thus **all** the evaluations from $\Gamma+\Gamma$ reduce into that graph. For every $(a,b)\ne(0,0)$ the matrix $aI+bT$ is an isogeny since its determinant $a^2+t ab+b^2$ is positive. Hence $\Gamma$ has $(2n+1)^2$ elements. An elliptic quotient killing both $Z,TZ$ modulo torsion would put a common nonzero multiple of $Z$ in $C\cap T^{-1}C$ for its connected kernel $C$. That intersection is finite. Indeed a $T$-stable elliptic direction would be a rational eigenline since $\operatorname{End}^0(E_0)=\mathbb Q$, and the polynomial is irreducible. Thus at least one generator survives nontorsion in every such quotient and (267) applies.

At a good prime the graph in (268) is smooth of $M$-degree two. The conormal calculation in (45), now directly on the surface with $a=2$, $r=1$ and $R_{\rm ev}=n^2$, gives length at least $nR_{\rm ev}/128$ for each full-rank selection when $n\ge128$. This uses only the special-fibre graph, since its regular immersion in the good model has the base parameter and one trivial normal direction in the fibre. Thus by the **global part only** of §1.6,
\[
       n\max_{W\in\Gamma+\Gamma}\widehat h_M(W)
                 +576(5+4X+\log 2+\log n)\ \ge\ nG/128 .                 \tag{269}
\]
The stable height bound follows from (4) and §1.2. If $G\ge1$, take $n=4\lceil 2^{25}X/G\rceil$, so $2^{27}X/G\le n\le2^{28}X/G$, $\log n\le20X$. The second term on the left of (269) is below $2^{15}X$, and the maximum is at most $256 n^2\widehat h(P)$ by the norm inequality. This gives
$\widehat h(P)\ge2^{-72}G^3/X^2$.
If $G<1$, use the first term of (266), which holds with exponent 65536 by (255). Since $1+R\le1+3d^3$ in that case it covers the desired bound. This proves the $R$ assertion. In particular a torsion difference between the two coordinates in characteristic zero would not invalidate the grid.

**Nonisogenous conjugates.** Use $E_0\times E_0^\tau$ with the good-fibre identification at the primes in the definition of $R'$. If there are two independent conjugates $P_1,P_2$ over $k_0$, include both in $k$, with $d\le(2D)^2 15^4$. Take the two generators $(P_i,P_i^\tau)$. Again the grid (268) with those generators has full cardinality. The only elliptic directions are the axes, and the projections each have a nontorsion generator. If there is only one conjugate direction use $Z=(P_0,P_0^\tau)$ and $\Gamma=\{aZ:0\le a\le2n^2\}$. The same two projections are nontorsion and (267) still holds. The height bound on the sum grid is now $32 n^4\widehat h(P)$. Group the primes by $\tau$ as before and use $G$ equal to the minimum of their weight and $X$, so $G\ge\min(R',X)/d^3$. Formula (269) gives $\widehat h(P)\ge2^{-126}G^5/X^4$ for $G\ge1$. For the two-generator grid the cubic bound applies. The same small-$G$ argument as above proves (266) with the stated exponents since $d\le(2D)^{18}$. In particular there is no use here of a generic good-reduction isomorphism between the two curves over the number field.

**Consequences for the count.** In a rational non-CM invariant class with $1+R\ge X^{2/3}/C$ and $C\ge1$, the dual cyclic map in (265) gives $\widehat h(P)\ge(2D)^{-2^{20}} C^{-3}$ on **every** elliptic representative over $F$. This uses the rational representative for the contact sum, whatever the invariant of the output curve. With (240) and (1) this proves the whole of `HeightGap`, for example with $B=(2D)^{2^{21}} C^3$ rounded up to an integer. For the printed statement use any $C$ keeping that price in budget, such as $C\le(2D)^{2^{20}}$. For an arbitrary invariant (266) gives the gap, and one still needs torsion for the count. This is the reason for keeping the two estimates separate.


### 1.84 The ordinary matrix cube improves the low ranks

**PROVED-FULL [theorem | unchecked | class].** There is a second use of positivity giving a better exponent for $1\le r\le5$. In (255), including its explicit degree loss and the $T_E^2$ in the denominator, replace $\beta_r$ by
\[
          \beta_r^*=\max\left(\beta_r,\ {2r^2-r-12\over4r+9}\right).
                                                                            \tag{270}
\]
The new powers through rank five are $-11/13,-6/17,1/7,16/25,33/29$. Thus already **three independent conjugates** imply a gap growing like $X^{1/21}$ up to a polynomial degree factor. With ranks at least five (263) still applies. This argument uses matrices of all the places at once and charges the diagonal once. It does not reinterpret a nonnegative Fourier lower bound at one bad place.

**Matrix inequality.** Let $F=(f_{ij})$ be the matrix of §1.81, positive semidefinite by the character expansion. Write $U=B_0/12$. Suppose $f_{ij}\le s$ off the diagonal, $0<s<U$. Put
\[
             B=(U-s)I+s{\bf1}{\bf1}^{t},\qquad A=B-F .
\]
Although $A$ need not be positive semidefinite, it is **entrywise nonnegative**. Hence $\operatorname{tr}(A^3)\ge0$. Moreover $A\le B$ in symmetric-matrix order. The positive eigenvalues of $A$ have sum of cubes at most $\operatorname{tr}(B^3)$ by the minimax principle. The negative eigenvalues have sum of absolute cubes at most that same quantity by the nonnegative trace. Using the Schatten 3-norm triangle inequality on $F=B-A$ gives
\[
 \frac{M^3\sigma^4}{720^2 U}
       \le\operatorname{tr}(F^3)
       \le(1+2^{1/3})^3\operatorname{tr}(B^3)
       \le12\big((U+Ms)^3+M U^3\big).                                    \tag{271}
\]
The first inequality is $\operatorname{tr}(F^2)^2\le\operatorname{tr}(F)\operatorname{tr}(F^3)$ on the eigenvalues, with (257) and $\operatorname{tr}(F^2)=\sum f_{ij}^2$. Here $F^3$ is an **ordinary matrix product**. For an alternate verification, the spectral radius of $A$ is $\le U+Ms$ by entrywise nonnegativity and domination by $B$ in symmetric-matrix order. The largest eigenvalue of $F$ is $\le2(U+Ms)$. The remaining ones interlace those of $(U-s)I-A$ after the rank-one update. Cube them using $(x+y)^3\le4(x^3+y^3)$ for nonnegative parts and the bound on the negative eigenvalues of $A$. This gives the same upper estimate.

Set $Z=(\sigma^4/B_0)^{1/3}\le B_0$. If $Z\ge2^{14}$, use $s=Z/2048$ and $t=s/8$, so $4t+2\le s$. In (271) bound $(U+Ms)^3\le4U^3+4M^3s^3$. The left coefficient of $M^3 Z^3$ is $12/720^2$ and $48/2048^3$ is smaller than half that. It follows, with slack, that
\[
                  M(Z/2^{14})\le 2^{12}(B_0/\sigma)^2 .                 \tag{272}
\]
In particular the count has the same power as (259) at a bigger radius. For the perfectly balanced list of $n$ equal weights the two radii before absolute constants are $B_0/n$ and $B_0/n^{2/3}$.

Use the same proof of (255), with $u_r=(5r+12)/(8r+18)$ for the second candidate in (270). If $\sigma\ge X^{u_r}/(64d)$ and $X>(2d)^{128}$, then $Z\ge X^{(4u_r-1)/3}/(2^9d^{4/3})\ge2^{14}$. This uses $B_0\le7X$ and $u_r\ge5/8$. By (260) the estimate is at least
\[
             2^{-14r-24}\,
             {\sigma^{(4r+12)/3}\over B_0^{(r+12)/3}} .
\]
Otherwise use (261) and the second bound of (258) with $3-4u_r\ge1/3$. Both powers are exactly $(2r^2-r-12)/(4r+9)$. The losses in this range again fit $(2d)^{256r}$ and the bounded-height part of §1.81 is unchanged. The two formulas agree at $r=6$, with (255) preferable above six. This proves (270).

**The remaining small orbit.** In (264) replace $2/17$ by $1/21$ in (i), keeping its loss. The proof now uses three conjugates over degree at most $(2D)^3$. Alternative (ii) is needed only for ranks **one and two** of $V_P$. In rank one one can always take $L=k$. In rank two with no invariant line the image in the projective orthogonal group is cyclic or dihedral with projective rotation order two or three. The corresponding degree-two or degree-three orbit of lines suffices. This identifies the remaining small representations without making an assertion about the torsion translates in the original orbit.

There is also a strengthened count that does not assume a generator. For a rank-$r$ subgroup $\Gamma$ choose the $s$-dimensional rational span of its points of height $\le T$ modulo torsion, $s\le r$. If $s>0$, $s$ independent such points show that the covering radius of the lattice on this span is at most $s\sqrt T/2$ by taking a centered parallelepiped in the sublattice they generate. Translate fundamental Voronoi cells of the full subgroup lattice on the span. Inside the enlarged ball of radius $(1+s/2)\sqrt T$ this gives
\[
     \#\{P\in\Gamma:\widehat h(P)\le T\}
          \le \big(2(1+s/2)\sqrt{s}\,(2D)^{32768}\sqrt T\big)^s
                     X^{-\beta_s^*/2} .                                 \tag{273}
\]
Use the upper bound $2^s$ on the unit ball volume and (270) on a basis of that lattice. The torsion factor in the regulator bound cancels the possible number of lifts. At $s=0$ use the actual torsion cardinality. For $s=1,2$ the exponent of $X$ on the right is positive, and $s$ is not controlled by a fixed function of $D$ here. Thus (273) is not the full archived count.


### 1.85 The exact count when the sublevel spans at least three directions

**PROVED-FULL [theorem | unchecked | class].** For every elliptic curve over every number field, every archived embedding, every subgroup of rank $\le r$ and every integer $T\ge0$, suppose the points of the subgroup in $c.\mathrm{canon}\le T$ themselves span rank $s\ge3$ modulo torsion. Then the exact `HeightGap` count holds with $B=(2D)^{131072}$, including all torsion translates. No estimate on the torsion group is assumed.

Work inside that span. Since the embedding height is the origin height times an integer $\ge1$, the larger origin ball of radius $\sqrt T$ there has the same spanning property, and $T\ge1$. If $s\le\log_2 X$, use (273) with $\beta_s^*/s\ge1/21$ by (270). The elementary bound $\sup_{x\ge1}x^{3/2}2^{-x/42}<2^{12}$, by differentiation, gives at most
\[
                       \big((2D)^{32782}\sqrt T\big)^s .
\]
If $s>\log_2 X$ and $X>(2d)^{128}$, first note
\[
                            M(1)\le(2D)^{18000}X.                         \tag{274}
\]
In this range $\sigma^2\ge B_0(\log2)/d$ since each weight is at least $(\log2)/d$. Thus $Z\ge(X/(10d^2))^{1/3}\ge2^{14}$ and (272) gives (274). For $X\le(2d)^{128}$ **use the small-height gap directly**. The $6N$ multiples argument of §1.81 gives $\widehat h(P)\ge(2d)^{-2566}$ for nontorsion points and $T_E<6N$. Hence the packing proof of (1) with this gap proves the desired count for every $s$, without (274).

When (274) applies, choose a maximal collection in the sublevel with mutual distances $>1$ in the Euclidean space modulo torsion. There are at most $(1+2\sqrt T)^s$ of them by disjoint balls. Each remaining cluster translates injectively into the origin sublevel of height 1, with the torsion coordinates retained, so its size is at most (274). Since $X<2^s$ the count is at most $(2D)^{18000}(6\sqrt T)^s$. Both bounds fit $B(1+\lfloor\sqrt{BT}\rfloor)^r$. Finiteness also follows from Northcott. The rank condition on the actual sublevel is important. A subgroup can have large rank with only one short direction at a chosen height.

In particular the single elliptic curve problem now has the following explicit exceptions to these partial results.

* The regulator estimate (263) leaves ranks 1 through 4. The non-CM rank-one generating and real-sublevel comparisons still require a linear height estimate.
* The nontorsion gap from (270) and (264) leaves orbit ranks 1 and 2, up to a signed trace of degree at most three. The count above leaves sublevel ranks 0 through 2. The two ranks measure different things.
* For an arbitrary non-CM invariant, torsion still matters at rank zero. The two exceptional-invariant channels of (266) and the classes of (240) can be used without any restriction on the sublevel rank for the respective conclusions stated there.


<a id="qm-eight"></a>

### 1.86 Eight directions on the compact quaternionic family

**PROVED-FULL [theorem | unchecked | class].** Return to the geometrically simple principally polarized source of §§1.17 and 1.37 with its fixed compatible $\mathcal O$-marking and the order basis of (124). The argument will apply to every embedding on that surface. Put $X=1+h(t)$, $k_0=\mathbb Q(t)$ and
\[
 R_0,\ R_1,\ R_\infty=
 \frac1{[k_0:\mathbb Q]}\sum_v\log Nv
\]
with the three **separate** sums over $v\nmid6$ having respectively positive odd $v(t)$, positive odd $v(t-1)$, and negative odd $v(t)$. Let $R_{(2)}$ be their second largest. Work over a number field $k$ of degree $d$ containing the given field $F$, $k_0$, the marking, a symmetric representative of the compatible principal line $\Theta$, the models and identifications of §1.17, and level 15. Then every nontorsion $P\in Y(k)$ satisfies
\[
 \boxed{\quad
 \widehat h_\Theta(P)\ \ge\ 2^{-80}\frac{R_{(2)}^2}{d^7 X},\qquad
 \min\big(c.\mathrm{canon}(P),\mathcal R(P)^{1/4}\big)
       \ \ge\ 2^{-82}\frac{R_{(2)}^2}{d^7 X}.\quad}                       \tag{275}
\]
In the second assertion take $P$ rational on the actual surface over the field of the embedding. The convention for $\mathcal R$ is the **half**-pairing of (124). A square-root scale rather than the two-thirds scale in (127) is enough when the weights are in two independent marking classes. No toric degeneration, arithmetic Vojta, regulator proportionality for a marked point or discarded ramification of a point field is used.

For an actual $F$-form of the specified source we can take $d\le(2D)^{2^{16}}$. For example first adjoin all endomorphisms, of relative degree $\le3^{256}$, which also defines the action. Its coarse image $t$ is then defined. Include (53) at further degree at most four, the full Hom of the two surfaces by the mod-three lattice argument, and the level as in §1.16. A symmetric representative can be obtained over bounded degree. On the Jacobian use a Weierstrass point of the binary sextic, of degree at most six, and pull back under the geometric polarized isomorphism, which is defined over the Hom field. Alternatively for a specified symmetric principal class the symmetric representatives form a torsor under the dual 2-torsion, and the representative can be rigidified along zero. These factors fit the stated bound. The construction concerns forms of the source. It would require an additional price to transport (275) over an arbitrary isogeny.

#### A quadratic equation in the special-fibre centralizer

Each of the three odd branches has an inertia element moving the $\mathcal O$-mark by a distinct $w_l$, $l=2,3,6$, by the Klein four cover in §1.17. Indeed the two square roots there change sign in the three distinct nonzero patterns. Use one such element per place, put $\tau=\sigma|_k$, and choose the $\mathcal O$-linear isogeny $\phi_\tau:Y^\tau\to Y$ of degree $l^2$. For fixed $\tau$ use the same isogeny at every relevant place. Its pullback of $\Theta$ is numerically $l\Theta^\tau$. To see this, $\phi_\tau^\dagger\phi_\tau$ commutes with the action by compatibility of the two Rosati involutions, hence is central in $B_6$. Positivity and the degree give exactly $l$. At a chosen good place over $k\tau k$ and a prolongation defining $\phi_\tau$ form
\[
         J=\bar\phi_\tau \iota^{-1}\in\operatorname{End}(\bar Y),\qquad
          J^\dagger J=l,\qquad [J,\bar{\mathcal O}]=0 .
\]
The identification $\iota$ of (42) respects the two actions and polarizations. Here $\bar Y$ means the geometric special fibre.

There is an integer $a$ with
\[
                      J^2-aJ+l=0,\qquad |a|<2\sqrt l .                  \tag{276}
\]
For details take a prime of comparison away from 6 and the residue characteristic. The four-dimensional rational Tate space is a tensor product of the standard two-dimensional module of the split quaternion algebra and a two-dimensional multiplicity space. The alternating polarization is a symmetric form on the first factor times an alternating form on the second. Indeed Rosati on the first matrix algebra is orthogonal, as seen from the formula with $\mu$ of §1.17. Its adjoint symmetric form is unique up to scalar, and evaluating the alternating pairing at two multiplicity vectors yields such a form. Thus on the centralizer the adjoint is two-dimensional symplectic adjugation. The matrix of $J$ there has determinant $l$, and its characteristic polynomial on the whole space is $(z^2-az+l)^2$. The integral characteristic polynomial of an endomorphism gives $a\in\mathbb Q$ from the cubic coefficient and $a^2\in\mathbb Z$ from the quadratic coefficient, hence $a\in\mathbb Z$. Cayley–Hamilton and faithful specialization to the Tate module give the relation. The adjoint norm of $2J-a$ equals $4l-a^2$. Positivity gives the strict bound since $l$ is nonsquare. In particular at most nine values of $a$ occur. This argument applies also at supersingular primes.

For a fixed $\tau$ we can use a single field defining $\phi_\tau$ and retain every prime above the selected ones. Summing the normalized $\log Nw$ after extension could lose a ramification factor. Here there is **no** such loss since the Hom field over $k\tau k$ is unramified at good primes by the same faithful Tate-module argument as in §1.37. After grouping by $\tau$ and $a$, a branch of weight $R_j>0$ gives one group having weight
\[
                         R_j/(9d^3)\ \le\ G\ \le\ R_j\le X.               \tag{277}
\]
Use one prime in $k\tau k$ for each selected base prime, before prolonging, as in (48). In particular $G\ge1/(9d^4)$. Terms with different $\tau$ need not be in a common extension.

#### The only possible collapse of the eight directions

Write $B=B_6$ for this paragraph and work on points tensored with $\mathbb Q$. Put
\[
 Q=\phi_\tau P^\tau,\qquad Z=(P,Q),\qquad T(x,y)=(y,-l x+a y).
\]
In $Y^2$ use the eight points
\[
              e_i Z,\quad e_i T Z\quad(1\le i\le4),                     \tag{278}
\]
with diagonal left action. All their integer combinations reduce to the graph of $J$, by (276) and commutation. If $P,Q$ are left $B$-independent, so are $Z,TZ$, by the first coordinate. If $Q=\gamma P$ for $\gamma\in B$, the kernel of
\[
 (u,v)\longmapsto
       ((u+v\gamma)P,(u\gamma+v(-l+a\gamma))P)
\]
is zero unless $\gamma^2-a\gamma+l=0$. Thus outside this last case the eight points are $\mathbb Z$-independent modulo torsion. Their images in every simple quotient span rank at least four. In the independent-$P,Q$ case compose with an isogeny to $Y$. For any nonzero row $(b,c)$ in $B^2$, the combinations $b uP+c uQ$ are independent as $u$ runs through a basis of $B$. In the dependent case the displayed injective map of rational spaces fills $(BP)^2$, so every nonzero row has image $BP$.

The exceptional equality requires $\operatorname{Nrd}\gamma=l>0$ because (276) is irreducible over $\mathbb Q$. For a **fixed $P$** it can occur at at most one of the three nontrivial marking classes. Here is the group argument, including the descent point. Over $k_0$ each conjugate mark is related to the original by one of the four Atkin–Lehner operators. For each $\sigma\in G_{k_0}$ choose any $\mathcal O$-linear geometric quasi-isogeny $\phi_\sigma:Y^\sigma\to Y$. Such a map is unique up to nonzero rational scalar by simplicity and the centralizer of $B$. The transports $x\mapsto\phi_\sigma x^\sigma$ commute with the original left $B$-action and compose up to nonzero rational scalars. Those preserving the rational line $BP$ over $B$ form a subgroup. Their action on that line gives a finite projective subgroup of $B^{\rm op,\times}/\mathbb Q^\times$. Finiteness follows because the projective image of $P$ under these transports depends only on the restriction to a field defining $P,Y$ and the marking, here $k$. The opposite algebra records right multiplication on a left module.

The positive reduced norm part embeds in $\mathrm{PGL}_2(\mathbb R)^+$ and is cyclic. Indeed its determinant-one lifts form a finite subgroup of $\mathrm{SL}_2(\mathbb R)$, which preserves an averaged positive metric and is conjugate into the rotations. The reduced norm modulo rational squares is multiplicative on the projective group. On a cyclic group its image has order at most two. The three possible exceptional values $2,3,6$ represent three distinct nontrivial square classes, proving the assertion. Consequently at least one branch of weight $\ge R_{(2)}$ has no exceptional collapse. If $R_{(2)}=0$ the lower bounds are vacuous. No splitting of the projective action or sign-compatible simultaneous choice of the $\phi_\sigma$ was needed.

#### Evaluation, height and the regulator

On $Y^2$ take $M=\Theta\boxtimes\Theta$ and put
\[
                n=4\left\lceil 2^{32} d X/G\right\rceil,
                       \qquad m=\lceil3\sqrt n\rceil .
\]
Use all combinations of (278) with coefficients in $[0,m]$, giving $\Gamma$ with $(m+1)^8>24 n^4$ elements and images of size at least $(m+1)^4>24 n^2$ in every simple quotient. The evaluations of $nM$ on the fourfold sums from $\Gamma$ have full rank $n^4$. Indeed if a section vanishes there, apply the translate argument in §1.37 to its divisor. Some proper connected abelian subvariety $H$ has
\[
          |\operatorname{image}(\Gamma\to Y^2/H)|
                      \deg_{nM}H\le24 n^4 .
\]
Explicitly the dimensions for intersections of translates by the zero- through fourfold sums start at most three and never drop below zero. At a plateau a top component translates into the previous intersection under all $\Gamma$. Its translator locus is another intersection of translates of the divisor and is a union of cosets of the identity component of its stabilizer. This gives the displayed bound, including disconnected stabilizers. The dimension of $H$ is zero or two by simplicity. Both contradict the two cardinalities.

The smooth graph in (276) has $M$-degree $2(1+l)^2\le98$ by the polarization calculation, and contributes at most $49n^2$ sections on the fibre. In (45) take $h=\lfloor n/32\rfloor$. The length on the thickening is at most $49n^2\binom{h+2}{3}\le h n^4/2$ by the conormal filtration with two fibre directions and the base direction. Thus the evaluation length is at least $n\cdot n^4/128$. Formula (15), (54), $\deg_M Y^2=24$, and $\log n\le36d X$ give
\[
      n\max_W\widehat h_M(W)+2^{18}d X\ge nG/128,                         \tag{279}
\]
where $W$ ranges through the fourfold sums. On the other hand $h_\Theta(Q)=l h_\Theta(P)$, $h_M(Z)\le7h_\Theta(P)$ and $h_M(TZ)\le256 h_\Theta(P)$ using $l\le6$, $|a|\le4$. Each $e_i$ has operator norm $\le2$ by (124). The triangle inequality with coefficients at most $4m$ gives $\widehat h_M(W)\le 2^{24} n h_\Theta(P)$. Now $2^{34}d X/G\le n\le2^{35}d X/G$. Substitution in (279) and (277) proves the first bound in (275).

This bound applies to every nonzero $\alpha P$ with $\alpha\in\mathcal O$, allowing the excluded class to change with the point. Apply (125) to the minimum over the orbit. This gives the assertion about $\mathcal R$. Finally the line of an archived embedding on this same surface gives a Rosati-positive self-adjoint element $H_L=\lambda_\Theta^{-1}\lambda_L\in\mathcal O$ of positive integral reduced norm, since $\Theta$ is principal and the full order is maximal. Its canonical height is $\frac12\operatorname{tr}(S_P H_L)$ by the pairing identity of (124). This is at least $\sqrt{\det S_P}$ by arithmetic-geometric mean, and the latter is at least $(\pi/6)\lambda(P)$. This handles arbitrary polarizations and proves (275).

**Consequence at bounded parameter degree.** For instance $t\in\mathbb Q$, $R_{(2)}\ge\sqrt X/(2D)^c$ with $0\le c\le 2^{20}$, implies the whole `HeightGap` assertion on every form of this simple source. Use (275) for the gap, (219) for torsion and (1) for packing. One can take $B=(2D)^{2^{2^{641}}}$ at $g=2$, below the printed exponent. The first part of (275) has no bound on the parameter degree except via $d$. In contrast, the particular use of (219) here does require its bounded-source hypothesis. The linear-size contact theorem (52) continues to allow arbitrary isogenies and gives the other two clauses as well.


### 1.87 All three orbifold weights and the regulator clause

**PROVED-FULL [theorem | unchecked | class].** In (275) one can use the second largest of the **full three sums of (51)**, each divided by $[k_0:\mathbb Q]$. This includes the even contacts at the last two branches. Let these sums be $R_0^*,R_1^*,R_\infty^*$ and the second largest $R^*$. The following is the distinction between the branches for this argument. Here $a$ is the trace in (276), $l$ is the marking isogeny label, and the field in the last column is generated by $J$.

| Branch | Order at the base | $l$ | $a^2$ | Field |
|---|---|---:|---:|---|
| $0$ | odd | 6 | 0 | $\mathbb Q(\sqrt{-6})$ |
| $1$ | odd | 2 | 4 | $\mathbb Q(i)$ |
| $1$ | $2\bmod4$ | 1 | 0 | $\mathbb Q(i)$ |
| $\infty$ | odd, prime to 3 | 3 | 9 | $\mathbb Q(\sqrt{-3})$ |
| $\infty$ | odd, divisible by 3 | 3 | 0 | $\mathbb Q(\sqrt{-3})$ |
| $\infty$ | even, prime to 3 | 1 | 1 | $\mathbb Q(\sqrt{-3})$ |

The order at infinity means the pole order. The table concerns inertia chosen as a lift of a tame generator. We verify the labels to remove any dependence on a naming convention for the three involutions.

**Composition rule.** For an absolute inertia element $\sigma$ at one prolongation take an $\mathcal O$-linear isogeny $\phi:Y^\sigma\to Y$ as before. The product $\phi\phi^\sigma\cdots\phi^{\sigma^{m-1}}$ has reduction $J^m$ after the canonical identification. Indeed the reductions of the conjugated maps are identified by reduction of the same coefficients, since the action on the residue field is trivial. One may work over a common finite extension affording good reduction and all finitely many maps, and use functoriality of the good models. If $\sigma^2$ fixes the mark then the product for $m=2$ differs from the marked isomorphism for $\sigma^2$ by a scalar $\pm l$, by its degree and rational centrality. In particular
\[
       J^2/l=\pm J_{\sigma^2},\qquad
                 a^2/l-2=\pm\operatorname{tr}(J_{\sigma^2}).              \tag{280}
\]
The trace on the right is on the multiplicity space. For a marking fixed by $\sigma$ itself use $l=1$. At the even contacts (53) is fixed by inertia. As in §1.17 a marked isomorphism of the two equations is $\pm1$, and the action on the special 2-torsion of $J_\sigma$ is the action on branch points, up to inversion. This applies also to $\sigma^2$ when it fixes (53).

**Branch orders.** In the even $1$-case the Newton polygon in §1.17 forces inertia to act by a transposition in a triple of roots. The two triples have distinct centers over an unramified extension and inertia preserves each. In the even $\infty$-case the other polygon forces a three-cycle. In both cases wild inertia is trivial on these roots since it is a pro-$p$ group in $S_3\times S_3$ for $p>3$. Tame inertia is cyclic on each triple. In the first case both triples have a slope with denominator two, and in the second both have denominator three. Thus the respective actions on the full set have orders exactly two and three. The unit norm automorphism $J$ is noncentral, of integral trace $0,\pm1$ by (276) and the proof for norm one, where a repeated root would force the automorphism to be scalar by positivity. Trace zero gives order dividing two on 2-torsion and trace $\pm1$ gives order three there by its polynomial modulo 2. This proves the two even rows.

In the odd $1$-case take the ramified quadratic extension defining $s,u$ locally in (53), after unramified base change. The valuation of $s$ there is the original odd order of $t-1$, and $\sigma^2$ induces a tame generator over the quadratic extension. The preceding transposition argument shows trace zero for $J_{\sigma^2}$. Thus $a^2=2l$ by (280), forcing $l=2$. In the odd $\infty$-case with pole order prime to three the same quadratic extension gives the order of $1/s$ prime to three. The three-cycle argument gives trace $\pm1$ for $J_{\sigma^2}$. Consequently $a^2=l$ or $3l$, forcing $l=3$, $a^2=9$.

These two determinations identify the two deck transformations globally, since the sign patterns of the two square roots of the cover are fixed. For existence of parameters testing the labels one can take rational parameters $(p+q)/q$ with distinct primes $p,q>3$ and vary $p$ at fixed $q$. The tests at $p,q$ have order one. Only finitely many rational parameters are excluded by nonsimplicity, as recalled in §1.17. Only this qualitative finiteness is needed for the labeling. The remaining nontrivial label at zero is 6. At zero the discriminant of (53) is a unit at the prime under consideration, so its good model over the quadratic extension makes $J_{\sigma^2}$ scalar. At infinity with odd pole order divisible by three the two triples of the second polygon split over an unramified extension after the same quadratic base change. In fact after translating by a root of $e$ and dividing the variable by the appropriate power of the uniformizer, meaning substituting $x=x_0+\pi^{v(1/s)/3}z$, the leading residual polynomial is a unit times $z^3$ plus a nonzero constant. The three roots are simple. Thus $J_{\sigma^2}$ acts trivially on 2-torsion. In this last case this also forces it to be scalar. A polarized automorphism acting trivially on 2-torsion need not generally be scalar, but here it belongs to the centralizer, whose noncentral elements of norm one as above have trace $0,\pm1$. Trace $\pm1$ cannot act trivially modulo two. For trace zero, $J_{\sigma^2}^2=-1$ would imply $(I+2C)^2=-I$ on $T_2$, impossible modulo four. Now (280) and nonsquareness force $a=0$ in both remaining odd cases. This proves the table, including the last column by $a^2-4l$.

**Excluding a second degeneracy.** In §1.86 the positive norm projective subgroup lifts to matrices which, after real scalar normalization, are rotations in a common Euclidean basis. In particular their lifts commute **in the algebra**. All the noncentral $\gamma$ satisfying the exceptional quadratic equation therefore belong to the same quadratic field, since a noncentral element of a quaternion division algebra has that field as centralizer. The table permits this on at most one branch, including $l=1$. For a fixed $\tau$ the value of $l$ is determined by its action on the marking. The grouping in (277) is unchanged. This proves (275) with $R^*$, including the minimum over the quaternionic orbit.

**Regulator comparison at intermediate scales.** For every $r\ge1$ and every independent list of length $r$ on the actual surface, if
\[
                R^*\ge X^{\,1/2+1/(2r)}/C,\qquad C\ge1,
\]
then the last inequality of `OverGround` holds at that rank with, for example,
\[
           B=\left\lceil(2D)^{2^{70}} C^2\right\rceil .                   \tag{281}
\]
This fits the printed budget for $C\le(2D)^{2^{60}}$. Indeed by Minkowski II the quantity $r^r c.\mathrm{reg}$ is at least the $r$-th power of the minimum height on the list lattice, which by (275) is $\ge2^{-82}X^{1/r}/(d^7 C^2)$. Any shortest vector generates on a simple variety. If its height exceeds $X$, use that height itself in the minimum bound. In both cases (18) and (54) pay for the original $M_Y$, since $g=2$, $\log_{2D}V=2^{62}$ and $d\le(2D)^{2^{16}}$. This is an actual use of the quaternionic orbit and finite intersections on a compact family. It does not address the case where all the appreciable contact is confined to a single special branch.


### 1.88 One orbifold branch, transported rank and real places

**PROVED-FULL [theorem | unchecked | class].** There are ways to use a **single** large weight in (275). Continue with the hypotheses, including simplicity, of §§1.86–87. For a nonzero class of a point modulo torsion let $s(P)$ be the dimension over the quaternion division algebra $B=B_6$ of
\[
       \sum_{\sigma\in G_{k_0}} B\,U_\sigma(P),\qquad
                 U_\sigma(x)=\phi_\sigma x^\sigma .
\]
Take $\phi_\sigma$ as in §1.86 with factor $l_\sigma\in\{1,2,3,6\}$ on the polarization. The value of $s$ is unchanged on the entire nonzero $\mathcal O$-orbit of $P$. Let $j=0,1,\infty$ label the three branches, and put
\[
 \begin{array}{c|ccc}
 j&0&1&\infty\\ \hline
 b_j&6&2&3\\
 D_j&6&1&3
 \end{array}
\]
so that $b_j$ is the label at an odd contact, and $M_j=\mathbb Q(\sqrt{-D_j})$ for a contact of **either** parity in §1.87. Here subscripts $j$ distinguish these numbers from the ground degree and the field $M$ of other sections. Let $\epsilon_j$ be the sign on the four deck labels, with kernel $\{1,b_j\}$. The full weights $R_j^*$ use (51) as in §1.87. Define
\[
 \begin{split}
 Z_{\rm real}&=\max\big(\{0\}\cup
   \{R_j^*:\ l_c=b_j\text{ at some real place of }k_0
                                 \text{ with complex conjugation }c\}\big),\\
 Z(P)&=\max\big(R^*, Z_{\rm real},
                      \mathbf1_{s(P)\ge2}\max_j R_j^*\big).
 \end{split}
\]
Then
\[
 \boxed{\qquad
 \min\big(h_\Theta(P),c.\mathrm{canon}(P),\mathcal R(P)^{1/4}\big)
          \ \ge\ 2^{-160}\frac{Z(P)^2}{d^{14}X}.
 \qquad}                                                                  \tag{282}
\]
As before, use the middle term on the actual input surface with its archived embedding. In particular **if a real embedding has $t>1$, the full odd-zero weight alone suffices**, since only the square root at $t=0$ changes sign at that embedding. This last observation holds also for the reciprocal choice in §1.17, since its new parameter is $t/(t-1)>1$. No assertion about the other two intervals is needed to use the intrinsic label.

**Transported rank at least two.** Take $P'=U_\rho P$ independent of $P$ over $B$, with $h_\Theta(P')\le6h_\Theta(P)$. It suffices to define these two points and the action over a field $k'$ of degree $d'\le 2d^2$. Indeed take $k\,\rho k$ and adjoin a choice of the marked isogeny. All its Galois conjugates over that field are the same up to sign by the scalar centralizer and fixed polarization factor. Apply (277) over $k'$ to one whole branch. For the selected $\tau$ and $a$, test (278) at $P$, $P'$, and the four points
\[
                           P+e_i P'\quad (1\le i\le4).
\]
At least one of these six tests is nonexceptional. If the first two are exceptional, write $U_\sigma P=\gamma P$ and $U_\sigma P'=\gamma'P'$ modulo torsion, where $\sigma$ extends $\tau$. Each quaternion satisfies the irreducible quadratic of (276) for this same $a,l$. Collapse on the sum would imply $e_i\gamma'=\gamma e_i$ by the independence, since $U_\sigma$ is $B$-linear. Holding for all $i$, this would imply first $\gamma'=\gamma$ and then $\gamma\in\mathbb Q$, impossible. The height of each test is at most $(1+2\sqrt6)^2h_\Theta(P)<36 h_\Theta(P)$. The choice of the nonexceptional point is made **after** grouping, so every underlying prime in that group is retained. Apply (279) and its estimates with $d'$ in place of $d$. This yields the asserted lower bound for $h_\Theta(P)$, with room for the two further comparisons of (275). The same calculation works starting at any nonzero $\alpha P$. There is no field of definition of all transports in the price.

**The group when $s(P)=1$.** Now $BP$ is stable. Write $U_\sigma P=\gamma_\sigma P$ in the rational group of points. The projective group from §1.86 is defined on the entire $G_{k_0}$, acting by right multiplication. For each lift,
\[
   \gamma_\sigma S_P\gamma_\sigma^*=l_\sigma S_P,\qquad
                         |\operatorname{Nrd}\gamma_\sigma|=l_\sigma .     \tag{283}
\]
The first identity follows by comparing $h_\Theta(U_\sigma(\alpha P))$ with $l_\sigma h_\Theta(\alpha P)$ for every $\alpha\in B$, using (124) and polarizing. Every element of negative norm is a reflection after normalization, by averaging a positive form on the finite real projective group as in §1.86. In particular it has trace zero and square $l_\sigma$, so $l_\sigma=1$ is impossible by division. Positive elements are rotations and commute. If even one contact at branch $j$ is exceptional, the rotation at that contact is noncentral and generates $M_j$. Thus all the rotations lie in $M_j$, and each negative element induces its nontrivial field automorphism.

In this situation the sign of the reduced norm is **exactly** $\epsilon_j(l_\sigma)$. Here is the arithmetic detail. The projective order of a noncentral rotation in a rational quaternion algebra can only be $2,3,4,6$. Indeed the eigenvalue ratio is a root of unity with its sum with its reciprocal rational, equal to $\operatorname{Trd}^2/\operatorname{Nrd}-2$. The possible ratios $\operatorname{Trd}^2/\operatorname{Nrd}$ are $0,1,2,3$. In $M_0$ only the trace-zero case occurs, with norm square class 6. In $M_1$ the possibilities have norm square classes 1 and 2, and in $M_\infty$ they have classes 1 and 3. These statements follow by taking the square class of $\operatorname{Trd}^2-4\operatorname{Nrd}$ in each case. Conversely a negative element cannot have label $b_j$. There is an element of $M_j$ of norm $b_j$, namely $\sqrt{-6}$, $1+i$, or $\sqrt{-3}$ respectively. Dividing the reflection by this element would give another element outside the centralizer inducing conjugation, of norm $-1$ and trace zero. Its square would be 1, impossible. This proves the sign formula even for an exceptional contact with $l=1$.

**Complex conjugation.** At a real place, $c$ moves the mark, since the conic in §1.17 has no real points. On the underlying complex torus the transport $U_c$ is an antilinear isogeny commuting with $B$. On real homology identify the quaternion action with left multiplication on $M_2(\mathbb R)$. The complex structure is right multiplication by a real matrix squaring to $-1$. The right matrix of the transport anticommutes with it. In a suitable real basis it has the form $\left(\begin{smallmatrix}a&b\\b&-a\end{smallmatrix}\right)$, and its square is a **positive** scalar. Algebraically the square is the $\mathcal O$-linear endomorphism $\phi_c\phi_c^c$ of multiplier $l_c^2$, hence the scalar $+l_c$. It follows that $\gamma_c^2=l_c$. Since $l_c=2,3$ or 6 is nonsquare, $\gamma_c$ has reduced norm $-l_c$. Thus no contact at a branch with $b_j=l_c$ can be exceptional. Apply the eight-point argument over $k$ to its full weight. This proves (282). It also shows that when the three deck labels occur at real places of $k_0$, no branch needs to be discarded.


### 1.89 The finite sign test on the same surface

**PROVED-FULL [theorem | unchecked | class].** At a contact of (51) with residue characteristic $p>3$, norm $q=p^f$, and branch $j$, let $g$ be an absolute lift of arithmetic Frobenius at one prolongation over $k_0$. Put
\[
  Z_j^{\rm F}={1\over[k_0:\mathbb Q]}
       \sum_{\substack{v\ {\rm in\ branch}\ j\ {\rm of}\ (51)\\
           \epsilon_j(l_g)\ne (\frac{-D_j}{p})^f}}\log Nv ,
       \qquad Z_{\rm F}=\max_j Z_j^{\rm F}.                                \tag{284}
\]
In (282) one can further take the maximum with $Z_{\rm F}$. The sign on the left of this test is well defined. The inertia labels at the branch belong to $\{1,b_j\}$, so changing the lift has no effect, and the label group is abelian. In particular at the zero branch the explicit test is
\[
              v(t)>0\text{ odd},\quad
                f\text{ odd},\qquad p\equiv3,5\pmod8.                    \tag{285}
\]
This is a condition on the underlying primes of the parameter, even if the field used for the point has very large residue degrees there. The transport to the special fibre in its proof takes place **over the parameter field's residue field** in the sense made precise below.

**Two actions with the same scalar factors.** We need only the case $s(P)=1$. Fix a tame generator lift $\sigma$ at the contact. Suppose this point is exceptional for that lift, that is, $\gamma_\sigma$ satisfies (276) with the same trace $a$ as $J$. For every $\tau\in G_{k_0}$ make a choice of $\phi_\tau$ of multiplier $l_\tau$ as above. The actions $U_\tau$ on points and on rational Tate spaces, the latter at an auxiliary prime $\ell\ne p$, compose up to the **same rational scalars**. In fact
\[
    \phi_\tau\phi_\nu^\tau=c(\tau,\nu)\phi_{\tau\nu},\qquad
         c(\tau,\nu)\in\mathbb Q^\times
\]
by the marked centralizer in characteristic zero. Thus a word involving the operators and their inverses which lies over a given Galois element gives the same scalar multiple of its chosen operator in both actions. Work on the special fibre of the good model after extension. The operator of $\sigma$ on $V_\ell$ is $J$ by inertia. That of $g$ is induced by an isogeny $F$ of the geometric special fibre. More explicitly, reduction identifies the conjugate model for $g$ with the $q$-Frobenius twist of the original fibre. Compose the **relative** $q$-Frobenius into this twist with $\bar\phi_g$. This is $F$, since reducing each torsion point gives exactly raising to the $q$th power in the conjugated coordinates followed by that isogeny. The construction may be checked over a common good extension for these maps by uniqueness of good models. Functoriality gives $[F,B]=0$ and
\[
                        F^\dagger F=l_g q .
\]
For the latter use Frobenius pullback of the twisted polarization, or its Weil pairing on $V_\ell$. The multiplier on the two-dimensional multiplicity space is the determinant, as in (276).

The word $g\sigma g^{-1}\sigma^{-q}$ is wild. For wild elements choose the identity transports on (53). Indeed $s,u$ are fixed by wild inertia, the mark is fixed, and a marked isomorphism between these identical equations can differ from the identity only by sign, since it preserves the principal polarization. The action of wild inertia in both representations is trivial. On points in $BP$ the image for these choices is finite, since $P$ is algebraic. On the Tate space the inertia image is finite by potentially good reduction. The first image acts by rational quaternions. The second acts through the special-fibre centralizer by polarized automorphisms. Each noncentral element in the latter has integral quadratic trace and determinant one as in (276), so has order $3,4$ or 6. In the former a rational quaternion of finite order has the same list of noncentral orders, by the cyclotomic degree bound. Neither image therefore admits a nontrivial $p$-subgroup.

It follows that
\[
                FJF^{-1}=c J^q,\qquad
 U_g U_\sigma U_g^{-1}|_{BP}=c\,U_\sigma^q|_{BP},                          \tag{286}
\]
with *the same* $c\in\mathbb Q^\times$. The first identity holds in rational special endomorphisms by Tate faithfulness. The map identifying $J$ with $U_\sigma$ on $BP$ identifies their quadratic fields, since the polynomials are equal and irreducible. Conjugation on these two fields therefore has the same sign. On $BP$ this sign is $\epsilon_j(l_g)$ by §1.88. Passing to the opposite algebra does not change an automorphism of order dividing two. It would not suffice here to use only projective equality of (286), particularly at trace zero.

**Determining the special-fibre sign.** If $F$ centralizes $J$, then $F\in M_j=\mathbb Q(J)$. To see this, extend the special endomorphisms to one auxiliary rational Tate space at a split prime of $B$. The centralizer of $B$ there is a two by two matrix algebra and the centralizer in that algebra of the nonscalar $J$ has dimension two. The scalar-extended endomorphism algebra injects by the integral Tate-module injection for Hom. This gives the assertion over $\mathbb Q$. In this case
\[
                      \mathrm{N}_{M_j/\mathbb Q}F=l_g q .
\]
If $p$ is inert in $M_j$, its valuation in the norm must be even. Since $p\nmid l_g$, the sign $(\frac{-D_j}p)^f$ is positive in every centralizing case.

If $F$ induces the nontrivial field automorphism, it anticommutes with a square root of $-D_j$. Thus its trace on the multiplicity space is zero, and $F^2=-l_g q$. The algebra generated by $J,F$ is the quaternion algebra
\[
                          (-D_j,-l_g q)_{\mathbb Q}.                       \tag{287}
\]
In fact the relations give a nonzero map out of this simple algebra and hence an injection. At every finite prime $\ell\ne p$ the rational Tate space has dimension four over $\mathbb Q_\ell$ and is the regular module for $B\otimes\mathbb Q_\ell$. The centralizer is the opposite algebra, also of dimension four. Thus (287) is ramified at 2 and 3, split at all other finite primes except possibly $p$, and ramified at infinity by its two negative entries. Hilbert reciprocity forces ramification at $p$. For the unramified quadratic algebra at $p>3$ this requires that $-D_j$ be nonsquare and $v_p(l_g q)=f$ odd, by the norm criterion. This proves the negative sign exactly. Therefore a prime contributing to (284) cannot be exceptional. Apply §§1.86–88 to that subset of the branch to get (282) with the asserted improvement.

To check (285), the subcover fixed by $w_6$ is obtained by adjoining $\sqrt{j_6}$, by the conic and the label at zero. Its square class is $3(t-1)$, unchanged by the reciprocal choice of coordinate. At a zero contact its Frobenius sign is $(\frac{-3}p)^f$. Compare with $(\frac{-6}p)^f$. This proves the stated congruence.

**Consequences.** Put $Z_0=\max(R^*,Z_{\rm real},Z_{\rm F})$. Under the bounded-source hypothesis for (219), for example for any rational $t$, the condition $Z_0\ge\sqrt X/(2D)^c$ for $0\le c\le2^{20}$ suffices for the whole `HeightGap` clause as in §1.86, for every form of this simple source and every embedding. In (281) replace $R^*$ by $Z_0$ with the same price. Indeed the extra factor $2^{78}d^7$ in (282) fits the $2^{70}$ exponent in (281) by the same bound on $d$. For one specified point one may also use $s(P)\ge2$ without any uniform statement on the other points. These are estimates on the actual surface. The large-contact input (52) gives more when it holds, including the transfer through arbitrary isogeny kernels. On no part of (282)–(287) is it necessary to assume a lower bound on the special endomorphism discriminant, or that a fixed quaternionic orbit basis is an orthogonal basis.


### 1.90 Descent of the remaining short point to degrees one, four or six

**PROVED-FULL [theorem | unchecked | class].** Retain the hypotheses and notation of (282). Let $j$ be **any single** branch, with full weight $R_j^*$, and put
\[
                  m_0=1,\qquad m_1=4,\qquad m_\infty=6 .
\]
For every nontorsion $P$ on the actual surface as in (275) put
\[
       H_P=\min(h_\Theta(P),c.\mathrm{canon}(P),\mathcal R(P)^{1/4}).
\]
If the archived embedding is absent omit the middle term. At least one of the following conclusions holds.
\[
 \begin{array}{ll}
 \text{(i)}& H_P\ge 2^{-160}(R_j^*)^2/(d^{14}X),\\
 \text{(ii)}&\text{There is a field }L\supset k_0,\ [L:k_0]\le m_j,\text{ a form }
       (Y',\lambda')/L\text{ of }(Y,\lambda_\Theta),\\
      &\text{and a nontorsion }Q\in Y'(L)\text{ with }
                         \widehat h_{\lambda'}(Q)\le8d^2 H_P .
 \end{array}                                                              \tag{288}
\]
A form here includes a principal polarization **homomorphism**. The height is that of its geometric symmetric representative. This convention does not require a rational theta characteristic. The descent does not assert that an arbitrarily given marked model or point is defined over $L$.

**Removing the deck isogeny.** Use (124), writing $ij$ for the fourth standard quaternion to avoid a clash with the field $k$. In the order of §1.37 put
\[
 \eta_1=1,\quad \eta_2=i+j_{\rm alg},\quad
 \eta_3=i j_{\rm alg},\quad \eta_6=3i+j_{\rm alg},
 \qquad i^2=-1,\quad j_{\rm alg}^2=3,\quad ij_{\rm alg}=-j_{\rm alg}i .
\]
Then $\eta_l^*\eta_l=l$, their reduced norms are $1,-2,-3,6$, and $\eta_2\eta_3=-\eta_6=-\eta_3\eta_2$. In particular their projective classes are a copy of the four labels. With the marking used to transport endomorphisms, the maps
\[
       f_\sigma=\eta_{l_\sigma}^{-1}\phi_\sigma
               =\phi_\sigma(\eta_{l_\sigma}^\sigma)^{-1}:Y^\sigma\to Y     \tag{289}
\]
are genuine polarized **isomorphisms**. Indeed at a prime dividing the squarefree $l_\sigma$, the rational Tate space is one-dimensional over the local quaternion division algebra. Any full lattice stable by its maximal order is a rank-one free left module. To see this, identify the rational space with the division algebra, take an element of least division valuation in the lattice, and divide on the right by it. The new lattice is contained in the valuation ring and contains it. In particular the stable overlattice of index $p^2$ is unique, since successive powers of the radical have index ratio $p^2$. Equivalently there is a unique stable subgroup of order $p^2$ in the divisible torsion. The $\eta_l$ normalize the order, being units away from $l$ and normalizing the unique local maximal order at these division primes. Thus the kernels of $\phi_\sigma$ and $\eta_{l_\sigma}^\sigma$ agree at every prime, by stability and their orders $l_\sigma^2$. This proves integrality and degree one after cancellation. The two multipliers on the principal polarizations cancel as well. By §1.17 any two polarized isomorphisms between these surfaces differ only by sign. We may make all choices locally constant, since the marked model, the points and the finitely many maps needed are defined over a finite extension. No vanishing of the sign obstruction over $k_0$ has been assumed.

**Finding a rational line.** If $s(P)\ge2$, or if no selected tame lift on branch $j$ is exceptional, conclusion (i) holds by §§1.86–88. Otherwise the stable rational space $BP$ of §1.88 has projective action, in the coordinates $xP$ with $x\in B$,
\[
                          x\longmapsto\eta_{l_\sigma}^{-1}x\gamma_\sigma.  \tag{290}
\]
This follows by composing the conjugation of points with (289). Its image factors through the finite projective right group $H$ of the $\gamma_\sigma$. Indeed (283) determines $l_\sigma$ from the absolute norm square class. The orientation preserving subgroup $H^+$ is cyclic and its order divides $2,4,6$ respectively for branches $0,1,\infty$, by the rotation argument and the fields in §1.88. The other elements, if present, are reflections.

At branch $0$, $H^+$ has order two. Its generator can be lifted with square $-6$ and label 6. If a reflection is present its label is $l=2$ or 3, it has square $l$, and it anticommutes with that generator. The ordered pair of these lifts and the pair $\eta_6,\eta_l$ satisfy the same quaternion relations, hence are simultaneously conjugate in $B^\times$ by Skolem–Noether. Without the reflection apply the same theorem to the two embeddings of the quadratic field. In either case there is $x\in B^\times$ with $\eta_{l_\sigma}x$ proportional over $\mathbb Q$ to $x\gamma_\sigma$ for all $\sigma$. It suffices to check the generators since the products commute projectively, also in the opposite group. This gives a fixed rational line.

For branch $1$ or $\infty$, if $|H|\le m_j$, any rational line suffices. Otherwise the orders are 8 and 12 respectively. A generator of the rotations has order 4 or 6 respectively, with square class of its norm 2 or 3. Multiplication of a reflection by that generator switches its label within the two negative labels of §1.88. Thus some reflection has label $l=3$ or 2 respectively. Its right lift squares to $l$, just as $\eta_l$ does. Apply Skolem–Noether to $\mathbb Q(\sqrt l)$ to find $x\in B^\times$ with $\eta_l x=x\gamma_\sigma$ for that reflection. Its line has stabilizer of order at least two in $H$. This proves the orbit bound $m_j$ in all cases. In fact the degree-six bound also holds for $s(P)=1$ without a contact, by the same rotation-order argument. In the order 8 and 12 cases the absence of negative label 1 already suffices to find the indicated reflection.

**The height is paid on a basis vector.** Let $L$ be the fixed field of the stabilizer of the chosen rational line for (290), of relative degree at most $m_j$. On $G_L$ choose the unique sign of (289) taking the conjugate of $xP$ **to $xP$ in the rational group of points**. This is possible since the scalar on a preserved rational line is $\pm1$ by height preservation. Compositions have this same sign property, hence agree as morphisms by the polarized automorphism calculation. This gives a continuous effective finite Galois descent datum on the polarized abelian variety. For effectivity use projective descent, or tensor the conjugates of an ample bundle over a finite defining normal extension and use its equivariant projective embedding. The polarization homomorphism descends by compatibility. We obtain $(Y',\lambda')/L$.

Averaging over $G_L$ on the rational space $BP$ now gives a nonzero projection, since it fixes $xP$. Make the average on a finite quotient, as allowed by (290) and the sign choice. Start with $P_0=uP$ at the unit minimum in (125). The four $e_iP_0$ form a rational basis of $BP$. Thus at least one of them has nonzero projection. Take the sum of its **actual** conjugates under the descended action, over cosets of $G_{Lk}$ in $G_L$. On $G_{Lk}$ the sign choice is the identity on the original model since the marking and $P$ are defined over $k$. This sum gives an $L$-point $Q$ whose rational class is the nonzero projected class times $[Lk:L]$. There are at most $d$ summands, each of height at most $4\lambda(P)$, so
\[
          \widehat h_{\lambda'}(Q)\le4d^2\lambda(P)\le8d^2H_P
\]
by (124), (125) and the polarization comparison after (279). Neither $[k:k_0]$ being Galois nor $L\subseteq k$ is needed. In particular an unbounded denominator or operator norm for the conjugating $x$ has no effect on the height estimate.

**What remains for the printed bound.** For example, on rational parameters with $R_j^*\ge\sqrt X/(2D)^c$, $0\le c\le2^{20}$, it suffices to prove
$\widehat h_{\lambda'}(Q)\ge2^{-2^{2^{640}}}$ on the nontorsion points of the indicated forms in degrees at most $m_j$. Indeed apply (288), $d\le(2D)^{2^{16}}$, (219) and the packing calculation (1). One can use $B=(2D)^{2^{2^{641}}}$ in `HeightGap`. This is a sufficient numerical hypothesis, not a deduction of such a number from a free constant. For a zero-branch residual problem the smaller test even has $L=\mathbb Q$. For linear-height conclusions (288) still has the quadratic contact weight in (i), so the square-root hypothesis alone does not give those conclusions.


### 1.91 Three global quaternion tests from a single local obstruction

**PROVED-FULL [theorem | unchecked | class].** Use the algebraic parameter in (53), so a test below is made in that coordinate. Over $k_0$ form three quaternion algebras, with the notation $(a,b)$ for generators squaring to $a,b$ and anticommuting:
\[
       C_0=(-2t,\,2(1-t)),\qquad C_1=(-3,\,t),\qquad
       C_\infty=(-2t,\,2(t-1)).                                           \tag{291}
\]
The following global tests supplement the separate local tests in (284).

1. If $C_j$ does not split over $k_0$, **all of $R_j^*$** may be used in (282), even if the obstruction is at a different branch, at infinity or above 2 or 3.
2. If none of the three algebras splits, then $s(P)\ge2$ for *every* nontorsion $P$. In particular one can take $\max_j R_j^*$ in (282). This conclusion holds if even one place of $k_0$ satisfies
\[
           v(t)>0\text{ odd},\qquad f_v\text{ odd},\qquad
                          p_v\equiv5\pmod {24}.                           \tag{292}
\]
There is no lower bound on the weight of this one prime. For rational $t$, (292) and $\max_j R_j^*\ge\sqrt X/(2D)^c$ give the same printed `HeightGap` conclusion as after (287). The second condition remains necessary for that particular deduction.

**The projective label characters.** Write $\chi_j$ for $\epsilon_j(l_\sigma)$ as a quadratic character on $G_{k_0}$. By the conic and the labels proved in §1.87 the three square classes for $\chi_0,\chi_1,\chi_\infty$ are respectively
\[
                           3(t-1),\quad -t,\quad -3t(t-1).
\]
In particular $\chi_1$ is the sign on $\sqrt{-(27j_6+16)}$, since $w_2$ flips only $\sqrt{j_6}$. We use the **conic** here. The field of the sextic coefficients alone need not be the field of the marking.

**A split algebra forced by a stable rational space.** Suppose $s(P)=1$. On the two-dimensional tangent space over $\overline{\mathbb Q}$ take the semilinear operators $A_\sigma=d\phi_\sigma\circ\sigma$. The marked algebra $B$ acts on this space and commutes with each $A_\sigma$. Its scalar extension is the full matrix algebra, by the unital action and equality of dimensions. By (286) and the order of right multiplication,
\[
       A_\sigma A_\tau=c(\sigma,\tau)A_{\sigma\tau},\qquad
       \gamma_\tau\gamma_\sigma=c(\sigma,\tau)\gamma_{\sigma\tau}.
\]
It follows that $\gamma_\sigma^{-1} A_\sigma$ is an actual semilinear descent datum. All matrices can be taken over a common finite normal extension, enlarging to include $P$ and the maps, with identity choices on its absolute Galois subgroup. Thus the algebra on $B\otimes\overline{\mathbb Q}$ descended by
\[
               z\longmapsto\gamma_\sigma^{-1}\sigma(z)\gamma_\sigma        \tag{293}
\]
is split over $k_0$, being the endomorphism algebra of the descended tangent space. In (293) the middle action is just on coefficients relative to the marked rational algebra. An arbitrary projective action without the matching scalar factors would not imply this splitting.

Assume first $H^+$ is nontrivial. Its rotations lie in one of $M_0,M_1,M_\infty$. In fact besides the fields in §1.88 the order-two trace-zero possibility with norm class 2 would give $\mathbb Q(\sqrt{-2})$, which splits at 3 and cannot embed in the division completion of $B$ there. The order 3, 4 and 6 cases follow directly from the possible trace ratios of §1.88. For rotations in $M_j$ the sign result of that section applies without assuming an exceptional contact. We prove that the corresponding $C_j$ splits.

* For $M_0$ the simultaneous conjugation in §1.90 puts all projective right lifts in the group of the $\eta_l$ with their actual labels. In (293) the two anticommuting elements $\eta_2,\eta_3$ acquire signs $\chi_1,\chi_\infty$. Multiplying them by square roots of $-t,-3t(t-1)$ gives descended generators of squares $-2t,-9t(t-1)$. Replacing the second by the product and rescaling gives $C_0$.
* For $M_\infty$ restrict to the inverse image of a Sylow 2-subgroup of $H$. This costs **odd degree**. Its nontrivial positive rotation, if present, has square $-3$ with label 3. Negative lifts have square 2 or 6 and the corresponding label. They invert the rotations. In place of $\eta_2,\eta_3$ use
\[
                  u=i+j_{\rm alg},\qquad v=3i+j_{\rm alg}+i j_{\rm alg},
                         \qquad u^2=2,\quad v^2=-3,\quad uv=-vu .
\]
The Sylow group can be put in $\{1,u,v,uv\}$ projectively with the indicated labels, since $(uv)^2=6$. Indeed for two generators use simultaneous conjugation of the quaternion presentations, and for one generator use quadratic conjugation. This includes the case of a subgroup with just a reflection. The signs on $u,v$ are still $\chi_1,\chi_\infty$. The descended squares are $-2t,9t(t-1)$, giving $C_\infty$ after taking the product as before. A quaternion class split in odd degree was already split, by restriction-corestriction, or because every finite splitting field of a division quaternion algebra has even degree.
* For $M_1$ the right projective group is contained in a dihedral group of order eight, with rotation $r$ represented by $1+i$ after conjugation, and reflection $s$ of label 3. For the latter use a negative lift of label 3 when available, or multiply a negative lift of label 6 by $r^{-1}$. If there are only rotations one can take $j_{\rm alg}$ for the reflection. The rotation powers and the indicated negative coset account for all elements, since the reflections act by conjugation on $M_1$. In the quotient by $\langle r^2\rangle$ the exponent of $s$ is the bit $a$ of $\chi_1$ and that of $r$ is the bit $b$ of $\chi_\infty$, writing a sign as $(-1)^{\rm bit}$. The projective homomorphism (use inverses for the opposite convention) lifts these two bits to the dihedral group. For representatives $r^b s^a$, the central error bit in their product is
\[
                             bb'+ab'\pmod 2 .
\]
Indeed the exponent before taking parity is $b+(-1)^a b'$. The lifting kills this 2-cocycle in cohomology. In the Brauer group, writing $A=-t$ and $B'=-3t(t-1)$, the cup-product formula for quadratic characters therefore gives
\[
             0=(B',B')+(A,B')=(B',-A)=(3t(1-t),t)=(-3,t).
\]
Here $(z,z)=(z,-1)$ and $(1-t,t)=0$ by the quadratic norm test. This is $C_1$. Passing directly to the signs without the square of the rotation would lose the factor $-1$.

If $H^+$ is trivial, the group is trivial or has just one reflection of label 2, 3 or 6. In the first two labels the $C_0$ conjugation works with that one element. For label 6 the $C_\infty$ conjugation works with $uv$. For the trivial group either calculation works. Thus $s(P)=1$ always implies at least one split algebra. Moreover an exceptional contact on branch $j$ forces precisely the *necessary condition* that $C_j$ split, since its noncentral rotation generates $M_j$. We have proved both assertions about (282). We have not asserted that a split algebra produces a nontorsion point.

**Local evaluation.** At the indicated odd zero of $t$, the local signs of $C_0,C_1,C_\infty$ in (291) are, in order,
\[
                 (2/p)^f,\qquad(-3/p)^f,\qquad(-2/p)^f .
\]
They are all negative in (292). In particular there are rational parameters with arbitrarily large height and a single fixed obstruction prime, for instance $t=5a$ with $5\nmid a$, outside the nonsimple exceptions. Likewise at odd positive order of $t-1$ the signs for $C_0,C_\infty$ are both $(-2/p)^f$. At odd pole order the signs for $C_0,C_1,C_\infty$ are $(-1/p)^f,(-3/p)^f,1$ respectively. These evaluations use $p>3$. They permit different places for the three obstructions. Even when the contact at the obstructing place is short, the gain accrues to the entire relevant branch by the global, fixed action (293).


<a id="toric-estimates"></a>

### 1.92 Decomposition groups at the poles, including unramified primes

**PROVED-FULL [theorem | unchecked | universal] for elliptic curves.** In §1.53 take a nontorsion $P$. Use $r=[k(P):k]$, let $V_P$ be the rational span of its conjugates modulo torsion, and write $s=\dim V_P\ge1$, $\rho:G_k\to\mathrm{GL}(V_P)$. At a finite pole $v$ of $j$ let $\xi_v$ be the splitting character of the potentially multiplicative curve on the full decomposition group $D_v$. Define
\[
 N_P=\frac1{[k:\mathbb Q]}\sum_{\substack{v(j)<0\\
                         \rho|_{D_v}\ne \xi_v\,{\rm Id}}}
                         -v(j)\log Nv,\qquad
        Z_P=\frac{D_g+N_P/(12s)}{2r} .                                    \tag{294}
\]
Here $D_g$ is (162), also valid with value zero when $f=1$. The condition in the sum is independent of the prolongation, by conjugation of both actions. With $H=h(j)$,
\[
  0<\eta\le1,\quad Z_P\ge\eta H,\quad H\ge6+6\log(1/\eta)
              \quad\Longrightarrow\quad
                      \widehat h(P)\ge\eta^3 H/5.                          \tag{295}
\]
One can use the larger of (163) and (294) when both are defined. In particular at a split multiplicative pole even an **unramified** place not splitting completely in $F^\flat/k$ contributes its whole mass to $N_P$. Indeed the kernel of $\rho$ fixes all conjugate point classes, equivalently the normal closure of $F^\flat$. In the signed version a non-scalar action on $V_P$ works for every possible local splitting character.

To prove (294)–(295), at each prolongation of a counted pole choose $\tau\in D_v$ for which $\rho(\tau)-\xi_v(\tau)$ has proper kernel. At least $r/s$ of the $r$ labels have classes outside that kernel. In fact pick a basis from the labels, translate this list by every element of its finite permutation group, and count. Every translated basis has at least one element outside, and each position is uniformly distributed among the labels by transitivity. For each such $i$ the point
\[
                   \tau P_i-\xi_v(\tau)P_i
\]
is nontorsion and has phase zero. The latter follows from the Tate uniformization over the splitting extension. On the component circle a decomposition element acts by its sign since it preserves valuation, also when it acts nontrivially on the residue field. This includes potentially multiplicative additive reduction. Work in a finite normal field large enough for all the points and the finitely many local calculations, using absolute weights. On the list of at most $2r^2$ indexed signed differences $P_j\pm P_i$ which are nontorsion, the sum of the phase-zero pole masses is therefore at least $rN_P/s$. Repeated *points* with different indices cause no problem in this averaging. The total of the good depths is at least $rD_g$ by just the minus pairs of (162). Thus some such $R$ has
$g(R)+m(R)/12\ge Z_P$, where $m(R)$ is its full phase-zero pole mass, and $\widehat h(R)\le4\widehat h(P)$.

For the numerical improvement in (295) I use [the disk proof, §1.6, equations (9)–(11)](astra63_w20_hindsight_archaeology_persistent_dreamers.md#L183-L233). **PROVED-FULL [implication | independent_audit | class] for this use.** The argument requires only the last bound on $\widehat h(R)$ and nontorsion. In particular the two signs are allowed. I checked the ordered-pair factor by summing the squares of the index differences as in (164). Smearing the local Green function of mean zero by the difference of two uniform radius-$R_0$ disk offsets adds at most $\pi R_0^2/(2\Im\tau)$ off the diagonal by superharmonicity after subtraction of the corresponding quadratic. At zero subtract the logarithmic singularity first, contributing $-\log R_0+1/4$. Taking $R_0^2=\Im\tau/(\pi l)$ costs another $1/2$ per point in the full sum. This gives the cited constant $3/4$ before the eta-product estimate. Its two endpoint tests on $[0.866,1]$ give a lower bound greater than $-1/50$, using $|q|<1/230$ on the actual domain. For $\Im\tau\ge1$, the absolute lower bound $|E_4|>1/2$ gives the stated cancellation with $\log^+|j|/12$. The finite-place pair identity follows by writing the ordered phases as $i/l+d_i$ and completing the variance. These yield the bracket in (164) even with $16/5$ replaced by $1/50$. For $\eta\ge1/3$ use $l=2$, verifying $(\eta-1/12-0.37/6)/4\ge\eta^3/5$ at the endpoints and by concavity. Otherwise $l=1+\lceil1/(3\eta)\rceil$ gives the losses at most $\eta H/4$ each and $l(l+1)\le4/(3\eta^2)$. This proves (295).

**The precise limitation on (167).** At an aligned point in that exception, transport the curve to a model over $K_0$ with abscissa proportional over $K_0$ to $u/I$. For instance in the displayed equation of §1.54 substitute $u=Iz$ and take a square root of the constant multiplying the ordinate square, then scale the resulting cubic over $K_0$ to monic form. This gives an actual conjugate action by signs on the transported point since $z\in K_0$. At every prescribed pole its character has to **agree** with $\xi_v$ on the full decomposition group. A mismatch on some element would force twice its phase to be zero, which is impossible at a nonzero phase of odd order $p$. Thus the improvement using nonsplitting does not by itself remove the dihedral exception. A large good different for the ordinate still works. Varying $z$ in the construction after (167) supplies points of this kind, with no inference that their heights are small.


### 1.93 Grouping equal orders before the matrix estimate

**PROVED-FULL [theorem | unchecked | universal] for elliptic curves.** For $E/F$ as in §1.81 and every nontorsion $P\in E(F)$ one can improve the first exponent of (270) if one drops a divisor-count factor from the torsion gain. In particular there is an unconditional bound
\[
 \boxed{\quad
 \widehat h(P)\ \ge\ (2D)^{-65536} X^{-17/23}
      \max\left(1,\ \frac{T^2}{\tau(T)^3}\right),\qquad
 X=1+h(j),\quad T=\#E(F)_{\rm tors} .
 \quad}                                                                   \tag{296}
\]
Here $\tau$ counts positive divisors. A finite-subgroup version holds with any subgroup order in place of $T$. The proof is independent of (229) and of the degree of definition of the invariant. One can also use (270) without its divisor-count loss when that is stronger.

Use the same $k,d,B_0,\sigma$ as in §1.81. For $X\le(2d)^{128}$ the small-height case there gives the bound even with $T^2$. For larger $X$, if $\sigma^2\ge X^{31/23}$ use (272), (260) directly. The right side before the degree loss in (260) is at least
\[
             2^{-38}\sigma^{16/3}/B_0^{13/3},
             \qquad (8/3)(31/23)-13/3=-17/23.
\]
Here $Z$ in (272) exceeds $2^{14}$. We can take the full torsion factor again.

In the remaining case the archimedean weight is at most $\sqrt d\,\sigma$, so the finite weight exceeds $X/2$. For
\[
              N=\lceil32d\,X^{8/23}\rceil,\qquad
              A_n=\sum_{v:\, n_v=n} b_v
\]
we have $\sum_{n\le N}A_n\ge X/4$, because the tail is at most $d\sigma^2/(N\log 2)$. Fix any finite subgroup $T_0$ of order $T$ in $E(F)$, including the trivial option. Put $d_n=\#T_0[n]$. For any $A_n\ge256$ one has
\[
            \frac{\widehat h(P)}{T^2}
                 \ \ge\ \frac{A_n^3}{2^{11}B_0^2 n^2 d_n^2}.              \tag{297}
\]
Indeed all the differences in $n(\mathbb ZP+T_0)$ have phase zero at the **entire** set of order $n$. Thus (257)'s first-moment argument on this subgroup gives $M(A_n/512)\le 2B_0/A_n$ for its own count. The generator modulo torsion has height $n^2\widehat h(P)$, and the torsion size is $T/d_n$. Apply (260) on this subgroup. One cannot assign the gain of an entire order to the kernel of just one local phase.

For $T=1$ take the largest $A_n$ to get the first part of (296), since $X/N^5\gg d^{-5} X^{-17/23}$. For the other part use
\[
                 \sum_{n\le N}d_n^{\,2/3}\le (2D^2)^{2/3}N\tau(T).
\]
In fact for invariant factors $a\mid b$ of the finite subgroup, $E[a]$ is rational and the Weil pairing gives $\varphi(a)\le D$, hence $a\le2D^2$ by the prime-power formula. Thus $d_n\le 2D^2\gcd(T,n)$. A divisor $h$ of $T$ contributes at most $h^{2/3}N/h\le N$ to the sum bounding $\sum\gcd(T,n)^{2/3}$. Some $n\le N$ therefore has
\[
             A_n/d_n^{2/3}\ge X/\big(4(2D^2)^{2/3}N\tau(T)\big).
\]
Choose a maximizer of that ratio. It meets the size cutoff even without a bound on $T$, since $d_n\le 2D^2 N$ gives a lower bound $X/(4(2D^2)^{2/3}N^{5/3})>256$ under the present size hypothesis. Now (297) and $N\le 33d X^{8/23}$ prove (296). The losses use at most $(2d)^{256}$ in the large range and $(2d)^{3000}$ in the small one, with $2d\le(2D)^{17}$. This replaces the $X^{-1}$ in (266) by $X^{-17/23}$ at its stated degree price. The power is still negative, so this estimate alone is insufficient for the uniform gap.


### 1.94 A square-root torsion estimate from the intermediate quotients

**PROVED-FULL [theorem | unchecked | universal] for elliptic curves.** Keep $X=1+h(j),D=[F:\mathbb Q]$, $d=[F(E[15]):\mathbb Q]\le15^4D$. Then
\[
  \boxed{\qquad
              T=\#E(F)_{\rm tors}\ \le\ 2^{256}d^{12}\sqrt X .
  \qquad}                                                                \tag{298}
\]
In the range $T>2^{256}d^{12}$ the proof gives the sharper $T^2\le2^{50}D^2 d X$. These are simultaneous, absolute estimates. They concern all curves, also with irrational invariant, and allow unrestricted point fields in the sense that $D$ is their actual degree. They do not imply a polynomial bound in $D$ alone. For comparison the polynomial estimates at rational sources in (240) have no $X$.

**Two elementary consequences of discrepancy.** For every finite subgroup of cardinality $T$ we have
\[
        T\le2^{40}d^2X,\qquad
        b_v\le2^{14}(X/T+1)\quad\text{at each place in (256)} .          \tag{299}
\]
For the first assertion use $M\ge T/6$ points in one archimedean sector as in §1.2. The positive discrepancy of that place alone gives
$M/(10^4 d)\le(\log M)/2+H/12+16/5$ with $H=X-1$. This holds also with just one point from the diagonal estimate. Thus $T\le2^{18} d(X+\log T)$, implying the stated bound by $\log T\le\sqrt T$. For the second assertion use a sector in the single phase at the given place. The average of $f$ on the differences of these $M$ points, including the diagonal, is at least $b_v/(8\pi^2)$ by the two first Fourier coefficients. It is at most $2+B_0/(12M)$ by (256), giving (299). The diagonal and the factor $M$ in the first estimate cannot both be discarded.

**An average using the toric intersections.** Take a cyclic subgroup $C$ of order $b\ge T/(2D^2)$ by the invariant-factor estimate of §1.93. At each finite multiplicative place put
\[
       a_v=|\ker(\theta_v|_C)|,\qquad
                 b/a_v\mid n_v .
\]
These are the actual toric intersections of §1.4. For $q\mid b$ consider the curve obtained by dividing by $C[q]$. Its pole weights are $b_v\gcd(q,a_v)^2/q$ by that section. Write $H_q$ for the height of its invariant. For $T>2^{256}d^{12}$ one has
\[
  X\ge T^{2/3},\quad H_q\le X+300\log(3X),\qquad
      \sum_{v:\,q\mid a_v} b_v \ \le\ \frac{X+300\log(3X)}{q}
                    \quad(q\mid b).                                      \tag{300}
\]
In the last sum $q$ is fixed and $v$ runs over the finite multiplicative places satisfying the divisibility. The first estimate follows from (299). To verify the leading coefficient in the second, the modular product bounds in §1.2 give
\[
       H-6\log(H+7)-40\le12h_{\rm st}(E)\le H+10
\]
by averaging and Jensen, using $y\ge\sqrt3/2$, $2\pi y\le\log^+|j|+7$ and the bounded infinite product error. First (4) and the stable isogeny inequality give $H_q\le48X+12\log T+100\le200 X$. Apply the lower estimate with $H_q$ and the upper with $H$ and use $12(h_{\rm st}(E/C[q])-h_{\rm st}(E))\le6\log q$. This gives the claimed bound. The last estimate of (300) now follows just from the pole terms where the entire subgroup $C[q]$ is toric.

Sum (300) on the prime powers with weights $\log\ell$. With $y=\log(3T)$ we obtain
\[
    \sum_v b_v\log a_v
          \le (X+300\log(3X))\sum_{\ell\mid b}\frac{\log\ell}{\ell-1}
          \le (X+300\log(3X))(\log y+12).                                \tag{301}
\]
Here is an elementary check on the coefficient of $\log y$. The primes $\le y$ contribute $\sum\log\ell/\ell\le\log y+4$, since
$\log\lfloor y\rfloor!\ge\sum_{\ell\le y}\lfloor y/\ell\rfloor\log\ell$ and $\sum_{\ell\le y}\log\ell\le4y$. The latter follows by bounding each dyadic interval by the middle binomial coefficient at powers of two and rounding up to a power of two. The correction $\sum_{n\ge2}\log n/(n(n-1))$ is at most 4 by comparison with $2n^{-3/2}$. For larger primes in $b$ use $\sum_{\ell\mid b}\log\ell\le\log b$ and $1/(\ell-1)\le2/y$. A coefficient strictly greater than one in front of $\log y$ could leave a power of $\log T$ in (298).

**Selecting a place.** Remove infinity and finite places of norm below $\sqrt T$. Their number among the weights is at most $2d\sqrt T$. The remaining finite mass $W$ is at least
\[
    H-2^{15}d\sqrt T(X/T+1)
         \ \ge\ X(1-2^{17}T^{-1/12}) .
\]
For the first inequality use the upper bound of §1.2 on $\log^+|j|$ by $2\pi y+10$. The additional 10 in the total archimedean mass is absorbed here since the second bound in (299) holds already with $2^{10}$ by its proof. For the last inequality use $X\ge T^{2/3},\ d\le T^{1/12}$. In (301) divide by $W$. Since $T>2^{256}$ this gives a remaining place with
\[
                        a_v\le e^{16}\log(3T).
\]
For an explicit estimate, $300\log(3X)/X\le T^{-1/12}$ and
$2^{18}T^{-1/12}(\log\log(3T)+12)<4$ at $2^{256}$ and thereafter, by differentiation. Consequently
\[
         2^{14}(X/T+1)\ge b_v\ge
              \frac{T\log T}{4D^2 d\,e^{16}\log(3T)}
                     \ge \frac{T}{2^{27} D^2 d} .
\]
The $1$ is absorbed for $T>2^{256}d^{12}$, proving (298). All uses of semistability and of the full splitting of the torus take place over $k=F(E[15])$, whereas the Weil pairing bound was used over $F$ itself. In particular one does not need to find a small residue field for a place of good reduction.


### 1.95 A torsion gain in the nontorsion gap

**PROVED-FULL [theorem | unchecked | universal] for elliptic curves.** One can remove the divisor loss in (296) and improve the power of $T$ beyond two. The result is
\[
 \boxed{\qquad
     \widehat h(P)\ \ge\ (2D)^{-65536}
          \frac{T^{54/23}}{X^{17/23}}\,
          \frac{(\log(3X))^{40/23}}{(\log(3T))^{36/23}},
           \qquad P\in E(F)\ \text{nontorsion}.
 \qquad}                                                                 \tag{302}
\]
This also holds for the archived height. For example if $X\le T^{54/17}$ this supplies a polynomial nontorsion gap in the degree. It does not give a polynomial upper bound on the full torsion group under that hypothesis. On the rank-one sublevel the saving in $T$ may be used before packing.

Write $L=\log(3X)$, $y=\log(3T)$, $Q=T L^5/y^{9/2}$. We prove the bound with $(2d)^{-3800}$ in place of $(2D)^{-65536}$, which suffices by $2d\le(2D)^{17}$. For $X\le(2d)^{512}$ use (270) at rank one with its internal loss $(2d)^{3000}$. Indeed $T\le(2d)^{554}$ by (299), $L\le(2d)^{11}$ and the additional cost $X^{11/13-17/23}Q^{8/23}$ is at most $(2d)^{400}$. From now on $X>(2d)^{512}$. Here $2^{-5}\le Q\le X^{6/5}$ by (299), since $2^{40}d^2\le X^{1/12}$, $y\le 2L$ and $L^5\le X^{1/10}$. The modular calculation in (300) and (301) applies with $\log T\le2\log X$, also when $T$ is small. Use the cyclic group of order $b$ chosen there.

If
\[
                          \sigma^2\ge X^{31/23}Q^{3/23},
\]
the spectral bound (272) gives (302), since $Z\ge2^{14}$ and by (260)
\[
 \widehat h(P)/T^2\ge 2^{-38}(\sigma^2)^{8/3}/B_0^{13/3}
                       \ge 2^{-51}X^{-17/23}Q^{8/23}.
\]
Here $B_0\le7X$ and $7^{13/3}<2^{13}$. Otherwise $\sigma^2\le X^{35/23}$. Restrict the pole sum to $Nv\ge X^{1/4}$. Its weight $W$ is at least $X(1-X^{-1/12})$, since the discarded weights at infinity and at the other finite places total at most $\sqrt{2d}X^{1/8}\sigma$ by Cauchy and the archimedean height is at most its corresponding weight plus 10. Define
\[
               N=\frac{4d\sigma^2}{X\log X},\qquad
               e_n=b/\gcd(b,n),\qquad d_n=\#E(F)_{\rm tors}[n] .
\]
Use probability weights $b_v/W$ on the retained set. Then
\[
            \mathbb E(n_v/N)\le2,\qquad
            \mathbb E\log e_{n_v}\le\log y+13 .                           \tag{303}
\]
The first assertion uses $\sum b_v n_v\le4d\sigma^2/\log X$ on the set. For the second, $e_{n_v}\mid a_v$ since $b/a_v\mid n_v$. Apply (301) and divide by $W$. The increase of the additive constant by one suffices since $y\le2L$ and $X>2^{512}$. In particular this step uses the sharp logarithmic coefficient of (301).

Use the total finite $A_n$ of (297), now without an upper cutoff on $n$. By Jensen applied once to $-n_v/N-(3/2)\log e_{n_v}$,
\[
         \sum_{n\ge1} A_n e^{-n/N} e_n^{-3/2}
                            \ge 2^{-34}X/y^{3/2}.
\]
Terms with $A_n<256$ cost at most $256N$, since the geometric series is at most $N$, and $N\le X^{3/5}$. They cost at most half the lower bound. For the others, (297) gives the upper bound
\[
        A_n\le 2^4 B_0^{2/3}
                  (\widehat h(P)/T^2)^{1/3} n^{2/3}d_n^{2/3}.
\]
The sum with the other weights has the elementary bound
\[
       \sum_{n\ge1} n^{2/3}d_n^{2/3} e^{-n/N} e_n^{-3/2}
                    \le 28(2D^2)^{2/3} b^{-1/3} N^{5/3}.                \tag{304}
\]
Indeed for $e_n=a$, one has $(b/a)\mid n$ and $d_n\le2D^2 b/a$. The sum of $n^{2/3}e^{-n/N}$ over multiples of $b/a$ is at most $4 N^{5/3}a/b$, by $x^{2/3}e^{-x}\le 2e^{-x/2}$ and the geometric series. The remaining sum over $a$ is bounded by $\sum_{a\ge1}a^{-7/6}\le7$. This is the reason the count of divisors of $T$ disappears.

Combining these estimates, cubing, and using $b\ge T/(2D^2)$ yields
\[
 \frac{\widehat h(P)}{T^2}
   \ge \frac{2^{-150}X T}{D^6 N^5 y^{9/2}}
   \ge \frac{2^{-170}X^6 Q}{d^{11}(\sigma^2)^5}
   \ge \frac{2^{-170}}{d^{11}} X^{-17/23} Q^{8/23}.
\]
For the middle step use $L\le2\log X$. This proves (302). The large residue norms for the finite mass in (303) provide five positive log powers. These are important for the final log ratio. Even in the small-$T$ regime the argument retains a log gain. Neither a bound for the number of conjugates of a point smaller than $D$ nor a conjectural isogeny theorem was used.


<a id="orbit-splitting"></a>

### 1.96 An integral splitting lemma for the multiplicity space

**PROVED-FULL [theorem | unchecked | universal] with the stated representation hypotheses.** Here is another way of handling arbitrary kernels. It uses the action on geometric Hom, even when adjoining its field would erase the information in that action. The decisive point is that a binary quadratic form has only two projective roots. No estimate on the full adelic index is used.

Fix a prime $\ell$, normalize $v(\ell)=1$, and let $W,V_0$ be free $\mathbb Z_\ell$-modules of ranks $m,2$. Suppose $G$ acts on their tensor product by
\[
         R_g\otimes M_g,\qquad \Gamma=R(G)\text{ finite},\quad H=\ker R.
\]
Require that $W_{\mathbb Q_\ell}$ be absolutely irreducible on **each subgroup of $\Gamma$ of index at most two**, including $\Gamma$. Put
\[
 q=v(|\Gamma|),\qquad
 t=\max\{j:\ M_h\text{ is scalar mod }\ell^j\text{ for every }h\in H\}
\]
and suppose $t<\infty$. Let $\Lambda\subset W\otimes V_0$ be a $G$-stable full lattice normalized so that the images by all $w^*\otimes1$ with $w^*\in W^\vee$ span $V_0$. Then
\[
        \boxed{\quad \ell^{\,2t+5q}(W\otimes V_0)\ \subseteq\,
                              \Lambda\ \subseteq\ W\otimes V_0 .\quad}     \tag{305}
\]
This includes $\ell=2$ with exactly the displayed budget. The two ranks in the hypothesis play different roles.

**Finite averaging.** If $\Gamma_0\le\Gamma$ has index at most two, its integral span contains $\ell^q\operatorname{End}(W)$. In fact for every matrix $X$,
\[
             m\sum_{R\in\Gamma_0}\operatorname{tr}(R^{-1}X) R
                                      =|\Gamma_0|X.
\]
This follows entry by entry from averaging $R A R^{-1}$, a scalar matrix by absolute irreducibility, and comparing traces. In particular for a primitive column $u$ the vectors $R u$ span at least $\ell^qW$. Both assertions persist after extension to the integers of any finite splitting field. We use the **original** valuation there, so strict inequalities on valuations allow ramification.

**A primitive column.** Take $h_0\in H$ attaining scalar depth $t$. Form
$T=(M_{h_0}-aI)/\ell^t$ with $a=(M_{h_0})_{11}$. This matrix is nonscalar modulo $\ell$. Extend the discrete valuation ring to split its characteristic polynomial. All eigenvalues are integral. For either eigenvalue $\lambda$ the matrix $T-\lambda I$ has rank one and a unit entry. Factor it as $v_0 f$ with a primitive column $v_0$ and primitive row $f$. By the normalization of $\Lambda$, there is $z\in\Lambda$ with $u=(1\otimes f)z$ primitive. The integral operator $1\otimes(M_{h_0}-(a+\ell^t\lambda)I)$ preserves $\Lambda$. Thus
\[
                         \ell^t u\otimes v_0\in\Lambda .
\]
We continue to write the same letters after extension of scalars. No rank-one projection on a Tate module over the ground field has been assumed.

If $v(\det(v_0,M_h v_0))\le t+4q$ for some $h\in H$, the two columns span at least $\ell^{t+4q}V_0$. Hence $\ell^{2t+4q}u\otimes V_0\subseteq\Lambda$. Apply $G$ and finite averaging with $\Gamma_0=\Gamma$. This gives (305).

**The small orbit.** Otherwise use $h=g h_0g^{-1}$ for all $g\in G$. As $\det M_g$ is a unit,
\[
                v(\det(x,Tx))>4q,\qquad x=M_g^{-1}v_0 .
\]
The quadratic $\det(x,Tx)$ is primitive because $T$ is nonscalar on reduction. It factors over the splitting ring as a unit times two primitive linear forms, by Gauss's lemma. Repeated roots cause no problem. At each of the primitive vectors $x$ one form has valuation **strictly greater** than $2q$. Thus the orbit of the line of $v_0$ over the local ring modulo the ideal $\{a:v(a)>2q\}$ contains at most two projective points. Indeed each form has precisely one primitive kernel line over that ring. Take the stabilizer $G_0$ of this reduced line. Then $[G:G_0]\le2$ and $[\Gamma:R(G_0)]\le2$, even if $G_0$ does not contain $H$.

In a basis starting with $v_0$ write $M_g=\left(\begin{smallmatrix}a_g&b_g\\c_g&d_g\end{smallmatrix}\right)$ for $g\in G_0$. Both diagonal entries are units and $v(c_g)>2q$. Regard $\Lambda$ as columns with two blocks in $W$. From the first primitive column and its $G_0$ translates divided by $a_g$ we get
$\ell^t(R_g u,(c_g/a_g)R_g u)$. By normalization take a second vector $(w,u')\in\Lambda$ with $u'$ primitive. Translates divided by $d_g$ have integral first half and second half $R_g u'+(c_g/d_g)R_g w$. Average separately on $u$ and $u'$, using one lift per element of $R(G_0)$ and integral coefficients as in the first paragraph. We obtain $2m$ columns in $\Lambda$ of the form
\[
      \begin{pmatrix}
         \ell^{t+q}I & B\\ E_1 & \ell^q I+E_2
      \end{pmatrix},\qquad
      v(E_1)>t+2q,\quad v(E_2)>2q,\quad v(B)\ge0                         \tag{306}
\]
entrywise. Divide the first $m$ columns by $\ell^{t+q}$ and clear $B$. The lower right is still $\ell^q I$ plus an error of valuation $>q$. Divide the last $m$ columns by $\ell^q$. The matrix obtained is unimodular. Thus $\ell^{t+2q}$ suffices in this case. Elementary divisors descend the inclusion to the original ring. This proves (305). In particular no averaging denominator depending on the order of the two-dimensional image is present.

**Two ways to descend through another lattice.** Write $c=\ell^{2t+5q}$. Suppose $\Lambda'\subseteq\Lambda$ is another stable full lattice. Let $V_1$ be the lattice spanned by its projections under $W^\vee$. It is $M(G)$-stable because $R_g$ acts invertibly on $W$.

1. If $\Lambda/\Lambda'$ has fewer than $m$ generators, then $cV_0\subseteq V_1$. Otherwise the image of $cW\otimes V_0$ in $W\otimes(V_0/V_1)$ requires at least $m$ generators, yet is a subquotient of that finite quotient.
2. If $m>1$, every scalar commutator in $\Gamma$ has order dividing two, and $G$ acts through an abelian image on $\Lambda/\Lambda'$, then $2cV_0\subseteq V_1$. The derived group of $\Gamma$ contains a nonscalar element $R$. Otherwise all commutators are scalar of determinant one. In the application $\Gamma$ is rational, so those scalars are $\pm1$. The centralizer of any nonscalar element would then have index at most two, contradicting absolute irreducibility on that subgroup. A scalar group itself is excluded for $m>1$. Lift $R$ to $g$ in the derived group of $G$. At least one off-diagonal entry of $R$ or one difference of diagonal entries has valuation at most $v(2)$. Otherwise conjugation by $R$ would act trivially modulo $\ell$ for odd $\ell$, or modulo 4 at two. The corresponding principal congruence subgroup is torsion-free, forcing $R$ scalar. Apply $c(R\otimes M_g-I)$ to the full product lattice and project onto the individual copies of $V_0$. Off-diagonal blocks and differences of diagonal blocks give exactly the indicated multiples of $M_g V_0=V_0$ inside $V_1$.

The first test is useful even when the other representation has generic nonabelian image. The second treats all CM dimensions at once.

### 1.97 A mixed theorem from the Galois action on Hom

**PROVED-FULL [theorem | unchecked | class].** Let $A/F$ be geometrically a product up to isogeny of any CM part and pairwise nonisogenous non-CM elliptic types, as in §1.3. For each non-CM type $i$ prescribe a model $E_i/K_i$, $F\subseteq K_i$, $[K_i:F]\le U$, with the following properties. The field is allowed to depend on $i$.

* On rational Tate spaces over $K_i$, the other types have a filtration with an abelian-image CM part and elliptic two-dimensional factors. It suffices that $K_i$ define the full endomorphism action on the CM part and identify the other non-CM parts up to isogeny with products of elliptics over $K_i$. More generally use an actual $K_i$-isogeny to such a product for the other non-CM parts. A pure power needs no condition here.
* Put $m=m_i$ and $W=\operatorname{Hom}_{\overline{\mathbb Q}}(E_i,A)$, a free lattice of rank $m$. Require absolute irreducibility of its finite rational Galois representation on every subgroup of the image of index at most two. For a mixture impose $m\ge3$. For a pure power the same irreducibility condition applies in every multiplicity.
* Use (A5) on the **one** elliptic representative $C_i$ constructed below, over $F(j(C_i))$. For example integral $j$, or at most $U-1$ poles over $K_i$, suffices on the whole isogeny class. The condition in this theorem is imposed on the actual projected representative if it can vary in the isogeny class.

Then all three archived assertions hold, with no restriction on the geometric isogeny, height or adelic index. In the notation of §1.2 one can take
\[
     M'=3^{g+2}M,\qquad U'=(2D)^{M'},\qquad V'=(U')^{M'},\qquad
                        B_{\rm Hom}=(V')^{200g^3}.                       \tag{307}
\]
For a pure power, or one non-CM power and any CM part, $M'=M$ suffices. The larger exponent in (307) is still within the printed exponent. For example $200g^3(M')^2<2^{100(g+1)^2}$, covered by the recursion in §1.25.

In particular let $A/F$ be geometrically isogenous to $E^m$ with $E/F$ non-CM, **$m$ odd and $\operatorname{End}_F^0 A=\mathbb Q$**. Integral $j(E)$ or at most $U-1$ poles over $F$ gives all three conclusions for arbitrary such forms and kernels. Indeed the commutant on $W_{\mathbb Q}$ is $\operatorname{End}_F^0 A$ by the equivalence on the isotypic part, so absolute irreducibility follows by semisimplicity and extension of scalars. On an index-two subgroup the dimension of the commutant over an algebraic closure is $1+\dim\operatorname{Hom}_\Gamma(W,W\otimes\epsilon)$ by induction and restriction, with $\epsilon$ the quotient sign. A sign self-twist would contradict determinants in odd dimension. This proves the test. The odd-dimensional case is nonempty beyond curves. On a symmetric group $S_{m+1}$ the sum-zero summand of the permutation representation has scalar commutant, by double transitivity. Its lattice gives the kernel of the sum on a product of conjugate copies of $E$ by descent, or the connected kernel of trace from restriction of scalars of $E$ over the corresponding degree-$m+1$ field. All varieties in that $F$-isogeny class have the same rational representation. The estimates do not require the input to be the trace kernel itself.

**The projected representative.** Fix $i$. Use an integral basis of $W$ to obtain an isogeny $E_i^m\to A_i$ onto the actual geometric isotypic part. Identify its rational Tate spaces with $W\otimes V_\ell E_i$ by evaluation. The complementary rational summand consists of the other types, and both summands are $G_{K_i}$-stable. The action on the first is exactly $R_g\otimes M_g$ with $M_g$ the action on the elliptic space. Project the actual $T_\ell A$ onto this summand, obtaining $L_\ell$. Take $V_{0,\ell}$ to be the sum of all $W^\vee$ projections of $L_\ell$. This $G_{K_i}$-stable lattice contains $T_\ell E_i$ and agrees with it at almost all primes. Therefore the $V_{0,\ell}$ are the Tate lattices of **one** $K_i$-quotient $C_i$ of $E_i$, by taking the finite subgroup $\bigoplus_\ell V_{0,\ell}/T_\ell E_i$. Here and below the lattice of a quotient is pulled back by its rational isogeny. The model depends only on the chosen identification as specified, with no choice of polarization on $A$.

**Bounding the simultaneous scalar depth.** Let $k_i$ be the field over $K_i$ of the action on $W$, and $d_i=[k_i:\mathbb Q]\le DU3^{g^4}\le U^2$. Put $s=\prod_\ell\ell^{t_\ell}$ with $t_\ell$ of (305) on $V_{0,\ell}$. Finiteness follows from open image, or by the following argument with finite truncations. Every cyclic subgroup of order $s$ of $C_i$ is defined as a subgroup over $k_i$. With $H_0=h(j(C_i))$, any of these quotients has invariant height
\[
                 H'\le 48(1+H_0)+12\log s+100 .
\]
This is (4) and stable isogeny comparison. We claim $s\le U^8$.

* If $1+H_0\le2U$, the cyclic map is a generator of its geometric rank-one Hom lattice, since otherwise it kills noncyclic full torsion. The elliptic isogeny bound at the end of §1.12 gives $s\le10^{13}d_i^2\max(4U,\log d_i)^2\le U^8$.
* If $1+H_0\le U(1+J)$, take a largest archimedean pole in the sense of §1.2, with reduced period ratio $\tau$. The cyclic group generated by $1/s$ in the normalized analytic torus gives period ratio $s\tau$ after rescaling. For $s\ge2$ this is reduced after translation. We have $1+J\le4(2\pi\Im\tau)$ and $2\pi s\Im\tau\le d_i H'+7$. Thus $s\le10^3 d_i U(1+\log s)$.
* If the maximum finite pole wins, take the cyclic group in the torus direction at a chosen prolongation. It is among the stable subgroups, and the invariant has local log pole multiplied by $s$. At least $1/d_i$ of the chosen lower weight is retained before the multiplication. This gives the same last inequality. In both cases $1+\log s\le2\sqrt s$ gives the claimed bound.
* In the sum branch use inertia directly, so that the scalar-level assertion does not need an unramified field of definition for the cyclic isogeny. At every pole of $F(j(C_i))$ the inertia on prime-to-residue-characteristic torsion of the short model becomes unipotent up to sign. Over $k_i$ at each pole its scalar depth at primes away from the residue characteristic forces divisibility of the local pole order by that part of $s$. At the residue characteristic, on the Tate line the diagonal ratio is cyclotomic. Thus if $\ell^h\parallel s$ and $v\mid\ell$, triviality of that ratio on inertia over a quadratic splitting field gives $\varphi(\ell^h)\le2d_i$ by total ramification of the local cyclotomic extension. Hence $\ell^h\le4d_i$. Altogether $s\le4d_i^2 n_v$ at every lower pole. Precisely, take a place of $k_i$ above $v$. In the prime-to-residue-characteristic Tate representation the tame Kummer entry of the period on inertia is its discrete order times a surjective tame character, since prime-to-residue roots of units are unramified. The quadratic sign is scalar and cancels. This gives the indicated divisibility even before the split extension. In the sum branch some lower order satisfies $n_v^2\le U$ since $\sum d_v\le H_0$. This proves $s\le U^8$ in all four cases.

**Separating the actual intersection.** In this paragraph write $L_0=L_\ell$ and suppress $\ell$. End at $L_j=T_\ell A\cap (W\otimes V_\ell E_i)$, the pure lattice. The quotient of the projected lattice by the pure one injects $G_{K_i}$-equivariantly into the complementary rational space modulo its pure lattice. Indeed subtract two lifts of the same projection. Intersect with the filtration on that divisible quotient coming from the indicated rational summands. This gives a chain from $L_0$ down to $L_j$ with each quotient either of abelian image or generated by at most two elements. The latter follows by projecting the complementary lattice on the corresponding two-dimensional successive space. At most $g$ steps are needed, counting the CM part once. At every stage use the projections $V_{u,\ell}$ of $L_u$ as in (305). Trivial steps can be inserted to make the length independent of the prime. Put
\[
 c_0=|\Gamma|^5 s^2\le U^{21},\qquad e_0=1,\qquad e_{u+1}=2c_0 e_u^3 .
\]
Inductively $e_u V_{0,\ell}\subseteq V_{u,\ell}\subseteq V_{0,\ell}$. Indeed the scalar depth on $V_{u,\ell}$ is at most $t_\ell+v_\ell(e_u)$, by applying a scalar congruence there to $e_u V_{0,\ell}$. At depth zero this statement is automatic. Thus (305) on $L_u$ costs a divisor of $c_0 e_u^2$. The two descent tests of §1.96 give the next inclusion, since $m\ge3$ if a step is needed. One final use of (305) gives
\[
              c_0 e_j^3 (W\otimes V_{0,\ell})\subseteq L_j,
         \qquad c_0 e_j^3\le(2c_0)^{(3^{j+1}-1)/2}.                      \tag{308}
\]
This works independently at all primes with the *same integer*.

Finally enlarge the full lattice of $A$ to the sum of the pure projected product lattices $W_i\otimes V_{0,i,\ell}$ and the projection on the CM part. This gives a geometric isogeny from $A$ to $\prod_i C_i^{m_i}$ times a CM partner. To see this algebraically one may use the rational product identification and clear common denominators, or take the finite torsion quotient given by the lattice enlargement. An integer $b$ which is a common multiple of the costs (308) also takes the projected CM lattice into the original lattice, by subtracting the other projections of a lift. We can use the product of the costs, so the degree is at most $b^{2g}\le U^{22g^2 3^{g+1}}\le (U')^{64g^4}$. For one non-CM type and at most a CM complement the exponent here can be replaced by $176g$, using $j\le1$. This fits $64g^4$ for $g\ge2$, and in dimension one $j=0$ gives $42g$. The model fields and (A5) fit $U'$. Apply §1.3 with this enlarged parameter. This proves (307). Only a bounded relative field for the original $j$ is used in that descent, irrespective of the ramification of the Hom field. In particular a first choice of an isogeny of enormous degree incurs no height multiplier in the answer.


### 1.98 Odd multiplicity and the optimal exponent of the order index

**PROVED-FULL [theorem | unchecked | class].** Without the finite-group hypothesis of §1.97 one can improve (36) in odd dimension. The improvement concerns the connected cyclic closure of the *point*, even when the original variety has even dimension. Use the one-type hypotheses of §1.12, allowing (38) over $k$ in place of (5) whenever specified below. Let $m$ be the dimension of the connected cyclic closure of a nontorsion $P$, let $X=1+h(j(E))$ for the chosen representative, and put $\varepsilon_m=m-2\lfloor m/2\rfloor$. If (A5) holds for the $k$-isogenous representatives as in §1.12, then
\[
                     h_A(P)\ \ge\ V^{-64g}X^{\varepsilon_m/m}.            \tag{309}
\]
If only the point estimates (5) or (38) over $k$ are available for every representative, one may use $\varepsilon_m/(3m)$ in place of $\varepsilon_m/m$. In particular this latter version applies with (A5+) there. With a real embedding of $k$ use the larger exponent even in this latter case.

Use the minimizing representative $C$ in §1.12 on the connected closure. Write $I$ for the index of the full additive order $\mathcal O$ in $M_2(\widehat{\mathbb Z})$ for $C$, and $s$ for the scalar depth product of its Galois action over $k$. Thus $s^3\mid I$, by the index of the scalars modulo $s$. Openness or (33) at every level gives $I<\infty$, with $I^{1/2}\le V(1+h(j(C)))$. With $R$ the two-column enlargement index of (35), the refinement is
\[
              \boxed{\quad R\le s^{\varepsilon_m} I^{\lfloor m/2\rfloor}.\quad}   \tag{310}
\]
For even $m$ this is (35). For odd $m$ use the graded spaces $U_0=\mathcal O[j]$ of §1.12 over $\mathbb F_\ell$ and the two-row space $W_i$ there. Every $U_0$ contains $1$. Put $b=\lfloor m/2\rfloor$. In place of (34) we claim
\[
       2m-\dim\langle U_0 W_i\rangle\le b(4-\dim U_0)+{\bf1}_{\dim U_0=1}.
\]
Indeed in dimension one the output rank is at least $b+1$ by the integral rounding of the contraction bound. In dimension three the first-row projection and its kernel have dimensions 1 and 2 in some order. Their contributions are at least $b+1$ and $m$. Dimension four is immediate. In dimension two write $U_0=\langle I,T\rangle$. If $T$ has a left eigenline use it as the first output row, getting contributions $b+1$ twice. Otherwise $U_0$ is the quadratic field over $\mathbb F_\ell$. The output span is a vector space over that field, so (34)'s lower bound $m$ improves to $m+1$. This works in characteristic two. Finally the number of grades of dimension one is $v_\ell(s)$, since the first nonscalar entry after subtracting a scalar appears exactly at that depth. Sum the inequalities as for (35).

Let $T_0=1+h(j(C))$. If (A5) holds on $C/k$, the scalar argument in §1.97 with $d=[k:\mathbb Q]\le V^{1/16}$ gives $s\le V$ (use $U\le V^{1/16}$). If $k$ has a real embedding the involution of complex conjugation has eigenvalues $1,-1$ on the two-dimensional space. A scalar congruence forces equality of these eigenvalues modulo that modulus by primitive eigenvectors. Hence $s\mid2$. Without either hypothesis use $s\le I^{1/3}$. The shortest row of §1.12 now costs at most
\[
             m R^{1/m}\le mV^2 T_0^{\,1-\delta},\qquad
   \delta=\varepsilon_m/m\quad\text{or}\quad \varepsilon_m/(3m)
\]
respectively. The multiple of $P$ used there has multiplier at most $V^{9g}$. The row maps it to a nontorsion point, of height at least $T_0 V^{-21}$. Use $T_0\ge X/V$ as in (36). This proves (309) and its variants.

For example if $A/F$ is simple over $F$ and of odd dimension $g$, geometrically isotypic of this elliptic type, every nontorsion point has connected closure of dimension $g$ since the closure is defined over $F$. If $r\ge g$ then $r^r c.\mathrm{reg}\ge V^{-64gr}X$ by minima and (309), with $r\ge3g$ sufficient for the weaker exponent. To pay for the original Néron height when the list generates, use (18) on the successive minima and $h_{\rm st}(A)^+\le V^2 X$ by the proof of (24). The product of the squared minima pays also for the largest squared minimum up to $V^{64g(r-1)}$. Thus $V^{100g}$ suffices for the final regulator inequality in these ranks. This conclusion uses neither absolute irreducibility of the multiplicity space nor a generator of rank one.

### 1.99 Sharp geometric row costs in every multiplicity

**PROVED-FULL [counterexample | unchecked | class] to improving the order exponent for a single elliptic row.** Let $m=a+b$, $b=\lfloor m/2\rfloor\ge1$. For arbitrarily large odd primes $p$, $N=p^2$, take a cyclic degree-$N$ isogeny $\phi:C\to D_1$ of non-CM elliptic curves. There are principal polarizations on $C^a\times D_1^b$ such that the least cost to **any** elliptic curve in the sense of §1.4 lies between
\[
                       c_m N^{b/m}\quad\text{and}\quad m N^{b/m}          \tag{311}
\]
for a constant $c_m>0$ independent of $p$. For a fixed $C/\mathbb Q$ and the field of definition of a cyclic subgroup of this order we can have $I\asymp_C N$ and $s=O_C(1)$ in (310). These examples concern geometric norms, with fields of definition allowed to grow. In particular they do not contradict (307).

**Two lattices.** Choose an $a$-space $U_0\subset\mathbb F_p^m$ nondegenerate for the standard dot product and let $U_1=U_0^\perp$. Write $L_i$ for the inverse image of $U_i$ in $\mathbb Z^m$. We may ensure
\[
      \lambda_1(L_0)\ge\epsilon_m p^{b/m},\qquad
      \lambda_1(L_1)\ge\epsilon_m p^{a/m} .
\]
In fact for a uniform $a$-space the probability of containing a fixed nonzero vector is $(p^a-1)/(p^m-1)\le2p^{-b}$, and the perpendicular space is uniform of dimension $b$. The number of nonzero vectors in a Euclidean ball of radius $R\ge1$ in the integral lattice is at most $(3R)^m$. Both radii are below $p$. Thus the two failure probabilities together are at most $4(3\epsilon_m)^m$. Degeneracy has probability $O_m(1/p)$. For a proof, a uniform subspace projects isomorphically to the first $a$ coordinates with probability tending to one by the product formula for the number of subspaces, or by the count of $p^{ab}$ graphs. In the graph chart the test is $\det(I+A^tA)=0$, a nonzero polynomial of degree at most $2a$. Take $\epsilon_m=1/24$ for sufficiently large $p$.

Take an integral basis matrix $G$ of $L_0$ whose first $a$ columns reduce to a basis of $U_0$ and whose last $b$ columns are $p$ times lifts of a basis of $U_1$. For example in the graph chart one can take
\[
 G=\begin{pmatrix}I&pJ\\A&p(I+AJ)\end{pmatrix},
           \qquad J\equiv-(I+A^tA)^{-1}A^t\pmod p .
\]
This has determinant $p^b$. The last $b$ rows and columns of $Q=G^tG$ are divisible by $N$. Put
\[
                  D_N=\operatorname{diag}(I_a,NI_b),\qquad
                  P=D_N Q^{-1}D_N .
\]
Then $P$ is positive symmetric, has determinant $N^b$ and the same integral divisibility property. Indeed $D_N^{-1}Q$ is integral unimodular, so $P=D_N(D_N^{-1}Q)^{-1}$. Use $P$ as the polarization on $C^m$ pulled back under $1\times\phi^b$. Its integral blocks yield an actual polarization on the target. Explicitly, for blocks $P_{11},NB,NB^t,NC_0$ take the symmetric homomorphism on the target, in product principal coordinates, with diagonal $P_{11},C_0$ and off-diagonal $B\phi^\vee,\phi B^t$. It corresponds to a line by the product and Poincaré constructions. Positivity follows by the finite pullback, and its degree is one since the pullback has Euler characteristic $N^b$, the degree of the map. One may work over a further number field for the line or triple it for a projective embedding, with only the constant factor of §1.4.

**Exact optimization including intermediate quotients.** For a primitive pair of integer vectors $(r,z)$ of respective lengths $a,b$, the row on the target to $C$ with coefficients $(r,z\phi^\vee)$ costs $Q[(r,z)]$. This follows by pulling back to $C^m$ and using the inverse matrix $P^{-1}$. On periods its image has index $\gcd(r_1,\ldots,r_a,N)$ because the two elementary coordinates are generated by $(r,z)$ and $(r,Nz)$. This is the degree of the isogeny from the quotient by the connected kernel to $C$. Every direction appears in this list, since one can postcompose a map to any elliptic curve by an isogeny to $C$ and divide the common content. The optimal price in that direction is therefore the quadratic cost **divided** by that index.

For $d\mid N$ restrict the first $a$ coordinates of the vector to multiples of $d$. The lattices of outputs under $G$ for $d=1,p,N$ are respectively $L_0,p\mathbb Z^m,pL_1$, by the column congruences and equality of indices. Minimizing the squared norms divided by $d$ over these three lattices gives exactly
\[
               \min\{\lambda_1(L_0)^2,\ p,\ \lambda_1(L_1)^2\}.            \tag{312}
\]
Indeed for each vector the largest available $d$ is its gcd above. Allowing content cannot decrease the minimum, as multiplying both coordinates by $k$ increases that gcd by a factor at most $|k|$. The lower bound in (311) follows with $c_m=\epsilon_m^2$ and the upper by Minkowski on $L_0$. In particular using $d=N$ alone, or ignoring the intermediate degree $p$, need not compute the optimum.

Finally choose $C/\mathbb Q$ once and take $p$ outside the finite set of primes supporting a congruence level in its open adelic image. The field fixed by the stabilizer of a cyclic $p^2$ subgroup has degree $p(p+1)$ by the line orbit. Its image at $p$ is the full stabilizer, with lower-left entry divisible by $p^2$ in an adapted basis. The additive span has exactly that single restriction, by taking differences of unipotents and of diagonal units at odd $p$. At other primes the projected image is unchanged by the independent full $p$-factor. Thus its additive index is a fixed factor times $N$ and the scalar depth product stays bounded. The minimizing choice of elliptic representative in (310) does not alter the full additive order's index: conjugation on a two-by-two matrix space has determinant one. This proves the geometric sharpness assertion.


### 1.100 A quadratic trace test, including multiplicity two

**PROVED-FULL [theorem | unchecked | class].** In §1.97 it suffices to require absolute irreducibility over $K_i$ itself, with the following finite tests for its possible failures over quadratic extensions. This also allows non-CM multiplicities **two** in mixtures. Keep the requirement $m_i\ge2$ in a mixture. Keep the abelian-image CM part. For the two-dimensional factors of the complementary filtration take actual elliptic representations over $K_i$ when $m_i=2$.

For an elliptic representation $M$ over $K=K_i$ and a quadratic character $\psi$ of $G_K$, call an integer $B_\psi\ge1$ sufficient if for every prime $\ell$ there is a $g\in G_K$ with
\[
         \psi(g)=-1,\qquad
              v_\ell(\operatorname{tr} M_{g,\ell})\le v_\ell(B_\psi).
                                                                            \tag{313}
\]
In particular one can take the gcd of any set of sufficient integers. Impose the following conditions separately at each $i$.

1. For every nontrivial quadratic character $\psi$ of $\Gamma$ with $W_{\overline{\mathbb Q}}\simeq W_{\overline{\mathbb Q}}\otimes\psi$, require (313) with $B_\psi\le U^5$ on the elliptic type $E_i$ itself. The character is inflated via $R$. Isogenies do not change the trace and quadratic twists do not change its valuation.
2. If $m_i=2$, for each complementary elliptic representation require (313) with $B_\psi\le U^5$ for the single character $\psi=\det R$. No such requirement is imposed on the CM part. For a two-dimensional absolutely irreducible finite rational representation the determinant character is nontrivial. Indeed a finite orientation-preserving real group in dimension two is abelian by averaging a metric. Every negative-determinant element is a reflection and has trace zero.

Then all three clauses hold with (307) using $M'=4^{g+2}M$. In particular for a pure geometric square with $E/F$ non-CM, $\operatorname{End}_F^0 A=\mathbb Q$, and integral $j$, it suffices to check the traces in test 1. This uses the actual multiplicity action. It does not assert that every quadratic sign has a small detecting prime.

**A concrete sufficient input for (313).** One finite place $v$ of $K$ of norm $\le U$ inert in the quadratic extension, of ordinary good or potential multiplicative reduction for $E$, suffices. For $\ell$ away from its residue prime $p$ take arithmetic Frobenius, which has trace $a_v\ne0$ in the first case and $\pm(Nv+1)$ in the second by the possibly twisted Tate description. In the second case an arbitrary lift is allowed. Let $b_v$ be the absolute value of this trace. At $p$ vary that lift through inertia. For ordinary reduction the connected and étale sequence gives diagonal characters on the rational Tate space whose ratio on inertia is cyclotomic or its inverse. Indeed the rank-one étale quotient is unramified and the determinant is cyclotomic. The same ratio assertion holds for potential multiplicative reduction since the twisting sign cancels. The set of ratios obtained is therefore a coset of the cyclotomic image of inertia. All these elements have negative sign under $\psi$. If every trace were zero mod $p^h$, all ratios would be $-1$ there. Then $\varphi(p^h)\le [K_v:\mathbb Q_p]$ by total ramification of the cyclotomic extension over the maximal unramified field of $\mathbb Q_p$. Hence the minimum trace valuation is at most $\lfloor\log_p(2[K:\mathbb Q])\rfloor$. We can take
\[
                      B_\psi=b_v p^{\lfloor\log_p(2[K:\mathbb Q])\rfloor}
                          \le U^5.
\]
This argument does not omit $p=2$, and the traces at the residue prime need not be those of a chosen Frobenius polynomial.

**Exchange of the two lines.** In §1.96 let $b$ be the valuation of the product of the sufficient integers in test 1. The number of characters is at most $m^2$ by the decomposition of $\operatorname{End}(W_{\overline{\mathbb Q}})$, so the product is at most $U^{5m^2}$. We claim (305) with
\[
                            2t+5q+2b                                           \tag{314}
\]
in place of $2t+5q$. Use the first case there with threshold $t+4q+2b$. Otherwise the orbit of $v_0$ has at most two lines at precision $>2q+b$ by the quadratic argument. If the orbit is one line already at the coarser precision $>2q$, use (306) with all of $G$. If two lines remain there, the permutations of the two sets at the two precisions are identical. The image of the stabilizer either gives absolute irreducibility, in which case (306) again applies, or is an index-two subgroup with reducible restriction. In this latter case $H$ is in the stabilizer since its image has index two. By the induction and restriction calculation in §1.97 the action on the two lines gives one of the quadratic self-twists in test 1.

Choose primitive representatives $v_1,v_2$ of the two lines at the finer precision. Then $v(\det(v_1,v_2))\le2q$. Every $g$ in the negative coset exchanges the lines, so its matrix in these columns has both diagonal entries of valuation $>b$. In fact before this change of basis each column is a unit times the opposite representative up to error of valuation $>2q+b$. The inverse change costs at most $2q$. Thus the trace has valuation $>b$ throughout the coset, contradicting (313). This proves (314) also when a quadratic splitting ring was required for the primitive column.

**The two-dimensional quotients.** Repeat the last two tests of §1.96 with $c=\ell^{2t+5q+2b}$ and put $A_0=(c V_0+V_1)/V_1$. The module $W\otimes A_0$ is a subquotient of the layer $\Lambda/\Lambda'$ by (314). If the layer lies in a two-dimensional elliptic divisible quotient and $m=2$, $A_0$ must be cyclic. If its order is $\ell^h>1$, $W\otimes A_0$ is free of rank two modulo $\ell^h$. Its traces agree with those of the complementary elliptic representation modulo $\ell^h$. Indeed take the two stable preimage lattices in the rational two-dimensional space. Their quotient has elementary divisors both $\ell^h$, so the smaller is precisely $\ell^h$ times the larger. On the other hand the traces on $W\otimes A_0$ vanish on the negative determinant coset by test 2, since the tensor multiplier is one-dimensional. Thus $h\le v_\ell(B_\psi)$ for that complementary type. When $m>2$, $A_0=0$ as before.

**The abelian layer with scalar derived group.** Write $\epsilon=v_\ell(2)$. If $\Gamma$ has a nonscalar element in its derived group the argument of §1.96 still gives exponent $\le\ell^\epsilon$ on $A_0$. Otherwise, since $m>1$ and $W$ is absolutely irreducible, there are $x,y$ with $R_x R_y=-R_y R_x$ by rationality and noncommutativity. Write the two exponents of $A_0$ as $0\le a_1\le a_2$, allowing zeros. On $A_0$ the commutator of $M_x,M_y$ acts by $-I$, because the tensor action is abelian. On the cyclic characteristic subgroup $\ell^{a_1} A_0$ every commutator acts trivially. Thus $a_2-a_1\le\epsilon$. Also $A_0$ maps onto $V_0/\ell^{a_1}V_0$ by taking the quotient of $cV_0$ at that precision. There the two matrices anticommute, whereas both commute with $M_{h_0}$ as $R_{h_0}=I$. If $a_1>t+\epsilon$, they both commute with the primitive nonscalar $T$ of §1.96 modulo $\ell^{a_1-t}$. Its centralizer is commutative by the cyclic basis argument after (232). Since both matrices are invertible, commutation and anticommutation contradict $a_1-t>\epsilon$. Hence $a_2\le t+2\epsilon$.

Consequently each step after normalizing $V_0$ costs at most the multiplier in (314) times either the test-2 integer, 1, or $4s$ for the abelian part. If $e_u$ is a global containment multiplier at step $u$, the current scalar depth product divides $s e_u$. The next multiplier can be taken to be the old one times the current uniform multiplier and the corresponding additional factor. It satisfies
\[
          e_{u+1}\le U^{31+14g^2}e_u^4,\qquad e_0=1 .
\]
Here we use **actual products of integers**, since a numerical upper bound does not confer divisibility. Use one more step as an upper bound for the final pure inclusion. At most $g+1$ iterations and multiplication over the types give total degree at most
$U^{2g^2(31+14g^2)(4^{g+1}-1)/3}\le(U')^{64g^4}$ with the stated $M'$. Apply §1.3. This finishes the extension to multiplicity two.


### 1.101 Geometric squares from a single nonscalar element

**PROVED-FULL [theorem | unchecked | class].** Let $E/F$ be non-CM and $A/F$ geometrically isogenous to $E^2$. Write $W=\operatorname{Hom}_{\overline{\mathbb Q}}(E,A)_{\mathbb Q}$, $R:G_F\to\Gamma\subset\mathrm{GL}(W)$ for the finite action, $k$ for its splitting field and $d=[k:\mathbb Q]\le D3^4\le U$. Here $U,V$ are from §1.2 with $g=2$. Assume (A5) or (A5+) over $k$ for each elliptic curve $k$-isogenous to $E_k$. Integral $j$ or at most $U-1$ pole places over $k$ suffices, since potential good reduction is isogeny invariant. The following test gives **all three literal clauses with $B_{\rm A4}$** for arbitrary height, polarization and geometric kernel. It includes rationally reducible and cyclic actions not covered by absolute irreducibility in §1.100.

Fix a nonscalar $R_0\in\Gamma$, with distinct eigenvalues $u,w$. Write $t_\ell(s),d_\ell(s)$ for trace and determinant on $V_\ell E$. Require a common positive integer $B\le U^{10}$ such that for every $\ell$ there exists $s\in G_F$ with $R_s=R_0$ and, putting $t=t_\ell(s),\,d_s=d_\ell(s)$,
\[
 v_\ell\big((u-w)^2 d_s ((u+w)^2d_s-uw\,t^2)\big)\le v_\ell(B).
                                                                            \tag{315}
\]
All three of $(u-w)^2,(u+w)^2,uw$ are rational integers. The test uses an integer with the indicated divisibilities at **all** primes. The same element $s$ need not work everywhere.

**Sufficient local conditions.** Each of the following local conditions supplies a choice of $R_0$ and $B$.

* A place of good ordinary or potentially multiplicative reduction, of norm $q\le U$, with a lift of arithmetic Frobenius acting by $R_0$.
* A place of good ordinary or potentially multiplicative reduction of **any** norm, with some inertia element acting by $R_0$.
* A place of good supersingular reduction unramified over $\mathbb Q_p$ at which the inertia action on $W$ contains a nonscalar element. Here choose $R_0$ as below.
* Two places of different residue characteristics, with $E$ semistable at both and with $R_0$ in the image of both inertia groups for suitable choices of places above them.

For $\ell\ne p$ in the first case take $d_s=q$ and $t=a_v$ or $\pm(q+1)$, respectively. The factor $q$ outside the parenthesis is a unit. The remaining absolute integer $b_0$ is nonzero and at most $16q^2$. In the ordinary case reduce the parenthesis modulo $p$ using $p\nmid a_v$, and in the multiplicative case use $t^2=(q+1)^2$. For the other cases at $\ell\ne p$, $d_s=1$ and $t=\pm2$, giving $b_0=(u-w)^4\le16$. This settles the two-place alternative at once.

At the residue prime in the first two cases vary the chosen lift or inertia element by $I_v\cap\ker R$. By the connected and étale or twisted Tate argument of §1.100, the ratio $z$ of the two diagonal characters ranges over a coset of index at most $[F_v:\mathbb Q_p]|\Gamma|\le d$ in $\mathbb Z_p^\times$. Up to units the factor in parentheses is $(z-u/w)(z-w/u)$, by $t^2/d_s=z+2+z^{-1}$. If $p>2d+1$ avoid both roots in the residue field. Otherwise take $h$ minimal with $\varphi(p^h)>2d$, so $p^h\le4dp$. There are at least three distinct ratios modulo $p^h$. At most two of them have distance to one of the two roots of valuation at least $h$, even in a ramified splitting field with $v(p)=1$. Thus $B=b_0$ in the first situation and $B=b_0p^{2h}$ in the second suffice. Both are at most $U^{10}$, using $p\le2d+1$ when paying for $h$. The discriminant factor $(u-w)^2$ already divides $b_0$.

For the supersingular alternative all nonzero $p$-torsion reduces to the origin. The formal multiplication series has linear coefficient $p$, every coefficient below degree $p^2$ divisible by $p$ and coefficient in degree $p^2$ a unit, by height two and unramifiedness. Thus each nonzero torsion parameter has valuation $1/(p^2-1)$, by comparing the possible least terms. Its inertia orbit has at least $p^2-1$ elements by the value group over the maximal unramified field. The inertia action on $E[p]\setminus0$ is transitive. The wild image is a normal $p$-group with nonzero fixed space, hence trivial by irreducibility. The tame image is cyclic irreducible and therefore contained in $\mathbb F_{p^2}^\times$, with equality by the orbit size. The eigenvalue ratios of that Cartan have order $p+1$ as a group. For $p\ge3$ the lifts of generators of this quotient generate inertia, since they include a full coset of the kernel. At least one such lift acts nonscalarly on $W$. Take its action as $R_0$. Its elliptic ratio has order $p+1>3$, whereas the reductions of $u/w,w/u$ have order at most three. This proves (315) with $B=b_0$.

At $p=2$ take the simultaneous inertia quotient given by the ratio and cyclotomic determinant modulo 8. It is $C_3\times(\mathbb Z/8)^\times$ by unramifiedness, surjectivity on each factor and coprimality. Elements nontrivial in both factors generate the product by the same coprimality argument. Their lifts therefore generate inertia. Take one with nonscalar action $R_0$. For a reflection or order-four rotation the forbidden ratios both reduce to 1, avoided by this lift. For order three or six, $(u+w)^2=uw=1$ and the odd determinant is not 1 modulo 8. No square has that residue, so $v_2(d_s-t^2)\le2$. Consequently $B=4b_0$ works. There is no lower bound on the residue characteristic in this test.

**Integral projections.** In rational homology identify $H_1(A,\mathbb Q)=W\otimes H_1(E,\mathbb Q)$ by evaluation after fixing a complex embedding. Write $\Lambda$ for the actual period lattice of $A$ in it. At every $\ell$ its completion is stable under $R_s\otimes M_{s,\ell}$ with $M_{s,\ell}$ the elliptic action, by comparison on torsion. Let $\pi_u,\pi_w$ denote the eigenprojections on the multiplicity space. Over the splitting DVR the two characteristic polynomials on the projected spaces are $f_a(X)=X^2-at X+a^2d_s$, $a=u,w$. Their resultant is exactly the expression in (315). The adjugate of the Sylvester matrix writes the resultant as an integral polynomial combination of $f_u,f_w$. Evaluating the two summands on the tensor action and using Cayley–Hamilton on each summand gives, after multiplication by an integral scalar,
\[
                  B\pi_u\Lambda_\ell,\ B\pi_w\Lambda_\ell
                         \ \subseteq\ \Lambda_\ell                           \tag{316}
\]
after extension of scalars. This does not require a semisimple elliptic matrix.

In these coordinates the archived polarization is a positive rational symmetric form on $W$ times the elliptic alternating form, by $\operatorname{End}^0 E=\mathbb Q$. It is $R$-invariant in its first factor, since the polarization is defined over $F$ and the second factor transforms by the cyclotomic character. This holds after rescaling the elliptic form by a positive rational scalar as well.

**Reflections.** If the eigenvalues are rational they are $1,-1$. Their axes are orthogonal. The two rational projections multiplied by $B$ are actual endomorphisms by (316) at every prime, and are defined over $k$. Map to their actual elliptic images. The restricted polarization on each image has positive integral degree. Its height on the projected point is at most $B^2h_A(P)$ by orthogonality. The two image curves may be distinct isogenous curves. No identification of their integral periods is needed.

**Rotations.** Otherwise $u,w$ are reciprocal of order 3, 4 or 6. Write $V_0=H_1(E,\mathbb Z)$. Let $M_0$ be the lattice in $W$ generated by the two columns of all elements of $\Lambda$ in a basis of $V_0$. Let $V_1$ be the lattice generated by all contractions of $\Lambda$ by $M_0^\vee$. Then
\[
        \Lambda\subset M_0\otimes V_1,\qquad V_1\subset V_0.
\]
Contraction by $V_1^\vee$ still generates $M_0$, since the contractions by $V_0^\vee$ already do. Locally, stability of $\Lambda$ and invertibility of the elliptic action on $V_0$ show that $M_0$ is $R$-stable. The same argument on the other factor then gives stability of $V_1$ under the elliptic action. After a common homothety, $V_1$ thus gives an elliptic curve $C/F$ by a finite rational subgroup quotient as in §1.97. Use the principal alternating form of this elliptic target, equivalently the positive determinant form in a basis of $V_1$, and call the corresponding rational symmetric factor on $W$ simply $P_0$.

In a splitting DVR $\mathcal O$ write $\pi_a M_0=\mathcal O w_a$ and $\pi_a\Lambda=w_a\otimes L_a$ for $a=u,w$, with completions and scalar extensions understood. Each $L_a\subseteq V_1\otimes\mathcal O$ contains a primitive vector, by contraction onto $M_0$. Since $(u-w)\pi_a$ preserves $M_0$, contraction by $M_0^\vee$ gives
\[
                 (u-w)V_1\subseteq L_u+L_w .
\]
Let $h$ be the least valuation of a determinant of one vector from each $L_a$. Pairs from the same $L_a$ also have determinant valuation at least $h$. Indeed complete a primitive vector of the opposite lattice to a basis. All second coordinates in the first lattice then have valuation at least $h$. Complete a primitive vector of $L_u$ to a basis of $V_1$ and multiply its companion by $u-w$. The preceding containment shows $h\le v(u-w)$.

Invariance of $P_0$ makes both eigenlines isotropic, since $u^2,w^2\ne1$. Pair $B\pi_u\Lambda$ with the **unprojected** $\Lambda$ in the integral alternating form. Only the opposite projection contributes. By (316) we obtain
\[
 v\big(BP_0(w_u,w_w)\big)\ge-h\ge-v(u-w),\qquad
                         BP_0(M_0,M_0)\subseteq\mathbb Z.                    \tag{317}
\]
For the last assertion, values on the original lattice are rational and their two projected coordinates are integral in the indicated bases. In orders 3 and 6, $(u-w)^2=-3$, so a possible loss of half a digit rounds down to zero on rational values. In order 4 the only issue is 2. The lattice $M_0$ is free of rank one over $\mathbb Z[i]$ with $i=R_0$, since this ring is principal. For a generator $x$ take $w_a=\pi_a x$. The Gram matrix on $x,ix$ is $2P_0(w_u,w_w)$ times the identity, and the 2 cancels the possible whole digit. This proves (317) at every prime.

By the simultaneous-minima argument in §1.2 applied to $BP_0$, two independent rows in $M_0^\vee$ have costs for $P_0$ at most $16B$. They are actual maps to $C$ by the containment of period lattices, defined over $k$ by the rational Hom identification. This gives the needed comparison even when the two eigenlines individually have no rational elliptic images.

**Conclusion and examples.** In both cases the two maps have finite joint kernel. Every nontorsion point hits a nontorsion output on an actual elliptic $C_i/k$. By (5) or (38) its height on $A$ is at least $(1+h(j(C_i)))V^{-24}$, since $\max(B^2,16B)\le V^3$. A flag by an actual elliptic subvariety and its quotient gives $\#A(F)_{\rm tors}\le V^{18}$ without paying for the joint kernel. For a generating set at height at most $t$ choose one nontorsion member and its detected $C_i$. The entire surface is $k$-isogenous to $C_i^2$, hence $h_{\rm st}(A)^+\le V^2(1+h(j(C_i)))$ by (3) with source $C_i^2$ as in (24). Equations (18) and (1) now give the assertion. No support cost for $k/F$ was inserted in a point gap.

For example, this covers the entire $F$-isogeny class of $E\times E^\chi$ when a quadratic character $\chi$ ramifies at one allowed inertia place. It also covers the $F$-isogeny class of the connected kernel of trace from a cyclic cubic extension ramified at such a place. The latter representation is the sum-zero rational permutation plane and a generator acts by a rotation of order three. Neither example requires a bound on the norm of the ramifying place in the inertia tests. Over $\mathbb Q$, a nonscalar action is projectively ramified somewhere at a finite place, since the nontrivial field of the projective action has discriminant of absolute value greater than 1 by Minkowski. Thus for semistable $E/\mathbb Q$ and $F=\mathbb Q$ this test covers every nonscalar action under the stated height hypothesis. A scalar action supplies no $R_0$. The next result uses different input and also handles scalar actions.

### 1.102 Every multiplicity with CM by restricting ramification of an odd character

**PROVED-FULL [theorem | unchecked | class].** Here is a fourth test with $M=1$ in (230), valid **over every $L$**. It uses the external input of §1.74. In particular a single rational non-CM elliptic type satisfying this test and (A5) over $\mathbb Q$, with **any** multiplicity and any CM part, gives all three literal clauses over every $F$, with arbitrary geometric isogenies, twists and polarizations. It suffices that the rational model have the following local properties.

* At 2 and at $p\le37$ with $p\equiv3\bmod4$, some local quadratic twist is semistable.
* At $p>37$ with $p\equiv3\bmod4$, the Kodaira type is neither $\mathrm{III}$ nor $\mathrm{III}^*$.

There is no condition at any $p\equiv1\bmod4$ for this test. More generally the properties are only needed on a set meeting the finite ramified primes of every imaginary quadratic subfield of $L$. For the displayed choice note that a negative quadratic discriminant must ramify at 2 or at some $p\equiv3\bmod4$ by the fundamental discriminant formula.

**Proof of the test.** Suppose (235) fails with $M=1$. Keep $\epsilon,r,j,z$ of §1.75, so $z-\epsilon=j-r-4\epsilon>v_\ell(24)$. The odd character $\chi$ constructed there is trivial on $G_L$. The trace argument there for $D_0$ applies to *every* $s\in G_{\mathbb Q}$ with $\chi(s)=-1$ and gives
\[
                        v_\ell(\operatorname{tr}M_{s,\ell})\ge z-\epsilon.
                                                                             \tag{318}
\]
Choose a prime $p$ of ramification of $\chi$ among the tested primes.

If $\ell\ne p$, take a negative element of inertia. In the first local alternative its trace is $\pm2$. In the second it is $\pm1$ or $\pm2$. Indeed in the potentially multiplicative case use the Tate twist. In the potentially good case away from 2 and 3 the denominators of the minimal discriminant valuation divided by 12 are $1,2,3,6$ after the two exclusions. The scaling to good reduction used in §1.74 shows that inertia has order dividing one of these denominators on $V_\ell E$ and has determinant 1. All these traces contradict (318).

Suppose $\ell=p$ in the first alternative. A local twist changes neither matrix conjugation nor trace valuation. At ordinary or multiplicative reduction use (236) on inertia with cyclotomic value 2 for odd $p$ or 3 for $p=2$. It forces the square of this value to be 1 modulo $\ell^{j-r-2\epsilon}$, contrary to $j-r-4\epsilon>v_\ell(24)$. At good supersingular reduction use the full inertia ratio group of §1.101. The lifts of its generators generate inertia and some lift must have negative sign. The ratio has order $p+1>2$ even for $p=2$, so the trace is nonzero modulo $p$, contradicting (318).

Finally suppose $\ell=p>37$. The rational residual image cannot be full. The line of $A$ modulo scalar matrices in §1.75 is nonzero modulo $p$ and invariant. For a full image each elementary unipotent acts trivially on that line since it has order $p$. It would centralize the traceless representative of that line, impossible since the two opposite elementary unipotents have only scalars in their common centralizer. By the same RSZB dichotomy as in §1.74 the residual image is in a nonsplit normalizer. It has order prime to $p$, so the inertia image is cyclic. The orbit estimate there at level one, already over the maximal unramified base and after the good extension of degree $\le6$, gives projective inertia order at least $(p+1)/6>2$. Thus lifts of a generator of the residual inertia image have nonzero trace modulo $p$, and one is negative as before. This contradicts (318) and proves the test. No estimate for a least inert prime occurs.

**Mixed consequence.** For several pairwise nonisogenous rational types impose this test separately, (A5) over $\mathbb Q$ and (238) for the pairs. Take $k_0,k$ as in §1.76, using the full Hom and CM fields of §1.3 and (if needed) the level extension as in §1.16. The degrees fit $V^{1/16}$ by those estimates. For each type even the double fields have degree $\le V^{1/8}$, so (230) gives $T_i$ and the quantities in (237) at most $2^{1080}V^{14/8}\le V^4$. Apply §1.76, with no pair tests when there is only one type. Thus $B_{\rm diag}$ suffices. In particular the height test here is on **one rational representative per type**, and the CM part has no index, conductor or height restriction.

**An explicit family with no pole places.** For any number $1\le m\le g$ of non-CM types take independently varying integers
\[
 j_i=1728+x_i^2,\qquad x_i\equiv1\bmod2,\qquad
 x_i\equiv2\bmod p\quad(3\le p\le37,\ p\text{ prime}).                    \tag{319}
\]
Exclude CM values, a finite exclusion by the classification of rational singular moduli. The small-prime test holds. At 2 and 3 each $j_i$ is a unit. Solve $-b(1+432b)=1/j_i$ by Hensel, using derivative $-1$ in the residue field. Then $y^2+xy=x^3+b$ has $c_4=1$ and unit discriminant $1/j_i$. At the remaining odd small primes $1732=4\cdot433$ and 4 are units, so §1.2 gives good reduction. Equality of invariants suffices up to a quadratic twist. At larger primes the two excluded Kodaira types would have odd minimal discriminant valuation, contradicting $j_i-1728=c_6^2/\Delta=x_i^2$. Hence every such type passes (318)'s ramification test, and (A5) is automatic.

To enforce all the pairs choose $h=\lceil\log_2 m\rceil$ distinct primes $q>37$ congruent to 3 modulo 4, with $4q\le V$. To see the size bound start with $P$ the product of primes at most 37, so $4P<2^{50}$. At each step adjoin to $P$ a prime factor of $4P-1$ congruent to 3 modulo 4. Each new $4P$ is less than the square of the previous one. Thus $\log_2(4P)<50\cdot2^h\le100g$. Label the $m$ indices by distinct words of length $h$ in two symbols, using one prime per position.

For symbol zero impose $x_i=q\bmod q^2$. In §1.2 the parameter $a=j_i/(1728-j_i)$ has valuation $-2$ and the twist by $q$ has coefficients $3q^2a,2q^3a$. The first is a unit and the second vanishes on reduction. The good trace is zero by pairing $X,-X$ in the character sum since $-1$ is nonsquare. For symbol one prescribe a unit $x_i\bmod q$ with $j_i\ne0\bmod q$ giving ordinary reduction. Such an input always exists. Put $n=(q-1)/2$. The trace modulo $q$ is the coefficient of $X^{2n}$ in $(X^3+3aX+2a)^n$ by the character sum. It is a nonzero polynomial in $a$ of degree at most $\lfloor n/2\rfloor$. Indeed the terms with $i$ cubic choices have the other two counts $2n-3i,2i-n$. The range $\lceil n/2\rceil\le i\le\lfloor2n/3\rfloor$ is nonempty and gives distinct degrees $n-i$ with nonzero coefficients. The permitted squares supply at least $n-1$ distinct parameters, more than its degree. This gives the required class.

All these congruences are simultaneous by CRT. In each pair one position separates good ordinary from good supersingular after twists, proving geometric nonisogeny. A common totally ramified semistable lift as in (238) retains the squared traces, since further ramified twisting signs disappear on squaring. Thus the pair has a probe with nonzero squared trace difference at most $4q\le V$. There are infinitely many independent choices of each invariant. This proves all three clauses for any multiplicities and any CM part added to these types, uniformly over the ground field and over the full geometric isogeny class.

**How many integral invariants does this give?** For each fixed $m$, fix the labeling primes above. For every sufficiently large $X$, there are at least
\[
                    c_m\left(\frac{X}{\sqrt{\log X}}\right)^m              \tag{320}
\]
distinct ordered tuples of non-CM integral invariants $1728<j_i\le X$ with the same conclusion, for a constant $c_m>0$. Here $X$ bounds the integers themselves, not their logarithms. This counting statement uses the classical Landau–Ramanujan theorem for positive integers representable as a sum of two squares. It is not used in any height coefficient.

Indeed replace $x_i^2$ in (319) by any positive sum of two squares $b$ congruent to that prescribed square modulo
$L=(\prod_{p\le37}p)\prod q^3$. At a zero bit the valuation is exactly two and the same twisted reduction argument works. All other required reductions are unchanged. Every $p\equiv3\bmod4$ has even valuation in $b$, so the parity argument still applies. To count, let $\mathcal N$ be the positive sums of two squares coprime to $L$. Their count to $Y$ is asymptotic to
$K\prod_{p\mid L}(1-1/p^{e_p})Y/\sqrt{\log Y}$, with Landau–Ramanujan constant $K>0$, $e_p=2$ for $p\equiv3\bmod4$ and 1 otherwise. This follows by finite inclusion-exclusion, since on sums of two squares divisibility by $p$ is equivalent to membership in $p^{e_p}$ times that set, by the two-squares theorem.

For each occupied class $r$ of $\mathcal N$ modulo $L$ fix a representative $n_r\in\mathcal N$. For each desired label fix $1\le y_r\le L$ with $r y_r\equiv x_i\bmod L$. On this class the map $n\mapsto n_r y_r^2 n$ is injective and gives sums of two squares in the required residue. All multipliers are bounded in terms of the fixed labeling data. Restrict $n$ to $(X-1728)$ divided by the largest such multiplier and use the most numerous class there. Discarding finitely many CM values leaves $\gg_m X/\sqrt{\log X}$ choices for every label. Their Cartesian product gives (320). Every choice of multiplicities with the required total dimension and every admissible CM partner are still allowed.

**Supplementary finite checks [theorem | unchecked | finite_test].** These are outside the companion totals. The AWS scripts `0383-extra.py` and `0389-ordinary.py` have SHA-256 `95e95e77b24b3716dcc411682a85774277427c58a5cdf9faadfd59a2d1a68e64` and `1d767fa96521ab2970420748214d1a2958984c0de44131ba018bddf94d9987e2`, with receipts `0383-resultant.json` to `0385-ratio.json` and `0389-ordinary.json`. SymPy gives the exact resultant (315). To reproduce the graph test, for $N=2,4,8,3,9,5,7,11$, $s=-1,0,1$, take all matrices $T\bmod N$ nonscalar modulo the underlying prime and satisfying $a(1+\det T)+s\operatorname{tr}T=0\bmod N$, where $a=1$ for $s=0$ and 2 otherwise. This is the isotropy condition on $(v,Tv)$ for Gram matrix with diagonal $a$ and off-diagonal $s$. Take every invertible $M\bmod N$ for $N\le5$ and otherwise the identity and all invertible companions $\left(\begin{smallmatrix}0&-d\\1&t\end{smallmatrix}\right)$ with least nonnegative $d,t$. Test $TMT+M+sMT=0\bmod N$ for stability under the tensor of the trace-$s$ determinant-one companion with $M$. Of 838,538 pairs, all 5,362 stable ones gave $N\mid(s^2-4)\det M\,(s^2\det M-(\operatorname{tr}M)^2)$, with exact valuation in 96 chosen lifts. Four incorrect expressions each failed, including the plus sign at $N=7,s=-1,T=(0,1\,;\,3,3)$ in row order, $d=1,t=6$, where the correct value is 105 and the changed value is $-111$. The inertia budget was checked at 930 pairs. The second script compared all 1,737 allowed parameters for the 24 primes $37<q<270$ congruent to 3 modulo 4 with direct point counts. It found 1,678 ordinary parameters, at least one per prime. It also checked the order-12 generation at 2. These are arithmetic checks, independent of existence claims for general abelian varieties.

<a id="receipt-map"></a>

### 1.103 Finite verification and recovery record

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [companion](../checks/astra63_w20_programm_a_persistent_noncm_mixed_ls_check.py) at SHA-256 `b47c2e90364c76d9744f687a9dd2bd41eb5e9275d723682056d4ebd44a7f23b3` ran on AWS with Python 3.12.3, SymPy 1.14.0 and PARI/GP 2.15.4. The complete self-test exited 0. It recorded **57 suites, 2,148,333 successful predicate checks and 294/294 distinct planted changes rejected**, with no survivors. The counts are for the final source and environment only. Intermediate invocations and the recovery experiment are excluded. The check count includes repeated applications of the same predicate to distinct finite inputs.

| Suites in registration order | Successful checks | Rejected / planted | What was tested |
|---|---:|---:|---|
| 1–7, `short_equations` to `cyclic_heights` | 90,087 | 34/34 | A4 invariants, changes, duplication, Bernoulli weights and integer exponents, rows, commutators, cyclic depths |
| 8–9, `conjugate_trace` and `diffuse_examples` | 5,437 | 10/10 | Trace combinatorics, B5 primes, poles and reduction |
| 10–13, `finite_theta` to `torsion_frame` | 13,482 | 16/16 | Lattice phases, Gaussian saving, four-square pullback and projective frame |
| 14–18, `simple_surface` to `genus_two_sign` | 31,236 | 24/24 | Genus-two polynomial, lengths and grids, Legendre tests and sign of (115) |
| 19–20, `kodaira_and_conductor` and `qm_branch_contact` | 94,897 | 9/9 | Original-model correction, split conductor terms and weighted contact arithmetic |
| 21–26, `quadratic_family` to `qm_rosati` | 36,225 | 27/27 | Integral quadratic family, cubic intersections, torsion blocks, exceptional signs, conormals, trace and density matrices |
| 27–34, `hermite_transport` to `witt_jets` | 252,267 | 33/33 | Transport identities, masks, cross ratios, CM indices, theta labels, finite valuations, Jacobians and Witt arithmetic |
| 35–38, `tate_lattices` to `intertwiner_descent` | 448,578 | 23/23 | Stable lattices, pole grouping, simultaneous Frobenius and descent tests |
| 39–41, `smith_saturation` to `principal_frobenius` | 150,982 | 14/14 | Saturation, inertia and principal-prime conditions for (211) |
| 42, `rational_evaluations` | 57,715 | 7/7 | Primitive evaluations and polynomial bounds around (221)–(225) |
| 43, `toric_duals` | 82,287 | 7/7 | Monodromy and dual maps |
| 44, `normalizer_orders` | 163,608 | 8/8 | Matrix order, trace pairing and cyclic-orbit tests |
| 45–46, `quartic_grid` and `quartic_point` | 52,468 | 13/13 | Grid energies and actual curve arithmetic for the local obstruction |
| 47–48, `local_spectrum` and `projective_orbits` | 16,862 | 13/13 | Bernoulli Gram and cube inequalities, powers of $X$, low-rank lines |
| 49–51, `inertia_grids` to `minimax_arithmetic` | 177,866 | 17/17 | Graph dimensions, eight directions, minimax estimates |
| 52, `qm_descent` | 16,787 | 9/9 | Quaternion descent, scalar signs and local symbols |
| 53–54, `decomposition_orders` and `toric_torsion` | 75,296 | 11/11 | Permuted phases, actual quotient poles, logarithmic exponents in (302) |
| 55–56, `hom_orbits` and `odd_costs` | 70,486 | 13/13 | Schur averaging, two-line precision, elimination, graded ranks and dual codes |
| 57, `quadratic_detectors` | 311,767 | 6/6 | Lost digits, scalar commutator and ordinary inertia alternatives |

The first suite uses 94 actual models, with 90 rescalings and 57 cases having both numerator and denominator in the scale. The simple surface suite includes the 48 powers check and the finite-field counts at 2. The Legendre calculation includes 2,160 local tests. In the cyclic torsion test there are 300 models, 1,276 multiplicative poles and 4,007 local quotient comparisons. Of the initial poles, 442 have the whole group in the torus, 677 have injective component projection and 157 are intermediate. The finite-group tests include the failure of the index-two average for the two-dimensional standard representation of $S_3$ on $A_3$. They check all 23,878 projective seeds for the indicated six-dimensional test over $\mathbb F_3,\mathbb F_5,\mathbb F_7$ and 75 code examples. In particular for $m=4,p=13$ the two minima squared and the intermediate price in (312) can all equal 13.

A planted fault must first pass the unchanged predicate on its positive control. A changed input must then fail that same predicate with its named rejection. An unrelated exception aborts the suite. Examples rejected include use of a globally minimal short model, reversing a differential scale, forgetting a residue factor, using a wrong strip width, identifying the half-trace with all point pairings, suppressing an intermediate connected quotient, omitting a quadratic subgroup, and claiming the full number of digits after exchanging two close lines. These finite tests do **not** verify the imported theorems, existence of all models, arbitrary rational points, the long conditional ATG argument, the new square argument of §1.101 or the asymptotic constructions.

**Resumption.** From `local-replay` on the designated worker, with the existing dependencies and preserved immutable version, use

```sh
export PYTHONPATH="$PWD/deps"
python3 -B versions/0370-detectors-* --selftest
python3 -B versions/0370-detectors-* --selftest --require-reuse
```

The first command fills missing receipts. The second fails closed on a missing or corrupt required dependency. The default root for these exact bytes is `checks-79e16c81a68221c9ab24d34c`. Suite results, the GP inputs and outputs, named mutation receipts, version and summary have independent labels and checksums. A finished JSON record is flushed before its final name is installed. An interruption within an unfinished suite can require rerunning that suite's unreleased predicates. The 18 GP and 294 mutation receipts can be reused within it. No claim of instruction-level checkpointing is made.

The aggregate SHA-256 of the canonical suite result dictionary is `a98becdf37a727dde341842e1c9b38f0e53e5bc779489f6e6c6fcaf80a2f47c5`. Independent enumeration of the final directory found 372 JSON records, including one subset summary and one full summary. The full read-only replay returned byte-identical output, SHA-256 `c6586f5a438f0ce2e0b6ec6e452469dab65b4778a5673be8d98524f3c24b310b`. No receipt name, digest or modification time changed. The integrity record is `0373-reference.json`. In `recovery-0374` an empty read-only run failed without creating the target. Four separate copies of a two-suite run each had one truncated record (GP, result, mutation or summary) and a partial write. All four failed closed in read-only mode, recovered in write mode with the original bytes still present, and then passed read-only replay. The hashes detect accidental drift. They are not signatures against an adversary able to replace the whole directory.

<a id="pending-gates"></a>

## 2. CONDITIONAL / PARTIAL / NUMERIC

**The universal statement remains open.** This bucket includes the inline Tier-2 sections identified at the beginning. The following table states the unresolved inputs and the smallest useful next audit in each route. A statement about what would follow from an input is distinct from verification of that input.

| Route | Outstanding assumption or missing assertion | First decisive check |
|---|---|---|
| `CONDITIONAL-PREPRINT` [implication \| unchecked \| class], §§1.19–1.24 | AC A.1(1–3) and the exact W/VJ paper lemmas of §1.19 in the modified field-dependent comparison, sufficient for (55) | Check the algebraic labels, lifts at degree-one completions, masks, higher Witt entries and copied positions in (61)–(86). The cited audits of AC and H.1 cover neither the modifications nor the polynomial loss in the field degree. |
| `CONDITIONAL-PREPRINT` [implication \| unchecked \| universal], §§1.25–1.34, 1.52 | (87) and (94) with one radical for the simultaneous contacts, followed by the geometric comparison for the entire record | Check one simultaneous bad prime in §1.26, the relative determinant in §1.28, the order of the degree choices in §§1.30–1.32 and the minimal-field comparison. The alternate route of §1.52 still uses (94) over varying number fields. |
| `CONDITIONAL-PREPRINT` [implication \| unchecked \| universal], §§1.39, 1.41, 1.43–1.51, 1.58–1.61 | Rational (94) or the explicitly stated weaker input. The rational derivation in §1.58 uses the internal VJ obstruction with its numerical threshold. | First check (87) for two rational coordinates with the **union** of supports. This would already test (182). Then audit the valuation selection, flag slope, bounded-section step and theta record. A qualitative cut on the rational surface gives the separate limiting implication at the end of §1.61. |
| `CONDITIONAL` [implication \| unchecked \| class], §1.18 and §§1.55–1.57, 1.71–1.72 | TV, EV0, UV, HA and RA are used only as named comparator statements in the respective deductions. The constants of TV, EV0, UV and HA are not presumed to have the required size. | Price (170) for the minimal marked fields, or establish (55) with the explicit coefficient. For (226) check the rational evaluation hypotheses at each parameter. Taking $\phi=1$ as a constant map would fail. The identity map works for rational parameters. |
| `PARTIAL` [theorem \| unchecked \| class], A1 | One still needs a linear generating-set estimate for arbitrary unbounded non-CM kernels outside the listed tests. (305) needs absolute irreducibility on the indicated subgroups or the valuations (313) for the missing signs. | On a reducible multiplicity space, check whether a bad prime for integral splitting can be charged directly to an intersection of conjugate fibres. The nonscalar test (315) covers some such squares. A geometric row of universally bounded cost is ruled out in §1.99. |
| `PARTIAL` [theorem \| unchecked \| class], A2–A3 | In the real square family (121), (167) and a genuinely small **field** discriminant can still occur as hypotheses of the unresolved case. There is no assertion that such a sequence exists. For general elliptic curves the rank-one ratio and the rank-zero torsion count are independent obligations. | Recover a positive fraction of (183) from a verified simultaneous radical bound, or give an adaptive good-place estimate surviving (241). On arbitrary elliptics the sublevel ranks 0–2 and regulator ranks 1–4 are not exhausted by §§1.81–1.95. |
| `PARTIAL` [theorem \| unchecked \| class], A6 | Compact QM need not have two large branch sums, an inert sign detector or the Hilbert obstruction. The regulator estimate (275) uses a marked source. | Test the small descent degrees of §1.90 at the actual point pairing, with the exceptional quaternion algebras of §1.91. A bounded coarse degree gives (219) for torsion alone. |
| `NUMERIC` [theorem \| unchecked \| finite_test] | Finite checks and partial factorizations do not extend to an infinite family. | The three examples in §1.54 need only the verified lower bounds. The large composite residual factors in the $p=5$ case would have to be resolved for an exact field discriminant. |

No part of the general Height or BMY targets is counted here as a universal closure. In particular (114) alone loses the leading coefficient. The genus-two implication after (115) is limited to the specified BMY inequality, with the dimension or intercept adjustment stated there.

## 3. HUNCHES & UNEXPLORED BRIDGES

* **HUNCH [conjecture | unchecked | class].** In the low-rank diffuse regime try both the one-sided inequalities for $f([a]Q)-f(Q)$ and the positive matrix for $f$. At finite places a formal intersection persists under multiplication. At infinity the product formula for the local theta factors lets one separate the singularity of $Q$ from the singularities of its multiples. The hope is a joint inequality whose diagonal loses no term of order $X$. The Fourier coefficients of the difference have both signs, so the argument of (271) cannot just be applied to this difference. A first test is to impose these inequalities simultaneously at two coprime dilations on an actual rank-one progression.
* **HALF-PROOF [implication | unchecked | class].** In the reducible elliptic plus CM case, split residual characters give two projections on the elliptic order and commutators give off-diagonal maps acting by zero on the CM part. This controls the two diagonal pairings of the projected lattices. The cross pairing after shared gluing may still have a larger denominator. When the residue algebra is a nonsplit field, even that separation is available only after scalar extension. The outstanding estimate concerns the **whole** mixed determinant, including the two cross terms. The proof of (305) instead uses irreducibility of the finite action and does not settle this case.

<a id="negative-register"></a>

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**Proposed rows for the active errata ledger.** The tracked ledger is deliberately unchanged under the no-tracked-edits instruction. Some qualifications were also reported independently in later audits. Merge by the affected formula. `REFUTED` refers to the particular assertion in that row. `BARRIER` limits a method. None is a counterexample to the archived conjecture.

| Source or mechanism | Affected claim | Verdict | Replacement, witness and scope | Evidence here |
|---|---|---|---|---|
| A4 models | A short model is minimal everywhere, or needs a global minimal change | REFUTED | Local scales can be nonunits. Use $u^{12}$ on the discriminant, $u^{-1}$ on the differential, and relative coefficient and polynomial charges. A4's actual conclusion survives. | §1.2, `short_equations` |
| A1, a uniform row bound | A height-minimizing elliptic target or a connected quotient cancels both degree factors | REFUTED | Cyclic glue on distinct classes costs at most 1 after changing target. Full graph glue can cost $\ell$. The internal cyclic pair in §1.4 and (312) retain an unbounded cost even after varying the target. Fields vary. | §§1.4, 1.99 |
| A1, averaging | Absolute irreducibility persists on index-two subgroups | REFUTED | The standard plane for $S_3$ splits over $\overline{\mathbb Q}$ on $A_3$. Keep the subgroup test in (305) or the sign trace in (313). | §§1.96, 1.100 |
| Seat 5, Theorem 1.1 | Identify the subscript of $I_m^*$ with $-v(j)$ at 2 | REFUTED | $j=448$ has $I_3^*$ and $v_2(j)=6$. Apply $[12]$ before level extension and retain the original minimal discriminant. | (37)–(38) |
| Seat 5, Theorem 1.2 and Corollary 1.3 | A factor three in the fourth-power-free contribution, and a Szpiro deduction ignoring $J$ or twists | QUALIFIED | $k\equiv3\bmod4$ gives minimal exponent 3. Require $\log C_4\ge(1+H)/U$ for that exact test. Split the archimedean case and use the actual model field. The numerical implication (40) survives. | §1.13 |
| Seat 5, Theorem 1.4 | $H/(24p^2)$ for *every* raw weighted Bernoulli average | REFUTED | $l=p$ attains $H/(12p^2)$. The stronger denominator belongs to the specified pair argument only. | §1.13 |
| Seat 5, Theorems 2.2–2.3 | Bounded relative degree controls all ramification costs and generic bases test every prime | BARRIER | Preserve the torsion-subgroup and individual-index hypotheses of 2.2. Use (41), support and intrinsic descent for the 2.3 statement. | §1.14 |
| Seat 8 `713ca43`, genus two | Divide by $2^8\pi^{20}$ inside the local norm log | REFUTED | Multiplication in (115) gives a positive log on the displayed period matrix. Use $J^2$ for the same BMY(2) intercept or enlarge the intercept for dimension two alone. | §1.34 |
| Paid 1, theta | $1/4$ is the sharp bigness threshold | REFUTED | On the resolved theta surface the ramification divisor gives $1/2$. The ambient full power still has zero top self-intersection for the rigidified height line. | (116)–(118) |
| Paid 1, trace | $2m$ in the denominator follows from the given norm comparison | QUALIFIED | The calculation yields $4m$, with (120) giving $7/192$ at $m=2$. This does not disprove a stronger bound by another method. | (119)–(120) |
| Paid 1 and LS-T5 | The two $p=3$ examples satisfy the indicated prime windows | REFUTED | $240197\notin(2048,4096)$. Their discriminant tests survive. Use the in-window $p=5$ construction in (121). A polynomial discriminant is not a field discriminant. | §§1.36, 1.54 |
| Paid 3, Rosati | $\mathcal R(P)=36h(P)^4$ at every point | REFUTED | $2+j$ preserves the orbit regulator and can change the height. In the displayed order basis the half-trace minors are $1,2,9/4,9/4$. Retain the density determinant in (124), or $9m(P)^4\le\mathcal R(P)\le36m(P)^4$. | §§1.37, 1.42 |
| DS-C | $\max(0,-\log\lvert z\rvert)$ computes the intersection on the whole affine curve | REFUTED | $(3,5)$ on $y^2=x^3-x+1$ at 3 has $z=-3/5$ away from zero. Restrict the parameter to the formal kernel. Subtract the torsion blocks as in (162). | §1.53 |
| Compact QM power argument | Ambient non-bigness always blocks TV on powers, or computability automatically gives the printed magnitude | QUALIFIED | The empty-boundary argument can choose the power before the cut and the multiples afterwards. It proves a free coefficient. The magnitude of the cut and of the excluded fibres still needs a bound. | §§1.55–1.57 |
| Arithmetic tensor geometry | The rational coefficient or a fixed-rank spectral inequality alone gives polynomial dependence on the field degree | BARRIER | The direct coordinate expansion in §1.19 costs exponentially many helpers. The modified transport is on the conditional shelf. Matrix rescaling does not extract arithmetic contact from the exterior-height gap. | §§1.19–1.24 |
| Diffuse split poles, local proof class | The bad and infinite places plus a prescribed finite set of good primes suffice by a nonnegative combination on multiples | REFUTED | The supremum divided by multiplier squared tends to zero in (241) although the global height grows. The fixed-curve and orbit-preserving versions have different quantifiers. Adaptive point-dependent intersections remain available. | §§1.78–1.80 |

## 5. DO-NOT-REDO & KILL CRITERIA

* IF a proposed mixed proof uses the discriminant of an arbitrary preliminary field as a point charge, THEN require a generating set before making the charge, or use the relative construction in §§1.3 and 1.7.
* IF a bound only holds after the split level extension, THEN do not import the original nonsplit component mass there. IF a place is reused on different axes, THEN verify (42), the integral monodromy or the simultaneous gcd test on each actual lattice.
* IF a row argument promises a constant for every geometric polarization, THEN test (312) including degree $p$. IF it uses (305) after killing the Hom action, THEN restore the action over the smaller field first.
* IF an integral proof divides by the order of a group or by the residue characteristic, THEN account for the resulting valuation in (305), (306) or (314). IF it detects a quadratic sign only away from the selected prime, THEN also check the residue-prime character.
* IF local weights use only places prescribed before the point and are divided by the sum of squared multipliers, THEN test (241). IF a previously uncontrolled prime is chosen from a point denominator, THEN that negative test does not apply automatically.
* IF a QM lower bound factors through the trace pairing alone, THEN apply $2+j$ to the input. IF it is based on bigness, THEN name the subvariety and check the top intersection on it.
* IF a proposed universal implication leaves $C_g$ unpriced, THEN compare it first with (170)–(171). IF the coefficient comes from an internal paper lemma, THEN keep the application on the Tier-2 shelf. IF the count uses a large ambient rank, THEN also test a sublevel spanning rank zero or one, including $T=0$.

**Gate C: 0/6 added. Gate D: 0/6 added.** No tracked errata, ledger or archive file was edited. For the report's own SHA-256 in the record below replace only its final `report` digest with 64 ASCII zeros before hashing the entire UTF-8 file, including the final newline. The verifier and card hashes are literal. The handback supplies the literal file hash as well.


```yaml
completion_record:
  proved: "[theorem | unchecked | class] For every number field and every prescribed embedding, all three Row 25 clauses for the classes in (43), including arbitrary geometric kernels on the original B5 types, and the Hom representations in (307), (313) and (315), as well as the rational types in section 1.102 with arbitrary CM part. For every elliptic curve the regulator clause holds for all lists of rank at least five, and the subgroup count for sublevel span rank at least three. [theorem | unchecked | finite_test] 57 suites, 2148333 checks, 294 of 294 mutations rejected."
  open_assumptions: "No universal Row 25 closure. Missing a priced (170) or a direct argument on the remaining simple types. The AC, W and VJ extensions are Tier 2. The comparator use in (226) is conditional on the explicit RA input. The general single elliptic point still lacks a uniform linear estimate."
  hunches: "Try signed dilation differences together with the positive Bernoulli matrix. Bound the whole mixed determinant in the split and nonsplit Cartan cases left by reducible multiplicity."
  refuted: "Uniform geometric row cost even after changing targets, an absolute gap from the local sets in (241), the raw factor 24, the pointwise bare tracial regulator, and the sharp theta threshold 1/4. The corrected statements and other qualifications are in section 4."
  do_not_redo: "If the action is erased before using (305), return to the smaller field. If a local test fixes its good primes before the point, check (241). Do not convert a computable constant into the printed Ackermann bound without a size proof."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — the good-reduction graph and the finite Hom action separately handle arbitrary kernels, and a quartic construction rules out a broad fixed-place approach."
  audit_needed: "Independent checks of (15)–(20), (42)–(48), (57), (172), (211), (229), (241), (270)–(272), (288)–(293) and (300)–(320). The preprint extensions require a separate audit."
  next_attack: "Prove the numerical bound (170) on minimal marked fields, first testing the single-type case with good reduction everywhere and no large branch contact."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_programm_a_persistent_noncm_mixed_lang_silverman.md e6f712a6427b9dae41d94c54c3aebf01b940420f3edd26b530452318f9c8b5fb"
    verifier: "attacks/checks/astra63_w20_programm_a_persistent_noncm_mixed_ls_check.py b47c2e90364c76d9744f687a9dd2bd41eb5e9275d723682056d4ebd44a7f23b3"
    inbox: "wiki/inbox/20261213-125953_astra63-w20_programm-a-persistent-noncm-ls_03bb.md ae2aee32b9019ff94f1cefe074df14e869d1b027ee75381affb782bcbca5b0c2"
```
