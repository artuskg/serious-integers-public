# Gate-B Lean 4.34.1 audit 26 · Module 82 and the dyadic exponent 7/8

**PASS** for the unchanged Lean module at `d4cb0bfb68f870bf98cc0af926389e88c6953326`. All 63 stored declarations passed kernel replay and dependency inspection. **PASS [derived]** for the sharp threshold $v_2(c)\ge 7m/8$ on $y^2=x^3-x$. The six-function upper bound covers arbitrary valuation rings over 2. A single discrete valuation forces the matching lower bound for every rational test function. **QUALIFY** the pointwise minimum used to state the paper theorem, the conditional Pair 3 reduction, and the two abc consumers. [Module](../lean_direct/Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc.lean#L13-L25) · [Paper](../wave-11/fable_w11_smoothcurve_disc_to_forms_and_g0_abc.md#L198-L240) · [Independent checker](../checks/astra_audit_fable_m82_smoothcurve_check.py)

| Claim | Verdict | Deciding result |
|---|---|---|
| `LogFormsAreDivisorial` | PASS [lean-direct] | The exact archive conjunct has a closed proof. A nonzero positive-degree example exercises its unit condition. |
| `regularOff j` | PASS [lean-direct] | It is an image subalgebra, and every element has order at most zero, for every field-algebra embedding of the stated type. |
| Pair 3 | PASS [lean-direct] for the implication with R · QUALIFY unconditional closure | The kernel supplies the constant and the passage to curves. R supplies the local-to-global forms estimate for every extension. |
| Three-point lattice and abc | PASS [lean-direct] for the typed consumers · QUALIFY scope | The lattice theorem proves sufficiency. The disc and line consumers each require a family of three-point pairs with the specified reduction data. |
| Wild slope and stable T2 | PASS [derived, computed] | Base $7/8$ and stable $1/2$ on $x^3-x$. Stable $3/4$ on $x^3-2x$. The base predictions $3/4$ and $1$ for the first curve are REFUTED. |
| A minimum for every valuation | REFUTED | A rank-one valuation coming from a transcendental dyadic point admits logarithmic-derivative rates tending to $-\infty$. |
| All-$m$ cusp scaling | PASS [derived, computed] | The optimized forms height on $(1,N-1,N)$ loses $\tfrac12\log\log N+O(1)$. The disc height is exactly $\log N$. |

## Custody and kernel receipts

The 346,624-byte original TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. The regular Lean member names, pinned tree, and checkout inventory agree exactly. All **41/41** member payloads were byte-compared to both copies. The audit compiled private scratch copies of the verified bytes and reused the official compiled Mathlib dependency cache. The worktree had concurrent changes. The commit above defines the audit.

| Input or product | Bytes | SHA-256 |
|---|---:|---|
| Candidate Lean source | 30,697 | `cc734664a3c71cc9d023fadbc5eec3b528a1229358364d47a97690116175cc70` |
| Fable checker | 27,441 | `bf7ef07430dabae20264a884121cd2b8fe6ad44c03bed09e73e348f4377c3c11` |
| Fable report | 35,754 | `0c9a7ff7db78706e82fdec8e75b65faf81980e88ec45b0321b615358d7e5598b` |
| `SharpMordellConjecture.lean` | 38,340 | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` |
| `BombieriLangHeights.lean` | 19,290 | `4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d` |
| `AbcInequalityRationals.lean` | 926 | `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` |
| `AbcInequalityFields.lean` | 2,266 | `6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9` |
| Independently rebuilt candidate `.olean` | 1,562,096 | `d6687904194644b459209058a2a143bb1cfa91dd42601cee6a484feac266275e` |
| Independent Python verifier | 18,031 | `83ecdee41bed3289720fac2a1ec8b9bdeef3a149c3021deae83822359c069091` |

Lean reported `4.34.1`, commit `5045d0056413266e57c625dcd7c365b10e377c52`. Mathlib HEAD and the dependency manifest agree on `d13f23b723b8a846827a245b89c10fc7d3f11612`, the toolchain-bump commit for v4.34.1. The audit import path contained the eight official cached packages and the fresh audit objects, with the pinned compiler’s standard library. The candidate source sets a finite `maxHeartbeats 400000` limit. The independent census and print consumer used 8,000,000. [Candidate options and imports](../lean_direct/Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc.lean#L1-L30)

| Operation | Wall seconds | Result |
|---|---:|---|
| Fresh archive builds, SharpMordell / BombieriLang / AbcRationals / AbcFields | 14.478 / 11.298 / 9.631 / 9.785 | Each exit 0. Each emitted the expected archive placeholder warning. |
| Unchanged candidate compilation | 10.271 | Exit 0, zero errors and warnings |
| `leanchecker -v Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc` | 7.296 | Exit 0. Object digest matches Fable’s. |
| `Lean.collectAxioms` plus raw transitive term walk | 15.708 | 63/63 roots, 75,816 distinct constants |
| Fresh `#print axioms` consumer | 27.838 | All 63 name-to-axiom sets agree with the census |
| Fresh literal-type consumer | 29.564 | Exit 0, including the nonzero-height and vacuity controls |
| Fourth archive placeholder, separate consumer | 6.847 | Both collectors detected `sorryAx` |
| Deliberate contamination, missing-premise tests, next-target type elaboration | 12.669 | All controls detected |
| Generic Laurent product rule scratch proof, compile / kernel replay | 30.058 / 6.715 | Both exit 0, only standard axioms |
| Polynomial-algebra vacuity scratch proof, compile / kernel replay | 7.426 / 6.914 | Both exit 0, only standard axioms |

The owner-indexed constant table contained **61 theorems and 2 definitions**. The source declares 15 public and 11 private theorems. The remaining 35 stored theorems are generated. Enumeration by module owner includes generated names outside the candidate namespace. For every root we collected axioms and separately walked constants in its type and body, including opaque bodies and inductive/recursor links. The union of raw axioms was exactly `propext`, `Classical.choice` and `Quot.sound`. There were **0 `sorryAx`, 0 custom axioms and 0 archive `.statement` dependencies**. A scratch theorem deliberately using `BombieriLangHeights.statement` through a private intermediary reached both the placeholder and `sorryAx`. *Declaration-walk API and procedure* *(private archive)*

**Import-count correction.** The candidate imports three archive modules, each of which imports only Mathlib. All three placeholders tested positive, and the candidate environment had no module index for `AbcInequalityFields`. That fourth file is in Fable’s custody list. We rebuilt it and tested its placeholder in its own environment. The counts are **3/3 imported and 4/4 named controls**. [Candidate header](../lean_direct/Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc.lean#L1-L4) · [Fourth placeholder](../../statements_only/statements_only/AbcInequalityFields.lean#L82-L89)

## Literal archive types and vacuity

1. **Log forms.** Fresh ascriptions accepted both `BombieriLangHeights.LogFormsAreDivisorial` and its unfolding $\forall P,m,k,f,\ P.\mathrm{IsLogForm}\ m\ k\ f\to\mathrm{IsDivisorialForm}\ P\ m\ k\ f$. The chart maps into the valuation ring, whose maximal ideal pulls back to a chart prime. A coefficient regular there has valuation at most one. A largest Jacobian among the finitely many frame factors bounds each product. The all-zero-Jacobian and empty-product cases use a separately constructed nonzero unit frame; this covers $m=0$ and the zero form. Of `IsDivisorial` the proof uses containment of the constants. The archive requires the frame entries to be units only when some boundary generator has valuation one. The first conjunct of `WithForms` is still a separate height assertion. [Archive](../../statements_only/statements_only/BombieriLangHeights.lean#L412-L416) · [Divisorial condition](../../statements_only/statements_only/BombieriLangHeights.lean#L154-L159) · [Proof](../lean_direct/Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc.lean#L147-L220)

   A scratch Lean instance gives $P.\mathrm{IsLogForm}\ 0\ 0\ 1$ for every $P$. A positive-degree witness works on $K=\mathbb Q(t)$ with coordinates $(1,t)$, derivation basis $d/dt$, homogeneous boundary $T_0T_1$, $m=1,\ k=0,\ f=1/t$. On both charts take coefficient $1$ and frame $u=t$. Multiplying $t,t^{-1}$ by the chart boundary $t$ or $t^{-1}$ clears the denominators. At the $(t-1)$-valuation the boundary and frame are units, and the logarithmic Jacobian is $1/t\ne0$. At this same centre the pole $f=(t-1)^{-1}$ fails the divisorial conclusion. Every required unit is a quotient of polynomials nonvanishing at 1, so its logarithmic derivative is regular there. Dividing the pole by any such nonzero Jacobian still gives a pole. Both the implication and its log-form premise thus have nontrivial content. [Pair and log-form definitions](../../statements_only/statements_only/BombieriLangHeights.lean#L68-L105) · [Chart controls](../checks/astra_audit_fable_m82_smoothcurve_check.py#L296-L321)

2. **`regularOff j`.** The consumer accepted the subalgebra image, its elementwise membership biconditional with the original quantified valuation rings, and $\forall f\in\mathrm{regularOff}(j),\,\operatorname{ord}f\le0$. It rejected the order-one monomial by proving $X\notin\mathrm{regularOff}(j)$. This establishes the order clause of `IsPointedCurve`. The archive also requires smoothness and the gap count. [Definition](../../statements_only/statements_only/SharpMordellConjecture.lean#L44-L50) · [Image and order](../lean_direct/Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc.lean#L269-L312)

3. **Pair 3.** With $c_*=\log(256/\pi)/2$, the fresh consumer supplied the actual proof `half_log_const_le_four` and assumed precisely R at $c_*$. It obtained, for $g>0$ and arbitrary real $\varepsilon,B$,
   $$
   \mathrm{DiscHeightAt}\ g\ r\ \varepsilon\ B\ \longrightarrow\
   \mathrm{HeightWith}\ g\ r\ (1+\varepsilon)\ (1+\varepsilon)\ (B+4r).
   $$
   In R, the ambient algebra need only satisfy the order inequality, $h$ is an arbitrary real number, and `HeightLe` chooses an auxiliary number field. The conclusion tests **every** number field $E/F$ and every positive $m$, with bound $m[E:F](h+c_*[F:\mathbb Q])$. The numerical constant is $c_*=2.2002237793\ldots<4$. The proof substitutes `regularOff j`, applies the disc hypothesis on the same curve and set of primes, and uses $[F:\mathbb Q]\le r$. The exact Ackermann specialization is present. The archive adds $g\le s$ for this pair. Removing R from a consumer failed. [Archive `HeightLe`](../../statements_only/statements_only/SharpMordellConjecture.lean#L47-L60) · [Forms quantifiers](../../statements_only/statements_only/SharpMordellConjecture.lean#L88-L108) · [Reduction](../lean_direct/Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc.lean#L338-L380) · [Archive pair](../../statements_only/statements_only/SharpMordellConjecture.lean#L667-L671)

   Two cases exhibit vacuity. Lean accepted `HeightWith g 0 a b B` for arbitrary parameters because a number field has positive degree. Even for positive rank, take $A=F[X^{-1}]$. Every derivative of an element of $A$ is supported in strictly negative degrees. For $m>0$, every element of the archive span of products shares this property. Its zero-th coefficient vanishes. A separate kernel-replayed proof constructs $A$ as the subalgebra of series supported in degrees $\le0$ and proves `FormsLe m A h` for every $h$. Over $\mathbb Q$, the disc premise can even hold for every $g>0,h$. Choose the monomial windows $X^{-k}$, scale the archimedean parameter by a sufficiently large positive integer, and use scale one at each finite place. The windows lie in the span after each such rescaling. R deliberately includes examples of this kind. For comparison, the pinned elliptic example has a genuine disc witness and a finite sharp forms threshold, so universal vacuity would contradict its exact endpoint. [Form tests](../../statements_only/statements_only/SharpMordellConjecture.lean#L88-L105) · [Elliptic disc](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L1968-L1987) · [Elliptic forms endpoint](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L5066-L5096)

4. **Lattice.** For fields $k\subset K$, an absolute value $v$, $t\ne0,1$, $\deg P\le m$, and $v(P_i)\le1$, the exact type is `IsLogarithmic ((Polynomial.aeval t P / (t * (1 - t)) ^ m) • power k m (D k K t)) v`. The witnesses $t/(1-t)$ and $1-t$ supply coefficients $P(t)$ and $(-1)^mP(t)t^{-m}$ on the two valuation charts. This is sufficiency. Constant $t$ can have $dt=0$. At an archimedean absolute value on $\mathbb Q$, the usual closed unit ball cannot be the contraction of a valuation ring since $1+1=2$. The arithmetic use here is at finite places. [Archive lattice](../../statements_only/statements_only/SharpMordellConjecture.lean#L407-L414) · [Kernel theorem](../lean_direct/Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc.lean#L436-L464)

5. **Difference height and abc.** The consumer accepted `diffHeight ![0,a,c] = Real.log c` for integral $0<a<c$, `IsCoprime a c`, and instantiated $a=1,c=3$. The two arrows deliver `NaturalInequalityAt (1/(s+1)) (Real.exp (G s))` for `DiscMordell G` and $s\ge3$, and `NaturalInequalityAt ε (Real.exp B)` for `LineHeightWith 3 r (1+ε) (1+ε) B`, $r\ge1,\varepsilon\ge0$. For every positive coprime triple the first requires a genus-zero degree-three `Pair ℚ` with the explicit cubic and the conductor bound. The second requires the cubic, good reduction outside a finite $S$ and the log-norm sum bound. Both omitted-model controls failed as expected. A realization by the rational four-pointed projective line remains a scheme-side input. The full archive abc statement also prescribes its own tower constant. Over the rational four-pointed line, distinct reductions fail exactly at primes dividing the product of the three differences, which gives the expected radical. The kernel consumers use the stated upper bounds on that reduction data. [Difference height](../lean_direct/Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc.lean#L471-L502) · [Conditional consumers](../lean_direct/Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc.lean#L528-L570) · [Literal abc exponent](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L18) · [Tower](../../statements_only/statements_only/AbcInequalityRationals.lean#L38-L47)

## Dyadic proof independent of the sampled search

Put $\partial u=du/\omega,\ \omega=dx/(2y)$, and $r(u)=\partial u/u$. Write
$$
 X=x-1,\quad t=y/X-1,\quad p=t/X-1=\varpi,\quad
 T=X^2-2,\quad Z=T/4,\quad z=Z-1=(X^2-6)/4,\quad U=1+2Z.
$$
In particular $p$ and $z$ are the two coordinates specified in the question. In the following computations a rational cutoff $a/b$ denotes $b\,w(\cdot)$ compared with $a\,w(2)$. This convention also makes sense in a non-Archimedean ordered value group of higher rank. [Identities](../checks/astra_audit_fable_m82_smoothcurve_check.py#L78-L112)

**Upper bound.** Direct differentiation in $\mathbb Q(x)[y]/(y^2-x^3+x)$ gives the six numerators
$$
 \partial y=3x^2-1,\quad \partial(x^2+1)=4xy,\quad
 \partial t=T/X,\quad \partial p=2(z-X+Up)/U,\quad
 \partial T=4Xy,\quad \partial z=Xy .
$$
The checker establishes each identity after division by its witness. In the table the rate is $w(r(u))$, with $w(2)$ written as one. [Exact interval certificates](../checks/astra_audit_fable_m82_smoothcurve_check.py#L115-L183)

| Disjoint or overlapping cases covering all rings | Witness and rate |
|---|---|
| $a=w(x)<0$ or $a>0$ | $y$ has rate $a/2$ or $-a/2$, respectively. |
| $w(x)=0,\ L=w(x-1)+w(x+1)\ne1$ | $w(y)=L/2$. Since $3x^2-1=3(x^2-1)+2$, $y$ has rate $\min(L,1)-L/2\le1/2$. |
| $L=1,\ e=w(x^2+1)<5/2,\ e\ne3/2$ | Both $w(x\pm1)=1/2$. The equation $t^2+2t=(x^2+1)/X$ gives $w(t)=e/2-1/4$. Here $w(T)=\min(e,3/2)$. The rate of $t$ is $e/2-1/4$ below $3/2$, and $5/4-e/2$ above it. |
| $L=1,\ e\ge5/2$ | $x^2+1$ has rate $5/2-e\le0$. |
| $e=3/2,\ 3/2\le q=w(T)<2$ | $p$ has rate $q/2-1/4<3/4$. Also $t$ has rate $q-1\le7/8$ through $q=15/8$. |
| $e=3/2,\ 2<q<5/2$, or $q\ge5/2$ | $p$ has rate $7/4-q/2$ in the first interval. $T$ has rate $3-q$ in the second. |
| $e=3/2,\ q=2,\ \tau=w(z)\ge0$ | $w(p)=1/4$. For $\tau<1/4$, the two available rates from $p,z$ are $3/4+\tau,1-\tau$. Their minimum peaks at $\tau=1/8$. For $\tau\ge1/4$, $z$ alone gives $1-\tau\le3/4$. |

For the $p$ rows, its quadratic has term valuations $1+2w(p),\,3/2+w(p),\,q-1/2$. When $q<5/2$, the middle point lies strictly above the lower edge, so $w(p)=q/2-3/4$. For $q\ne2$, $X^2\partial p=T-4-4X+2X^2p$ has a unique least term of value $\min(q,2)$ in these intervals. At $q=2$ use the $U$-denominator formula directly. The resulting inequalities use integer scaling, addition and order alone. The checker takes unions of exact rational half-lines including their endpoints, with a failing $3/4$ control. The paper’s unqualified formula for $w(t)$ after the table needs $e<5/2$. For example $e=3$ is realized by $x=i+4v$ for $i^2=-1$ and a Gauss unit $v$, extending the valuation to the quadratic curve field. The quadratic for $t$ then has the two Newton root values $1,3/2$, whereas the extrapolated formula gives $5/4$. The $x^2+1$ row covers this case. [Paper table](../wave-11/fable_w11_smoothcurve_disc_to_forms_and_g0_abc.md#L216-L232)

**Lower bound for all rational functions.** Set $s=p/z^2,\ N=Z+Up,\ D=U(p^2+2p)+2Z$. The field identities give $XN=-UD$ and $F=2N^2-UD^2=0$. Substituting $p=sz^2,\ Z=1+z$ yields
$$
 F=2H-s^4z^8,\qquad H(s,0)=-5 .
$$
The checker factors $F$ over $\mathbb Q$ and verifies its reduction modulo 2. This chart has function field $K$, since $X=-UD/N,\ y=X(1+X(1+p))$ give the inverse rational coordinates. The primitive relation is irreducible. Localize $\mathbb Z_{(2)}[s,z]/(F)$ at $(2,z)$. Its residue field is $\mathbb F_2(s)$, $H,s$ are units, and $2=s^4z^8/H$. This is a one-dimensional Noetherian local domain with principal maximal ideal $(z)$, hence a DVR. Its integral valuation $\nu$ has $\nu(2)=8,\nu(p)=2,\nu(z)=1$. Transcendental residue of $s$ gives the monomial valuation in $(p,z)$ with normalized weights $(1/4,1/8)$. Indeed equal-weight monomials leave distinct powers of $s$ in their leading residues. [Blow-up certificate](../checks/astra_audit_fable_m82_smoothcurve_check.py#L186-L231)

In integral units $\nu(X)=\nu(y)=4,\ \nu(\partial z)=8,\ \nu(\partial p)=9$. The summands of $\partial s=z^{-2}\partial p-2pz^{-3}\partial z$ have orders 7 and 15. Both $\partial s$ and $\partial z/z$ have order 7. Differentiating polynomials in $s,z$ over $\mathbb Z_{(2)}$, then unit denominators, gives $\partial W\subset z^7W$. Every $u\in K^\times$ is $z^n v$ for a unit $v$, so $r(u)=n\,r(z)+\partial v/v\in z^7W$. Equality holds for $u=z$, also for $u=p$. In the order $y,x^2+1,t,p,T,z$, the six integral rates are $(8,8,8,7,8,7)$. This lower bound covers all rational functions, including ones with cancelling leading monomials.

**Correct statement of the extremum.** For every valuation ring over $\mathbb Z_{(2)}$, one of the six functions satisfies $8w(r(u))\le7w(2)$. The displayed DVR forces the converse inequality for every $u$ and attains equality. For a nonzero scalar $c$ and $m>0$, $c\,\omega^m$ passes exactly when $8v_2(c)\ge7m$. In particular the least integral exponent of 2 is $\lceil7m/8\rceil$. For the corresponding elliptic Laurent germ, the function field is generated by the affine coordinates. Restrict an ambient valuation to that field for sufficiency and extend the DVR to the ambient Laurent field for necessity. The common Laurent coefficient of $\omega^m$ cancels on both sides of the archive comparison. This is a mathematical proof of the threshold. The pinned module contains no elliptic threshold declaration. [Archive predicate](../../statements_only/statements_only/SharpMordellConjecture.lean#L88-L94)

**REFUTED** as a universal assertion, $\delta_W=\min_{u\in K^\times} w(r(u))$ need not exist. Choose $U_0\in1+8\mathbb Z_2$ transcendental over $\mathbb Q$, and $x_0=U_0/4$. Then $64(x_0^3-x_0)=U_0(U_0^2-16)\equiv1\bmod8$, a dyadic square. Evaluation at $x_0,y_0$ gives an embedding $K\hookrightarrow\mathbb Q_2$. For rational $a_n\to x_0$, $w(r(x-a_n))=w(2y_0)-v_2(x_0-a_n)\to-\infty$. For real-valued rank-one valuations one can use the extended infimum and take its supremum over $W$. The integral inequality in the preceding paragraph covers all ranks without this repair to the notation. [Paper definition](../wave-11/fable_w11_smoothcurve_disc_to_forms_and_g0_abc.md#L200-L206) · [Square-class control](../checks/astra_audit_fable_m82_smoothcurve_check.py#L309-L321)

## Stable T2 and the three-point scaling

**T2.** On $y^2=x^3-x$, take $r^2=1+d,\ 3d^2=4,\ t^2=rd$. The flex identity $12r(r^3-r)-(3r^2-1)^2=3(r^2-1)^2-4$ gives tangent slope $\ell=(3r^2-1)/(2t)$ with $\ell^2=3r$. Thus $v(r)=v(\ell)=0,\ v(t)=1/2$. With $v(u)=1/2$, the substitution $x=u^2x'+r,\ y=u^3y'+u^2\ell x'+t$ has $v(a_1')=1/2,\ v(a_3')=0,\ v(\Delta')=6-12v(u)=0$. For $y^2=x^3-2x$, a quartic scaling $k^4=2$ identifies it with the first curve and adds $1/4$ to the good-model scaling, giving $3/4$. The good invariant differential is $u\omega$ in the first case and $ku\omega$ in the second. [Independent flex and twist verification](../checks/astra_audit_fable_m82_smoothcurve_check.py#L234-L264)

On a smooth proper good model every valuation has a centre. A local function $a$ with $da$ generating the relative differential line writes a regular differential as an integral multiple of $a\,d\log a$. Conversely at the generic point of the reduced special fibre a base uniformizer generates the maximal ideal, and the logarithmic derivative of every rational function is regular there by writing it as a uniformizer power times a unit. This gives the exact good-field lattice. In uniformizer units the scalar threshold is $m e_w/2$ or $3m e_w/4$, where $e_w=\operatorname{ord}_w(2)$. Integral powers of 2 require rounding. Both original discriminants have order below 12. The singular-centre translations give $a_6=0,\ v(b_8)=2$ in Tate’s type III branch. Ogg’s formula gives $f_2=5,8$, respectively, with Swan $3,6$. On the first curve the excess over stable is $3/8$, on the second it is $1/2$ using the established base $5/4$. This refutes the stated Swan/12 and constant-excess laws. The proposed $(f_2+2)/8$ fits twice. Different Swan inputs cannot rule out every function of Swan; for instance $(\mathrm{sw}_2+6)/24$ interpolates these two excesses. [Base $5/4$ endpoint](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L5066-L5074) · [Claims under review](../wave-11/fable_w11_smoothcurve_disc_to_forms_and_g0_abc.md#L246-L255)

**Scaling on $(1,N-1,N)$.** On the rational four-pointed line, the $m=3$ archimedean numerator is unique up to scalar. The beta mass is $\mathcal A_3=\pi\Gamma(1/3)^3/\Gamma(2/3)^3=24.32588479218808\ldots$. Dividing the height by 3 gives $\log(N(N-1))/3-\tfrac12\log\mathcal A_3$, hence leading slope $2/3$. The kernel lemma controls the elementary equal-weight logarithms. With all $m$, choose $m=\lceil2\log N\rceil$ for large $N$ and weights $(1/m,1/m,1-2/m)$; all three multiplicities are integers. From $\Gamma(x)\sim1/x$ at zero the beta mass is $2\pi m(1+o(1))$. The monomial lower bound on the normalized height is $\log N-\tfrac12\log\log N-O(1)$. This integer choice repairs the paper’s use of the generally unrealizable real weight $1/(2\log c)$. [Kernel inequalities](../lean_direct/Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc.lean#L572-L591) · [Scaling checks](../checks/astra_audit_fable_m82_smoothcurve_check.py#L267-L293)

A matching upper bound uniformly in $m$ matters here. At $\lambda=1/N$ write the archimedean form $h(t)(dt)^m$ and $F(t)=t^m h(t)$. Unit mass makes $F$ holomorphic on the chosen disc after extension across zero. A pole of order at least $m$ in $h$ gives a divergent integral there. On $2/N\le r\le1/2$, the Poisson bound for the subharmonic function $|F|^{2/m}$ gives $|F(1/N)|^{2/m}\le3\,\mathrm{mean}_{|t|=r}|F|^{2/m}$. Integrating $dr/r$ through the annulus bounds this value by $3/[2\pi\log(N/4)]$. At the finite places the lattice contributes $\log((N-1)/N)$ per unit degree. The ordinary Gauss valuation bounds numerator coefficients, and Gauss valuations zooming into $0,1,\infty$ bound pole orders by $m$. The finite supremum is attained locally by numerator $1$ or $t^m$. Changing the rational evaluation parameter cancels by the product formula. Thus
$$
 H_m/m\le\log(N-1)-\tfrac12\log\log(N/4)+\tfrac12\log(3/(2\pi)).
$$
Combining sides gives $\sup_{m\ge3}H_m/m=\log N-\tfrac12\log\log N+O(1)$. The disc difference vector has gcd one and maximum absolute coordinate $N$, giving $\log N$ exactly. The associated same-slope forms bound carries a factor of order $\sqrt{\log c}$; a positive exponent slack absorbs it. These are statements on the rational split example. The archive also quantifies over other fields and splits. [Finite lattice and annulus](../wave-11/astra_w11_inspect_fable_post2am_and_synthesis.md#L113-L141) · [Archive difference height](../../statements_only/statements_only/SharpMordellConjecture.lean#L23-L27)

## The next formal target for R

**Prove that the finite-place window in `IsDisc` bounds every coefficient of each element of the scalar span.** This is step (B) in the paper. The following proposition elaborated on the pinned toolchain. It remains a proof obligation.

```lean
open scoped LaurentSeries
open NumberField SharpMordellConjecture.Arithmetic.MilnorWood

#check (∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (g : ℕ) (_ : 0 < g) (A : Subalgebra F F⸨X⸩) (v : FinitePlace E)
  (ι : A →ₐ[F] E⸨X⸩) (μ : E), (∀ a ∈ A, a.order ≤ 0) → IsDisc g v.1 ι μ →
  ∀ f ∈ Submodule.span E (Set.range ι), BddAbove (Set.range fun n : ℤ => v (f.coeff n)) : Prop)
```

Scalar extension preserves the order condition by coefficientwise linear independence and the common leading factor $\mu^n$. The window algebra $B_0$ has a monic representative at each pole order at least $2g$, since the interval $2g,\ldots,4g$ generates all those orders additively. Successive cancellation shows that the scalar span modulo $B_0$ has dimension at most $2g-1$. This gives a finite $B_0$-module, hence integrality. Multiplication by a window of pole order $2g$ on the quotient gives a polynomial annihilator with nonzero denominator, hence membership in $\operatorname{Frac}(B_0)$. At a completed finite place the bounded Laurent ring is $\mathcal O_w[[X]][1/\pi,1/X]$, integrally closed in its fraction field. Both conclusions enter the argument. $1/(2-X)$ is a quotient of bounded series with unbounded coefficients, and $\sqrt{1+X}$ is integral with unbounded dyadic coefficients. [Paper argument and hypotheses](../wave-11/fable_w11_smoothcurve_disc_to_forms_and_g0_abc.md#L114-L142)

At this pin `Mathlib/RingTheory/PowerSeries/GaussNorm.lean`, lines 61–65 and 89–100, takes coefficient boundedness as `HasGaussNorm` input. The missing implication derives that boundedness from the archive window. `Mathlib/RingTheory/PowerSeries/Ideal.lean`, line 202, already supplies `UniqueFactorizationMonoid (PowerSeries O)` for a principal ideal domain. A fresh Lean probe synthesized `IsIntegrallyClosed (PowerSeries O)`. Likewise, generalizing the existing rational Laurent calculation proved and kernel-replayed the product rule for `LaurentSeries.derivative F` over **every field** $F$. The reproducible proof is below. [Existing rational proof](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L33-L78)

**Unconditional R remains open in this audit.** The exact finite-place target above isolates a missing bridge between archive data and Mathlib. A general proof also needs differential transport on the compositum, the finite Gauss logarithmic-derivative comparison, and the infinite-place mass bound at radius $1/16$ with descent of local degrees and finite supports. The paper’s univalence computation gives $|q'-1|<0.31$. Injectivity of the resulting curve characters follows by scalar extension even if the window generators live over the auxiliary field. The mass parameter $\varphi$ can still have multiple sheets. Mathlib’s `MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul` assumes injectivity on its chart. A prior checked source already implements the needed one-sided sheet sum by a countable partition. Supplying convergent characters for a general disc, handling critical points and denominators, and applying the submean bound to $|\eta|^{2/m}$ would give $\pi|\mu|^2|\eta(0)|^{2/m}/256\le1$. The paper gives a route to these results. The open obligations concern the archive-specific comparisons on this pin. [Sheet argument](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L2344-L2396) · [Mass step](../wave-11/fable_w11_smoothcurve_disc_to_forms_and_g0_abc.md#L138-L144)

## Verifier runs

Elapsed seconds below include starting the offline Python environment. Both suites had a 30-second external process limit. The independent verifier also arms a 15-second alarm for the complete invocation after imports.

| Invocation | Fable | Independent |
|---|---:|---:|
| Full | 3.094 | 1.910, including the 41-member TAR comparison |
| `--selftest` | 1.598 | 0.617 |
| One stage plus checkpoint | 1.345, `upper` | 0.580, `lower` |
| `--resume`, completing the rest | 1.455 | 0.756 |

All eight processes exited 0. Fable’s seven stages included 1,345 upper samples and 2,625 lower test polynomials. The independent six stages used exact interval coverage, an irreducible exceptional-divisor chart and a quartic twist. Both resume transcripts explicitly skipped the completed stage. The independent self-test also rejected a mismatched checkpoint identity and an upper bound of $3/4$. To reproduce from the repository root, set `ARCHIVE_TAR` to the original attachment and `CHECKPOINT` to a writable scratch filename. [Fable verifier](../checks/fable_w11_smoothcurve_disc_to_forms_check.py#L560-L637) · [Independent stage and resume implementation](../checks/astra_audit_fable_m82_smoothcurve_check.py#L328-L398)

```sh
uv run --offline --with sympy python3 -B attacks/checks/astra_audit_fable_m82_smoothcurve_check.py --tar "$ARCHIVE_TAR"
uv run --offline --with sympy python3 -B attacks/checks/astra_audit_fable_m82_smoothcurve_check.py --selftest
uv run --offline --with sympy python3 -B attacks/checks/astra_audit_fable_m82_smoothcurve_check.py --stage lower --checkpoint "$CHECKPOINT"
uv run --offline --with sympy python3 -B attacks/checks/astra_audit_fable_m82_smoothcurve_check.py --resume --checkpoint "$CHECKPOINT"
```

## Replayed Laurent product-rule probe

This standalone proof used only the pinned Mathlib import. The extra example at the end tests the power-series integral-closure instance.

```lean
import Mathlib
open scoped LaurentSeries
set_option maxHeartbeats 400000
noncomputable section
namespace AuditProduct
variable {F : Type} [Field F]
private def mono (i : ℤ) : F⸨X⸩ := HahnSeries.single i 1
local notation "mon" => mono (F := F)
local notation "D" => LaurentSeries.derivative F (V := F)
private theorem mon_mul (i j : ℤ) : mon i * mon j = mon (i+j) := by simp [mono]
private theorem D_coeff (f : F⸨X⸩) (n : ℤ) : (D f).coeff n =
    ((n:F)+1)*f.coeff (n+1) := by
  simp [zsmul_eq_mul]

private theorem D_shift (i : ℤ) (f : F⸨X⸩) :
    D (mon i * f) = (i:F) • (mon (i-1)*f) + mon i * D f := by
  ext n
  simp only [D_coeff, HahnSeries.coeff_add, HahnSeries.coeff_smul, mono,
    HahnSeries.coeff_single_mul, one_mul, smul_eq_mul]
  rw [show n+1-i = n-(i-1) by omega, show n-i+1 = n-(i-1) by omega]
  push_cast
  ring

private theorem D_series (p : PowerSeries F) :
    D (p : F⸨X⸩) = (PowerSeries.derivative p : PowerSeries F) := by
  ext n
  rcases n with n|n
  · simp only [D_coeff, Int.ofNat_eq_natCast, ← Nat.cast_one (R:=ℤ),
      ← Nat.cast_add, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative]
    push_cast; ring
  · cases n with
    | zero => simp [PowerSeries.coeff_coe]
    | succ n => simp [PowerSeries.coeff_coe, show Int.negSucc (n+1)+1 < 0 by omega]

theorem derivative_mul (f g : F⸨X⸩) : D (f*g) = f*D g + g*D f := by
  have pure (p q : PowerSeries F) : D ((p : F⸨X⸩)*(q : F⸨X⸩)) =
      (p : F⸨X⸩)*D (q : F⸨X⸩)+(q : F⸨X⸩)*D (p : F⸨X⸩) := by
    rw [← PowerSeries.coe_mul, D_series, Derivation.leibniz]
    simp only [smul_eq_mul, PowerSeries.coe_add, PowerSeries.coe_mul, D_series]
  have aux (i j : ℤ) (p q : PowerSeries F) :
      D ((mon i * (p:F⸨X⸩))*(mon j*(q:F⸨X⸩))) =
        (mon i * (p:F⸨X⸩))*D (mon j*(q:F⸨X⸩))+(mon j*(q:F⸨X⸩))*D (mon i * (p:F⸨X⸩)) := by
    rw [mul_mul_mul_comm,mon_mul,D_shift,D_shift,D_shift,pure]
    have H (q : F) (v : F⸨X⸩) : q • v = HahnSeries.C q * v := by
      ext n; simp only [HahnSeries.C_apply, HahnSeries.coeff_single_mul, HahnSeries.coeff_smul,
        sub_zero, smul_eq_mul]
    simp only [H,Int.cast_add,map_add]
    have h1 : (mon i : F⸨X⸩)*mon (j-1) = mon (i+j-1) := by rw [mon_mul]; congr 1; omega
    have h2 : (mon j : F⸨X⸩)*mon (i-1) = mon (i+j-1) := by rw [mon_mul]; congr 1; omega
    linear_combination -(HahnSeries.C (j:F))*(p:F⸨X⸩)*(q:F⸨X⸩)*h1 -
      (HahnSeries.C (i:F))*(p:F⸨X⸩)*(q:F⸨X⸩)*h2 -
      ((p:F⸨X⸩)*D (q:F⸨X⸩)+(q:F⸨X⸩)*D (p:F⸨X⸩))*(mon_mul (F := F) i j)
  simpa only [mono,LaurentSeries.single_order_mul_powerSeriesPart] using
    aux f.order g.order f.powerSeriesPart g.powerSeriesPart
end AuditProduct

example {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] :
    IsIntegrallyClosed (PowerSeries O) := inferInstance

#print axioms AuditProduct.derivative_mul
```
