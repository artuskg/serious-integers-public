# Wave 10 · The dyadic integral-form lattice and the single different

For $E:y^2=x^3-2x$ over $\mathbb Q$ and $m\ge1$, the least dyadic exponent is **$k_m=\lceil5m/4\rceil$**. Its limiting slope is $5/4$. The least valid height in `FormsLe` is **$-\tfrac m2\log\mathcal A-k_m\log2$**, where $\mathcal A$ is the period area for $dx/(2y)$. The logarithmic test functions range over $\mathbb Q(E)$. The adelic height witness uses a quartic extension of the constants. The archive pin is `c9cbbe2b3e54dc4fd961ceb79d24e8266720b128`. [Archive definitions](../../statements_only/statements_only/SharpMordellConjecture.lean#L44-L105) · *W10-03* *(private archive)* · [Prior bounds](webui_audit_w10_03_04_carbon.md#L76-L84)

| $m$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $k_m$ | 2 | 3 | 4 | 5 | 7 | 8 | 9 | 10 | 12 | 13 | 14 | 15 | 17 | 18 | 19 | 20 |

## Universal sufficiency

Take $t=-x/y$, $A=\mathbb Q[x,y]\subset\mathbb Q((t))$ with the curve relation, $\omega=w\,dt=dx/(2y)$, and $\delta=w^{-1}d/dt$. The subfield closure in `IsIntegralForm` is $K=\operatorname{Frac} A$. For $\theta=cw^m\ne0$, cancelling $w^m$ in the archive inequality asks for some $u\in K^\times$ with $v(c)\ge m\,v(L_u)$, where $L_u=\delta u/u$ and $v$ is additive. A zero logarithmic derivative gives an inadmissible right-hand side in the archive's multiplicative convention.

Put $b=x^2+2$. From $\delta x=2y$ and $\delta y=3x^2-2$ one obtains
$$
L_t=-b/y,\qquad L_b=4xy/b,\qquad L_y=(3x^2-2)/y,\qquad L_tL_b=-4x.
$$

Write $e=v(2)$ and $a=v(x)$. If $2a\le e$, then $4\min(v(L_t),v(L_b))\le2v(4x)=4e+2a\le5e$. If $2a>e$, the terms of $x^2-2$ have unequal valuations, as do those of $3x^2-2$. Hence $2v(y)=a+e$ and $v(L_y)=e-v(y)\le e$. At two this proves $4v(L_u)\le5e$ for some explicit $u$. Multiplication by $m$ and $4k_m\ge5m$ give $v(L_u^m)\le k_me$. At odd places $e=0$ gives admissibility of $w^m$. The proof uses ordered-group inequalities, so it covers every valuation subring, every ramification index and every center in the specified Laurent field. An invertible formal change $t=f(s)$ multiplies both $w^m$ and $(u'/u)^m$ by $f'(s)^m$ after substitution. It preserves the valuative comparison. The three witnesses also survive extension of constants, whereas sharpness below uses the archive's rational field of test functions. [Lean sufficiency](../lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean#L866-L943) · [Unit places](../lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean#L1485-L1498)

## A forcing place with ramification index four

Set $z=(x^2+2)/(4x)$. Its pole at infinity makes it transcendental over $\mathbb Q$. Give $\mathbb Q(z)$ the dyadic Gauss valuation with $v(2)=1$ and transcendental residue $\bar z$. Extend it to $K$. The equations
$$
x^2-4zx+2=0,\qquad y^2=4x(zx-1)
$$
give $v(x)=1/2$ by the first Newton polygon, then $v(y)=5/4$ since $zx-1$ is a unit. The four values of $1,x,y,xy$ are $0,1/2,5/4,7/4$. Distinct classes modulo $\mathbb Z$ give a unique least-valued term in every nonzero linear combination over $\mathbb Q(z)$. The quadratic equations bound the degree by four, so these elements form a basis. The fundamental inequality gives ramification index four and residue degree one.

For $f\in\mathbb Q(z)$, coefficientwise differentiation of polynomials and the quotient rule give $v(f')\ge v(f)$. Reduction in the basis gives the following exact shifts.

| $h$ | $\delta h$ | $v(\delta h)-v(h)$ |
|---|---|---:|
| $z$ | $y(1-4z^2+zx)$ | $5/4$ |
| $x$ | $2y$ | $7/4$ |
| $y$ | $12zx-8$ | $5/4$ |
| $xy$ | $(80z^2-16)x-40z$ | $5/4$ |

For $u=\sum f_i(z)e_i$, the product rule bounds each summand of $\delta u$ below by $v(f_i e_i)+5/4$, including $f_i'(z)\delta z\,e_i$. The unique minimum for $u$ therefore gives $v(\delta u)\ge v(u)+5/4$ for **every** $u\in K^\times$. Equality holds for $z$ and for all three logarithmic witnesses $t,b,y$. Extend the valuation ring to $\mathbb Q((t))$ by the valuation extension theorem. Its contraction preserves comparisons in $K$, including those of $c$ and $L_u^m$. Thus every admissible $c$ has $v_2(c)\ge5m/4$. Rationality of $c$ gives the ceiling and rules out $2^{k_m-1}\omega^m$ in every positive degree. [Lean differential identities](../lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean#L1257-L1282) · [Exact symbolic checks](../checks/astra_w10_core_isdisc_km_check.py)

The forcing valuation on $K$ is discrete. Any extension to the **whole** $\mathbb Q((t))$ is nondiscrete in the usual rank-one sense. Indeed, each $1+2^{-N}t$ has an $n$th root in $1+t\mathbb Q[[t]]$ for every $n>0$. A $\mathbb Z$-valued valuation must give it value zero, while $N>v(t)/v(2)$ would give it negative value. The archive quantifies over all valuation subrings and includes the required extension. There is also a closed check over $\mathbb Q_2$. At $z=1$, put $\pi=y/2$. Then $\pi^4-8\pi^2-2=0$ is Eisenstein, $x=(\pi^2+2)/3$, $y=2\pi$ and $v(\pi)=1/4$. Evaluation at this closed point alone would lose control of functions that vanish there. [Archive quantifier](../../statements_only/statements_only/SharpMordellConjecture.lean#L89-L97) · [Eisenstein certificate](../lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean#L1284-L1298)

## Adelic discs and the sharp logarithmic sum

With $C_j$ the Catalan numbers and $q=2\mu^4$, set $U_q=1+\sum_{j\ge1}(-1)^{j-1}q^j C_{j-1}t^{4j}$. Catalan convolution gives $U_q^2=U_q+qt^4$. The normalized $x,-y$ are $t^{-2}U_q,t^{-3}U_q$, and $\mu^4x(\mu t)^2=t^{-4}U_q+q=t^{-2}(\mu^2x(\mu t))+2\mu^4$. Choosing $x^2-2$ at pole order four gives $t^{-4}U_q$ from one marked generator. The unscaled $x,-y,x^2-2$ evaluate to $2,-2,2$ at $Q=(2,2)$.

For $\alpha=\sqrt{\sqrt2}$ choose $\mu=\alpha^{-3}$ at infinity and $\nu=\alpha^{-1}$ at every finite place of $\mathbb Q(\alpha)$. At infinity $q=1/4$ and $C_j\le4^j$ bounds every coefficient. At finite places $q=1$. The marked values satisfy the same bounds. The product formula gives height $\tfrac12\log2$ after division by the extension degree. Each odd-place radius has absolute value one. [Literal height certificates](../lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean#L446-L574) · [Rescaling and marked point](../lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean#L1178-L1185)

Since $\delta A\subset A$, the span clause of `IsPluriform` gives $\eta=fw^m$ with $f\in A$. Regularity at infinity forces $f$ to be constant. Conversely
$$
\frac{3x^2-4}{8}(3x^2-2)-\frac{9xy}{16}(2y)=1
$$
places $w$ in $A\,dA$, hence $w^m$ in the required span. Its constant coefficient is one. At every odd $p$, the generic point of the smooth geometrically integral special fiber gives a DVR with uniformizer $p$. The integral derivation preserves this localization and kills $p$. Writing $u=p^j$ times a unit gives $v(\delta u/u)\ge0$ for every $u$ there. Extending to the Laurent field gives necessity of $v_p(c)\ge0$. Together with sufficiency, the scalar lattices are $\mathbb Z_{(p)}$ at odd $p$ and $2^{k_m}\mathbb Z_{(2)}$ at two. [Pluriform classification and scalar reduction](../lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean#L978-L1122)

For $m>0$ and $\eta\ne0$, any archimedean presentation $b\eta=a(D\phi)^m$, $b\ne0$, has nonconstant $\phi$. Outside finitely many critical and exceptional values, $\phi:E(\mathbb C)\to\mathbb P^1(\mathbb C)$ is a finite covering and the affine evaluation homomorphisms are its sheets. Integrating $|a/b|^{2/m}|d\phi|^2$ sheet by sheet gives $|c|^{2/m}\mathcal A$, where $\mathcal A=\int_E(i/2)\omega\wedge\bar\omega$. The omitted values have measure zero. Taking $\phi=x$, $a=c$, $b=(2y)^m$ realizes the converse.

The cycle over $[\sqrt2,\infty]$ has real period $P=2^{-1/4}B(1/4,1/2)/2$, by substituting $x=\sqrt2\,u$ and then $s=u^{-2}$ in $\int_{\sqrt2}^\infty dx/\sqrt{x^3-2x}$. Its image under $(x,y)\mapsto(-x,iy)$ has period $iP$. The two cycles meet transversely only at infinity, so their intersection number is $\pm1$ and they give a homology basis. Euler's beta and reflection formulas yield
$$
\mathcal A=P^2=\frac{\Gamma(1/4)^4}{8\sqrt2\,\pi}.
$$
Approach $\mathcal A^{-m/2}$ from below by positive rationals at the infinite place. Choose $2^{k_m}$ at two and one elsewhere. This family has finite support in the archive's sense and its logarithmic sum tends to $-\tfrac m2\log\mathcal A-k_m\log2$. The local bounds prove this is the supremum. [Mass and sum definitions](../../statements_only/statements_only/SharpMordellConjecture.lean#L95-L105)

## Tests B and C

**B passes on the specified data.** The trace Gram matrix for $\mathbb Z[\sqrt7]=\mathcal O_{\mathbb Q(\sqrt7)}$ is $\operatorname{diag}(2,14)$. The trace-dual is $\tfrac12\mathbb Z+\tfrac{\sqrt7}{14}\mathbb Z=(2\sqrt7)^{-1}\mathcal O$, with index $28$ and $v_7(28)=1$. Independent derivations live on the auxiliary two-variable function field. The logarithmic determinant of $X^2Y^3,X^5Y^7$ is $-1/(XY)$, and changing directions by $\left(\begin{smallmatrix}3&1\\2&3\end{smallmatrix}\right)$ multiplies it by $7$ once. With $t=s^3$, $D_t\log s=(3s^2)^{-1}D_s\log s$. The four ordinary jets of $1,s,s^2,s^3$ give $W_t=12(3s^2)^{-6}$, with exponent $0+1+2+3=6$. [Trace dual and logarithmic partials](../lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean#L1126-L1175) · [Parameter change and archive Jacobian](../lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean#L582-L655)

The moving order lies in $\mathbb Q(\sqrt2)^3$. For $F_u(T)=(T-u)^2-2t^2$, the monic Newton basis $1,T,F_0,TF_0,F_0F_1,TF_0F_1$ has unit transition determinant. At $v+t\sqrt2$, the norm of $F_u$ is $d^2(d^2-8t^2)$ for $d=v-u$. The three evaluation blocks have combined determinant $-16t^3(8t^2-1)^2(2t^2-1)$. Its absolute value is $I_m$ for $t=7^m$, $m\ge1$. Both bracketed factors are seven-adic units, giving $v_7(I_m)=3m$. Dividing the three second basis vectors by $t$ costs $t^3$, leaving **zero residual seven-adic gain**. [Lean determinant and valuations](../lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean#L668-L718)

**C has sharp margin ceiling zero for full-rank determinant data with actual indices charged.** Let $d\ne0$ be the coefficient of the carried determinant in a primitive lattice of covolume $V_0$, and let $M>0$ clear its denominators. If the forced integral index $D$ divides $Md$, then $D\le|Md|$. With $G=\log D$, $C\ge\log M$ and $H\ge\log(|d|V_0)$ this proves $G+\log V_0-H-C\le0$. Equality is attained by charging exactly the denominator, taking $D=|Md|$ and using the actual volume. Over a number field the ideal norm gives the same inequality after counting the infinite-place multiplicities. For every positive Gram matrix $B$, the squared volume ratio of a carrier $U$ is $\det(U^\mathsf{T}BU)/\det B=(\det U)^2$. A consistent choice of metric scales both terms. [Formal determinant ceiling](../lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean#L1532-L1542) · *W10-03 criterion* *(private archive)*

On $E$ the traces at $p=3,5,7,11,13,17$ are $0,-4,0,0,-4,-2$. Frobenius has determinant $p$, so its $r$th power has index and volume ratio $p^r$. The verifier uses $r=1,2,3$, a non-unimodular rational basis and a nondiagonal positive metric. On $\mathbb Q(\sqrt7)$, weighting the real embeddings by $1,2$ gives Gram determinant $56$. Multiplication by $\sqrt7$ and $(2\sqrt7)^{-1}$ has volume ratios $7$ and $1/28$, conjugation has ratio one, and $\operatorname{diag}(1,7^r)$ lifts residue Frobenius modulo $7$ with ratio $7^r$. Each index is fully charged. A geometric estimate forcing rank loss would supply a different hypothesis. Existence of such an unrestricted correspondence remains open. [Exact weighting and Frobenius checks](../checks/astra_w10_core_isdisc_km_check.py)

## Verification scope

| Evidence | Verified scope |
|---|---|
| `[lean-direct]` | `pointed`, `isDisc_of_catalan` and `heights` construct the actual genus-one algebra, adelic discs and both height predicates. `change_logJacobian` uses the archive's definition for any basis of independent derivations. |
| `[lean-direct]` | `classify_pluriform` and `formsLe_iff_scalars` classify all archive pluriforms and reduce the full predicate to rational scalars, retaining every place, mass test and finite-support hypothesis. `integral_candidate` proves universal sufficiency at the ceiling and `integral_away_two` proves sufficiency of the unscaled form at unit places. |
| `[lean-direct]` | `unitMass_of_x_integral` identifies a genuine two-sheet presentation. `unitMass_four` unconditionally certifies $4^{-m}\omega^m$ for every embedding and positive $m$, using $\int_{\mathbb C}|T^3-2T|^{-1}\,dT\le10\pi$. The unit-mass bound is $10\pi/32<1$. `formsLe_floor` exhibits an admissible family with sum $-(2m+k_m)\log2$, giving a numerical lower bound on any valid height. [Mass and lower bound](../lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean#L1393-L1530) |
| `[lean-helper]` | The quartic and its Gauss-coordinate derivative identities, trace-dual coordinates, quotient index, Laurent jet determinant, moving matrix, seven-adic valuations and cleared-determinant inequality are proved on their concrete algebraic objects. Identification of the quadratic order with the full ring of integers uses $7\equiv3\bmod4$. |
| Mathematical proof and exact computation | Dyadic necessity for all $u$ at the Gauss place, odd-place necessity, change of variables for arbitrary mass presentations and the period evaluation establish the sharp numerical `FormsLe` upper bound in this report. The universal upper bound with $\Gamma(1/4)$ remains outside the compiled theorem set. |

Pinned Lean `4.34.1` (`5045d005`), Mathlib `d13f23b7`. The requested toolkit command exited 0. Compilation took **15.424 s** with zero errors and warnings. Named `leanchecker -v` replay exited 0 in **5.398 s**. The serialized audit exited 0 in **8.611 s** across **331 declarations**, including **292 theorems**. All **37 exported theorems** have explicit `#print axioms` output. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The source cap is 1,600,000 heartbeats. The audit found zero nonstandard axioms and zero transitive archive-placeholder dependencies. Both imported archive endpoints passed as positive controls. The object SHA-256 is `e2527b7adf40c0705d96d4ff24e7700e68853747b8c7c15edd592e8158abf3f2`. [Axiom prints](../lean_direct/Wave10_CoreEngine_IsDisc_FormsLe_And_SingleDifferent.lean#L1545-L1581)

Seven consuming-module checks compiled cleanly. They include exclusion of zero radius, admissibility of zero for the isolated integral-form test, its exclusion by the coefficient clause, positive mass for the explicit nonzero form, and failure of `FormsLe 1 A (-5*Real.log 2)`. The two archive imports match the pin. The direct/helper labels above describe the type and kernel evidence. Independent cross-family review of this new module remains pending.

The four-stage verifier passed offline in **0.382 s** with default SymPy ground types and **0.297 s** with `SYMPY_GROUND_TYPES=python`, including process startup. A temporary-directory run saved the dyadic stage, resumed the other three, then reused all four. Each stage has a 15-second alarm. [Resumable verifier](../checks/astra_w10_core_isdisc_km_check.py)

The offline wiki math validator exited 0 with 13 attack checks, the arithmetic framework and the B13 elliptic-quartic certificate. It found 20 pages, 41 inventory rows, 86 valid ledger/archive pairs, four pending entries and zero broken internal links. At final verification the shared checkout had advanced to `073a8ae96d93df417784866e081a71be860b0af2`. All 41 archive sources, the W10-03 audit and the three compile/submission/validation tools matched the requested pin byte for byte. The locally supplied W10-03 response matched the SHA-256 recorded in the pinned audit, `2750b2f1640fc1f3160ae821ec914fb9b8a09718c07de8e7ec00a0a6e196ab07`.
