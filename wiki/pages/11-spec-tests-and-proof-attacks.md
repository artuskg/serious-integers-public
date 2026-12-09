# Candidate-definition benchmark suite and ranked Stage-B proof attacks

## Part A — Mandatory ten-test pass/fail suite

[read] Score **all ten** on the same specified candidate, with its base, fibres, evaluation maps and metrics fixed. Record `PASS` with a proof or exact certificate for the stated scope, `FAIL` for a counterexample or proved obstruction, and `OPEN` when a map or estimate still needs proof. A finite pass establishes its finite assertion. **Pure-mathematical filter rule.** Only mathematical contradictions (*Widerspruch*), explicit counterexamples (*Gegenbeweis*) and proved obstructions can eliminate an architecture. We retract missing upstream Mathlib libraries, custom extension effort and the “days after GRH” engineering timeline as grounds to eliminate or down-weight a candidate. [Coordinator’s rule](../../PLAN.md#L4-L5) · [Verified building blocks](10-verified-building-blocks.md) · [Stage-B brief](../../PLAN.md#L46-L54) The [Wave 2 ranking](#wave-2-priority) and [three local experiments](12-stage-b-plan-review.md#three-next-local-proofs-or-experiments) give the current proof targets.

[derived] Apply the tests to the specified construction. Track F0.5c-B faces NC1–2/B8–B12’s zero and negative neutral capacities on the tested germs. Track F0.5c-C remains mathematically open with a varying or non-rational detector if it avoids the fixed-detector loss of CB22–23 and proves an independent lower bound on CB16’s lattice. Track F0.5c-E remains mathematically open with corrected coefficients or a descended observable that handles RA2’s dyadic discrepancy, RA3’s strict coboundary and RA23’s nonzero rational triple curvature while keeping the regulator. [Track-by-track bounds](08-josebrox-repo-audit.md#mathematical-obstructions-to-specific-constructions) · *Astra R3* *(private archive)* · *Carbon R3* *(private archive)*

### T01 Mixed primes and the golden ratio

[derived] [computed] **Pass** if the candidate distinguishes the two local conditions on one arithmetic evaluation and charges their actual degrees. At $\mu=1$ the roots of $t^6-1$ on the two geometric fibres over $\mathbb Z/6$ are three double roots at $2$ and two triple roots at $3$. For $\alpha^2=\alpha+1$, $f_j(T)=T^2-L_jT+(-1)^j$, $L_j$ the Lucas number, require the serial value $N f_1(\alpha^6)=-319$, the ghost-cluster value $N((f_1f_2f_3)(\alpha^6))=21{,}819{,}600$, and the CRT value $N f_1(\alpha^{11})=-39{,}204$. The orders of $\alpha$ mod $2,3$ are $3,8$; $11$ works for this unit. **Fail** on a multiplicity-six diagonal, an uncharged exponent 11, or transferring divisibility from one factor to another. Dehaye’s objection is from the December 8 thread. *Astra on Fable, 04:22 67–75* *(private archive)* *Carbon on Fable, 04:22 105–115* *(private archive)* *Carbon R3 179–189* *(private archive)*

### T02 Horizontal multiplicity

[derived] **Pass** if the model reports $\log|\mathrm{tors}\,\mathbb Z[u]/(u^p,pu)|=(p-1)\log p$ and the separate specialization $v_p((1+p^s)^p-1)=s+1$ (odd $p$, $s\ge1$, or $p=2$, $s\ge2$). At $p=3,s=1$ the observed valuation is $2$; a cubic horizontal zero would give at least $3$. **Fail** on substituting $ps$ or a vertical quotient length for this valuation. Also distinguish the integer torsion size 18 and the entire mod-six quotient size 108 in B10. *Astra on Fable, 04:22 67–73* *(private archive)*

### T03 Mahler and effective Roth

[derived] **Pass** if the characteristic-zero comparison identifies a separable direction controlling a single approximation. Over $\mathbb F_p((T^{-1}))$, take $q=p^a>2$ and $\alpha=\sum_{j\ge0}T^{-q^j}$. Then $\alpha^q-\alpha=-T^{-1}$ and the truncations with denominator degree $q^m$ have error of order $q^{m+1}$. A sign change gives the usual positive-right-hand-side convention for odd $p$. **Fail** if transporting Frobenius additivity to coordinates proves the same Roth exponent two here, or stacks horizontal orders on $p$th powers. In the rational test identify where one $x/y$ enters the released height cutoff. *Astra on Fable, 04:22 69–73* *(private archive)* *Carbon on Fable, 04:22 116–118* *(private archive)* [EffectiveRoth.lean 12–27](../../statements_only/statements_only/EffectiveRoth.lean#L12-L27)

### T04 Width, support, measure and scale

[derived] **Pass** if the construction prices ordinary polynomial degree or proves an independent zero estimate in its chosen local index. For any Laurent selector, $\operatorname{width}F\ge\sum_{p\in S}(p-1)$; with $F(1)\ne0$ each residue-class coefficient sum is $F(1)/p$, hence $\#\operatorname{supp}F\ge\max S$. Although $m(q-1)=m(\Phi_p)=0$, Bernstein’s derivative bound for a centered Laurent polynomial of half-width $W$ contains $\binom{W+M}{M}$ for the order-$M$ Taylor coefficient. Small Mahler measure supplies no multiplicity bound by itself. At $S=\{p:p\le r\}$, $\log D_{r,S}=r\log r+O(r)$ while $\log R_S\sim r$. **Fail** on allowing an $O_r(1)$ constant to remain fixed as $r$ grows, or treating coefficient mass as the degree of $x\mapsto F(x)$. *Carbon R3 19–26* *(private archive)* *Astra R3 9–19* *(private archive)* *Astra R3 123–127* *(private archive)*

### T05 Non-abelian coefficients and positivity

[derived] [computed] **Pass** if local Frobenius on the finite étale coefficient system recovers the determinant on $V^{I_v}$, and the claimed global sign criterion rejects $\Theta=-\chi_3+\chi_{3'}+\chi_4$. A finite étale rational $\Lambda$-algebra with an integral $\Lambda$-model has abelian Galois action in the Borger–de Smit classification. Specify where non-abelian deck actions live. All proper subgroup restrictions of $\Theta$ are characters, but its full kernel gives $-1200$ and degree four is minimal with zero trivial coefficient. A scalar positive-definite trigonometric polynomial flat to order $\ge3$ at $1$ has nonnegative Fourier coefficients and zero second moment, forcing constancy. **Fail** if local effectiveness implies full-group positivity or a nonconstant flat selector is used as the positive kernel. *Carbon R3 179–185* *(private archive)* *Astra R3 33–41* *(private archive)* *Pro continuation 2 120–130* *(private archive)*

### T06 Buium and the infinite places

[derived] **Pass** if the metric on each fixed evaluation map obeys $\|az\|_\infty=|a|\|z\|_\infty$ in degree one and the comparison explicitly accounts for the sizes of its coordinates and all archimedean embeddings. On integers $\delta_p(x)=(x-x^p)/p$ has size $\asymp |x|^p/p$ as $|x|\to\infty$ and $\delta_2(-1)=-1$. On a nonlinear or weighted construction report its actual degree and normalize by it. **Fail** if a metric rescaling hides this cost, or if a unit-circle coefficient bound is used for evaluation at an arbitrary large algebraic point. *Astra on Fable, 04:22 58–60* *(private archive)* *Astra on Fable, 04:22 73–75* *(private archive)* *Astra R3 125–127* *(private archive)*

### T07 Parallel motion and one-point selection

[derived] **Pass** if the bounded relations select tangents **before** any slope optimization. At $g\ge2$, even $N>4^g-1$, use $(0,1,N,N+1,\infty)$. The generated hull is $(Y-X-1)$, its bad normal is $d(Y-X-1)$, and the surviving integral lattice is $q_Nq_{N-1}q_{N+1}\mathbb Z(1,1)$. **Fail** if blanket positivity retains the normal, or if a point-dependent small subspace is simply postulated at the Roth/Subspace cutoff. In that application present the chosen subspace and then extract its Plücker cofactor. *Carbon R3 30–35* *(private archive)* *Pro continuation 2 78–96* *(private archive)* *Astra R3 61–65* *(private archive)* [EffectiveSubspace.lean 61–68](../../statements_only/statements_only/EffectiveSubspace.lean#L61-L68)

### T08 Specialization and higher jets

[derived] **Pass** if specializing $\mathbb Z[T]/(T^2-N^2)$ for $N\ne0$ gives the two branches in $\mathbb Z^2$ congruent mod $2N$, charges index $2|N|$, and distinguishes each field different from the presentation different. Test divided jets of orders $0,\ldots,n-1$ on $t=x^e$ in characteristic zero: with $d=ex^{e-1}$ and $f_i=x^i$ the Wronskian is exactly $d^{-n(n-1)/2}$. **Fail** if saturation before specialization is taken as saturation afterward, or B03 is applied as a one-different theorem for successive jets. *Pro continuation 1 496–515* *(private archive)* *Pro continuation 2 98–110* *(private archive)* *Astra R3 23–27* *(private archive)*

### T09 Terminal pairing and integral coherence

[derived] **Pass** if one nonzero integral terminal pairing survives all compared factorizations. For $L=(3,4)^t$ the integral retraction $(-1,1)$ has norm $\sqrt2$, the orthogonal retraction $L^*/25$ norm $1/5$ and a denominator at five. The spurious double inverse Gram factor is $1/625$. For RA23 calculate the image of the actual triple class $c_{12}+c_{23}+c_{31}$ under the proposed terminal map, verify its vanishing **and** survival of the arithmetic determinant. For $(F_m,F_{m+1})$ local integral unit-norm splittings exist everywhere finite, whereas any global Bézout splitting has archimedean size $\gg F_m$. **Fail** on independent local choices, discarding the regulator along with curvature, or taking a second Gram inverse. *Astra R3 27–29* *(private archive)* *Astra R3 88–95* *(private archive)* *Sol, cotangent comparison 249–297* *(private archive)*

### T10 CM scalars and torsion strength

[derived] **Pass** if the scalar theory admits $u=(3+4i)/5$ and every $x_m^m=u$ in $\mathbb Q^{\rm tr}(i)$ with $0<h(x_m)=h(u)/m\to0$, and the claimed torsion output implies $p\le(2Ch(-p))^C$ for $p\equiv3\bmod4$, $C=\operatorname{ack}(6,10)$. Exhibit the twisted CM line or an equally strong deduction. **Fail** on an asserted positive multiplicative height gap, replacing CM scalars by roots of unity, or substituting ordinary base-field torsion for the fixed points specified in `TorsionCM`. *Astra R3 99–103* *(private archive)* *Astra on Fable, 04:22 13–21* *(private archive)* [TorsionConjecture.lean 68–85](../../statements_only/statements_only/TorsionConjecture.lean#L68-L85)

### How the current candidates score

[inferred] This scorecard treats each proposal as a candidate **complete definition** at the test’s stated scope. `Open` means the mathematical obligation is unproved. `Refuted` identifies a proved failure of the specified recipe. The scalar column tests the specific recipe of using the single Laurent selector, coordinatewise power maps and its ordinary polynomial degree for the arithmetic zero estimate. The adelic column tests the relation-selected, prime-local proposal including the explicit B02/B10 bookkeeping. Passing a numerical fixture can narrow an open item without discharging its global conclusion. *Astra R3 97–101* *(private archive)* *Astra R3 112–127* *(private archive)* *Carbon R3 210–248* *(private archive)*

| Topic | Scalar recipe | Proposed adelic construction |
|---|---|---|
| T01 | [derived] The serial norm $-319$ fails. | **Pass on the two-prime fixture.** Fourteen nonzero integral witnesses meet both valuations. A binding evaluation as the prime set grows is open. [Scalar controls and payback](../../attacks/wave-01/front1_fable.md#L226-L258) |
| T02 | [derived] Crediting a scalar power with $p$ new characteristic-zero orders fails at a unit. | **Pass on this diagnostic.** Theorem W gives the exact nearest-orbit valuation, including ramified ties. Proposition H holds without large vertical orders. [W](../../attacks/wave-01/front1_fable.md#L188-L202) · [H](../../attacks/wave-01/front1_fable.md#L212-L230) |
| T03 | [derived] Mahler's equal-characteristic power law defeats the additive-Frobenius transfer. | The quadratic pencil passes its one-point calculation. Cubic transversality and the full Roth cutoff remain open. [Pencil and Mahler control](../../attacks/wave-01/front1_astra.md#L112-L142) · [Cubic obstruction](../../attacks/wave-01/webui_audit_01_04_astra.md#L39-L53) |
| T04 | [derived] Ordinary polynomial degree prices the closed-point powers exponentially at degree $8k$. | The horizontal-only two-prime witness has $O(k)$ mass. Uniform degree and archimedean control across a growing prime set remain open. [H and U1–U3](../../attacks/wave-01/front1_fable.md#L212-L258) |
| T05 | [derived] Rational character tests miss both $\Theta$ and $\Xi$. | The integral inertia stalks pass the local coefficient test. The uniform signed estimate in Target-3C is open. [Two pole patterns](../../attacks/wave-01/front3_fable.md#L60-L83) · [Uniform controls](../../attacks/wave-01/front3_fable.md#L311-L331) |
| T06 | [derived] A coordinate power of degree $n$ costs $nh$. | The fixture accounts for both embeddings. The global archimedean comparison independent of the desired height or sign remains open. [Horizontal ledger](../../attacks/wave-01/front1_fable.md#L226-L258) · [Signed pencil](../../attacks/wave-01/front3_astra.md#L100-L136) |
| T07 | [derived] A scalar selector alone supplies no relation-selected tangent. | **Pass on the specified family.** $\Theta_N$ acts on the selected primitive line with index two. One-point exclusion at the general Subspace cutoff is open. [Index proof](../../attacks/wave-01/front2_astra.md#L7-L23) · [One-point specification](../../statements_only/statements_only/EffectiveSubspace.lean#L61-L68) |
| T08 | [derived] A field different alone misses the index of a specialized order. | First-order Frey comparison and split-order tests pass at their stated scope. General higher jets and their accumulated different remain open. [Derived correction](../../attacks/wave-01/webui_audit_01_04_astra.md#L55-L64) · [Frey test](../../attacks/wave-01/front2_fable.md#L248-L251) |
| T09 | [derived] Independently chosen retractions disagree off the source line, and an integral map need not preserve an arbitrary rescaled finite norm. | The rational Frey carrier is coherent with lattice gauges. Its small global budget is equivalent to Axiom D. RA23 has complementary local quotients and no identified common global regulator. [Scope audit](../../attacks/wave-01/front2_fable.md#L59-L71) · [Dyadic counterexample](../../attacks/wave-01/webui_audit_01_04_astra.md#L74-L80) · [Frey size clause](../../attacks/wave-01/front2_fable.md#L248-L251) |
| T10 | [derived] **Open.** There is no torsion theorem attached to the selector. | **Open.** B11 determines the necessary strength, while the proposed construction has yet to yield the torsion bound. *Astra on Fable, 04:22 13–21* *(private archive)* *Astra R3 99–103* *(private archive)* |

## Part B — Shared Multi-LLM Iterative Attack Targets

[inferred] **Wave 2 order.** First bound the dyadic part of Axiom D (#2). Next test a fixed horizontal comparison against Theorem W and the one-point rank requirement (#1/#4). Third build an external second-moment seesaw (#3/#5). The marked, octic and CM tests (#6–#8) constrain any claimed common root. The eight original test fixtures retain their numbers. Astra and Carbon take one or two shared targets per wave. [Ranked decisions](#wave-2-priority) · [Three local proofs](12-stage-b-plan-review.md#three-next-local-proofs-or-experiments) · [Relay plan](../../PLAN.md#L49-L54)

### 1 A two-prime ghost-cluster determinant

[derived] [computed] **Scalar question resolved.** At the original $\deg G\le8k$ budget, $G\in I_2^{3k}\cap I_3^{3k}$, primitivity, nonzero determinant and $v_2,v_3\ge12k$, powers of a certified block beat $\frac12\log3$. B14 records the 14 levels and the rounded bracket $[0.3857,0.4270]$. **Current target** [conjecture] is a common horizontal evaluation yielding new multiplicity within a separately bounded height budget. B15–B17 give the nearest-root ceiling, the $556$ witness and the restrictions at $92/73$. [Fourteen certificates](../../attacks/wave-01/front1_fable.md#L72-L102) · [Horizontal target](../../attacks/wave-01/front1_fable.md#L212-L258) · [Cubic fixture](../../attacks/wave-01/webui_audit_01_04_astra.md#L39-L53)

[derived] **Attainable benchmark (curator calculation).** For $\phi=T^2+1$ take $H=\phi^3(T^2-1)$ and $G_k=H^k$. Both ideals contain $\phi$. Here $\deg G_k=8k$, $N(\phi(\beta))=324$ and $N(\beta^2-1)=-320$, so $\Delta(G_k)=(-320\cdot324^3)^k$ has both valuations exactly $12k$. On $T=e^{it}$, $|H|^2=256x^3(1-x)$, $x=\cos^2t$, with maximum $27$ at $x=3/4$. Parseval and Cauchy–Schwarz give $\|H\|_\infty^k\le\|H^k\|_1\le\sqrt{8k+1}\|H\|_\infty^k$. Thus its rate is exactly $\frac12\log3$. One polynomial with a certified smaller circle supremum at the same budgets gives a strict improvement by taking powers. *Source of the ghost legs and field norm* *(private archive)* *Width and coefficient costs* *(private archive)*

[derived] **A forced factor before any search.** At a primitive twelfth root $\zeta$, $\phi(\zeta)^2=3\zeta^2$ and $|N_{\mathbb Q(\zeta)/\mathbb Q}\phi(\zeta)|=9$. Thus $G\in(6,\phi)^{3k}$ specializes to a multiple of $\phi(\zeta)^{3k}$. If nonzero there, the four conjugates give $\|G\|_1^4\ge9^{3k}$, already the reference rate. A strict improvement must eventually have $\Phi_{12}\mid G$. Removing this factor costs four degrees and changes $\Delta$ by $321^2$, so keep the finite-place accounting in that search. These are deductions for the two stated ideals. *Source polynomials* *(private archive)* *Cyclotomic evaluation and degree* *(private archive)*

[derived] **Imports and first rejection.** [B01](10-verified-building-blocks.md#b01-pooled-cyclotomic-selector) separates coefficient norm from degree. [B10](10-verified-building-blocks.md#b10-characteristic-free-filtered-root-lemma) proves that subexponential coefficient cost is already impossible for any nonzero scalar polynomial in $(6,\phi)^m$ of degree $\le3m$. Addresses T01, T02, T04 and T06. Reject a polynomial divisible by $f_6=T^2-18T+1$, which kills the determinant. To check ideal membership, divide repeatedly by the monic $f_j$. At orders $i<m$, the remainder coefficients in its expansion must be divisible by $p^{m-i}$. Compute actual valuations on the resultant. *Astra on Fable, 04:22 69–75* *(private archive)* *Carbon on Fable, 04:22 105–114* *(private archive)*

~~~python
from sympy import Poly, Rational, diff, factor, rem, resultant, symbols
t = symbols("t")
f1, f2, f3, f6 = t*t-t-1, t*t-3*t+1, t*t-4*t-1, t*t-18*t+1
def norm(g):
    return resultant(f6, g, t)
def in_leg(g, f, p, m):
    value, factor = Poly(g,t), Poly(f,t)
    for k in range(m):
        value, remainder = value.div(factor)
        if any(int(c) % p**(m-k) for c in remainder.all_coeffs()):
            return False
    return True
assert [norm(g) for g in (f1, f2, f3, f1*f2*f3, f6)] == [-319, 225, -304, 21819600, 0]
assert resultant(t*t-199*t-1, f1, t) == -39204
for m in range(1,7):
    g = (t*t+1)**m
    assert in_leg(g,f3,2,m) and in_leg(g,f2,3,m) and norm(g) == 324**m
    assert sum(map(abs,Poly(g,t).all_coeffs())) == 2**m
H = (t*t+1)**3 * (t*t-1)
assert in_leg(H,f3,2,3) and in_leg(H,f2,3,3)
assert norm(H) == -320*324**3 == -5*2**12*3**12
x = symbols("x")
on_circle = 256*x**3*(1-x)
assert factor(diff(on_circle,x)) == -256*x**2*(4*x-3)
assert on_circle.subs(x,Rational(3,4)) == 27
phi, phi12 = t*t+1, t**4-t*t+1
assert rem(phi**2-3*t*t,phi12,t) == 0
assert resultant(phi12,phi,t) == 9 and norm(phi12) == 321**2
~~~

### 2 Specialize a relation-preserving determinant

[derived] **Carrier constructed on the rational semistable family.** B18–B22 take the selected determinant through $\Theta_N$ and through the Frey–Hecke comparison. For primitive $16\mid abc$, the sought bound on any carrier is equivalent to $m_f\ll_\varepsilon N^{2+\varepsilon}$ for the Frey newform. [conjecture] Prove an independent bound on the exponent of $e_fH/H[I_f]$, starting at 2. Extend to the relative error and exceptional relation in the original Attack #2 only with the required constants. Optimizing degree-zero detectors changes waste after the minimum has already been attained. [Scope and budget](../../attacks/wave-01/front2_fable.md#L39-L86) · [Theorem 5.1](../../attacks/wave-01/front2_fable.md#L202-L225) · [Dyadic family](../../attacks/wave-01/webui_audit_01_04_astra.md#L164-L168)

[derived] **Imports and rejection.** [B02 through B05](10-verified-building-blocks.md#b02-bounded-hull-and-relation-preserving-tangent) give the exact line, first-order different, log target and integral lift. Addresses T07–T09. The split order below has trivial field differents but growing index. Consecutive Fibonacci rows expose the independent global splitting cost. Run the full *block and motion checks* *(private archive)* on a proposed replacement. *Astra R3 23–29* *(private archive)* *Pro continuation 1 496–515* *(private archive)*

~~~python
from math import gcd
from sympy import Matrix
for n in (2, 10, 64):
    assert abs(Matrix([[1,n],[1,-n]]).det()) == 2*n
a, b = 34, 55
assert gcd(a,b) == 1
x = pow(a, -1, b)
assert min(x, b-x) == 21  # every global solution of 34*x+55*y=1 pays this
~~~

### 3 A one-weight Stepanov estimate for Artin coefficients

[conjecture] **Target-3C, second-moment seesaw.** For a ratio $F$ of products of Hecke functions with unitary local factors of degree $d$ (allowing the inertia-fixed degrees at ramification), prime first moment $o(X)$ and prime second moment $(1+o(1))X$, prove $S_{F,w}(X)=o(\sqrt X)$ for B08's weight. Begin with $J/R$ on Astra's totally real quintic. Explicitly supply the projected operator's second moment to `isSpread_of_second_moment` and use multiplicity outside the divisor stalk. Require both signed bounds and price one common determinant. [Target and benchmark order](../../attacks/wave-01/front3_fable.md#L311-L331) · [Fixed field](../../attacks/wave-01/front3_astra.md#L194-L210) · [Operator contract](../../wiki/pages/10-verified-building-blocks.md#L41-L45)

[derived] **Imports and rejection.** Use [B07–B09](10-verified-building-blocks.md#b07-november-grh-engine-primitives) and T05, T06, T09. At an unramified involution on the $A_5$ three-dimensional rotation representation the eigenvalues are $1,-1,-1$. At degree two the divisor coefficient is $2$ and the trace at the square is $3$. At an inertia stalk replace the full representation by its fixed subspace first. Substituting logarithmic-derivative coefficients changes the target and loses the pole test. *Astra R3 33–47* *(private archive)* [ArtinHolomorphy.lean 27–53](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L53)

~~~python
from itertools import combinations_with_replacement
lam = [1, -1, -1]
assert sum(a*b for a,b in combinations_with_replacement(lam, 2)) == 2
assert sum(a*a for a in lam) == 3
~~~

### 4 One-point Subspace and Roth cutoff

[conjecture] **Target.** Let $K$ have degree $d$, $r\ge2$, $n\ge0$, $T$ a finite set of finite places, and choose at each infinite place and each $v\in T$ an independent frame of $r$ rows from the same $R$ forms $L$. For $0\ne x\in K^r$ let $P(x)$ be the product over these frames of $|L_i(x)|_v/\|x\|_{v,\max}$, using local multiplicities as in the release. Suppose $P(x)\le\exp(-(r+1/(n+1))d\,h(x))$ and $h(x)>\mathrm{singleBound}(r,R,d,n)(1+h(L)+\log|D_K|+\sum_{v\in T}\log Nv)$. Construct a proper $K$-subspace $U\ni x$ with $h_2(U)\le4^r(r+1)^2(1+\mathrm{listHeight}(L))$. [B06](10-verified-building-blocks.md#b06-exterior-filtration-and-a-small-hyperplane) then gives the released annihilator. For the Roth specialization explain the sharper exponent on the degree logarithm in its own cutoff. One large point must determine the weights or give the exceptional relation. T03, T06, T07 test that step. *Astra R3 61–65* *(private archive)* *Astra R3 121–123* *(private archive)* [EffectiveSubspace.lean 50–68](../../statements_only/statements_only/EffectiveSubspace.lean#L50-L68) [EffectiveRoth.lean 12–22](../../statements_only/statements_only/EffectiveRoth.lean#L12-L22)

[derived] **First rejection.** At rank two, for coprime $(p,q)$ every annihilator has height $\log\max(|p|,|q|)$. Returning the orthogonal complement of the point cannot improve this independent of the forms. The example checks the cofactor and the numerical exponent; it is a control on the extraction, without assuming a violating input exists. *Sol, filtration/cofactors 28–58* *(private archive)* *Astra R3 61–63* *(private archive)*

~~~python
from math import comb, gcd
from sympy import Matrix
p, q = 239, 169
assert gcd(p,q) == 1 and max(abs(q),abs(-p)) == 239
cols = Matrix([[1,2],[1,0],[0,3]])
y = cols[:,0].cross(cols[:,1])
x = cols*Matrix([p,q])
assert y != Matrix.zeros(3,1) and y.dot(x) == 0
assert max(map(abs,y))**2 <= sum(c*c for c in y)  # local Plücker norm
assert all(j*(comb(r,j)-1)**2 <= 4**r for r in range(2,51) for j in range(1,r+1))
~~~

### 5 A reduced equivariant index on the critical line

[derived] **Target-3B as a free choice of bulk is retired.** The Pythagorean identity and contraction of projection give no slack, even when the limiting bulk ratio is one. [conjecture] Keep the #5 index route only with a genuinely independent dimension, trace or zeros-to-jets calculation. Test $\operatorname{ord}R\le\operatorname{ord}J$ against both $\Theta$ and $\Xi$. An oriented full-group identity would also bear on #3. [Bulk no-reduction](../../attacks/wave-01/front3_fable.md#L211-L226) · [Obstruction monoid](../../attacks/wave-01/front3_fable.md#L60-L83) · [Coefficient-to-spectral lift](../../attacks/wave-01/front3_fable.md#L243-L259)

[derived] **First rejection.** Any putative index testing only proper subgroups accepts the restrictions of $\Theta$. Use the full class-size inner product and convolution eigenvalue below. A candidate returning positive on this input, or identifying the inverse determinant with $L$ up to a unit, has the wrong sign. *Pro continuation 2 120–130* *(private archive)* *Astra R3 37–41* *(private archive)*

~~~python
from sympy import sqrt, simplify
phi = (1+sqrt(5))/2
sizes = (1,15,20,12,12)
chi = (3,-1,0,phi,1-phi)
conjugate = (3,-1,0,1-phi,phi)
four = (4,0,1,-1,-1)
theta = tuple(-x+y+z for x,y,z in zip(chi,conjugate,four))
mult = simplify(sum(s*x*t for s,x,t in zip(sizes,chi,theta))/60)
assert mult == -1 and 60*(60*mult/3) == -1200
~~~

### 6 Marked degeneration at one embedding

[conjecture] **Target.** For the projective high-point branch, use the site of `SpecialWith` on $(1,y_i/y_b,\theta)$ to produce, at the prescribed $\sigma$, a witness $W$ through $\sigma(y)$ with $\sigma(y)$ in the $\mathbb Q(\sigma\theta)$-Zariski closure of endpoints of distinct projective zero-distance pairs. For the `NoEntireCurve` disjunct produce an entire curve somewhere. On a resolution include the singular exceptional divisor. For the log version preserve the original common boundary count and both coefficients $A_{21}(g+5)$, $A_{21}(g+[F:\mathbb Q]+5)$. [B02](10-verified-building-blocks.md#b02-bounded-hull-and-relation-preserving-tangent) handles relation selection; [B12](10-verified-building-blocks.md#b12-algebraic-greengriffithslang-over-the-complex-numbers) gives the separate algebraic direction. T07 and T08 constrain the site and its specialization. The compact Qin–Tian claim supplies neither arbitrary modulo-$\Delta$ degeneration nor the log count. *Astra R3 51–59* *(private archive)* *Astra on Fable, 04:22 38–50* *(private archive)*

[derived] **First rejection.** Keep the supplied bounded annihilator: the primitive quadratic factor below exceeds its mass budget. A harmless constant boundary in an affine chart can acquire a vertical zero when homogenization multiplies by that chart coordinate. Evaluate both presentations mod $2$ at $(2,1)$ and test the slot cost at $M=g$. *Astra on Fable, 04:22 9–11* *(private archive)* *Astra on Fable, 04:22 42–48* *(private archive)* [BombieriLangHeights.lean 197–209](../../statements_only/statements_only/BombieriLangHeights.lean#L197-L209)

~~~python
from sympy import Poly, symbols
t = symbols("t")
p = Poly(3*t*t+4*t+4,t)
assert sum(map(abs,p.all_coeffs())) == 11
assert sum(map(abs,(p*Poly(t-1,t)).all_coeffs())) == 8
assert 1 % 2 != 0 and 2 % 2 == 0
g, M, r, N = 3, 3, 0, 0
assert M+r+N <= g < M+r+(N+1)  # adjoining the constant boundary uses one slot
~~~

### 7 Match the verified plane octic and classify the remaining orbits

[derived] [computed] **Known survivor.** Fable’s $E_\lambda$ and its sextic companion certify the failures at $N=8$ and $N=6$. For the $d=1$ search use the marked normalization $E_\lambda/G_4\colon Y^2=X(X^2+3X+4)$, $j=432/7$. Its four hyperflexes are $O$, $P=(-2,2i)$, $2P=(0,0)$ and $-P$. This identifies the cyclic order-four contact orbit inside $E[8]$. The source $j(E_\lambda)=2\cdot177^3/7^4$ and intermediate $j(E_\lambda/G_2)=740{,}772/49$ label different curves. [B13 and exact quotient calculation](10-verified-building-blocks.md#b13-four-powers-at-five-six-seven-and-eight) · *Fable R2 §5.1* *(private archive)* · [Run the SymPy certificate](../tools/check_elliptic_quartics.py)

[derived] [inferred] In Fable’s `LevelSeven` to `PlaneOctic` architecture, $7K_{\mathbb P^2}+6D=\mathcal O(3)$ supplies forms regular at every contact of order at least seven. A uniform exceptional set for this step must contain the octic. On its normalization the four marks have order $N/\gcd(N,8)$, equal to one at eight and at least two for every other $N\ge7$. Their positive orbifold canonical degree in the latter cases motivates the proposed final curve inequality. The full exceptional locus and arithmetic proof remain open. [Diophantine engine](03-diophantine-engine.md#four-terms-the-septic-and-the-octic) · *Fable R2 §5.1* *(private archive)*

[conjecture] **Target.** Match $E_\lambda/G_4$, with its ordered contact lines, to its exact labeled monodromy class among the **72 dessins** of passport $(7,1,1)^3$ and to the corresponding class among the **19 torsion orbits**. Use $u=y_0/y_3$, $v=y_2/y_3$ and $w=-y_1/y_3$, so $u+v+w=1$ and $\beta=-du/dv$. Record a permutation triple up to simultaneous conjugacy, a branch labeling and explicit $E[8]$ coordinates for the marks. Then determine whether **any other non-isomorphic orbit survives**. For each candidate take $P_1=0$ and compute the group sum $B$ of a full fibre. Require $P_4=B$ distinct from the three ramification centers, $8P_i=0$, $2\sum P_i=0$, exact differentials and rank three for the four sections with divisors $8P_i$ with all relation coefficients nonzero and no cancelling pair. Account for relabelings of the known example. Higher-degree divisors require a separate argument. *Pro’s Belyi reduction* *(private archive)* · *Astra’s torsion filter* *(private archive)* · *Fable’s exceptional-set prediction* *(private archive)*

[computed] **First check.** Reproduce the necessary torsion filter and locate the cyclic contact quartet. The 2,487 unordered triples give 19 orbits under change of symplectic basis and rechoosing the origin, while the 72 dessins retain their branch labels. A torsion orbit alone does not identify a labeled dessin. *Astra R3* *(private archive)* · *Fable’s marked quotient* *(private archive)*

~~~python
from itertools import combinations, product
marks = [p for p in product(range(8),repeat=2) if p != (0,0)]
kept = {s for s in combinations(marks,3) if all(2*sum(col)%8==0 for col in zip(*s))}
assert len(kept) == 2487
def neighbors(s):
    for action in (lambda x,y: ((x+y)%8,y), lambda x,y: ((-y)%8,x)):
        yield tuple(sorted(action(*p) for p in s))
    points = ((0,0),) + s
    for a,b in s:
        yield tuple(sorted(((x-a)%8,(y-b)%8) for x,y in points if (x,y)!=(a,b)))
reference = ((2,0), (4,0), (6,0))
assert reference in kept
unseen = kept.copy()
orbits = 0
cyclic_orbit = set()
while unseen:
    stack = [unseen.pop()]
    orbit = set(stack)
    orbits += 1
    while stack:
        for nxt in neighbors(stack.pop()):
            assert nxt in kept
            if nxt in unseen:
                unseen.remove(nxt)
                orbit.add(nxt)
                stack.append(nxt)
    if reference in orbit:
        cyclic_orbit = orbit
cyclic_quartets = {tuple(sorted(((k*x)%8,(k*y)%8) for k in (1,2,3)))
                  for x,y in marks if 4*x%8 == 4*y%8 == 0 and (2*x%8 or 2*y%8)}
assert orbits == 19 and cyclic_orbit == cyclic_quartets and len(cyclic_orbit) == 6
~~~

### 8 CM torsion as an independent strength test

[conjecture] **Target.** For a proposed proof of `TorsionCM` from a height or lattice comparison, specialize it to the twisted CM family in [B11](10-verified-building-blocks.md#b11-cm-torsion-implies-an-effective-class-number-bound). Derive $p\le(2Ch)^C$ uniformly in primes $p\equiv3\bmod4$ from the proposed inputs **before** invoking the torsion bound it is meant to prove. Alternatively isolate a stated necessary intermediate inequality and exhibit a family falsifying it. T06 and T10 discriminate a genuine degree-sensitive comparison from a scalar height gap. The elementary twist already provides the lower side of the torsion count. *Astra on Fable, 04:22 13–21* *(private archive)* *Carbon on Fable, 04:22 76–87* *(private archive)* *Astra R3 99–103* *(private archive)*

[derived] **First rejection.** The character identity below tests all possible nonzero character values for several ramified primes. To test a proposed $h(x)\ge c>0$ on CM scalars, use the $m$th roots of $(3+4i)/5$ as $m$ grows. Finite height computations cannot certify the uniform torsion upper bound. *Astra on Fable, 04:22 15–21* *(private archive)* *Astra R3 99–103* *(private archive)*

~~~python
for p in (3,7,11,19,23,31):
    for a in range(1,p):
        eta = pow(a,(p-1)//2,p)
        assert eta in (1,p-1)
        assert a*eta%p == pow(a*a,(p+1)//4,p)
~~~

## Wave 2 priority

[inferred] **1 · #2, Axiom D.** Count the exponent of the selected projector quotient. The small control at level 510 has exponent 128 and order $128^2$. The proof target is a conductor-scale upper bound on an explicit infinite family, with each use of local saturation and each odd factor visible. [Local proof brief](12-stage-b-plan-review.md#three-next-local-proofs-or-experiments) · [Hecke lattice and deep fixtures](../../attacks/wave-01/front2_fable.md#L258-L282)

[inferred] **2 · #1 with #4, Proposition H versus Theorem W.** On the close cubic, require a single primitive comparison with extra rank at one marked point, at a separately bounded denominator and Minkowski norm. Carry a uniform multiplicity estimate from that map to the actual Roth or Subspace cutoff. Refining the scalar LP remains a calibration problem. [Cubic tests](../../attacks/wave-01/webui_audit_01_04_astra.md#L160-L164) · [Effective cutoff](../../statements_only/statements_only/EffectiveRoth.lean#L12-L20)

[inferred] **3 · #3 with #5, Target-3C.** Seek a section map mixing distinct divisors whose external multiplicity and projected moment give a sign-sensitive contraction. A separately priced global index could serve this role. Both bad-character patterns and all three formal countermodels constrain it. [Operator requirements](../../attacks/wave-01/webui_audit_01_04_astra.md#L138-L146) · [Controls](../../attacks/wave-01/front3_fable.md#L311-L331)

[inferred] **#6, #7, #8 remain active.** Derive the marked bad locus at the specified embedding with the right log boundary (#6). Identify the marked $j=432/7$ dessin and classify the surviving degree-one contact orbits (#7). Prove the CM-relative torsion-degree lemma with the row-six exponent (#8). Each supplies a different test of the reach of a common arithmetic theorem. [Marked quantifiers](../../statements_only/statements_only/BombieriLangHeights.lean#L317-L376) · [Octic target](../../statements_only/statements_only/FourTermEquation.lean#L19-L32) · [CM bound](../../statements_only/statements_only/TorsionConjecture.lean#L68-L86)

See also [Verified building blocks](10-verified-building-blocks.md) · [Executive synthesis](00-executive-synthesis.md) · [Open chasms](07-open-problems-and-chasms.md) · [Stage-B plan review](12-stage-b-plan-review.md)
