# Wave 20 · Sparring 2 — full hyperelliptic moduli and the limits of pluriform spectra

**Lane 3.** Follow-up to the [first report](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md), SHA-256 `1ad8b81a900638b38fea3d0e0d5cc928ae799d31a82220c59f4bb517c64427b9`, research baseline `b29ce42dd2027cff1ba1e4ce26c8e29f76f511b0`. *Statement archive* *(private archive)*, 346,624 bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Citations `Name.lean:lines` refer to the unextracted member `statements_only/Name.lean`. Mathematical proofs and [finite checks](astra63_w20_spar2_moduli_transport_and_rw_check.py) are separate; no formal-proof claim.

* **The proposed moduli wall is false.** Five fixed marks are needed for a particular one-step construction, not for étale correspondences. Even with no cross-ratio fixed, one can reach a fixed genus-two curve in left degree at most **144**, or the smooth rationally defined plane quartic $W^4=X^3+1$ in degree at most **288**. The latter gives a literal coefficient-preserving all-degrees Mordell reduction for every squarefree model $y^2=f(t)$ of degree at least five, not just the two displayed quintics.
* **Tensor degree is not arbitrary tame precision.** In the ternary class below the *entire* base-field sequence is equivalent, with the structural ranks known, to the two quadratic-product spectra at tame indices 1 and 2. The old Swan 26/38 pair survives **every** tensor degree over the base. Over a quadratic extension degree four first separates it.
* **Two unmarked wild orbits defeat even all tame indices and all tensor degrees together.** One pair has Swan **40 vs 52**, Artin **50 vs 62**, on the same metric tree. Another keeps even the two centre orbits at their respective positions, yet has different positive slopes. For one transitive tree the required tame index grows exponentially with depth. At 2, unit twists defeat the full test even with nonabelian wild inertia.

## List B — theorems, conditional arrows and exact certificates

### B1. Where the five-mark obstruction actually ends

**Prior art, not a novelty claim.** Bogomolov–Tschinkel, *Unramified correspondences*, arXiv:math/0202223, Proposition 1.8 and §4, already refute the generic obstruction in characteristic zero. Their *On curve correspondences*, Proposition 3.8 and Remark 3.10 on pp. 8–9, gives a tower of total degree 648 to a fixed target and explicitly discusses arithmetic transfer. Below I give the maps, a different final stage with two smaller left-degree budgets, the places one must charge, and the comparison with the printed constants. No claim of optimality for 8, 144 or 288. Normalization of fibre products is understood, and for a disconnected finite cover one takes any connected geometric component. All arrows between curves are finite nonconstant maps of smooth completions.

#### B1.1. The restricted wall

Let $C\to\mathbb P^1$ be hyperelliptic of genus $g\ge2$ in characteristic zero. A fixed cover $D\to\mathbb P^1$ pulled back **directly along this map in this coordinate** gives an étale full pullback over $C$ exactly if every branch index divides the index at every point of $C$ above that value. The normalized local index is $b/\gcd(b,a)$ for indices $b$ on $D$ and $a$ on $C$, by factoring the two local powers. Thus only indices 1 and 2 are allowed, over fixed branch marks. For $r$ such marks and degree $n$,
\[
                   2g_D-2\le n(-2+r/2).
\]
Four do not suffice, even for non-Galois $D$ in this direct construction. With five, take a connected Klein-four cover with inertia columns of multiplicities $3,1,1$ at those marks. The columns sum to zero, the genus is two and the moving double cover has another branch point, hence is disjoint from the Klein-four field. This bound is sharp. For a purported individual component the same obstruction holds: either the quadratic field is disjoint, or it is contained in the fixed field and its branch locus cannot vary (finitely many subextensions).

After dividing by projectivities, prescribing five labels leaves $(2g+2)-5=2g-3$ free, versus the full $2g-1$. For genus two the [first report, B2.1](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L143-L163) also rules out **any** left degree at most four when only four or three labels are fixed generically. Indeed freeze all but one moving variable as constants in that proof. Its four vanishing cycles still span, and its only degree-four survivor uses a Klein-four configuration on the other five labels. If the target is fixed over the original constants, those configurations up to projectivity are finite by finiteness of its automorphism group. The other moving label varies in a cross-ratio with three constant marks, a contradiction. This is a small-degree result, not an obstruction at all degrees. It does not exclude fixed Jacobian factors on étale covers.

#### B1.2. The elliptic step and the fixed quartic

Pick **any** five distinct branch marks. Normalize so they are $0,1,\infty,\lambda,b$; neither $\lambda$ nor $b$ need be constant. Use
\[
 E:\ y_E^2=x(x-1)(x-\lambda),\qquad p\in E\text{ over }x,\quad P\in E\text{ over }b.
\]
The lift to $p$ is étale of degree two over $C$; its projection to $E$ has index two over $P$ (also over $-P$). Solve $[3]Q=p-P$. This is an étale step of degree nine. Every point over $Q\in E[3]$ has index two for the map to $E_Q$, since $[3]$ is étale. The four **nonzero** 3-torsion abscissae are the roots of
\[
 \Psi(X)=3X^4-4(1+\lambda)X^3+6\lambda X^2-\lambda^2 .              \tag{1}
\]
Indeed duplication has the same abscissa there. Its discriminant is $-2^8 3^3\lambda^4(\lambda-1)^4$. The binary quartic invariant $12ae-3bd+c^2$ in ordinary coefficient order is zero. This is the equianharmonic configuration: under a linear substitution the invariant multiplies by the fourth power of the determinant (check diagonal, swap and shear); on $0,1,t,\infty$ it is $t^2-t+1$. Interchanging the first two marks exchanges the two possible roots. Thus a projectivity $L$ takes the four abscissae to the branch set of
\[
                    E_0:\ Y^2=X^3+1
\]
(infinity and the three roots of $X^3+1$). Choose $R\in E_0$ over $L(x(Q))$. This degree-two step is étale after normalization: every inverse image of the four branch values had even index, because $E\to\mathbb P^1$ is unramified at nonzero 3-torsion.

There is a **spare** even fibre. Over $L(\infty)$ the only $Q$ is the origin, and the index before lifting to $R$ is $2\cdot2=4$. The two points over $L(\infty)$ on $E_0$ are unramified for its double projection. Fix one, $R_0$. The map to $R-R_0$ has all indices even above the origin. Now solve
\[
               [2]S=R-R_0,\qquad W^2=Y(S).
\]
The first step is étale of degree four. The divisor of $Y$ on $E_0$ has the three simple finite zeros and a triple pole at the origin. Every point of $E_0[2]$ is covered with even index, so the final step is also étale. The target is
\[
             D_8:\quad W^4=X^3+1,\qquad X=X(S).                       \tag{2}
\]
It is smooth of genus three: the plane equation is $W^4-X^3Z-Z^4=0$, with nonzero $Z$-derivative at its unique point at infinity and no affine singularity. Every chosen component surjects since at each step the projection to the next curve is finite and cannot be constant. The left degree is at most $2\cdot9\cdot2\cdot4\cdot2=288$. This is not a fixed Belyi map on $C$ and not a correspondence of degree 288 on the right.

#### B1.3. Degrees 144 and 8; the two families in the question

The last degree-eight piece can be replaced by a fixed genus-two degree-four piece. For $A=6,B=-3$ use $E':s^2=t(t^2+At+B)$ and
\[
            X=(t+A+B/t)/4-1,\qquad Y=s(1-B/t^2)/8.
\]
Substitution gives $E_0$. This is a degree-two isogeny with kernel $O,(0,0)$ (the two poles); there is no ramification. Choose a constant $h$ with $(h^2-A)^2=4B$. Adjoin $W^2=s/t-h$. This function has simple poles at the two kernel points and an even zero, since $t^2+(A-h^2)t+B$ has one double root and $h\ne0$. Hence the double cover has genus two and the composite is branched only over the origin, of index two there. Pull back along $R-R_0$. This gives the asserted **144**. A fixed plane model follows by cancelling squares in the quadratic discriminant for $t$:
\[
                 (W^2+2h)V^2=W^4+2hW^2+2h^2-2A .                   \tag{3}
\]
The field needed for $h$ is fixed. In particular the **three-parameter family**, with $\lambda$ the fourth and $\mu$ the fifth label, has bounded-degree étale transport to a fixed hyperbolic curve.

For the **two-parameter family** with $0,1,2,\infty$ already fixed, use $p$ on $E_-:Y^2=X^3-X$, $X=x-1$. Take $P$ over one of the remaining branch labels. The map to $p-P$ already has the required even origin fibre. Skip the 3-division and equianharmonic steps. The same isogeny formula with $A=0,B=4$ and **no** subtraction of 1 gives $E_-$; take $h=2$. This gives left degree at most **8** and fixed $(W^2+4)V^2=W^4+4W^2+8$. Alternatively the degree-16 version targets $W^4=X^3-X$. The elliptic factor is useful precisely because the translation uses a moving ramification point. A monodromy argument killing the constant part of the original Jacobian does not kill this factor of the covering Jacobian.

**Boundary verdict.** In the stated hyperelliptic problem there is no missing geometric dimension: the whole $\mathcal H_g$ of dimension $2g-1$ works, in particular all of $\mathcal M_2$. The same proof needs only a map to the line with **five distinct everywhere-even fibres**, not necessarily a double cover. This last sufficient condition is not a characterization of arbitrary curves outside the hyperelliptic locus. Nor does one étale correspondence assert that every finite étale cover admits such a morphism.

### B2. What the point field costs

Use absolute log heights, $d=[K:\mathbb Q]$, $R_K=\log|D_K|/d$, $L_d=1+\log d$. Consider every squarefree degree-$n$ affine model
\[
             A y^2=\sum_{i=0}^n B_i t^i,\qquad n\ge5,\quad A B_n\ne0,
             \qquad h(A),h(B_i)\le H .                            \tag{4}
\]
Arbitrary common rescaling is allowed. Take $U=H+1$. For **every** $K$-point there is a point of (2) over a field $M$ satisfying
\[
 [M:K]\le N_n=2^{18} n!,\qquad R_M\le R_K+64n^3 U,\qquad
 \max(h(t),h(y))\le 2^{120} n^5\big(U+h(X)\big).                    \tag{5}
\]
The last inequality concerns affine original points, and $h(\infty)=0$ on a projective line. These deliberately round constants avoid assumptions about a field of definition for a chosen connected component.

#### B2.1. The good-prime verification, including collisions with the spare fibre

Write $f=\sum (B_i/A)t^i$. First split $f$ (degree at most $n!$) and use five finite roots, mapping the third to infinity. Allow primes over 6, coefficient poles, zeros of the leading coefficient and zeros of $\operatorname{disc}f$. Outside this set the roots are integral with distinct reductions and their splitting field is unramified. The normalizing projectivity is integral with unit determinant up to a unit. The original hyperelliptic double cover has good reduction there, and at a nonbranch point every positive intersection multiplicity with one of the five marked sections in the normalized line is even. Indeed the other factors and the leading scalar are units in that local chart. This includes the infinity chart; one can also use disjointness of the sections and the simple local equation of a double cover. Original branch points are bounded directly by the root estimate below and can use the point at infinity of (2).

For a nonbranch point the steps of B1.2 at these primes cost **no ramification**, not just bounded index:

1. $p$ is obtained by a square root with even orders, and $P$ by a unit square root. If the normalized $x$ is infinite it is a branch point already excluded. $[3]$ is finite étale on the good elliptic model. Split (1) and $X^3+1$ by unramified extensions. Their branch sections are disjoint, so $L$ and $L^{-1}$ extend to projectivities over the valuation ring. $L(\infty)$ avoids the four branch sections, so $R_0$ costs at most an unramified quadratic.
2. A collision of $x(Q)$ with a nonzero 3-torsion abscissa means $p$ meets $P$ in reduction. The contact order on the elliptic curve is the order of $x-b$, even, since $P$ is not 2-torsion and $[3]$ and translation preserve contact. The abscissa is étale at the nonzero 3-torsion section. Thus the radical defining $R$ has even order (also at a pole of its abscissa).
3. If $R$ meets $R_0$, then $Q$ meets the origin, and the contact order is twice the contact of $Q$ with the origin, since the abscissa there has a double pole and $R_0$ is not 2-torsion. It is even. The $[2]$ step is étale and contact with any 2-torsion point is therefore even. This proves the final assertion for $W$. Exact equalities with one of these special sections would force $x=b$ and were already handled.

The degree factors after splitting $f$ are bounded by $2,2,9,24,2,2,2,4,2$ for $p,P,Q$, the two branch splitting fields, $R_0,R,S,W$ respectively. They multiply to $288\cdot24\cdot2\cdot2\cdot2<2^{18}$. The normalized ramification proof is on the tower of **points**; no descent of a global connected component to $K$ is required.

The total normalized log norm of the allowed primes is at most $32n^3 U$: each coefficient height is at most $2H$, each root has height at most $2(n+1)H+\log2\le4nU$ by the local root bound, and the discriminant product gives height at most $16n^3 U$. The different in a local extension of index $e'$ has exponent divided by $e'$ at most $1-1/e'+\operatorname{ord}_{K_v}(e')$ by an Eisenstein derivative after the unramified part. The first term charges each allowed prime at most once. Every prime dividing $e'$ is at most $\max(n,24)$ by the tower, even without normality. The second term, summed with local weights, costs at most $\max(n,24)\log N_n\le20n^3$. This proves the field bounds in (5). For a labelled quintic one can omit the $n!$ and simply charge 2, 3 and the poles and pairwise collisions of the marks. In particular the cost is linear in the parameter heights and has **no term in the point height**.

#### B2.2. Heights back down and the literal coefficient

Here are details to reproduce the slack in (5). Set $B_*=2^{24}n^3U$. The normalizing map sends three finite roots $a,c,d_0$ to $0,1,\infty$ by $(z-a)(c-d_0)/((z-d_0)(c-a))$. Thus the remaining normalized marks have heights at most $64nU$. Equation (1) gives heights at most $16(1+h(\lambda))$ for its roots. $L$ is a composition of a three-point normalization and an inverse of one, allowing a point at infinity. Evaluating the two linear forms, or using the displayed formula and its inverse, gives for $L^{\pm1}$ and the original normalizations $h(\text{image})\le4h(\text{input})+B_*$. In particular $h(X(R_0))\le B_*$. For example a single three-point normalization at marks of height $D$ and its inverse each cost at most $2h(z)+10(D+1)$, with poles or infinite arguments evaluated projectively.

On either elliptic equation the abscissa of a sum has height at most $2^8(h_1+h_2+B_*)$ for input abscissa heights $h_i$. Indeed an ordinate costs at most $2h_i+2B_*$ by the cubic, and the slope is a quotient of two differences, or $f'(x)/(2y)$ for doubling. The output abscissa is the squared slope minus the quadratic coefficient and the two inputs; the origin and vertical pairs satisfy the bound directly. Starting from $S$, use two operations for $[2]S+R_0$, then $L^{-1}$, three operations for $[3]Q+P$, and the inverse original normalization. Actual point signs in the tower suffice; no rational inverse to an isogeny is required. Finally $2h(y)\le nh(t)+2(n+1)H+\log(n+1)$. These estimates give (5), also when $S$ is the origin.

**Printed reduction.** Write $a_*=2^{420}, b_*=2^{55}$. In `EffectiveMordellSharp.lean:53–66,100–105,115–122` assume only the `AllDegrees.Mordell` conclusion on **one fixed (2)**, at degree four, height budget zero, for its $X$-coordinate over the supporting fields. Smoothness, geometric integrality and Riemann–Roch on the genus-three quartic verify `HasLargeHeight`; irreducibility also follows by Eisenstein at a simple root of $X^3+1$. Then
\[
         h(X)\le 4^{a_*}(R_M+L_{[M:\mathbb Q]}^{b_*}).
\]
For $n\ge5$, $\log N_n\le4n^2$ and $L_{[M:\mathbb Q]}\le n^4 L_d$. Inserting (5) bounds both original heights by
\[
 4^{a_*} n^{200+12b_*}(H+R_K+L_d^{b_*})
 \le n^{a_*}(H+R_K+L_d^{b_*}),                                     \tag{6}
\]
since $(n/4)^8\ge n$ and $a_*>8(200+12b_*)$. This proves the **literal** all-degree Mordell coefficient for (4), hence also for any allowed larger degree parameter. The same reasoning would allow a fixed-curve coefficient up to $5^{a_*}/5^{200+12b_*}$ in place of $4^{a_*}$. No degree-four budget for arbitrary birational re-embeddings is claimed. The special smooth-plane or superelliptic clauses (`:22–26,73–83`) on (2) give computable bounds linear in $H,R_K$ at fixed $n,d$, but different dependence on degree. Solely bounding $D_8(K)$ is not the hypothesis.

#### B2.3. Two other receivers

**Field abc.** On (2) put $z=-X^3$, so $1-z=W^4$. At zeros the orders are multiples of 3 and 4 respectively, and at poles multiples of 12. Charging positive and negative parts of principal divisors gives $\operatorname{rad}(z)\le h(z)/3+h(1-z)/4+h(z)/12\le 2h(z)/3+(\log2)/4$. At index 2 the fixed-degree sharp clause of `AbcInequalityFields.lean:17–21,45–47,68,76–85` therefore gives
\[
             h(z)\le12R_M+9C_{[M:\mathbb Q]}+3\log2,
 \qquad C_D=2^{2^{((D+3)!)^{160}\,16}}.
\]
Use $h(X)=h(z)/3$; the exceptional $z=0,1,\infty$ are harmless. The last all-degree clause replaces the first two terms by $9\operatorname{tower}(2,2^{16}\cdot4)(R_M+L_{[M:\mathbb Q]}^{2^{2^{13}\cdot4}})$. Its log-degree power is **not** $2^{55}$.

**Explicit Vojta.** In `VojtaConjecture.lean:22–29,75–85,150–186,218–238,252–262,274–278,294–345,375–386` take (2) over the rationals with canonical and big divisor $4\infty$, zero boundary. The form $dX/W^3$ has divisor $4\infty$ by orders $-4,-3$ of $X,W$ there and smoothness at finite branch points. Use charts $(X,W)$ and $(u,v)=(1/X,W/X)$, $v^4=u+u^4$, covering the plane model. Local equations are $1,u$ respectively, sections $1,X$ at $m=1$. All algebraic dependencies over $X$ have size 16 or less, including $(X^3+1)^3(1/W^3)^4=1$. As in [the first report](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L230-L241), $\log^+\|X\|_w$ has chart errors bounded by the log coordinate bound, so the factorial modulus works. With $G=\texttt{fiveExponentials}(16)$, $N=G!$, $B=\texttt{threeFold}(16+N_n d,2)$ and $\epsilon=1/2$, the first explicit branch gives
\[
 h(X)\le\max\{\max(G,B)\log2,\ 2(R_M+B+(17/2)\log N+2\log2)\}.
\]
Indeed outside the chart boundaries every exceptional point is a root in $X$ of a nonzero integer polynomial of coefficient sum at most $2^{\max(G,B)}$, so its height is covered by the first term. These are separate computable transfers to (4), not unconditional height bounds or replacements for (6) at its printed degree dependence.

### B3. The ramified triangle control: genuine leakage, not a moduli barrier

On the normalized line take $z^n=x, w^n=x-1$, $n\ge4$ (here $n$ is the Fermat exponent). This fixed target has genus $(n-1)(n-2)/2$. The Kummer cover has degree $n^2$ over the geometric line and inertia $n$ at the three marks. Its pullback to $C$ is connected because the hyperelliptic quadratic extension branches elsewhere. **The pullback, not the Fermat curve, also branches over the other hyperelliptic marks as a cover of the line.** Over $C$ the residual index at the three Weierstrass points is $n/\gcd(n,2)$. Thus the triangle alone does not do the job.

For $x\ne0,1,\infty$ put $M=K(z,w)$. At every prime away from $n$ the exact ramification index is
\[
              e_v=n/\gcd(n,\operatorname{ord}_v x,\operatorname{ord}_v(x-1)).
\]
Indeed adjoining roots of unity and roots of units is unramified, and the remaining value-group index is the displayed integer. The local log root discriminant increment is $(1-1/e_v)\log N v/d$. In particular **not every divisor prime ramifies**. Away from bad model primes as well, the relevant positive contact order $a$ at $0,1,\infty$ is even. The exact maximum of $(1-\gcd(n,a)/n)/a$ on positive even $a$ is $(1-\gcd(n,2)/n)/2$, attained at 2. The sum of the three contact heights is bounded by $3h(x)+\log2$. Thus the leading coefficient of $h(x)$ in this support estimate is
\[
                         c_n=\tfrac32(1-\gcd(n,2)/n).                \tag{7}
\]
The remaining cost is bounded by model support plus a computable $n$-constant, by the different bound above. For example for $n=4$ the coefficient is $3/4$, not zero. Multiplying by the huge printed height constant and the coordinate degree cannot absorb this. Even the canonical degree ratio of the Fermat map, $(2g-2)/n^2=1-3/n$, is strictly smaller than (7); this scalar comparison alone is not a Vojta absorption argument.

**Sharpness of (7) for bounded-degree variable point fields.** Fix a smooth rational hyperelliptic model with the three branch marks. Take integers $a=2s+1, b=5s+1$ and
\[
             x=\left(\frac{2ab}{a^2+b^2}\right)^2,\qquad
             1-x=\left(\frac{a^2-b^2}{a^2+b^2}\right)^2 .
\]
Let $K=\mathbb Q(\sqrt{f(x)})$ for this fixed equation. Outside a fixed finite set the factors $a,b,a-b,a+b,a^2+b^2$ are pairwise coprime on evaluation (nonzero pairwise resultants). Infinitely many $s$ have their product squarefree outside that set. To see this, include the primes of the leading coefficients and polynomial discriminant, all small primes, $2n$ and bad model primes in the set. Hold the valuations there fixed by a progression about one nonzero evaluation. Elsewhere at most six classes modulo $p^2$ are forbidden, by simple-root lifting. The finite sieve has a positive limiting density product. For $s\le T$ a missed square divisor must divide one of the linear or quadratic factors separately, so $p\ll T$; the tail beyond $P$ costs $O(T/P+\pi(cT))$ by the root bound, negligible in upper density as $P\to\infty$. This proves the assertion.

Then $h(x)=4\log s+O(1)$ and the good radical weight is $6\log s+O(1)$. Each such prime has contact exactly two and is unramified in $K$ by the even contact with the original branch point. Hence the increment is $c_n h(x)+O(1)$, including both split and inert primes with their correct normalized weights. This is **not** an infinite sequence of rational points on a fixed hyperbolic curve over a fixed number field, nor a proof excluding a bound in terms of the varying $R_K$. It isolates the precise failure of good-prime étaleness. B1–B2 bypass it rather than bounding the same moving radical by fiat.

### B4. A recursion for the entire pluriform test

**Definitions.** For each finite extension of a 3-adic field use the lattice $L_k$ of rational $k$-canonical forms lying in the stable integral lattice after stable extension. Write $T_k=\operatorname{tors}\operatorname{coker}(\operatorname{Sym}^k L_1\to L_k)$, and keep elementary lengths in the uniformizer units of the field of the test. This is the operation of [Twin A §§08,17](../persistent/twin_a_astra63_cleanroom/LAB_NOTEBOOK.md#L478-L514) and [Lane 3, B1](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L15-L138), not the full canonical ring with its multiplication tensors. The geometric links are `BogomolovMiyaokaYau.lean:154–172,222–248`; `ArtinHolomorphy.lean:27–40` uses inertia invariants, not the following Swan formulas as definitions.

#### B4.1. The input trees and statement

Fix $F/\mathbb Q_3$ of absolute index $e$, write $v(3)=1$, $R=\mathcal O_F$. At a vertex over a field $F_j$ of absolute index $e_j$ choose a cubic with roots $b_i$ satisfying

* the roots form a totally wildly ramified orbit of degree three, with differences of valuation zero and $v(b_i)\ge-1/3$;
* after a best translation $c\in F_j$, $\beta=b_1-c$ has $v(\beta)=-J_j/(3e_j)$ with $1\le J_j\le e_j$, $3\nmid J_j$. Write $H(Z)$ for its monic minimal polynomial.

These are intrinsic for the cubics of the first report with positive jump. The discriminant is a unit so the resolvent extension is unramified. After that step the cubic is cyclic; taking the uniformizer $\beta^u\pi_j^v$ with $-uJ_j+3v=1$, $u=1$ or 2, shows that the break is $J_j$ by the unit-difference test. Best translation and the break scale as stated under any tame extension of index $m$: the value stays outside the base group and becomes numerator $mJ_j$. For constructive examples at any field in the tower use
\[
                  b^3+b+\pi_j^{-J_j}=0.                            \tag{8}
\]
The Newton polygon and the translated quadratic for differences prove both bullets, with $c=0$. Thus every allowable word below is realizable, not merely formal. The next uniformizer can be the one just displayed.

A rooted tree of depth $d$ is built by putting the three positions at $9b_i$, with further coordinates inside each at $9(b_i+T)$, where $T$ runs over the positions of the next tree over $F_{j+1}=F_j(b_i)$. Use conjugate copies on conjugate branches; at depth one just use $9b_i$. The $3^d$ leaves are transitive under wild inertia, and all successive relative depths are 2. Their polynomial is defined by iterated norms. Take one or more such roots in separate residue classes $a_i$ on an exterior chart, translating the leaf configurations by $a_i$. Multiply their monic polynomials by an integral $B(x)$ of unit leading coefficient such that $B(x)\prod_i(x-a_i)$ has squarefree reduction of degree $2b+1$ or $2b+2$, $b\ge1$. Use the smooth completion of $y^2$ equal to that product of $B$ and the leaf polynomials. This includes the previous depth-two pair with $B=1+x^2$. In a word $\mathbf J=(J_0,\ldots,J_{d-1})$ each break is measured **over its predecessor**, not always over $F$.

**Theorem.** After any tame extension of ramification index $m$, put $E=me$. For each word, level $j$ and $1\le n<k$ put $q=3^j$, $i=n\bmod3$ and
\[
  D_{j,n}=(k-n)qE-\max\{0,(k-2n)qE+\lceil i mJ_j/3\rceil\} .          \tag{9}
\]
The spectrum of $T_k$ is the multiset union, omitting zeros, of
\[
            \left\{\left\lfloor\frac{D_{j,n}+h}{q}\right\rfloor:
                             0\le h<q\right\}.                      \tag{10}
\]
The theorem makes no disjointness assumption on the fields of the different trees. In particular it allows strong dependencies between the two orbits. The cap $J_j\le e_j$ and the depth scale are part of this class.

#### B4.2. Stable tests and local ideals

Work at $m=1$; base change then gives the formula. A subtree with $s=3^d=2r+1$ leaves contributes $r=(3^d-1)/2$ to the genus. Indeed each internal vertex has three distinct child directions and one parent direction, all odd; its residual double cover is elliptic. The exterior has genus $b$. After splitting, the unit factors on the intervening annuli become squares and the odd direction gives a single annulus of half length, as in [the first stable-chart calculation](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L45-L57). These components account for the whole genus $g=b+\sum r$. On each annulus a polynomial in the logarithmic differential frame has order the minimum of affine functions plus an affine term, hence no worse interior test. Horizontal regularity, the endpoint tests and normality suffice. In the generic product span write $p(x)(dx/(2y))^k$, $\deg p\le k(g-1)$; all these monomials occur, so intersecting just this span with $L_k$ computes precisely the saturation for torsion. On the exterior the coefficients must be integral.

At one root write $X=x-a$, $Z=X/9-c$. Entering the vertex adds 2 to the order of $dx$ and $s$ to that of $y$, since there are $s$ enclosed roots. Thus form
\[
          f(Z)=3^{-(2r-1)k}p(9(Z+c))                                \tag{11}
\]
where $p$ now denotes the polynomial in $X$. The vertex requires integral coefficients of $f(\beta+T)$, and below it one imposes the child tests in the variable $T$, with exactly the same rule. The other translated roots and exterior factors are units on those charts. Let $I_k\subset R[X]$ be the ideal satisfying all local tests including coefficient integrality before (11). It is an ideal since $X$ stays integral. Products of $I_1$ lie in $I_k$.

We construct a monic distinguished polynomial $D(X)$ of degree $r$ in $I_1$; distinguished means reduction $X^r$. Put $r'=(r-1)/3$, let $D_c(T)$ be the child polynomial over $M=F(\beta)$, and take $D_c=1$ for an empty child. Define
\[
 N(Z)=\prod_{\sigma:M\hookrightarrow\overline F}(\sigma D_c)(Z-\sigma\beta),
 \qquad D(X)=9^r ZN(Z).                                               \tag{12}
\]
Here $N$ has degree $3r'=r-1$. After translation by $\beta$, $N$ is monic integral, and the other two factors are units on the child disc by their distinct residue directions. The unscaled roots of $D$ have positive valuation since $v(c),v(b_i)\ge-1/3$ and the roots of the child polynomial are integral. At (11) the polynomial $D$ becomes $3ZN$; $3Z$ is integral everywhere on this branch. Induction proves $D\in I_1$.

The global quotient is exactly the direct sum of the local $I_k/I_1^k$. Here and below the following polynomial-ideal detail matters. Modulo $D^k$ the image of $I_1^k$ is spanned over the base ring by products of $k$ elements of degree at most $r$ in $I_1$. Absorb polynomial multipliers in one factor; divide a factor by $D$, keeping its remainder in $I_1$. In the term with $D$ instead of that factor absorb the quotient in the next available factor and repeat, discarding multiples of $D^k$. This terminates by the number of remaining factors. For distinct roots their distinguished polynomials in $x-a_i$ are comaximal. Ordinary monic Chinese remaindering modulo $\prod D_i^k$ supplies simultaneous representatives of degree $<k\sum r_i$. Products supported at root $i$ are obtained by multiplying each of its $k$ factors by $\prod_{h\ne i}D_h$, a unit at that root modulo $D_i^k$. Its inverse multiplier can be absorbed before the preceding reduction. The kernel consists of $\prod D_i^k$ times polynomials of degree at most $k(b-1)$, all spanned by products. This proves the direct-sum assertion including the degree cutoffs.

#### B4.3. The descent proof: why higher degrees repeat just two masks

Reduce $p$ modulo $D^k$, so $\deg f<rk$. Divide $f$ by $N^k$ as
\[
                f=f_-+N^k f_+,\qquad \deg f_-<3r'k,\quad \deg f_+<k .
\]
In the empty-child case $f_-=0$. Both parts separately pass the vertex test by monic division in $T$ after $Z=\beta+T$. They also separately pass the exterior test if their sum does. Indeed a polynomial of degree $a$ integral after translation has coefficient at degree $h$ of value at least $-(a-h)/3$. This gives exterior integrality automatically for $f_-$ since (11) requires $v([Z^h]f)\ge 2h-(2r-1)k$. The latter weighted test is unchanged by translation by $c$ since $v(c)>-2$. The weighted Gauss order of $N$ comes from its unique leading term. Thus $f_+$ needs $v([Z^h]f_+)\ge 2h-k$. It contributes no further child test because of $D_c^k$. In particular the high and low saturation conditions separate.

**High summand.** Expand $f_+$ in monic digits $H^u Z^i$, $h=3u+i$, $0\le i<3$. The vertex-integral lattice in each digit requires coefficient order at least $a_i=\lceil iJ_0/3\rceil$ in integral uniformizer units. To see this, divide after translation by the monic integral $H(\beta+T)$ and use the distinct valuation fractions of $1,\beta,\beta^2$ over $F$. Integral evaluation of a degree-two digit is equivalent to integrality of all its translated coefficients. With a threshold of $l$ uniformizer units of $M$, the rule is instead $\lceil(l+iJ_0)/3\rceil$. The exterior test in these digits is unchanged since lower coefficients of $H$ lose at most one third per degree drop, whereas the weight drops by two. The high saturation exponents are therefore $\max(a_i,(2h-k)e)$.

The high products are *exactly* spanned by the monomials $3^h Z^h$ in $f_+$, $0\le h<k$. They are available independently by taking products of $N$ and $3ZN$ in degree one. For necessity take $l$ low factors and $k-l$ high factors of which $v_0$ are $3ZN$. The degree is at most $(r-1)k-l+v_0$, and after removing $3^{v_0}$ they are vertex-integral. Monic division by $N^k$ gives a translated integral quotient of degree at most $v_0-l$. Hence its restored coefficient at $h$ has valuation at least $v_0-(v_0-l-h)/3\ge h$. This includes products with carries from the low part, not only pure high products. Passing between monomials and monic digits preserves these product bounds. Subtraction gives lengths
\[
 h e-\max(a_i,(2h-k)e)=(k-h)e-\max(0,(k-2h)e+a_i),
\]
precisely (9) at level zero, including zero at $h=0$.

**Low summand.** Let $O=\mathcal O_M$. On vertex-integral low polynomials the map
\[
              f_-\longmapsto f_-(\beta+T)\bmod D_c(T)^k              \tag{13}
\]
is an $R$-module isomorphism onto $O[T]/D_c^k$. First reduce modulo $T^{r'k}$ instead. In the $H$-digits the truncated Taylor map is triangular with diagonal evaluation at $\beta$ times powers of $H'(\beta)$, a unit. Evaluation identifies each integral digit with $O$. This isomorphism holds on every filtration step with all translated coefficients in $\mathfrak m_M^l$, by the same fraction argument. Now $D_c^k\equiv T^{r'k}\bmod\mathfrak m_M$. The difference between the two remainder maps strictly raises that filtration: monic long division uses only integral operations and the two divisors agree in reduction. Completeness, or successive lifting, proves (13) even though $M/F$ is ramified. The low saturation thus maps exactly onto $I_{c,k}/D_c^k$.

Under (13) the products map **onto** $I_{c,1}^k/D_c^k$. Containment follows by substitution. For the converse write $N(\beta+T)=D_c U_0$ where $U_0$ is invertible modulo $D_c^k$ (the other centres have unit differences). Generate terms $D_c^j a_1\cdots a_{k-j}$ with $a_i\in I_{c,1}$ and $j<k$. Take $j$ high factors $N$, and use (13) in degree one to choose low factors agreeing modulo $D_c$ with the $a_i$, absorbing $U_0^{-j}$ into one of them. The error after multiplying is in $D_c^{j+1} I_{c,1}^{k-j-1}$: expand the differences factor by factor and use $D_c\in I_{c,1}$. Repeat up to $j=k$. The high part of any product can be removed independently by the pure products already proved available. Thus this is a **direct sum of quotients**, not just equality of lengths. The low quotient is the restriction of scalars of the entire child quotient. Iterating through totally ramified steps of cumulative degree $q$ carries an elementary length $D$ to the $q$ lengths $\lfloor(D+h)/q\rfloor$, $0\le h<q$, by counting uniformizer layers. This proves (9)–(10).

#### B4.4. Tensor degree versus tame degree; the original pair

Let $r_{\rm tot}=\sum_{\rm words}(3^d-1)/2$. Pad $T_2(m)$ by zeros to this rank, where the argument denotes tame **index**, not a power of a form. For each $1\le n<k$ put $b_n=\min(n,k-n)$, and set $i=n\bmod3$ for $2n\le k$, $i=0$ otherwise. Then the $n$-block of $T_k(m)$ is

* $r_{\rm tot}$ copies of $b_n E$ if $i=0$;
* otherwise the padded $T_2(im)$ with $(b_n-i)E$ **added to each length**.

In fact $\lceil 2mJ_j/3\rceil\le qE$ makes the second branch of the maximum disappear above the midpoint, and shifts by $qE$ commute with restriction of scalars. This proves that **all degrees at $m$ carry exactly the information of $T_2(m),T_2(2m)$**, for known rank: $T_3$ appends only $E$'s, $T_4$ appends these and $T_2(2m)$, so multiset subtraction gives the reverse implication. Do not confuse the graded elementary-divisor series with the graded algebra including its structure maps.

Use [the earlier curves A and B](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L102-L137) over $\rho^6=3$, i.e. the depth-two tower with outer and inner cubics $t^3+t+V/3$ and $t^3+t+v_0/3$ respectively. In A use $(V,v_0)=(1+\rho^4+\rho^5,1+\rho^2)$; in B use $(1+\rho^2,1+\rho)$. The words are $(1,10)$ and $(4,7)$. Write $c^{[a]}$ for multiplicity $a$ and $+$ for multiset union.

| index | test | A | B |
|---|---|---|---|
| 1 | $T_2$ | $4,5,5,5$ | same |
| 1 | $T_3$ | $T_2(1)+6^{[4]}$ | same |
| 1 | $T_4$ | $T_3(1)+(9,10,10,11)$ | same |
| 2 | $T_2$ | $9,10,10,11$ | same |
| 2 | $T_3$ | $T_2(2)+12^{[4]}$ | same |
| 2 | $T_4$ | $T_3(2)+(19,19,20,22)$ | $T_3(2)+(18,20,21,21)$ |

Thus **no** tensor degree over the base separates Swan 26 from 38. Over a quadratic extension of ramification index two, **four is the first tensor degree** that does. These statements are checked independently by actual product-coordinate matrices through degree four, not inferred from matching small determinants.

### B5. Identifiability, counterexamples and conductors

#### B5.1. What is recovered in one transitive tree

For one word put $q=3^j$. The $q$ defects $E-\text{length}$ in $T_2(m)$ are
\[
          \left\{\left\lfloor\frac{\lceil mJ_j/3\rceil+h}{q}\right\rfloor:
                       0\le h<q\right\}.                           \tag{14}
\]
They sum to $\lceil mJ_j/3\rceil$ and each differs from $mJ_j/(3q)$ by less than one. For distinct levels the underlying fractions $J_j/3^{j+1}$ are distinct with spacing at least $3^{-d}$ since positive breaks are prime to 3. At $m=3^{d+1}+1$ all lengths are positive; group sorted defects by closing gaps of at most one. Each group is exactly one level, identified by its cardinality $q$. Recover $J_j=\lfloor3\sum\text{defects}/m\rfloor$ in that group. Any larger tame index works as well. This is an inverse for **the tower breaks**, not necessarily for the abstract Galois closure.

At depth two **five** is optimal if one drops the common-ground-coefficients constraint of the first report. At $m=5$ each candidate centre is 2 or 4 modulo 5, and the other three defects have diameter at most one. Two different candidates can be at distance at most two, forcing $5a+2,5a+4$ and the other two entries both $5a+3$. But after removing the smaller the remaining sum is $15a+10$, not an admissible positive $\lceil5J_1/3\rceil$. Inversion is unique. For sharpness take $F=\mathbb Q_3(\sqrt3)$, $B=1+x^2$, the words $(1,5)$ and $(2,4)$, defined explicitly by (8) and the stated uniformizer recursion. The following defects agree:

| tame index | both words |
|---|---|
| 1 | $0,1,1,1$ |
| 2 | $1,1,1,2$ |
| 4 | $2,2,2,3$ |

At index five they differ. This is compatible with the previous quartic theorem: the first word has $5>1$ but $5\not\equiv1\pmod3$. Its child coefficients live over the **parent** field, not the ground field.

**No absolute bound over all depths.** On the same $F$, choose a common prefix of $d-2$ ones followed by $(1,5)$ versus $(2,4)$. For any prescribed bound $B_0$ take $3^{d-2}\ge4B_0/3$. At every index $m\le2B_0$ the last two groups in (14) consist solely of zeros and ones, because their sizes are $3^{d-2}$ and $3^{d-1}$. The total numbers of ones agree: $\lceil m/3\rceil+\lceil5m/3\rceil=\lceil2m/3\rceil+\lceil4m/3\rceil$ by the sum and residue multiset. Thus **every tensor degree at every tame index at most $B_0$ fails simultaneously**. The Swan exponents differ by four, as shown below. In the worst case for this single-tree class the required index grows as $\Theta(3^d)$ even when the whole series is available. The tree size, rather than the absolute base index, drives this lower bound.

#### B5.2. From words to wild slopes

For odd-degree hyperelliptic equations use the augmentation module of the finite branch points modulo 2, and for even degree the even subspace modulo the constant word. For a wild 3-group, taking invariants is exact by averaging, both descriptions remove only trivial factors, and the codimension is the number of branch points minus the number of orbits. The positive ramification image on the 2-adic Tate module is finite and injects on reduction since the congruence kernel is pro-2. Averaging commutes with that reduction. This is also the root calculation underlying Dokchitser–Dokchitser–Maistret–Morgan, *Arithmetic of hyperelliptic curves over local fields*, arXiv:1808.02936, Theorem 11.3. In particular the Swan contribution of one tree is that of its leaf permutation. Its degree-$3^d$ field is the tower field: each leaf determines its branch by separation of distances, and conversely the successive chosen roots determine the leaf. The conductor-discriminant formula and transitivity of the different give
\[
       \operatorname{Sw}(\mathbf J)=\sum_{j=0}^{d-1}2\,3^{d-1-j}J_j .     \tag{15}
\]
Indeed the local different exponents are $2(J_j+1)$, and the tame codimension to subtract is $3^d-1$. In particular the depth-two unrestricted pair gives **16 vs 20**, and the absolute-depth examples keep this difference.

More precisely, work after unramified extension so each tower step is cyclic. This is possible simultaneously by adjoining the residue extensions for the unit resolvents. Let $\psi_J(u)=u+2\max(0,u-J)$, $\phi_J=\psi_J^{-1}$. The upper thresholds on the base are
\[
               u_j=\phi_{J_0}\circ\cdots\circ\phi_{J_{j-1}}(J_j).
\]
Indeed upper numbering on intersection with the subgroup fixing the chosen branch changes by the successive $\psi$'s (Herbrand's subgroup rule). At each step the relative orbit index is three until that step's threshold and one afterwards. By normality the total number of leaf orbits at $u>0$ is therefore $3^{\#\{j:u_j<u\}}$, using left-continuous groups. The increase at a threshold gives its slope multiplicity. This proves recovery of the positive slope multiset for one tree from the decoded word, even when thresholds coincide or are out of order. The full wild image and its labelling are more data than these slopes.

#### B5.3. Two orbits: a collision at all indices, with different Jacobian slopes

Take $\pi^{12}=3$, $F=\mathbb Q_3(\pi)$, centres $a_1=0,a_2=1$, $B=1+x^2$. For a pair $(C,D)$ use the nine leaves
\[
      a_i+9b+81t,\qquad b^3+b+\pi^{-C}=0,\quad t^3+t+\pi^{-D}=0 .    \tag{16}
\]
Take $y^2=(1+x^2)$ times the monic product over the eighteen leaves. The exterior double cover has four distinct branch points in reduction, so genus one. The two genus-nine curves are given by

| curve | pairs $(C,D)$ at 0, 1 | tower words $(C,J)$ | positive slopes (multiplicities) |
|---|---|---|---|
| I | $(1,5),(4,10)$ | $(1,13),(4,22)$ | $1,4$ each twice; $5,10$ each six times |
| II | $(1,8),(4,7)$ | $(1,22),(4,13)$ | $1,4$ each twice; $8,7$ each six times |

Here each $D>C$, both prime to three. After unramified base change the two cyclic cubics are distinct, and their compositum is totally ramified: every character involving the higher-break factor has that break by restriction above the smaller break. The joint group is $C_3^2$ with breaks $C,D$ upstairs in **upper** numbering over the base. Its restriction over the centre field has break $J=3D-2C$. This proves the words, including the child condition of B4.1 by the best-approximation lemma [B1.2 of the first report](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L39-L44): root differences stay units, and a best translation has negative value with numerator prime to three, hence recovers this break by the uniformizer test.

Equation (10) keeps the multiset at each level, not the pairing across levels. Here both curves have centre multiset $\{1,4\}$ and child multiset $\{13,22\}$. Thus **every $T_k$ at every tame extension agrees**, while the actual slope distributions above differ. Both Swan totals are 100, not different; both full conductors are 116, since the two exterior directions are fixed by inertia in the compact-type reduction and the sixteen wild directions leave no others. A marked decomposition by the two residue discs would restore the pairing. The obstruction is intrinsic to the unmarked spectra; it would be wrong to claim that identical *full rings* have been produced.

Even for two single-level tails all spectra need not see the joint inertia group. Over $\mathbb Q_3$ at 0 and 1 with the same exterior take roots $9t$ relative to each centre, using $t^3+t+1/3$ twice versus that cubic and $t^3-t+1/3$. Both words are $(1)$ at both centres. In the second case evaluating the second cubic at a root of the first gives $-2t$, of value $-1/3$; the error to a root is of value $-1/9$, outside the cubic value group. Hence even after unramified extension the joint inertia is $C_3^2$ instead of diagonal $C_3$. This is a loss of group data independent of the loss of slope pairing in (16).

#### B5.4. Same metric tree, all spectra, even the total Swan changes

Here is the stronger collision if the two subtrees may have **different sizes**. Keep the same $F$, $B$, $a_1=0,a_2=1$. Use (16) at 0 but only three leaves $1+9b$ at 1, with $b^3+b+\pi^{-C'}=0$. Explicitly take
\[
 y^2=(1+x^2)\prod_{b^3+b+\pi^{-C}=0}\prod_{t^3+t+\pi^{-D}=0}(x-9b-81t)
             \prod_{z^3+z+\pi^{-C'}=0}(x-1-9z).                       \tag{17}
\]
These are genus six. Use $(C,D,C')=(1,5,4)$ versus $(4,7,1)$. The words are $(1,13),(4)$ versus $(4,13),(1)$. In (9)–(10) the same field levels see the same breaks $\{1,4\}$ and $\{13\}$, so every test agrees. The subtree depths and all node thicknesses are also the same. But in (15) the break assigned to the nine-leaf root counts three times as much as the one assigned to the three-leaf root. The Swan totals are $6+26+8=40$ versus $24+26+2=52$. Exactly ten dimensions move wildly and the two exterior directions are inertia-fixed as before: **Artin 50 versus 62**. In this example even an unlimited sequence of unmarked tame probes and unmarked pluriform elementary divisors cannot compute the conductor. Marking the residue discs, or retaining the root-tower differents, distinguishes them.

### B6. At 2: a twist obstruction, including a quaternion example

#### B6.1. General blindness lemma

For any hyperelliptic $y^2=f(x)$ in characteristic zero replace it by $y^2=u f(x)$ with $u$ a unit of the local field. Over a stable common extension adjoining $\sqrt u$, the two curves are isomorphic. In the generic product span the coordinate vectors $p(x)(dx/(2y))^k$ correspond by a scalar $u^{\pm k/2}$ of valuation zero. Stable integrality of these vectors is therefore the same on the ground coefficient spaces. The degree-one lattices agree in coefficient coordinates, and products are ordinary polynomial multiplication. This proves equality of **every $T_k$ after every finite base change**. No diagonalization of a wild residual involution is being assumed. The argument concerns the saturation in the product span, not an assertion that every mixed-eigenspace integral lattice splits at 2.

For an elementary example start with $Y^2+Y=x^5$, good at 2 (the finite chart has unit $Y$-derivative in reduction; at infinity put $t=1/x$, $s=Yt^3$, so $s^2+t^3s=t$). Over $F=\mathbb Q_2(\pi)$, $\pi^2=2$, twist the completed-square equation $y^2=1+4x^5$ by $1+\pi$ and $1+\pi^3$. For $u=1+\pi^{2j+1}$, $j=0,1$, the generator $(\sqrt u-1)/\pi^j$ has Eisenstein equation $Z^2+(2/\pi^j)Z-\pi=0$ and different exponent $4-2j$. The quadratic breaks are 3 and 1. Hyperelliptic twisting twists all four Tate directions by that character. Thus identical tests give Swan 12 vs 4, Artin 16 vs 8, both wild.

#### B6.2. A nonabelian example over the dyadic rationals

Compare the smooth genus-two curves
\[
             C_\pm:\ y^2=\pm[4(1+x^2)^3+x^6].                         \tag{18}
\]
Their $T_k$ agree under all extensions by B6.1. I compute the conductors without relying on a table of reduction types. On $C_+$ the coordinates $1+1/x^2,y/x^3$ give the elliptic quotient $Y^2=4X^3+1$ of good reduction (complete the square backwards). Taking $T=5x^2,V=5y$ gives the second quotient
\[
                    E:\quad V^2=T^3+12T^2+60T+100 .
\]
The pullbacks of the invariant differentials are nonzero multiples of $dx/y$ and $x\,dx/y$, so the Jacobian is isogenous to their product. The sign twist twists both factors. For $E$, $v_2(c_4)=6$, $v_2(\Delta)=8$, hence potentially good reduction by integrality of $j$. Its inertia on the 3-adic Tate module is finite and faithful on reduction modulo three: the congruence kernel $1+3M_2(\mathbb Z_3)$ is torsion-free (expand a prime power of a matrix at its first nonzero level). Inertia preserves the Weil pairing, so the image lies in $\mathrm{SL}_2(\mathbb F_3)$.

**Projective part.** The 3-division polynomial, at $T=2(1+w)$ and divided by 16, is
\[
        G=3w^4+36w^3+180w^2+414w+342 .
\]
It is Eisenstein up to its unit leading coefficient. In the quartic $L$ the different has exponent $\operatorname{ord}_L G'(w)=4$. Thus the permutation of the four abscissae has Swan $4-3=1$. Inertia projects to a transitive subgroup of $A_4$, so either $V_4$ or $A_4$. The former would be entirely wild, giving Swan at least three (the first lower group equals inertia in the projective quotient). Hence the image is $A_4$. Its lift is the full $\mathrm{SL}_2(\mathbb F_3)$, since the latter has just one involution and cannot contain $A_4$. Its wild subgroup is quaternion $Q_8$. In the projective quotient the wild group $V_4$ has no intermediate nontrivial proper subgroup normal in $A_4$, so the unique positive break is $u=1/3$.

**Central part.** Put $f_0=V^2/4=2w^3+18w^2+60w+69$. Reducing modulo $G$ gives
\[
       (1+w^3)^2-f_0=-426w^3-3516w^2-10284w-9644,
\]
of quartic order seven. Thus $(\sqrt{f_0}-(1+w^3))/w^3$ satisfies an Eisenstein quadratic over $L$: the constant term has order one, the linear coefficient $2(1+w^3)/w^3$ has order one. Its derivative upstairs has order two. The degree-eight point field therefore has different exponent $2\cdot4+2=10$, and the permutation on eight nonzero vectors has Swan $10-7=3$. The only possible positive nonidentity images are $Q_8$ and its centre (the three order-four subgroups are permuted). These act freely on eight vectors, of orbit codimensions 7 and 4. Consequently the final upper break $v$ satisfies
\[
                        7/3+4(v-1/3)=3,\qquad v=1/2.
\]
The central element acts as $-1$ on the Tate module, so both elliptic directions have slope $1/2$. This proves Swan 1 and Artin 3 for $C_+$. The character of $\mathbb Q_2(\sqrt{-1})$ has break 1 by its discriminant 4. On the interval $(1/2,1]$ the twist acts by this nontrivial scalar on all four directions, and above 1 it is trivial. Thus $C_-$ has **Swan 4, Artin 8**. In particular the phenomenon is not confined to curves with scalar wild image. Passing to the tame cubic obtained by adjoining a cube root of 2 removes the tame quotient of order three on the untwisted factor, leaving quaternion inertia. The blindness persists. Background for the torsion-field method: N. Coppola, *Wild Galois representations: elliptic curves over a 2-adic field with non-abelian inertia action*, arXiv:1905.01462, §§2–3; the equations and different computations above are direct.

### B7. Verification boundary

Run `uv run --offline --with sympy python3 -B attacks/wave-20/astra63_w20_spar2_moduli_transport_and_rw_check.py --selftest`.

* [Pin, maps and constants](astra63_w20_spar2_moduli_transport_and_rw_check.py#L28-L98): archive bytes and 19 member line anchors; duplication and invariant (1), the two isogenies and cancellation in (3), smoothness of (2), degree and logarithmic slack, the Pythagorean polynomial and the contact maximum for $4\le n\le80$.
* [Trees](astra63_w20_spar2_moduli_transport_and_rw_check.py#L101-L215): 6,728 formal depth-two quintic inversions, depth-four inversion and slope/different agreement, bounded-index and all-degree identities in finite ranges, and the two forest swaps. These loops do not by themselves imply a statement at infinite depth or all indices.
* [Product-coordinate check](astra63_w20_spar2_moduli_transport_and_rw_check.py#L218-L368): for a nine-leaf block form all $\binom{k+4}4$ actual products in rank $4k+1$ for $k=2,3,4$. Divide by the monic centre polynomial for the high rows. For the low rows take $Z=\beta+T$ modulo $T^k$ and expand in $(T-9s)^i(T^3+81T+243v_0)^a$, $i<3$, with $s$ a best approximant. This is the unshifted Taylor version of the low test: $T^k$ times an integral polynomial already passes a single child because its orders there are at least $5k/3$. The radius test cuts the coefficient of order $n=3a+i$ at $\max(0,(k-2n)3E+\lceil imJ/3\rceil)$ in child units. The matrices use the saturation tests, **not** a diagonal product presentation or the predicted Smith values as entries. Exact rational reductions in the two monic field relations precede Smith elimination in a finite quotient initially modulo $3^{32}$; division by a common uniformizer power decreases certified precision explicitly, and every pivot must be visible and a unit after its shift. A precision failure is tested. Fourteen matrices check the earlier pair, twenty more check the nine-leaf blocks of (16)–(17) with negative digits cancelled directly. Combining blocks uses the proved Chinese remainder theorem, not an independent global stable-model computation.
* [Dyadic and controls](astra63_w20_spar2_moduli_transport_and_rw_check.py#L370-L420): both elliptic quotient identities, discriminant orders, division polynomial and differents, the finite group and its action. Eight mutations rejected. Nothing in the executable substitutes for stable reduction, the global height implications, or the assumed point inequalities.

## List A — exact outstanding obligations and Gate C

1. **Transport.** `ZFC =>` the direct-cover threshold and the unrestricted hyperelliptic construction and (5). `One fixed quartic all-field height inequality =>` the printed `AllDegrees.Mordell` slice (4). `AbcInequalityFields` or `VojtaConjecture =>` the alternative explicit bounds in B2.3. No unconditional effective height bound, arbitrary moving plane-model reduction, or optimal left degree in the two- or three-parameter case follows. The Belyi-degree obstruction on the varying curve was **bypassed, not contradicted**. The absolute field term, not just the existence of an étale cover or point finiteness, is doing real work.
2. **Ramification.** `ZFC =>` (9)–(10) in the stated tree class, the unbounded worst-case index, and explicit refutations of a universal unmarked spectral decoder, including even the total conductor. The all-probe failures do not rule out a marked filtration with component idempotents, extra descent action or the entire canonical algebra. Nonregular branching, other radii, and a classification of which joint actions can occur are not settled. At 2 the unit character must be supplied separately even to hope for such an inverse.

[Six-anchor ledger and rules](../../STRENGTH_LEDGER.md#L3-L21) · [refutation scopes](../../STRENGTH_LEDGER.md#L39-L54)

| Anchor | Arrow or boundary in this round |
|---|---|
| ABC | Field abc is an **input** to B2.3, not a proof of rational all-epsilon abc or the printed tower. |
| AXD | No upper bound on the Frey congruence factor, even on the dyadic slice. |
| ERH | No zero-location or positivity implication. |
| ARTIN | Unconditional local conductors and spectral non-identification only, no holomorphy or vertical growth. |
| DED | No quotient-entireness implication, including the quintic benchmark. |
| GEOM | A concrete hyperelliptic height reduction and local pluriform theorems; neither a period-domain bridge nor the universal height or Lang–Silverman statements. |

**Foundational leverage.** In both questions it matters *which finite cover or field is used before taking a numerical invariant*. Moving a ramified elliptic fibre before division creates fixed branch configurations with controlled point fields. In descent, restriction of scalars keeps the multiset at each field level but loses which level belongs to which subtree. Changing the order of these operations explains both the successful transfer and the sharp failure of the inverse. **Zero of six universal anchors closed. No Gate B claim.**
