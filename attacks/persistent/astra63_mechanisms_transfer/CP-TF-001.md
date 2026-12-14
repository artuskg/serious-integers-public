# CP-TF-001 · The discriminant cost of one-sided quadratic B5 poles

**Scope.** A uniform implication from frozen SharpHigherABC for the full CP-W3-016 family. Conditional endpoints are the four [Row 05 bounds](../../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L280-L288) on its sextic and the [Row 25](../../../statements_only/statements_only/LangSilvermanConjecture.lean#L352-L379) elliptic origin height for quadratic abscissae.
**Limit.** One lineage, unchecked, `exec: false`. The intercept is ineffective. No whole-file closure or kernel bridge. Gate C/D +0. The stronger TruncatedVojta route is separate.

## 1. LOAD-BEARING PROVED

### A. The arithmetic implication [implication | unchecked | class]

Let $b=1727=11\cdot157$, $p\ge7$ prime, $k$ real quadratic, $\beta\in\mathcal O_k$ and $a=(1+b\beta^2)/1728\in\mathcal O_k$. Assume
\[
 (a)=\prod_{i=1}^{p-1}\mathfrak q_i^{2p},\qquad N\mathfrak q_i=q_i,\qquad
 2^{p^2+i}<q_i<2^{p^2+i+1},
\]
where the $q_i\nmid6b$ are distinct split rational primes. Set $Q=\prod_i q_i$, $A=Q^p$, $H=\log A$, $d_k=|\operatorname{disc}k|$, $\delta_k=\tfrac12\log d_k$. Both real $a_\sigma$ are positive, hence $Na=A^2$. The ideal is asymmetric under conjugation, so $a\notin\mathbb Q$ and $\beta\ne0$.

Use `[trusted_external_import | openai/math@0a7d702b | SharpHigherABC]`, precisely *`OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`* *(pinned Tier-1 external import)*. The comparator uses `sorry` for the proof. We assume the named Tier-1 statement. For **each** real $\epsilon>0$, take $n=2$ and the Lean degree cap $b_{\rm Lean}=2$ (our coefficient $b$ remains $1727$). Thus $2\le n$ and $1\le b_{\rm Lean}$. The promised polynomial over $\mathbb Q$ in two variables is nonzero and homogeneous of its total degree. The $n=2$ clause forces $P=1$ before choosing $u=1>0$. Its `aeval` on $x\circ\mathrm{Fin.castSucc}$ (the first two coordinates below) is therefore $1\ne0$. The resulting real $C_\epsilon$ precedes **all** fields and tuples. Use $F=\mathbb Q$, $E=k$ with its canonical algebra and
\[
 x=(1,b\beta^2,-1728a).
\]
All entries are nonzero, their sum is zero, and the ratio field contains $-1728a$ and so equals $k$, of rank two over $F$. There is no separate exceptional set. The cost is $1^1(1+\log|1|/1)=1$.

**Height.** `Height.logHeight` is the logarithm of the multiplicative height (Mathlib `d13f23b7`, `NumberTheory/Height/Basic.lean` 272–274 and `NumberTheory/Height/NumberField.lean` 126–132, `NumberField.mulHeight_eq`). At finite places the maximum is one by integrality and the first coordinate. At each of the two real places of multiplicity one it is $1+b\beta_\sigma^2=1728a_\sigma$. Thus
\[
 h(x)=\tfrac12\log(1728^2 Na)=H+\log1728 .
\]

**Charge.** At a height-one prime $\mathfrak l$ above $\ell$ the quotient of the localized DVR by $(\ell)$ has length $e_{\mathfrak l}$, the `ramificationIdx` of the import. Each ramified rational prime has one prime with $(e,f)=(2,1)$, contributing $\tfrac12\log\ell$. For squarefree $d$ with $k=\mathbb Q(\sqrt d)$, the integral basis gives $d_k=d$ if $d\equiv1\bmod4$, otherwise $4d$. Ramification is exactly at its prime divisors. Writing $\operatorname{rad}_{\mathbb Z}$ for the product of distinct rational primes,
\[
 T(k/\mathbb Q)=\tfrac12\log\operatorname{rad}_{\mathbb Z}(d_k)
 =\delta_k-\tfrac12\max(0,v_2(d_k)-1)\log2\le\delta_k .
\]
In particular the dyadic contribution has coefficient one inside the half-sum even when the discriminant exponent is two or three.

**Radical.** At a finite prime the first valuation is one in the multiplicative convention. For each integral coordinate the valuation equals one exactly off its prime support. Hence the unequal-valuation test detects precisely the support of $1728ab\beta^2$. Thus $e^{2\operatorname{rad}(x)}$ is the norm of its radical ideal. Above each rational $\ell\mid6b$ the sum of residue degrees is at most two. The ideal $(a)$ contributes just $Q$ to this norm, and the radical of $(\beta)$ contributes at most $|N\beta|$. Since $b^2(N\beta)^2=\prod_\sigma(1728a_\sigma-1)<1728^2 A^2$,
\[
 e^{2\operatorname{rad}(x)}\le(6b)^2 Q |N\beta|,\qquad
 \operatorname{rad}(x)\le(1/2+1/(2p))H+C_0,\qquad C_0=\log(6b)+\tfrac12\log(1728/b).
\]
The union bound allows overlaps. Nonzero integral coordinates and the discriminant have finite prime support, so the two `finsum` expressions are ordinary finite sums here.

Substitute into $h(x)\le(1+\epsilon)(\operatorname{rad}(x)+T)+C_\epsilon$. With $B_\epsilon=\max\{0,C_0+(C_\epsilon-\log1728)/(1+\epsilon)\}$ we get
\[
 \boxed{\ \delta_k\ge \left(\frac1{1+\epsilon}-\frac12-\frac1{2p}\right)H-B_\epsilon\ } .
\]
Since $H>p^3(p-1)\log2$, first taking $p\to\infty$ uniformly over inputs and then $\epsilon\downarrow0$ gives $\liminf\delta_k/H\ge1/2$. Already $\epsilon=1/13$ gives $\delta_k\ge5H/14-B$ for every input, where $B=B_{1/13}$. In particular $H\ge42B$ implies $\delta_k\ge H/3$. The liminf alone does not imply $\delta_k\ge H/2$ at finite $p$. No value for $C_\epsilon$ is supplied.

### Conditional composition [implication | unchecked | class]

Both applications assume the Tier-1 input above. The four graph parents are one-lineage `[unchecked]` paper statements (013–015 at `e0c03776`, 016 at `c84d03c9`). Only the compositions use these premises.

**Row 05.** Take $F_0=k(\sqrt a,\sqrt{-b})$, $d_0=[F_0:\mathbb Q]\le8$, $R=16\sqrt a$, $U=\sqrt{-b}\,\beta$, and the smooth completion
\[
 C:\ y^2=R(x^6+1)-(3R/2+U)x^4+(U-3R/2)x^2 .
\]
We have $U^2+27R^2/4=1$ and $\sqrt a$ is a dyadic unit. Use [013](../astra63_programm_a_wall3/CP-W3-013.md) for genus two and good reduction away from $2(a)$, [015](../astra63_programm_a_wall3/CP-W3-015.md) for stable thicknesses and the quadratic lattice, [016](../astra63_programm_a_wall3/CP-W3-016.md) for the scale-two frame estimates. With any stable base change $L/F_0$ and frames as in `BoundsWith`, let $\kappa$ be the degree-two minus degree-one determinant degree and $\delta$ the node sum, **each already divided by** $[L:F_0]$. These premises give
\[
 K_C=\kappa/d_0\le 2H/3+2^{15},\qquad D_C=\delta/d_0=H+\log2.
\]
The omitted correction in $K_C$ is $-\frac12\sum_\sigma\log(1+\log^+|16\sqrt{a_\sigma}|)\le0$. Transitivity of discriminants gives $\Delta/d_0=\log|\operatorname{disc}F_0|/d_0=\delta_{F_0}\ge\delta_k$. Hence $H\le(14/5)(\delta_{F_0}+B)$ and
\[
 K_C\le 2\delta_{F_0}+2^{15}+3B,\qquad D_C\le10\delta_{F_0}+2^{15}+3B.
\]
The support $\nu\ne0$ is finite by good reduction, and $\tau\ge0$ since the infimum includes $2$ and all candidates are nonnegative by the genus-two formula for $\rho(s)$ ($3s$ for $3s\le1$, otherwise $2-1/(3s)$). For every tolerance $\eta>0$ all four added support sums are nonnegative, with respective weights $(1+\eta)\min(2,3\nu)$, $10+\eta$, $\tau+\eta$, $5\tau+\eta$ on that support. Multiplication by $d_0$ thus gives both $\kappa$ inequalities with coefficient $2+\eta$ on $\Delta$ and both $\delta$ inequalities with $10+\eta$, with **one** intercept
\[
                 A_*=\left\lceil8(2^{15}+3B)\right\rceil .
\]
This is restricted `BoundsWith` at $(g,d)=(2,8)$ with an unknown integer, without a bound for arbitrary curves or the other archive conjuncts.

**Row 25.** On $Y^2=X^3+3bX+2b^2\beta$ let $P$ be any algebraic nontorsion point with $X(P)\in k$, $h=\widehat h_{[O]}(P)$. We have
\[
 H\ge\max(2^{24},4B)
 \quad\Longrightarrow\quad \delta_k/H\ge5/14-1/4=3/28>1/12 .
\]
Use [014](../astra63_programm_a_wall3/CP-W3-014.md), which assumes only the above pole data and abscissa for its general estimate
\[
 \min(\delta_k/H-1/15,1/15)\le 2^{11}M^6 h/H+2^{16}/H+128/M\qquad(M\in\mathbb Z,\ M\ge3).
\]
At $M=2^{14}$ the left side is at least $1/60$, while $h\le 2^{-103}H$ would give at most $1/256+1/256+1/128=1/64$. Thus **$h>2^{-103}H$**. If also $p\ge512$ and the Tate phases at the selected $\mathfrak q_i$ are $\pm i/p$ modulo one, the prescribed-phase implication of 014 at $\delta_k\ge H/12$ gives **$h>H/8192$**. The ordinate is unrestricted. This composition leaves $X(P)\notin k$, other families and the global Lang–Silverman requirements open.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### B. Two pencils on blow-ups — CONDITIONAL-SKETCH independent of A

Use only `[trusted_external_import | openai/math@0a7d702b | TruncatedVojta]`, *`OAI.NumberTheory.Vojta.truncated_height_inequality`* *(pinned Tier-1 external import)* (TV). This is a candidate paper specialization of the frozen interface. Its comparator also uses `sorry`. The following reductions isolate the interface checks below.

**One fixed field for all inputs.** Write $t=\operatorname{Tr}\beta$, $n=N\beta$, $c=bn-1$, $J=1728A$ and $D_\beta=t^2-4n>0$. Taking norms and traces gives
\[
 J^2=c^2+bt^2,\quad 1728\operatorname{Tr}a=bt^2-2c,\quad
 bD_\beta=J^2-(c+2)^2 .
\]
Here $t\ne0$ since otherwise $a$ is rational, and $n$ is odd by $b\beta^2\equiv-1\bmod2$. Hence $r=(J-c)/2$, $s=(J+c)/2$ are positive integers, $4rs=bt^2$, $4(r-1)(s+1)=bD_\beta$, $r>1$. At each $q_i$ the trace of $a$ is a unit (the other residue is nonzero), and $1728\operatorname{Tr}a\equiv-c(c+2)\bmod q_i$, so $q_i\nmid c(c+2)$. Thus both $\gcd(r,s)$ and $\gcd(r-1,s+1)$ are supported over $6$ by their sums $J$. Outside $6b$ both $r,s$ have even orders. Consequently in the fixed field $M=\mathbb Q(i,\sqrt2,\sqrt3,\sqrt{11},\sqrt{157})$ we have integral
\[
 z=\sqrt r+i\sqrt s,\qquad w=\sqrt r-i\sqrt s,\qquad zw=J .
\]
All conjugate moduli are $\sqrt J$. Above each $q_i$ the two coordinates cannot vanish together since $q_i\nmid rs$, and conjugation interchanges them. Both valuation patterns $(p,0),(0,p)$ occur since $M$ is unramified there (its quadratic generators ramify only over $6b$).

**Surface.** For $\lambda=\pm1$, blow up $[1:-\lambda:0]$ in $[Z:W:T]\in\mathbb P^2_M$. Write $L$ for the pullback line, $E$ for the exceptional curve, $D$ for the reduced total transform of
\[
                 ZWT(Z+\lambda W-2T)(Z+\lambda W+2T)=0 .
\]
The only triple point is the center. In coordinates $u=(Z+\lambda W)/Z,v=T/Z$ its three directions are $v=0,u=\pm2v$. The charts $(v,u/v)$ and $(u,v/u)$ separate them into transverse intersections with $E$. All other crossings are ordinary doubles. These plane charts and the isomorphism off the center give smoothness and integrality. The graph closure inside $\mathbb P^2\times\mathbb P^1$ gives properness. At closed points the local branch equations extend to regular parameters by transversality. At codimension one use a uniformizer. Off the support use the empty product in a regular system of parameters. This gives `Crossing` and the identity étale chart for `HasNormalCrossings`. The pullback of $du\wedge dv$ acquires one exceptional zero and the total transform has multiplicity three along $E$. Therefore
\[
 K=-3L+E,\qquad D\sim5L-2E,\qquad K+D\sim L+(L-E)=2L-E .
\]
Take TV's big line to be $L$. Pulling back degree-$m$ forms injects $\binom{m+2}2$ sections, giving `Big` with dimension two and constant two. $L-E$ is generated by the pencil $[Z+\lambda W:T]$.

**Weil heights (TV lines 206–275).** For a finite globally generating system, embed the variety in projective space over its base field and close the graph of the section map in the product of projective spaces over the full integer ring. The closure is proper and localizing back to the field recovers the closed graph. Pull back $\mathcal O(1)$ from the target. Use the reciprocal maximum of absolute section coordinates in the chosen stalk basis for `Hermitian.scale`. The resulting norm of any local frame is a positive continuous reciprocal maximum of the moduli of the regular section coefficients. Conjugating the complex point fixes its scheme image and conjugates the coefficients, preserving the scale. For fibre coordinates $c_j$ of the sections, a coordinate minimizing finite order gives a frame at the reduction by primitive projective coordinates. Any other generating frame differs there by a unit. Thus `IsOrder` for vector $1$ gives $-\min_j v(c_j)$, since the definition divides by the frame. Properness and separatedness give a unique extension. Subtracting the infinite log scales with the place multiplicities gives precisely the absolute projective height after division by absolute degree. Products use the Segre coordinates. For differences use both maps on the same graph, the quotient metric and the difference of orders. The product formula cancels all basis scalings over every point field.

**Counting (TV lines 150–205).** At the unique lift of $[z:w:1]$, $h_L=\frac12\log J$ and $h_{K+D}=h_L+\log(2\sqrt{m_\lambda})$ with $m_+=r,m_-=s$. The final coordinate is one for the plane and pencil maps. Use the integral graph of the blow-up as `CountingModel`, omitting places over $6b$. Closure of the boundary maps into the displayed plane equation. A `Hit` thus lies over $J$ or $(z+\lambda w)^2-4$, equal to $4(r-1)$ or $-4(s+1)$ for the latter. Dividing by $[M:\mathbb Q]$ counts at most $\log\ell$ over each $\ell$. Outside the omitted primes the supports of $r-1$ and $s+1$ are disjoint by the gcd calculation. Only the $J$-contribution needs to be budgeted twice. The point is $M$-rational, so the minimal `FieldOfDefinition` is the base itself, degree cap one and fixed discriminant.

**Removing fixed curves.** For fixed tolerance $\theta>0$, TV gives a proper closed set on each surface. Proper projection to the plane has closed image of dimension at most one. Pass to geometric components over a fixed finite extension $M'/M$ and discard finitely many points (bounded height). An irreducible image curve meeting the torus has smooth projective normalization $Y$ with map $f$ to the plane and reduced boundary $B'=f^{-1}(ZWT=0)_{\rm red}$. Enlarge $M'$ to split this finite boundary. Off finitely many singular points each lift is $M'$-rational. On the curve use the graph model of $f$ with a projective embedding, so every boundary hit lies above $6Q$. The normalized count is at most $H/p+O(1)$.

If $\deg G=2g(Y)-2+\#B'>0$ for $G=K_Y+B'$, use TV again with big line $G$ and tolerance $1/2$. Reduced points give the parameter criterion. Riemann–Roch gives linear section growth and global generation in high degree (subtract one point and compare dimensions). The exceptional set on the curve is finite. Taking degree cap one, fixed discriminant of $M'$ and the same Weil height on both sides gives $h_G/2\le H/p+O(1)$. Yet for fixed large $j$, $G^j\otimes(f^*\mathcal O(1))^{-1}$ is globally generated, so $j h_G\ge h_L-O(1)$. In detail, present $G$ as the quotient of two successive high powers. To see why two generating systems of the same line have heights differing by $O(1)$, map by their union. The closed image misses both coordinate centers. By homogeneous Nullstellensatz each coordinate to some power is a homogeneous combination of either block modulo the image ideal. Evaluating and dividing by the union maximum to one power less bounds that maximum by the chosen block maximum times a local constant, one at all but finitely many places. The normalized sum of these log costs stays bounded over extensions by the local degree formula. Apply this also to tensor products and use nonnegativity of projective height. This contradicts $h_L=\frac12\log J$ as $p\to\infty$.

Otherwise the boundary is nonempty since a complete curve in the affine torus would be constant. Hence $Y$ has genus zero and at most two boundary points. The group of degree-zero divisors supported there has rank at most one. Both $Z/T,W/T$ have divisors in this group. A nontrivial integral combination gives the zero divisor, so the corresponding monomial $z^u w^v$ would be a fixed nonzero constant for some integers $(u,v)\ne(0,0)$. Outside its finite support the two valuation patterns persist up to ramification. As the windows escape they force $u=v=0$. This exhausts fixed exceptional curves.

**Predicted slope.** Summing TV for both pencils would yield, for large $p$,
\[
 \log J+\log(4\sqrt{rs})\le 2H/p+\log\operatorname{rad}_{\mathbb Z}(m)+\theta\log J+O_\theta(1),
 \qquad m=(r-1)(s+1).
\]
For squarefree part $\operatorname{sf}$, $\operatorname{rad}_{\mathbb Z}(m)^2\le m\operatorname{sf}(m)\le2rs\,b d_k$, since $m\le2rs$, $4m=bD_\beta$ and $D_\beta/d_k=[\mathcal O_k:\mathbb Z[\beta]]^2$. This cancels the possibly unbalanced $rs$ and would give $\delta_k\ge(1-2/p-\theta)H-O_\theta(1)$. Together with $d_k\le D_\beta\le J^2/b$, this would give $\delta_k/H\to1$ by sending $p\to\infty$ and then $\theta\downarrow0$.

**Open interface obligations.** Keep $\delta_k/H\to1$ in Bucket 2 until the following identifications have been checked for **both** surfaces and the curve step.

* TV 82–148 uses the stalk supremum `idealAt`. Identify it on affine restrictions with the localized equation of the reduced divisor. Check `Canonical` using restriction-compatible relative derivations, local differential bases and the universal alternating map into the top wedge. For `LineOf` the canonical section has the local defining equations as coefficients. These identifications must transport the calculated line to the `Classical.epsilon` choice `logCanonicalBundle`.
* TV 182–275 requires actual generic-fibre pullback squares, including localization for the counting model. Check the integral graph identifications, `Hit` containment and the quotient/Segre construction against `restrictSection`, **every** completed-DVR frame in `IsOrder` and **all** point fields in `Weil`. A calculation only at the B5 points would not establish that predicate.
* TV 281–292 requires the normalization step over the enlarged **fixed** base, with the curve's own reduced boundary, positive-degree `Big` witness, heights and counting model. The surface's exceptional set need not consist of special curves. No use of `height_bound_on_open` or of a preprint estimate is made.

### Exact non-vacuity [theorem | unchecked | instance]

For $p=7$ take $q_i=1+b y_i^2$ with
\[
 (y_i)=(829350,1164960,1623168,2284920,3256740,4590012).
\]
The resulting primes in order are
`1187867596657501, 2343766621363201, 4550082613198849, 9016424194852801, 18317175823465201, 36384798946568689`.
Let $I^2=-b$ and $v+Iw=\prod_i(1+I y_i)^7$. Define
\[
 X_0=bw^2-v^2,\quad U_0=2|vw|,\quad V=(X_0+1)/b,\quad
 t=1728U_0,\quad n=1728V-1,\quad \beta=(t+\sqrt{D_\beta})/2,\quad D_\beta=t^2-4n.
\]
Here $V$ is integral since $v\equiv1\bmod b$, and $X_0^2+bU_0^2=(v^2+bw^2)^2=A^2$. In $k=\mathbb Q(\beta)$ substitution gives $a=-X_0+bU_0\beta$, $Na=A^2=e^{2H}$. The trace $-2X_0+1728bU_0^2$ is coprime to $Q$. Thus at each $q_i$ the polynomial of $a$ has the distinct roots zero and its trace, giving splitting and one order $14$. Both $D_\beta,bD_\beta$ are positive nonsquares. Also $\operatorname{Tr}a\pm2A$ are nonsquares, excluding $a=\gamma^2$ in $k$ since $(\operatorname{Tr}\gamma)^2=\operatorname{Tr}a+2N\gamma$. Hence $k(\sqrt a)$ is totally real of degree four and $[F_0:\mathbb Q]=8$.

For this input $r=1728v^2$, $s=1728bw^2$. The integers $(r-1)/b$, $s+1$, $|n|$ factor respectively as
\[
 47041\,l_1,\qquad 19\cdot547\cdot563\,l_2,\qquad 1223\,l_3
\]
with prime quotients $l_1,l_2,l_3$ of bit lengths $2191,2154,2197$. Thus $D_\beta/4$ is squarefree, $1\bmod8$, and the order index is two. The exact quantities in SharpHigherABC are
\[
 e^{2h(x)}=(1728A)^2,\qquad e^{2T}=d_k=D_\beta/4,\qquad
 e^{2\operatorname{rad}(x)}=(6b)^2Q|n|.
\]
Here every prime over $6b$ is unramified, $|n|$ squarefree and coprime to $6bQ$. Replay [the verifier](scripts/verify_cp_tf_001.py) with `python3 -B -O scripts/verify_cp_tf_001.py --self-test` and PARI/GP. Add `--integers` for the full values. The AWS replay passed using `isprime` on every factor including the large residuals. It computes the radical by reduction of the product in the maximal order. In the unramified algebra the nullity of multiplication is the sum of degrees of the vanishing field factors. A double root counts only once and also identifies precisely the ramified primes for the charge. The rational checks of the endpoint margins do not test the analytic premises, effectiveness or any limiting claim.

## 3. HUNCHES & UNEXPLORED BRIDGES

One simultaneous seven-line boundary might count the window support just once. Its extra exceptional divisors would require separate proximity estimates.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

The same prime windows and norm admit $\beta_0=\sqrt{(1728A-1)/b}$ and $a_0=A$. The radicand is an integral nonsquare and reduces to $y_i^2\ne0$ at each $q_i$. Both primes occur with exponent seven, so the reduced pole norm is $Q^2$. This control fails exactly the one-sided pole test. Also $e^{2T}=2,6$ for $\mathbb Q(\sqrt2),\mathbb Q(\sqrt3)$ respectively, versus discriminants $8,12$. These controls concern the scope and normalization of A.

## 5. DO-NOT-REDO & KILL CRITERIA

If both conjugate primes occur, recompute the pole term. If the base varies, the unit cost argument fails. If an endpoint premise is withdrawn, stop that composition. The arithmetic implication uses neither endpoint nor Part B. An ineffective constant gives no numerical threshold for a particular point.

```yaml
completion_record:
  proved: "[implication | unchecked | class] SharpHigherABC gives uniform liminf at least 1/2 and a finite 5/14 slope with additive loss. Under the stated Wall 3 inputs this gives the four restricted Row 05 inequalities and the quadratic-abscissa height bounds."
  open_assumptions: "[trusted_external_import | openai/math@0a7d702b | SharpHigherABC] with ineffective constant. Compositions assume unchecked CP-W3-013 through CP-W3-016 as specified. Bucket 2 alone uses [trusted_external_import | openai/math@0a7d702b | TruncatedVojta] pending the stated model and Weil checks."
  hunches: "A simultaneous boundary might save one window count."
  refuted: "The same norm and split windows allow two prime ideals per rational prime. The ramification charge can be strictly smaller than the discriminant at two."
  do_not_redo: "Do not replace support by rational norms, or liminf by a pointwise bound at the limiting coefficient."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "HIGH — one uniform discriminant estimate supplies two restricted endpoints."
  audit_needed: "Blind second- and third-family review of normalization, the four unchecked parents and the endpoint constants."
  next_attack: "Verify the Weil heights and counting models on both blow-ups and the normalized exceptional curves."
  deliverables_sha256:
    verifier: "scripts/verify_cp_tf_001.py c638cf6f8305cf9ea5a9ba99805da33efb99994c03d0994a5927c537daaadeea"
    index: "INDEX.md d997706d03805a297467bd766fc891432d29ac724067d0815e96c52dc70f7100"
```

```claim-json
{"id":"CLM-CP-TF-001","rev":1,"wall":"cross-wall","rows":[5,25],"bin":2,"status":"qualified","exec":false,"title":"SharpHigherABC gives a discriminant slope of at least one half on quadratic B5 windows","three_axis":"[implication | unchecked | class]","requires":["CLM-CP-W3-013","CLM-CP-W3-014","CLM-CP-W3-015","CLM-CP-W3-016"],"kills":[{"target":"Infer a single prime above each window prime from the norm alone","instance":"p=7, beta squared equals (1728 A - 1)/1727, a equals A","keeps":"Real quadratic integrality, split prime windows and norm A squared","drops":"Asymmetric ideal support, since each conjugate prime has order seven"}],"aliases":[["family","B5_real^sq"],["import","SharpHigherABC"],["discriminant","delta_k/H"],["bound","BoundsWith"]],"hypotheses_tex":"\\mathrm{SharpHigherABC},\\ k\\ \\text{real quadratic},\\ \\beta\\in\\mathcal O_k,\\ a=(1+1727\\beta^2)/1728\\in\\mathcal O_k,\\ (a)=\\prod_{i=1}^{p-1}\\mathfrak q_i^{2p},\\ p\\ge7\\ \\text{prime},\\ q_i\\nmid 6\\cdot1727,\\ N\\mathfrak q_i=q_i\\ \\text{distinct split primes in }(2^{p^2+i},2^{p^2+i+1}),\\ H=p\\sum_i\\log q_i.","statement_tex":"\\forall\\epsilon>0\\ \\exists B_\\epsilon\\ge0:\\ \\delta_k=\\tfrac12\\log|\\mathrm{disc}\\,k|\\ge(1/(1+\\epsilon)-1/2-1/(2p))H-B_\\epsilon,\\quad\\liminf_{p\\to\\infty}\\delta_k/H\\ge1/2.\\ \\epsilon=1/13:\\ \\delta_k\\ge5H/14-B.\\ \\mathrm{W3\\!-\\!013,015,016},\\ \\eta>0\\Rightarrow\\mathrm{BoundsWith}_{\\rm B5}(2,8,\\eta,\\lceil8(2^{15}+3B)\\rceil).\\ \\mathrm{W3\\!-\\!014},\\ X(P)\\in k,\\ P\\ \\text{nontorsion on the B5 model},\\ H\\ge\\max(2^{24},4B)\\Rightarrow\\widehat h_{[O]}(P)>2^{-103}H\\ ( > H/8192\\text{ for phases }\\pm i/p,\\ p\\ge512).","constants_exact":["1/2","1/(2p)","5H/14","4B","2^{-103}","H/8192"],"open_gap_tex":"B=B_{1/13}\\ \\text{ineffective. Unchecked compositions. TV slope one is a separate sketch. No global bound for Rows 05 or 25.}","scope_counterexample":"The rational a control has the same norm and split windows but reduced pole norm Q squared.","next_target":"Independently check the TV line bundle and height realizations on both pencils and all exceptional curve normalizations.","proof_path":"attacks/persistent/astra63_mechanisms_transfer/CP-TF-001.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```
