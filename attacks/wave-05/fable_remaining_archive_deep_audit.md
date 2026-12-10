# Stage-B Wave 5 · Deep audit of the remaining archive files and post-formalization relay (Fable)

Audit of 10 December 2026 against the unmodified archive in `statements_only/statements_only/`, Lean 4.34.1 with the pinned Mathlib. Nothing in this report proves or refutes an archive `Statement`.

## 1. Verdict

1. **No contradiction, falsifying edge case or constant reversal was found** in any of the fifteen audited files, nor in the four comparison files read with them.
2. **One statement has an undecided geometric prerequisite.** `FourTermEquation.Statement` at exponent seven is false if the Fermat septic surface carries a rational or elliptic curve other than its 147 lines (the wiki records this dependence). This audit proves that no such curve lies in a plane, proves that an elliptic one has degree at least four and a rational one degree at least six, eliminates one symmetric family of quartics exactly, and finds none in two numerical searches. The non-planar case stays open ([Section 4](#4-fourtermequation-the-exponent-seven-prerequisite)).
3. **Lean.** [DirectArrow_Fable_RemainingArchive.lean](../lean_direct/DirectArrow_Fable_RemainingArchive.lean) has 54 public theorems, compiled against the unmodified archive modules with exit 0, 0 warnings and only standard axioms. They are internal conjunct collapses in eight audited files, two cross-file arrows out of `ZilberPinkHeights`, and a range lemma for the comparison file `UniformMordellCountSharp` ([Section 7](#7-lean-verified-results)). The sharpest two: **`ZilberPinkConjecture.Statement` is equivalent to its two effective bounds together with its well-definedness clauses**, so all four finiteness clauses (optimal and atypical, pure and mixed) are derived; and **`ZilberPinkHeights.Statement` together with the pure well-definedness clause gives all of `PureShimura.ZilberPink`** ([Section 5.5](#55-zilberpinkconjecture-and-zilberpinkheights)).
4. **Paper arrows that I did not find in the wiki or in the Wave 4 atlas** ([Section 6](#6-cross-archive-arrows-and-non-arrows)): the field abc inequality gives the height inequality of `HeightConjecture` in dimension one; the third clause of `LangSilvermanConjecture`'s `OverGround` follows from the second and the height gap; `SkolemProblem.Statement` is equivalent to its three explicit tower conjuncts; `ShafarevichVarieties`' `Count` follows from its `Szpiro`.

## 2. Scope, artefacts and evidence levels

| Artefact | Content | Verification |
|---|---|---|
| This report | Fifteen files audited, four comparison files | Line citations below |
| [DirectArrow_Fable_RemainingArchive.lean](../lean_direct/DirectArrow_Fable_RemainingArchive.lean) (1563 lines) | 54 public theorems in twelve sections | `COMPILED CLEANLY (exit 0, 0 warnings)`, `KERNEL REPLAY: exit=0`, `nonstandard=0, tag=[lean-direct]`, `placeholder dependencies: 0` ([Section 11](#11-reproduction)) |
| [fable_remaining_archive_check.py](../checks/fable_remaining_archive_check.py) (832 lines) | Nine assertion blocks, two optional heuristic search modes | `9829/9829 assertions passed`, exit 0, about ten seconds |

Evidence tags follow the wiki protocol. **[lean-direct]**: kernel-checked against the imported archive modules, never through a `statement` placeholder. **[computed]**: an assertion of the checker, exact unless a precision is stated. **[derived]**: a proof written in this report and not formalized. **[read]**: taken from the archive or from an earlier audit. A numerical search is reported with its counts only; a search that finds nothing proves nothing.

The Lean module imports ten archive modules unmodified, references no `*.statement`, uses archive conjuncts only as hypotheses, and defines no predicate of its own.

## 3. File-by-file audit

Line numbers refer to the files in `statements_only/statements_only/`. "Core" means the conjuncts that remain after the proved collapses.

| File | Statement audited | Finding | Evidence |
|---|---|---|---|
| [FourTermEquation.lean](../../statements_only/statements_only/FourTermEquation.lean#L14-L35) (39 lines) | `OffLines` (L26–L27) with `HeightLe` (L22–L24) and the logarithmic radical `count` (L14–L15), for every exponent $N\ge 7$, $N\ne 8$ | The shape is that of Vojta's inequality for four lines in the plane; the coefficient one of `logHeight c⁻¹` is correct and sharp. The statement implies that no curve of genus at most one lies on a diagonal surface of degree $N$ off its lines. True for $N\ge 9$, forces the exclusion of $N=8$, undecided at $N=7$ outside planes. | [derived] [computed], [Section 4](#4-fourtermequation-the-exponent-seven-prerequisite) |
| [TorsionConjecture.lean](../../statements_only/statements_only/TorsionConjecture.lean#L43-L86) (90 lines) | `Torsion` (L82–L83) with `TorsionCM` (L70–L72) and `bound` (L43); `CMFieldProperties` (L74–L75) | `CMFieldProperties` is a theorem, so `Statement` is `Torsion`. The second clause of `TorsionCM` follows from the first. No contradiction with CM examples or with large Galois image. | [lean-direct] [derived], [Section 5.1](#51-torsionconjecture) |
| [HeightConjecture.lean](../../statements_only/statements_only/HeightConjecture.lean#L217-L308) (312 lines) | Five conjuncts (L303–L308): `StableHeightWith`, `StableNeronHeightWith`, `DegreeIsStable`, `SlopeSharp`, `AllVarietiesOccurInFamilies` | The slope $g/2$ against radical plus discriminant is Frey's height conjecture and is sharp. In dimension one it follows from the archive's field abc inequality with room in the constants. Incomparable with `SzpiroConjecture`. | [derived] [computed], [Section 5.2](#52-heightconjecture-and-the-dimension-one-arrow-from-field-abc) |
| [LangSilvermanConjecture.lean](../../statements_only/statements_only/LangSilvermanConjecture.lean#L352-L377) (381 lines) | `LangSilverman` (L355), `OverGround` (L370–L372), `HeightGap` (L357–L359) with $B=(2[K:\mathbb Q])^{\operatorname{ack}(32,\dim A)}$ | Clause one of `OverGround` follows from clause two; clause three follows from clause two and the gap by Minkowski's second theorem. The rank-zero count is a uniform torsion bound. | [lean-direct] [derived] [computed], [Section 5.3](#53-langsilvermanconjecture) |
| [BogomolovMiyaokaYau.lean](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L245-L327) (331 lines) | Seven conjuncts (L320–L327); `BoundsWith` (L280–L288) with `rho` (L245) and `tau` (L247–L248) | Two of the four inequalities of `BoundsWith` are redundant. `rho` is the optimum of the orbifold inequality. The slopes $2g-2$ and $4g+2$ add up to twelve times the height slope $g/2$. | [lean-direct] [computed] [derived], [Section 5.4](#54-bogomolovmiyaokayau) |
| [ZilberPinkConjecture.lean](../../statements_only/statements_only/ZilberPinkConjecture.lean#L78-L311) (315 lines) | `PureShimura.ZilberPink` (L103–L106), `MixedShimura.ZilberPink` (L241–L243), the two `EffectiveBound`s (L268–L269, L305–L306) | `Statement` is equivalent to the two effective bounds plus the well-definedness clauses: both optimal-finiteness clauses follow from the effective bounds, and both atypical-finiteness clauses follow from well-definedness and optimal finiteness. Not vacuous, no contradiction with uniformity. | [lean-direct] [derived], [Section 5.5](#55-zilberpinkconjecture-and-zilberpinkheights) |
| [ZilberPinkHeights.lean](../../statements_only/statements_only/ZilberPinkHeights.lean#L214-L393) (397 lines) | `ModelHeights` (L310–L312), `AnyModelBounds` (L320–L323), mixed `Heights` (L385–L388) | Implies the pure optimal-finiteness clause of `ZilberPinkConjecture`, and with the pure well-definedness clause all of `PureShimura.ZilberPink`. No arrow to the mixed half: `HeightsAtMost` (L380–L381) covers only groups containing an existential lattice and sets cut out over the integers. | [lean-direct] [derived], [Section 5.5](#55-zilberpinkconjecture-and-zilberpinkheights) |
| [EffectiveShafarevich.lean](../../statements_only/statements_only/EffectiveShafarevich.lean#L25-L100) (104 lines) | `SmallModel` (L93–L95) with `conductorSize` (L29–L30), constant $\operatorname{ack}(28,b+5)$ (L99–L100) | A plane model of degree at most $8g-8$ always exists (tricanonical projection has degree $6g-6$). The logarithmic bound is of abc strength. The case $S=\varnothing$ is vacuous over $\mathbb Q$ only. | [derived], [Section 5.6](#56-effectiveshafarevich-and-shafarevichvarieties) |
| [ShafarevichVarieties.lean](../../statements_only/statements_only/ShafarevichVarieties.lean#L46-L241) (245 lines) | `Count` (L54–L57), `Szpiro` (L49–L52), `General` (L218–L228) | `Szpiro` gives `Count` by counting points of bounded height. No arrow to or from `EffectiveShafarevich`. | [derived], [Section 5.6](#56-effectiveshafarevich-and-shafarevichvarieties) |
| [SharpMordellConjecture.lean](../../statements_only/statements_only/SharpMordellConjecture.lean#L563-L783) (787 lines) | Eight conjuncts (L782–L783) with 26 leaf conjuncts | Equivalent to twelve leaves; fourteen are derived. The computability halves of the two diagonal conjuncts are unconditional. Constants are consistent with the comparison files. | [lean-direct] [computed], [Section 5.7](#57-sharpmordellconjecture-and-the-mordell-comparison-files) |
| [SkolemProblem.lean](../../statements_only/statements_only/SkolemProblem.lean#L20-L179) (183 lines) | Seven conjuncts (L172–L179) | `SkolemDecidable` follows from `SkolemZeroSet`. On paper the statement is equivalent to its three explicit tower conjuncts. | [lean-direct] [derived], [Section 5.8](#58-skolemproblem-and-skolempositivity) |
| [SkolemPositivity.lean](../../statements_only/statements_only/SkolemPositivity.lean#L67-L211) (215 lines) | Ten conjuncts (L201–L211) | Equivalent to seven of them. | [lean-direct], [Section 5.8](#58-skolemproblem-and-skolempositivity) |
| [ErdosSzemeredi.lean](../../statements_only/statements_only/ErdosSzemeredi.lean#L17-L61) (65 lines) | `ThreeSets` (L52), `ManyTerms` (L54) with `SumProductWith` (L43–L46) | No counterexample among interval, smooth-number, simplex, Følner-type and cyclotomic constructions at the printed threshold. | [derived], [Section 5.9](#59-erdosszemeredi) |
| [VojtaConjecture.lean](../../statements_only/statements_only/VojtaConjecture.lean#L296-L386) (390 lines) | `vojtaExplicit` (L376), `vojtaBothDegrees` (L378) | The second conjunct follows from the first. The exceptional set is a bounded-complexity family of hypersurfaces, which matters for the four-term bridge. | [lean-direct] [derived], [Section 5.10](#510-vojtaconjecture) |
| [EffectiveMordell.lean](../../statements_only/statements_only/EffectiveMordell.lean#L29-L119) (123 lines) | `Plane` (L47–L52), `PlaneGenus` (L101–L102) | `PlaneGenus` is a true classical identity with no vacuous or degenerate case. | [derived], [Section 5.11](#511-effectivemordell-planegenus) |

Comparison files: [EffectiveMordellSharp.lean](../../statements_only/statements_only/EffectiveMordellSharp.lean#L73-L122), [UniformMordellCountSharp.lean](../../statements_only/statements_only/UniformMordellCountSharp.lean#L47-L114), [SzpiroConjecture.lean](../../statements_only/statements_only/SzpiroConjecture.lean#L81-L191), [AbcInequalityFields.lean](../../statements_only/statements_only/AbcInequalityFields.lean#L17-L85).

## 4. FourTermEquation: the exponent-seven prerequisite

Notation: $F$ a number field, $h_F$ the logarithmic projective height relative to $F$ (Mathlib's `logHeight`), $\operatorname{rad}_F(c)=\sum_{v:\,\exists i,\ v(c_i)\neq 0}\log N(v)$ the archive's `count` ([L14–L15](../../statements_only/statements_only/FourTermEquation.lean#L14-L15), a logarithmic radical and not a number of primes), $X_N=\{x_0^N+x_1^N+x_2^N+x_3^N=0\}\subset\mathbb P^3$ the Fermat surface, $\Pi=\{y_0+y_1+y_2+y_3=0\}\cong\mathbb P^2$.

### 4.1 Shape, sharpness and edge cases

**[derived]** `OffLines` ([L26–L27](../../statements_only/statements_only/FourTermEquation.lean#L26-L27)) asserts, for $N\ge 7$, $N\ne 8$, nonzero $c_i$ and a solution of $\sum c_ix_i^N=0$ with no vanishing two-term subsum,

$$N\,h_F(x)\ \le\ h_F(c^{-1})+\operatorname{ack}(13,28)\operatorname{rad}_F(c)+\operatorname{ack}(13,[F:\mathbb Q]+29)\,(1+\log|D_F|).$$

1. Put $y_i=c_ix_i^N\in\Pi$. Since $x^N=y\cdot c^{-1}$ coordinatewise, $N h_F(x)\le h_F(y)+h_F(c^{-1})$. So the statement follows from $h_F(y)\le A\operatorname{rad}_F(c)+B_F$, and the coefficient one of $h_F(c^{-1})$ is the right one. It cannot be lowered: replacing $(c_3,x_3)$ by $(c_3p^{-Nk},p^kx_3)$ for a prime $p$ keeps the equation, changes the radical by at most $\log p$, and adds $Nk\log p+O(1)$ to both $N h_F(x)$ and $h_F(c^{-1})$.
2. For a prime $v$ at which all $c_i$ are units, $v(y_i)-\min_jv(y_j)$ is a multiple of $N$. Hence the truncated counting function of the four lines $D=\{y_0y_1y_2y_3=0\}$ satisfies $N^{(1)}_D(y)\le\operatorname{rad}_F(c)+\tfrac4N h_F(y)$, using $\sum_{v\nmid\infty}(v(y_i)-\min_jv(y_j))\log N(v)\le h_F(y)$. Vojta's inequality for $(\mathbb P^2,D)$, where $K+D=\mathcal O(1)$, gives $(1-\tfrac4N-\varepsilon)h_F(y)\le\operatorname{rad}_F(c)+O(\log|D_F|)+O_{[F:\mathbb Q]}(1)$ off an exceptional set. The archive's shape is exactly this, with $A\ge 7/3$ needed at $N=7$. The same computation with three terms gives $A\ge 7/4$.
3. Edge cases. The hypotheses exclude $x=0$ and every point with two vanishing coordinates. A point with exactly one vanishing coordinate is admitted: the statement contains the three-term (twisted Fermat) bound with an arbitrary fourth coefficient. Scaling $c$ changes $h_F(c^{-1})$ and $\operatorname{rad}_F(c)$ consistently with moving $N$-th powers between $c$ and $x$. No falsifying edge case.

### 4.2 Geometric consequence

**[derived]** Fix $N$ in the range of `OffLines`. If an irreducible curve $C$ of geometric genus at most one lies on a diagonal surface $\sum c_ix_i^N=0$ over $\overline{\mathbb Q}$ and is not one of its $3N^2$ lines, then `OffLines` is false. Indeed over a suitable number field $F$ the curve has infinitely many $F$-points (genus zero with a point; genus one of positive rank after a finite extension), all but finitely many of them off the lines, while the displayed bound and Northcott's theorem leave finitely many. All diagonal surfaces of degree $N$ are isomorphic over $\overline{\mathbb Q}$, so the prerequisite is: **$X_N$ carries no curve of geometric genus at most one other than its lines.** The wiki states this dependence for $N=7$ ([03-diophantine-engine.md](../../wiki/pages/03-diophantine-engine.md#L41)).

### 4.3 The Wronskian identity

**[derived]** Let $C\subset X_N$ be an irreducible curve with normalization of genus $\gamma$, of degree $d$, not in a coordinate plane, and let $u_i=x_i^N$ as sections of $M^N$, $M=\mathcal O(1)|_C$.

*Dependent case.* If $u_0,u_1,u_2$ are linearly dependent on $C$, then $C$ lies over a line $\ell\subset\Pi$. If $\ell$ passes through none of the six double points of $D$, its preimage is a smooth complete intersection of two diagonal surfaces, irreducible of genus $N^3-2N^2+1$. If it passes through exactly one, or is a coordinate line, the preimage consists of twisted Fermat plane curves of genus $(N-1)(N-2)/2$. If it passes through two, the preimage consists of lines of $X_N$.

*Independent case.* The Wronskian $W(u_0,u_1,u_2)$ is a nonzero section of $M^{3N}K_C^3$ and equals $\pm W(u_i,u_j,u_k)$ for every triple. At a point where exactly one coordinate vanishes, to order $m$, it vanishes to order at least $Nm-2$; where two vanish, to orders $m,m'$, at least $N(m+m')-3$; three cannot vanish at once. Counting degrees gives the identity

$$(N-8)\,d\;=\;6\gamma-6-2e-s_2-R,$$

where $e=\sum_i(d-z_i)$ is the total excess multiplicity of the zeros of the coordinates ($z_i$ the number of distinct zeros of $x_i$), $s_2$ the number of points where two coordinates vanish, and $R\ge 0$ the remaining vanishing of $W$. The inequality $(N-8)d\le 6\gamma-6$ is in the wiki; the equality with its three correction terms is what the rest of this section uses.

Consequences:

1. $N\ge 9$: $\gamma\ge 2$. Together with the dependent case, the prerequisite of 4.2 holds for every $N\ge 9$.
2. $N=8$: $\gamma=1$ forces $e=s_2=R=0$. The known elliptic curve $E_\lambda$ on the octic is of this kind, so the exclusion $N\ne 8$ is forced ([check](../checks/fable_remaining_archive_check.py#L650-L670)).
3. $N=7$, $\gamma=0$: $d=6+2e+s_2+R\ge 6$. There is no rational curve of degree at most five.
4. $N=7$, $\gamma=1$: $d=2e+s_2+R$, and $W(x_0^7,x_1^7,x_2^7)=\omega\prod_{i=0}^3x_i^5$ with a nonzero $\omega\in H^0(C,M)$ whose zeros are exactly the excess. For a curve of degree four, $\omega$ is a plane section.

### 4.4 Elliptic curves and contact degree

**[derived]** Let $E\subset X_7$ be elliptic and $G=\mu_7^4/\mu_7$ the diagonal group, so that $X_7/G=\Pi$ through $y_i=x_i^7$. The stabilizer $H$ of $E$ has order $7^a$ and acts freely: a quotient of genus zero would need $7^a(-2+\tfrac67b)=0$ for an integer number $b$ of branch points. So $E\to E/H$ is étale, the image $C'\subset\Pi$ has geometric genus one, and every contact order of $C'$ with the four lines is divisible by seven. Conversely such a plane curve lifts. With $\delta$ the degree of the contact divisor of one line, $\deg C'=7\delta$ and $d=7^a\delta$. Earlier waves prove that $\delta=1$ does not occur ([webui_audit_w3_05_08_carbon.md](../wave-03/webui_audit_w3_05_08_carbon.md#L65-L83)). Curves of degree three and four have $a=0$, so $\delta=3$ and $\delta=4$: they are outside that result.

### 4.5 Plane sections of the Fermat septic

**Theorem 4.5 [derived] [computed].** Let $C$ be an irreducible curve on $X_7$ that lies in a plane. Then $C$ is one of the 147 lines; or one of the 343 smooth plane quartics of genus three cut out, besides three lines, by the planes $\sum\eta_ix_i=0$ with $\eta_i^7=1$; or a sextic of geometric genus six, eight or ten; or a septic of geometric genus at least six. In particular **a planar curve of geometric genus at most two on $X_7$ is a line**: there is no conic, no plane cubic, and no plane quartic of geometric genus at most two.

*Proof.* Let the plane be $H=\{\sum a_ix_i=0\}$.

(a) *Some $a_i$ vanishes*, say $a_2$. The section is $x_2^7=-g$, where $g$ is the restriction of $x_0^7+x_1^7+x_3^7$ to the line $\ell=\{a_0x_0+a_1x_1+a_3x_3=0\}$ of the plane $x_2=0$; $g\ne 0$ because the Fermat curve contains no line. If $g$ is a seventh power the section is seven concurrent lines. Otherwise $X^7+g$ is irreducible and the section is a cyclic cover of $\mathbb P^1$ of genus $3(r-2)$, $r$ the number of distinct roots of $g$. The flexes of the Fermat curve are its 21 points on the coordinate axes, and their tangents have contact seven; every other line has contact at most two everywhere, so $r\ge 4$ and the genus is at least six.

(b) *All $a_i\ne 0$: the section is nodal.* A point $p\in H\cap X_7$ is singular on the section if and only if $H$ is the tangent plane at $p$, that is $[p_i^6]=[a_i]$; then all $p_i\ne 0$. The Hessian form $q(v)=\sum p_i^5v_i^2$ is nondegenerate on $\mathbb C^4$, $H$ is the $q$-orthogonal of the isotropic vector $p$, so $q$ is nondegenerate on $H/\langle p\rangle$: the point is an ordinary node ([check](../checks/fable_remaining_archive_check.py#L682-L688)). In particular the section is reduced.

(c) *Nodes are vanishing sums.* Fix $\alpha_i$ with $\alpha_i^6=a_i$ and put $\beta_i=\alpha_i^7$. The points with $[p_i^6]=[a_i]$ are $p=[\alpha_i\mu_i]$, $\mu\in\mu_6^4/\mu_6$, and $p\in H$ means $\sum\beta_i\mu_i=0$. So the number $n$ of nodes is the number of the 216 points of $\mu_6^4/\mu_6\subset\mathbb P^3$ on the plane $\beta^\perp$. A line of $X_7$ lies in $H$ exactly when $\beta_i/\beta_j$ and $\beta_k/\beta_l$ are sixth roots of unity for a pairing $\{i,j\},\{k,l\}$. Multiplying the $\beta_i$ by sixth roots of unity translates the configuration.

(d) *Census* ([check](../checks/fable_remaining_archive_check.py#L690-L771), exact arithmetic in $\mathbb Z[\omega]$). At most six of the 216 points are collinear, so a plane with more than six points is spanned by three non-collinear ones and is a translate of one of the 7,169 such planes through $(1,1,1,1)$. Those with all $\beta_i\ne0$ contain 3, 4, 5, 6, 8, 10 or 15 points (5136, 1536, 120, 120, 96, 60 and 15 planes). Fifteen points occur only when all $\beta_i$ differ by sixth roots of unity, that is when all $a_i^7$ are equal. The planes with eight or ten points contain exactly one line of $X_7$; the census planes with at most six contain none.

(e) *Conclusion.* Two components without common part of degrees $d_1,d_2$ meet in $d_1d_2$ points, and by (b) these are distinct nodes. A splitting into a cubic and a quartic needs twelve nodes, so $n=15$ and $H$ is one of the planes $\sum\eta_ix_i=0$. On $x_0+x_1+x_2+x_3=0$ one has $\sum x_i^7=7e_3(e_2^2-e_4)$ and $e_3=(x_0+x_1)(x_0+x_2)(x_0+x_3)$; the quartic $e_2^2-e_4$ is smooth ([check](../checks/fable_remaining_archive_check.py#L773-L793)). This accounts for $3+12$ nodes, hence for all fifteen. So there is no plane cubic and no other plane quartic. A conic needs ten nodes with its residual quintic, so $n\in\{10,15\}$; a plane with ten nodes contains a line, and line, conic and quartic would need fourteen. With a line as component and $n<15$, the residual sextic is irreducible (a second line would make all $\beta_i$ differ by sixth roots of unity; a conic or cubic component needs fourteen or fifteen nodes) and has $n-6\in\{0,2,4\}$ nodes: geometric genus $16-n\ge 6$. An irreducible section has $n\le 6$ and geometric genus $15-n\ge 9$. $\square$

The same argument applies to every $N$: sections of $X_N$ by planes with all $a_i\ne0$ are nodal, and their nodes are the vanishing sums $\sum\beta_i\mu_i=0$ with $\mu_i^{N-1}=1$. The census was run for $N=7$ only.

### 4.6 Quartics with a Klein four-group of symmetries

**Proposition 4.6 [derived] [computed].** Let $k\ne 0$ and let $p,q$ be binary quadratic forms in $\sigma=x_0+x_2$, $\tau=x_1+x_3$ such that the curve $\{x_0x_2=p,\ x_1x_3=q\}$ lies on $x_0^7+x_2^7+k(x_1^7+x_3^7)=0$. Then $\sigma^2-4p$ and $\tau^2-4q$ are squares of linear forms, so the curve is a union of four lines.

The curves in question are the complete intersections of two quadrics whose pencil consists of forms invariant under both transpositions $x_0\leftrightarrow x_2$, $x_1\leftrightarrow x_3$; the octic curve $E_\lambda$ has this shape at $N=8$.

*Proof.* With the Dickson polynomial, $x^7+y^7=D_7(x+y,xy)$ and $D_7(\sigma,p)=-7\sigma\prod_{j=1}^3(p-w_j\sigma^2)$, where $1/w_j$ are the roots of $X^3-7X^2+14X-7$. The condition is $\sigma\prod_j(p-w_j\sigma^2)=-k\,\tau\prod_j(q-w_j\tau^2)$. So $\tau$ divides one factor $p-w_i\sigma^2$ and $\sigma$ one factor $q-w_j\tau^2$, which fixes the $\sigma^2$-coefficient of $p$ and the $\tau^2$-coefficient of $q$. If $p=w_i\sigma^2$ the claim holds. Otherwise one checks that the remaining coefficients of $p-w_i\sigma^2$ and $q-w_j\tau^2$ are nonzero, and after cancelling $\sigma\tau$ two binary quintics must have the same roots. In the coordinate $\tau/\sigma$ the left roots are $v_0$ and two pairs with sum $v_0$ and products in ratio $(w_i-w_k)/(w_i-w_l)$; the right side has the same structure in the inverse coordinate. Normalizing $v_0=1$, the five points are $\{1,r,1-r,r',1-r'\}$, and the matching is one of fifteen labelled systems of two quadratic equations in $(r,r')$. They have 48 solutions in all; 8 are excluded because a point is zero or the two products agree; 16 miss the six admissible ratios by at least $0.2449$; the remaining 24 are three real configurations in eight labellings each, defined over the cyclic cubic field of $t^3-t^2-2t+1$, and for each both discriminants vanish exactly ([check](../checks/fable_remaining_archive_check.py#L452-L649)). The same ansatz at $N=8$ returns $E_\lambda$ with non-square discriminants. $\square$

The enumeration is carried out at 60 significant digits with a resultant cross-check of the solution count, and the survivors are confirmed in exact arithmetic over the cubic field.

### 4.7 Numerical searches

Levenberg–Marquardt from random complex starts, classified by a discriminant; counts only.

| Target on $X_N$ | $N$ | Starts | Zero residual | Smooth | Reading |
|---|---|---|---|---|---|
| Complete intersection of two quadrics | 6 | 12,000 | 3,660 | 1,035 | known elliptic quartics found |
| | 8 | 50,000 | 18,098 | 58 | $E_\lambda$ found |
| | **7** | 100,000 | 34,240 | **0** | only degenerate solutions |
| Plane cubic | 4 | 300 | 300 | 268 | planes through a line (control) |
| | 5, 6, 8, 9 | 5,000; 10,000; 10,000; 3,000 | 2,423; 1,355; 1,392; 532 | 0 | |
| | **7** | 40,000 | 6,377 | **0** | agrees with Theorem 4.5 |

A further census of 6,000 plane-cubic starts at $N=7$ with 1,500 iterations each ended with residual below $10^{-18}$ (1,097 starts, all with a singular cubic) or above $10^{-4}$ (4,903), with nothing in between. Both searches are optional modes of the checker ([quartic](../checks/fable_remaining_archive_check.py#L29-L122), [cubic](../checks/fable_remaining_archive_check.py#L125-L271)); the logs are scratch data and are not in the repository.

### 4.8 Status at exponent seven

| Curve on $X_7$ off the lines | Status | Evidence |
|---|---|---|
| Rational, degree at most five | excluded | [derived] 4.3 |
| Rational or elliptic, in a plane | excluded | [derived] [computed] 4.5 |
| Elliptic, degree three | excluded (such a curve is planar) | 4.5 |
| Elliptic, contact degree one (degrees 7, 49, 343 with stabilizer) | excluded | [read] earlier waves |
| Elliptic, degree four: a smooth intersection of two quadrics | excluded with the Klein symmetry of 4.6; otherwise no example in 34,240 solutions | [derived] [computed]; search |
| Elliptic of degree at least five; rational of degree at least six, non-planar | **open** | not examined |

**[read]** Literature, at abstract level only: a 2015 list of open problems ([arXiv:1509.02225](https://arxiv.org/pdf/1509.02225)) records $n=7$ and $n=8$ as undecided for meromorphic solutions of $f^n+g^n+h^n=1$; a rational or elliptic curve on $X_7$ would give such a solution. I found no source that exhibits or excludes one. The count of $3N^2$ lines is classical ([arXiv:2209.04229](https://arxiv.org/pdf/2209.04229)). The conflict in the exponent-eight literature is already in the wiki ([03-diophantine-engine.md](../../wiki/pages/03-diophantine-engine.md#L49)).

### 4.9 The bridge from VojtaConjecture for exponents at least nine

**[derived]** `VojtaExplicitWith` ([L334–L345](../../statements_only/statements_only/VojtaConjecture.lean#L334-L345)) quantifies over every `Data` of every size $g$, so explicit data for $(\mathbb P^2,\text{four lines})$ would give the inequality of 4.1 with explicit constants, one application at $\varepsilon=1/20$ serving all $N\ge 9$. Its exceptional set ([L312–L314](../../statements_only/statements_only/VojtaConjecture.lean#L312-L314)) contains the zero loci of all integer polynomials of bounded size in the atlas coordinates, and the bound grows with $[F:\mathbb Q]$. On such a curve $Z\subset\Pi$ of degree $\delta$, other than the three diagonal lines, the points $y=c\,x^N$ are governed by the orbifold structure with multiplicity $N/\gcd(N,m_P)$ at the points over $D$, and the identity of 4.3 gives the uniform margin

$$\chi_{\mathrm{orb}}(Z)\ \ge\ \frac{(N-8)\,\delta}{3N}\ \ge\ \frac{\delta}{27}\qquad(N\ge 9).$$

So the curve case closes with a margin independent of $N$ and of $Z$. What is missing for an arrow `VojtaConjecture.Statement → OffLines` restricted to $N\ge 9$ is the construction of `Data` for the plane with four lines and for the normalization of every plane curve of bounded size, and the bookkeeping of the resulting iterated constants against $\operatorname{ack}(13,\cdot)$. At $N=7$ the margin is negative and the bridge needs the geometry of this section.

## 5. The other fourteen files

### 5.1 TorsionConjecture

`Torsion` ([L82–L83](../../statements_only/statements_only/TorsionConjecture.lean#L82-L83)) asserts `TorsionCM (bound g d) A` for every abelian variety of dimension at most $g$ over a number field of degree at most $d$, with `bound g d` $=(\operatorname{ack}(6,g+9)\,d)^{\operatorname{ack}(6,g+9)}$ ([L43](../../statements_only/statements_only/TorsionConjecture.lean#L43)). `TorsionCM X A` ([L70–L72](../../statements_only/statements_only/TorsionConjecture.lean#L70-L72)) has two clauses: at most $X$ geometric torsion points are fixed by every $s\in\operatorname{Gal}(\overline{\mathbb Q}/K)$ that fixes all `IsCM` elements ([L68](../../statements_only/statements_only/TorsionConjecture.lean#L68)), and at most $X$ torsion points are $K$-rational.

1. **[lean-direct]** `CMFieldProperties` ([L74–L75](../../statements_only/statements_only/TorsionConjecture.lean#L74-L75)) is a theorem ([torsion_cmFieldProperties](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L662)), so `Statement ↔ Torsion` ([torsion_statement_iff](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L682)).
2. **[derived]** The second clause of `TorsionCM` follows from the first: $K$-points inject into geometric points ($\operatorname{Spec}\overline{\mathbb Q}\to\operatorname{Spec}K$ is faithfully flat), the map is a group homomorphism, and its image is fixed by the whole Galois group. Not formalized; it needs the scheme-theoretic injectivity.
3. **[read]** The `IsCM` elements form the field $\mathbb Q^{\mathrm{tr}}(i)$ ([03-diophantine-engine.md](../../wiki/pages/03-diophantine-engine.md#L61)), so the first clause counts the torsion of $A$ over $K\cdot\mathbb Q^{\mathrm{tr}}(i)$. This field contains $\mathbb Q^{\mathrm{ab}}$.
4. **[derived]** Contradiction hunt in the shape of the bound.
   - A bound independent of $d$ would be false ($K=\mathbb Q(E[N])$); the statement has a polynomial in $d$.
   - CM curves are the natural danger, because their torsion generates abelian extensions. Let $E$ have complex multiplication by an order $\mathcal O$ of $K'\subseteq K$, let $c$ be a complex conjugation and $F\supseteq K\cdot c(K)$ a field of degree at most $6d$ over $K$ over which an isogeny $E\to E^{c}$ is defined. For $g\in\operatorname{Gal}(\overline{\mathbb Q}/F)$ acting on $E[N]\cong\mathcal O/N$ by $u$, the commutator $[c,g]$ fixes $K$ and $\mathbb Q^{\mathrm{tr}}(i)$ and acts by $\bar u/u$. So a torsion point over $K\cdot\mathbb Q^{\mathrm{tr}}(i)$ is killed by $\bar u-u$ for all $u$ in a subgroup of $(\mathcal O/N)^\times$ whose index is bounded by a polynomial in $d$. At an inert or a split prime $p$ this forces $p$ to be at most that index plus one. At a ramified prime $\mathfrak p$ it is no condition on $E[\mathfrak p]$: **the points of $E[\mathfrak d]$, $\mathfrak d$ the product of the ramified primes, are always counted**, and there are about $\operatorname{rad}(D_{K'})$ of them while $d\ge2h(D_{K'})$. The statement is therefore true for CM curves only because class numbers grow like a power of the discriminant, and it implies an explicit bound of that kind. This consequence is in the wiki ([10-verified-building-blocks.md](../../wiki/pages/10-verified-building-blocks.md#L69)); it is consistent with Siegel's theorem and stronger than the effective lower bounds for class numbers.
   - If $K$ has a real place and the image of Galois on $E[p]$ contains $\mathrm{SL}_2(\mathbb F_p)$, $p\ge5$, then complex conjugation acts with eigenvalues $\pm1$, the normal subgroup generated by its commutators contains $\mathrm{SL}_2(\mathbb F_p)$, and no point of order $p$ is counted.
5. **[inferred]** Qualitative finiteness of torsion over $\mathbb Q^{\mathrm{tr}}(i)$-type fields is consistent with the known finiteness results for totally real and abelian extensions; I did not recheck sources for this.

No contradiction.

### 5.2 HeightConjecture and the dimension-one arrow from field abc

**Anatomy [read].** `ForAllVarieties` ([L217–L223](../../statements_only/statements_only/HeightConjecture.lean#L217-L223)) quantifies over $n$, a number field $K\subset\overline{\mathbb Q}$, an abelian variety $A/K$ of dimension $g$, a finite set $S$ outside which $A$ has good reduction and a regular top form $m$, and applies a predicate to

$$H=\Bigl(\frac g2+\frac1{n+1}\Bigr)\frac{\sum_{w\in S}\log N(w)+\log|D_K|}{[K:\mathbb Q]}+\operatorname{ack}(28,\,g+n+[K:\mathbb Q]+5).$$

`DegreeBelow m 𝔞 H` ([L196–L199](../../statements_only/statements_only/HeightConjecture.lean#L196-L199)) says $-\bigl(\log N(I)/[L':\mathbb Q]+\tfrac12\sum_\sigma\log\|m\|_\sigma^2/[L:\mathbb Q]\bigr)\le H$ for the fractional ideal $I$ of multipliers that make the form regular on a model: this is the Faltings height of the model, computed with $m$ and independent of $m$ by the product formula. The five conjuncts ([L303–L308](../../statements_only/statements_only/HeightConjecture.lean#L303-L308)) are then:

| Conjunct | Content |
|---|---|
| `StableHeightWith` ([L291–L292](../../statements_only/statements_only/HeightConjecture.lean#L291-L292)) | the stable height is a greatest lower bound (well-definedness: semistable reduction and the lower bound for Faltings heights) and $h_{\mathrm{st}}(A)\le H$ |
| `StableNeronHeightWith` ([L225–L230](../../statements_only/statements_only/HeightConjecture.lean#L225-L230)) | the same bound for Néron or proper smooth models after a finite extension |
| `DegreeIsStable` ([L284–L289](../../statements_only/statements_only/HeightConjecture.lean#L284-L289)) | with semiabelian reduction the Néron model computes the stable height |
| `SlopeSharp` ([L294–L297](../../statements_only/statements_only/HeightConjecture.lean#L294-L297)) | no slope $a<g/2$ works, over every $K$ and for every $g\ge1$ |
| `AllVarietiesOccurInFamilies` ([L232–L236](../../statements_only/statements_only/HeightConjecture.lean#L232-L236)) | the bad set is finite and the regular forms are a $K$-line |

The one arithmetic assertion is $h_{\mathrm{st}}(A)\le(\tfrac g2+\varepsilon)\,(\log\operatorname{rad}_S+\log|D_K|)/[K:\mathbb Q]+C$, the height conjecture with slope $g/2$. I read `stableHeight` as the stable Faltings height up to an additive constant depending on $g$; the identification with the archive's scheme-theoretic encoding was not re-derived line by line.

**[derived] [computed] `SlopeSharp` is true.** For $a<0$ enlarge $S$. For $0\le a<g/2$ take $A=E_k^{\,g}$ with $E_k$ the Frey curve of $1+(2^k-1)=2^k$, base-changed to $K$. Then $h_{\mathrm{st}}(A)=g\,h_{\mathrm{st}}(E_k)\ge g\bigl(\tfrac k2\log2-O(\log k)\bigr)$, since $h(j)=6k\log2+O(1)$ and $h_{\mathrm{st}}\ge h(j)/12-\tfrac12\log(1+h(j))-O(1)$, while the normalized radical is at most $(k+1)\log2$ because $\sum_{w\mid p}\log N(w)\le[K:\mathbb Q]\log p$. So the difference grows like $(\tfrac g2-a)k\log 2$ ([check](../checks/fable_remaining_archive_check.py#L342-L360), with $h(j)/12$ as proxy).

**Proposition 5.2 [derived].** `SharpInequalityFixedDegree` of `AbcInequalityFields` ([L68](../../statements_only/statements_only/AbcInequalityFields.lean#L68), with `SharpInequalityAt` at [L45–L47](../../statements_only/statements_only/AbcInequalityFields.lean#L45-L47)) implies, for every elliptic curve $E$ over a number field $K$ of degree $d$, every finite $S$ containing its bad primes and every $n$,

$$h_{\mathrm{st}}(E)\ \le\ \Bigl(\frac12+\frac1{2(n+1)}\Bigr)\frac{\sum_{v\in S}\log N(v)+\log|D_K|}{d}+\frac12\,2^{2^{((6d+3)!)^{160}(n+2)^2}}+c_0,$$

with an absolute constant $c_0$. The archive's bound $H$ at $g=1$ has the larger slope $\tfrac12+\tfrac1{n+1}$ and the larger constant $\operatorname{ack}(28,n+d+6)$.

*Proof.* (i) Let $L=K(E[2])$, of degree $d'\le 6d$ over $\mathbb Q$. Over $L$ the curve is a quadratic twist of $y^2=x(x-1)(x-\lambda)$ with $\lambda\in L\setminus\{0,1\}$, and $j=2^8(\lambda^2-\lambda+1)^3/(\lambda^2(\lambda-1)^2)$, so $h(j)\le6h(\lambda)+O(1)$ ([check](../checks/fable_remaining_archive_check.py#L806-L812)).

(ii) $h_{\mathrm{st}}(E)\le h(j)/12+O(1)$. The finite part of $12h_{\mathrm{st}}$ is the finite part of $h(j)$. At an archimedean place the term is $-\log\bigl(|\Delta(\tau)|(\operatorname{Im}\tau)^6\bigr)$ with $\tau$ in the fundamental domain, and $-\log|\Delta(\tau)|\le\log^+|j(\tau)|+O(1)$, $\operatorname{Im}\tau\ge\sqrt3/2$. The logarithmic term of the usual comparison is needed only for the lower bound.

(iii) The abc inequality for $\lambda\in L$ with $\varepsilon=1/(n+1)$: $h(\lambda)\le(1+\varepsilon)\bigl(\operatorname{rad}_L(\lambda)+\log|D_L|/d'\bigr)+2^{2^{((d'+3)!)^{160}(n+2)^2}}$, where $\operatorname{rad}_L(\lambda)$ sums $\log N(w)/d'$ over the primes at which $\lambda$ or $\lambda-1$ is not a unit ([L19–L21](../../statements_only/statements_only/AbcInequalityFields.lean#L19-L21)).

(iv) Bookkeeping at a prime $v$ of $K$ not dividing 6, with $e_w,f_w$ for the primes $w\mid v$ of $L$. If $v\notin S$, then $v$ is unramified in $L$ and $j$ is integral at every $w\mid v$, which forces $\lambda$ and $\lambda-1$ to be units: no contribution. If $v\in S$, the radical contributes at most $\sum_wf_w\log N(v)$ and, ramification being tame, the relative discriminant contributes $\sum_w(e_w-1)f_w\log N(v)$. The sum is $\sum_we_wf_w\log N(v)=[L:K]\log N(v)$, that is $\log N(v)/d$ after normalization by $d'$. **Radical and different together cost exactly one $\log N(v)/d$.**

(v) The primes above 2 and 3 contribute an absolute constant to $\operatorname{rad}_L+\log|D_L|/d'$, because $[L:K]$ divides 6. Hence $\operatorname{rad}_L(\lambda)+\log|D_L|/d'\le\bigl(\sum_{v\in S}\log N(v)+\log|D_K|\bigr)/d+O(1)$, and (i)–(iii) give the claim. $\square$

Step (iv) is the equality case of the conservation law recorded for W4-06, radical plus different under a finite extension with tame branching supported on the bad set ([12-stage-b-plan-review.md](../../wiki/pages/12-stage-b-plan-review.md#L86)), applied to $K(E[2])/K$. The proposition is the first arrow into `HeightConjecture`; the Wave 4 atlas lists the file as needing abelian-variety machinery ([webui_audit_w4_08_carbon.md](../wave-04/webui_audit_w4_08_carbon.md#L147)). It is a paper proof: a Lean version needs the identification of `stableHeight` in dimension one and an explicit value for $c_0$. It covers the inequality of `StableHeightWith` in dimension one only, not the file.

**Comparison with `SzpiroConjecture` [derived].**

1. `OverRationals` ([L182–L186](../../statements_only/statements_only/SzpiroConjecture.lean#L182-L186)) bounds $\max(|c_4|^3,c_6^2,1728|\Delta|)$ by $B^{12}$, $B$ = `sizeRoot` ([L170–L171](../../statements_only/statements_only/SzpiroConjecture.lean#L170-L171)) of the conductor. For a semistable curve over $\mathbb Q$ this gives $h_{\mathrm{st}}\le\log B+O(1)$ with slope $\tfrac{1+\varepsilon}{2(1-5\varepsilon)}=\tfrac12+\tfrac3{n+1}$ at $\varepsilon=1/(n+6)$. So `OverRationals` at index $3n'+2$ gives the instance $K=\mathbb Q$, $g=1$, semistable, of the height inequality with slope exactly $\tfrac12+\tfrac1{n'+1}$ ([check](../checks/fable_remaining_archive_check.py#L813-L818)), and its constant $\operatorname{tower}(3,\cdot)$ is far below $\operatorname{ack}(28,n'+7)$. With additive reduction the conductor exponent two costs $\tfrac12\log p$ more than the height inequality allows.
2. `OverField` ([L81–L85](../../statements_only/statements_only/SzpiroConjecture.lean#L81-L85)) bounds the minimal discriminant only, which is the non-archimedean part of $12h$. It gives no bound for the archimedean part of $h(j)$, so no arrow to `HeightConjecture`.
3. Conversely the dimension-one height inequality gives $\log|\Delta_{\min}|\le12h_{\mathrm{st}}+\dots$ with a loss of up to $10\log N(v)$ at an additive, potentially good prime, where the stable height sees nothing. Against Szpiro's allowance $(6+\varepsilon)\cdot2\log N(v)$ this is $4\log N(v)$ too much, and the constants ($\operatorname{ack}(28,\cdot)$ against a tower) go the wrong way.

The two files are incomparable. `BogomolovMiyaokaYau` gives no arrow either: its constant is only asserted to be computable ([L313–L314](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L313-L314)), while `HeightConjecture` prints $\operatorname{ack}(28,\cdot)$.

### 5.3 LangSilvermanConjecture

All three conjuncts ([L376–L377](../../statements_only/statements_only/LangSilvermanConjecture.lean#L376-L377)) use $B=(2[K:\mathbb Q])^{\operatorname{ack}(32,\dim A)}$ ([L352–L353](../../statements_only/statements_only/LangSilvermanConjecture.lean#L352-L353)) and the canonical height `canon` of a projective embedding ([L330](../../statements_only/statements_only/LangSilvermanConjecture.lean#L330)), normalized by the degree. `Generates S` ([L322–L323](../../statements_only/statements_only/LangSilvermanConjecture.lean#L322-L323)) says that for some $n\ne0$ the points $Q$ with $nQ$ in the $\operatorname{End}$-module of $S$ are Zariski dense.

- `LangSilverman` ([L355](../../statements_only/statements_only/LangSilvermanConjecture.lean#L355)): for a generating point $P$, `Below A (B·ĥ(P))` ([L335–L342](../../statements_only/statements_only/LangSilvermanConjecture.lean#L335-L342)): $1$, the logarithm of the radical of the bad primes, the stable height and the heights of semistable or proper models are all at most $B\,\hat h(P)$.
- `OverGround` ([L370–L372](../../statements_only/statements_only/LangSilvermanConjecture.lean#L370-L372)): the Faltings height over $K$ itself (`Over`, [L367–L368](../../statements_only/statements_only/LangSilvermanConjecture.lean#L367-L368)) is at most (i) $B\,\hat h(P)$ for a generating point, (ii) $B\,t$ when the points of height at most $t$ generate, (iii) $(Br)^r\operatorname{Reg}(P_1,\dots,P_r)$ for independent generating points.
- `HeightGap` ([L357–L359](../../statements_only/statements_only/LangSilvermanConjecture.lean#L357-L359)): $\hat h(P)\ge1/B$ off torsion, and a subgroup of rank at most $r$ has at most $B(\lfloor\sqrt{BT}\rfloor+1)^r$ points of height at most $T\in\mathbb N$.

1. **[lean-direct]** Clause (i) follows from clause (ii) ([langSilverman_overGround_of_core](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L984), [langSilverman_statement_iff_core](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1006)).
2. **[derived] [computed] Clause (iii) follows from clause (ii) and the first clause of `HeightGap`.** Let $\lambda_1\le\dots\le\lambda_r$ be the successive minima of $\Lambda=\bigoplus\mathbb ZP_i$ for $\sqrt{\hat h}$, attained at independent $Q_1,\dots,Q_r\in\Lambda$. Minkowski's second theorem with $\gamma_r\le r$ gives $\operatorname{Reg}\ge r^{-r}\prod\lambda_i^2\ge r^{-r}B^{-(r-1)}\lambda_r^2$, using $\lambda_i^2\ge1/B$. So $(Br)^r\operatorname{Reg}\ge B\lambda_r^2$. With $k=[\Lambda:\bigoplus\mathbb ZQ_i]$ one has $k\cdot\operatorname{module}(\{P_i\})\subseteq\operatorname{module}(\{Q_i\})$, because the module is generated by images under endomorphisms; so $\{Q:\hat h(Q)\le\lambda_r^2\}$ generates, with multiplier $kn$. Clause (ii) gives `Over A (B λ_r²)`, and `Over` is monotone in its bound. For $r=0$ the hypothesis `Generates ∅` fails when $\dim A\ne0$, since the $K$-rational $n$-torsion is finite. So the constant $(Br)^r$ is exactly what Minkowski's theorem produces ([check](../checks/fable_remaining_archive_check.py#L361-L382)). Not formalized.
3. **[derived]** The count in `HeightGap` is not a formal consequence of its gap with the same $B$: packing gives $(2\sqrt{BT}+1)^r$ per torsion coset from a gap $1/B$. It does follow from a torsion bound $B$ and a gap $16/B$, since then the count per coset is at most $(1+\tfrac12\sqrt{BT})^r\le(\lfloor\sqrt{BT}\rfloor+1)^r$ for $T\ge1$. At $T=0$ it is the torsion bound $\#A(K)_{\mathrm{tors}}\le(2d)^{\operatorname{ack}(32,g)}$, which `TorsionConjecture.Torsion` implies at the level of constants ($(ad)^a\le(2d)^{\operatorname{ack}(32,g)}$ for $a=\operatorname{ack}(6,g+9)$, $g\ge1$), modulo matching the two files' encodings of abelian varieties.
4. **[derived]** Contradiction hunt on the count. A violation needs a Mordell–Weil lattice of rank above about $2.5\,\log_2B=2.5\operatorname{ack}(32,g)\log_2(2d)$ whose density at minimum $1/B$ is near the upper bounds for sphere packings. Multiquadratic fields give rank growing with $d$, but the lattice is an orthogonal sum over the twists with minima far above $1/B$, and the count holds with room. No contradiction.

`LangSilverman` and `OverGround` use different predicates (`Below` with the conductor and stable models, `Over` with the height over $K$); neither implies the other.

### 5.4 BogomolovMiyaokaYau

`BoundsWith g d ε A` ([L280–L288](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L280-L288)) concerns a curve $C/F$ of genus $g$ with a stable model after base change to $E$, and two invariants: $\kappa$, the difference of the two `detDegree`s ([L185–L187](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L185-L187)) of the Hodge bundles of weight two and one, and $\delta$, the thickness-weighted number of nodes ([L250–L251](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L250-L251)), both divided by $[E:F]$. With $\Delta=\log|D_F|$, $N_l=\log N(l)$, $\nu_l$ the minimal number of geometric nodes ([L242–L243](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L242-L243)) and $\tau_l$ of [L247–L248](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L247-L248), it asserts finiteness of the bad set and

$$\begin{aligned}\kappa&\le(2g-2+\varepsilon)\Delta+(1+\varepsilon)\textstyle\sum_l\min(2g-2,3\nu_l)N_l+A, &\delta&\le(4g+2+\varepsilon)\bigl(\Delta+\textstyle\sum_{\nu_l\ne0}N_l\bigr)+A,\\ \kappa&\le(2g-2+\varepsilon)\Delta+\textstyle\sum_{\nu_l\ne0}(\tau_l+\varepsilon)N_l+A, &\delta&\le(4g+2+\varepsilon)\Delta+\textstyle\sum_{\nu_l\ne0}\bigl(\tfrac{2g+1}{g-1}\tau_l+\varepsilon\bigr)N_l+A.\end{aligned}$$

1. **[lean-direct]** For $g\ge2$ and $\varepsilon\ge0$ the first line follows from the finiteness clause and the second line ([bmy_boundsWith_iff_core](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1201)): $\tau_l\le\min(2g-2,3\nu_l)$, $\tau_l\le 2g-2$ and $\tfrac{2g+1}{g-1}(2g-2)=4g+2$.
2. **[computed] [derived]** `rho` ([L245](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L245)) is the minimum over $\alpha\in[0,1]$ of $\alpha(2g-2)+3(1-\alpha)^2s$, the optimized boundary-weighted orbifold inequality, with $s=\sum_q1/e_q$ over the nodes of thickness $e_q$ ([check](../checks/fable_remaining_archive_check.py#L288-L341)).
3. **[derived]** Calibration. By Mumford's isomorphism and Noether's formula $\kappa$ is the arithmetic self-intersection $\omega^2$, so the first column is the arithmetic Bogomolov–Miyaoka–Yau inequality with the local terms bounded by a radical, not by the thickness; the thickness-weighted form is the one known to fail (recalled from the literature, not rechecked). The second column is the discriminant bound. The slopes satisfy $(2g-2)+(4g+2)=6g=12\cdot\tfrac g2$ and $(8+\tfrac4g)\tfrac g2=4g+2$, matching `HeightConjecture` and the slope inequality; the wiki records this calibration ([03-diophantine-engine.md](../../wiki/pages/03-diophantine-engine.md#L35)). I did not re-derive the archimedean normalization of `detDegree` (integrals of exponent $2/m$, [L162–L167](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L162-L167)) against the Arakelov metric line by line.
4. **[derived]** The identity conjuncts are classical: `RankEq` ([L271–L272](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L271-L272)) is Riemann–Roch on the stable model, ranks $g$ and $(2m-1)(g-1)$; `FibreIdentities` ([L274–L278](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L274-L278)) characterizes models by proper flat morphisms with smooth or nodal geometric fibres; `GlobalModel` ([L300–L301](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L300-L301)) holds for any curve over $\mathbb Q$ of genus at least two with semistable reduction everywhere, for instance $X_0(37)$. `SectionIdentities`, `DegreeIdentities` and `NodeIdentities` ([L194–L234](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L194-L234)) were read as base-change and normalization identities and not proved here.
5. Larger $\varepsilon$ only weakens `BoundsWith`, since $\Delta\ge0$ and $N_l\ge0$, so the quantifier $1/(n+1)\le\varepsilon$ in `ComputableBounds` is harmless.

No contradiction.

### 5.5 ZilberPinkConjecture and ZilberPinkHeights

**Definitions [read].** For a lattice $L$ in a semisimple Lie algebra, a base point $J_0$ and an arithmetic group $\Gamma$, the archive's closed sets ([L62–L64](../../statements_only/statements_only/ZilberPinkConjecture.lean#L62-L64)) are zero loci in the Hermitian domain of $\Gamma$-automorphic forms `IsForm` ([L53–L60](../../statements_only/statements_only/ZilberPinkConjecture.lean#L53-L60)); subvarieties are irreducible nonempty closed sets ([L66–L68](../../statements_only/statements_only/ZilberPinkConjecture.lean#L66-L68)); the dimension is the supremum of lengths of chains ([L70–L73](../../statements_only/statements_only/ZilberPinkConjecture.lean#L70-L73)); special sets are $\Gamma$-saturations of the period points in a rational Lie subalgebra ([L78–L80](../../statements_only/statements_only/ZilberPinkConjecture.lean#L78-L80)); `defect`, `Optimal`, `Atypical` and `AtypFinite` are at [L82–L95](../../statements_only/statements_only/ZilberPinkConjecture.lean#L82-L95). `PureShimura.ZilberPink` ([L103–L106](../../statements_only/statements_only/ZilberPinkConjecture.lean#L103-L106)) is `WellDefined` ([L97–L101](../../statements_only/statements_only/ZilberPinkConjecture.lean#L97-L101)), finiteness of optimal subvarieties, and `AtypFinite`. The mixed half uses the abstract package `OptimalSubvarieties` ([L120–L151](../../statements_only/statements_only/ZilberPinkConjecture.lean#L120-L151)).

**Theorem 5.5 [lean-direct].** In the pure setting, and in the abstract setting of `OptimalSubvarieties`, the atypical-finiteness clause follows from the bound on chains, the existence of least special sets and the finiteness of optimal subvarieties ([zilberPink_pure_atypFinite_of_wellDefined_optFinite](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1460), [zilberPink_abstract_atypFinite_of_optFinite](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1476)). Consequently:

- `PureShimura.ZilberPink` is equivalent to `WellDefined` together with finiteness of optimal subvarieties ([zilberPink_pure_iff_core](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1494));
- **`ZilberPinkConjecture.Statement` is equivalent to the conjunction of `WellDefined` for all pure data, the five foundational clauses of `ZilberPinkHolds` for all mixed data, and the two `EffectiveBound`s** ([zilberPink_statement_iff_core](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1509)). All four finiteness clauses are derived: `OptFinite` from the effective bounds ([L767](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L767), [L812](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L812)), `AtypFinite` from `OptFinite`;
- **`ZilberPinkHeights.Statement` together with `WellDefined` for all pure data implies `PureShimura.ZilberPink`** ([zilberPinkHeights_statement_implies_pure_zilberPink](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1549)), through the optimal-finiteness arrow ([L953](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L953)).

*Proof of the collapse* (the generic lemma is at [L1331](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1331)). Chains of subvarieties lie in the ambient set, so their lengths are bounded; hence the dimension is monotone, and strictly monotone on subvarieties (append the larger one to a longest chain of the smaller). For a subvariety $W$ with least special set $\langle W\rangle$, the infimum in `defect` is attained at $\langle W\rangle$, so $\operatorname{defect}W=\dim\langle W\rangle-\dim W$. Let $W$ be atypical for $(S,V)$ through a special $T\subseteq S$. Among the subvarieties $W'$ with $W\subseteq W'\subseteq V$ and $\operatorname{defect}W'\le\operatorname{defect}W$ choose $W^*$ of largest dimension. Then $W^*$ is optimal in $V$: a strictly larger $W'\subseteq V$ of defect at most $\operatorname{defect}W^*$ would belong to the family and have larger dimension. And $W^*$ is atypical for $(S,V)$ through $T^*=\langle W^*\rangle$: $T^*\subseteq S$ by leastness; a subvariety $Y$ with $W^*\subsetneq Y\subseteq V\cap T^*$ has $\langle Y\rangle\subseteq T^*$ and larger dimension, so smaller or equal defect, against optimality; and $\dim T^*-\dim W^*\le\dim\langle W\rangle-\dim W\le\dim T-\dim W<\dim S-\dim V$. So the optimal subvarieties of $V$ that are atypical form a finite family covering every atypical one. $\square$

This is the abstract form of the known equivalence between the optimal and the atypical formulation; the point is that it holds verbatim for the archive's definitions, with only two of the four well-definedness clauses as input (the bound on chains and the least special sets). It corrects the Wave 4 atlas, which lists `ZilberPinkHeights → ZilberPinkConjecture` as blocked by both `WellDefined` and `AtypFinite` ([webui_audit_w4_08_carbon.md](../wave-04/webui_audit_w4_08_carbon.md#L151)): `AtypFinite` is no obstacle, and `WellDefined` is the only missing hypothesis for the pure half.

**What still blocks a full arrow [derived].** (a) `WellDefined` is not a conjunct of `ZilberPinkHeights.Statement` ([L392–L393](../../statements_only/statements_only/ZilberPinkHeights.lean#L392-L393)). (b) For the mixed half, `HeightsAtMost` ([L380–L381](../../statements_only/statements_only/ZilberPinkHeights.lean#L380-L381)) covers only groups containing an existentially quantified lattice and closed sets cut out over the integers ([L372–L374](../../statements_only/statements_only/ZilberPinkHeights.lean#L372-L374)), while `MixedShimura.ZilberPink` ([L241–L243](../../statements_only/statements_only/ZilberPinkConjecture.lean#L241-L243)) quantifies over every arithmetic group and every subvariety.

**Vacuity and falsity checks.**

1. **[lean-direct]** The size hypotheses of both effective bounds are met by every arithmetic datum for some $s$ ([zilberPink_pure_small_index](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L753), [zilberPink_mixed_small_index](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L788)), so the bounds are not vacuous.
2. **[derived]** The weight convention is the right one. Frames span the $i$-eigenspace of $\operatorname{ad}J$, which is the holomorphic cotangent space for the complex structure in which the frame set is a complex manifold, and `wt` ([L55–L56](../../statements_only/statements_only/ZilberPinkConjecture.lean#L55-L56)) makes a form of weight $k$ a section of the $k$-th power of the canonical bundle with bounded Petersson norm. With the opposite sign only constants would exist, every positive-dimensional datum would have dimension zero, and `WellDefined` would be false.
3. **[derived]** Special sets are irreducible. For a rational subalgebra $U$, any two period points of the domain in $U_{\mathbb R}$ are conjugate under the connected group of $U_{\mathbb R}$: after conjugation they induce the same Cartan involution on $U_{\mathbb R}$, so both lie in one compact torus, and a compact torus fixes a unique point of a Hermitian symmetric domain of a group whose maximal compact subgroup has full rank. So `domain L J₀ U` ([L75–L76](../../statements_only/statements_only/ZilberPinkConjecture.lean#L75-L76)) is connected, and the clause "special implies subvariety" is not violated by a subalgebra with several components.
4. **[derived]** Degenerate data ($n=0$, compact Lie algebras) give a one-point domain of dimension zero, where all clauses hold.
5. **[inferred]** The uniform count $\operatorname{ack}(22,\delta+s+1)$ ([L268–L269](../../statements_only/statements_only/ZilberPinkConjecture.lean#L268-L269)) is consistent with elementary tests: a finite set cut out in weight $\delta$ has a number of points bounded by an intersection number that depends on $\delta$ and on the covolume, which is bounded in terms of $s$. The mixed foundational clauses were audited only for the collapse and for satisfiability of the size hypotheses.

No contradiction.

### 5.6 EffectiveShafarevich and ShafarevichVarieties

**EffectiveShafarevich.** `SmallModel` ([L93–L95](../../statements_only/statements_only/EffectiveShafarevich.lean#L93-L95)): a smooth curve of genus $g\ge2$ over $F$ with good reduction outside $S$ has a plane model of degree at most $8g-8$ whose coefficient heights sum to at most $\operatorname{ack}(28,g+[F:\mathbb Q]+5)\cdot\bigl(1+\sum_{l\in S}\log N(l)/[F:\mathbb Q]+\log|D_F|\bigr)$ (`HasPlaneModel` at [L25–L27](../../statements_only/statements_only/EffectiveShafarevich.lean#L25-L27), `conductorSize` at [L29–L30](../../statements_only/statements_only/EffectiveShafarevich.lean#L29-L30)).

1. **[derived]** The degree bound is never the obstruction: a generic projection of the tricanonical embedding has degree $6g-6\le8g-8$.
2. **[derived]** The bound is linear in the logarithm of the conductor, so it has the strength of the height conjecture for Jacobians together with a comparison between Faltings height and the height of a model. It is not a consequence of the known effective Shafarevich theorems, which are exponential.
3. **[derived] Quadratic twists are harmless.** A quadratic twist with good reduction outside $S$ changes a hyperelliptic model by a class $u\in F^\times/F^{\times2}$ with $(u)=\mathfrak b\,\mathfrak c^2$, $\mathfrak b$ supported in $S$. Minkowski's theorem in the lattice $\mathfrak c^{-1}$ gives $w$ with $\theta=uw^2$ integral and all conjugates at most $(|D_F|N\mathfrak b)^{1/[F:\mathbb Q]}$, so $h(\theta)\le(\log|D_F|+\sum_{l\in S}\log N(l))/[F:\mathbb Q]$. In particular the twist by a fundamental unit of a real quadratic field with large regulator does not falsify the statement: its class contains a divisor of the discriminant.
4. The case $S=\varnothing$ is vacuous over $\mathbb Q$ and not over general fields.

**ShafarevichVarieties.** `Szpiro` ([L49–L52](../../statements_only/statements_only/ShafarevichVarieties.lean#L49-L52)) gives every smooth form of degree $d\ge3$ with good reduction outside $S$ (`GoodReduction` at [L31–L34](../../statements_only/statements_only/ShafarevichVarieties.lean#L31-L34)) an equivalent form with coefficient heights at most $(2[K:\mathbb Q])^{G(n+d)}\operatorname{cond}S$; `Count` ([L54–L57](../../statements_only/statements_only/ShafarevichVarieties.lean#L54-L57)) gives a set of representatives of size at most $\exp((2[K:\mathbb Q])^{G(n+d)}\operatorname{cond}S)$; both with an existential computable $G$.

5. **[derived]** `Szpiro` implies `Count`. An element of $K$ of relative logarithmic height at most $H$ is a root of an integer polynomial of degree $d_K$ with coefficients at most $2^{d_K}e^H$, so there are at most $\exp((d_K+1)(H+d_K+3))$ of them, and at most that number to the power $\binom{n+d-1}{d}\le2^{n+d}$ of forms. With $H=(2d_K)^{G(n+d)}\operatorname{cond}S$ and $\operatorname{cond}S\ge1$ this is at most $\exp((2d_K)^{G'(n+d)}\operatorname{cond}S)$ for $G'(b)=G(b)+b+6$ ([check](../checks/fable_remaining_archive_check.py#L819-L828)). Not formalized (it needs an explicit Northcott count in Mathlib's height).
6. **[derived]** No arrow between the two files. `ShafarevichVarieties` speaks of reduction of forms, and its general clause ([L218–L228](../../statements_only/statements_only/ShafarevichVarieties.lean#L218-L228)) allows an extension of degree up to $\kappa$ and a hypersurface model; `EffectiveShafarevich` needs a plane model over $F$ itself with an explicit Ackermann constant.

No contradiction.

### 5.7 SharpMordellConjecture and the Mordell comparison files

`Statement` ([L782–L783](../../statements_only/statements_only/SharpMordellConjecture.lean#L782-L783)) has eight top-level conjuncts with 26 leaves.

1. **[lean-direct]** It is equivalent to twelve leaves ([sharpMordell_statement_iff_core](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L492)): `FiniteBad`, `Complete`, `DiscsOfWeil`, `DiscMordell` with $\operatorname{ack}(19,s+5)$, `HeightAckermannBounds`, `CanonicalAckermannBounds`, `DivisorAckermannBounds`, `WeilOfDiscs`, `PsiFibre`, `SplittingProperties`, `PointHeightDiagonal`, `PairHeightDiagonal`. The fourteen derived leaves are `SharpMordellExplicit`, both `SharpMordellAllWith`, `PsiExists`, `SharpMordellAll`, `Comparable`, `PsiOfOne`, `DiscIsPsi`, `SharpMordellDisc`, `Least`, `SharpMordellWith`, `SharpMordell`, `PointedHeight` and `DivisorForms`.
2. **[lean-direct]** The computability halves of the two diagonal conjuncts are unconditional ([sharpMordell_statement_iff_reduced_core](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L568)); the comparison $\operatorname{ack}(19,s+5)\le$ `nestedBound 24 s` is [sharpMordell_ack_le_nestedBound](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L125). The earlier remark on `nestedBound 24` is in the Wave 4 audit ([webui_audit_w4_08_carbon.md](../wave-04/webui_audit_w4_08_carbon.md#L155-L161)).
3. **[computed] Constants against the comparison files** ([check](../checks/fable_remaining_archive_check.py#L383-L427)). `EffectiveMordell.Plane` ([L47–L52](../../statements_only/statements_only/EffectiveMordell.lean#L47-L52)) has the multiplier $(15\delta d)^{2\cdot10^9d}$; `AllDegrees.Mordell` of `EffectiveMordellSharp` ([L103–L105](../../statements_only/statements_only/EffectiveMordellSharp.lean#L103-L105)) has $\delta^{2^{420}}$. The first is smaller up to $d\approx10^{114}$ (at $\delta=4$) and larger beyond, so neither implies the other; the atlas already records this pair as constants-blocked. `SmoothPlane` ([L79–L83](../../statements_only/statements_only/EffectiveMordellSharp.lean#L79-L83)) fits inside the shape of `Plane` on smooth plane curves. All of these are upper bounds, and two upper bounds cannot contradict each other.
4. **[lean-direct]** `UniformMordellCountSharp`: given `Count` ([L107–L108](../../statements_only/statements_only/UniformMordellCountSharp.lean#L107-L108)), a curve over a field of degree $d$ with $g+d+5\le\operatorname{ack}(18,g+4)$ has at most `strongBound g` points, so the hypothesis of `Model` ([L101–L103](../../statements_only/statements_only/UniformMordellCountSharp.lean#L101-L103)) is never met in that range ([L1298](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1298), [L1314](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1314)). `Model` has content only for fields of degree beyond $\operatorname{ack}(18,g+4)$. Known constructions give $\#C(F)\ge[F:\mathbb Q]$, far from violating `Count`.

No constant reversal.

### 5.8 SkolemProblem and SkolemPositivity

1. **[lean-direct]** `SkolemPositivity.Statement` is equivalent to seven of its ten conjuncts ([skolemPositivity_statement_iff_core](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L641)); `SkolemProblem.Statement` to six of its seven, `SkolemDecidable` following from `SkolemZeroSet` ([skolemProblem_statement_iff_core](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1058)).
2. **[derived]** On paper `SkolemProblem.Statement` ([L172–L179](../../statements_only/statements_only/SkolemProblem.lean#L172-L179)) is equivalent to its three explicit conjuncts `skolemBound_explicit`, `skolemZerosPeriodic_explicit`, `positivity_explicit`:
   - `computable_skolemExplicit` is unconditional (earlier Lean result, [DirectArrow_Constants_Skolem_Roth.lean](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L249));
   - `SkolemZeroSet` ([L35–L37](../../statements_only/statements_only/SkolemProblem.lean#L35-L37)) follows from `skolemZerosPeriodic_explicit` ([L114](../../statements_only/statements_only/SkolemProblem.lean#L114)): beyond $B=$ `skolemExplicit` the zero set is periodic modulo $P=$ `skolemPeriod`, so it is the list of zeros up to $B$ together with the progressions $(k_0,P)$ for the zeros $k_0\in(B,B+P]$, and both functions are computable;
   - `positivityDecision` ([L156–L158](../../statements_only/statements_only/SkolemProblem.lean#L156-L158)) follows from the second half of `positivity_explicit` ([L168](../../statements_only/statements_only/SkolemProblem.lean#L168)) by checking the terms up to `signsExplicit`.
   Not formalized: the last two need `Computable` plumbing for list-valued functions.
3. **[derived]** The period is sound. `skolemPeriod N` ([L72](../../statements_only/statements_only/SkolemProblem.lean#L72)) is a multiple of the order of every root of unity among the ratios of characteristic roots: such a root lies in a field of degree at most $N!$, so its order $m$ has $\varphi(m)\le N!$ and $m\le$ `torsionBound N!`. The open content is the threshold.
4. **[read]** Between the files: the earlier arrows `SkolemPositivity → positivityDecision` and the atlas verdicts stand ([webui_audit_w4_08_carbon.md](../wave-04/webui_audit_w4_08_carbon.md#L126)). `SkolemPositivity` does not give the explicit tower conjuncts, and `SkolemProblem` treats only simple recurrences for positivity ([L47–L55](../../statements_only/statements_only/SkolemProblem.lean#L47-L55)), so it does not give `SkolemPositivity`.

No contradiction.

### 5.9 ErdosSzemeredi

`SumProductWith` ([L43–L46](../../statements_only/statements_only/ErdosSzemeredi.lean#L43-L46)) is a three-set statement: for finite $A,B,C$ in a number field of degree at most $d$, of sizes at most $N\ge\operatorname{tower}(9,10^9(n+1)^2+d)$ and with $0\notin A\cup C$, either $|A+B|>|A||B|N^{-1/(n+1)}$ or $|AC|>|A||C|N^{-1/(n+1)}$. `ManyTerms` follows from `ThreeSets` by an earlier Lean arrow ([DirectArrow_AbcRel_Erdos_Faltings.lean](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L327)).

**[derived] Counterexample hunt, nothing found.**

- $|A|\le N^{1/(n+1)}$ is trivial, since $|A+B|\ge|B|$.
- $A$ an interval: the sum alternative fails for an interval $B$, and then $|AC|$ must be small for some $C$. For $C$ an interval the deficit is the multiplication-table factor, a power of $\log N$; for $C$ a set of smooth numbers with $|C|\le N$ the gain is bounded, because $\Psi(X,y)=N$ with $y=|A|$ forces $u=\log X/\log y$ to be bounded.
- $A$ a geometric progression: $|A+B|\ge cN^2$ for intervals and for geometric progressions $B$.
- Boxes of algebraic integers in a field of degree $d$: the unit group lowers $|AA|$ by a factor $(\log N)^{d-1}$ only, and $N^{1/(n+1)}$ exceeds every power $(\log N)^{d}$ at the printed threshold.
- Roots of unity and subgroups give small product sets only for $N$ about $d^{d}$, far below the threshold.

The analysis of the cited source is in the wiki ([03-diophantine-engine.md](../../wiki/pages/03-diophantine-engine.md#L59)).

### 5.10 VojtaConjecture

1. **[lean-direct]** `Statement` ([L384–L386](../../statements_only/statements_only/VojtaConjecture.lean#L384-L386)) is equivalent to `vojtaExplicit` ([vojta_statement_iff_explicit](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L726)): `vojtaBothDegrees` is the special case of a trivial extension.
2. **[derived]** `VojtaExplicitWith` ([L334–L345](../../statements_only/statements_only/VojtaConjecture.lean#L334-L345)) asserts that `Data` exists and gives the inequality for every `Data` of every size. The exceptional set ([L312–L314](../../statements_only/statements_only/VojtaConjecture.lean#L312-L314)) is not a fixed proper closed subset: it is the union of the zero loci of all integer polynomials of size bounded by $\max(G(g),B)$ in the atlas coordinates, and $B$ grows with the degree of the field of the point. This is what a version uniform in the degree needs, and it is why a bridge to `FourTermEquation` must treat a bounded family of exceptional curves ([Section 4.9](#49-the-bridge-from-vojtaconjecture-for-exponents-at-least-nine)).
3. The weight $(8+\varepsilon)\log N$ in `weilTerm` ([L327–L328](../../statements_only/statements_only/VojtaConjecture.lean#L327-L328)) only weakens the inequality. No contradiction.

### 5.11 EffectiveMordell: PlaneGenus

`PlaneGenus` ([L101–L102](../../statements_only/statements_only/EffectiveMordell.lean#L101-L102)) states that an irreducible $G\in\overline{\mathbb Q}[X,Y]$ satisfies `HasLargeHeight` ([L35–L37](../../statements_only/statements_only/EffectiveMordell.lean#L35-L37)) if and only if it vanishes at a pair of generators $(x,y)$, $x$ transcendental, of the function field of a `SmoothCurve` over $\overline{\mathbb Q}$ of genus at least two. `HasLargeHeight` asks for a field $\Omega=\overline{\mathbb Q}(x,y)$ with `Genus Ω g` ([L31–L32](../../statements_only/statements_only/EffectiveMordell.lean#L31-L32)), $g\ge2$: for every divisor $D$ of degree at least some $N$ on the places of $\Omega$, $\dim L(D)+g=\deg D+1$.

**[derived]** This is a true classical identity, with no vacuous or degenerate case.

1. `Genus Ω g` is the Riemann–Roch characterization of the genus, valid because $\overline{\mathbb Q}$ is algebraically closed and every place has degree one. It determines $g$ uniquely.
2. `Place Ω` ([L29](../../statements_only/statements_only/EffectiveMordell.lean#L29)) is nonempty: $x$ transcendental makes $\Omega$ a function field in one variable. If some span were infinite-dimensional, `finrank` would be zero and the equation would fail for large degree, so the junk value of `finrank` cannot satisfy `Genus`.
3. A function field in one variable over $\overline{\mathbb Q}$ is the function field of a unique smooth projective curve, which is a `SmoothCurve` ([L72–L77](../../statements_only/statements_only/EffectiveMordell.lean#L72-L77)), and its `genus` ([L89–L91](../../statements_only/statements_only/EffectiveMordell.lean#L89-L91)), the dimension of the regular differentials, equals the Riemann–Roch genus. Conversely the field of a `SmoothCurve` with generators $x,y$ is such an $\Omega$.

The subtlety is formal only: the statement identifies two encodings of the genus, and a Lean proof needs Riemann–Roch for the archive's valuation-theoretic `Place`. The plan review records the conjunct as proved on paper ([12-stage-b-plan-review.md](../../wiki/pages/12-stage-b-plan-review.md#L100)); this audit agrees and found no edge case.

## 6. Cross-archive arrows and non-arrows

**Proved in Lean in this audit.**

| Arrow | Theorem |
|---|---|
| `ZilberPinkHeights.Statement` → finiteness of optimal subvarieties, the middle clause of `PureShimura.ZilberPink` | [L953](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L953) |
| `ZilberPinkHeights.Statement` ∧ `WellDefined` for all pure data → `PureShimura.ZilberPink` | [L1549](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1549) |
| `ZilberPinkConjecture.Statement` ↔ well-definedness clauses ∧ both `EffectiveBound`s | [L1509](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1509) |

The other Lean results are internal to one file ([Section 7](#7-lean-verified-results)).

**Proved on paper in this audit, not formalized.**

| Arrow | Where | What a Lean proof needs |
|---|---|---|
| `AbcInequalityFields` (`SharpInequalityFixedDegree`) → the inequality of `HeightConjecture`'s `StableHeightWith` in dimension one | Proposition 5.2 | `stableHeight` for elliptic curves in the archive's encoding; the constant $c_0$ |
| `SzpiroConjecture.OverRationals` → the same inequality for semistable elliptic curves over $\mathbb Q$, slope exactly $\tfrac12+\tfrac1{n'+1}$ | 5.2 | the same |
| `OverGround` clause (ii) ∧ first clause of `HeightGap` → `OverGround` clause (iii) | 5.3 | Minkowski's second theorem for the Néron–Tate form |
| `TorsionConjecture.Torsion` → the case $T=0$ of the count in `HeightGap`, at the level of constants | 5.3 | a translation between the two encodings of abelian varieties |
| `ShafarevichVarieties`: `Szpiro` → `Count` | 5.6 | an explicit Northcott count |
| `SkolemProblem`: the three explicit conjuncts → the other four | 5.8 | `Computable` plumbing |
| `TorsionCM`: first clause → second clause | 5.1 | injectivity of $K$-points into geometric points |
| `FourTermEquation.OffLines` → no curve of genus at most one on a diagonal surface of degree $N$ off its lines | 4.2 | — (a consequence, used as a test) |

**Conditional bridge.** `VojtaConjecture.Statement → FourTermEquation.OffLines` restricted to $N\ge9$ needs explicit `Data` and the treatment of a bounded family of exceptional curves, with the uniform margin of 4.9. At $N=7$ it also needs the geometric prerequisite of Section 4.

**Already recorded elsewhere, not duplicated here.** `TorsionConjecture` gives a power lower bound for class numbers ([10-verified-building-blocks.md](../../wiki/pages/10-verified-building-blocks.md#L69)); `ThreeSets → ManyTerms` ([DirectArrow_AbcRel_Erdos_Faltings.lean](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L327)); `SkolemPositivity → positivityDecision` and unconditional `computable_skolemExplicit` ([DirectArrow_Constants_Skolem_Roth.lean](../lean_direct/DirectArrow_Constants_Skolem_Roth.lean#L18)); the octic curve and the contact-degree-one classification ([webui_audit_w3_05_08_carbon.md](../wave-03/webui_audit_w3_05_08_carbon.md#L65-L90)).

**Non-arrows, with the reason.**

| Pair | Reason |
|---|---|
| `HeightConjecture` ↔ `SzpiroConjecture.OverField` | Szpiro bounds only the non-archimedean part of $12h$; the height inequality loses $4\log N(v)$ at additive potentially good primes, and the constants are ordered the wrong way (5.2) |
| `BogomolovMiyaokaYau` → `HeightConjecture` | the constant of `ComputableBounds` is existential |
| `HeightConjecture` → `BogomolovMiyaokaYau` | the height bounds $\omega^2+\delta$ only, which gives slope $6g$ for each term instead of $2g-2$ and $4g+2$ |
| `LangSilverman` ↔ `OverGround` | different predicates `Below` and `Over` (5.3) |
| `EffectiveShafarevich` ↔ `ShafarevichVarieties` | reduction of forms against reduction of curves; an extension of degree $\kappa$ allowed on one side only; existential against printed constants (5.6) |
| `EffectiveMordell.Plane` ↔ `EffectiveMordellSharp` (`AllDegrees.Mordell`) | the multipliers cross near $d\approx10^{114}$ (5.7) |
| `ZilberPinkHeights` → `MixedShimura.ZilberPink` | `HeightsAtMost` covers a restricted class of groups and closed sets (5.5) |
| `SkolemProblem` → `SkolemPositivity` | positivity only for simple recurrences |
| `SkolemPositivity` → explicit tower conjuncts of `SkolemProblem` | no explicit function on the source side |
| `VojtaConjecture` → `FourTermEquation` at $N=7$ | the margin of 4.9 is negative; the geometry of Section 4 is needed |

## 7. Lean-verified results

All in [DirectArrow_Fable_RemainingArchive.lean](../lean_direct/DirectArrow_Fable_RemainingArchive.lean). Every theorem takes archive conjuncts as hypotheses or proves an equivalence of archive propositions; none uses a `statement` placeholder.

| Section (lines) | Public theorems | Main results |
|---|---|---|
| `SharpMordellCollapse` (L52–L507) | 17 | [sharpMordell_statement_iff_core](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L492): `Statement` ↔ twelve of its 26 leaves; [sharpMordell_ack_le_nestedBound](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L125) |
| `SharpMordellComputability` (L509–L579) | 4 | [sharpMordell_statement_iff_reduced_core](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L568): computability halves of the diagonal conjuncts are unconditional |
| `SkolemPositivityCollapse` (L581–L654) | 6 | [skolemPositivity_statement_iff_core](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L641): `Statement` ↔ seven of ten conjuncts |
| `TorsionCMField` (L656–L685) | 2 | [torsion_cmFieldProperties](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L662) (unconditional); [torsion_statement_iff](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L682) |
| `VojtaCollapse` (L687–L729) | 3 | [vojta_statement_iff_explicit](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L726) |
| `ZilberPinkCollapse` (L731–L846) | 5 | size hypotheses always satisfiable ([L753](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L753), [L788](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L788)); `EffectiveBound` → `OptFinite` ([L767](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L767), [L812](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L812)) |
| `ZilberPinkHeightsArrow` (L848–L963) | 3 | [zilberPinkHeights_statement_implies_conjecture_optFinite](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L953) |
| `LangSilvermanCollapse` (L965–L1017) | 4 | [langSilverman_statement_iff_core](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1006): first clause of `OverGround` is redundant |
| `SkolemProblemCollapse` (L1019–L1064) | 2 | [skolemProblem_statement_iff_core](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1058): `SkolemDecidable` is redundant |
| `BMYCollapse` (L1066–L1289) | 1 | [bmy_boundsWith_iff_core](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1201): two of four inequalities are redundant |
| `UniformMordellCountRange` (L1291–L1321) | 2 | [uniformMordellCountSharp_model_hypothesis_empty_of_count](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1314) |
| `ZilberPinkAtypicalCollapse` (L1323–L1561) | 5 | [zilberPink_statement_iff_core](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1509); [zilberPink_pure_iff_core](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1494); [zilberPinkHeights_statement_implies_pure_zilberPink](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1549) |

Scope of each equivalence: the "core" lists are sufficient and necessary as stated, but no claim is made that a core is minimal. The module contains private helper lemmas and two private helper functions (a height sum and a structure coercion between the two Zilber–Pink files); it defines no predicate.

## 8. Hunts that found nothing, and failures

**No contradiction after a targeted attempt.**

| Target | Attempt | Outcome |
|---|---|---|
| `FourTermEquation` | scaling and three-term edge cases; curves of low genus on $X_N$ | consistent for $N\ge9$; $N=8$ correctly excluded; $N=7$ undecided outside planes |
| `TorsionConjecture` | CM curves over ring class fields; large Galois image | consistent; implies a class-number bound already recorded |
| `HeightConjecture` | slope against Frey curves; base change; comparison with Szpiro | sharp, consistent |
| `LangSilverman` | rank-zero count; dense lattices of large rank; $r=0$ in clause (iii) | consistent; $r=0$ vacuous |
| `BogomolovMiyaokaYau` | redundancy and slopes; unbounded $\varepsilon$ | consistent |
| `ZilberPink` files | weight sign; disconnected special sets; degenerate data; uniform count on finite sets | consistent |
| `EffectiveShafarevich` | twists by units of large height | harmless |
| `SharpMordell` and comparison files | constant order in every pair | no reversal |
| `ErdosSzemeredi` | six families of sets at the threshold | no counterexample |
| `EffectiveMordell.PlaneGenus` | junk values of `finrank`, empty place sets | none |

**A false alarm.** While re-checking `FourTermEquation` I read `count` as a number of primes; with that reading the statement would be false by cancellation in $c$. The file sums $\log N(v)$ ([L14–L15](../../statements_only/statements_only/FourTermEquation.lean#L14-L15)), so there is no falsification.

**Failures and stopped work.**

1. A Gröbner-basis cross-check of the symmetric quartic ansatz for exponents 6 to 13 (sympy) produced no output and was stopped at the thirty-minute limit. It was not restarted. Proposition 4.6 does not depend on it; the cross-check at other exponents is missing.
2. One checker assertion was wrong when first written ("every plane with six or eight nodes contains a line"); the census showed that planes with six nodes contain none, and the assertion was replaced by the line counts of 4.5(d).
3. One literature page could not be fetched (HTTP 403); the remarks in 4.8 are at abstract level.
4. The shared compile toolkit was being edited by another party during this audit and raised a `NameError` on one run. The module was then verified with the committed toolkit and again with the updated one ([Section 11](#11-reproduction)).

A numerical search that finds nothing is not evidence of non-existence beyond its own range; the two searches of 4.7 are reported with their counts only.

## 9. Not done

- No Lean proof of `PlaneGenus`, `SlopeSharp`, Proposition 5.2, clause (iii) of `OverGround`, `Szpiro → Count`, the Skolem decision clauses from the explicit ones, or the second clause of `TorsionCM`.
- Non-planar elliptic curves of degree at least five and non-planar rational curves of degree at least six on the Fermat septic were not examined. Smooth complete intersections of two quadrics are excluded only inside the Klein-symmetric family.
- The census of multi-tangent planes was run for exponent seven only.
- The well-definedness clauses of the Zilber–Pink file were checked informally in the pure case and not at all in the mixed case.
- The archimedean normalization of `detDegree` and the encoding of `stableHeight` were not compared with the classical definitions line by line.
- Literature statements marked [inferred] or "recalled" were not rechecked against sources.

## 10. Wave 6 Attack Prioritization

Three targets, in order. Each is a definite mathematical question with a decisive outcome.

**1. Curves of genus at most one on the Fermat septic, outside planes.** This is the falsification test for `FourTermEquation.Statement` at exponent seven: one such curve off the 147 lines falsifies the archive statement (4.2), and their absence is the geometric prerequisite for any proof. After this audit the open cases are non-planar elliptic curves of degree at least four and non-planar rational curves of degree at least six (4.8). Concrete steps:

- all smooth complete intersections of two quadrics on $X_7$, exactly: on such a curve the Wronskian form $\omega$ of 4.3 is a plane section, so $2e+s_2+R=4$, and the possible zero patterns of the coordinates form a finite list to be eliminated one by one (Proposition 4.6 is the case with a Klein four-group);
- elliptic curves of contact degree $\delta\ge2$ in the quotient plane (4.4): plane curves of degree $7\delta$ and geometric genus one meeting four lines with all contact orders divisible by seven; $\delta=1$ is settled;
- rational sextics with $2e+s_2+R=0$, that is with all coordinates having six simple zeros and no common zeros of two coordinates.

The companion step for exponents at least nine is the four-line bridge from `VojtaConjecture` (4.9), where the curve case already has the uniform margin $\delta/27$; with target 1 it decides whether an arrow `VojtaConjecture.Statement → FourTermEquation.Statement` can exist.

**2. The well-definedness clauses of the Zilber–Pink file.** By Theorem 5.5 they are the only content of `ZilberPinkConjecture.Statement` besides its two effective bounds, and `WellDefined` for pure data is the only hypothesis missing from a full arrow `ZilberPinkHeights.Statement → PureShimura.ZilberPink`. A single arithmetic datum violating one clause would falsify the statement; a proof makes the arrow unconditional. For the pure case the clauses are the Baily–Borel package for the archive's encoding: orbits and special sets are zero loci of bounded forms, the chain dimension equals `complexDimension`, least special sets exist. This audit checked the weight sign, the connectedness of `domain`, and degenerate data (5.5). Open: closedness of $\Gamma$-saturations of special domains in the archive's sense, and all five clauses of the mixed half ([L147–L151](../../statements_only/statements_only/ZilberPinkConjecture.lean#L147-L151)) for `MixedShimura.forms` ([L226–L229](../../statements_only/statements_only/ZilberPinkConjecture.lean#L226-L229)) and `OrbitEquivalent` ([L231–L232](../../statements_only/statements_only/ZilberPinkConjecture.lean#L231-L232)), which were not examined.

**3. `HeightConjecture` in dimension one from field abc, and the first open case beyond it.** Proposition 5.2 is complete on paper up to the constant $c_0$. What remains is to fix $c_0$ (primes above 2 and 3, the archimedean comparison), to identify `stableHeight` for elliptic curves in the archive's encoding, and then to formalize. It would be the first arrow into `HeightConjecture`, from a file that the relative abc statement already implies (R1). The mathematical frontier is dimension two: no reduction of the slope-$g/2$ inequality for abelian surfaces to an abc-type statement of the archive is known to this audit, and the route through `BogomolovMiyaokaYau` is blocked only by its existential constant (Section 6).

**Formal obligations, not attack targets.** A Lean proof of `EffectiveMordell.PlaneGenus`, which would complete R8 ([12-stage-b-plan-review.md](../../wiki/pages/12-stage-b-plan-review.md#L100)); clause (iii) of `OverGround` by Minkowski's theorem; the Skolem decision clauses from the explicit ones; `Szpiro → Count`; the second clause of `TorsionCM`.

## 11. Reproduction

From the repository root:

```
python3 tools/lean_4341_toolkit.py compile attacks/lean_direct/DirectArrow_Fable_RemainingArchive.lean --out-dir <scratch-dir> --timeout 1500
uv run --offline --with sympy python3 attacks/checks/fable_remaining_archive_check.py
```

Recorded outputs:

- Toolkit at commit `3d63af1` (the current one; it was being edited in the working tree during this audit): `COMPILED CLEANLY (exit 0, 0 warnings)`, `KERNEL REPLAY: DirectArrow_Fable_RemainingArchive, exit=0`, `AXIOM AUDIT: 135 theorems, exit=0, nonstandard=0, tag=[lean-direct]`, `Stored declarations: 147, placeholder dependencies: 0, positive controls checked: 10`. The figure 135 counts every stored theorem, including private and auxiliary ones.
- Toolkit at commit `000123a` (the committed version before that one): `COMPILED CLEANLY (exit 0, 0 warnings)`, `AXIOM AUDIT: 54 theorems, exit=0, nonstandard=0, tag=[lean-direct]`. The figure 54 is the number of public theorems.
- Checker: `septic root matching: examined=48 excluded=8 survivors=24 distinct configurations=3 min miss=0.2449`, `plane-section census: planes=7169 max nodes in general position=15 planes with 15 nodes=15 with 10 nodes=60`, `fable_remaining_archive_check: 9829/9829 assertions passed`, exit 0.

The two heuristic searches are optional modes of the checker and need numpy: `--quartic-search N RUNS [SEED]` and `--cubic-search N RUNS [SEED]`. Their logs are not in the repository.
