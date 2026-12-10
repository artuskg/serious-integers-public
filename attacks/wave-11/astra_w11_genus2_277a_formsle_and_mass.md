# Finite forms and complex mass on the marked genus-two curve 277.a.277.1

At the rational point $P=(0,0)$, the attainable finite marked coefficients are exactly $\mathbb Z_{(p)}$ at every prime. For every $m\geq1$, the archive’s `FormsLe` holds at $\frac m2\log(9/\pi)$. In degree two it holds at $\log(7/\pi)$. These are sufficient upper bounds. The proof also constructs a simultaneous nonzero local family in every positive degree. [Finite coefficients](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L1253-L1265) · [Complex bounds](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L2701-L2717) · [Local family](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L3023-L3032)

## The pointed algebra

Write $H(x)=x^3+x^2+x+1$. In $\mathbb Q((x))$ the construction takes the integral power-series branch of $y^2+H(x)y+x^2+x=0$ with $y(0)=0$. Put $u=x^{-1}$, $v=yu^3$, $a=(y+1)u^3+1$, $b=au$ and $c=(b+1)u$. The algebra $A=\mathbb Q[a,b,c]$ has the unique normal form $P(a)+Q(a)b+R(a)c$. Its fraction field inside the Laurent field is $\mathbb Q(x,y)$. Square-zero lifts for the three relations prove smoothness. The pole orders of $a,b,c$ are $3,4,5$. The gap set is exactly $\{1,2\}$, and every element of $A$ has nonpositive archive order. [Branch and generators](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L124-L157) · [Normal form and gaps](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L385-L474) · [Smoothness and pointedness](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L601-L625) · [Germ and field](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L2719-L2746)

The TAR declares `IsPointedCurve` in `SharpMordellConjecture.Arithmetic.MilnorWood`. The requested name `BombieriLangHeights.IsPointedCurve` is absent. The fresh consumer checks declaration ownership and uses `Wave11Marked277.pointed` at the literal archive type. At the base pin, four of the 77 tracked proof modules mention `FormsLe`. Their results cover genus-one examples, a conditional comparison and general implications. This is the first all-positive-degree `FormsLe` proof for this marked genus-two curve identified in that corpus. [Archive type](../../statements_only/statements_only/SharpMordellConjecture.lean#L40-L60) · [Earlier genus-two scope](../lean_direct/Wave9_CompactIndexLe_And_Genus2Pluriforms.lean#L9-L18) · [Hindsight finding](astra_w11_full_hindsight_rereview.md#L7-L28)

## The full finite lattice

Let $\theta=dx/(2y+H(x))$, whose coefficient relative to $dx$ at $P$ is one. In the following formula the elements of the Laurent field stand for coefficients relative to $(dx)^m$. For every prime $p$ and every natural $m$, `prime_form_lattice` proves
$$
\{\eta:\operatorname{IsPluriform}(m,A,\eta)\ \land\ \operatorname{IsIntegralForm}(m,A,\eta,|\cdot|_p)\}
 =
 \big(\mathbb Z_{(p)}[x]_{\le m}+y\,\mathbb Z_{(p)}[x]_{\le m-3}\big)\theta^m .
$$
A negative degree cutoff means the second polynomial is zero. `prime_numerator_integral_iff` tests every reduced denominator of a specified numerator. Over $\mathbb Q$, the dimension is $m+1+\max(m-2,0)$, giving $2,3,5,7$ in degrees one through four. Evaluation at $P$ sends $(f+gy)\theta^m$ to $f(0)$. Every $q\in\mathbb Z_{(p)}$ is attained by $q\theta^m$. The same $\theta^m$ realizes one at all finite places, so the maximum finite contribution to the archive sum is exactly zero. [Rational classification](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L1719-L1748) · [Dimensions](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L1763-L1808) · [Integral lattices](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L1996-L2049) · [Marked sum](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L1267-L1292)

For sufficiency, in every valuation ring of the **entire** Laurent field, one of $x-22,y-101,u-63,v-103$ supplies the logarithmic derivative. The two Jacobian ideal identities produce the test, and the degree windows make the coefficient integral on its chart. In residue characteristic 277 the translated tangent cone is $s^2+112rs+120r^2$, with only the zero vector over $\mathbb F_{277}$. The quantifier covers both this nonsplit node and residue characteristic two. [Jacobian certificates](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L739-L802) · [Four tests](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L882-L955) · [Integral numerators on both charts](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L1939-L1995) · [Tangent cone](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L2749-L2771)

For necessity, a valuation dominating coefficientwise reduction bounds every Laurent coefficient of an admissible form. Normalizing $f,g$ by a coefficient of largest absolute value reduces any putative denominator to a nonzero residue pair with zero quadratic norm. Evaluation at $x=-1$ forces both residue polynomials to contain $x+1$. Descent on degree rules out such a pair over every residue field. [Coefficient valuation](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L993-L1062) · [Derivative bound](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L1148-L1234) · [Norm descent](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L1369-L1400) · [Coefficient normalization](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L1850-L1938)

## Archimedean mass

For each $\mathbb Q\to\mathbb C$ and each pluriform with nonzero marked coefficient, `HasUnitMass` implies $|\eta(0)|^{2/m}\le9/\pi$ for $m>0$. In degree two it implies $|\eta(0)|\le7/\pi$. The proof takes an arbitrary archive presentation $(\phi,\alpha,\beta)$, constructs characters on the sheets and uses their Jacobians to bound the sheet integral by its fibre sum. On $|x|\le1/3$, the coefficient envelope of $D-1$ for $D=H^2-4(x^2+x)$ is $709/729$. The marked branch is analytic there, and the disk mean gives the factor $\pi/9$. In degree two the $y$-numerator vanishes. Both sheets contribute, and $|D|\le14$ on the unit disk gives $\pi/7$. [Archive mass and sum](../../statements_only/statements_only/SharpMordellConjecture.lean#L88-L105) · [Change of variables](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L2375-L2469) · [Presentation and disk estimates](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L2513-L2590) · [Both mass inequalities](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L2601-L2700)

There exists one integer $n>0$ for which $(\theta/n)^m$ has unit mass, in the archive’s sense of mass at most one, for **every** $m\ge1$. A trigonal presentation has an integrable majorant, and its powers give this common scale. The same mass predicate excludes $2\theta$ in degree one and $3\theta^2$ in degree two. [Majorant and positive witnesses](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L2955-L3033) · [Excluded forms](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L3035-L3052)

## What the height window proves

`height_upper` proves literal `HeightLe 2 A (Real.log 8)` over $\mathbb Q$. The scales are one at every finite place and $1/8$ at the infinite place. The five monic archimedean witnesses are the normalized images of $b,c,a^2,ab,b^2$ in pole orders $4,5,6,7,8$. The proof bounds every coefficient. [Finite discs](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L1294-L1306) · [Five witnesses](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L3233-L3252) · [Infinite disc and height](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L3270-L3309)

For **scalar reparametrizations** $x=\mu T$, the infimum of admissible heights lies in $[0,\log 8]$, even when arbitrary number-field extensions and arbitrary monic order-four witnesses are allowed. For such a witness, write $s,t,r$ for its coefficients at $-3,-2,1$. The gap calculation gives $2\mu^2+s\mu+t=0$ and $3\mu^5+s\mu^4-r=0$, with $|s|,|t|,|r|\le1$. At infinity this implies $2|\mu|^2\le|\mu|+1$. At a finite place $|\mu|>1$ would force both $|2|<1$ and $|3|<1$, contradicting $3-2=1$. Thus all scalar-chart heights are nonnegative. The unrestricted `HeightLe` permits other chart homomorphisms. For example, in a formal change $x=T+cT^3$ the $T^{-2}$ coefficient of a monic order-four function shifts by $-4c$. An unrestricted lower endpoint remains open here. [Archive chart quantifiers](../../statements_only/statements_only/SharpMordellConjecture.lean#L47-L60) · [Order-four coefficients and base change](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L3312-L3467) · [Local radii and lower bound](../lean_direct/Wave11_CoreEngine_Genus2_277a_FormsLe_And_Mass.lean#L3469-L3531)

## Verification and custody

The base is `e360ccdb6756355c499b9aa66c0fc4c43fc1e977`. Its child `e7f84f7f8412d16360f1461750256842a43925d4` supplies the hindsight report. The named Wave 10 and Wave 11 Lean inputs and toolkit match the base blobs. All 41 Lean members of the specified TAR match their base blobs and working sources byte for byte. Both imported build-source copies also match their TAR members. Lean is `4.34.1` at `5045d0056413266e57c625dcd7c365b10e377c52` and Mathlib is pinned to `d13f23b723b8a846827a245b89c10fc7d3f11612`. The candidate imports only `Mathlib`, `BombieriLangHeights` and `SharpMordellConjecture`. Its sole explicit heartbeat setting is 1,600,000. *Toolkit compile and replay* *(private archive)* · *Stored-declaration audit* *(private archive)*

| Verification | Result |
|---|---|
| Toolkit compile, `--timeout 240` | Exit 0 in 62.905 s. 0 errors and 0 warnings. Compiled copy matches all 192,262 source bytes across 3,533 lines. |
| `leanchecker -v` | Exit 0 in 17.447 s. |
| Axiom and dependency audit | Exit 0 in 19.499 s. 780 stored declarations, including 659 theorem constants. 0 `sorryAx` uses, 0 custom axioms, 0 transitive archive `.statement` dependencies. |
| Exact-type checks | 8/8 for pointedness, the all-degree and two specialized `FormsLe` results, both mass bounds, the marked denominator criterion and the unrestricted upper height. |
| Positive controls | 2/2 detected `sorryAx` in `BombieriLangHeights.statement` and `SharpMordellConjecture.statement`. |
| Fresh consumer | 32 named checks. Compile 0 in 14.305 s, replay 0 in 11.173 s, audit 0 in 13.634 s. 0 errors or warnings. All 34 stored consumer constants passed, with 0 custom axioms, 0 `sorryAx` uses, 0 archive-statement dependencies and 2/2 positive controls. |
| Wiki | `uv run --offline --with sympy python3 wiki/tools/validate_wiki.py --math` exited 0. All 13 attack checks, the arithmetic framework and the B13 certificate passed. The live wiki had 23 pages, 41 Lean inventory rows, 97 ledger/archive pairs, 12 pending entries and 0 broken links. |

The fresh consumer imports only the delivered module. Its checks include the same coefficient $1/277$ excluded at 277 and attained at 2, the rejection of $x\theta^m/277$ despite its zero marked coefficient, both full-lattice interfaces, simultaneous local data, and the distinction between scalar and unrestricted charts. Compilation and replay use the same pinned Lean distribution.

| SHA-256 receipt | Digest |
|---|---|
| Original TAR | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| `BombieriLangHeights.lean` | `4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d` |
| Rebuilt `BombieriLangHeights.olean` | `4c9ca16123cb907b67f0fd17e5afffc75226be051ba7c29ce1122240222951d0` |
| `SharpMordellConjecture.lean` | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` |
| Rebuilt `SharpMordellConjecture.olean` | `bef694527e0183b9bd8b06af951e677da1bf7b3a138f593720c00ad1a0c111b8` |
| Prior Wave 11 BMY module | `ff5a2c724e3bba4ae326456a6a6df297f3343da0dd152b1ec341e07672e0db28` |
| Prior Wave 10 core engine | `6df8f7e1466d3b122ac98e3caeabacf2ef3922604ba77fe539244f7ae8d62df7` |
| Hindsight finding | `54483ecf25ac85845a0a118770cdc8e9cba8656e38643765a1f33a43410d6fc0` |
| Verification toolkit | `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9` |
| Delivered Lean source | `caefd5bb7dbfa7aaad757d99c86510b6a16c7695435b032a895eebc842c951b1` |
| Replayed candidate `.olean` | `c287230482adcb8f35fba113c97e80fe724e0591deb867a4bbb3f4c00c459b99` |
| Fresh consumer source | `89e1b7fd78f22ee4bddc17a5985b16890a603ad86347f511bb3b10870d9aa042` |
| Replayed consumer `.olean` | `f5ef0672704d5413b6f5eaf70d9774b224ceb2503af8a7b35c6a54fdeb8b608c` |
| *Validated wiki inbox entry* *(private archive)* | `782d71d891b6619bab13e2fef16638fa07d53bd60396383480c175fdee4a6cb0` |
