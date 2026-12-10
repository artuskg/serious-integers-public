# Genus-one discs, forms and the Frey bound

Research pin `30448bedf7290ede47186793c4d38b2343268752`. On $E_0\colon y^2=x^3-2x$, Lean proves all four archive targets in Fable’s T3. The disc-height infimum has lower bound $-\frac14\log(529/96)-\frac34\log2\approx-0.94652045$ and upper bound $-\log 2$. The stable CM expression is strictly lower, approximately $-1.31053293$. For every positive degree $m$, the exact dyadic correction in the least `FormsLe` height is $\lceil5m/4\rceil\log 2$. The Frey implication holds for every primitive nondegenerate integer triple. [Fable’s T2 and T3](fable_meet_the_integers_core_definition.md#L316-L318) · [Two-sided height](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3052-L3078) · [Exact forms height](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L5066-L5105) · [Frey bound](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3718-L3772)

| Claim | Verdict against the pinned definitions |
| --- | --- |
| R5a | **PROVED** for both universal finite-place integrality inequalities. **QUALIFIED** for the supremum over extensions. On $E_0$ the normalized maximum is attained. A finite supremum of raw archive dyadic radii over all extensions is **REFUTED**. [Local invariants](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L423-L446) · [Attainment](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L1991-L2024) · [Unbounded family](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L5141-L5182) |
| R5b | **PROVED** for 529, 256 under inversion, and 240 under an order-four symmetry. One may test the order-four symmetry after embedding in $\mathbb C$, including at real places. [Universal bound](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L448-L480) · [Equivariant bounds](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L485-L521) |
| R5c | **PROVED** for $m>0$ as an upper bound. Its exponent is strictly weaker than the exact exponent in every positive degree. The unqualified assertion for $m\in\mathbb N$ is **REFUTED** at zero. [Sharpness and the weaker bound](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L5066-L5130) · [Degree-zero counterexample](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L4293-L4317) |
| T2 on $E_0$ | **PROVED**. The archive rejects $dx/y$ at two and accepts $2\,dx/y$. Both reports measure exponents relative to $dx/(2y)$. Fable’s separate prediction for $y^2=x^3-x$ remains a conjecture. [Dyadic decision](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2865-L2902) · [Fable’s revised test](fable_meet_the_integers_core_definition.md#L313-L318) |
| T3 | **PROVED** for pointedness, the literal lower implication, the requested upper certificate, and the exact degree-one forms bound. The algebraic upper witness improves the stated linear-chart T3 threshold. [Pointed algebra](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L1351-L1366) · [Height witnesses](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L1968-L1987) · [Linear threshold](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2027-L2035) · [Degree one](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L5102-L5105) |
| `PointHeightDiagonal` Frey arrow | **PROVED** as an implication, including the explicit radical-cubed bound. The general conductor notation uses the usual bad-prime support of a minimal equation. The kernel proves the stronger support-parametrized formula and constructs the good-reduction witnesses. [General inequality](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3609-L3661) · [Primitive triples](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3718-L3772) |
| R6 | **PROVED** for $g\ge2,\ s\ge0,\ e\in\mathbb R,\ e\ge1$, including the tower identity and the precise integer-attainment criterion. An unrestricted integer-minimum reading is **REFUTED** at $g=2,\ s=1/2$. For $g=1,\ s>0$, no finite real $e$ attains the archive value. [Real minimum and tower](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2942-L2989) · [Integer degrees and genus one](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2992-L3048) |

## The local inequalities and the height bracket

The Laurent algebra has the Weierstrass normal form $p(x)+q(x)y$. Its tangent parameter has $x=t^{-2}+\cdots$ and $y=-t^{-3}+\cdots$. These hypotheses bind the model supplying $c_4,\Delta$ to the algebra supplying `IsDisc`. The archive’s monic order-two and order-three witnesses determine a Weierstrass change of variables over the field of the disc. Triangular coefficient comparison puts its invariants $\mu^4c_4,\mu^{12}\Delta$ in the finite valuation ring. At infinity the four-jet identity bounds $|\mu|_v^4|c_4|_v$ by $240+121+168=529$. The symmetries force vanishing coefficients in that same identity. [Archive disc and span](../../statements_only/statements_only/SharpMordellConjecture.lean#L44-L60) · [Change of coordinates](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L257-L332) · [Coefficient estimates](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L368-L415)

For any number field $F$, let $d=[F:\mathbb Q]$ and let $h_F(j)$ denote Mathlib’s field-relative logarithmic height. For $c_4\ne0$, the universal consequence of `HeightLe 1 A h` is
$$
12h\ \ge\ h_F(j)-\sum_{v\mid\infty}n_v\log^+|j^{-1}|_v-3d\log529.
$$
The witness may use an arbitrary extension $K/F$. The finite part for $j^{-1}$ scales by $[K:F]$ because the norm of an extended numerator-denominator ideal is raised to that power. The proof therefore descends the estimate to $F$. Dividing by $12d$ gives Fable’s absolute-height normalization. [Ideal-norm descent](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L5191-L5249) · [Archive height inequality](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L5307-L5342)

On $E_0$, $c_4=96,\ \Delta=512$. The lower endpoint is $-\frac14\log(529/96)-\frac34\log2$. For the upper endpoint let $\alpha^4=2$. At infinity the order-two witness is $f=T^{-2}+T^2$, the order-three witness is $g=(T^{-3}-T)\sqrt{1+T^4}$, and $f^2-2=T^{-4}+T^4$ supplies order four. The coefficient proof is exact in every degree. A flex on the cubic gives a common number field for the finite charts of scale $\alpha^{-3}$. The product formula gives `HeightLe 1 A (-Real.log 2)`. In particular the requested T3 bound $-\frac18\log(15/4)-\frac34\log2$ also holds. Fable’s more negative $-0.738519149571\ldots$ uses a different real chart. Its published verifier computes 140 coefficients and evaluates the tail bound in floating point. The kernel bracket here uses the algebraic witness. [Lower endpoint](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L1425-L1439) · [Archimedean witness](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L1691-L1730) · [Adelic certificate](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L1933-L1987) · [Numerical chart and its limits](fable_meet_the_integers_core_definition.md#L194-L203)

At every finite place $w$ of every witness field, the exact restriction on $E_0$ is $|\nu|_w^4|2|_w^3\le1$, with simultaneous equality in one field. Thus at a dyadic place the maximum of $\log|\nu|_w/(-\log|2|_w)$ is $3/4$, and the odd-place maximum is one. The archive uses norm-normalized finite absolute values. For every $n\ge0$ one can take $t^{4(n+1)}=2,\ \nu=t^{-(n+1)}$, so that $2\nu^4=1$ gives a Catalan disc. At a place above two, $|t|_w^{-1}\ge2$, hence $|\nu|_w\ge2^{n+1}$. This explains both the normalized number $2^{3/4}$ and the raw counterexample. General semistable-reduction existence and the attainment formula on curves other than $E_0$ remain outside this kernel certificate. [Exact local optimum on $E_0$](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L1991-L2024) · [Counterexample over varying extensions](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L5141-L5182) · [R5a’s wording](fable_meet_the_integers_core_definition.md#L163-L165)

## The two dyadic exponents

Write $\omega=w\,dt=dx/(2y)$. Every archive pluriform is $c\,w^m$ for a rational scalar $c$. Put $\delta=w^{-1}d/dt$. For sufficiency, the logarithmic derivatives of $-x/y,\ x^2+2,\ y$ cover every valuation subring in `IsIntegralForm`. For necessity, use the dyadic Gauss valuation associated with $z=(x^2+2)/(4x)$ and extend it to the full Laurent field. With additive $v(2)=1$, the values of $1,x,y,xy$ lie in four distinct classes modulo $\mathbb Z$. The derivation raises the value of every rational test function by at least $5/4$ whenever its derivative is nonzero. This proves the literal equivalence
$$
\operatorname{IsIntegralForm}_2(2^k w^m)\quad\Longleftrightarrow\quad 5m\le4k .
$$
It also characterizes every nonzero rational scalar at every finite place for $m>0$. For $m=1$, $dx/y=2\omega$ fails and $4\omega$ passes. The earlier module at `bd6fe1c` supplied sufficiency and Gauss-coordinate identities. Its report explicitly assigned necessity for every test function and arbitrary-presentation mass to the mathematical proof. Both are kernel theorems in this module. [Earlier verification scope](astra_w10_core_isdisc_formsle_km.md#L73-L81) · [Universal sufficiency](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2318-L2342) · [Forcing valuation and derivative](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2610-L2671) · [Necessity and the decision at two](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2801-L2902) · [All finite places](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L4073-L4087)

For $m>0,\ c\ne0$, the existential `HasUnitMass` predicate is equivalent to $|c|^{2/m}\mathcal A\le1$, where $\mathcal A=\Gamma(1/4)^4/(8\sqrt2\,\pi)$. For any presentation, each regular character contributes separately to the archive’s fiber sum, even when distinct sheets have overlapping images. The proof partitions the source into countably many injective pieces, uses the real Jacobian $|\phi'|^2$, and injects the disjoint union of their fibers into the literal character fiber. The $x$-coordinate gives the converse. A complex integral over the cubic reduces to beta integrals and yields the displayed gamma value. Density of rational scalars approaching the real mass threshold gives the exact endpoint
$$
\operatorname{FormsLe}(m,A,h)\quad\Longleftrightarrow\quad
-\frac m2\log\mathcal A-\left\lceil\frac{5m}{4}\right\rceil\log2\le h.
$$
In degree one this is approximately $-2.17696690$. [Pluriform classification](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2451-L2474) · [Sheet count](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L4570-L4671) · [Cubic integral](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L4680-L4773) · [Mass equivalence and rational supremum](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L4941-L5095)

Fable’s $\lceil3m/4\rceil$ gives a necessary valuation bound from stable reduction. Since the finite summand in `FormsLe` has a minus sign after valuation is converted to a logarithm, it gives a valid upper bound. For every positive $m$, the sharp endpoint is strictly smaller. When $4\mid m$, Fable’s displayed upper bound equals $m h_{\rm Fal}$, while the sharp endpoint lies $(m/2)\log2$ below it. Fable already records the distinction at `702934a`. At $m=0$, the archive permits $\phi=0,\ a=c,\ b=1$. The character fibers vanish away from $T=0$, so the integral is zero. The finite family can be one while the archimedean constant is arbitrarily large. Consequently every finite `FormsLe 0 A h` fails. [Fable’s reconciliation](fable_meet_the_integers_core_definition.md#L209-L213) · [Strict comparison](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L4141-L4152) · [Stable expression and divisibility](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L5098-L5129) · [Degree-zero counterexample](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L4293-L4317)

In the stable CM normalization used by Fable, $h_{\rm Fal}=-\frac12\log\mathcal A-\frac34\log2$. Lean proves the cubic area formula, $\mathcal A>5/2$, and the strict inequality between this expression and the infimum of the nonempty literal `HeightLe` set. Its identification with the stable Faltings height uses the CM height formula recorded by Fable. Subtracting the stable expression from the disc lower endpoint gives a lower bound of approximately $0.36401248$ on the gap. [CM normalization](fable_meet_the_integers_core_definition.md#L199-L203) · [Gamma estimate](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2906-L2936) · [Infimum comparison](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3058-L3078)

## From the diagonal to Frey curves

Assume `PointHeightDiagonal` and put $B_1=\texttt{nestedBound 22 1}$. Its $g=s=1$ instance over $\mathbb Q$ has coefficient $3/2$ and field discriminant of absolute value one. For any nonsingular integral Weierstrass equation $W$ with $c_4\ne0$, Lean constructs a pointed Laurent algebra and proves `GoodReduction` at every unit-discriminant prime. For every positive integer $N$ divisible by the primes of $\Delta(W)$,
$$
3\log|c_4|\le18\log\operatorname{rad}(N)+\log\gcd(c_4^3,\Delta(W))
  +12B_1+3\log529 .
$$
Taking $N=|\Delta(W)|$ needs no support assumption. For a global minimal equation the equality of conductor and minimal-discriminant prime supports gives the claimed display with $N_E,\Delta_{\min}$. This last identification is the conventional geometric conductor interpretation. The archive’s separately named Ogg conductor is in `SzpiroConjecture`, outside the three requested imports. [Diagonal and field specialization](../../statements_only/statements_only/SharpMordellConjecture.lean#L62-L75) · [Projection from the full statement](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3082-L3083) · [Integral model and support theorem](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3609-L3661) · [Separate conductor definition](../../statements_only/statements_only/SzpiroConjecture.lean#L151-L161)

For coprime integers $a,b$ with $a b(a+b)\ne0$, use $y^2=x(x-a)(x+b)$. Its integral equation has $c_4=16(a^2+ab+b^2)$ and $\Delta=16[a b(a+b)]^2$. Primitivity gives $\gcd(c_4^3,\Delta)\mid4096=16^3$. This absorbs the coordinate factor at two and yields
$$
\max(|a|,|b|,|a+b|)\le 46e^{2B_1}\operatorname{rad}(|a b(a+b)|)^3 .
$$
Only the diagonal, coprimality and nondegeneracy occur as hypotheses of the final theorem. It therefore includes the semistable Frey case with its dyadic factor accounted for explicitly. [Coprimality and the dyadic factor](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3665-L3697) · [Complete primitive-triple implication](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L3718-L3772)

## The BMY envelope

The minimizing real degree is $e_*=\max(1,3s/(g-1))$. In the interior the difference between the objective and `rho g s` is $(3s-(g-1)e)^2/(3se^2)$. Thus the branch with $3s>g-1$ attains its minimum at an integer precisely when $3s/(g-1)$ is integral. At $g=2,\ s=1/2$, $e_*=3/2$ and every positive integer degree has strictly larger value. The tower formula also holds throughout $1\le e\le3s/(g-1)$. The result identifies the real envelope of the literal function. Existence of a geometric base change for each real $e$ plays no role. [Archive definition](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L243-L248) · [Minimum, tower and degree conditions](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2942-L3048)

## Kernel and custody

The final build ran from an isolated export of `30448bedf7290ede47186793c4d38b2343268752`. All 41 Lean archive sources matched the original TAR, the pinned Git blobs, the build export and the shared checkout byte for byte. The three direct-import cache stamps matched their source hashes. `BombieriLangHeights`, `SharpMordellConjecture` and `BogomolovMiyaokaYau` are the only imports besides `Mathlib`. The module contains 83 exported theorems with individual `#print axioms` commands. [Module header](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L1-L20) · [Axiom prints](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L5346-L5428)

| Check | Result |
| --- | --- |
| Lean `4.34.1`, commit `5045d0056413266e57c625dcd7c365b10e377c52` | Compile exit 0 in 75.380 s, zero errors and zero warnings |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Named `leanchecker -v` replay | Exit 0 in 15.437 s |
| Serialized declaration audit | Exit 0 in 16.434 s, 723 stored declarations, 632 theorem constants |
| Axioms and dependencies | Zero target uses of `sorryAx`, zero custom axioms, zero archive `.statement` dependencies. The permitted axioms were `propext`, `Classical.choice` and `Quot.sound` |
| Positive controls | Each of the three imported archive `.statement` theorems reported `sorryAx` |
| Resource setting | `maxHeartbeats 1600000` |
| Fresh importing file | 12 checks compiled with exit 0 and zero warnings, including both sides of the dyadic test, a rejected mass presentation, the zero-degree counterexample, the raw radius at least four, the Frey implication and the integer-degree obstruction |
| Existing numerical checks | `disc` and `fingerprints` passed against Fable’s pinned verifier. The latter checked 413 parameter pairs |

| SHA-256 | Digest |
| --- | --- |
| New Lean source | `6df8f7e1466d3b122ac98e3caeabacf2ef3922604ba77fe539244f7ae8d62df7` |
| Replayed Lean object | `1f0e7b4173c75b0f62708db67e457d8bd72bd992c765c4c307bd3c0a17f0cd92` |
| Original archive TAR | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| `BombieriLangHeights` | `4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d` |
| `SharpMordellConjecture` | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` |
| `BogomolovMiyaokaYau` | `260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70` |
| Fable’s fact checker | `7087c588411cb7d81d2e283d95aa1e074e35626dbf130a090d8e8d3225502684` |

Reproduce the formal and wiki checks from the repository root.

```sh
python3 tools/lean_4341_toolkit.py compile attacks/lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean --timeout 180
uv run --offline --with sympy python3 wiki/tools/validate_wiki.py --math
```
