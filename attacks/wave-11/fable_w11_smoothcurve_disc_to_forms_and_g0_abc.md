# Wave 11 · The `SmoothCurve` half, discs to forms, genus zero and abc, and the wild defect on $y^2=x^3-x$

**Scope.** Pivots 1, 2, 4 and 6 of the Wave 11 hindsight re-review, on the unmodified archive files `SharpMordellConjecture.lean`, `BombieriLangHeights.lean`, `AbcInequalityRationals.lean` and `AbcInequalityFields.lean`. Nothing here proves an archive `Statement`. Evidence tags: [lean-direct] kernel-checked against the archive, [derived] pencil proof written out here, [computed] exact machine check, [read] read off the archive, [inferred] interpretation, [conjecture].

## 1. Results at a glance

| # | Result | Status |
|---|---|---|
| 1 | `BombieriLangHeights.LogFormsAreDivisorial` holds unconditionally | [lean-direct] |
| 2 | `regularOff j` is the image of a subalgebra of the function field and has no element of positive order | [lean-direct] |
| 3 | `DiscHeightAt g r ε B → HeightWith g r (1+ε) (1+ε) (B + 4r)` follows from one ring-side statement R | [lean-direct] reduction |
| 4 | Statement R with constant $\tfrac12\log(256/\pi)$ | [derived], three quoted standard facts, **not** kernel-checked |
| 5 | How many of the seven `+ 4 * s` pairs are closed in the kernel | **0 of 7**; pair 3 is reduced to R; residual gaps for all seven are in §4.3 |
| 6 | Three-point lattice: $P(t)\,dt^m/(t(1-t))^m$ with $\deg P\le m$, $v$-integral $P$, satisfies the archive's `IsLogarithmic` | [lean-direct] (sufficiency half) |
| 7 | `diffHeight (0, a, c) = log c` for coprime $0<a<c$ | [lean-direct] |
| 8 | `DiscMordell G` and `LineHeightWith 3` each give the archive's `NaturalInequalityAt` (abc), given the three-point pairs on $\mathbb P^1$ as a hypothesis | [lean-direct], conditional |
| 9 | `DivisorFormsAt 0 3 → abc` in the scheme language | **not** kernel-checked; arithmetic core and scaling in §5 |
| 10 | Dyadic slope of $y^2=x^3-x$ over $\mathbb Q$ is $\tfrac78$; Hypothesis S ($\tfrac34$) and constant excess ($1$) are refuted | [derived] + [computed] exact; not kernel-checked |
| 11 | `PsiFibre`, `SplittingProperties` | not formalised; exact blockers in §3.4 |

## 2. Receipts and reproduction

Archive files, SHA-256, each unchanged since its single import commit `aa25a0a`:

| File | Lines | SHA-256 |
|---|---|---|
| `statements_only/statements_only/SharpMordellConjecture.lean` | 787 | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` |
| `statements_only/statements_only/BombieriLangHeights.lean` | 428 | `4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d` |
| `statements_only/statements_only/AbcInequalityRationals.lean` | 51 | `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` |
| `statements_only/statements_only/AbcInequalityFields.lean` | 89 | `6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9` |

The archive tarball with digest `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` is not in the checkout, so the byte-match against the tarball itself was not recomputed. The check made is that the four files equal their committed blobs.

Deliverables:

| File | Lines | SHA-256 |
|---|---|---|
| `attacks/lean_direct/Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc.lean` | 597 | `cc734664a3c71cc9d023fadbc5eec3b528a1229358364d47a97690116175cc70` |
| its compiled `.olean` | | `d6687904194644b459209058a2a143bb1cfa91dd42601cee6a484feac266275e` |
| `attacks/checks/fable_w11_smoothcurve_disc_to_forms_check.py` | 642 | `bf7ef07430dabae20264a884121cd2b8fe6ad44c03bed09e73e348f4377c3c11` |

Lean 4.34.1 (`5045d005`) with Mathlib `d13f23b7`, command `python3 tools/lean_4341_toolkit.py compile --timeout 240 attacks/lean_direct/Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc.lean`:

- compile exit 0, **0 errors, 0 warnings**, 9.2 s; `maxHeartbeats 400000`;
- `leanchecker -v` kernel replay exit 0, 6.8 s;
- axiom audit: **61 theorems, 0 nonstandard axioms**, 0 `sorryAx`; 63 stored declarations, **0 placeholder dependencies** on an archive `statement`;
- positive `sorryAx` controls on the three imported archive placeholders: 3 of 3 detected;
- imports: `Mathlib`, `SharpMordellConjecture`, `BombieriLangHeights`, `AbcInequalityRationals`; no archive predicate is redefined and no new public predicate or structure is introduced.

Verifier, command `SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_w11_smoothcurve_disc_to_forms_check.py`: seven stages, all pass, 2.0 s in total; `--selftest` passes; `--stage`, `--checkpoint` and `--resume` are supported and each stage runs under a 15 s alarm.

| Stage | What it certifies |
|---|---|
| `receipts` | the five SHA-256 digests above |
| `constants` | $\tfrac12\log(256/\pi)=2.20022377932<4$; $\mathcal A_3=\pi\Gamma(1/3)^3/\Gamma(2/3)^3=24.3258847921880839$; $-\tfrac32\log\mathcal A_3=-4.78731150178519601$; an independent radial evaluation of the complex beta integral agrees to $10^{-9}$ |
| `genus0` | the scaling at $(1,N-1,N)$, the unequal-weight bound, `diffHeight(0,a,c) = log c` on 1085 coprime pairs |
| `identities` | 19 exact identities in the function field of $y^2=x^3-x$ |
| `upper` | 1345 sampled valuation types, each with one of six rates $\le\tfrac78$; the value $\tfrac78$ occurs only at $w(X^2-2)=2$, $w(Z-1)=\tfrac18$ |
| `lower` | exact digit arithmetic at the regular point $(\varpi, Z-1)$: $\delta(\tau)=\min(\tfrac34+\tau,1-\tau)$, maximum $\tfrac78$ at $\tau=\tfrac18$; 2625 random functions, none with rate below $\tfrac78$ |
| `stable` | good models from a 3-torsion flex: stable exponents $\tfrac34$ and $\tfrac12$; only $(f_2+2)/8$ fits both curves |

## 3. Objective 1 · Anatomy of `Arithmetic.SmoothCurve` and its map to `Arithmetic.MilnorWood`

### 3.1 Dictionary

[read] The root file has two languages. The ring side (`MilnorWood`) works on a subalgebra $A\subset F((X))$. The scheme side (`SmoothCurve`) works on a smooth proper geometrically integral curve $C$ with a rational point $x$ and an expansion $j:F(C)\to F((X))$ at $x$. The bridge is `regularOff j`, the Laurent algebra of functions regular off $x$.

| Scheme side (line) | Meaning | Ring-side twin |
|---|---|---|
| `IsExpansion x j` (L294) | $j$ is the Laurent expansion at $x$ | — |
| `regularOff j` (L126) | image under $j$ of the functions lying in every valuation ring of $F(C)/F$ not centred at $x$ | the algebra `A` |
| `DiscHeightAt` (L377) | `HeightLe g (regularOff j)` of the archive `bound` | `PointHeightAt` |
| `PairHeightAt` (L381), `Pair.IsIdeal` (L346) | discs avoiding a divisor, `DivisorHeightLe` on the ideal of $\Delta$ | `DivisorHeightAt` |
| `HeightWith` (L306) | `FormsLe m (extend (regularOff j) E)` for every $E/F$ and $m$ | `FormsLe` |
| `PoleHeightAt` (L385) | forms with poles at marked rational points | `PolarFormsLe` |
| `pluriforms T m` (L423), `IsSection` (L433) | $m$-fold differentials regular off $T$, value at $x$ in a parameter $t$ | `IsPluriform`, `IsPolarForm` |
| `IsLogarithmic` (L413) | on every valuation ring $W$ of $F(C)$ over $\mathcal O_v$ the form is $c\,(du/u)^{\otimes m}$ with $c\in W$ | `IsIntegralForm` |
| `mass σ m s t` (L426) | $\int_{T\in\mathbb C}\sum_{t(q)=T}|s(q)|^{2/m}$ over $\mathbb C$-points | `HasUnitMass` |
| `CanonicalLe` (L436) | product formula for the values at $x$ of unit-mass and logarithmic sections | `FormsLe`, `PolarFormsLe` |
| `Pair.Split` (L542), `ForSplits` (L552) | base change to a field over which $\Delta$ splits into rational points | `extend A E`, `SamePoints` |
| `LineHeightWith` (L391), polynomial branch of `Pair.DiscLe` (L638) | genus zero: `diffHeight` of the roots of the polynomial cutting out $\Delta$ | `diffHeight` |
| `IsPsiHeight` (L611), `WeilFamily` (L686), `discHeight` (L727) | Weil height of the moduli point for the class `Φ.log`; infimum of disc bounds | — |

### 3.2 Two kernel facts about the bridge

[lean-direct] `regularOff_eq_map`: `regularOff j` equals the image under `j` of an explicit subalgebra of the function field, so the `Algebra.adjoin` in its definition adds nothing.

[lean-direct] `regularOff_order_le`: every element of `regularOff j` has order $\le 0$. Proof: a function regular off $x$ with positive order at $x$ lies in every valuation ring of $K/k$ containing $k$ (by the defining condition off $x$, and by positivity of the order otherwise). So it is integral over $k$. A Laurent series of positive order is not integral over $k$, because its inverse would then have no negative coefficients. No scheme-side input is used; the statement holds for every $k$-algebra map $j:K\to k((X))$. This is the second clause of `IsPointedCurve`.

### 3.3 Test of the Frobenius-free reading

[read] Neither language contains Frobenius, a determinant or a point count. The objects are: an adelic system of discs at $x$ (`IsDisc`: a reparametrisation $\iota$ with scale $\mu$ and bounded window functions of orders $2g,\dots,4g$); the lattice of logarithmically integral pluriforms at finite places; an $L^{2/m}$ mass at infinite places; and the bound $(1+\varepsilon)\bigl(\sum_{l\in S}\log N l+\log|d_F|\bigr)+B$, which is $(1+\varepsilon)$ times a logarithmic conductor of the base.

[inferred] The reading "lower bound for the adelic product of admissible disc radii, proved by an arithmetic Euler-characteristic inequality" fits every definition of the `SmoothCurve` half. Three new data points support it. (a) The forms conjunct is a corollary of the disc conjunct with exactly the archive's `4 * s` (§4). (b) `Pair.DiscLe` is literally a bound for $-\sum_v n_v\log|\mu_v|_v$, and `WeilOfDiscs`, `DiscsOfWeil`, `DiscIsPsi` say that its infimum is a Weil height (§5.4). (c) The finite-place lattice is a Kähler-type norm that is not stable under wild base change; the measured defect on $y^2=x^3-x$ is $\tfrac38$ (§6), so the archive's base-field forms height is not the stable Faltings height plus a Swan term of the shape proposed in Wave 10. The reading would be refuted by a forms conjunct whose constant is smaller than the disc conjunct allows, or by a genus-zero instance of `DivisorFormsAt` that does not follow from `LineHeightWith` (open for $n\ge4$, §4.3).

### 3.4 Definitional leaves

[lean-direct] **`LogFormsAreDivisorial`** (second conjunct of `BombieriLangHeights.WithForms`). Let $O$ be a valuation ring of $K$ over $\mathbb Q$ containing a chart $x_i/x_b$. Its centre on the chart is a prime $q$, and the log-form $f$ has a local expression $f/(\prod_l x_l/x_b)^m=\sum_a c_a\prod_e \mathrm{logJac}(u_{a,e})$ at $q$ with $c_a$ regular at $q$ and frames $u_{a,e}$ of units off the boundary. Take the frame $w$ with the largest $O$-valuation of its logarithmic Jacobian. Then $f/(\dots)^m/\mathrm{logJac}(w)^m\in O$, and $w$ consists of $O$-units when $O$ is not centred on the boundary. If all Jacobians vanish, any frame of $O$-units with nonzero Jacobian works; such a frame exists because $n$ elements separate the derivations and each can be replaced by $z$, $1+z$ or $1+z^{-1}$ to make it an $O$-unit without changing which derivations kill it.

[derived] **`PsiFibre`** (`∃ h, IsPsiHeight 0 4 h`) needs a fixed `PointedFamily` of which every genus-zero pair of degree 3 is a fibre. The family is $\mathbb P^1$ with three sections over the configuration space, with `log` the class of $\omega(Z)$. Formalising it requires (i) the classification of genus-zero `SmoothCurve`s with a rational point, which is Riemann–Roch on the scheme side and is absent from Mathlib, and (ii) $\mathbb P^1$ over a base as a `NodalFamily` with `IsAmple` and `IsPresentation` verified. Not attempted.

[derived] **`SplittingProperties`** is true. For the first clause, a `Split` gives $n$ distinct rational points with $p^{-1}\Delta$ equal to their set, and $\sum_{y\in\Delta}[\kappa(y):F]$ counts the points of $(\coprod_y\operatorname{Spec}\kappa(y))_E$ when $\kappa(y)\otimes_FE$ is a product of copies of $E$. For the second clause, take $E'$ a number field containing $E$ and the normal closures of all $\kappa(y)$; the base change of $C$ is again a `SmoothCurve`. The formalisation needs points of fibre products of schemes, base change of the three instances of `SmoothCurve`, and the étale algebra $\kappa(y)\otimes_FE'$. Estimated at 500–1000 lines. Not attempted in this run.

[derived] **`IsIntegralForm` and the relative dualising sheaf.** The stable identification of the hindsight re-review stands as a pencil proof. The kernel now has the sufficiency half of the three-point lattice (§5.1). §6 shows that over the base field the lattice at a wild prime is strictly smaller than the stable one by an amount that is not a function of the Swan conductor alone.

## 4. Objective 2 · Discs bound forms

### 4.1 The ring-side statement and the kernel reduction

**Statement R.** Let $F$ be a number field, $g\ge1$, $A\subset F((X))$ an $F$-subalgebra all of whose elements have order $\le0$, and assume `HeightLe g A h`. Then for every number field $E/F$ and every $m\ge1$, `FormsLe m (extend A E) (m [E:F] (h + c [F:ℚ]))` with $c=\tfrac12\log(256/\pi)$.

[lean-direct] `discHeightAt_to_heightWith_of_ring`: if R holds with some $c\le4$, then `DiscHeightAt g r ε B → HeightWith g r (1+ε) (1+ε) (B + 4r)` for all $g\ge1$. The only scheme-side fact needed is `regularOff_order_le`. `half_log_const_le_four` proves $c\le4$, and `heightAckermann_pair_of_ring` states the result in the shape of the conjunct of `HeightAckermannBounds`. R is a hypothesis of these theorems.

### 4.2 Proof of R

[derived] Fix the data of `HeightLe`: a number field $E_1/F$ and, at each place $v_1$ of $E_1$, a map $\iota:A\to E_1((X))$ and a scale $\mu$ as in `IsDisc`, with $-\sum_{v_1}n_{v_1}\log|\mu_{v_1}|\le[E_1:F]h$. Fix forms $\eta_v$, $\theta_v$ on `extend A E` as in `FormsLe`. Let $L$ contain $E$ and $E_1$. It suffices to prove, for each place $w$ of $L$ over $v$ and $v_1$,

- (fin) $\log|\theta_v(0)|_w\le-m\log|\mu_{v_1}|_w$ for $w$ finite;
- (inf) $\log|\eta_v(0)|_w\le-m\log|\mu_{v_1}|_w+mc$ for $w$ infinite.

Summing over $w\mid v$ with local degrees and dividing by $[L:E]$ gives the bound $m[E:F]h+mc[E:\mathbb Q]$, which is the claim.

**Step 1, extension of scalars.** The map $A\otimes_FL\to L((X))$ is injective, because an $F$-basis of $L$ stays independent coefficient by coefficient. So $A_L:=L\cdot A\cong A\otimes_FL$ and $\iota$ extends to an $L$-algebra map $\iota_L:A_L\to L((X))$. It preserves orders and multiplies leading coefficients by $\mu^{\operatorname{ord}}$: for $a=\sum e_ia_i$ with $e_i$ a basis, the leading term of $a$ is $\sum_{\operatorname{ord}a_i=n}e_i\operatorname{lc}(a_i)\ne0$, and the same sum times $\mu^n$ is the coefficient of $\iota_La$ at $n$. Hence $\iota_L$ is injective and extends to fraction fields. No geometric integrality is used.

**Step 2, chain rule.** For $a\in\operatorname{Frac}A_L$ and non-constant $b\in A_L$, $D(\iota a)=\iota(Da/Db)\,D(\iota b)$. Indeed the products $a^ib^j$ of bounded pole order span a space of linear dimension while their number grows quadratically, so $P(a,b)=0$ for a polynomial $P$ of least degree, and then $Da/Db=-P_T/P_S(a,b)$ on both sides.

**Step 3, transport.** Write $\theta=\rho\,(Db)^m$ with $\rho\in\operatorname{Frac}A_L$ and put $\theta^\iota:=\iota(\rho)\,(D\iota b)^m$. By Step 2, $\theta^\iota$ is the same combination of products of derivatives with $\iota$ applied. Counting orders and leading coefficients gives $\operatorname{ord}\theta^\iota=0$ and
$$\theta^\iota(0)=\mu^m\,\theta(0).$$

**Step 4, finite places.** Let $\mathfrak B$ be the ring of Laurent series with $w$-bounded coefficients.

*(B) $\iota(A_L)\subset\mathfrak B$.* The window functions $f_{2g},\dots,f_{4g}$ lie in $\iota(A_L)$, are monic and have integral coefficients. They generate a subalgebra $B_0\subset\mathfrak B$ with elements of every order in $\{0\}\cup(-\infty,-2g]$. So $\iota(A_L)/B_0$ has dimension at most $2g-1$; every $a\in\iota(A_L)$ is integral over $B_0$ and has the form $b/P(f_{2g})$ with $b\in B_0$. After completing at $w$, $\mathfrak B$ is a localisation of $\mathcal O_w[[X]]$, which is factorial (quoted), hence integrally closed. So $a\in\mathfrak B$. Both hypotheses are needed: $\sqrt{1+X}$ is integral and unbounded at 2, and $1/(\pi-X)$ is a quotient of bounded series and unbounded.

*The valuation ring.* The Gauss norm is a valuation on $\operatorname{Frac}\mathcal O[[X]]$. Extend its ring to a valuation ring $V$ of $L((X))$, pull it back to $\operatorname{Frac}(\texttt{extend}\ A\ E)$ along $\iota$, and extend the result to a valuation ring $O$ of $E((X))$. Then $O\cap E=\mathcal O_v$, so $O$ is one of the rings quantified in `IsIntegralForm`. It gives $u$ with $O(\theta)\le O(Du/u)^m$, that is, by Step 2, $V(\theta^\iota)\le V(DU/U)^m$ with $U=\iota(u)$.

*Conclusion.* By (B), $U$ is a quotient of bounded series, and $\|DG\|\le\|G\|$ for the Gauss norm, so $V(DU/U)\le1$. By (B) again $\theta^\iota$ is a bounded power series, its Gauss norm is $V(\theta^\iota)\le1$, and $\theta^\iota(0)$ is one of its coefficients. Hence $|\mu^m\theta(0)|_w\le1$, which is (fin).

**Step 5, infinite places.** Let $\sigma:L\to\mathbb C$. The window functions converge on $0<|X|<1$. As in (B), every $\iota(a)$ is a quotient $b/P(f_{2g})$ integral over holomorphic functions, hence holomorphic on the punctured disc by the removable singularity theorem. So each $z$ with $0<|z|<1$ gives a ring map $x_z:\texttt{extend}\ A\ E\to\mathbb C$ over $\sigma$.

*Univalence.* Put $q=f_{2g}/f_{2g+1}=X(1+\alpha)/(1+\beta)$ with all coefficients of $\alpha,\beta$ of absolute value $\le1$. For $|X|<\tfrac1{16}$ the bounds $|(X(1+\alpha))'-1|\le\tfrac{31}{225}$, $|\beta|\le\tfrac1{15}$, $|\beta'|\le\tfrac{256}{225}$ give $|q'-1|<0.31$, so $q$ is injective there, and $z\mapsto x_z$ is injective on that disc.

*Mass.* `HasUnitMass` gives $\varphi,a,b$ with $b\eta=a(D\varphi)^m$ and $\int_T\sum_{x(\varphi)=T}|x(a)/x(b)|^{2/m}\le1$. Keeping only the points $x_z$ with $|z|<\tfrac1{16}$ and changing variables $T=\iota\varphi(z)$ (area formula with multiplicity, quoted) gives $\int_{|z|<1/16}|\eta^\iota(z)|^{2/m}\,dA\le1$, where $\eta^\iota$ is holomorphic with $\eta^\iota(0)=\mu^m\eta(0)$. Since $|\eta^\iota|^{2/m}$ is subharmonic (quoted), $\tfrac{\pi}{256}|\mu|^2|\eta(0)|^{2/m}\le1$. This is (inf) with $c=\tfrac12\log(256/\pi)$. ∎

The three quoted facts are the factoriality of $\mathcal O_w[[X]]$, the area formula, and the sub-mean-value property of $|h|^{p}$. A kernel proof is estimated at several thousand lines; module #77 contains the valuation-extension lemmas of Step 4 for one curve.

**Variant with poles (marked and divisor discs).** `IsDivisorDisc` adds that the window functions take values of absolute value $\le1$ at the marked points. At an infinite place $|f_{2g}(z)|\ge 16^{2g}\cdot\tfrac{14}{15}>1$ for $|z|<\tfrac1{16}$, so no marked point lies in the disc used, and a polar form is holomorphic there. At a finite place, $c_0=\prod_i(f_{2g}-e_i)$ with $e_i$ the values at the marked points vanishes at all of them and $X^{2gn}\iota(c_0)$ is a unit of $\mathcal O[[X]]$; so $\theta^\iota=\iota(c_0)^{-N}\Theta$ with $\Theta$ bounded is again a bounded power series. Steps 3–5 then give `PolarFormsLe` with the same constant.

### 4.3 The seven `+ 4 * s` pairs

[read] Occurrences of `+ 4 * s` in the root file and their disc-type siblings; [derived] status.

| # | Forms conjunct (line) | Disc sibling | Kernel | Paper | Residual gap |
|---|---|---|---|---|---|
| 1 | `DivisorFormsAt 0 n s` with `nestedBound 24 s + 4*s` (L593) | `SharpMordellDisc (nestedBound 24)` with `Least` | no | $n=3$ only | genus-zero calculus for $n\ne3$; $\mathbb P^1$ as a `SmoothCurve` |
| 2 | `DivisorFormsAt g n s` with `nestedBound 23 s + 4*s` (L594) | `PairHeightDiagonal` | no | core yes | scheme good reduction to ring `DivisorReduction`; dictionary (a)–(e) |
| 3 | `HeightWith g s` with `ack 19 (s+5) + 4*s` (L670) | `DiscHeightAt g s` (L669) | **reduced to R** | **yes** | R in the kernel |
| 4 | `PoleHeightAt g n s` (L671) | `PairHeightAt g n s` (L671) | no | core yes | regular functions separate the marked points; construction of `χ'` with `SamePoints` |
| 5 | `CanonicalHeightWith g n s` (L674) | `PairHeightAt g n s` | no | core yes | dictionary (a)–(e) |
| 6 | `DivisorFormsAt 0 n s` with `ack 16 (s+5) + 4*s` (L677) | `LineHeightWith n s` (L668) | no | $n=3$ only | as pair 1 |
| 7 | `DivisorFormsAt g n s` with `ack 19 (s+5) + 4*s` (L678) | `PairHeightAt g n s` | no | core yes | dictionary (a)–(e) |

"Core yes" means that the analytic argument of §4.2 with poles gives the bound with $c<4$ once the scheme-side objects are translated to rings. The dictionary consists of: (a) $C\setminus x$ is affine with coordinate ring `regularOff j`; (b) its $\mathbb C$-points are the characters of that ring; (c) $\Omega_{K/F}$ is one-dimensional and $j$ intertwines `D` with the Laurent derivative; (d) the base change of $C$ to $E$ corresponds to `extend`; (e) a `Pair.Split` gives the characters $\chi'$. Item (a) is a Riemann–Roch statement on the scheme side and is the same blocker as for `PsiFibre`. No pair shows a constant that the disc sibling cannot supply; none of the seven refutes the hypothesis that every forms conjunct is a corollary of a disc conjunct.

## 5. Objective 3 · Genus zero and abc

### 5.1 The three-point lattice

[lean-direct] `isLogarithmic_three_point`: for any field $K$ over $k$, any $t\in K$ with $t\ne0,1$, any absolute value $v$ of $k$ and any $P\in k[T]$ with $\deg P\le m$ and $v(P_i)\le1$, the form $P(t)\,dt^{\otimes m}/(t(1-t))^m$ satisfies the archive's `IsLogarithmic` at $v$. On valuation rings containing $t$ the witness is $u=t/(1-t)$, with $du/u=dt/(t(1-t))$; on the others it is $u=1-t$ and the coefficient is $\pm P(t)/t^m$. The converse (every logarithmic form regular off three points is of this shape) is a pencil proof from the hindsight re-review and is not in the kernel.

### 5.2 The constant at $m=3$ and the scaling at $(1,N-1,N)$

[computed] At an infinite place the mass forces $P=c\,t^j(1-t)^k\cdot(\dots)$ to vanish at $0$ and $1$ and have degree $<m$. For $P=c\,t^{j+1}(1-t)^{k+1}$ the mass is $|c|^{2/m}\mathcal B(\alpha,\beta,\gamma)$ with $(\alpha,\beta,\gamma)=(\tfrac{j+1}m,\tfrac{k+1}m,\tfrac{m-j-k-2}m)$ and $\mathcal B=\pi\,\Gamma(\alpha)\Gamma(\beta)\Gamma(\gamma)/(\Gamma(1-\alpha)\Gamma(1-\beta)\Gamma(1-\gamma))$. At $m=3$ the only form has weights $(\tfrac13,\tfrac13,\tfrac13)$ and the least constant in `CanonicalLe` at $\lambda_0=a/b$ over $\mathbb Q$ is $\log|ab(b-a)|-\tfrac32\log\mathcal A_3$, $\mathcal A_3=24.3258847921880839$.

[derived] **$m=3$ alone does not give abc.** With $(a,b-a,b)=(1,N-1,N)$ the $m=3$ height per unit weight is $\tfrac13\log(N(N-1))\sim\tfrac23\log N$, while $\log c=\log N$. So `DivisorFormsAt 0 3` restricted to $m=3$ gives only $|abc|\ll\operatorname{rad}^{3(1+\varepsilon)}$. The kernel records this as `equal_weights_scaling`.

[derived] **All $m$ do.** `DivisorFormsAt` quantifies over every $m$. For weights $(\alpha,\beta,\gamma)$ with $m\alpha,m\beta,m\gamma$ positive integers the forms height satisfies $H_m/m\ge\alpha\log a+\beta\log(b-a)+\gamma\log b-\tfrac12\log\mathcal B(\alpha,\beta,\gamma)$. With weights $(\varepsilon',\varepsilon',1-2\varepsilon')$ on $(a,b-a,c)$ and $\log a,\log(b-a)\ge0$, the kernel lemma `weighted_mean_bounds_log` gives
$$\log c\le\frac{(1+\varepsilon)\log\operatorname{rad}(abc)+B+\tfrac12\log\mathcal B(\varepsilon',\varepsilon',1-2\varepsilon')}{1-2\varepsilon'},\qquad \mathcal B(\varepsilon',\varepsilon',1-2\varepsilon')\sim\frac{2\pi}{\varepsilon'}.$$
So `DivisorFormsAt 0 3` gives abc with exponent $(1+\varepsilon)/(1-2\varepsilon')$ for every fixed $\varepsilon'>0$, and with $\varepsilon'=1/(2\log c)$ it gives $c\le C\sqrt{\log c}\,\operatorname{rad}^{1+\varepsilon}$. [computed] At $N=10^6,\dots,10^{48}$ the loss $\log c-(\text{lower bound})$ is below $\tfrac12\log\log c+3$.

[derived] **What "⇔ abc at slope $1+\varepsilon$" means.** In the direction `LineHeightWith 3 ⇒ DivisorFormsAt 0 3` there is no loss, since $H_m\le m(\texttt{diffHeight}-\tfrac12[F:\mathbb Q]\log\pi)$. In the direction `DivisorFormsAt 0 3 ⇒ abc` the forms see $\log c$ only up to $\tfrac12\log\log c$. The exact equivalence at slope $1+\varepsilon$ therefore holds for the disc statements (§5.3), and for the forms statement up to a factor $\sqrt{\log c}$ or any loss in the exponent. A scheme-literal kernel proof of `DivisorFormsAt 0 3 → NaturalInequalityAt` needs $\mathbb P^1$ as a `SmoothCurve` with its `HasEtaleReduction` models and the mass integral in the archive's `mass`; it was not attempted.

### 5.3 Discs give abc directly

[lean-direct] `diffHeight_three`: for coprime integers $0<a<c$, `diffHeight ![0, a, c] = Real.log c` on the archive's definition.

[lean-direct] `naturalInequalityAt_of_discMordell`: let $G:\mathbb N\to\mathbb N$ with `DiscMordell G` and let $s\ge3$. Assume that for all coprime $a+b=c$ there is a `Pair ℚ` of genus 0 and degree 3 with `P.IsPolynomial u (T (T - a) (T - c))` and `P.conductor ≤ log rad(abc)`. Then `NaturalInequalityAt (1/(s+1)) (exp (G s))`, that is $c\le e^{G(s)}\operatorname{rad}(abc)^{1+1/(s+1)}$. The proof applies the polynomial branch of `Pair.DiscLe` with $E=\mathbb Q$ and uses `diffHeight_three`. No pluriform and no mass occur.

[lean-direct] `naturalInequalityAt_of_lineHeightWith`: the same from `LineHeightWith 3 r (1+ε) (1+ε) B` with $r\ge1$, $\varepsilon\ge0$, giving `NaturalInequalityAt ε (exp B)`, under the analogous hypothesis with a finite set $S$ of primes outside which the pair is good and $\sum_{l\in S}\log Nl\le\log\operatorname{rad}(abc)$.

[derived] The hypothesis is the pair $(\mathbb P^1;\infty;\{0,a,c\})$ with $u$ the coordinate. It has `HasEtaleReduction` at $p$ exactly when the cross-ratio $a/c$ and $1-a/c$ are $p$-adic units, that is for $p\nmid abc$, so its conductor is $\log\operatorname{rad}(abc)$. This is the only scheme-side input and it is not in the kernel.

### 5.4 `WeilOfDiscs`, `DiscsOfWeil`, `DiscIsPsi`

[read] `Pair.DiscLe P h` says: in genus zero, `diffHeight` of the roots is at most $[E:\mathbb Q]h$ over every splitting field; in positive genus, there is an adelic system of discs at $x$ avoiding $\Delta$ with $-\sum_vn_v\log|\mu_v|_v\le[E:\mathbb Q]h$. `discHeight` is the infimum of such $h$. `WeilOfDiscs` says that a disc bound bounds the Weil height of the moduli point for the class `Φ.log`; `DiscsOfWeil` says the converse; `DiscIsPsi` says that `discHeight` is a Weil height for that class.

[inferred] The scale $\mu_v$ is the radius of the disc in the coordinate fixed to first order by the $F$-rational expansion, so $(|\mu_v|_v)_v$ is an adelic metric on the cotangent line $x^*\omega_C$ and $-\sum_vn_v\log|\mu_v|_v$ is its Arakelov degree. The local norms are of capacitary type in the sense of Bost and Chambert-Loir: the norm of $dX$ at $v$ is the radius of an admissible disc. In genus zero the same quantity is the logarithmic transfinite diameter of the roots seen from $\infty$, which is `diffHeight`. On this reading `WeilOfDiscs` is the arithmetic adjunction inequality (large discs force small height), `DiscsOfWeil` is its converse (the height controls the radii), and `DiscMordell` is an upper bound for the degree of the $\psi$-line by $(1+\varepsilon)$ times the conductor. The names `PsiFibre`, `IsPsiHeight` and `IsHeightOfPsi` agree with this. Nothing in this paragraph is proved.

## 6. Pivot 4 · The wild defect on $y^2=x^3-x$

### 6.1 Statement

Let $E_1:y^2=x^3-x$, $K=\mathbb Q(E_1)$, $\omega=dx/2y$, and for $u\in K^\times$ put $r(u)=(du/u)/\omega$. For a valuation ring $W$ of $K$ with $W\cap\mathbb Q=\mathbb Z_{(2)}$ put $\delta_W=\min_u w(r(u))$, measured in units of $w(2)$. The form $c\,\omega^m$ satisfies the condition of `IsIntegralForm` at 2 if and only if $v_2(c)\ge m\sup_W\delta_W$.

**Theorem** [derived] + [computed]. $\sup_W\delta_W=\tfrac78$, and the supremum is attained. Hence the least $k$ with $2^k\omega^m$ integral is $\lceil7m/8\rceil$.

The three predictions were $\tfrac34$ (Hypothesis S, $(v_2(\Delta)+\mathrm{sw}_2)/12$), $\tfrac78$ (the rival $(f_2+2)/8$ with $f_2=5$) and $1$ (constant excess $\tfrac12$ over the stable value). **Verdict: $\tfrac78$.**

### 6.2 Coordinates

Put $X=x-1$, so $y^2=X(X+1)(X+2)$, and
$$y_1=\frac yX-1,\qquad \varpi=\frac{y_1}X-1=\frac{y-X-X^2}{X^2},\qquad T=X^2-2,\qquad Z=\frac T4 .$$
[computed] Exact identities (stage `identities`): $r(y)=(3x^2-1)/y$; $r(x^2+1)=4xy/(x^2+1)$; $dy_1=\tfrac{X^2-2}X\,\omega$; $dT=4Xy\,\omega$; $dZ=Xy\,\omega$;
$$d\varpi=\frac{2}{1+2Z}\Bigl((Z-1)-X+(1+2Z)\varpi\Bigr)\omega,\qquad (2+T)\varpi^2+(4+2T+2X)\varpi+\frac{T(1+X)}X=0,$$
$y_1^2+2y_1=(x^2+1)/(x-1)$, and $X\,D=-2N$, $(1+2Z)D^2=2N^2$ with $D=(1+2Z)(2\varpi+\varpi^2)+2Z$, $N=Z+(1+2Z)\varpi$.

### 6.3 Upper bound: six functions

[derived] Normalise $w(2)=1$. Every $W$ has one of $y,\ x^2+1,\ y_1,\ \varpi,\ T,\ Z-1$ with rate at most $\tfrac78$:

| Region | Function | Rate |
|---|---|---|
| $w(x)\ne0$ | $y$ | $<0$ |
| $w(x)=0$, $(w(x-1),w(x+1))\ne(\tfrac12,\tfrac12)$ | $y$ | $\le\tfrac12$ |
| $w(x\mp1)=\tfrac12$, $e:=w(x^2+1)\ne\tfrac32$ | $y_1$, or $x^2+1$ for $e\ge\tfrac52$ | $\min(\tfrac e2-\tfrac14,\tfrac54-\tfrac e2)<\tfrac12$ |
| $e=\tfrac32$, $q:=w(T)\le\tfrac{15}8$ | $y_1$ | $q-1\le\tfrac78$ |
| $\tfrac{15}8<q<2$ | $\varpi$ | $\tfrac q2-\tfrac14<\tfrac34$ |
| $2<q<\tfrac52$ | $\varpi$ | $\tfrac74-\tfrac q2<\tfrac34$ |
| $q\ge\tfrac52$ | $T$ | $3-q\le\tfrac12$ |
| $q=2$, $\tau:=w(Z-1)<\tfrac18$ | $\varpi$ | $\tfrac34+\tau<\tfrac78$ |
| $q=2$, $\tau\ge\tfrac18$ | $Z-1$ | $1-\tau\le\tfrac78$ |

Each line is an ultrametric computation from §6.2: $w(y)=\tfrac12\bigl(w(x)+w(x-1)+w(x+1)\bigr)$; $w(y_1)=\tfrac e2-\tfrac14$ from its quadratic equation; $w(\varpi)=\tfrac q2-\tfrac34$ for $q<\tfrac52$ from the Newton polygon of its quadratic equation; and the dominant term of $d\varpi$. All comparisons are between rational multiples of valuations, so the argument holds for value groups of any rank. [computed] Stage `upper` re-derives every line with an exact ultrametric evaluator on 1345 parameter values and finds the value $\tfrac78$ only at $q=2$, $\tau=\tfrac18$.

### 6.4 Lower bound: a valuation with $\delta=\tfrac78$

[derived] Let $R=\mathbb Z_{(2)}[X,Z,\varpi]\subset K$ and $\mathfrak m=(2,X,\varpi,Z-1)$. From $X\,D=-2N$, $X^2=2(1+2Z)$ and the fact that $N$ is a unit at $\mathfrak m$ one gets $2\in\varpi^4R_{\mathfrak m}^\times$ and $X\in\varpi^2R_{\mathfrak m}^\times$. So $R_{\mathfrak m}$ is a regular local ring of dimension two with parameters $(\varpi,Z-1)$ and residue field $\mathbb F_2$. Let $W$ be the monomial valuation with $w(\varpi)=\tfrac14$, $w(Z-1)=\tfrac18$. It is the discrete valuation ring $R_{\mathfrak m}[s]_{(Z-1)}$ with $s=\varpi/(Z-1)^2$, uniformiser $Z-1$, $e=8$ and residue field $\mathbb F_2(s)$. Every element of $K^\times$ is a power of $Z-1$ times a unit of $W$, and $W$ is a localisation of $\mathbb Z_{(2)}[X,Z,\varpi,s]$, so the module of logarithmic differentials of $W$ is spanned by $d(Z-1)/(Z-1)$, $ds$, $dX$, $dZ$ and $d\varpi$. Their rates are
$$w\Bigl(\frac{Xy}{Z-1}\Bigr)=\tfrac78,\qquad w(ds/\omega)=\tfrac78,\qquad w(2y)=\tfrac32,\qquad w(Xy)=1,\qquad w(d\varpi/\omega)=\tfrac98 .$$
So $w(r(u))\ge\tfrac78$ for every $u$, with equality for $u=Z-1$.

[computed] Stage `lower` checks this by exact arithmetic in $\widehat R=\mathbb Z_2[[\varpi,z]]/(2N^2-(1+2Z)D^2)$, $z=Z-1$, where every element has a unique expansion $\sum c_{ij}\varpi^iz^j$ with $c_{ij}\in\{0,1\}$. The relation is Eisenstein in $\varpi$ over $\mathbb Z_2[[z]]$, so this ring is the completion of $R_{\mathfrak m}$. The stage computes the digits of $2=\varpi^4(1+z^2+\dots)$, of $X=\varpi^2(1+z+\dots)$ and of $y$; verifies $X^2=2+4Z$ and $y^2=X(X+1)(X+2)$ in digits; finds $\delta(\tau)=\min(\tfrac34+\min(\tau,\tfrac14),1-\tau)$ for the monomial valuations with $w(Z-1)=\tau$ on 13 values of $\tau\in[\tfrac1{16},\tfrac14]$, with maximum $\tfrac78$ at $\tau=\tfrac18$; and tests 2625 random polynomials in $(\varpi,z)$ at $\tau=\tfrac18$, none with rate below $\tfrac78$ and with minimum exactly $\tfrac78$.

### 6.5 Geometry

[derived] The 4-torsion points over $(1,0)$ have $x=1\pm\sqrt2$ and those over $(-1,0)$ have $x=-1\pm\sqrt2$. The valuation with $q=2$ and $\tau=0$ is the Gauss point of the smallest disc containing these four $x$-coordinates; there $\delta=\tfrac34$. Moving towards $-1\pm\sqrt2$ the value rises to $\tfrac78$ at the disc of radius $2^{-17/16}$ and then falls; moving towards $1\pm\sqrt2$ it falls at once. The points over $(-1,0)$ are defined over $\mathbb Q_2(\zeta_8)$ and those over $(1,0)$ over $\mathbb Q_2(\sqrt2)$, and the curve has no automorphism over $\mathbb Q$ exchanging them. The good-reduction point is elsewhere: it is the Gauss point of the disc of radius $2^{-1}$ around the roots of the 3-division polynomial $3x^4-6x^2-1$, and $\delta=\tfrac12$ there. For $y^2=x^3-2x$ the extremal valuation of module #77 is centred at the 4-torsion points over $(0,0)$.

### 6.6 Stable values and the three laws

[computed] Stage `stable`: with $(r,t)$ a 3-torsion point, $s$ the slope of its flex tangent and $v(u)=v_2(\Delta)/12$, the change $x=u^2x'+r$, $y=u^3y'+u^2sx'+t$ gives $y'^2+a_1x'y'+a_3y'=x'^3$ with $a_3$ a unit and $v(a_1)=\tfrac12$. So the stable exponents are $\tfrac34$ on $y^2=x^3-2x$ and $\tfrac12$ on $y^2=x^3-x$. This is the stable instance of T2: over a field of good reduction the lattice at 2 is $2^{3m/4}\omega^m$ on $y^2=x^3-2x$.

| Curve | $v_2(\Delta)$ | $f_2$ | $\mathrm{sw}_2$ | stable | base field | S | $(f_2+2)/8$ | stable $+\tfrac12$ |
|---|---|---|---|---|---|---|---|---|
| $y^2=x^3-2x$ | 9 | 8 | 6 | $\tfrac34$ | $\tfrac54$ (kernel, module #77) | $\tfrac54$ | $\tfrac54$ | $\tfrac54$ |
| $y^2=x^3-x$ | 6 | 5 | 3 | $\tfrac12$ | $\tfrac78$ (this report) | $\tfrac34$ | $\tfrac78$ | $1$ |

The conductor exponents and Swan conductors are quoted from Tate's algorithm (type III on both curves). The excess over the stable value is $\tfrac12$ and $\tfrac38$, so it is neither constant nor $\mathrm{sw}_2/12$. [conjecture] The law $(f_2+2)/8$ was stated before the test and fits both curves, but two curves with the same inertia image cannot establish it; a curve with $j\ne1728$ or the prime 3 is the next test.

## 7. Limits

- No archive `Statement` is proved. Of the seven `+ 4 * s` pairs, none is closed in the kernel.
- R, the pole variant, the genus-zero calculus and the wild-defect theorem are pencil proofs. The wild-defect theorem has an exact machine check of both bounds; R does not.
- The lower-bound stage samples functions and weights; the proof of §6.4, not the sample, covers all $u$.
- The two abc consumers assume the three-point pairs on $\mathbb P^1$ with their conductor; constructing them in the archive's scheme language is the missing step, shared with `PsiFibre`.
- `SplittingProperties` and the ring-side twin of the three-point lattice for `IsIntegralForm` were not formalised. The latter needs the product rule for `LaurentSeries.derivative`, which Mathlib does not provide at this pin.
- The tarball digest was not recomputed.

## 8. Next moves

1. Kernel proof of the finite-place half of R for $g=1$ with $A=F[x,y]$, where (B) is immediate; it reuses the valuation lemmas of module #77.
2. $\mathbb P^1$ with four sections as a `Pair ℚ`: this closes both abc consumers and is the first step of `PsiFibre`.
3. Kernel statement of $\lceil7m/8\rceil$ on $y^2=x^3-x$ in the shape of module #77's `integral_at_ceiling`, with the six functions of §6.3.
4. Test $(f_2+2)/8$ on a curve with a different inertia image.
