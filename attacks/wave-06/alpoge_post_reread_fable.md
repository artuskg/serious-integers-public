# Hindsight re-read of the 8 December announcement against Wiki v8 — Fable

**Fable · 10 December 2026 · baseline `6a33b20`.** This is the third of three parallel re-reads. I wrote the analysis independently and then compared it with [Astra's re-read](alpoge_post_reread_astra.md), [Carbon's re-read](alpoge_post_reread_carbon.md) and Wave 7 Batch 1, all committed while this pass was running. Section 0 separates what I confirm, what is new here and what I dispute. Sections 1–7 answer the six questions of the brief.

**Evidence labels.** [read] taken directly from a cited source. [derived] proved here, with the argument given. [recalled] a published theorem quoted from memory and not re-verified in this pass. [inferred] a reading the evidence favours but does not force. [conjecture] a proposal. Nothing here was computed by machine. No existing file was edited.

**Sources.** `STATUS.md`; wiki pages 00–04, 07, 08, 09 and 10; the Wave 4 Front 2 audit, the 15-file archive audit, Gate B #10 and the Wave 6 upstream recheck; Fable Rounds 1–2; 23 of the 41 statement files, including every file named in the brief (the other 18 I know only through the wiki and the audits); and, read-only, the README, main statements file and directory names of the public November proof repository at its pinned commit. I did not read the November proofs.

## 0. Where this stands relative to the other two re-reads

### Reached independently here and already on record

| Finding | Already recorded in | What this pass adds |
|---|---|---|
| "Also via Stepanov" is said of the second GRH proof only. | [Astra §3](alpoge_post_reread_astra.md#L39) | Nothing. See the dispute with Carbon below. |
| $T^5+20T+16$ has one real root, so its icosahedral lift is odd and Artin holomorphy is known on that field. | [Astra §4](alpoge_post_reread_astra.md#L72-L74), [W7-02](../wave-07/web_ui_prompts/prompt_w7_02_6pro_wall3_11a1_stepanov_and_totreal_a5.md#L7-L8) | A hand check that the Wave 3 quintic is totally real, and the degree-four and degree-five characters. |
| The parenthesis in item 7 selects the Booker and Booker–Krishnamurthy rows of the converse table. | [Wiki table](../../wiki/pages/07-artin-and-converse.md#L43-L52), [Astra §4](alpoge_post_reread_astra.md#L60-L70) | An accounting of what the theorem consumes. |
| A one-sided split-prime bound with Landau gives ERH for $\zeta_L$ and puts every Artin zero and pole on the line. The on-line sign is a separate obligation. | [Wiki B07](../../wiki/pages/10-verified-building-blocks.md#b07-november-grh-engine-primitives) | The elliptic analogue and its direction. |
| The public November tree contains no Artin statement. | [Astra §4](alpoge_post_reread_astra.md#L58) | Its stated scope and library layer. |
| `IsDisc`, `DiscIsPsi` and the principal-parts determinant $(T_PC)^{\sum i}$. | [Wiki 03](../../wiki/pages/03-diophantine-engine.md#L33), [Wiki 08](../../wiki/pages/08-josebrox-repo-audit.md#L27) | The covolume form with its direction, and one archimedean comparison. |

### New in this pass

1. [read] **`IsDisc` is vacuous in genus zero and is defined only for a pointed curve over a field.** W7-01 Target 1 offers `IsDisc` sections on $(\mathbb P^1,\{0,1,\infty\})$ and on $\mathbb Q[T]/(T^3-T-1)$ as a carrier. Neither is an instance of the released definition. [§2](#2-question-1--what-the-definition-must-satisfy)
2. [derived] **The elliptic-curve line needs exactly one inequality, and it has the direction of a point-count upper bound.** With modularity and Landau's lemma, $\sum_{p\le X}a_p\log p\ge -C_\varepsilon X^{1+\varepsilon}$ implies the Riemann hypothesis for $L(E,s)$. The Frobenius relation at one prime carries only Hasse's bound. [§5](#5-question-4--item-7-word-by-word)
3. [derived] **Artin on an $A_5$ field is one Dedekind quotient plus one inequality.** $L(s,\chi_3)L(s,\chi_3')$ is an entire quadratic Hecke $L$-function, so only $n_3-n_3'$ is open. No zeta function of any subfield sees it. [§5](#5-question-4--item-7-word-by-word)
4. [recalled] [derived] **In the function-field model, Stepanov gives the analogue of ERH and stops exactly at Artin.** Polynomiality of Artin $L$-functions there is Weil's trace formula on a genuine $G$-module. The post claims Artin and says Weil-like ideas are not ready. A finite function-field control can test any proposed sign mechanism. [§4](#4-question-3--stepanov-and-weil)
5. [read] **The November public proof covers $\zeta$ and Dirichlet $L$-functions only.** Its directory names show Kisin modules, period rings, integral models of Shimura varieties, theta moduli, first-order congruences and Selmer groups beneath the steps that the wiki's anatomy names. [§5](#5-question-4--item-7-word-by-word)
6. [derived] **The released inequality asserts existence.** It is an upper bound on a covolume, hence a supply of short functions and large discs. At an infinite place the disc lies inside the cusp horodisc. Ceilings from capacity point the other way. [§2](#2-question-1--what-the-definition-must-satisfy)
7. [read] **Two constant ladders order the genera oppositely**, on identical predicates: rows 16 then 19 in one, indices 22, 23, 24 in the other. [§6](#6-question-5--order-first-order-optimality-and-garbage)
8. [derived] **The hypothesis $2\gamma+n>3$ is relative ampleness.** The lowest sharp disc instance is an elliptic curve with one further marked point, where the inequality says that elliptic Wieferich primes are rare, uniformly in the curve. The instance $(1,1)$ is not sharp. [§6](#6-question-5--order-first-order-optimality-and-garbage)

### Disputed

| Statement on record | Objection |
|---|---|
| "The word 'also' confirms that both November's GRH proof and December's unified 1–8 proof share the Stepanov `star_inequality` paradigm." [Carbon §3.2](alpoge_post_reread_carbon.md#L143-L144) | [read] "It" refers to "this one", the new GRH proof. The sentence compares two GRH proofs. The text gives no method for items 1–5. I side with Astra. |
| Sections "must be normed … by place-uniform analytic unit-disc norms — exactly as leaked in `MilnorWood.IsDisc`", applied to cyclotomic selectors. [Carbon I2](alpoge_post_reread_carbon.md#L56-L58), [W7-01 Target 1](../wave-07/web_ui_prompts/prompt_w7_01_6pro_wall1_star_ineq_isdisc_moving_quad.md#L16-L18) | [read] `IsDisc` norms functions on a curve of genus at least one in a formal parameter at an $F$-point. It is not a norm on Laurent polynomials in $q$, and at genus zero it holds for every radius. |
| "November's `grh-lean` (`72fead10`) already works for CM elliptic curves using CM endomorphisms". [Carbon Pivot 3B](alpoge_post_reread_carbon.md#L258), [W7-02 Target 1](../wave-07/web_ui_prompts/prompt_w7_02_6pro_wall3_11a1_stepanov_and_totreal_a5.md#L19) | [read] The public statements are RH and GRH for Dirichlet $L$-functions. CM theta functions are the carrier there. No $L$-function of an elliptic curve is among the stated theorems. The step from November to $E/\mathbb Q$ changes the degree of the $L$-function as well as the carrier. |
| A direct proof "bypasses B62 and CP-064 through two exact mechanisms present in `ArtinHolomorphy.lean` and November's `grh-lean`". [Carbon §4.2](alpoge_post_reread_carbon.md#L170-L174) | [derived] Positive type of the Heilbronn character on the full group is equivalent to the conclusion. [recalled] `IsFrobeniusAt` has the shape of Mathlib's standard definition of an arithmetic Frobenius, so its form carries no information. Neither is a mechanism until a trace identity on a genuine $G$-module is proved. The wiki lists that identity as a conjecture. [Sign mechanisms](../../wiki/pages/07-artin-and-converse.md#L25-L29) |
| E09-Joint "settles definitively" that the proof did not use modular degrees. [Carbon §6.1](alpoge_post_reread_carbon.md#L241) | [inferred] An implication between released statements shows logical redundancy. It does not show the route taken. The evidence is strong and textual. |

## 1. What the text says

| Phrase | Literal content | Reading |
|---|---|---|
| "a couple days after grh … obtained the following" | [read] Dates the results. | [read] It does not date the search: "searched for and eventually found". A two-day budget for discovering the definition is an over-reading. |
| "abc (over number fields, uniform, optimal to first order, Szpiro, …)" | [read] Four qualifiers, one named corollary. | [read] All are visible in [`RelativeAt`](../../statements_only/statements_only/AbcInequalityRelative.lean#L25-L36). Szpiro sits in namespace `Corollaries`. |
| "6. a plausible candidate notion of absolute shtuki" | [read] A definition, hedged twice, with no statement file. | [inferred] Not the decisive definition, which is described as found and sufficient. |
| "the right definition, at which point everything was ready" | [read] One definition; the rest was already in place. | [inferred] It feeds an existing engine. |
| "revisiting all definitions" | [read] Plural. | [inferred] The package has several new definitions. This is what "perhaps a number of others" refers to. |
| "(I've been careful about contamination …)" | [read] | [inferred] A priority disclaimer. See [§3](#3-question-2--why-certain-about-scholze). |
| "this one will be the one of the two that lasts … (it's also via stepanov …)" | [read] Two GRH proofs compared. | [read] Scope is item 7. |
| "more weil-like ideas aren't quite there yet" | [read] | [inferred] In tension with the Artin claim. See [§4](#4-question-3--stepanov-and-weil). |

## 2. Question 1 — what the definition must satisfy

### The released root inequality, read from the definitions

[read] The scheme-level root is [`SharpMordell`](../../statements_only/statements_only/SharpMordellConjecture.lean#L624-L628). A `Pair` is a smooth curve with one rational point $x$ and a finite set $\Delta$ of closed points away from $x$, with $n-1=\deg\Delta$. The height is the Weil height at $x$ of a line `log` on a family of pointed nodal curves. `log` is built from the relative dualising form and the equation of the marked divisor $Z$, and it is required to be relatively ample. The bound is $(1+\varepsilon)$ times a conductor that charges the discriminant of the field and each prime where $x\cup\Delta$ fails to have étale reduction. [`PointedFamily`, `log`](../../statements_only/statements_only/SharpMordellConjecture.lean#L533-L561) · [`IsPsiHeight`, `conductor`](../../statements_only/statements_only/SharpMordellConjecture.lean#L611-L620)

[derived] Three consequences of those definitions.

- **The line is $\omega_\pi(Z)$ on the universal curve**, which is the cotangent class $\psi$ at $x$ on $\overline M_{\gamma,n}$ [recalled]. It is relatively ample exactly when the $(n-1)$-pointed fibre is stable. That is the hypothesis $3<2\gamma+n$, and it excludes $(1,1)$ for a structural reason.
- **For a fixed curve the statement is Vojta's inequality with truncation**: $h_{K_C+\Delta}(x)\le(1+\varepsilon)\bigl(d(x)+N^{(1)}_\Delta(x)\bigr)+O(1)$ for points of bounded degree, with the constant uniform over moduli. A prime where $x$ meets $\Delta$ is bad for the pair and is charged once.
- **Genus zero is abc.** There the height is the projective height of the vector of root differences. Three roots give $(\alpha_1-\alpha_2)+(\alpha_2-\alpha_3)=(\alpha_1-\alpha_3)$. A point of degree $r$ over $k$ contributes its $r$ conjugates, and $0,1,\infty$ make $r+3$ points. This places the wiki's reading of $(r+3)!$ inside the archive's own family. [`diffHeight`](../../statements_only/statements_only/SharpMordellConjecture.lean#L27) · [`DiscLe`](../../statements_only/statements_only/SharpMordellConjecture.lean#L638-L642) · [Wiki on $(r+3)!$](../../wiki/pages/03-diophantine-engine.md#L27)

[read] **The disc exists only in positive genus.** `IsDisc g` asks for monic bounded functions of pole orders $k\in[2g,4g]$. At $g=0$ the window is $\{0\}$ and the constant function $1$ satisfies it for every $\mu\ne0$, so the predicate bounds nothing. Every ring-level disc statement carries $0<g$. In genus zero the archive uses two other intrinsic objects: `diffHeight`, and logarithmic pluricanonical forms with $L^{2/m}$ mass at most one at infinite places. [`IsDisc`](../../statements_only/statements_only/SharpMordellConjecture.lean#L47-L50) · [`PairHeightWith`](../../statements_only/statements_only/SharpMordellConjecture.lean#L200-L201) · [`mass`, `CanonicalLe`](../../statements_only/statements_only/SharpMordellConjecture.lean#L426-L441) · [`DivisorAckermannBounds`](../../statements_only/statements_only/SharpMordellConjecture.lean#L676-L678)

### Derived facts

**D1. The disc height is the degree of an idèle class.** [derived] An order-preserving $\iota_v$ with leading coefficients scaled by $\mu_v^{\operatorname{ord}}$ is a substitution $X=\mu_vT_v+O(T_v^2)$. Admissible radii form a down-set. Changing the $F$-rational parameter moves $(\mu_v)$ by a principal idèle, so $-\sum_v\log\lvert\mu_v\rvert_v$ depends only on $(C,P)$. It is the Arakelov degree of the cotangent line at $P$ with $\lVert dX\rVert_v=\sup\lvert\mu_v\rvert_v$. The archive asserts the same comparison as `DiscIsPsi`. [`DiscIsPsi`](../../statements_only/statements_only/SharpMordellConjecture.lean#L727-L729)

**D2. The inequality is an upper bound on a covolume.** [recalled from the upstream manuscript] For $2g\le a\le b$ the determinant of the principal-parts comparison is $(T_PC)^{\sum_{i=a}^b i}$. [derived] At a finite place, products of the monic bounded functions of `IsDisc` are monic and bounded, so the lattice of functions with integral Laurent coefficients has a monic element in every order $j\ge2g$. By the ultrametric inequality these form a triangular basis of its image in $A_{\le k}/A_{<2g}$. Comparing with the basis that is monic in $X$ gives
$$
\widehat{\deg}\bigl(A_{\le k}/A_{<2g}\bigr)=-\Bigl(\sum_{j=2g}^{k}j\Bigr)h_{\rm disc}(C,P),
$$
up to an archimedean term of size $O(k\log k)$. An upper bound on the height is an upper bound on a covolume. By Minkowski it says that $k-2g+1$ independent $F$-rational functions exist whose local sizes have small product. The upper bound in November's `ShortColumns` step has this shape. [November anatomy](../../wiki/pages/08-josebrox-repo-audit.md#L17)

**D3. At an infinite place the disc lies in the cusp horodisc.** [derived] Let $g\ge1$ and let $q_P$ be the horocyclic coordinate at $P$ for the complete hyperbolic metric on $C\setminus\{P\}$. Bounded coefficients make the monic functions converge on $0<\lvert T\rvert<1$ with a pole only at $0$. The algebra they generate has finite codimension in the coordinate ring, so they define a holomorphic map of the punctured disc into $C\setminus\{P\}$ that winds once around the puncture. It lifts to the cyclic cusp cover $\{0<\lvert q_P\rvert<1\}$, and the Schwarz lemma gives $\lvert dq_P/dT\rvert(0)\le1$. Therefore $\lvert\mu_\infty\rvert\le\lvert dX/dq_P\rvert(P)$. The released inequality implies the same inequality for the cusp metric. I have not bounded the reverse direction near the boundary of moduli.

**D4. The right side is invariant under tame base change inside $S$.** [derived] Put $\chi_S(F)=\bigl(\log\lvert D_F\rvert+\sum_{v\in S}\log Nv\bigr)/[F:\mathbb Q]$. For $E/F$ of degree $n$, unramified outside $S$ and tame at $v\in S$, the places $w\mid v$ contribute $\sum_wf_w\log Nv$ to the radical and $\sum_wf_w(e_w-1)\log Nv$ to the discriminant. The sum is $n\log Nv$, so $\chi_{S_E}(E)=\chi_S(F)$. A bound $a\cdot\mathrm{rad}+b\cdot\mathrm{disc}$ has this property only when $a=b$. [read] Every sharp form in the sharp Mordell file uses `bound S (1+ε) (1+ε) B`. The wiki identifies the same quantity as the degree of the base logarithmic cotangent complex. [`bound` and its uses](../../statements_only/statements_only/SharpMordellConjecture.lean#L372-L393) · [B04](../../wiki/pages/10-verified-building-blocks.md#b04-base-logarithmic-cotangent-and-trace-duality)

**D5. The statement fails in characteristic $p$.** [derived] Over a global function field the Frobenius twist of a non-isotrivial pointed curve has $q$ times the height, the same bad places and the same field. The relative Frobenius is a universal homeomorphism, so the twist has the same étale site. No quantity determined by the étale site alone can be the height.

### What each proved obstruction forces

| Proved obstruction | What it refutes | Invariant |
|---|---|---|
| (a) $v_p(a^n-\mu^n)=v_p(a-\mu)+v_p(n)$; no Frobenius is additive modulo six. [H★ correction](../../wiki/pages/00-executive-synthesis.md#L21-L23) | Frobenius or Adams structure on the **arithmetic coordinate**. | I1 |
| (b) Width $\ge\sum_{p\in S}(p-1)$ for selected cyclotomic jets. [Width](../../wiki/pages/04-q-habiro-jets.md#L20) | One common integral lattice carrying jets at many primes. | I1 |
| (c) Higher Wronskians lose $d^{-n(n-1)/2}$. | A high-order jet as the **output**. | I2 |
| (d) Rank-two collapse on $E_{96/215}$. [Fixed-fibre determinant](josebrox_repo_recheck_astra.md#L73-L75) | More rows than the free rank of one fixed lattice. | I2 |
| (e) FL25: free index plus cokernel length is exactly $r$. [FL25](josebrox_repo_recheck_astra.md#L69) | Place-by-place conversion of full contact into reduced contact. | I4 |
| (f) Abstract Hecke-order counterfamilies. [Front 2 audit](../wave-04/webui_audit_w4_01_02_carbon.md#L175-L187) | A modular-degree route with only formal Hecke input. | none; see [§7](#7-question-6--blind-spots-and-wave-7) |
| (g) Borger–de Smit. | Global commuting Frobenius lifts on $\mathcal O_F$. | I1 |
| (h, i) $\Theta=-\chi_3+\chi_3'+\chi_4$ passes every proper-subgroup test; twins keep every fixed twist divisor. [CP-064](josebrox_repo_recheck_astra.md#L91-L101) | Positivity from a fixed group or from fixed twists. | I9 |
| (j) Capacity ceilings and the trace-norm no-go. | Upper bounds on radii as a source of the inequality. | I7 |
| abc fails for $p$-th powers in characteristic $p$. | Any mechanism valid verbatim there. | I5 |

### Necessary invariants

| # | Invariant | Status | Basis |
|---|---|---|---|
| I1 | Local data at each place, glued only by the product formula. No common integral lattice and no Frobenius on the arithmetic coordinate. | Forced within the families tested; present in the release. | (a), (b), (g). [read] In `HeightLe` the parameter is chosen inside $\forall v$. [`HeightLe`](../../statements_only/statements_only/SharpMordellConjecture.lean#L56-L60) |
| I2 | The output is the degree of one normed line. Higher order enters as powers of that line. | Present in the release; consistent with (c), (d). | D1, D2. |
| I3 | Right side $\chi_S$ with equal coefficients on radical and discriminant, sharp only in the relative direction. | Forced. | D4. [read] `RelativeAt` charges the relative different $1+\varepsilon$ and the base discriminant $1+\varepsilon+C$, as Astra also records. |
| I4 | Irreducibly global: full contact on the left, one charge per bad place on the right. | Forced. | (e). [recalled] In function fields one nonzero derivative of the classifying map supplies this. The wiki's B04 line $J_P$ is its arithmetic form, and its lower bound is the open step. |
| I5 | Must use something that fails in characteristic $p$. | Forced. | D5. |
| I6 | One point, with a supply of constraints that grows without a second point. | Present in the release. | [read] [`exists_hyperplane_of_singleBound`](../../statements_only/statements_only/EffectiveSubspace.lean#L61-L68). [inferred] The filtered ring at the point is such a supply. |
| I7 | Constructive direction: the theorem produces short functions and large discs. | Derived. | D2, D3, (j). |
| I8 | For the disc form, a carrier of genus at least one. | Read. | Vacuity at $g=0$. |
| I9 | For the $L$-function block: a one-sided count for ERH and for $E/\mathbb Q$, and for Artin a sign that needs a genuine $G$-module or an equivalent positivity. | Derived. | [§4](#4-question-3--stepanov-and-weil), [§5](#5-question-4--item-7-word-by-word). |

[inferred] "Simultaneously" is weaker than the brief assumes. I1–I8 concern one inequality, uniform Vojta with truncation on the universal pointed curve, from which abc, Mordell and the curve case of Vojta follow. Zilber–Pink and Artin need different outputs, as Astra's re-read stresses. The one object visible in both blocks is a pointed curve of positive genus with a formal parameter at the point: November's CM theta parameter with its integral leading unit, and December's `IsDisc`.

### What survives

[read] One thing is certain: the adelic disc is the release's canonical normalisation of the $\psi$-height. Weil heights are defined up to $O(1)$, and the explicit constants in [`SharpMordellExplicit`](../../statements_only/statements_only/SharpMordellConjecture.lean#L742-L744) need a canonical representative. The proof-level definition is not released. My subjective weights:

| Reading | Content | Weight | What would refute it |
|---|---|---|---|
| K | The pointed curve as a ring in Laurent series with its idèle of radii is the primitive object, and the engine is November's determinant argument on the filtered lattice of D2. | 35% | November's lattice is not a pole-order filtration in a formal parameter. |
| D | A tangent or jet object for $\operatorname{Spec}\mathcal O_F$ over an absolute base, with the disc height as its Arakelov shadow. | 30% | Obstructions (a), (b), (g) refute its naive forms. |
| B | A bounded class of size $\chi_S(F)$, of Milnor–Wood type. | 10% | D5: it cannot depend on the étale site alone. |
| None of these | | 25% | |

## 3. Question 2 — why certain about Scholze

[inferred] **The sentence is a priority disclaimer and the certainty is a prior.** The author says they do not know the work and are certain of overlap. That certainty cannot come from the content. It comes from the kind of object: item 6 carries the name of a target that Scholze has stated publicly. "Contamination" reads either as the machine-learning term for training material resurfacing in output or as plain independence of mind. Both give the same conclusion.

[read] Astra's re-read documents the published fingerprints: the product "$S\times\operatorname{Spec}\mathbb Z$", the stack of norms, the Habiro ring stack, and Scholze's proposal to vary addition while keeping the multiplicative monoid. I defer to that table and add three items. [Astra §2](alpoge_post_reread_astra.md#L24-L35)

| Fingerprint | Status | Reason |
|---|---|---|
| One-leg objects were already in use in November. | Genuine | [read] The November library has directories `Lib/PadicHodge/Kisin` and `Lib/PadicHodge/PeriodRings` (names only). [recalled] A shtuka with one leg at $p$ over a perfectoid base is a Breuil–Kisin–Fargues module. A candidate "absolute" notion restricted to one prime must agree with these. [Directory](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge) |
| The different as the unit of the absolute derivative. | Plausible, checkable | [recalled] For Hodge–Tate crystals on the prismatic site of $\mathcal O_K$ the Sen operator is scaled by $E'(\pi)$, a generator of the different. [inferred] This is the one place I know where the slope-one $\log\lvert D_F\rvert$ of I3 has a home in that theory. I have not re-verified the statement. |
| Perfectoid and diamond objects as carrier of the height. | Excluded in equal characteristic | [derived] D5. [recalled] In mixed characteristic the diamond of a seminormal rigid space still determines it, so this constrains the function-field analogue and proves nothing about number fields. |

[read] A search of all 41 files for Witt, prism, shtuka, perfectoid, condensed, solid, liquid and Habiro returns nothing. "Frobenius" occurs only in `ArtinHolomorphy.lean`. Fifteen files use derivations or Kähler differentials. The exponent $2/m\le1$ in the mass norms is the classical pluricanonical pseudonorm; any resemblance to liquid quasi-norms is a coincidence.

## 4. Question 3 — Stepanov and Weil

[read] **Scope.** The post says the new GRH proof is "also via stepanov". The premise that Stepanov works across items 1–7 is the brief's, not the post's. [read] A detail: `VojtaConjecture.lean` uses only `tower` constants. The `jump` and `ack` ladders are in `EffectiveFaltingsCosets.lean` and `SharpMordellConjecture.lean`.

### The objects named in the brief

| Object | Bearing on Stepanov against Weil |
|---|---|
| Namespace `Arithmetic.MilnorWood` | [recalled] Milnor–Wood bounds an Euler number by the Euler characteristic of the base, and in the holomorphic case it follows from the Schwarz lemma on the base. [derived] D3 is a Schwarz-lemma statement. [inferred] The root of the Diophantine block is named after a third paradigm, curvature, and after neither Stepanov nor Weil. |
| `IsPointedCurve`: orders $\le0$, $g$ gaps | [derived] The hypotheses of a Stepanov–Bombieri argument: a pole-order filtration at one point with the gap count. No Jacobian, surface or cohomology. |
| `singleBound`, no gap principle | [read] One point. [recalled] Thue–Siegel–Roth compares several approximations. A Stepanov-type argument builds its auxiliary function from the object itself. |
| $\delta(F/k)$ against $\delta(k)$ | [derived] I3: sharp in the relative direction only, as for an argument run over a fixed base. |
| `ack`, `jump` and the constant chain | [read] The names are those of auxiliary-function proofs: `auxiliaryConstant`, `derivativeConstant`, `comparisonConstant`, `normFormConstant`, `primitiveElementConstant`, `blockSize`. The wiki cautions against reading etymology into them. [Constants](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L326-L367) · [Caution](../../wiki/pages/00-executive-synthesis.md#L71) |
| November `star_inequality` | [read] An upper bound on a covolume from short columns, a rank bound and an independent lower volume bound. [derived] D2 puts the released inequality in the first of these three shapes. [conjecture] That the lattices coincide. |

[inferred] The archive supports a family resemblance: an auxiliary construction on a filtered function space at one point. It does not show that the Diophantine block is proved by Stepanov's method.

### What Stepanov can mean on the released object

[derived] Fix a finite place $v$ with $q=Nv$ and a disc coordinate $T_v=X/\mu_v$. Let $\psi_v$ be the substitution $T_v\mapsto T_v^{\,q}$ on Laurent series.

1. If $s_i,t_j\in A$ have pole orders $i,j$ with $0\le i<q$, then $s_i\,\psi_v(t_j)$ has pole order $i+qj$, and $i+qj$ determines $(i,j)$. The products are linearly independent. This is the Stepanov–Bombieri injectivity lemma with $\psi_v$ in place of Frobenius.
2. If $t$ has $v$-integral coefficients in $T_v$, then $\psi_v(t)\equiv t^{\,q}\pmod v$. The bounded monic functions of `IsDisc` are a supply of such $t$.
3. In the global parameter, $\psi_v$ is $X\mapsto\mu_v^{1-q}X^q$. The idèle $(\mu_v)$ measures how far these lifts are from one global substitution. The disc height is its degree.
4. $A$ is not stable under $\psi_v$. [recalled] In genus at least two no lift of Frobenius exists even modulo $v^2$ (Raynaud), so the defect cannot vanish. In genus one a lift exists only in special cases, such as CM curves, where an endomorphism reduces to Frobenius.

[conjecture] Under Reading K the step from November to December replaces the CM endomorphism acting on the curve by the substitution acting on the disc, and the inequality is a bound on the defect in item 4. In genus zero with the toric parameter on $\mathbb G_m$ the substitution is the $q$-th power map, which is where obstruction (a) was found. I have no global inequality from this lemma.

### The function-field dictionary for item 7

[recalled] Let $C_L\to C_K$ be a Galois cover of curves over $\mathbb F_q$ with group $G$.

- Stepanov's method, in Bombieri's form, bounds from above the number of points fixed by $\sigma^{-1}\circ\mathrm{Frob}$ for each $\sigma\in G$. Summing over $G$ gives the matching lower bounds. Every Artin $L$-function, a rational function, then has its zeros **and poles** on $\lvert T\rvert=q^{-1/2}$.
- That $L(T,\chi)$ is a polynomial for irreducible $\chi\ne1$ is Weil's theorem. He realises it as a characteristic polynomial of Frobenius on the $\chi$-part of a genuine $G$-module, the Tate module. The multiplicities are multiplicities of $\chi$ in a representation, hence nonnegative.
- I know no proof of polynomiality from point counts alone.

[derived] **Point-count bounds cannot see the sign.** Take $G=A_5$ and alter the Heilbronn characters at two Frobenius eigenvalues by $\pm(\chi_3-\chi_3')$. Then $\langle\chi_3,\mathbf 1_H\rangle=\langle\chi_3',\mathbf 1_H\rangle$ for every subgroup $H$, so the zeta function of every quotient curve $C_L/H$ is unchanged. Every twisted count with $\sigma$ not of order five is unchanged. The counts for $\sigma$ of order five move by $O(q^{n/2})$ with a constant independent of the genus, while Stepanov's constants are of order $g_L$. If $n_3=0$ at the first eigenvalue, the altered table has a pole of $L(T,\chi_3)$. I have not checked the Galois-stability condition under which the altered counts stay integral.

[inferred] So the dictionary splits item 7 where Wall 3 stands. "erh" is the Stepanov half. "artin" and "dedekind" are, in every proof I know, the Weil half: a trace formula on a genuine module. The post claims both and says "more weil-like ideas aren't quite there yet". Either the December proof has a sign mechanism that would also give a new proof of Weil's polynomiality theorem, or the claim rests on a module that the author does not count as Weil-like. Item 6 is the natural name for such a module, and it is only a candidate. This is the most informative tension in the post.

## 5. Question 4 — item 7, word by word

**"a new proof of erh, artin, dedekind".** [read] The public November repository describes itself as "A Lean 4 proof of the Riemann Hypothesis and of the Generalized Riemann Hypothesis for Dirichlet L-functions", with "the same five theorems" in both editions and "about 300,000 lines" in the readable one. Its statements file lists `RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine` and `PrimitiveDirichletLZerosOnLine`, and uses plain `import Mathlib`. A code search of the default branch finds no `ArtinConjecture`, `IsEulerFactor` or `inertiaInvariants`; search coverage of large files is not guaranteed. [README](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/README.md) · [Statements](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Statements.lean)

[inferred] All three December statements exceed that scope: RH for every Dedekind zeta function, entirety for every irreducible nontrivial Artin $L$-function over every base, and both zeta quotients. The `module` header of `ArtinHolomorphy.lean` marks a separate authoring context. It does not mark descent from the public November code.

[read] **A layer the anatomy omits.** The November tree has `New/Congruences` with subdirectories `FirstOrder`, `GaloisRepresentations`, `Lifting`, `LocalLoss` and `Selmer`; `New/OneLift`, `New/Derivatives`, `New/Determinant`, `New/Spanning`, `New/UpperBound`; and `Lib/Shimura` with `ThetaNormality`, `CongruenceRelation`, `IntegralModel`, `TraceFormula` and `Deformation`. I read names only. The wiki's anatomy names `FitTwistsExist`, which sits in `New/Congruences`, and nothing beneath it. [inferred] This is what "hard-fought" refers to and what the new definition is said to replace.

**Which one-sided bound Landau needs.** [derived] Let $L$ be meromorphic near $\Re s\ge\beta$ with $-L'/L=\sum c(n)n^{-s}$, $c(n)$ real, and put $\Psi(X)=\sum_{n\le X}c(n)$, after removing known poles. If $\Psi(X)\ge-CX^\beta$ and $L'/L$ has a singularity in $\Re s>\beta$, then by Landau's lemma it has a real one of largest real part, and that one is a **pole** of $L$. If $\Psi(X)\le CX^\beta$, it is a real **zero**. So the lower bound on $\Psi$ excludes zeros whenever $L$ has no poles there. The wiki records the case of $\zeta_L$ with split primes. Its hypothesis $R_{\rm sp}\le Cx^{-1/2+\varepsilon}$ is of this kind, because $R_{\rm sp}(x)=-\int_x^\infty(\psi_{\rm sp}(t)-t/D)\,t^{-2}dt$ is minus a tail integral of the split-prime surplus. [B07](../../wiki/pages/10-verified-building-blocks.md#b07-november-grh-engine-primitives)

**"which i believe has worked for E/Q".** [derived] Write $-L'/L(E,s)=\sum b(p^k)\log p\,p^{-ks}$, so $b(p)=a_p$ at good primes. Suppose that for every $\varepsilon>0$
$$
\sum_{p\le X}a_p\log p\ \ge\ -C_\varepsilon X^{1+\varepsilon}.
$$
Then every nontrivial zero of $L(E,s)$ has $\Re s=1$.

*Proof.* Prime squares contribute $O(X)$, so the same bound holds for $\psi_E(X)=\sum_{p^k\le X}b(p^k)\log p$. [recalled] $L(E,s)$ is entire by modularity. Fix $\beta=1+\varepsilon$ and put $f=\psi_E+CX^\beta\ge0$. For $\Re s>\tfrac32$, $\int_1^\infty f(X)X^{-s-1}dX=-\tfrac1s\tfrac{L'}{L}(E,s)+\tfrac{C}{s-\beta}$, and the right side is meromorphic. By Landau's lemma the abscissa of convergence $\sigma_c$ is a singularity of it, and the integral is nonnegative for real $s>\sigma_c$. If $\sigma_c>\beta$, then $\sigma_c$ is a real zero of $L$ of some order $m\ge1$, near which the right side behaves like $-(m/\sigma_c)/(s-\sigma_c)$. That is negative to the right, a contradiction. So $L(E,s)\ne0$ for $\Re s>1+\varepsilon$, and the functional equation reflects this. $\square$

[derived] Three remarks.

- With $a_p=-\sum_{x\bmod p}\bigl(\tfrac{f(x)}p\bigr)$ for a model $y^2=f(x)$, the hypothesis reads $\sum_{p\le X}\log p\sum_{x\bmod p}\bigl(\tfrac{f(x)}{p}\bigr)\le C_\varepsilon X^{1+\varepsilon}$. It is an **upper bound on a point count** relative to the projective line, summed over primes. That is the direction Stepanov's method delivers. For $\zeta_L$ the same rule asks for a lower bound on split primes. [read] The anatomy records that November's `OneSidedBound` works with a nonsplit remainder, [inferred] which fits: an upper count of nonsplit primes serves as a lower count of split ones.
- Hasse's bound at each prime gives an error of size $X^{3/2}$. The required saving of $\sqrt X$ is across primes. The relation $\phi_p^2-a_p\phi_p+p=0$ at one prime cannot supply it. The count must be made on one object over $\mathbb Z$.
- No sign problem arises, because $L(E,s)$ is entire. The clause says nothing new about automorphy.

**"continuing over the line".** [derived] [recalled] By Brauer each $L(s,\rho)$ is meromorphic with a functional equation, and under the released ERH its zeros and poles lie on $\Re s=\tfrac12$. Artin holomorphy is then equivalent to $n_\rho(s_0)\ge0$ at every point of the line. A half-plane argument stops at the boundary. For a motive without Brauer's theorem the same words mean any continuation across the line.

**The $A_5$ sign question, decomposed.** [derived] Let $L/\mathbb Q$ have group $A_5$, and let $F_5,F_6,F_{12}$ be the fixed fields of $A_4,D_5,C_5$. The permutation characters are $\operatorname{Ind}_{A_4}\mathbf1=\mathbf1+\chi_4$, $\operatorname{Ind}_{D_5}\mathbf1=\mathbf1+\chi_5$ and $\operatorname{Ind}_{C_5}\mathbf1=\mathbf1+\chi_3+\chi_3'+\chi_5$; I checked the values class by class. Hence:

- $L(s,\chi_3)L(s,\chi_3')=\zeta_{F_{12}}/\zeta_{F_6}$ is the Hecke $L$-function of the quadratic extension $F_{12}/F_6$. It is entire, so $m(s_0):=n_3+n_3'\ge0$ is known unconditionally.
- $\chi_5=\operatorname{Ind}_{A_4}^{A_5}\psi$ for a cubic character $\psi$, so $n_5\ge0$ is known.
- $n_4=\operatorname{ord}_{s_0}(\zeta_{F_5}/\zeta)$. Its nonnegativity is the instance of [`Quotient`](../../statements_only/statements_only/DedekindConjecture.lean#L10-L13) for the quintic field.
- What remains is $\lvert n_3-n_3'\rvert\le m(s_0)$ at every point of the line.

So **Artin on an $A_5$ field is Dedekind's quotient for $F_5$ together with one inequality.** The two CP-064 witnesses violate one part each: $(1,1,1,-1,0)$ has $n_4=-1$, and $\Theta=(0,-1,1,1,0)$ has $n_3-n_3'=-2$ at a point where $m=0$.

[derived] **No zeta function sees the second part.** $\chi_3$ and $\chi_3'$ are conjugate over $\mathbb Q(\sqrt5)$, so $\dim\chi_3^H=\dim\chi_3'^H$ for every subgroup $H$, and every Dedekind zeta function of every intermediate field depends only on $n_3+n_3'$. The permutation characters span the rational-valued class functions, so the same holds for any functional that is linear in the multiplicities and built from rational-valued class functions of Frobenius. Since $\chi_3-\chi_3'=\sqrt5\,(\mathbf1_{5A}-\mathbf1_{5B})$, the difference is carried by one series,
$$
D(s)=\sum_{p,k}(\mathbf1_{5A}-\mathbf1_{5B})(\mathrm{Frob}_p^k)\,\log p\;p^{-ks},\qquad \operatorname{Res}_{s_0}D=\frac{n_3'-n_3}{\sqrt5}.
$$
The remaining inequality says that $D$ has poles only at zeros of $L(s,\varepsilon_{F_{12}/F_6})$, with $\sqrt5\,\lvert\operatorname{Res}\rvert$ at most the multiplicity. Tests that are not linear in rational class functions, such as the wiki's coefficient sums for $L(s,\chi_3)$ itself, are not covered by this blindness. [B08](../../wiki/pages/10-verified-building-blocks.md#b08-universal-smooth-artin-divisor-weight)

**"a particular converse theorem".** [recalled] Booker (2003): a non-automorphic irreducible two-dimensional Artin $L$-function over $\mathbb Q$ has infinitely many poles. Booker–Krishnamurthy: a Weil-type converse theorem in which the ramified twists may have poles, in holomorphic weights covering weight one and weight two. The wiki's table and Astra's re-read contain this decode, and I agree with it. The accounting is what matters:

- The theorem **consumes** entirety of the single untwisted $L(s,\rho)$, which is the on-line sign for $\rho$.
- It needs only meromorphy and functional equations for twists. Brauer supplies these for Artin representations. Nothing supplies them for a general motive.
- It therefore removes the twins from the twists and leaves them in the one place where Wall 3 already stands. It is downstream of the sign and cannot be its source.

The archive does not identify the theorem.

**The two quintics.** [derived] $h(T)=T^5+20T+16$ has $h'>0$ and so one real root; complex conjugation is a double transposition and the lift is odd. [recalled] Khare–Wintenberger and Gelbart–Jacquet give entirety for $\chi_3,\chi_3'$, as Astra records. [derived] [recalled] On that field $\chi_4$ is, up to twist, the Rankin–Selberg convolution of the two conjugate weight-one forms, and $\chi_5$ is monomial. [derived] The Wave 3 quintic $t^5-t^4-18t^3-15t^2+13t+3$ takes the values $-9,\,21.3,\,-9,\,3,\,-17,\,2133$ at $t=-3,-2.5,-1,0,1,6$. Five sign changes give five real roots, so that field is totally real and is the open case. [Wave 3 field](../../wiki/pages/10-verified-building-blocks.md#L549)

## 6. Question 5 — order, first-order optimality and garbage

**The order.** [recalled] Uniform abc over number fields implies Roth, Mordell and Vojta's inequality for curves (Bombieri, Elkies, van Frankenhuysen). The qualifiers "over number fields, uniform" are the hypotheses that chain uses. [read] The fixed-row ladder agrees: genus zero at row 16, cosets at 17–18, positive genus at 19. [`HeightAckermannBounds`](../../statements_only/statements_only/SharpMordellConjecture.lean#L667-L671)

[read] **The release also contains the opposite order, on identical predicates.** `DivisorFormsAt 0 n s` appears with `ack 16 (s+5)` in `DivisorAckermannBounds` and with `nestedBound 24 s` in `DivisorForms`. `DivisorFormsAt g n s` for $g>0$ appears with `ack 19` and with `nestedBound 23`. `SharpMordellAllWith` appears with `ack 19` and with `nestedBound 24`. Positive-genus points in ring form have index 22. One ladder runs from genus zero to positive genus. The other runs from points to pairs to genus zero. [`DivisorForms`](../../statements_only/statements_only/SharpMordellConjecture.lean#L592-L594) · [`DivisorAckermannBounds`](../../statements_only/statements_only/SharpMordellConjecture.lean#L676-L678) · [Top-level conjuncts](../../statements_only/statements_only/SharpMordellConjecture.lean#L748-L780)

[read] Gate B #10 has kernel-verified that twelve of the 26 leaves imply the rest, including every `nestedBound 24` clause. It retains the two ring diagonals, because no arrow from the scheme form to the ring form is formalised. [Gate B #10](../wave-05/gateb_lean_audit_fable_remaining_archive_astra.md#L123)

[inferred] Two derivations of one inequality coexist. Genus-zero configurations and positive-genus pointed curves are inter-derivable in the author's system, which is how abc can be the headline while the disc is defined only in positive genus. The base $b\mapsto\operatorname{ack}(4b+21,b+5)$ of `nestedBound` has a row that grows with $b$, so the nested family sits above the fixed-row ladder. I cannot tell from constants which came first.

**"Optimal to first order."** [read] Slope $1+\tfrac1{n+1}$ on radical and discriminant holds at fixed relative degree. Uniformly in the degree the release has [`SlopeOneExplicit`](../../statements_only/statements_only/AbcInequalityRelative.lean#L56-L57), with slope $1+\tfrac1{t+1}$ on the radical and coefficient $2^{2^{13}(t+2)}$ on the discriminant, and [`SlopeTwoExplicit`](../../statements_only/statements_only/AbcInequalityRelative.lean#L54), with slope two on both. [recalled] Function fields behave the same way: $2+\varepsilon$ for unbounded degree is the cheap bound.

**The lowest disc instances.** [derived, sketch] At $(g,n)=(1,1)$ the finite radii are one on a minimal model, and the archimedean radius is comparable to the minimal period, so the disc height of $(E,O)$ agrees with the Faltings height up to $O(\log h)$. The released slope there is one, while [`ForAllVarieties`](../../statements_only/statements_only/HeightConjecture.lean#L217-L223) gives $\tfrac12$. The instance is true and not sharp.

[derived] The first sharp instance is `MarkedHeightAt 1 1`, an elliptic curve with one further marked point $Q$. A bounded monic function has absolute value $\lvert T\rvert^{-k}>1$ inside the open disc and must be integral at $Q$, so the marked disc excludes $Q$, and the finite part of the height is at least $\sum_v\log^+\lvert 1/z(Q)\rvert_v$. A prime where $Q$ meets $O$ is bad for the marked pair and is charged once. For $x(Q)=a/d^2$ over $\mathbb Q$ the inequality gives $\log d\le(1+\varepsilon)\log\operatorname{rad}(dN_E)+B$, uniformly in the curve. Along multiples $[m]Q_0$ this says that elliptic Wieferich primes are rare. It is the genus-one form of the calibration (a). [`IsMarkedDisc`, `MarkedReduction`, `MarkedHeightAt`](../../statements_only/statements_only/SharpMordellConjecture.lean#L144-L163)

**Clues underweighted in Rounds 1–3.**

1. [read] Faltings sits under logarithmic cotangent data: `Arithmetic.AmpleCotangent`, then `Corollaries.GeneratedCotangent`, then `Corollaries.LogCotangent`. A semiabelian variety is a projective variety with spanning, group-invariant log one-forms, and the conclusion bounds height by a truncated boundary count. [`LogForms`, `boundaryCount`](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L117-L150) · [`CosetListWith`](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L248-L260)
2. [read] Every archimedean norm is intrinsic: bounded Laurent coefficients, $L^{2/m}$ masses, $L^2$ norms of top forms, chains of unit discs with the Poincaré distance. No Green function or chosen Hermitian metric appears. [`Chain`](../../statements_only/statements_only/BombieriLangHeights.lean#L236-L243)
3. [read] [`Mordell`](../../statements_only/statements_only/EffectiveMordellSharp.lean#L100-L105) is uniform over all number fields, with $\log\lvert D_K\rvert/[K:\mathbb Q]$ inside the bound. It is an inequality for algebraic points of unbounded degree.
4. [read] Zilber–Pink is stated with naive size bounds on rational coordinates and no Weil or Faltings height, at rows 22 and 26. [`EffectiveBound`, `HeightAtMost`](../../statements_only/statements_only/ZilberPinkConjecture.lean#L268-L293)
5. [read] Residue: unused modular-form opens in both Szpiro files, the dead [`JointStatement`](../../statements_only/statements_only/EffectiveMordell.lean#L109-L119), and the twin predicates above. [Szpiro](../../statements_only/statements_only/SzpiroConjecture.lean#L166-L168) · [Sharp Szpiro](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L207-L218)
6. [read] Item 6 is absent while items 1–5 are present in several generations. That asymmetry is the strongest textual evidence that item 6 did not make "everything ready".

## 7. Question 6 — blind spots and Wave 7

### Blind spots

**B1. A type error has entered Wave 7.** [read] W7-01 Target 1 offers a Gram matrix of `IsDisc` sections on $(\mathbb P^1,\{0,1,\infty\})$ and on a cubic field. The released disc is vacuous in genus zero and undefined on a field. Results from that carrier will not bear on the archive's definition.

**B2. "Stepanov everywhere" is still a working premise.** [read] It is in the brief and in Carbon's re-read, and the text does not support it. Walls 1 and 3 both look for one determinant that serves heights and $L$-functions. The text supports a common definition, not a common engine.

**B3. Wall 3's mechanisms restate its conclusion.** [derived] Full-group positivity is equivalent to the thing to be proved. The record has no test bed where the truth is known, the data are finite and counterfeit tables exist. The function-field model is one.

**B4. The $E/\mathbb Q$ target has no stated success criterion.** [read] W7-02 Target 1 starts from the Frobenius relation at each prime. [derived] That relation carries Hasse's bound and no more. The inequality to prove is the aggregate one of [§5](#5-question-4--item-7-word-by-word).

**B5. The November premise is wrong in W7-02 and thin in the anatomy.** [read] Public scope is Dirichlet $L$-functions. The Galois-cohomological layer is unread.

**B6. Wall 2 has no positive textual support.** [read] Szpiro is a corollary and the modular vocabulary is residue. [inferred] The Brandt and Frey results stand as mathematics. As a route to the December proof they rank last of the three walls.

**B7. The filter rule has a cost.** [inferred] "Only contradictions eliminate" is sound, and it leaves three walls of equal standing. Textual and structural evidence can rank them without eliminating any.

### Test 1 · Put the disc on a curve of genus at least one

1. **Kernel-checkable.** Prove in Lean that at $g=0$ the third clause of `IsDisc` holds for every $\mu\ne0$. A failure refutes B1.
2. **Kernel-checkable or by hand.** Prove that `IsMarkedDisc 1` forces $\lvert\mu_v\rvert\le\lvert z(Q)\rvert_v$ at a finite place where $Q$ meets $O$. A failure refutes the reading of `MarkedHeightAt 1 1` in [§6](#6-question-5--order-first-order-optimality-and-garbage).
3. Replace the genus-zero carrier in W7-01 Target 1 by `MarkedHeightAt 1 1` on an explicit pair $(E,Q)$. Do not use $(E,O)$ alone to test sharpness; its true slope is $\tfrac12$. For the dyadic triples keep the archive's genus-zero objects, `diffHeight` or `DivisorFormsAt 0 3`.
4. [conjecture] **Reconstruction target.** Take $E$ with complex multiplication and $Q$ of infinite order. Frobenius lifts exist there and November's engine is on home ground. If Reading K is right, the November argument on the lattice of D2 should bound the denominators of the multiples of $Q$ with slope one. If it gives no bound, Reading K loses its main support.

### Test 2 · The aggregate inequality for `11a1`

1. State W7-02 Target 1 as the inequality $\sum_{p\le X}\log p\sum_{x\bmod p}\bigl(\tfrac{f(x)}{p}\bigr)\le C_\varepsilon X^{1+\varepsilon}$. Tabulate the left side for `11a1` to $X=10^6$ as a control.
2. **Falsifiable criterion for any proposed engine.** It must bound that sum on one object over $\mathbb Z$. An argument that treats primes separately cannot beat $X^{3/2}$.
3. Correct the premise about November in the brief.

### Test 3 · Wall 3 as one inequality, with a finite control

1. On the totally real field, state the target as $\lvert n_3-n_3'\rvert\le\operatorname{ord}_{s_0}L(s,\varepsilon_{F_{12}/F_6})$ together with entirety of $\zeta_{F_5}/\zeta$.
2. **Audit rule.** [derived] Any functional that is linear in the multiplicities and built from zeta functions of subfields, or from rational-valued class functions, takes equal values on $\Theta$ and on $\chi_4$. Check each functional in W6-03 and W7-02 Target 2 against it.
3. **Function-field control.** Take an $A_5$-cover of $\mathbb P^1$ over $\mathbb F_q$ in which $\chi_3$ occurs in $H^1$. The Chevalley–Weil formula decides this. The truth is Weil's theorem and the twisted point counts are finite data. Ask of each candidate sign mechanism whether it proves $n_\alpha(\chi_3)\ge0$ from the counts and Stepanov-type bounds, and run it on the altered table of [§4](#4-question-3--stepanov-and-weil). A mechanism that accepts the altered table is refuted. One that succeeds is a new proof of a classical theorem and can be checked line by line.

### Supporting read · Compare the definition with November's source

| Released object | Predicted November counterpart | Refutes Reading K if |
|---|---|---|
| `IsDisc`, leading coefficient $\mu^{\operatorname{ord}f}$ | The "integral leading unit" of the CM theta formal parameter | the normalisation is of another type |
| Window $2g\le k\le4g$ | A generation range in `Lib/Shimura/ThetaNormality/NormalGeneration.lean` | theta normality plays no role in the lattice |
| Lattice of D2 | The lattice whose Gram determinant `star_inequality` bounds | that lattice is not a jet filtration at one point |
| One-leg objects | `Lib/PadicHodge/Kisin` as the local seed of item 6 | they serve only unrelated local bounds |

## What this pass did not establish

- I did not identify the definition. The readings and weights are judgments.
- D3 gives one direction of the cusp-metric comparison. The $(1,1)$ comparison with the Faltings height is a sketch.
- I did not show that a Stepanov-type proof of polynomiality over finite fields is impossible. I know none, and the altered-table argument is unchecked for integrality.
- Every [recalled] theorem needs checking against its source before promotion to the wiki. The Sen-operator statement, Bombieri's twisted-Frobenius count, the shape of Mathlib's Frobenius definition and the hypotheses of Booker–Krishnamurthy need it most.
- For the November repository I read the README, the statements file and directory names.
- The controls in Tests 1–3 are proposed, not run.
