# Wave 7 Slot W7-01 — Wall 1 Constructive Pivot: `star_inequality` Ambient-Width $M$-Cancellation, `MilnorWood.IsDisc` Norms, & Astra's Moving Quadratic Split-Prime Collision ($x_u = u + 7^m\sqrt{2}$)

You are attached the unmodified December 8, 2026 `statements_only.tar` archive (SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).

## Background & Strategic Context (Verified Through Wave 6)
Across Waves 1–6 we established the following hard mathematical facts on Wall 1 (`AbcInequalityRationals`, `AbcInequalityFields`, `AbcInequalityRelative`, `EffectiveRoth`, `SharpMordellConjecture`):
1. **Naive 1-Variable Degree-Charged Polynomial Evaluation Fails:** Evaluating a single rational Laurent polynomial $F_{r,S}(x) \in D_{r,S}^{-1}\mathbb{Z}[x^{\pm 1}]$ vanishing on $\Phi_p$ legs by algebraic degree hits Laurent width $W \ge \sum_{p\in S}(p-1)$ (which dominates $\sum_{p\in S}\log p$), and even sub-power coefficient norm leaves width $\ge \sum(p-1)$ for single diagonal unit jets (`W1`–`W5`).
2. **Three Fresh Breakthrough Facts Just Re-Opened Wall 1:**
   - **Fact A (`W6-01` Cyclotomic Width Escape):** Over $S=\{2,3,5,7\}$ ($\sum(p-1)=13$), the degree-8, Mahler-measure-1 polynomial $F(X) = (X^6-1)(X^2+1)$ satisfies all four $I_p^{\langle 6\rangle}$ ideals, refuting any universal additive-width lower bound $\sum(p-1)$!
   - **Fact B (Pooled-$O_r(1)$-Norm Selector + November GRH `star_inequality` Ambient-Width $M$-Cancellation):** Pooling primes before four-square correction gives a selector $F_{r,S}$ with denominator $D_{r,S} = \prod_{p\in S} p^{\lceil r/(p-1)\rceil} \asymp R_S$ and **$\|F_{r,S}\|_{\ell^1} = O_r(1)$ independent of $|S|$ and $\max S$**! Meanwhile, in November's verified `grh-lean` (`MainInequality.lean`), **ambient width $M$ cancels identically** between the upper bound `ShortColumns` + `SeesawIdentity` ($C \le n(M - mR + L_0)$) and the lower bound `TwistedLattice` ($d_T(M - 3L_0) \le C + 2\delta$) whenever rank $n \ge (1 - \varepsilon) d_T$ (`FewTranslates`), leaving **only** $L_0 = \log\|F_{r,S}\|_{\ell^1} = O_r(1)$ and carrying index $\delta$ against $mR \sim \sum_{p\in S}\log p$!
   - **Fact C (Horizontal vs. Vertical Price Dichotomy & Native $\mathcal{O}_{F,\mathfrak{p}}$-Uniformizer Jets):** Imposing *vertical* 2D closed-point ideal powers $(p,\phi_p(T))^{3k}$ costs exponential rate $\rho^* \in [0.38638, 0.39671]$, whereas imposing *horizontal* valuation divisibility along an arithmetic section costs zero exponential rate (`Prop. H`). Moreover, `W6-05` proved that even $\mathbb{Q}$-pullback logarithmic Hasse jets suffer quadratic wild denominator loss $\binom{n}{2}v_p(e)$, whereas **native local $\mathcal{O}_{F,\mathfrak{p}}$-uniformizer jets on the saturated $\mathcal{O}_F$ lattice have determinant $1$**!
   - **Fact D (The Archive's Own Disc Architecture — `SharpMordellConjecture.Arithmetic.MilnorWood.IsDisc`):** Inspect `statements_only/SharpMordellConjecture.lean` (`IsPointedCurve`, `IsDisc`, `HeightLe`, `HasUnitMass`) and `statements_only/AbcInequalityRelative.lean` (`RelativeAt`, `logarithmicRadical`, `absoluteLogHeight`). `IsDisc` demands place-uniform formal Laurent principal parts of every pole order $2g,\dots,4g$ with **every coefficient of norm $\le 1$**!

## Your Three Concrete Falsifiable Research Targets

### Target 1: Test `star_inequality` Ambient-Width $M$-Cancellation on Pooled-$O_r(1)$ Selectors & `MilnorWood.IsDisc` over $(1, 2^m-1, 2^m)$ and $\mathbb{Q}[T]/(T^3-T-1)$
Construct an explicit rank-$d_T$ Gram matrix / evaluation pairing coupling:
- Pooled-$O_r(1)$-norm selectors $F_{r,S}$ (or `MilnorWood.IsDisc` unit-norm formal Laurent sections on $(\mathbb{P}^1, \{0,1,\infty\})$ and on $\mathbb{Q}[T]/(T^3-T-1)$) over a candidate multiplicative-monoid thickening $\mathbb{Z}[(\mathcal{O}_F,\times)] \twoheadrightarrow \mathcal{O}_F$ or place-uniform disc ring;
- Local `TwistedLattice` translates factoring a **single nonzero untwisted Gram scalar $G_1$** across primes $p \in S$.
Test concretely on:
1. The dyadic $abc$ family $(1, 2^m-1, 2^m)$ ($m = 4, 6, 8, 10, 12, \dots$) with $S = \operatorname{supp}(2^m(2^m-1))$;
2. The non-pure plastic cubic $f(T) = T^3 - T - 1$ ($\mathbb{Q}(\rho)$, bypassing `W5-05`'s pure-cubic obstruction and `W4-05`'s rational-orbit pullback floor $3h \le \deg N$!).

**Decisive Question:** Does the ambient width $M$ actually cancel between `ShortColumns` ($C \le n(M - mR + L_0)$) and `TwistedLattice` ($d_T(M - 3L_0) \le C + 2\delta$) with $d_T/n \to 1$ and carrying index $\delta = o(d_T \log c)$?
- **Either** exhibit a working finite-rank instance achieving $M$-cancellation with $\delta$ controlled below the radical budget, **OR** prove an **exact, tight lower bound on the carrying index $\delta$ (or rank deficit $d_T - n$)** showing precisely where $M$ leaks back in (and isolating the exact missing axiom needed to prevent leakage)!

### Target 2: Astra's Moving Quadratic Split-Prime Collision Test ($x_u = u + 7^m\sqrt{2}$, $u \in \{0, 1, 2\}$)
Consider $F = \mathbb{Q}(\sqrt{2})$ (true field discriminant $D_F = 8$) and the three moving points
$$x_u = u + 7^m\sqrt{2}, \qquad u \in \{0, 1, 2\}, \quad m \ge 1.$$
All three generate the **exact same order** $\mathbb{Z}[x_u] \subset \mathcal{O}_F$ of index $7^m$ (polynomial discriminant $8 \cdot 7^{2m}$), and at the split prime $7$ ($\mathcal{O}_F \otimes \mathbb{Z}_7 \cong \mathbb{Z}_7^2$):
- The true field-different cost at $7$ is **$0$** in all three cases;
- The normalized truncated radical costs at $7$ (`AbcInequalityRelative.AbcStatement.logarithmicRadical`) are **$\log 7$ ($u=0$), $\log 7$ ($u=1$), and $0$ ($u=2$)**, while $h(x_u) = m\log 7 + O(1)$.
- Any bare power-basis $\mathbb{Z}[x_u]$ determinant charges a spurious first-order $m\log 7$ even at $u=2$ (where $x_2, x_2-1$ are units at BOTH places above $7$!).

**Decisive Question:** On $\mathrm{Sym}^2\mathbb{P}^1$ ($K + H_0 + H_1 + H_\infty + \frac{1}{2}\Delta \sim H$, with $\Delta$ the discriminant conic), construct and test the integral evaluation of a *marked* logarithmic section on the normalized quadratic cover $\mathcal{O}_F$ across $x_0, x_1, x_2$:
- Require simultaneously: (a) exact local radical costs $(\log 7, \log 7, 0)$ at $7$, (b) **zero** field-different charge at $7$, (c) a **nonzero** descended evaluation, and (d) an archimedean norm comparison uniform in $m$!
- Show explicitly how saturation from $\mathbb{Z}[x_u]$ to $\mathcal{O}_F = \mathbb{Z}[\sqrt{2}]$ interacts with the $7^m$-congruence between the two conjugate branches $\sigma_1(x_u) \equiv \sigma_2(x_u) \equiv u \pmod{7^m}$: does a naive symmetric-power section suffer an unavoidable $c \cdot m\log 7$ leftover, OR does saturating along the diagonal $\Delta$ absorb the $7^m$ index cleanly? Prove an exact theorem with numerical checks for $m = 1, \dots, 8$!

### Target 3: Exact Lean `4.34.1` Formalization (`Wave7_Wall1_MCancellation_And_SplitCollision.lean`)
Deliver a complete, standalone Lean `4.34.1` (+ Mathlib `v4.34.1`) file directly importing unmodified `SharpMordellConjecture`, `AbcInequalityRelative`, and `AbcInequalityRationals` (`set_option autoImplicit false`, `set_option maxHeartbeats 1600000`, ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `*.statement`), formalizing:
1. The exact `star_inequality` $M$-cancellation lemma and exact carrying-index threshold theorem (with positive & negative controls);
2. The exact algebraic identities, norms, discriminants, order-index $7^m$, and $7$-adic unit/radical certificates for $x_u = u + 7^m\sqrt{2}$ ($u=0,1,2$), plus the exact $\mathrm{Sym}^2\mathbb{P}^1$ saturation matrix identities;
3. Direct archive specializations of `AbcInequalityRelative.Arithmetic.RelativeForm.RelativeAt` and `SharpMordellConjecture.Arithmetic.MilnorWood.IsDisc` / `HeightLe` (and `#print axioms` for every exported theorem).

## Strict Delivery Requirements
- **Pure-Mathematical Filter Rule:** Focus exclusively on rigorous proofs, exact algebraic/analytic computations, and explicit positive/negative controls.
- **NO `lake`, `elan`, `curl`, `.zip`, or external connectors.**
- **Mandatory Inline Output:** Include the **COMPLETE, VERBATIM** Lean file `Wave7_Wall1_MCancellation_And_SplitCollision.lean` inside a single fenced ```` ```lean ```` block in your response.
