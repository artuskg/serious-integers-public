# Fable 5.2 review: the Phase IV / Wave 17 pivot, and adjudication of four Wave 16 List-B items

**Date** 2026-12-11 · **Reviewer** Claude Fable 5.2 (max), bounded review · **HEAD** `b603c9f` at start, `af729ca` at freeze. The commits in between publish Wave 16 audits, Lean module #92 and Wiki v18; I used them only for the novelty check (§C) and two status notes (§A5, §B4). · **Filter** Pure-Mathematical Filter Rule.
**Read set.** `PLAN.md`, and the executive sections and dual lists of [W16-6P4](opus_w16_hasunitmass_polarforms_disc_duality.md#L11-L34), [the 6P2 cross-check](opus_audit_w16_6p2_and_carbon_crosscheck.md#L7-L32), [the 6P1 audit](opus_audit_w16_6p1_dyadic_e4.md#L7-L18) and [Carbon Attack #2](carbon_w16_attack2_t3_gl1_and_class2_dyadic.md#L10-L34). No Lean was compiled and no verifier script was written.
**Labels.** PROVED: complete argument here or in the cited record. COMPUTED: inline exact or numerical spot-check (§C). LIT: standard literature, quoted from memory and not re-read. REC: recommendation. OPEN: not settled.

## 0. Verdict

1. **Phase IV asks the right question, and has a known failure mode.** "What property must the object have?" collapses into naming the conclusion unless the property pins a *canonical* object. For Z5 the record proved this in Wave 1: a bound for any carrier is equivalent to abc, and the missing input is Axiom D, the modular-degree bound (wiki B20–B22). Sol's blueprint $(A_S,\varphi_P)$ re-poses that problem without citing it (§A2).
2. **Rival 3 should be tracked, but as stated it cannot lose.** It needs a pre-registered shared parameter and a separation theorem (§A1).
3. **The Wall-3 split is drawn in the wrong place.** The holomorphy halves of 3A and 3B both follow from one $\mathrm{GL}_2$ hypothesis. Only the size half is abelian (§B2).
4. **List B.** `A5`: $\Phi(x^3-2x)=Q_8$ too, so the $Q_8$ explanation of the $+1/8$ is REFUTED. `B-1`/`B-5`: T-3, T-2 and T-4 have no loophole, but T-4's moral is too weak and Sol's criterion needs a growth clause (new countermodel T-4⁺). `B-8`: essentially tautological. `B2`/`B6`: the equivalence holds in scope; blindness holds only as *truncation*-blindness.

## Part A. Strategic and mathematical review

### A1. Phase-IV shift, Rival 3 and the three gates

**Where it can unlock something.**
- Rival 3 matches what is proved: one local grammar (the unit-witness `dlog` cone and its rounded $\mathbb Q$-divisor) and global theorems of two different kinds (base-direction Z5, cross-prime Z2). It lets a single-pillar theorem be credited without a forced coupling.
- Its best prize is one invariant taking the *same value* in two pillars. The candidate is the conductor: $f_p$ sets $\widehat{\deg}A_S$ in Z5, the level in Z2's functional equation and, through $\mathrm{Sw}$, the Z1 slope defect.
- A separate Diophantine gate lets function-field twins and exact local laws be scored on their own terms.

**Where weak work slips through.**
- **Renaming (the main leak).** Z5 is equivalent to abc on `SI-10` and to the record's Axiom D on Frey triples, and "3A holomorphy" is Artin's conjecture for $\chi_3,\chi_{3'}$ rewritten. "Proof Gap Reduction" rewards such rewrites unless every gate statement enters a *strength ledger*: its position ($\Leftarrow$, $\Rightarrow$ or $\Leftrightarrow$) against `AbcInequalityRationals`, `ExtendedRiemannHypothesis`, `ArtinHolomorphy`, `DedekindConjecture` and the record's own named axioms. An equivalence earns credit only if it changes the type of the problem: finite, decidable, or testable by a holdout.
- **Rival 3 as the residual.** Every outcome short of unification confirms it, and Lane E's null results (0/21 equivalent pairs, 0/31 mergers) cannot separate it from Rival 2. Require (a) a named parameter that must agree across two pillars, with the test fixed in advance, and (b) a separation theorem, not the absence of a bridge.
- **Gate 5(ii) admits definitional theorems** (§B3). Count a class-impossibility theorem only if the class is defined by a property independent of the invariance being proved, and a named natural candidate is shown to lie in it. The record's S-blindness and non-polynomiality conditions are of this good kind ([five geometries](opus_w16_five_foundational_geometries_of_z.md#L400-L401)).
- **Reserving the full gate for "claimed unifications"** means nobody claims one. Keep a standing interface check: every Z5 or Z2 pass states which conductor and which archimedean normalisation it uses.
- **Compression must count independent phenomena.** §B2 shows that 3A-holomorphy and 3B are not independent.
- **Holdouts must sit at the level of the claim.** Local slope holdouts are cheap. A global claim needs a global holdout, drawn after the theory is sealed.

### A2. Sol's Z5 blueprint: the sharpest trap

**The blueprint is the record's Wave 1 carrier problem under new names.** A triple $(L_P,A_S,\varphi_P)$ is a rank-one carrier in the sense of the Wave 1 report. Three results there settle most of what the blueprint asks, and neither `PLAN.md` nor the Wave 16 read set cites them:
- [Budget identity and closure](../wave-01/front2_fable.md#L75-L86) (wiki B20). Every carrier pays $\Delta(y)$ plus waste, so a bound for any carrier is equivalent to abc on the family: "The comparison map carries no information; the independent upper bound carries all of it."
- [Frey–Hecke carrier](../wave-01/front2_fable.md#L125-L140) (B21). A map with norm at most one at every prime, exactly one after saturation, and real norm proportional to the modular degree $m_f$, with exact degrees on 29 triples.
- [Axiom D](../wave-01/front2_fable.md#L204-L218) (B22). The bound $m_f\le C_\varepsilon N^{2+\varepsilon}$ on Frey newforms is necessary for every carrier and sufficient on that one.

**Normal form (the rank-one case of the closure corollary; PROVED).** Over $\operatorname{Spec}\mathbb Z$ a hermitian line bundle is a rank-one lattice with a norm, and its degree determines it. Fix $h\in\mathbb R$ and a squarefree $N$. Every triple $(L,A,\varphi)$ with $\widehat{\deg}L=h$, $\widehat{\deg}A=\log N$ and $\varphi\ne0$ integral at all finite places is isomorphic to
$$L=(\mathbb Z,\ \lVert1\rVert=e^{-h}),\qquad A=(N^{-1}\mathbb Z,\ \lvert\cdot\rvert),\qquad \varphi=n/N,\quad n\in\mathbb Z\smallsetminus\{0\},$$
and then $\log\lVert\varphi\rVert_\infty=\log\lvert n\rvert-\log N+h$. So a triple with $\log\lVert\varphi\rVert_\infty\le\eta h+C_\eta$ exists if and only if $(1-\eta)h\le\log N+C_\eta$: take $n=1$.

- **The trap.** With $N=\operatorname{rad}(abc)$, the choice $\varphi_P=1/\operatorname{rad}(abc)$ satisfies every sheaf-theoretic clause, and the norm bound is then abc verbatim. Existence of $(A_S,\varphi_P)$ carries no content, and the bookkeeping is immaterial: only $\widehat{\deg}A_S+\log\lVert\varphi_P\rVert_\infty$ matters.
- **What Z5 really asks.** A *canonical* nonzero integer $n_P$, an arithmetic Wronskian, with $\lvert n_P\rvert\le C_\eta\operatorname{rad}(abc)H^{\eta-1}$. Canonical means natural in $P$: compatible with base change and with maps of pairs. Over $k[t]$ it is $n_P=\operatorname{rad}(abc)\,W(a,b)/(abc)$, of degree at most $\deg\operatorname{rad}(abc)-\max\deg-1$, and $\deg n_P\ge0$ is Mason–Stothers (COMPUTED on three triples). Over $\mathbb Z$ the record has one carrier whose factors have independent meaning, Frey–Hecke. There the map is primitive, the content sits in the real norm, and the bound is Axiom D.
- **Lemma R (no algebraic Wronskian; PROVED, unaudited).** If $r\in\mathbb Q(x,y)$ and $\operatorname{rad}(ab(a+b))\,r(a,b)\in\mathbb Z$ for all coprime $(a,b)$ off a proper closed set, then $r$ is a polynomial, so $\lvert r(a,b)\rvert\not\to0$. *Proof.* Write $r=G/D$ in lowest terms and let $\pi$ be an irreducible factor of $D$. If $\pi\notin\{x,y,x+y\}$, Lang–Weil at primes $\ell$ that split in the field of definition of a geometric component gives coprime $(a,b)$ with $\ell\mid\pi(a,b)$ and $\ell\nmid ab(a+b)G(a,b)$. If $\pi=x$ and $x^i\parallel D$, take $a=\ell^2$ and $b$ with $\ell\nmid b\,G(0,b)\,(D/x^i)(0,b)$; the valuation is $1-2i<0$. ∎ This extends the record's non-polynomiality condition from ring, $\psi$ and $\delta$ operations to every rational expression with exact division. The $p$-derivation $\delta_p(n)=(n-n^p)/p$ is itself a polynomial.
- **What replaces separability.** Two answers, at two levels. In the normal form nothing is needed: a nonzero integer has $\lvert n\rvert\ge1$, so non-vanishing is free, and any two of the three properties are cheap ($n_P=1$ is truncated and nonzero; $r_P=1/c$ is nonzero and small but not truncated; $0$ is truncated and small). What separability does in $k[t]$ is exclude Frobenius twists, on which the inequality is false. The record's [transfer test](../wave-01/front2_fable.md#L94-L97) therefore demands an input that fails for twists, and on the Frey–Hecke carrier it names one: [boundedness of rational isogeny classes](../wave-01/front2_fable.md#L222). A Wave 17 mechanism must name its own.
- **Why the archimedean bound is the crux.** (i) By the normal form it is the only clause with content. (ii) In $k[t]$ it is integrality of a sheaf map at the place $\infty$ of a complete curve, automatic because $d/dt$ lowers degree. Over $\mathbb Z$ that place is not a point of any scheme. (iii) By Lemma R, $\varphi_P$ cannot be algebraic in $P$, and the $\delta$-ring lift to the Breuil–Kisin prism is closed as well ([Astra](astra_w16_audit_5geom_breuil_kisin.md#L56-L65)). (iv) The Forms profile is truncation-blind (§B4). (v) On the Frey–Hecke carrier the record locates the growth in [the 2-part of $m_f$](../wave-01/front2_fable.md#L224), where the residual representation is reducible.

### A3. Top P0 attacks, each with a kill criterion

1. **Z5-twin: exact Mason–Stothers with Swan excess, base derivation forbidden.** The record's transfer test covers Frobenius twists; this is its separable, wildly ramified refinement. In characteristic $p$ the sharp statement is an equality. With $\lambda=a/c$ of degree $n$, $S=\lambda^{-1}\{0,1,\infty\}$, different exponents $d_x$ and $R_{\rm out}$ the ramification outside $S$,
$$n=\#S-2-\sum_{x\in S}\mathrm{sw}_x-\deg R_{\rm out},\qquad \mathrm{sw}_x=d_x-(e_x-1)\ \ge\ [\,p\mid e_x\,].$$
   Points with $p\mid e_x$ therefore drop out of the radical (COMPUTED: over $\mathbb F_3$, $a=t^3(t-1)$ and $b=1$ give $n_P=t$). Derive this from the different of $k(t)/k(\lambda)$ alone and name the first step with no meaning over $\mathbb Z$. *Kill:* if every derivative-free proof needs the base curve $\mathbb P^1_\lambda$, then Z5 is a Hurwitz formula for $\operatorname{Spec}\mathbb Z\to\mathbb P^1$ and nothing weaker.
2. **Z5-D: re-anchor the gate on Axiom D.** By the record's Theorem 5.1, a Z5 theorem on triples with $16\mid abc$ proves $m_f\le C_\varepsilon N^{2+\varepsilon}$ for their Frey newforms. Make three filters the gate's admission test: the closure corollary (which upper bound is independent?), Lemma R (is $\varphi_P$ algebraic in $P$?) and the transfer test (which input fails for Frobenius twists?). Put the direct work where the record left it, on the dyadic Frey family $A=2^k$ with remaining estimate $(k-2)\,\mathcal U_2\ll_\varepsilon N_k^{2+\varepsilon}$ ([wiki](../../wiki/pages/03-diophantine-engine.md#L107)). *Kill:* a proposal that passes no filter is a renaming, and one whose bound does not bound $m_f$ on Frey triples contradicts Theorem 5.1.
3. **Z2-lattice: prove the pair lattice, add the growth clause, and measure $(\mu,V)$.** Items (i)–(v) of §B2 restructure the analytic gate. The numerical arm is holdout H3. *Kill:* a mean outside $\tfrac{4}{\sqrt5}\mathbb Z$ contradicts GRH for $L(s,\xi_1)L(s,\xi_2)$.

### A4. Three unseen holdouts

None is in [`calibration/ATLAS.md`](../../calibration/ATLAS.md#L9-L27), and a search of the repository finds neither the curves nor the statistics.
- **H1 (Z1): the two dyadic type-III cells with odd Swan conductor other than (III, 6).** Predict $\alpha(E,2)$ exactly for $y^2=x^3+x+3$, with data (III, 4, 3, 1), and for $y^2=x^3+2x+4$, with data (III, 8, 7, 5) (Tate data COMPUTED with the record's own routine). In both, $\Phi=\mathrm{SL}_2(\mathbb F_3)$, since $3\nmid v(\Delta)$ and $\mathrm{Sw}$ is odd. The rival laws disagree. Stable $+\,\mathrm{Sw}/12$ gives $5/12$ and $13/12$. "$+1/8$ on type III with odd $\mathrm{Sw}$" gives $13/24$ and $29/24$. "Defect $\mathrm{Sw}/8$ there" gives $11/24$ and $31/24$. Ground truth is a chart certificate in the style of W16-6P1. I do not know the answers.
- **H2 (Z5): sealed-draw wild triples over $\mathbb F_p[t]$.** After the theory is sealed, the evaluator draws $g$ with $\deg g\le4$ and sets $(a,b,c)=(t^pg,\,1,\,t^pg+1)$ for $p\in\{3,5,7\}$. The theory must output the divisor of its $\varphi_P$; ground truth is $\operatorname{div}(n_P)$. A mechanism that only restates the radical bound returns no divisor, or misses the excess at $t=0$.
- **H3 (Z2): quantised mean and variance of the oriented sum, beyond the record's range.** With $S_X=\sum_{p\le X}\varepsilon_p\log p$, predict the logarithmic mean $\mu$ and variance $V$ of $S_X/\sqrt X$ on $2\cdot10^4<X\le10^7$. Under GRH for $L(s,\xi_1)L(s,\xi_2)$, $\mu=-\tfrac{2}{\sqrt5}\operatorname{ord}_{s=1/2}Q$, which lies in $\tfrac{4}{\sqrt5}\mathbb Z$ because both root numbers are $+1$ (PROVED; prime squares contribute only $-S_{\sqrt X}$). $V=\tfrac15\sum_{\gamma\ne0}\lvert m_1(\gamma)-m_2(\gamma)\rvert^2/\lvert\rho\rvert^2$ measures how often zeros of $L(s,\xi_1)$ and $L(s,\xi_2)$ coincide, which is the content of the size wall.

### A5. Portfolio

Proposed: 40 % Z5 / 20 % Z1–Z3 / 20 % Z2 / 10 % anti-overanchoring / 10 % formalisation. Recommended (REC):

| Share | Lane | Change |
|---|---|---|
| 30 % | Z5 | Down from 40. By the closure corollary, constructing new carriers $(A_S,\varphi_P)$ has no expected information. Spend 12 on the twin (A3.1) and 18 on the Axiom D slot (A3.2). The record's [2-adic canonical-lift test](opus_w16_five_foundational_geometries_of_z.md#L419-L425) needs no share: Astra closed it negatively at `5dfa7e0`. |
| 20 % | Z1–Z3 | Keep. Put half on finishing the dyadic Tate-cell table, starting with H1: it is the one place where a theory must now predict a number. |
| 20 % | Z2 | Keep, restructured as holomorphy / size / control (§B2), with H3 and functional-equation rigidity. |
| 10 % | Anti-overanchoring | Keep, and add sealed draws. |
| 10 % | Formalisation | Keep, retargeted to Lean statements of the normal forms (the rank-one carrier form, the pair criterion) against archive types. |
| 10 % | Archive-constant forensics | New. The Ackermann, tower and factorial ladders are the only archive-specific evidence about the proof architecture, and the proposal names no share for them. The lane generates hypotheses, not countable results. |

## Part B. Adjudication of four List-B items

### B1. `4f3dced` A5: exact wild inertia of $y^2=x^3-2x$ ([question](opus_audit_w16_6p1_dyadic_e4.md#L306-L310))

Let $K=\mathbb Q_2^{\rm nr}$, so that $\sqrt{-3}\in K$, and let $w=3^{1/4}$.
1. **$\Phi=Q_8$, of order 8 (PROVED).** The roots of $3x^4-12x^2-4$ are $\pm(1+w^2)/w$ and $\pm i(w^2-1)/w$ with $i=\sqrt{-3}/w^2$ (COMPUTED), so $K(x(E[3]))=K(w)$. Since $(Y+1)^4-3$ is Eisenstein at 2, $[K(w):K]=4$. The image of $\Phi$ in $\mathrm{PSL}_2(\mathbb F_3)\simeq A_4$ therefore has order 4 and is $V_4$. The only subgroup of $\mathrm{SL}_2(\mathbb F_3)$ that lies over $V_4$ and surjects onto it is $Q_8$.
2. **Breaks (PROVED).** $\mathrm{Gal}(K(w)/K)\simeq V_4$ has quadratic subfields $K(i)$, $K(\sqrt{2\sqrt{-3}})$ and $K(\sqrt{-2\sqrt{-3}})$, with breaks $1,2,2$ (check: $v_2\operatorname{disc}(X^4-3)=8=0+2+3+3$). On a 3-torsion point $y^2=4(1+w^2)/w^3$. With $Y=w-1$, $w(1+w^2)=Y^2u$ and $u\equiv1+Y$, so the top quadratic step has break $2\cdot4-1=7$. Hence
$$G_0=G_1=Q_8\ \supsetneq\ G_2=G_3=C_4\ \supsetneq\ G_4=\dots=G_7=C_2\ \supsetneq\ G_8=1,$$
   with lower breaks $(1,3,7)$ and upper breaks $(1,2,3)$. This gives $\mathrm{Sw}=2\cdot3=6$ and $f=8$ without Ogg's formula.
3. **Verdict: the $Q_8$ explanation is REFUTED.** $x^3-2x$ obeys stable $+\,\mathrm{Sw}/12$ with $\Phi=Q_8$. So does $x^3+x$: its $x$-division field is $K(12^{1/4})=K(i,\sqrt{\sqrt{-3}})$, the same field as for $x^3-x$, so $\Phi=Q_8$ with the same chain $Q_8\supset C_2\supset1$ (PROVED). Neither the group nor the shape of the chain separates the cells:

| Cell | $\Phi$ | Chain | Upper breaks | $\alpha$ | stable $+\,\mathrm{Sw}/12$ |
|---|---|---|---|---|---|
| (III, 6), e.g. $x^3-x$ | $Q_8$ | $Q_8\supset C_2$ | $(1,\tfrac32)$ | $7/8$ | $3/4$ ✗ |
| (II, 6), $x^3+x$ | $Q_8$ | $Q_8\supset C_2$ | $(1,2)$ | $5/6$ | $5/6$ ✓ |
| (III, 9), $x^3-2x$ | $Q_8$ | $Q_8\supset C_4\supset C_2$ | $(1,2,3)$ | $5/4$ | $5/4$ ✓ |

   What remains is finer: of these three cells, (III, 6) is the only one whose central break is not an integer. The mechanism stays OPEN, and H1 tests it. Astra found that the base prism and the good-fibre Newton slopes do not predict the weights either (`5dfa7e0`). The phrase "`+1/8` excess on `Q_8` stratum" in [`SI-01`](../../calibration/ATLAS.md#L13), which `STATUS.md` and four wiki pages repeat, should read "(III, 6) stratum".

### B2. `9a206ef` B-1 and B-5: T-3, T-2/T-4 and Sol's $\lvert\operatorname{ord}Q\rvert\le\operatorname{ord}P$

Write $P=L(s,\theta,F_6)=L(\chi_3)L(\chi_{3'})$ and $Q=L(\xi_1)/L(\xi_2)=L(\chi_3)/L(\chi_{3'})$, so that $L(\chi_3)^2=PQ$ and $L(\chi_{3'})^2=P/Q$ (inductions COMPUTED).
- **(i) [T-3](opus_audit_w16_6p2_and_carbon_crosscheck.md#L126-L128) has no loophole (PROVED).** It is inductivity of Artin $L$-functions, valid at every prime. One wording fix: a zero-free strip for $L(\xi_1)L(\xi_2)$ is *sufficient*. The exact condition for $S_X\ll X^{\theta+\varepsilon}$ is $\operatorname{ord}Q=0$ on $\Re s>\theta$, which allows common zeros.
- **(ii) Sol's equivalence is exact (PROVED).** $L(\chi_3)$ and $L(\chi_{3'})$ are both holomorphic at $s_0$ if and only if $\operatorname{ord}P\pm\operatorname{ord}Q\ge0$ there. It is a criterion for the *pair*. It is not abelian in content: it is Artin's conjecture for the even icosahedral $\chi_3$ and $\chi_{3'}$.
- **(iii) Two implications between the walls (PROVED).** Pair holomorphy and a zero-free strip for the single function $P$ give $\operatorname{ord}Q=0$ on that strip. Conversely, $\operatorname{ord}Q=0$ on $\Re s>\tfrac12$ gives holomorphy of both off the critical line, by the functional equation.
- **(iv) One hypothesis gives the holomorphy of 3A and 3B together (LIT; characters COMPUTED).** Let $\tilde\rho,\tilde\rho'$ be the two-dimensional lifts. Then $\chi_3=\operatorname{Ad}\tilde\rho$, $\chi_{3'}=\operatorname{Ad}\tilde\rho'$ and $\chi_4\otimes\omega=\tilde\rho\otimes\tilde\rho'$ for a character $\omega$. If both lifts are automorphic (Maass forms of eigenvalue $1/4$), Gelbart–Jacquet and Rankin–Selberg make $L(\chi_3)$, $L(\chi_{3'})$ and $L(\chi_4)=\zeta_{K_h}/\zeta$ entire, hence `DedekindConjecture` for all 3,481 pairs by the record's join–meet reduction. By Booker's theorem, automorphy of a lift is equivalent to Artin's conjecture for it. So split Wall 3 by type of statement: **holomorphy** (one $\mathrm{GL}_2$ hypothesis), **size** (zero location, abelian) and **control** (`11a1`, where holomorphy is a theorem).
- **(v) T-2 and [T-4](carbon_w16_attack2_t3_gl1_and_class2_dyadic.md#L96-L111) are correct, but T-4's moral is too weak (PROVED under T-4's own hypothesis; unaudited).** I rechecked the residue $-m$ (COMPUTED), the tracking lemma and the Chebotarev exponent. Two additions:
  - T-4's models fail the pair criterion: the conjugate product $L_{-\sigma}$ has *poles* of order $m$ at $\beta\pm i\gamma$.
  - **T-4⁺.** Track $F(W)=\kappa W^\beta\cos(\log^2W)$ instead. The main term is a constant multiple of $s(5/2)^{-s}G(s-\beta)$, up to an entire function, where $G(z)=\int_0^\infty e^{-zu}\cos(u^2)\,du$ is *entire* (closed form through $\operatorname{erfc}$, COMPUTED). Under GRH for $\zeta_{L_h}$, both $L_\sigma$ and $L_{-\sigma}$ are then holomorphic and **zero-free** on $\Re s>\tfrac12$, the pair criterion holds trivially, and still $B_X=\lvert S_X\rvert^2-D_X=\Omega(X^{2\beta})$ for any $\beta\in(\tfrac12,1)$. The tracking bound holds on the 919 five-cycle primes below 20,000 (COMPUTED).
  - **Moral.** Neither holomorphy, nor the pair criterion, nor zero-freeness yields Gate 3 without a finite-order (vertical growth) clause. The invariant statement is convergence: up to $\varepsilon$, Gate 3 with saving $\delta<\tfrac12$ holds if and only if $\sum\sigma_p\log p\,p^{-s}$ converges on $\Re s>1-\delta$. For the true signs, finite order is automatic from Hecke's functional equations, which is why (i) is exact there.

### B3. `9a206ef` B-8: the class-$\mathcal C$ Gate-5 theorem ([audit row](opus_audit_w16_6p2_and_carbon_crosscheck.md#L88))

**Verdict: essentially tautological; QUALIFY upheld.** The theorem says that a function factoring through $\iota$-invariant primitives is $\iota$-invariant, while $\varepsilon_p$ is anti-invariant. The class is *defined* by excluding the oriented data, so the statement is "functions on $X/\iota$ do not separate $\iota$-orbits". Its theorem-level content is two membership lemmas. The Galois-character lemma, $m_{\chi_3}(W)=m_{\chi_{3'}}(W)$ for rational modules, is genuine and independently characterised, though standard. The $J_\pm$ witness is an example. The theorem meets the letter of [Gate 5(ii)](w16_foundational_attack_plan.md#L38) and not its purpose. Credit the rational-module lemma as a narrow impossibility result, and the scaling obstruction (T-2, T-4, T-4⁺) for the size half. Do not credit orientation erasure itself.

### B4. `0e1c084` B2 and B6: `DivisorFormsAt 0 3` $\Leftrightarrow$ abc, and conductor blindness

- **$M_p(m)=0$ at every finite $p$: correct in the primitive integral frame.** It follows from $M_p=m\log\operatorname{diam}_p$ and coprimality (accepted from the record, not re-derived). Lean module #92 (`59442df`) kernel-checks attainment of a unit at every prime; the matching upper bound is still a paper step ([its List A](astra_w16_m92_seminorm_si10_elliptic_weil_lean.md#L153)). The value is gauge-dependent: other frames move valuation-linear terms between places, with total zero.
- **The equivalence holds in scope.** It is the `SI-10` restriction over $\mathbb Q$, with exponent slack ($\varepsilon'>\varepsilon$), and it uses the supremum over $m$. A single degree does not suffice: at $m=3$ the height is $\log\lvert abc\rvert-\tfrac32\log B_3$.
- **Blindness: Sol's critique is right and Astra's correction stands (third-family confirmation).** Placewise additivity does not imply blindness, since $\mathrm{primeSum}(S)$ is itself placewise. I re-derived the exact cubic. The Möbius map with $(0,1,\infty)\mapsto(0,a,c)$ pulls $dz^3/(z(z-a)(z-c))^2$ back to $(abc)^{-1}dw^3/(w(w-1))^2$ (COMPUTED), and $B_3=\pi\,(\Gamma(\tfrac13)/\Gamma(\tfrac23))^3$ is the complex beta integral. So the profile determines $\lvert abc\rvert$ ([Astra](astra_w16_audit_6p4_duality_and_z5.md#L251-L255)), and unrestricted blindness is false.
- **The invariant form.** The profile knows $\log\lvert abc\rvert$ (at $m=3$) and $\log H$ up to $\tfrac12\log\log$ (as $m\to\infty$). No bounded-oscillation functional of it knows $\log\operatorname{rad}(abc)$. So Z5 is exactly a bound on arithmetic ramification, $\log(\lvert abc\rvert/\operatorname{rad}(abc))\le\log\lvert abc\rvert-(1-\eta)\log H+C_\eta$, the analogue of $\deg R\le2n-2$. "Global and nonlinear" in [B6](opus_w16_hasunitmass_polarforms_disc_duality.md#L333) should read "truncation-blind, and not provable place by place".

## C. Spot-checks and novelty

**Spot-checks.** Four inline runs of `uv run --offline --with sympy python3 -B -`, each under 0.5 s, with no file written. They cover the three $\psi_3$ root identities, the Eisenstein shift, the discriminant and the $y^2$ identity; the inductions, $2\otimes2'=\chi_4$ and $2\otimes2=1+\chi_3$; the T-4 residue; the Möbius pullback constant; the Tate data of the two H1 curves and of four recorded cells; $n_P$ on three wild triples; the $\operatorname{erfc}$ closed form against quadrature (difference $4\cdot10^{-22}$); and greedy tracking on the five-cycle primes (919 primes and $W_{\max}=8043.72$, both matching the record). Two checks failed on the first run through errors in my own check code, a type comparison and a $5A/5B$ label swap. Both pass after correction, and no claim changed.

**Novelty against the record at freeze.** Already in the record: the budget identity, the Frey–Hecke carrier and Axiom D (Fable, Wave 1; wiki B20–B22), of which my normal form is the rank-one case; the Buium Wronskian and its archimedean failure, non-polynomiality for ring, $\psi$ and $\delta$ operations, and S-blindness ([five geometries](opus_w16_five_foundational_geometries_of_z.md#L15)); the exact cubic and the fall of unrestricted blindness (Astra); the glued local Wronskian integer $n/\operatorname{rad}(n)$ and the failure of the Breuil–Kisin lift ([Astra](astra_w16_audit_5geom_breuil_kisin.md#L20-L23)). My first search missed B20–B22; the re-check before publication found them, and §A2 was rewritten around them. First stated here, as far as a search of `attacks/wave-16`, `wiki/pages`, `calibration/` and `history/` shows: $\Phi(x^3-2x)=Q_8$ with breaks $(1,3,7)$, and $\Phi(x^3+x)=Q_8$; Lemma R; T-4⁺ and the pair-criterion failure of T-4's models; items (iii)–(iv) as a lattice; the quantised mean; H1–H3.

## List A: technical uncertainties

1. **Lemma R, first case.** The Lang–Weil step needs $\pi\bmod\ell$ to keep an absolutely irreducible component over $\mathbb F_\ell$, and $\pi\nmid G$ modulo $\ell$, for infinitely many $\ell$. This is standard but written from memory.
2. **T-4⁺.** The contour rotation behind the entire continuation of $G$, and the Chebotarev error $O(x^{1/2}\log^2x)$ under GRH, deserve one independent reading.
3. **§B2(iv).** Gelbart–Jacquet, Jacquet's Rankin–Selberg theory and Booker's theorem are quoted from memory. The twist $\omega$ and the agreement of local factors at 41959 were argued, not computed.
4. **§A2, Wave 1 anchor.** I read §2, §3 and §5 of the Wave 1 report and three wiki paragraphs, not the Wave 4 audit behind the dyadic Frey estimate. Sol's clauses were compared with the carrier definition by reading, not by a formal dictionary.
5. **§B1, table.** The breaks $(1,\tfrac32)$ and $(1,2)$ for $x^3\mp x$ use the record's Swan conductors 3 and 4. Only the group and the $V_4$ quotient were derived here.
6. **H3.** The formula for $V$ assumes GRH and treats multiplicities by Parseval. Convergence on $X\le10^7$ will be slow.
7. **§B4.** $M_p=m\log\operatorname{diam}_p$ and the two-sided bounds on $J_m$ were not re-derived.

## List B: high-impact load-bearing claims, for a second family

1. **$\Phi(x^3-2x)=Q_8$ with lower breaks $(1,3,7)$, and $\Phi(x^3+x)=Q_8$.** This refutes the $Q_8$ explanation and corrects the atlas wording in `SI-01`.
2. **Z5 is the Wave 1 carrier problem.** Sol's $(A_S,\varphi_P)$ is a rank-one carrier, so by the record's closure corollary and Theorem 5.1 it is equivalent to abc, and to Axiom D on Frey triples. The Diophantine gate must start from B20–B22.
3. **Lemma R.** No rational expression in $(a,b)$ can serve as $\varphi_P$.
4. **T-4⁺.** Zero-free half-plane holomorphy of both conjugate products gives no power saving without finite order, so the 3A gate needs a growth clause.
5. **The pair lattice, §B2 (iii)–(iv).** The holomorphy halves of 3A and 3B follow from one $\mathrm{GL}_2$ hypothesis, and only the size half is abelian.
6. **Quantised mean (H3).** $\mu\in\tfrac{4}{\sqrt5}\mathbb Z$ under GRH for $L(s,\xi_1)L(s,\xi_2)$.
