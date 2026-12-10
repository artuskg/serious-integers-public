# Wave 11 Core Engine Hybrid · Cross-Family Audit and Adjudication of `W11-03` (BUILD) against `W11-04` (BREAK)

**Agent:** Fable 5.2 (max), independent cross-family pure-mathematics and computational auditor (`fable-w11-audit-03-04`)
**Pinned baseline:** `c5e8720741a91cfa4da097db696bc24f65e31cef`
**Filter rule:** every claim is judged only on mathematical validity, fidelity to the unmodified archive predicates, and independent exact recomputation. Neither response's script, log or packet was collected, so nothing below relies on them.
**Independence:** the concurrent Fable analysis of the same hybrid (`fable_w11_core_hybrid*` and its check script) was not read.

**Inputs audited (read-only):**

| Input | File | Size | SHA-256 |
|---|---|---:|---|
| `W11-03` response (BUILD) | *prompt_w11_03_response.md* *(private archive)* | `25,754` B, `759` lines | `44a1373f50ad9f3058473ea3ac70252ac530844e5d6e1659ba070b887f3f07f7` |
| `W11-04` response (BREAK) | *prompt_w11_04_response.md* *(private archive)* | `30,035` B, `785` lines | `68b08f0b1938d70ba76e5616550419daaae105dc8b4ce8c071bedab846153969` |
| `W11-03` prompt | [prompt_w11_03_6pro_core_hybrid_build.md](web_ui_prompts/prompt_w11_03_6pro_core_hybrid_build.md) | `11,699` B | `6fa59cd8e59b8d6191bf341a148010e5923880e22c1da94ff08abec3b263a3c1` |
| `W11-04` prompt | [prompt_w11_04_6pro_core_hybrid_break.md](web_ui_prompts/prompt_w11_04_6pro_core_hybrid_break.md) | `11,052` B | `8eae04dd5adcbaaf4838d1bf0d4baa79d7ee88afed6ef0d0d4742c08da05535e` |
| Archive predicates | [SharpMordellConjecture.lean](../../statements_only/statements_only/SharpMordellConjecture.lean#L44-L105) | `38,340` B | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` |
| Source TAR, 41 Lean members | `statements_only.tar` | | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |

**Verifier:** [fable_audit_w11_03_04_check.py](../checks/fable_audit_w11_03_04_check.py), SHA-256 `f1f3f6c79474482c53a91668a0e4a18d7d28b9fa2ba2adcd9e79f95c564408cc` (`113,077` B, `2,480` lines, `299` `require` checks, no `assert`). It exits `0` in **`2.08 s`** for all three stages. Details are in [section 8](#8-reproduction-record).

---

## Executive verdict

1. **Neither response contains a mathematical error that this audit could find.** Every checked claim of both was reproduced independently, digit for digit where numbers are given. The two responses do not contradict each other anywhere.
2. **BUILD wins every constructive comparison.** It decides the open test T1: there is a literal `IsDisc 1` chart on $E_0: y^2=x^3-2x$ with $|\mu|^4=251/100>5/2$, with all coefficients controlled. It assembles this into a global witness `HeightLe(1, A_0, -¼ log(251/100) - ¾ log 2)`, which is $\approx -0.7499310737$.
3. **BREAK wins the claim on trial.** Strict rank loss, with arbitrarily strong congruences and an independent size bound, produces only the known relation $Z=X-2$ on the $[1+i]$ graph, in every degree. The height-two gain on `11a1` is a convergent sum. The proposed character kernel is not positive. BUILD concedes the same point in its own product obstruction: its mechanism yields no new relation.
4. **No unexpected relation, point bound or zero-free statement was produced by either side.** The chain "congruences → rank loss → unexpected relation → finiteness" is broken at its second arrow.
5. **What survives is the disc height itself**: the place-by-place `IsDisc` chart optimisation assembled by `HeightLe`. Rank loss survives only as a detector of expected endomorphism relations, and the oriented Frobenius sign only as a local unit.
6. **This audit adds one result of its own.** On `11a1` both responses scale the parameter $t=-x/y$, a chart class that is capped below $39/100$ (BUILD reaches $37/100$, BREAK $1/4$). The scaling chart in the uniformising coordinate gives a literal disc at $\mu=729/1000$, and its class optimum is exactly $(378/2501)^{1/6}\approx0.729843$. Hence `HeightLe(1, A_E, log(1000/729))` holds over $\mathbb Q$, which is $\approx0.316082$ against BUILD's $0.994252$.

| | `VERIFIED` | `QUALIFIED` | `REFUTED` | Left `OPEN` by the response |
|---|---:|---:|---:|---|
| `W11-03` (BUILD), 16 claims | 12 | 4 | 0 | T1 value to four digits; T2 (abstains) |
| `W11-04` (BREAK), 16 claims | 13 | 3 | 0 | every construction outside the excluded classes |

`QUALIFIED` here never means a detected error. It marks a dependence on a supplied or published result, on a pinned external source that is not in this repository, or on artifacts that were not collected.

---

## 0. Custody

- At the start of the audit `HEAD` was the pinned commit. Other agents committed during the audit. When this report was finalised `HEAD` was `959310398a2db54d88ea8087bd63d89df5a0b01e`, of which the pin is an ancestor. Both prompts and the archive file are byte-identical at the pin, at that `HEAD` and in the working tree.
- The two responses are untracked working-tree files. They are fixed by the digests above, which the verifier re-checks on every run.
- The TAR digest matches, and its 41 Lean members are byte-identical to `statements_only/statements_only/`.
- This audit created three files and modified none: the verifier, this report and one wiki inbox entry. No commit, push or shell deletion was run.

The archive clauses that every verdict below is measured against are these.

```lean
def IsDisc (g : ℕ) {A : Subalgebra F F⸨X⸩} (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop := μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ f ∈ Submodule.span E (Set.range ι),
    f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧ ∀ n, v (f.coeff n) ≤ 1
```

Three consequences are used throughout. The chart and $\mu$ have coefficients in the number field $E$ itself, not in a completion. For $g=1$ the monic witnesses have pole orders $2,3,4$, and each may be corrected by lower witnesses and a constant. `HeightLe` sums $-\log$ of the radii over all places with the stated multiplicities, so one chart with rational witness coefficients serves every conjugate infinite place.

---

## 1. What the prompts supplied

Credit is given only for what goes beyond the prompts. Both prompts supplied the following.

| Topic | Supplied to the models |
|---|---|
| $E_0$ at infinity | lower certificate $\lvert\mu\rvert^4=1199/500$ with a real asymmetric chart; ceilings $5/2$ (order-four equivariant), $8/3$ (even), $529/96$ (all charts) |
| `11a1` | $3/16\le\sup\lvert\mu\rvert \le(529/496)^{1/4}$, the contraction on $\lvert V-1\rvert \le1/4$, finite radii one |
| Local controls | $e_{11}(3)=0$ against the floor value $1$; supersingular primes $2,19,29,199,569,809$ and partial sum $0.7797769981$; traces $(0,-2)$ at $7$ |
| CM calibration | the cleared matrix, kernel $(2,-1,1)$, $294<1105$, Smith form $(1,1)$, $4523$ |
| Forms | $k_m=\lceil5m/4\rceil$ on $E_0$, the sharp sum $-\tfrac m2\log\mathcal A-k_m\log2$, the three candidate slopes $3/4,\ 7/8,\ 1$ for $y^2=x^3-x$ |
| Quintic | signs $(-,+,-)$ at $5,7,11$, residues $16,15,28$, census through $5000$, the value $-1200$ |
| `IndexLe` | carriers at $7$, the two cost gates, the oscillation implication to be proved |

The open tests are stated in [the Wave 10 record](../wave-10/fable_meet_the_integers_core_definition.md#L312-L318), and the supplied radius ladder is [its benchmark table](../wave-10/fable_meet_the_integers_core_definition.md#L184-L194). **T1** asks for $\sup|\mu|$ on $E_0$ at a complex place to four digits and whether it exceeds $(5/2)^{1/4}$. **T2** asks for the dyadic dual slope on $y^2=x^3-x$. **T3** asks for the two-sided height statements.

---

## 2. `W11-03` (BUILD), claim by claim

| ID | Claim (response lines) | Verdict | Independent evidence |
|---|---|---|---|
| B1 | Chart $z=\mu s/u(s)$, $\mu^4=251/100$, $u$ of degree 10 with coefficients over $10^8$; three monic witnesses; exact maxima through numerator degree 255 (*L36-L111* *(private archive)*) | `VERIFIED` | Own recurrence engine reproduces all three maxima as exact fractions, at degrees $4,4,9$: $0.99991204\ldots$, $0.99996158\ldots$, $0.99999889\ldots$. Coefficients in degrees 200 to 255 are below $8.7\cdot10^{-5}$. |
| B2 | All remaining coefficients by Cauchy on $\lvert s\rvert =21/20$ with $M=524465/2<(21/20)^{256}$ (*L113-L192* *(private archive)*) | `VERIFIED` | Every stated constant holds: $0.5624<\lvert u\rvert <1.5483$ on the circle, centre separators $\ge0.20266$, perturbation $\le6.2\cdot10^{-4}$, $\lvert z\rvert \le2.34994$, far sums exactly $7507760400/656333161$ and $462151683000/12633057289$, $\lvert X\rvert \le487.36$, $\lvert Y\rvert \le5059.18$. A different method (below) gives the far smaller bound $716.58$. |
| B3 | Nonreal twin $u_c(s)=u(is)$ with constants $ib,\ ic,\ -d$ (*L194-L199* *(private archive)*) | `VERIFIED` | $X_c(s)=X(is)$ and $Y_c(s)=Y(is)$ coefficientwise through degree 60, in exact Gaussian arithmetic. |
| B4 | One field $K=\mathbb Q(\mu,2^{1/4},r,\beta)$; dyadic model $Y^2+a_1XY+a_3Y=X^3$ through a 3-torsion point, with $\Delta=1$, $c_4=12$, $c_6=0$, $v(a_1)=\tfrac12$, $v(a_3)=0$; hence `HeightLe(1, A_0, -¼ log(251/100) - ¾ log 2)` (*L201-L272* *(private archive)*) | `VERIFIED` | Change of variables, $\alpha^2=3r$, the three invariants and all valuations recomputed modulo $3r^4-12r^2-4$. Cross-check: $a_1^4$ and $a_3^4$ are roots of $A^2-72A-432$ and $27B^2-18B-1$. The witnesses are rational, so the same certificate holds at every infinite place, and the sum is an equality at $h=-0.7499310737$. |
| B5 | $[K:\mathbb Q]\le128$ and $\lvert D_K\rvert \le2^{1664}3^{496}5^{192}251^{96}$ (*L250-L262* *(private archive)*) | `VERIFIED` | The product of the three quartic discriminants to the power 32 and the relative norm $12^4\cdot108\cdot432^2$ to the power 16 equals the stated integer. The predicate does not need this bound. |
| B6 | `11a1`: literal disc at $\mu=37/100$ and `HeightLe(1, A_E, log(100/37))` (*L500-L533* *(private archive)*) | `VERIFIED` | Discriminant of the cubic for $W=1/V$ is $-t^6D(t)$; an exact Schur–Cohn recursion clears $\lvert t\rvert \le3717/10000$ and fails at $3718/10000$, where $D$ has two zeros; maxima $1874161/10^7$ and $39357381/10^8$; $R^{331}<M<R^{332}$. Superseded by [section 6](#6-independent-findings-of-this-audit). |
| B7 | Product obstruction for $B=E_0\times E$: mixed minor at $7$ of valuation one with unit target entry; the diagonal Laurent algebra violates `IsPointedCurve`; its kernel is the two Weierstrass equations (*L273-L345* *(private archive)*) | `VERIFIED` | $12096=7\cdot1728$, $54752\equiv5\pmod 7$, product $662280192$; $x_E-x_0-\tfrac13=\tfrac53z^2+O(z^4)$ has positive order; window determinant $-5/3$, cleared $-75$. The density argument is correct because the curves are not isogenous: supersingular against ordinary at $7$. |
| B8 | Local controls: $e_{11}(3)=0$, supersingular list and enclosure (*L356-L433* *(private archive)*) | `VERIFIED` | $[z^{11}]T_0^j=88/25,\ 28/5,\ 1$ at $j=3,7,11$; six primes by point counts; rigorous enclosure $(779776998099,\ 779776998100)/10^{12}$. Supplied values, correctly recomputed. |
| B9 | CM calibration at the actual rank (*L434-L499* *(private archive)*) | `VERIFIED` | Local additions modulo $5,13,17$ with $i=2,5,4$ rebuild the matrix; cofactors $(17,-65,3)$; $294<1105$; $27138=6\cdot4523$; off-graph determinant $-147$. BUILD states correctly that this relation is the expected one. |
| B10 | T3 constants and directions (*L560-L582* *(private archive)*) | `VERIFIED` | $-0.9465204455<-0.7499310737<-0.6850798654$. |
| B11 | `FormsLe(1, A_0, -½ log 𝒜 - 2 log 2)` (*L541-L558* *(private archive)*) | `QUALIFIED` | The constant is right ($\mathcal A=\lambda^2$, value $-2.1769669016$). The statement inherits the supplied sharp all-valuation result, as BUILD says. Not re-proved here. |
| B12 | Wronskian chain rule and BMY envelope (*L584-L614* *(private archive)*) | `VERIFIED` | $W_t=12$, $W_s=8748s^{12}=(3s^2)^6\cdot12$; minimum $4/3$ at $e=3/2$, integral minimum $11/8$ at $e=2$. No credit is claimed from it. |
| B13 | Quintic of discriminant $41959^2$: Hensel lifts at $5,7,11$, signs $\varepsilon=(24,1,120)$, glue $90749\bmod148225$ (*L616-L667* *(private archive)*) | `VERIFIED` | All three lifts recomputed in $(\mathbb Z/p^2)[T]/F$ with their composition iterates; $-57476=-2^2\cdot14369$. |
| B14 | Literal `IndexLe` carriers $(7,7,1)$, $(7,7,1)$, $(49,7,7)$ (*L668-L689* *(private archive)*) | `QUALIFIED` | The index arithmetic is exact. The quantifier structure is quoted from a pinned external source that is not in this repository; it agrees with [the local Wave 8 record](../wave-08/november_grh_sqrt_barrier_and_compact_fable.md#L531-L539). |
| B15 | Oscillation forces linear cost on an unbounded sequence (*L690-L718* *(private archive)*) | `QUALIFIED` | The implication is correct: with $a=\kappa/2K$ and $m=\lceil\sqrt x/a\rceil$, $c(m)\ge a\sqrt x\ge a^2(m-1)$. The oscillation input is an external analytic fact, and BUILD notes that no family attaining the cost is constructed. |
| B16 | Script, output and report (*L720-L758* *(private archive)*) | `QUALIFIED` | Not collected. All fourteen quoted data lines are reproduced by this audit. |

**How B2 was re-certified.** BUILD cites Bernstein positivity and exact Schur recursions from its script. This audit uses instead $6000$ exact rational points on $|s|=21/20$ with Lipschitz constants, which give certified winding numbers $0$ for $u$ and for the four separators $\mu s-i^j\lambda u(s)$, so $z$ meets no nonzero period in the closed disc. The four nearest periods contribute $u^2/D_j^2$ exactly because their inverse squares sum to zero, and the remaining periods are paired, which gives $|\wp_{\rm far}|\le\rho^2\frac{3-\kappa}{(1-\kappa)^2}S_4$. The period is enclosed from the lattice sum itself, $\lambda^4=\tfrac{15}{2}\sum'(m+ni)^{-4}$, with an explicit tail, and agrees with the AGM value $2.204878797993165\ldots$. The resulting pointwise bounds for the three witness numerators are $25.30$, $101.22$ and $716.58$, against the threshold $(21/20)^{256}\approx265742$. An exact Schur–Cohn recursion on BUILD's four polynomials agrees.

**Left open by BUILD.** The four-digit value in T1 is not claimed. T2 is explicitly not decided. No extra kernel, point bound or positivity statement is claimed.

---

## 3. `W11-04` (BREAK), claim by claim

| ID | Claim (response lines) | Verdict | Independent evidence |
|---|---|---|---|
| K1 | No-go theorem: over $\mathbb Q(i)$, with $X=x(P)^2$, $Z=2ix(P)x([1+i]P)$, the evaluation kernel on $d+1$ or more graph points is $J\cap V_d$, $J=(Z-X+2)$, for every $d$ (*L1-L62* *(private archive)*) | `VERIFIED` | $Z=X-2$ from actual elliptic addition at twelve multiples of $P_0=(-1,1)$; ranks $2/3$, $3/6$, $4/10$ for $d=1,2,3$; the degree-one kernel is the line. |
| K2 | The premise is met: infinitely many points, independent bound $B=(d+2)!\,H^{d+2}$, divisor $D>B$ (*L44-L62* *(private archive)*) | `VERIFIED` | $v_2(x(2^kP_0))=-2k$. Replay at $d=2$ on four points: all fifteen 4-minors vanish, $B$ has 68 digits, and the product of the 32 admissible primes $\equiv1\pmod4$ up to $353$ exceeds it, with the local graph law checked at each. |
| K3 | Supersingular censuses through 1200 for `11a1` and $E_0$ (*L102-L154* *(private archive)*) | `VERIFIED` | Point counts give the six primes and coefficients $2/3,\ 19/360,\ 29/840,\ 199/39600,\ 569/323760,\ 809/654480$; the printed list of 100 primes for $E_0$ equals the computed one; enclosures $0.779776998099\ldots$ and $3.032403963427\ldots$ by directed rounding. |
| K4 | The non-CM gain converges unconditionally, with tail $\le\frac{X^2}{X^2-1}C_EX^{-1/4}(4\log X+12)$ (*L155-L200* *(private archive)*) | `QUALIFIED` | The partial summation and the antiderivative $-t^{-1/4}(4\log t+12)$ are correct. The input $A_E(t)\le C_Et^{3/4}$ is a published theorem that was not re-proved. The secondary citation was checked: arXiv:1508.07682, section 1.3, states the bound $P_{E,0}(x)\ll_Ex^{3/4}$ and attributes it to Elkies, Kaneko and Murty. The label "Theorem B" in the original paper was not checked. $C_E$ stays unknown, as BREAK says. |
| K5 | Density zero alone is insufficient; the CM gain grows like $\tfrac12\log X$ (*L202-L217* *(private archive)*) | `VERIFIED` | For $S=\{p_{\lfloor n\log n\rfloor}\}$ the ratio of $\sum\log p/p$ to $\sum1/(n\log n)$ is $1.176,\ 1.170,\ 1.165$ at $n=300,1000,3000$, consistent with the prime number theorem argument. |
| K6 | Fixed products and restriction of scalars transfer nothing (*L219-L237* *(private archive)*) | `VERIFIED` | Traces $(-2,0)$ at $7$; connected slopes $1,\tfrac12,\tfrac12$. Agrees with B7. |
| K7 | Universal $c_4$ polynomial with coefficient sum $529$; $\sup\lvert\mu\rvert^4\le529/96$ and $\sup\lvert\mu\rvert \le(529/496)^{1/4}$ (*L247-L275* *(private archive)*) | `VERIFIED` | Rederived by eliminating $a_1,\ldots,a_4$ with unit pivots from two generic monic witnesses. |
| K8 | `11a1`: $\tfrac14\le\sup\lvert\mu\rvert$; all finite radii exactly one (*L277-L305* *(private archive)*) | `VERIFIED` | Constants $11345/65536$ and $3639/16384$; $\lvert U-1\rvert \le\tfrac13$, $\lvert U^2-1\rvert \le\tfrac79$; $c_4=496$ is a unit at $11$ and $\Delta=-11^5$ elsewhere. The lower bound is superseded twice. |
| K9 | Complex asymmetric chart at $r=1199/500$ with a cubic $P$ and Gaussian constants (*L307-L358* *(private archive)*) | `VERIFIED` | Squared moduli at most $0.887444<89/100$ through exponent 256; $\lvert P\rvert \ge0.6787>2/3$ on the circle; majorant $A_n\le5(n+1)/16^n$ by induction from $n=4$; BREAK's own boundary bound is $\le118962<200000<(21/20)^{257}$. The value $1199/500$ was supplied; the chart and its certificate are new. |
| K10 | Order-four equivariant charts satisfy $\lvert\mu\rvert^4\le(2+\sqrt{133})/6<113/50$ (*L360-L391* *(private archive)*) | `VERIFIED` | The relations $2b=3a-2r$ and $8e=6z-3a^2+4ra-4r^2$ rederived; the real part is minimised at $x=(2r-2)/3$, giving $12r^2-8r-43\le0$; exact grid test on 986 admissible points. New, and sharper than the supplied $5/2$. |
| K11 | Dual integrality: $2^k\omega^m$ passes at $2$ iff $k\ge\lceil5m/4\rceil$ on $E_0$ and iff $k\ge\lceil7m/8\rceil$ on $y^2=x^3-x$ (*L393-L468* *(private archive)*) | `VERIFIED` | The reduction of `IsIntegralForm` to $k\,w(2)\ge m\,w(Df/f)$ follows by unfolding. Upper bound on $y^2=x^3-x$ rechecked by hand through all cases of $w(t)$ and $w(u)$. Attainment: the eliminant has Newton polygon $(0,2)\to(8,0)\to(19,0)$, so $w(u)=\tfrac14$, $w(v)=\tfrac58$, and both logarithmic derivatives have valuation exactly $\tfrac78$. This decides T2. |
| K12 | Exact sequence $[L:L_c]=[K:K\cap L_c][I:f(L_c)]$; mutations $260$ and $3315$; uncleared volume $6818/256$ (*L470-L540* *(private archive)*) | `VERIFIED` | $\det A(a,b,c)=17a-65b+3c$; $260$ keeps the bound and loses the congruence at $17$; $3315=3\cdot1105$ keeps the congruences and loses the bound; the index formula holds on all 2112 nonsingular sublattices with entries in $[-3,3]$. |
| K13 | The missing bridge and its four countermodels (*L542-L551* *(private archive)*) | `VERIFIED` | Each of the three conditions (nonzero class, uniform vanishing, degree control) is shown necessary by an explicit example, and too few samples leave an interpolation kernel. |
| K14 | Quintic: no global Frobenius lift at non-split primes; cyclic-only constructions cannot separate $\sigma$ from $\sigma^2$; oriented products $16,15,28$; census $(11,164,216,133,145)$; $v^{T}Kv=-1200$ (*L553-L634* *(private archive)*) | `VERIFIED` | $N_{A_5}(A_4)=A_4$ and trivial centre by enumeration; parities $(1,-1,-1,1)$, confirmed on the lift at $7$; all 669 primes up to 5000 classified; $\langle\Theta,\chi_3\rangle=-1$; $F\equiv(T-37657)^3(T-25097)(T-29769)\pmod{41959}$. |
| K15 | `IndexLe`: quantifier order, coverage $n\ge(1-4/b^2)D$, uniform-cost theorem, its $\alpha$-form, the countermodel $R_0$ (*L635-L751* *(private archive)*) | `QUALIFIED` | The arithmetic is exact: $c(m)/m=\kappa/(K\alpha)-1/\alpha^2$ is positive exactly for $\alpha>K/\kappa$; $5000\le10000<12500$; coverage needs rank 96. Fidelity to the pinned external source could not be checked in this repository. |
| K16 | Packet, digests, replay and discovery statistics (*L64-L89* *(private archive)*, *L753-L785* *(private archive)*) | `QUALIFIED` | Not collected, so line counts, byte-identical replays and the trial ledger are unaudited. All quoted data lines are reproduced, including the one whose definition is not given: $654589952=2^{14}\cdot39953$ is the resultant of the two coefficients of the curve relation reduced modulo $(t-u^2)^2-u^5$. |

**Scope stated by BREAK and confirmed.** The no-go theorem concerns the specified evaluation spaces and sample sets. It is a counterexample to an implication, and it does not forbid a construction with additional sections or new geometry. Its content is that the detected relation is the full ideal of the image of the graph.

---

## 4. Head-to-head adjudication

### 4.1 Propositions on trial

The prompt put this chain on trial: adelic discs give normalised sections; Frobenius legs of height at least two force rank loss; an unexpected relation then bounds points or excludes a zero.

| Proposition | Verdict | Decided by |
|---|---|---|
| T1: $\sup\lvert\mu\rvert >(5/2)^{1/4}$ on $E_0$ at a complex place | `VERIFIED` (yes) | BUILD B1, B2 |
| T1: the value to four digits | `OPEN` | $\lvert\mu\rvert \in[1.258689,\ 1.532132]$ |
| Order-four equivariant charts reach $5/2$ | `REFUTED` | BREAK K10: at most $2.255428$ |
| T2: dual slope $3/4$ on $y^2=x^3-x$ (Hypothesis S) | `REFUTED` | BREAK K11: the slope is exactly $7/8$ |
| T2: slope $1$ is sharp | `REFUTED` | BREAK K11: sufficient, not sharp |
| T3: both directions of the height bracket | `VERIFIED` | BUILD B4, B10; BREAK K7 |
| Strict rank loss forces an unexpected relation | `REFUTED` for graph evaluation classes | BREAK K1, K2; controls in 4.3 |
| Height-two legs give unbounded gain on `11a1` | `REFUTED`, given the published $x^{3/4}$ bound | BREAK K4 |
| Auxiliary gain transfers through a fixed product | `REFUTED` | BUILD B7 and BREAK K6, independently |
| The oriented sign yields positivity through $\Theta$ | `REFUTED` | BREAK K14: $-1200$ |
| Square-root oscillation alone forces linear cost on the window | `REFUTED` as stated | BREAK K15: $R_0$; BUILD B15 gives the correct restricted implication |

### 4.2 Scoreboard on the four benchmarks

| Benchmark | BUILD constructed | BREAK refuted or delimited | Adjudication |
|---|---|---|---|
| $E_0$ | Disc at $251/100$ with full certificate; global witness $-0.7499310737$; twin chart | Equivariant ceiling $(2+\sqrt{133})/6$; independent complex chart at $1199/500$; dual slopes $5/4$ and $7/8$; graph no-go | **Split.** BUILD holds the radius and the height. BREAK holds the structure: symmetry must be broken to pass $2.2555$, and the only relation on the graph is the expected one. |
| `11a1` | Disc at $37/100$; rational witness $\log(100/37)$; product obstruction | Disc at $1/4$; convergent gain with explicit tail; no transfer through products | **BREAK on mechanism**, and BUILD agrees in B7. BUILD has the better radius of the pair. Both are superseded by $729/1000$ in section 6. |
| Quintic, discriminant $41959^2$ | Hensel lifts, signs $(-,+,-)$, CRT glue | Trivial automorphism group, parity table, $\Theta$ indefinite, local factors | **Agreement on the data** ($\varepsilon\cdot41959\equiv16,15,28$ modulo $25,49,121$). **BREAK on consequence**: the sign is a local unit with no positivity. BUILD states the same. |
| `IndexLe` | Carriers; implication to linear cost on an unbounded sequence | Quantifier order, coverage, both gates, countermodel to the overbroad version | **Consistent.** The two ceiling formulas coincide. No linear-cost family on the original window exists in either response. |

### 4.3 Rank loss beyond the $[1+i]$ graph

The strict criterion is correct as arithmetic. A cleared minor that is divisible by $D$ and bounded by $B<D$ vanishes, and the exact sequence splits the lost index between kernel and image. The question is what the vanishing detects.

| Control | Result | Reading |
|---|---|---|
| $[1+i]$ graph, degree one, three points | $1105\mid\det$, $\lvert\det\rvert \le294$, $\det=0$ | Rank loss holds; the kernel is $Z-X+2$ |
| Third point off the graph | $\det=-147$ | No congruence, no loss |
| Off-graph row $(-1,-2,49)$ | $\det=260$ | The bound holds, the congruence at $17$ fails |
| Shifted lift $49+1105$ | $\det=3315$ | The congruences hold, the bound fails |
| Same graph, degree two, four points | all fifteen minors vanish | Rank $3=d+1$; the kernel is $J\cap V_2$ |
| Product $E_0\times E$, window $\langle1,x_0,x_E\rangle$ | $\det=-5/3$ | Full rank; no relation |
| Graph of $[2]$, $Z'=x(P)x(2P)$, degree two (this audit) | rank 5 of 6 | Kernel is $4(X-2)Z'=(X+2)^2$, again the endomorphism relation |
| Graph of translation by $P_0$, degree two (this audit) | rank 6 of 6 | No relation in that degree |

In every instance where rank is lost, the kernel is the ideal of the image curve of an endomorphism graph. Contrapositively, a method confined to such evaluation spaces can bound points only if it supplies a section that is nonzero modulo that ideal, vanishes at every target point and has controlled degree. Neither response supplies one.

### 4.4 The $E_0$ radius ladder

| $\lvert\mu\rvert^4$ | $\lvert\mu\rvert$ | Meaning | Source |
|---|---|---|---|
| $\sqrt{15/4}=1.936492$ | $1.179652$ | linear chart $z=\mu s$ | Wave 10 |
| $(1+2\sqrt3)/2=2.232051$ | $1.222295$ | ceiling, real equivariant charts | Wave 10 |
| $(2+\sqrt{133})/6=2.255427$ | $1.225483$ | ceiling, complex equivariant charts | BREAK K10 |
| $1199/500=2.398$ | $1.244407$ | certified asymmetric discs | supplied; BREAK K9 |
| $5/2$ | $1.257433$ | T1 threshold, former equivariant ceiling | supplied |
| $251/100=2.51$ | $1.258689$ | certified disc | BUILD B1, B2 |
| $8/3=2.666667$ | $1.277886$ | ceiling, even charts | supplied |
| $529/96=5.510417$ | $1.532132$ | ceiling, all charts | supplied; BREAK K7 |

The two responses fit together into one statement: the supremum over equivariant charts is at most $2.255428$, while the supremum over all charts is at least $2.51$. The gap is at least $0.2545$.

### 4.5 Decision

**BUILD wins the numbers and BREAK wins the theorem.** BUILD's constructions are real and are the strongest of the pair on both curves. They are constructions of heights. BREAK's refutations are equally real and they hit the claim on trial at the step that was supposed to turn congruences into a relation. BUILD's own obstruction theorem lands on the same side. There is no surviving disagreement to resolve.

---

## 5. The surviving mechanism

**The disc height.** For a pointed genus-one algebra $A$ put $h_{\rm disc}(A)=\inf\{h:\texttt{HeightLe}(1,A,h)\}$. It is computed place by place.

1. **Infinite places: a chart optimisation in the uniformising coordinate.** Charts $z=\mu s/u(s)$ with $u(0)=1$ composed with $\wp$ give Laurent witnesses whose coefficients are controlled exactly up to a degree and by a Cauchy bound beyond it. The upper side is the universal inequality $|c_4|\,|\mu|^4\le529$. On $E_0$ symmetry breaking is necessary beyond $2.2555$ and sufficient up to at least $2.51$.
2. **Finite places: an exact radius.** $|c_4|_v|\nu|_v^4\le1$ and $|\Delta|_v|\nu|_v^{12}\le1$, attained by an integral formal expansion. On $E_0$ the dyadic radius is $2^{3/4}$, realised by the $\Delta=1$ model through a 3-torsion point over a field with dyadic ramification index divisible by four. On `11a1` the radius is $1$ at every prime, including $11$, where $c_4$ is a unit.
3. **Assembly: the literal `HeightLe` sum.**

Certified brackets:

| Curve | Lower bound for $h_{\rm disc}$ | Upper bound for $h_{\rm disc}$ |
|---|---|---|
| $E_0$ | $-\tfrac14\log\tfrac{529}{96}-\tfrac34\log2=-0.9465204455$ | $-\tfrac14\log\tfrac{251}{100}-\tfrac34\log2=-0.7499310737$ (BUILD) |
| `11a1` | $-\tfrac14\log\tfrac{529}{496}=-0.0161031263$ | $\log\tfrac{1000}{729}=0.3160815470$ over $\mathbb Q$; $\tfrac16\log\tfrac{2501}{378}=0.3149252892$ over a sextic field (this audit) |

**What survives only as a detector.** The strict rank-loss criterion with independent $D>B$ and the index sequence is exact and useful as a calibration, and it sees only expected relations. The oriented `5A`/`5B` product is an exact local unit. The `IndexLe` implication is a correct conditional.

**What does not survive.** Rank loss as a source of unexpected relations; unbounded Frobenius-leg gain at the origin of a curve without CM; transfer of auxiliary gain through fixed products or restriction of scalars; positivity from the oriented sign through $\Theta$; any universal dyadic slope law of the form $(v_2(\Delta)+\mathrm{sw}_2)/12$.

---

## 6. Independent findings of this audit

**F1. A literal disc on `11a1` at $\mu=729/1000$.** Let $x=\wp(z)+\tfrac13$ and $2y+1=\wp'(z)$ with $g_2=124/3$, $g_3=2501/27$, so that $\wp(z)=z^{-2}+\sum_{k\ge2}c_kz^{2k-2}$ with $c_2=31/15$, $c_3=2501/756$, $c_4=961/675$. The chart $z=\mu s$ is order preserving with the correct leading coefficients because $t=-x/y=z+O(z^2)$. Its witnesses are

$$f_2=s^{-2}+\sum_{k\ge2}c_k\mu^{2k}s^{2k-2},\qquad f_3=s^{-3}-\sum_{k\ge2}(k-1)c_k\mu^{2k}s^{2k-3},\qquad f_4=f_2^2-\text{const}.$$

At $\mu=729/1000$ the largest coefficients are $0.583688$, $0.993087$ and $0.993087$, exactly for $k\le60$. Beyond that the majorant $c_k\le2(2k-1)(7/10)^k$, proved by induction from $k=4$ with base cases $k=2,3$, bounds everything by $10^{-15}$. At finite places the integral expansion in $t$ gives radius one. Therefore `HeightLe(1, A_E, log(1000/729))` holds with $E=\mathbb Q$.

**F2. The optimum of that chart class is exact.** Every coefficient increases with $\mu$. At $\mu=73/100$ the only coefficients above one are the two equal to $2c_3\mu^6$, and the one in $f_3$ cannot be corrected because $f_2$ is even. So the class supremum is $(378/2501)^{1/6}=0.7298433994$, and it is attained.

**F3. Why both responses stopped near $0.37$.** In the parameter $t$ the witness of order two is forced up to a constant, and its coefficients are those of $W=1/V$. At $t=(39/100)s$ the coefficient of degree 178 has modulus $1.1133$. The scaling class in $t$ is therefore capped below $39/100$. The coefficient growth is consistent with a branch point of $W$ at the nearest zeros of $D$, of modulus $0.371741$; that identification is inferred, not proved here. BUILD's $37/100$ is nearly optimal inside that class and far from optimal outside it. In the uniformising coordinate $\wp$ is meromorphic in the whole plane, and the radius doubles.

**F4. Slack in BUILD's tail.** The pointwise bound $716.58$ would already close the Cauchy estimate at degree 135. The certificate is robust, not marginal, although BUILD's own bound $262232.5$ sits within $1.4\%$ of $(21/20)^{256}$.

**F5. One unexplained output line reproduced.** See K16.

**F6. Two further rank-loss controls.** See the last two rows of 4.3.

---

## 7. What remains open

1. **T1 to four digits.** $\sup|\mu|^4\in[251/100,\ 529/96]$ on $E_0$. Neither end is known to be sharp, and no extremal chart is identified.
2. **The archimedean radius of `11a1`.** $\sup|\mu|\in[0.729843,\ 1.016234]$. Charts $z=\mu s/u(s)$ with nonconstant $u$ have not been optimised.
3. **The equivariant supremum on $E_0$.** For complex charts $\sup|\mu|^4$ lies in $[1.936492,\ 2.255428]$.
4. **A relation that is not expected.** One section nonzero modulo the known ideal, vanishing at every target point, with degree control. No candidate exists in either response.
5. **A varying family or mixed correspondence** with a proved projection and height comparison, where the constant $C_E$ is uniform.
6. **A global use of the oriented Frobenius sign**, with descent, realisation and a height or positivity statement.
7. **A linear-cost family on the original window** of `IndexLe`, satisfying both cost gates and the coverage hypothesis.
8. **A dyadic slope law.** The formula $(f_2+2)/8$ fits both CM curves ($5/4$ and $7/8$). It is a two-point fit, not a theorem.

---

## 8. Reproduction record

Environment: CPython `3.14.6`, SymPy `1.14.0`, mpmath `1.3.0`. Neither `gmpy2` nor `python-flint` is available offline, so SymPy's ground types resolve to `python` in both invocations below.

```text
$ uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w11_03_04_check.py
[STAGE w11_03] OK | time=0.687s | maxRSS=83.89 MB
[STAGE w11_04] OK | time=1.116s | maxRSS=85.20 MB
[STAGE clash] OK | time=0.183s | maxRSS=85.25 MB
PASS: fable_audit_w11_03_04_check.py | stage=all | ground=python | sha256=f1f3f6c79474482c | runtime=2.08s | maxRSS=85.4MB

$ SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w11_03_04_check.py --stage all
[STAGE w11_03] OK | time=0.648s | maxRSS=84.39 MB
[STAGE w11_04] OK | time=0.937s | maxRSS=85.62 MB
[STAGE clash] OK | time=0.151s | maxRSS=85.66 MB
PASS: fable_audit_w11_03_04_check.py | stage=all | ground=python | sha256=f1f3f6c79474482c | runtime=2.09s | maxRSS=85.2MB

$ SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w11_03_04_check.py --selftest
CHECKPOINT_RESUME_ROUNDTRIP_OK
```

All three exit `0`. Single stages take `0.79 s` (`w11_03`), `1.26 s` (`w11_04`) and `0.78 s` (`clash`, which recomputes what it shares with the other two). The run also passes with `PYTHONOPTIMIZE=1`. Options: `--stage <w11_03|w11_04|clash|all>`, `--checkpoint <path>`, `--resume`, `--selftest`, and a per-stage `signal.alarm` of 15 seconds. The checkpoint is bound to the script digest and the ground types, is written atomically, and the self-test runs entirely inside `tempfile.TemporaryDirectory()`.

| Stage | What it establishes |
|---|---|
| `w11_03` | custody and 40 literals tied to the BUILD text; B1 to B15 |
| `w11_04` | custody and 32 literals tied to the BREAK text, including the printed list of 100 primes; K1 to K15 and the reproduced line of K16 |
| `clash` | the radius ladders on both curves, the T1 decision, agreement of the two Frobenius tables, the rank-loss controls of 4.3, and F1 to F3 |

**Mutation test.** Fourteen single changes to the audited data were injected one at a time: $\mu^4$, chart coefficients, witness constants, the radius, the discriminant factor, the quintic and its discriminant root, and BREAK's chart and constants. All fourteen are rejected.

**Where floating point is used.** Only for the reported decimals, the T3 constants and their ordering, the comparison $\mathcal A=\lambda^2$, and the illustration in K5. Every other decision is an exact integer or rational comparison with directed rounding.

## 9. Limits of this audit

- The two models' scripts, logs and packets were not available. Statements about them (line counts, replay identity, trial counts) are unaudited.
- The `IndexLe` quantifier structure was compared with the local Wave 8 record, not with the external source pinned at `72fead102f663d5c7a407964a13dc0cf9d977207`.
- Three inputs are taken from the literature or from the prompts and were not re-proved: the $x^{3/4}$ bound for supersingular primes, the oscillation input of B15, and the sharp `FormsLe` sum of B11.
- The discriminant bound of B5 was checked as arithmetic and against the standard divisibility for towers and composita. The field discriminant itself was not computed.
- F1 to F3 are results of this audit and have had no second reader.
