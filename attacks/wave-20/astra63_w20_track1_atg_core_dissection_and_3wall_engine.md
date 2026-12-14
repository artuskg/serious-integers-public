# Where the tower enters, how to read a pole, and two height bounds

Track 1, seat 2 · Serious Integers · 13 December 2026 · single-seat paper results pending independent review

**Decision.** Extract the two-error argument, the coefficient pairing and the simultaneous choice of arithmetic data. The sources do not supply a common theorem for the 41 statements. The strongest positive results below are a ramified-point estimate on the compact quaternionic family (§1.5), a reduction of the cubic grid from 512 to 61 factors (§1.6), a characteristic-zero sumset bound that survives the eight-prime collision (§1.7), and a proposed ternary ideal-to-jet argument at the specified entrance height (§2.1, conditional on manuscripts). The pole test in §1.4 is exact, with a remaining prime-correlation estimate. The four-log estimate in §1.2 measures how far parameter optimization alone can go.

**Accounting.** [Ledger §§1–2](../../STRENGTH_LEDGER.md#L16-L67), [frontier](FIVE_BIN_FRONTIER.md), [live guards](ACTIVE_ERRATA.md#L147-L175), research baseline `9f1b414443b51e8a2b661ff426d8a90cf92cd249`. A final check includes the concurrent guard at `f58f23a`, discussed in §1.4. Gate C remains **1/6 kernel** (Row 20, `17f07df`) and **3/41 paper** (20, 27, 31). Gate D remains **0/6 and 0/41**. The V/W and W/VJ/AC shelves and all manuscript-dependent constructions here carry **zero** Gate C credit. The comparison files give signatures. Their local `sorry` bodies are never evidence of a proof. No Lean build or replay is claimed. The 41-file *archive* *(private archive)* has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

## 1. LOAD-BEARING PROVED

New paper results are tagged `unchecked` until a second reader checks them. Each implication is limited to its hypotheses. Exact arithmetic controls have the narrower scope in §1.8.

### 1.1 What the five manuscripts actually say

[theorem | unchecked | instance] Source concordance. Line numbers are for the staged December 11 builds at [openai/math, full pin](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints). The labels below disambiguate the two different single-triple proofs.

|Text and SHA-256|Decisive lines and scope|
|---|---|
|T, `atg_main.tex`, `e2535996d9b9d318fd527f56fff8e0480a20027220c37a196bc02f98a44dee23`|§9 at 2528, 2675–2704, 2776–2804. §15 at 5102–5122, 5341–5348, 5449–5556. Flat induction and recovery of a rail identity.|
|A, `adc_main.tex`, `d64a5cd89ef50873c2619a3e85d5bc05fe3cc1f5b1ad7ab1a95e39b751949f9c`|225–248, 386–441, 13930–13975. Tensor comparison and a separate arithmetic transport theorem.|
|E, `erh_main.tex`, `7231eac3da04b6f8792231b635667fc9b011441e90845778a89990e4068f2916`|114–122, 1584–1608, 1728–1764, 2360–2395, 2405–2422. The support conclusion explicitly leaves signs open.|
|W, `abc_main.tex`, `107a60261f60a2e39ff4b4d6e007b571ad4a49a0401e7a17bc237d619539a4a7`|128–153, 878–926, 1063–1118, 4906–5074, 6662–6842. Finite-list sparsity, substitution, moments and delegation of the single-triple cutoff.|
|V, `vojta_main.tex`, `b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a`|252–299, 1345–1409, 2795–2814, 3394–3415, 3957–3999, 4090–4113, 4149–4162, 4213–4269, 7888–8065. One-target obstruction, elimination, pairing, explicit Appendix A.|

**T.** Under exclusion of the next modular flat, the accelerator on replicated elementary factors gives $R-\widehat R=C+G+L$, where $C$ costs at most $(2-d_*)E$ on the specified flat, $G$ is entrywise divisible by $2^{1000E}$, and $\|L\|_\infty\le2^{-1000E}$. Substitution needs a bound on **absolute** free path weights before dyadic shifts. The trace checks implement the role of a Cook–Levin computation tableau. A deterministic program copies its own padded $h^2$ bits as read-only data. Valid descriptors and messages have unique encodings, but equal pins from different descriptors retain their multiplicity. This gives $Z(u)=I+F(u)$ exactly. Thus $I-C$ is entrywise in $2^{20E}\mathbb Z+[-2^{-18E},2^{-18E}]$. The denominator exponent $E h^{O(1)}$ costs only $O(\log h)$ in the coordinate barrier. The resulting $2E-O(\log h)$ contradicts the discounted $2E-d_*E/2$. This asymptotic existence argument fixes no abc exponent. There are no Witt-jet prices in T §§9 or 15.

**A.** A.1(1)–(3) provide a single scalar-invariant geometric functional, local distributions and
\[
 P_v-H\le\lambda\log F_v,\qquad \sum_v n_v(\mathbb EP_v-H)\ge0.
\]
Consequently the sum of the expected local gaps is at most $\lambda h_F(T)$. Part (4) is a separate operation bound. In arithmetic transport H.1 the hypotheses concern weight-zero polarized integral variations on punctured lines, a bounded list of admissible inertia-compatible tests, and $1+\log k+h_b+A=o(\delta S)$. One pair of embeddings and thermal data works for the list. The common ultralimit of squared displacements is at least $2\lim H(gE\mid E)/r$ on the reference side. Block distances to the anchors in assertion 3 have the stronger every-choice quantifier. These facts can constrain proposed encodings. They provide neither a finite convergence rate nor a lower bound on the displacement of a specified rational point. The [guard at line 158](ACTIVE_ERRATA.md#L158) also distinguishes the Hodge comparison actually imported elsewhere from this transport theorem.

### 1.2 Row 02 and the sharp price of optimizing the internal parameters

[implication | unchecked | universal] Write $T_0(x)=x$, $T_{j+1}(x)=2^{T_j(x)}$, $N=n+2$, $x=12n+90$. [Row 02](../../statements_only/statements_only/AbcInequalityRationals.lean#L14-L42) asks for $K=T_3(x)$ at increment $1/(N-1)$. Use [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.log_radical_bound] only for the public implication below. *Interface lines 17–31 and 59–73* *(pinned Tier-1 external import)*.

1. W prints $T_6(10^{15}(1+\lceil1/\epsilon\rceil))$. The list estimate cannot bound the location of the last occupied interval. V:7918–7943 takes $s=2^{10^{10}N}$ (its $N=1+\lceil1/\epsilon\rceil$), $A=s^6$, $L=2^{2^{s^2}}$, $B=2^{2^{s^4}}$, $K=2^{B^5}$, $X=K^{20}B$, $\log c>2^{X^3}$. The elimination update is $a\mapsto a(1+a)$, at most $2s$ times here. In W's separate list proof the fourth-root loss $4/H_{s-1}$ with harmonic number $H_{s-1}$, the transport factor $C_s e^{L/32}$ and the count of channels enter in that order. These chains are sufficient estimates. Identifying either with the Lean four-level theorem would mislocate the loss.
2. The Lean public length is $S=2^w$, $w=\lceil64000/\eta\rceil$, digit count $k_0=2^{S^{50}}$, log-height threshold $U=2^{k_0^3}$. The wrapper takes $\eta=1/(n+3)$. Directly use $\eta=1/N$ for $n\ge1$ since $(1-\eta)(1+1/(N-1))=1$. Below $U$ take $3^U$ as multiplier. At zero the strict $\eta<1/2$ needs $w=128001$ at minimum. Thus $T_4(50w+1)<3^U<T_4(50w+2)$, with upper argument **$3200000n+6400002$** for $n\ge1$ and $6400052$ at zero. Indeed $\log_2(3^U)=(\log_2 3)2^{2^{3S^{50}}}$. For integral $S^{50}$ the **exact** test for $3^U\le T_3(x)$ is $3S^{50}<x$, equivalently $S^{50}\le4n+29$. The frequently quoted $4n+30$ is necessary and loses the equality case. The same strict test holds for $e^U$. See [the previous comparison](fable52_bedrock_w20_hostile_audit_openai_math_382_383.md#L665-L688).
3. The internal length $s$ differs from $S$. At the same pin under [ABC/Effective](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective), `Main.lean` 21–29 calls `Rational/Deduction.lean` 103–148. `Rational/ParameterChoice.lean` 19–76, 116–150 sets $\epsilon=\eta/100$, $s=2^{\lceil8000/\eta\rceil}$, $k=2^{s^{301}}$. It packs $s^7\le S$ and $k^{10001}\le k_0$ via $301+1\le7\cdot50$. `Rational/Case.lean` 23–30 and `Params.lean` 15–35 actually require, for deficit $\beta=1-\log\operatorname{rad}/H$ and $H=\log c$,
\[
 0<\epsilon\le\beta/100,\quad \epsilon\log s\ge40,\quad
 k\in2^{\mathbb N},\ k\ge e^{s^{300}},\quad X\ge e^{k^{10000}},\quad H=X^{1000}.
\]
The $q,T$ constraints cost no further level. Take $q=s^3\lceil H^3\rceil$, $T=k^6\lceil H^3\rceil$ when $H\ge2s^3$. This recovers the [R9 floor](astra63_w20_lane4_r9_adelic_a1_and_abc_tower3.md#L301-L340). Even if the explicit $k,X$ lower bounds are discarded, `Price/Budget.lean` 21–25 with `Params.lean` 61–65, 92–95 and `ABC/Scale.lean` 37–51 forces $H^{1/200}\ge1+64s\lceil e^{100k^6s^{200}}\rceil$ if one cheap label is retained. The controller slack cannot remove this separation test.

**A near equality on four logarithms.** [theorem | unchecked | universal] Optimize over all real $(H,\beta)$, $H>0$, $0<\beta\le1$, obeying only exclusion of the last parameter system. Let $K_*$ be the supremum of $\exp(H(N\beta-1)/(N-1))$. With $\log_2^{[j]}$ denoting iteration,
\[
 \left|\log_2^{[4]} K_* -
 \left(\frac{1200000}{\ln2}N+\log_2(10000/\ln2)\right)\right|
 <2 e^{-1000N}. \tag{1}
\]
This determines the leading slope to $1731234.0\ldots$ in that method. It also gives a convenient integer upper bin $T_4(1731235N+15)$ if the internal exclusion is granted. This last sharpening uses the proof's internal criterion, beyond applying the public theorem.

Indeed only $\beta>1/N$ matters. Write $Z=e^{1200000N}$ and $A_0=10000 Z/\ln2$. For $s=\lceil e^{4000N}\rceil$, $j=\lceil s^{300}/\ln2\rceil$, $H<\exp(1000\cdot 2^{10000j})$. Hence $\log_2^{[3]}K_*\le10000j+11<A_0(1+e^{-1000N})$, using $(1+e^{-4000N})^{300}\le1+600e^{-4000N}$. In the opposite direction take $\beta=1/N+e^{-2000N}$ and $Z'=e^{1200000/\beta}$. No allowed parameters exist at $H=\exp(1000e^{10000Z'})/2$. The log excess is at least $He^{-2000N}$, hence its exponential has third binary logarithm greater than $10000Z'/\ln2$. Finally $Z'/Z\ge1-1200000N^2 e^{-2000N}>1-e^{-1000N}$. One more logarithm proves (1). This argument needs no bound for fractional parts of $e^{4000N}$ and makes no assertion that the extremizers are integer triples.

**The concentration cost before transference.** [theorem | unchecked | class] There is a sharper joint diagnostic than a variance estimate for the positive-slot grid in W:1063–1098 and V:3249–3280. For a fixed number $m$ of variables, $r=s-1$, $h_r=\sum_{j=1}^r1/j$, $n'=mr+1$, let the positive coordinates fill $\sum t_{ij}\le n'/h_r$ and $Z_i=\sum_j t_{ij}/j$. Divide W's coordinates by its $\nu$ first. As $s\to\infty$,
\[
      \big(h_r(Z_i-1)\big)_{i=1}^m
          \ \Longrightarrow\ (G_i-\gamma_{\rm E})_{i=1}^m,\qquad
      \Pr(G_i\le y)=e^{-e^{-y}}
\]
with independent $G_i$ and Euler's constant $\gamma_{\rm E}$. This holds uniformly in the prime on the unconditioned positive-slot grid with ordinary scale $A\ge s^6$.

Indeed, divide $n'$ independent unit exponentials by their sum $S$, using one for slack. The density of the shares is constant by the Jacobian. In coordinate $i$, $h_r Z_i=(n'/S)\sum_{j\le r}E_{ij}/j$. Each sum has the law of the maximum of $r$ unit exponentials by successive spacings (minimum of $j$ survivors has rate $j$, then memorylessness). These maxima are independent. After subtracting $\log r$ their distribution functions converge by $(1-e^{-y}/r)^r\to e^{-e^{-y}}$. The common multiplier changes each by $o_{\mathbb P}(1)$ since its deviation is $O_{\mathbb P}((n')^{-1/2})$. For the grid, attach the upper rectangular cell at each point. Its mesh sum is at most $6mr/A$ from $\sum_{j\le r}jp^j/p^r\le2r$ and $\nu>1/3$. The union covers the simplex and adds relative volume at most $\exp(6mrh_r/A)-1$, while each scaled coordinate shifts by at most $6mrh_r/A$. Both tend to zero.

Thus at $h_r\tau/(4m)\to z\ge0$ the exact limiting fraction passing all V typicality tests is
$\big[\exp(-e^{-\gamma_{\rm E}-z})-\exp(-e^{-\gamma_{\rm E}+z})\big]^m$.
A fixed nonzero fraction requires $\tau\ln s$ bounded away from zero. This establishes a distributional ceiling on that **counting test**, even with exact integration. It excludes no linear dependencies between the conditions. It does not identify the unconditioned positive grid with W's space after imposing total-degree and base-slot multiplicities. Compare the [single-coordinate exponential argument](astra63_w20_lane4_r10_abc_tower3_single_target_and_n_primitives_audit.md#L349).

**What would need to change.** Even with $k=1$, $\ln H\ge20000s^{200}$ in the retained price test. Take $\beta=3/(2N)$, $H=3(N-1)\log T_3(x)$. The excess is $\tfrac32\log T_3(x)$, while $\ln H<2^{x+1}$ and $\ln s\ge8000N/3$. The price test misses this entire scale. One needs a new joint rank argument for the marked vanishing conditions or a way to avoid the exponential cost of activating this many positions. [R10](astra63_w20_lane4_r10_abc_tower3_single_target_and_n_primitives_audit.md#L113-L181) already rules out the naive full-grid count at $\epsilon\ln s\le3/20$. Neither proof excludes a different use of T or A.


### 1.3 A connected rank-three test and the four dominant roots

[implication | unchecked | class] All references to $B$ in this section mean the actual [singleBound and conclusion](../../statements_only/statements_only/EffectiveSubspace.lean#L47-L68). For the four rows $X,Y,Z,X+Y+Z$ every triple is unimodular. At $(a,b,ab)$ with positive coprime $a,b$, put $c'=a+b+ab$. At infinity and primes of $ab$ use coordinates, at primes of $c'$ replace $X$ by the sum. The product is $1/((ab)^3c')$. For $\min(a,b)>e^{1024}$ reduction modulo $a$ and $b$ excludes a primitive normal of house $\le e^{1024}$. The [split control](fable52_bedrock_w20_4h_cycle2_reassessment_and_ee_metareview.md#L230-L249) has $a+b$ instead. The radicals differ.

**A stronger connected obstruction with the original radical.** Put $c=a+b$ and take
\[
 z=(a^2,ab,bc),\quad X+Y+Z=c^2,\quad M=\max(a^2,ab,bc).
\]
Take $S$ to be the primes of $abc$. At infinity omit the sum. At each finite selected place omit a unit among the four values, possible by primitivity. The selected product is exactly $M^{-3}c^{-2}\le M^{-4}$. Thus **$n=0$ suffices**. A primitive normal $(u,v,w)$ gives $ua^2+(v+w)ab+wb^2=0$, hence $b\mid u$, $a\mid w$. If both outer coefficients are nonzero the house is at least $\max(a,b)$. If $w=0$ the relation costs at least $\max(a,b)$, and if $u=0$ it costs at least $c$. Therefore the connected instance implies, for $\max(a,b)>e^{1024}$,
\[
 c\le 2\sqrt M\le2(e\,\operatorname{rad}(abc))^{B(3,4,1,0)/2}.
\]
Here $H_{\rm rows}=0$ and the normal budget is $1024$. Yet the fixed primitive quadratic $XZ-XY-Y^2$ always vanishes. A uniformly tiny nonlinear relation alone cannot be the linear extraction step. This tests that inference independently of the ideal hypotheses in §2.1.

**Direct price test.** V:3575–3617 needs every nonzero relation in the chosen monomial list to have Euclidean length at least $e^{2cH}$. In fact a single relation $b$ forces every set of independent vectors in $\mathbb Z x+t\mathbb Z^3$ to contain a vector of norm at least $t/\|b\|_2$, by pairing with $b/t$. This lower bound makes the loss genuine for this lattice, even if the upper transference estimate is sharpened. Fix $m>e^{1024}$, $z=(m,m+1,T)$ and $T>(2m+1)(m+1)$. Take primes of the four values, omitting a unit at each prime. As above the product is $T^{-3}/(T+2m+1)\le T^{-4}$. The cheapest primitive normal costs exactly $\log(m+1)$: use $(m+1,-m,0)$, while a nonzero third coefficient costs at least $\log(T/(2m+1))$. For any prescribed $c>0$ we can take $T$ so large that $\sqrt2(m+1)<T^c$. There is no printed normal yet the required $t e^{-cH}$ rows are impossible at $H=\log T$. This tests the product hypothesis and the proposed dual inference, **without** the radical-height hypothesis. One must use that missing hypothesis quantitatively. At V:5482–5487 even the varying-line residues on two branches can cancel. The comparison there is at scale $o(H)$.


**Calibration.** Write $a=13(2+i)^2$, $b=5(3+2i)^2$, $z_j=(a^j,\bar a^j,b^j,\bar b^j)$, $m_j=(1,1,2,2)z_j$. The four-dimensional circuit has the four coordinate rows and this last row. Work over $\mathbb Q(i)$ and take both primes above each of 5 and 13. The valuation rows divided by $j$ are
\[
 (2,0,1,1),\ (0,2,1,1),\ (1,1,2,0),\ (1,1,0,2).
\]
In particular $h(z_j)=j\log65$. Use all coordinates at the finite places and replace the first by the sum at the complex place. The exact product is $65^{-8j}(|m_j|/65^j)^2$. The normal limit is $P_0=6400(1+\log2)$. A primitive Gaussian normal has each coefficient divisible by the $j$th power of the prime at which its column is uniquely minimal. Its height is at least $j\log5/2$. Consequently Row 18 gives, for $1<q<4225$, $t=\lceil20\cdot4225/(4225-q)\rceil$,
\[
 |m_j|>65^{j(1-1/t)}>q^{j/2}\quad\text{if}\quad
 j>\max\left(\frac{2P_0}{\log5},
 \frac{B(4,5,2,t-1)(1+\log2+\log4+2\log65)}{\log65}\right).
\]
Indeed $2\log65/t<(4225-q)/4225\le\ln(4225/q)$. For $j>0$, $m_j\equiv3^j\bmod5$ by $i\mapsto2$ and $m_j$ is even. This elementary sign check for $m_j^2-1$ gives no exponential separation. The four roots belong to $m_j$ and its square has nine distinct dominant products. Subtracting 1 adds the tenth root. The ubiquitous quadratic $z_1z_2-z_3z_4$ explains again why a generic small polynomial is insufficient. In this test the two ratios of prime-supported phases have independent valuations. A second relation **modulo the torus ideal**, with a degree and coefficient price that still permits elimination, would be meaningful. See also [the two-pair predecessor](astra63_w20_trusted_imports_closer2_r3_priced_obs_domino_and_audits.md#L1874-L1913). No change of a fixed-order floor is being claimed.

### 1.4 A nonlinear sign test with an exact mass per simple pole

[equivalence | unchecked | class] Use [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ERH.extended_riemann_hypothesis] in the sense of the *actual ERH signature* *(pinned Tier-1 external import)* for line support, together with Brauer continuation and fixed-field effective Chebotarev under ERH. The latter may be replaced by the character-sum estimate below. We do not assume Artin holomorphy.

**Where E stops.** E:2405–2422 applies A.1(1)–(3) to a totally imaginary extension. E:2360–2395 uses an upper envelope $B_v$ at finite places, with the same geometric $H$ chosen before the fields and the tensors. Saving requires controlling *all* admissible functionals. The subsequent one-interval test E:1584–1608 compares $m^{-1+\xi}$ with $O(X^{-1/2}m^\xi)$ at $m\asymp X^{1/2-\delta}$. It detects a power excess, by a factor $X^\delta$. Neither sign at the square-root scale does that. More precisely E:1728–1764 restricts the order character $\Theta$ to each cyclic subgroup, where it is a genuine sum of Hecke orders of degree $m_K=\operatorname{ord}\zeta_K$. It follows that $\sum n_\psi^2\le m_K^2$. At $m_K=0$ all orders vanish, at 1 there is a single positive linear order, and at a multiple zero this bound does not force the individual signs. The virtual **input** $\theta=\chi_3-\chi_{3'}$ is not an admissible entire order character $\Theta$ of degree zero. Its quotient can have a pole even when all cyclic restrictions of the actual $\Theta$ pass. Keeping these roles distinct matters.

**The test.** For a fixed representation with no trivial constituent write $P_v(w)=\det(1-w\,{\rm Fr}_v\mid V^{I_v})$, $Q_v=Nv$, $s_t=1/2+it$. Use integer $k\to\infty$, $b=k^{-2}$, $a=k^{-1}$. Form only the finite product
\[
 J_k(t)=\prod_{\log Q_v\le k^3}\frac{P_v(Q_v^{-s_t-a})}{P_v(Q_v^{-s_t-b})},\qquad
 I_k(W)=\int_{\mathbb R} W(t)|J_k(t)-1|^2\,dt, \tag{2}
\]
for nonnegative continuous compactly supported $W$. This is the ratio $L(s_t+b)/L(s_t+a)$ up to relative $O_{W,L}(e^{-k/2})$ uniformly on the support. To see this use $\sum_{Q_v\le x}\chi({\rm Fr}_v)\log Q_v=O_L(\sqrt x\log^2(2x))$ off the ramified set. Partial summation bounds the linear log tail at shift $b$ by $O_{W,L}(e^{-bk^3}(k^3/b+1/b^2+1))$. The remaining powers are absolutely bounded by a constant times $\sum_{n>e^{k^3}} n^{-1-2b}$ since each norm occurs at most $[K_{\rm base}:\mathbb Q]$ times. Identity first in absolute convergence and then on the right half of the strip proves the approximation. The proof works also for fixed virtual quotients with trivial multiplicity zero.

If all poles on a neighborhood of the support are simple,
\[
 \lim I_k(W)=\pi\sum_{\gamma\ {\rm pole}}W(\gamma).                 \tag{3}
\]
A pole of order $d>1$ where $W>0$ causes divergence. In a compact subinterval around one divisor write $L(s)=(s-\rho)^z U(s)$ with $U$ holomorphic and nonvanishing, $\rho=1/2+i\gamma$. The unit ratio is $1+O(a)$ uniformly. For $z\ge0$ the remaining ratio has modulus at most one and tends to one almost everywhere. For $z=-1$ subtracting one from the principal ratio gives $(a-b)/(b+i(t-\gamma))$. Its squared norm integrates to $\pi(a-b)^2/b\to\pi$, and its integrated mass away from any fixed neighborhood tends to zero. The $O(a)$ error is $o(1)$ in $L^2$ even with this factor. For $z=-d$ restrict to $|t-\gamma|\le b$. The squared contribution there is $\gg b(a/b)^{2d}=k^{2d-2}$. Off the finitely many divisors compact convergence suffices. These proofs also explain the critical choice $b=a^2$.

Thus for any exhaustion by compactly supported $0\le W_j\le1$ equal to 1 on $[-j,j]$, the single family
\[
                   \forall j,\qquad\liminf_{k\to\infty} I_k(W_j)<\pi                 \tag{4}
\]
excludes every pole. No residue lower bound is needed. In fact if (4) holds every such limit is zero. The finite Euler expression has a representation-specific input. At each place its numerator has exactly the exterior-power truncation through $\dim V^{I_v}$ and its reciprocal denominator uses the symmetric powers. At unramified degree two, $P=1-rw+dw^2$ gives the exact coefficient recurrence $A_j=rA_{j-1}-dA_{j-2}$. Multiplying these local ratios, write $J_k(t)-1=\sum c_m m^{-it}$, summing over integers supported on the selected norms, with the constant removed. This series converges absolutely for fixed $k$. The **missing arithmetic inequality** is a bound below $\pi$ on the liminf of
\[
 \sum_m |c_m|^2\widehat W(0)+
 2\Re\sum_{m>n}c_m\bar c_n\widehat W(\log(m/n)),\qquad
 \widehat W(u)=\int W(t)e^{-itu}\,dt.                              \tag{5}
\]
It requires signed correlations between products. Squaring a single order, or using finitely many smooth observations, cannot replace (5). This is an infinite family with changing prime support and two different radial scales. The fourth/fifth derivative controls have $\binom{-1}4=\binom44=1$, $\binom{-1}5=-1$, $\binom z5=0$ for $0\le z\le4$. Equation (3) removes even the contribution from large positive orders.

**How much cancellation is required?** [theorem | unchecked | class] Over $\mathbb Q$ put $h=\langle\chi,\chi\rangle_G$ for the actual or virtual input. Then for fixed data
\[
       1+\sum_m |c_m|^2
       =\left(\frac{(a+b)^2}{4ab}\right)^h(1+O_L(k^{-2})).             \tag{5a}
\]
For an irreducible the diagonal in (5) is therefore $\widehat W(0)(k/4-1/2)+O_{L,W}(k^{-1})$. The missing signed estimate has to cancel a term linear in $k$ with an error bounded on the **absolute** scale $\pi$. Merely saving a power relative to the diagonal short of $k^{-1}$ will not do. Over another base induce to $\mathbb Q$ and group local factors at each rational prime. To use (5a) one can truncate by rational prime from the outset. The omitted prime ideals with $p\le e^{k^3}<p^f$ have $f\ge2$ and exponentially small total log contribution since $f\le[K_{\rm base}:\mathbb Q]$.

For the proof, the constant term restored on the left gives a product of local sums of squares. At an unramified prime the first nonconstant term in the sum is $|\chi({\rm Fr}_p)|^2(p^{-a}-p^{-b})^2/p$. At order $j\ge2$ each coefficient is bounded by $O_L((j+1)^{O_L(1)}p^{-j/2}a\log p)$, by differentiating the two power series in the numerator shift from $b$ to $a$ using the fixed number of local roots. The terms of orders $\ge2$, finitely many ramified primes, and the error in taking the logarithm together cost $O_L(a^2)$ by $\sum (\log p)^2/p^2<\infty$. Extending the linear sum past the cutoff costs $O(k^2 e^{-2k})$. For $z>0$ let $D(z)=\sum_{p\ {\rm unr}}|\chi({\rm Fr}_p)|^2 p^{-1-z}$. Then $D(z)-h\log(1/z)$ has bounded second derivative down to zero. Indeed subtract the terms of order $\ge2$ from $\log L(1+z,\chi\bar\chi)$ and use Brauer, nonvanishing at 1 of nontrivial Hecke factors and the pole multiplicity $h$ there. The log of the product is $D(2a)-2D(a+b)+D(2b)+O_L(a^2)$. Taylor's theorem proves (5a).

In particular the virtual $\theta$ has $h=2$ and the virtual cyclic example below has $h=4$. Their diagonals grow faster. A correct general formulation uses (5), with that input's **own** diagonal. Even exact knowledge of $h$ cannot orient an order. For the two doublets of norm one the requested off-diagonal bound, writing $\mathcal O_k$ for the second term of (5), becomes
\[
        \liminf_k \left(\mathcal O_k+\widehat W(0)(k/4-1/2)\right)<\pi . \tag{5b}
\]
At an isolated simple pole in a unit window free of other poles the left side is exactly $\pi$. The same integral at a regular center or zero in a pole-free window tends to zero.


**A sufficient prime inequality without zero ordinates.** [implication | unchecked | class] For $T\in\mathbb N_{\ge1}$, put $\Delta=1/T$ and truncate the series for $J_k-1$ at $\log m\le e^{2k^3}$. Denote the truncated coefficients by $\tilde c_m$. It suffices to prove, for each $T$,
\[
 \liminf_k\Delta^{-2}\int_{\mathbb R}
      \left|\sum_{x<\log m\le x+\Delta}\tilde c_m\right|^2\,dx<9/20.     \tag{5c}
\]
This is a finite quadratic form with triangular kernel $(\Delta-|\log(m/n)|)_+$. The discarded $\ell^1$ tail is $o(1)$ by multiplying the series of absolute coefficients by $m^{b/2}$: each Euler factor costs a bounded constant and there are $O_L(e^{k^3})$ of them, while the tail gains $\exp(-b e^{2k^3}/2)$. Plancherel with the box of width $\Delta$ identifies the normalized integral with the squared norm of the truncated sum at $t$, weighted by $\operatorname{sinc}^2(t\Delta/2)/(2\pi)$. On $[-T,T]$ the squared sinc is $\ge(23/24)^2>9/10$. A pole inside this interval costs at least $\pi$ before this weight by (3) and a smaller continuous window. Thus (5c) is sufficient. No claim of necessity is made for the unrestricted Fourier tail.

For a pure simple pole of ordinate $\gamma$ the model transform $(a-b)/(b+i(t-\gamma))$ has inverse density $(a-b)e^{-bx+i\gamma x}$ on $x\ge0$. Its normalized sliding square is
\[
 \frac{(a-b)^2}{2b\Delta^2}
 \int_{-\Delta}^\Delta(\Delta-|u|) e^{-b|u|}\cos(\gamma u)\,du .
\]
At $T\ge\max(1,4|\gamma|)$ this is $\ge (a-b)^2(1-b)(31/32)/(2b)>9/20$ for $k\ge32$. A simple zero instead gives the upper bound $(a-b)^2/(2a)<9/20$. This quantitative test depends on the orientation, unlike an absolute residue threshold. It is an exact integral on a germ, with no claim that the prime product for a given field has already converged at 32.

**Adversarial controls.** [theorem | unchecked | finite_test] The checker tests the necessary mass response on exact germs, not arithmetic truncation errors for a specific number field. At $z=-1$ the pure response at $t-\gamma=x/k^2$ has density after rescaling $(1-1/k)^2/(1+x^2)$. On $|x|\le1$ even the crude integrated bound $2(k/2-1)^2/k^2$ gives $49/128$ at 16. The limiting rejection threshold in (4) uses the full integral, not this finite subinterval.

* For an $A_5$ extension over $\mathbb Q$, $\theta$ has degree and indicator zero. On a 5-cycle its reciprocal local polynomial would be $(1-uw+w^2)/(1-vw+w^2)$, $u,v=(-1\pm\sqrt5)/2$. Already $v-u\ne0$ violates degree zero. The actual quotient has a pole. The gamma and conductor factors agree by Galois conjugacy of the representations and the integral fixed dimensions. If the quotient were entire, it would have finite order by Brauer and the finite-order quotient theorem, be bounded on both exterior half-planes by the functional equation, and hence bounded on the strip by Phragmén–Lindelöf. Constancy contradicts a 5-cycle prime. The common gamma factors cancel and nonvanishing on the one-line excludes edge poles. Thus some $W_j$ violates (4), including the possibility of a multiple pole.
* On $C_{30}$ the indices $1,2,3,5,6,10,15,30$ have profile $0,0,0,0,1,1,1,2$. All pair and nested laws hold. The third mixed difference $2-1-1-1=-1$ is the signed order of the primitive orbit product in this model. Equation (3) would charge $\pi$. A virtual lift $\chi^5+\chi^3+\chi^2-\chi$ of these invariant dimensions also fails the rank-two local check. The coefficient of $w^3$ of its reciprocal determinant at a generator is $5\bmod31$ for $\chi(g)=3\bmod31$. The **primitive product** itself has an honest rank-eight local factor. The assigned order is fictional and cannot occur by abelian Artin. These two tests distinguish formal order data from a virtual Euler input.
* For the faithful packets $(a,b,c,d)=(1,-1,0,1),(1,1,0,1)$ the $2'$ ratio gives mass $\pi$ versus zero at the center. The spin contribution to $D_{73}$ is $2a+2b+4c+2d=2,6$ respectively. **Both are positive.** The faithful doublet sign and the join–meet sign are different targets. With ordinary contribution zero, $(0,0,-1,1)$ instead makes $D_{73}=-2$ and causes divergence for that character. See [the order decomposition](astra63_w20_common_theory_of_integers_unification.md#L223-L250). The same test rejects the signed germ of the known $\zeta/L(\chi_5)$ pole, whose trivial constituent would require a main-term correction before applying the prime tail argument. Nothing in these calibrations evaluates the true central order at 41959.

**Concurrent guard.** The [cyclic-restriction equivalence](carbon_w20_atg_core_dissection_and_common_theory.md#L155-L172) is consistent with the local failures above. At a generator the multiplicity of each distinct linear factor is its cyclic eigencharacter multiplicity. Chebotarev realizes every such class, so polynomial termination alone says exactly that all cyclic restrictions are genuine. Equations (5) and (5c) also compare **distinct integer products**. They do not follow from termination. One qualification to the [new register entry](ACTIVE_ERRATA.md#L175) is material. The spin packet $-2_a+2_b+6_s$ has $(a,b,c,d)=(-1,1,0,1)$, so it gives a negative doublet coordinate but spin contribution **$+2$**, not $-1$, to $D_{73}$. This is the $C_5,C_5$ calculation $2+2+4+2$ with the respective multiplicities, since the degree-six summand has two fixed vectors at each $C_5$. This packet alone cannot witness a negative join–meet sign. A different packet was given above. The local obstruction does not single out one necessary global technique.


For [Artin](../../statements_only/statements_only/ArtinHolomorphy.lean) apply (4) to each nontrivial irreducible. Brauer and the functional equation with genuine archimedean factors deal with the rest of the plane. For [Dedekind](../../statements_only/statements_only/DedekindConjecture.lean) one can instead use just the permutation differences of the two clauses. They are genuine by inclusions of invariant spaces and $\dim(U+V)=\dim U+\dim V-\dim(U\cap V)$, with trivial multiplicity zero. Neither application has the missing estimate.


### 1.5 Compact $X^6$ under the point-field different hypothesis

[theorem | unchecked | class] **A paper solution of the ramified test.** Let $A/k$ be a geometrically simple principally polarized surface in the discriminant-six family, with the stated maximal order and Rosati involution, all endomorphisms defined over $k$, and potentially good reduction everywhere. Let $h=\widehat h_\Theta$ and $H=\max(1,h_D(A))$, where $h_D$ is stable Faltings height in the normalization of [Pazuki, §2.2 and Theorem 3.4](https://arxiv.org/html/0907.1458v2#S3.Thmprop4). For nontorsion $Q$ put $F=k(Q)$, $r=[F:k]>1$, $G=[F:\mathbb Q]^{-1}\sum_{w\ {\rm over\ good}}\operatorname{ord}_w\mathfrak D_{F/k}\log Nw$. Then
\[
 \frac G{r-1}-\log2\ge\eta H,\quad 0<\eta\le1
 \quad\Longrightarrow\quad
 m(Q)\ge 2^{-42}\eta^4H\ \ge H\left(\frac{\eta}{2[F:\mathbb Q]}\right)^{43}. \tag{6}
\]
The ingredients are the [unit minimum](astra63_w20_common_theory_of_integers_unification.md#L515-L543), [DS-C](fable52_bedrock_w20_dream_seat_41file_breakthroughs.md#L34-L46), [the finite-difference determinant](astra63_w20_d4_nonnormal_quartic_cm_lang_silverman.md#L251-L282) and the [period bound](https://arxiv.org/html/1105.1230v1#S3.Thmtheo6). The combination and the power in (6) are the claims to review.

**Keep the field.** For a minimizing nonzero $b$, right multiplication on the rank-four order lattice has determinant $\operatorname{Nrd}(b)^2$. Thus $R(bQ)=\operatorname{Nrd}(b)^4 R(Q)$. The previously proved bounds $9m^4\le R(Q)$ and $R(bQ)\le36h(bQ)^4$ force $|\operatorname{Nrd}(b)|\le\sqrt2$. The norm is a nonzero integer, so $b$ is a unit. Replace $Q$ by $P=bQ$ without changing the field, even at a wildly ramified prime. Here $R$ uses diagonal $2h$. The [archive Gram determinant](../../statements_only/statements_only/LangSilvermanConjecture.lean#L325-L334) has diagonal $h$ and is smaller by 16. No pointwise equality with $36h^4$ was used.

**Get one difference.** In a common normal extension write $P_1=P,P_2,\ldots,P_r$ for the conjugates and let $i_v(S)$ be the largest depth of reduction to zero, multiplied by $\log p/e(v/p)$, zero away from the origin. Take the weighted mean over places above good primes with weights $[L_v:\mathbb Q_p]/[L:\mathbb Q]$. Denote it by $I(S)$. Then $\sum_{j>1}I(P_j-P)\ge G$. Indeed the completed local integer ring for $F_w/k_v$ is monogenic, with generator $t$. Among the embeddings into an algebraic closure of the completion take those over this same $w$. Each map agrees with the first modulo the corresponding $t_j-t_1$. Properness extends the point and the good group law identifies the difference with zero to that depth. Their product over $j\ne1$ gives the derivative of the local minimal polynomial and hence the different. Summing with the stated weights handles non-Galois fields and wild primes.

A nonzero torsion difference has $I\le\log2$. Indeed formal torsion is $p$-primary, and above depth $\log p/(p-1)$ the linear term of $[p]$ has uniquely smallest valuation in a coordinate of smallest input valuation. Terms of degrees 2 through $p-1$ are divisible by $p$, by reduction modulo $p$ and Frobenius factorization, and the rest have degree at least $p$. Iteration stays nonzero. A torsion point reducing to zero can therefore contribute over only one rational prime and $\log p/(p-1)\le\log2$. By averaging some nontorsion $S=P_j-P$ has $I(S)\ge\eta H$, and $h(S)\le4m(Q)$.

**Choose the evaluations.** Only now enlarge the model field. Level 15 costs at most $15^{16}$ over the field being extended, by the two rank-four torsion actions. At every prime a different residue-characteristic level among 3 and 5 makes finite inertia trivial by torsion-freeness of the principal congruence kernel. Potential goodness and Néron–Ogg–Shafarevich give good reduction. For the model take the normal closure of $F/k$ (degree at most $r!$) and level 15. A symmetric representative of the principal polarization, if needed, costs at most 16 more by the $A[2]$ torsor of symmetric classes, with rigidification at zero. Even multiples also arise from the Poincaré bundle. These degrees never replace $[F:\mathbb Q]$ in (6). Congruence depths and normalized sums at the original good places persist under extension.

Put $j=\lceil\log_2(1/\eta)\rceil$, $q=1024\,2^j$, $R_0=q^2$, $M=q\Theta$. Among $S,\dots,(4R_0+1)S$ choose $R_0$ independent evaluations of $M$, by Riemann–Roch and the following argument. A nonzero section vanishing on the progression has divisor $Z$. Every intersection of translates of $Z$ has sum of reduced component degrees for $M$ at most $b=M^2=2R_0$, by successive proper section cuts, retaining contained components. The sets $W_i=\bigcap_{\ell=1}^i(Z-\ell S)$ are nonempty for $i=1,1+b,1+2b$. Two successive dimensions agree. A top component $C$ of the smaller set has $C+\ell S$ a component of the larger for all $0\le\ell\le b$. Two coincide. A nonzero multiple of $S$ stabilizes $C$, impossible by simplicity and density of the cyclic subgroup. This avoids assumptions on multiples missing any particular theta divisor.

**Local length and global cost.** In a local formal frame at zero, if $S\equiv0\bmod\pi^e$, translation satisfies $(\tau_S-1)^j f\in\pi^{ej}$ on integral functions. In $f(nS)=\sum_j\binom nj(\tau_S-1)^jf(0)$ a nonzero determinant term uses $R_0$ distinct indices by Cauchy–Binet. Thus its length is at least $e\binom{R_0}2$, in every residue characteristic. There is no denominator from a formal logarithm.

Over the good abelian scheme take the cubist rigidified extension, with probability-Haar $L^2$ norms. The kernel for twice the polarization extends as a finite flat group. The Moret–Bailly formula just cited gives normalized slope $\mu=-h_D/2+\frac14\log(R_0/(2\pi)^2)$ and degree $qh(V)$ for the evaluation line at $V$. Taking the normalized degree of the determinant of the selected evaluations, with all omitted lengths nonnegative, gives
\[
 \frac{R_0-1}{2}I(S)
 \le q(4R_0+1)^2h(S)-\mu+
 R_0^{-1}\operatorname{mean}_\sigma\log\|\det{\rm ev}\|_\sigma .
\]
For clarity the rank-one version on $\Theta$ yields $h(V)+h_D/2+\log(4\pi)/2=(V\cdot\bar\Theta)_{\rm fin}-\operatorname{mean}\log\|\theta(V)\|$ off its zero divisor, when the local theta sections are normalized to $L^2$ norm $2^{-1/2}$. The last term in the constant comes from dividing the evaluation by the section norm. This convention changes with the Faltings normalization.

At embedding $\sigma$ write $\rho_\sigma$ for the shortest polarized period. In a centered frame of norm $e^{-\pi q\|z\|^2/2}$ the mean-value inequality on the ball of radius $q^{-1/2}\min(1,\rho_\sigma/3)$ gives evaluation norm at most $e^{\pi/2} q\max(1,3/\rho_\sigma)^2$ (unit four-ball volume exceeds 1, real covolume 1). Hadamard applies to the functionals. Gaudron–Rémond Prop. 3.6 gives $\operatorname{mean}\rho^{-2}\le11\max(1,h_D,\log2)$, or at most $33H$ even allowing the $\log\pi$ shift. By Jensen the loss beyond $\pi/2+\log q$ is at most $\log(1+297H)$. Thus $-\mu$ plus the normalized archimedean term is $\le64(1+\log q)H$.

Now $(R_0-1)\eta/2-64(1+\log q)\ge R_0\eta/4$ since $R_0\eta\ge2^{20+j}$ and $\log q\le10+j$. Hence $100 q^5 m\ge q^2\eta H/4$. Using $q\le2048/\eta$ gives (6). The numerical exponent 43 lies well below $a_{32}(2)$. The estimate is uniform down to $H=1$. It covers the specified different hypothesis only. The geometric theta threshold $\beta_*=1/2$ is consistent with this proof. No relative bigness on an ambient power is needed.

### 1.6 Cubic two-torsion with one common field and 61 factors

[implication | unchecked | class] Assume [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct], abbreviated EV0. The *problem and solution quantifiers* *(pinned Tier-1 external import)* and *one-hit normalization* *(pinned Tier-1 external import)* are essential. For each cubic field $R$ write $D=|\Delta_R|$, $t_2=|\mathrm{Cl}(R)[2]|$. I get a computable free bound
\[
 t_2\le e^{40000}(1+b_{61})D^{1/6},\qquad
 t_2\le e^{20500}\sqrt{1+b_{61}}\,D^{1/4},                              \tag{7}
\]
where $b_{61}$ is a maximum of coordinate degrees of finitely many cuts described below. The second coefficient is **not certified at the printed value**. This advances [PAIR, §§1 and 3](astra63_w20_trusted_imports_closer2_r3_priced_obs_domino_and_audits.md#L1357-L1445).

**Audit of the input.** Start with $I^2=(a)$, apply Minkowski to $I^{-1}$ in the box of radii $2D^{1/6}|\sigma a|^{-1/2}$ with disks at complex places. The volume is $4^3D^{1/2}/NI$ in the real case and $16\pi D^{1/2}/NI$ in mixed signature, above $2^3$ times the covolume. Hence $J=xI$ is integral, $J^2=(\alpha)$ with $|\sigma\alpha|\le4D^{1/3}$, and change sign so $N\alpha=(NJ)^2$. One representative determines its ideal. Rational representatives give only the trivial class since some index of ramification above each prime is odd.

In the real Minkowski norm with complex coordinates scaled by $\sqrt2$, project perpendicularly to 1. The covolume becomes $\sqrt{D/3}$. The shortest length $u_0\ge D^{1/6}/2$ by the discriminant of a nonscalar integer. For a reduced basis of lengths $u_0\le v_0$ the sine is at least $\sqrt3/2$. The projection disk has radius $4\sqrt3D^{1/3}$, giving at most $(1+20D^{1/3}/u_0)(1+20D^{1/3}/v_0)\le10^4D^{1/6}$ choices by $u_0v_0\ge\sqrt{D/3}$. Fix a nonzero projection, write $\alpha=\beta+t$ for an actual representative $\beta$ and $t\in\mathbb Z$. With $b_i$ its conjugates, $c=b_1-b_2$, $u^2=(b_1-b_3)/c$, the points
\[
 X=(t+b_1)/c,\qquad Y=NJ/c^{3/2},\qquad Y^2=X(X-1)(X-u^2)
\]
are distinct for distinct offsets. They all lie over the splitting field extended by $\sqrt c,\sqrt{b_1-b_3}$, a **single** field $F$ of degree at most 24.

**Two savings.** Write $M=2|\operatorname{disc}(\beta)|=2D f^2$, with $f$ the index, and $S=\log\operatorname{rad}M$. The conjugate bounds give $f\le8^3\sqrt D$. Thus $S\le\tfrac32\log D+\log(2\cdot8^3)$. Outside $M$ all differences are units and the affine chart is good. At $p>3$ the splitting inertia order $e_0$ is 1, 2 or 3 by tameness in the permutation action. The two square roots increase this by at most a factor two because tame inertia is cyclic and the kernel has exponent two. At a ramified prime the normalized different contribution per $\log p$ is at most
\[
 1-1/(2e_0)\ \le\ \tfrac12+\tfrac14 v_p(D)
\]
since an inertia 3-cycle costs two in the cubic discriminant. For 2 and 3 use $d_w\le e_w-1+e_w v_p(e_w)$ and $e_w\le24$. Thus $\delta_F\le S/2+(\log D)/4+\log6+\log(24!)$. The truncated count plus discriminant costs at most $\tfrac52\log D+100$ on **every tuple**. In the minimal point field this remains true by discriminant transitivity and proper base change of the good affine reduction. Fixed spread-out exclusions can be placed in the EV0 contact data.

Except at $3t=-\operatorname{Tr}\beta$, the cubic generator $\alpha/\operatorname{Tr}\alpha=X/(3X-1-u^2)$ has height at most $h(1,u^2,X)+\log5$. Its primitive polynomial gives $D\le3^3\exp(12h(\alpha/\operatorname{Tr}\alpha))$ by the discriminant–Mahler bound, also for a nonintegral generator (the binary cubic order has discriminant divisible by the field discriminant). Consequently
\[
                  h(1,u^2,X)\ge(\log D)/12-2 .                    \tag{8}
\]
In this inequality the shared base height is retained inside every coordinate list.

**Check the surface calculation.** On the smooth minimal Legendre surface over $\mathbb P^1_u$ the bad fibres at $0,\infty,1,-1$ are $I_4,I_4,I_2,I_2$ by $\Delta=16u^4(1-u^2)^2$ and the chart $X'=X/u^2,Y'=Y/u^3$. The invariant differential transition gives relative dualizing class $F_\infty$. For $n$ copies take a projective toroidal resolution with full reduced inverse boundary (bad fibres and origins). The local equations $a_i b_i=s$ at simultaneous nodes give the saturated semigroup $s^h\prod a_i^{m_i}$ with $h\ge\sum\max(0,-m_i)$. The logarithmic volume form uses $ds/s$, the $da_i/a_i$ and smooth factors, with log factors along marked origins. Regular subdivision preserves this log class. Thus
\[
 L=K+D_{\rm bdry}=(n+2)F_\infty+\sum O_i=2F_\infty+\sum L_i,\quad L_i=O_i+F_\infty
\]
with total pullbacks on the right. The lists $(1,u,u^2,X_i)$ and $(1,u,u^2,u^3,X_i,uX_i,Y_i)$ generate $2L_i,3L_i$ by the poles at the origin and the stated infinity chart, including components above nodes. Take products with the corresponding base monomials. The $2L$ map sees all $X_i$ and $u$, hence is generically finite and $2L$ big. For $A_i=\max(1,|u|^2,|X_i|)$ the second list has norm at least $A_i^{3/2}/3$ at infinity by splitting at $|X_i|=2\max(1,|u|^2)$, and at least $A_i^{3/2}$ at finite places by ultrametricity.

Present $L=3L-2L$, error bundle $2L$, degree cap 24, prescribed constant 0. From the preceding local bound, outside the cut,
\[
 (1/2-\epsilon)\sum_i h(1,u^2,X_i)-n\log3
 \le h_3-(1+\epsilon)h_2\le\tfrac52\log D+100.                 \tag{9}
\]
The omitted base contribution is nonnegative. This checks the old $3/8$ in the 512-fold calculation at $\epsilon=1/8$ or with slack at its actual $1/16$. Even the older $h(X)\ge(\log D-6\log6)/30$ gives $512/80=6.4>4$ using $3/8$. Now take $n=61$, $\epsilon=1/256$. By (8) the slope is $61\cdot127/3072=5/2+67/3072$. Equation (9) is impossible at $\log D>100000$. With 60 the slope at this tolerance falls short.

**Exceptions and constants.** One nonzero equation of the cut on a dense affine chart restricts nontrivially except on finitely many fibres by localization over the generic point. Include the omitted chart in the cut. On each omitted smooth fibre of degree at most 24 apply EV0 over $\mathbb Q(u)$ to the fixed curve power with origins only. One can retain the same lists including the constants $u,u^2,u^3$ and base factors, by restriction. They generate, have the same heights, and the restricted class is the intrinsic log canonical class since the base line becomes trivial. Alternatively shift the prescribed integer down to absorb the fixed $u$-height. On each usable product choose a nonzero equation of the cut and bound its pole degrees on coordinate slices by $b_{61}$, taking a maximum over this finite procedure. Clearing patch denominators and specializing a homogeneous equation gives such a computable bound.

A set of more than $b_{61}$ nonexceptional offsets in one projection would give a whole Cartesian grid in that cut by (9). Extending one variable at a time on the smooth curve would make the equation identically zero. This pays **one** discriminant and support even for tuples with repetitions. The extra trace-zero offset costs one per projection. For $\log D\le100000$ the crude interval count $1+8D^{1/3}$ per projection gives the first bound in (7) directly. For the second interpolate with $t_2\le e^{1000}D^{1/3}$ from [the elementary sieve](astra63_w20_trusted_imports_closer2_r3_priced_obs_domino_and_audits.md#L1091-L1098). Indeed a monic cubic square modulo each odd $p$ occupies at most $p/2+\sqrt p+3/2$ residues by Hasse, or removing a repeated factor. Counting ordered differences and using $\sum_{2<p\le Q}\log p/\nu_p\ge2\log Q-100$ gives at most $4Q$ offsets at $Q=e^{100}\sqrt{8D^{1/3}}$. The last sum follows from $1/\nu_p\ge2/p-10/p^{3/2}$ and the factorial estimate $\sum_{2<p\le Q}\log p/p\ge\log Q-8$. This suffices with the projection bound. Taking the geometric mean proves (7). To reach [Row 09, lines 118–138](../../statements_only/statements_only/ClassGroupsAndFields.lean#L118-L138) it now suffices that $1+b_{61}\le e^{-41000} C(8,3)^2$, where $C(8,3)=T_5(2^{145152}4^6)$. No upper bound of that size follows from partial recursiveness alone.


### 1.7 Row 19 by successive reductions at distinct primes

[theorem | unchecked | class] Let $p_1,\ldots,p_r$ be ordered pairwise coprime integers $>1$. For each $i$ let $f_i$ be the maximum fibre size of
\[
      S\subseteq\{i+1,\ldots,r\}\ \longmapsto\
                        \prod_{j\in S}p_j\bmod p_i,\qquad f=\max_i f_i .
\]
For every nonempty subset $A$ of an invertible affine image of the squarefree cube in characteristic zero, $a=|A|$, $h\ge1$, $r\ge1$, I obtain
\[
             |hA|\ \ge\ \frac{a^h}{(2r)^{(h-1)(h+2)/2} f^{h-1}}.       \tag{12}
\]
No progression, prime size bound or absolute Sidon condition is required. Unlike the [simultaneous reserved-prime argument](astra63_w20_trusted_imports_closer3_analytic_ls_es_cg_zp.md#L19-L53), only the *next* summand must be recoverable at a time. The price is an explicit hypothesis on ordered residue multiplicities.

Undo the affine map for equal sums of fixed length. If $a\ge2$, read the bits in order. Whenever the smaller child has size below $a/(2r)$ follow the larger. There must be a split with both children of size at least $a/(2r)$, since otherwise more than $a/2\ge1$ elements would remain at a leaf. On the side omitting $p_i$ keep one representative of each residue modulo $p_i$, hence at least $a/(2rf)$ elements since the fixed earlier factors are units. On the containing side take all $(h-1)$-fold sums. All these sums vanish modulo $p_i$. From the total sum recover the first representative and subtract it. Apply induction to the remaining family with the earlier factors fixed. This costs one factor $f$ and $(2r)^h$ per step, proving (12) with the trivial cases $a=1$ or $h=1$. This decoding works even in the presence of unrelated additive collisions.

For [ThreeSets and ManyTerms](../../statements_only/statements_only/ErdosSzemeredi.lean#L41-L61) write $t=n+1$. The following are sufficient families with the printed constants.

* If $r\le N^{1/(32t^2)}$ and $f\le N^{1/(8t)}$, take $h=2t$. Plünnecke with base $B$ gives $|hA|\le |B|(|A+B|/|B|)^h$. Since $2r\le N^{1/(16t^2)}$, (12) gives $|A+B|\ge a|B|N^{-3/(4t)}>a|B|N^{-1/t}$ irrespective of $C$.
* For ManyTerms, $r\le a^{1/(8h^2t)}$ and $f\le a^{1/(4ht)}$ suffice. When $a\ge2^{8h^2t}$, (12) gives at least $a^{h-1/(2t)}$ sums. Otherwise $a^h\le2^{8h^3t}$ is covered by the printed multiplier. A zero-dimensional cube is trivial.

**Two falsification tests.** On the [eight-prime witness](astra63_w20_trusted_imports_closer2_r3_priced_obs_domino_and_audits.md#L1669-L1673), use $P=26006777474201$, $M=128768640$, offsets $(0,31,34,7,23,1,5,43)$ and $p_i=P+M x_i$. The sums of the first two paired products and of the last two agree since both halves have total 72 and paired-product sum 238. Two generators see just 120 of the 128 possible residues of products of **all** the other generators. In the displayed order the suffix counts are $128,64,32,16,8,4,2,1$, so $f=1$. In the full cube just the first split gives $128^2$ distinct ordered cross sums, already larger than $256^{5/3}$. This is a test below the archive cutoff.

For an arbitrarily large rational prime $\ell$ let $g$ generate $\mathbb F_\ell^\times$, $r=\lfloor\log_2(\ell-1)\rfloor$. Choose distinct rational primes in reverse order, $p_i\equiv g^{2^{i-1}}\bmod\ell$ and $p_i>\prod_{j>i}p_j$, possible by Dirichlet. Then $f=1$ for the integer data. In $\mathbb F_\ell[t]$ the reduced cube still has $a=2^r$ distinct elements but $|2A|\le\ell<a^2/(2r)^2$ for large $\ell$. Taking $B=\mathbb F_\ell,C=\mathbb F_\ell^\times,N=\ell,t_{\rm parameter}=2$ defeats both strict alternatives despite the same rank and residue bounds on the integer generators. Equality of sums of their images no longer implies equality of integer sums, precisely the step used before reduction at $p_i$. This is stronger than just taking the whole constant field. On arbitrary rational cubes $f$ may be enormous (for example all later primes $1\bmod p_1$). No bound for general $A$ is inferred.


### 1.8 EXACT-COMPUTED controls

[theorem | unchecked | finite_test] [Standalone checker](../checks/astra63_w20_track1_atg_core_dissection_and_3wall_engine_check.py) SHA-256 `fffd31dbea73b12e2316b4ad2afefce562c1e1f84383a7239a3c88f2e83fdf34`. Standard-library integer and rational arithmetic on the designated AWS worker, `python3 -B`. A mutation is counted only if the same predicate accepts its clean input and rejects its changed input.

|Group|Checks|Rejected / planted|Representative failure|
|---|---:|---:|---|
|Tower|755|4/4|Equality in the base-three bin, forbidden $\eta=1/2$|
|Circuits|4070|5/5|Coloop, lost complex multiplicity|
|Witt|2074|10/10|Uncleared nonprincipal ideal, wide shell, strict threshold equality|
|Signed|519|28/28|Wrong radial orientation on each negative germ, missing diagonal constant|
|QM|1293|4/4|Nonunit minimizer, overclaimed collision length|
|Cubic|2150|4/4|60 factors at fixed tolerance, ignoring a tame quadratic extension|
|Prime cubes|11|3/3|Order dependence, collision modulo 3, characteristic change|
|Total|10872|58/58|No survivor|

For $x^3-x-1=0$ the $\beta=25x$ square-norm offsets in $[-1000,1000]$ were $-25,0,19,25,75,125$. Square norm alone does not imply an ideal square. The cube test includes all 65,535 nonempty subfamilies on the first four positions. The tests of (3)–(5c) concern exact local algebra and signed order models. No finite check establishes the infinite correlation bound, a number field zero computation, the universal inequalities, the Witt obstruction or the solver's output degree.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.1 Ternary transport with separate balancing of the low-degree terms

[implication | unchecked | class] **CONDITIONAL-PREPRINT.** This is a proposed proof under the specific V and W results in §1.1. The *D14 problem* *(private archive)* asks for an unconditional result. The proposal extends the [two-pair construction, §§1.1–1.3](astra63_w20_trusted_imports_closer2_r3_priced_obs_domino_and_audits.md#L1904-L1994). Its new ingredients are the narrow shell and the simultaneous use of two distinct corrections, one for units and one for ideal overlap. Review the degree after the two corrections and compatibility of the fixed probes with all embeddings first. Full promotion also requires proofs of V's obstruction, thresholds, derivative-ideal and pairing lemmas, and W's substitution rule. None of these manuscript citations is a Tier-1 import.

**Exact target.** Let $u,R$ be powers of two, $u\ge2^{64}$, $s=8$, $E=u^8$, $A=u^{12}$, $L=u^{2^{26}}$, $R\ge L$, $c=R^{-10}$, $B=R^{10^9}$, $K_d=2^{B^5}$, $X=K_d^{20}B$, $H>2^{X^3}$. The subscript in $K_d$ distinguishes the digit parameter from the field $K$. Let $[K:\mathbb Q]=d\le u$, $\log|\Delta_K|\le e^{-401X}H$, $\mathcal O=\mathcal O_K$, $\ell(I)=d^{-1}\log NI$, $v(z)=\ell((z))/H$, $w(z)=\log^+\max_\sigma|\sigma z|/H$. For three nonzero integers $a_i$ of $K$ with $w(a_i)\le1$, let $a_*=F(a)=a_1+a_2+a_3\ne0$. Assume for four integral ideals
\[
 I_j^E\mid(a_j),\qquad E\ell(I_i)/H\ge v(a_i)-u^{-6}\quad(i=1,2,3),
 \qquad (4u)^{-1}\le E\ell(I_*)/H\le1,
 \qquad \ell(I_j^E+I_h^E)/H\le u^{-50}\quad(j\ne h).
\]
The desired relation is nonzero, homogeneous of degree $1$ to $L$, integral with log coefficient house $\le4cH$. At $R=L$ this reduces the asymptotic Siegel price $2H/L$ by a factor $L^9/2$. All estimates below use natural logs.

**1. Prepare a common scalar, then balance without changing $F$.** Set $J_K=10(d+1)^2(1+\log|\Delta_K|)$. Minkowski on each $I_j$ gives $0\ne g_j\in I_j$ of log house $\le\ell(I_j)+J_K$. Thus $(g_j)=I_j J_j$ with $J_j$ integral and $\ell(J_j)\le J_K$. Each $NJ_j$ belongs to $J_j$. Multiply all three inputs by the rational integer $C_0=\prod_j (NJ_j)^E$. This makes $g_j^E$ divide the corresponding value, including the sum. It costs at most $4dEJ_K$ in log. By the second Minkowski theorem, since nonzero integers have house at least 1, independent integral vectors of log house $\le J_K/2$ exist. Pass to a basis along the flag of their saturated spans by reducing each primitive lift modulo the preceding independent vectors. Determinants of embedding minors and $|\det|\ge1$ bound inverse entries and multiplication constants in log by $10d^2J_K$. Even after any of the fixed factors up to $K_d^{100}$, these errors divided by $H$ are $<e^{-400.5X}$.

Suppose the conclusion false. A further integer $1\le\mu\le e^{u^{-10}H}$ makes $x=\mu C_0 a$ avoid **every** nonzero integral polynomial through degree $L$ of that house. Indeed restriction to this scalar is nonzero by homogeneous decomposition. With $l=\binom{L+3}3\le L^3$ the number of polynomials is at most $\exp(6cdlH)$ by inverse basis coordinates. The number of prohibited integers is at most $L$ times this, below the box size. Write $x_i=g_i^E y_i$, $F(x)=g_*^E y_*$. No further coordinate scaling is allowed on this side.

For each $i$ choose a nonzero $\lambda_i\in\mathcal O$ in the anisotropic Minkowski box
\[
 \log|\sigma\lambda_i|\le
    (\ell((x_i))-\log|\sigma x_i|)/E+J_K .
\]
The radii have product $e^{dJ_K}$ counting both complex embeddings. With $h_i=\lambda_i^E x_i$ and $v_i=v(a_i)$ this gives
\[
 w(h_i)\le v_i+2u^{-6},\quad w(\lambda_i)\le 2u/E,\quad w(x_i)\le1+2u^{-10}.
\]
For the second estimate subtract the smallest log from the mean and use nonnegative log norm. These $h_i$ do **not** replace the inputs of $F$. They are additional entries for the low-degree expression alone.

**2. Choose the scalar polynomial uniformly in the prime.** The following construction works separately at every sufficiently large completely split $p\equiv1\bmod4$. The integer data in steps 3–6 are fixed before actually selecting such a prime. Put $P=p^7$,
\[
               \beta=2^{-12}u^{-4},\qquad \gamma=u^{-2}.
\]
In three length-eight Witt variables impose scalar monomial weights $[(1-\beta)AP,AP]$ in each. In the coordinates $(F,X_2,X_3)$ discard weights $<\gamma AP$ in $F$. This is an invertible Witt substitution. The same ideal of required $F$-weight works solving for any of the other variables, since replacing the complementary variables by linear combinations cannot decrease the pre-existing $F$-weight. There is one linear factor of the mark.

For $V_0=P^8/(8!\prod_{j<8}p^j)$ the monomial count up to $tP$ lies between $V_0 t^8$ and $V_0(t+2)^8$ by covering the simplex with unit cubes. Each shell contains at least $V_0 A^8\beta/2$ monomials since $\beta A>4$. The discarded coordinates impose at most $V_0^3(2\gamma A)^8(4A)^{16}$ conditions, a ratio
\[
                (2\gamma)^8 4^{16}(2/\beta)^3=2^{79}u^{-4}<1.
\]
Take any nonzero solution $f$. By V:3394–3415, starting at $3A$ with 21 updates $a\mapsto a(1+a)$ gives
\[
      B_{\rm el}(X_0^P)=\sum_{\mathrm{wt}(\alpha)\le48P}R_\alpha\partial^{[\alpha]}f,
\]
where $0\ne B_{\rm el}$ has ordinary degree $\le L$ and $\deg R_\alpha\le LP$. Indeed $21(1+(6A)^{2^{21}})<L$ by $14\cdot2^{21}+1<2^{26}$. The invariant derivative extracts the coefficient of a Witt increment, so each coordinate lower weight and the lower $F$-weight drop by at most $48P$, by V:3169–3186 applied to the linear mark.

**3. Two integral representations at every label.** Encode all field entries by basis coordinates and then by signed digit polynomials in one integer base $\vartheta$ as in step 5. Denote the variables for the base and all digits by $Z$, and write $U=Z_0^P$. In each split embedding an entry $g(U)$ equals $g(Z)_0^P$. Ordinary label identities in $U$ hold through weight $P/2$ because the constants reduce to $\mathbb F_p$ and changes have index at least $P$. Write $f_\alpha=(\partial^{[\alpha]}f)(x(Z))$. Put
\[
 b=(E-7)((1-\beta)A-50),\quad j=(E-7)(\gamma A-50),\quad
 d_c=\prod_i g_i^b,\quad d_*=g_*^j,\quad d_0=d_cd_* .
\]
These exponents are integers. In the first expression substitute $X_i=G_i^EY_i+\Delta_i$ simultaneously, with $\Delta_i=X_i-G_i^EY_i$ in the Witt ring. Discard terms of total discrepancy weight $>P$ **before** substituting labels. They have index $>P$ at each label. A vector with zero base has eighth power zero, hence $G^E$ contains the Teichmüller factor $[G_0]^{E-7}$. The retained weights in each powered coordinate exceed $((1-\beta)A-50)P$. Extracting scalar base powers therefore gives $f_\alpha\equiv d_c(U)L_c$. Using the expansion in $F$ and $F=G_*^EY_*+\Delta_*$ gives $f_\alpha\equiv d_*(U)L_*$. Both are polynomial factorizations of truncated expansions, with no division after specialization.

Let $D_g$ be the positive integer norm of the ideal $(d_c,d_*)$. Its normalized log is at most $dA(3u^{-50}+8EJ_K/H)<1$. This follows prime by prime from $\min(\sum t_i,t_*)\le\sum\min(t_i,t_*)$, $b,j\le EA$ and the four excess ideals. Write $D_g=q d_c+q'd_*$ integrally. Reduce $q$ modulo $(d_*)$ in the basis parallelepiped of $d_*\mathcal O$, then estimate $q'$ using the norm lower bound for $d_*$. Both log houses are below $RH$ since $w(d_0)\le5A$ and inverses cost at most $d-1$ times the house log. Record $D_g$ separately as an entry. At helpers compute it by this identity. Set
\[
 D_\lambda=\prod_i\lambda_i^{(E+7)A},\quad D=D_\lambda D_g,\quad
 L_\alpha=D_\lambda(U)(q(U)L_*+q'(U)L_c).
\]
This gives $D(U) f_\alpha\equiv d_0(U)L_\alpha$. Only the star needs small overlap with the three coordinates for this combination.

**4. The low-degree expression and its margin.** Write $a=\lambda_0$ in one coordinate only and $N=\lambda-[a]$, $\Delta=\lambda^E x-h$ in the Witt ring. In the localization the identity is
\[
       x=[a]^{-E-7}(h+\Delta)
                \sum_{\nu=0}^{7}\binom{-E}{\nu}[a]^{7-\nu}N^\nu .
\]
Multiply the scalar monomials by $D_\lambda(U)$ before specialization. The weight upper bound $AP$ clears every denominator, giving a polynomial identity even at zero base slot. Discard total discrepancy weight $>P$ as before and multiply by $D_g(U)$. Call the result $l_\alpha$. Thus
\[
           l_\alpha\equiv D(U)f_\alpha\equiv d_0(U)L_\alpha
                  \qquad\text{through weight }P/2.                  \tag{10}
\]
In units $K_d P$ and before digit rounding the cost of one coordinate is at most $Av_i+e_1$ with
\[
 e_1=2Au^{-6}+\big((E+7)(\beta A+48)+7A\big)\frac{2u}{E}+2u+3 .
\]
The four charges are the error in $h_i$, the unused clearing exponent, the degree-seven numerator, and at most one unit of discrepancy weight costing $\max(w(h_i),Ew(\lambda_i)+w(x_i))$. In particular the large denominator $D_\lambda$ will be put on the **monomial** side of a transference lattice. Multiplying its short vectors by this denominator would invalidate the estimate.

Set $D_n=v(d_0)$. Each coordinate power pays $(b/E)(v_i-u^{-6})$ on the high side, the star pays $j/(4uE)$. Subtracting the low cost leaves at least
\[
 D_n-\sum_i Av_i-3e_1-1
 \ \ge\ \frac{j}{4uE}-3(A-b/E+Au^{-6})-3e_1-1
 \ >\frac{A}{8u^3}.                                                \tag{11}
\]
Indeed $j/(4uE)\ge 0.24A/u^3$, $A-b/E\le 2\beta A$ and $e_1\le A/(100u^3)$ by $u\ge2^{64}$. With $\beta=u^{-4}$ the term $2u\beta A$ alone would consume more than the gain. All three coordinate ideal powers enter in recovering $\sum Av_i$, and the extra ideal supplies the strict surplus. This is the source of the saving over the Siegel scale.

**5. Fix short rows and digits.** Put $M=R^2$. Take $\vartheta$ a power of a prime avoiding $N_{K/\mathbb Q}D$ with $H/K_d\le\log\vartheta\le H/K_d+4\log H$. Indeed $w(D)<R$ since $(E+7)A\sum w(\lambda_i)<7uA$, and the number of possible excluded primes is $\le dRH/\log2$. There are more primes up to $4H^2$ by the central binomial lower bound for $\pi(x)$, namely $\binom{2m}{m}\ge4^m/(2m+1)$ and each prime contributes a factor $\le2m$. Take the first suitable power of such a prime. Put $t=\vartheta^{K_d M}$ and let $z=(x^b)_{|b|\le L}$, reusing $b$ now as a multi-index. In integral basis coordinates take
\[
                     \Lambda=\mathcal O D z+t\mathcal O^l .
\]
Every dual vector is $a/t$ for an integral coordinate vector $a$. With $\xi_b$ the corresponding trace-dual coefficients of $a$, testing all $\mathcal O$ multiples gives $D\sum \xi_b x^b\in t\mathcal O^\vee$. Multiplying by $\Delta_K$ clears the codifferent and $D$ is invertible modulo $t$. For $0<\|a\|_\infty<e^{3cH}$ the nonzero polynomial with coefficients $\Delta_K\xi_b$ has log house $\le4cH$ by the basis bounds. Its value belongs to $t\mathcal O$ and has all absolute values $<t$ since $M\gg L$, forcing zero by the norm, contrary to avoidance.

In dimension $dl$, Euclidean minima transference thus gives $dl$ independent rows with coordinate maximum $\le t e^{-2cH}$. For example the two second theorems give loss $\le(dl)^{dl}$ using the inscribed cube and the dual lower inequalities. Take $l$ rows independent over $K$. For each record
\[
                v_b=u'Dx^b+t w'_b,\qquad u'\text{ reduced modulo }t\mathcal O .
\]
The maximum coordinate log divided by $H$ of $v_b$ is $\le M-3c/2$ since $4K_d M\log H/H<c/2$. Coordinates of $u'$ cost $\le M+c/2$, those of $w'_b$ cost $<3R+4L$ by the displayed equality. Include the entries $g_j,x_i,y_j,\lambda_i,h_i,q,q',D_g,D,u',v_b,w'_b$. Use at most $R^{12}$ integer coordinates, each of log size $\le R^{10}H$. Sign is allowed in digits. An entry of coordinate log $\le hH$ requires at most $K_d h+2$ digits, including zero, so $f_{\rm lab}\le K_d^2$ variables suffice. The degree after digit substitution of $d_0$ in ordinary variables is at most
\[
                    K_d(D_n+c/10)+10EA .
\]
Indeed all four $g_j$ have $w(g_j)-v(g_j)\le J_K/H$ and the inverse basis loss is exponentially smaller than $c/(100 EA)$. This degree comparison requires much finer precision than (11). In (10) the rounding and basis losses are bounded by $R^{10}P$ in scalar degree: before digits the counts are bounded by $3A(2E+20)+10EA+100$ in units $P$ for the inversions, the substitutions in the discrepancies and the clearing factors, each digit rounding costing at most two. Thus (11) gives $\deg l_\alpha\le K_d(D_n-2)P$.

**6. Fix probes over the integers.** Define
\[
 C=R^{200},\quad C_*=C+4,\quad \delta=R^{-40},\quad
 \rho=\zeta=R^{-400},\quad D_0=d(M+D_n),\quad d_a=D_0-\delta/2,\quad d_b=C .
\]
Fix the ordinary integer polynomial $m_0(U)=t(U)^d N_{K/\mathbb Q}(d_0(U))$, taking the norm by the multiplication determinant **before** reduction. At target $z_*$ we have $\log|m_0(z_*)|\ge D_0H$ and $\deg m_0\le K_d(C-1)$. Put $Q=K_d^2$, $n=K_d^{20}$, $H_o=(C+1)H$, $T=\lceil H_o\rceil$, $J=\lfloor\rho T\rfloor$, $j_0=\lfloor J/2\rfloor$. In V:1540–1563,1896–1898 the transport $L_0=256$, $W_0=120$, $U_s=393216$, and the reciprocal transport parameters $\gamma^{-1},a^{-1},\beta^{-1}$ there are bounded by $R^{202},R^{604},R^{605}$ respectively. Thus $C_{\rm dim}<R^{73000}$ by $120\cdot607<73000$ and $\kappa,C_{\rm mask}<R^{620}$ using $r_0(\kappa+1)/\lambda$. Choose $M_{\rm thr}=R^{100000}$. V:2795–2814 requires **strictly** $B>M_{\rm thr}^{1000}$, satisfied here. Also $K_d>2^{B^4}$, $Q^2\mid n$, $n>K_d$ and $H_o>2^{X^2}$.

Use V:3957–3999 with $h_a=1,h_b=m_0^{T-2J}$ and rows $h_\bullet(Z') (Z')^I$ through $|I|\le\lceil K_d d_\bullet T\rceil+J-\deg h_\bullet$ in separate blocks. The full columns are the ordinary Taylor coefficients at a label through $J$. At target restrict to $j_0$ to give $S_1,S_2$, full column rank by translation and invertibility of the multipliers there. For $r'$ total rows and $d'$ restricted columns, counting monomials gives $r'\le2(K_d^2T+1)^{K_d^2}$ and $r'/d'\le2(3K_d^2/\rho)^{K_d^2}$, so $\log r'\le H_o$, $\log(r'/d')\le n$.

Expansion over embeddings bounds $\log\|m_0\|_1\le10^3dEA(\log K_d+R+e^{-400.5X}H)$, since the coefficient sources are the integral basis and the number of digits, with $t$ a monomial. Hence by the binomial theorem the full block log norm at $z$ is bounded by
\[
 T(K_d d_\bullet+1)\log^+\|z\|_\infty+
               T(K_d^5+e^{-399X}H).
\]
At target this is $\le T(d_\bullet+2/K_d)H$ using the digit bound $\log\vartheta$. Every restricted entry of the second block is divisible by $m_0(z_*)^{T-3J}$. Taking the first at infinity and the second at finite places gives the required product saving from $(1-3\rho)D_0-d_a-2/K_d\ge(C+1)\zeta$.

Choose $\lceil e^{901X}\rceil$ simulation primes with $e^{-400X}H_o\le\log\ell\le e^{-399X}H_o$ avoiding the four generator norms. There are more than $e^{1000X}$ disjoint dyadic intervals, each with a prime, and fewer than $e^{410X}$ exclusions by the lower log bound. For each lift in basis coordinates modulo $\ell^8$, taking small residues for $g_j$ first. Choose each $x_i$ a multiple of $(\prod g_j)^E$ by lifting the quotient modulo $\ell^8$ where the product is invertible. The sum is automatically a multiple of $g_*^E$. Compute all $y_j$ exactly, lift $\lambda_i$ and compute $h_i$. Lift $q,q'$ and then compute $D_g,D$. Lift $\vartheta,u',w'_b$ and compute the $v_b$. Higher digits take small residues, with the units digit adjusted for the exact entry. This works even for a zero target coordinate and leaves every digit congruent. No helper gcd or rank assumption is needed.

In units $\log\ell$ the basis and structure constants cost $\le1$, lifts of $g_j$ cost $\le15$, those of $x_i$ cost $\le100E$, and the quotients and $h_i$ cost $\le R^2$ using the norm inverse bound. The corrected $D$ costs $\le R^3$ and the rows $\le K_d^2$ including $t$. Thus the digit correction costs $\le K_d^{20}$ since lengths are $\le K_d R^{11}$. Multiply the full block difference at the helper by the matrix with entries $\binom{I}{\alpha}(z_*-z_\ell)^{I-\alpha}$ for $I\ge\alpha$, zero otherwise, reduced to least residues modulo $\ell^{\lfloor e^{-10X}T\rfloor}$ ($|I|\le J$, $|\alpha|\le j_0$). The missing Taylor terms have valuation at least $8(J+1-j_0)$ by V:4090–4113. The log matrix bound for this product is $\le K_d^{30}T\log\ell$ from the full block bound and column count. Thus the helper size ceilings $e^{-390X}H_o$ and $e^{-150X}TH_o$ hold. This completes all integer choices.

**7. Correct each embedding separately.** Take arbitrarily large primes $p\equiv1\bmod4$ splitting completely in the normal closure of $K$, avoiding the finitely many target norms and the selected determinant. Existence follows by applying Schur's theorem to a primitive element of that normal closure composited with $\mathbb Q(i)$, away from the discriminant and index. Each of the $d$ maps into $\mathbb F_p$ lifts to $\mathbb Z/p^8=W_8(\mathbb F_p)$. This is why the integer Taylor labels work. An arbitrary residue field would not justify copying scalars.

For each embedding use (10). If some $l_\alpha$ is nonzero at target, take $t l_\alpha,t d_0 L_\alpha$ as the two sides, ordinary factors at $U$. Otherwise let $\nu_b$ be the coefficients of $B_{\rm el}$ padded to length $l$. Pick one of the already fixed rows with $V'=\sum\nu_b v_b(U)$ nonzero at target. Such a row exists by the surviving determinant. For $W'=\sum\nu_b w'_b(U)$ the row equations and elimination give
\[
 d_0 V'-t d_0 W'\equiv\sum_\alpha T_\alpha l_\alpha,\qquad
 T_\alpha=d_0(U)u'(U)R_\alpha(x(Z)).
\]
Split $T_\alpha=A_\alpha+t C_\alpha$ by the base-slot exponent of $\vartheta$ below or above $K_d MP$. The complementary positive slots of $\vartheta$ cost $\le7LP$ by energy. With $\vartheta$ fixed the other digits enter $x$ linearly, costing $\le LP$, and $d_0u'$ costs $\le(5EA+1)P$ in these digits. Hence $\deg A_\alpha\le(K_d M+R^3)P$. The corrected pair is
\[
        d_0 V'-\sum_\alpha A_\alpha l_\alpha,\qquad
        t d_0\left(W'+\sum_\alpha C_\alpha L_\alpha\right).
\]
The common value is nonzero. The first degree is at most $K_d(M+D_n-c)P$ using the short-row saving $3c/2$, the $c/10$ balance cost, $K_dc/10>10EA+2$, and (11). The same bound holds in the direct case. On both sides before digits the ordinary substitutions and extractions cost $<R^{10}P$ apart from powers of the base slot. W:878–926 preserves energy under digit substitution and ring powers. The extra Teichmüller factors use only base slots, truncation removes monomials, and the nilpotent polynomial is a sum of at most eight products in each slot expression. Thus energy is $\le R^{80}P$ and degree $\le K_d R^{80}P$ even including $t$ and the degree of the digit substitutions. In particular no multiple of $K_d$ entered the energy estimate.

Multiply the respective sides over **all** embeddings. The resulting $F_a,F_b$ agree on jets through $P/2$ with nonzero common target. Both have degree $\le CK_d P$ and energy $\le CP$, with $\deg F_a\le K_d(D_0-\delta)P$ and $m_0(U)\mid F_b$. This is a product of corrected identities. Taking the best label separately at different places would not give this conclusion.

**8. Pair the Taylor blocks.** Raise $F_b$ to $T$ and take on the low side its expansion around $F_a$ through $\lfloor2\rho T\rfloor$ powers of the difference. Index $>P/2$ gives agreement through $\rho TP$, with degree $\le K_d d_a TP$ on the low side because $2\rho C<\delta/2$. After extracting $m_0(U)^T$ on the high side, divide each remaining base exponent by $P$ with remainder. The residual Witt degree is bounded by $CTP+f_{\rm lab}(P-1)\le(C+1)TP$ by energy. Taylor-expand the ordinary factors in $U$ about $Z'$ through $2J$. Only $J$ increments of weight $P$ and $J$ ordinary increments can survive on the product jets. Thus the ordinary degrees are $\le K_d d_\bullet T$, Witt degrees $\le(C+2)TP$ and $h_b$ still divides the high expression (V:4213–4269). V:4149–4162 supplies certificates over $\mathbb F_p$ of degree at most $C_*TP$. These four conditions contradict V:1345–1409. This would finish the ternary implication at its own entrance cost.

**Controls and scope.** For coprime $1\le a<b$, $k\ge6$, $2|t|\le ab^{k-1}$ the [labelled word calculation](astra63_w20_common_theory_of_integers_unification.md#L61-L90) gives
\[
  D_k=\max(|ta^{-k}|_b,|tb^{-k}|_a)\ \le L_k\le
         \max(D_k,\lceil(b-1)/(2k)\rceil)
\]
with least absolute residues and zero modulo 1. A signed replacement first sums coefficients on words of equal weight. On these sums the entire primitive kernel is generated by $b e_i-a e_{i+1}$: reduce the first position modulo $b$, subtract, divide the evaluation by $b$, and iterate. Thus equal primitive evaluations yield one condition, regardless of signs. The trace-lattice step instead requires a nonvanishing determinant.

The test $2(1+\sqrt2)^N,3,-2(1+\sqrt2)^N-3$ has $F=0$ and the tiny relation $X_1+X_2+X_3$. It cannot test a claimed *lower* price for ternary relations. No uniform assertion on the third entry's perfect-power factors is needed or inferred. The first entry has norm $\pm4$ but unbounded house, which tests the use of anisotropic balancing. On the [binary version](fable52_bedrock_w20_4h_cycle2_reassessment_and_ee_metareview.md#L249-L259) the Gelfond floor $H/(7u^2)>4cH$ holds for every admissible point. A successful binary analogue of the contradiction argument would force nonexistence of such points. It cannot produce a cheap relation on an exhibited admissible pair.

Even the minimum $u=2^{64}$ makes $H>2^{X^3}$ with $X=B\,2^{20B^5}$. In the rational connected case $n=0$ the printed coefficient in the height threshold is $2^{128^{79}2^7 2^7}=2^{2^{567}}$. Already $\log_2 X>2^{567}$, and $4cH$ grows without bound while the printed normal limit stays $1024$. At the threshold itself an ideal-to-jet argument would need to reduce the log entrance from $(\log2)X^3$ to $2^{567}\log2$ for the multiplier of the arithmetic input, as well as control degree one. Section 1.3 shows why a gain in just one of these prices is insufficient.

### 2.2 What a Row 39 comparison must still pay

[implication | unchecked | class] **Partial transfer only.** V:182–220,252–296 fixes the degree, presentations and exclusions, then searches for equations and an additive constant. Prescribing zero can enlarge the cut. [Row 39](../../statements_only/statements_only/VojtaConjecture.lean#L294-L386) instead quantifies over *every* admissible datum, the three local heights, any certified modulus and all place sets. Its [bounded polynomials](../../statements_only/statements_only/VojtaConjecture.lean#L22-L28) obey both $\deg\le e$ and coefficient sum $\le2^e$. Their pullbacks to the atlas, the chart complements, the specified supports and the nonunit locus of the first big section determine the cut. With
\[
 G(g)=T_5(10^{16}(g+1)^5),\qquad
 T(g,j)=T_3((j+2)^{2^{2\cdot10^{15}(g+1)^5}})
\]
the modulus tests the charts at $G(g)!$. The cut index is $\max(G(g),B)$, with $B=T(g+r[k:\mathbb Q],\lfloor\epsilon^{-1}\rfloor)$ in bounded degree and $B=T(g,\lfloor\epsilon^{-1}\rfloor)$ otherwise. Write $d=[F:\mathbb Q]$ and $W=(8+\epsilon)\log N+2(\log2+\sum_{v\in S}\log Nv)$ using the archive place convention. The requested errors are $\delta_F+B+W$ and $2^B(B+W)\log(2d)^B(1+\delta_F)$ respectively. The separate qualitative conjunction still needs a cut shared across place sets and Weil functions. An arbitrary search output has no such size estimate just from computability.

For the varying-degree obstruction, use [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality] *lines 263–298* *(pinned Tier-1 external import)*. Specialize extension and base both to the point field with cap one. The relative charge vanishes. After fixing a common model, subtract the truncated count and error height and divide the positive excess by $1+\delta_F$. The comparison gives $Y\le C_u d^u$ on a shared cut for every $u>0$.

There is an exact rate test on that cut. For fixed $b\ge0$, a bound $Y\le C\log(2d)^b$ is equivalent up to fixed constants to
\[
                  \sup_{0<u\le1}u^b\sup_P Y(P)d(P)^{-u}<\infty.          \tag{13}
\]
Indeed take $u=1/\log(2d)$ for $d\ge2$, and $u=1$ otherwise. In reverse maximize $x^b e^{-x}$ with $x=u\log(2d)$ and use $2^u\le2$. For $b=0$ take the maximum to be one. The abstract sequence $Y=\exp(\sqrt{\log d})$ passes every fixed-$u$ test by $\sqrt y-uy\le1/(4u)$ and fails every fixed polylog. Thus the missing input is quantitative uniformity of the *best* constants on a shared cut, plus effective atlas conversion, prices for that cut and the modulus. This sequence is no geometric counterexample. The same distinction prevents using EV0 to assert the numerical price in (7).

### 2.3 What the comparisons can transport on Wall 3

[implication | unchecked | class] The A.1 input is a tensor over a number field with a specified placement and norm at every place. For each of the following, a common nonzero tensor would permit summation of its local norm gaps. H.1 needs a weight-zero variation and its own asymptotic hypotheses in addition.

* On $X^6$, the Hodge variation of the surface has weight one. Endomorphism tensors can have weight zero, but their distances do not recover the Kummer class of a moving point. At a compact good fibre there need be no boundary inertia at all. The quantity used in (6) is the **point-field** different. Even on this same fibre torsion has zero canonical height. If $r=1$ or the different is small, (6) has no conclusion. At $\eta=1/100$ it gives $m/H\ge 10^{-8}2^{-42}$ with the stated different. A remaining test is a lower bound on the determinant contribution from archimedean evaluations or another point-dependent contribution where this finite collision sum is small.
* In the cubic problem the evaluation tensor on products of Legendre curves is natural. A.1 alone does not pay for the chosen integral generator, the single discriminant of the common field, or the degree of the exceptional equation. Those are the separate steps in (7)–(9). Even a displacement comparison for a family of elliptic periods would need a uniform slice-degree bound or a direct estimate for the evaluation rank. A concrete sufficient test at the printed coefficient is that, for each fixed projection in §1.6, at most $\lfloor e^{-41000}C(8,3)^2\rfloor-1$ nonzero-trace offsets can occur above the large-$D$ cutoff. This would substitute directly for the solver degree.
* For sums and products the matrix comparison surviving over function fields cannot force bit recovery in (12). H.1 is a characteristic-zero input but supplies no variation encoding the residue fibres of arbitrary finite sets. Section 1.7 uses the injection of the prime ring and strictly ordered reduction of *equal integer sums*. The control over the finite constant field shows exactly why this step does not transfer. There is no reduction here from arbitrary sets in bounded-degree fields to such ordered cubes.

## 3. HUNCHES & UNEXPLORED BRIDGES

### 3.1 Decision table for the common-theory question

The separation between columns matters. Column A names reusable mathematical operations, some available only as CONDITIONAL-PREPRINT. Column B gives a scoped obstruction or an absent output. Column C gives a prospective lemma or a completed restricted result, with its status.

|Test|A. Reusable operation|B. Ceiling of the tested inference|C. Independent target|
|---|---|---|---|
|02|T §9 absolute propagation and §15 exact history recovery. W slot energy. V one-target simulations.|Equation (1) forces four levels for the retained scalar exclusion. Removing public slack cannot fix it.|Open. Price joint rank of marked constraints at $\ln H\le 2^{12n+91}$ without paying the current single-label exponential.|
|18, connected circuit|V invariant derivatives and triangular Taylor translation. W substitution preserves energy.|A quadratic can be free at arbitrarily expensive linear height. D14 starts above the printed multiplier.|Open. Force a rank drop on **linear** evaluations, or a second relation independent modulo the known conic or torus ideal with a priced resultant.|
|Ternary mark|V obstruction and pairing after taking corrected products over all embeddings.|A generator cannot be inferred from ideal divisibility. The wide shell exhausts the proved margin.|Conditional. Common ideal correction, separate balancing on the low side, and (11). Prove the specific fixed-label obstruction without V.|
|39|EV0 integer intercept and the unbounded-degree comparison on a common cut.|No prescribed equation budget or control of $u^b C_u$ from pointwise existence.|Open. Establish (13) on the archive cut with the printed modulus and constants.|
|04, 10, 20|E support and prime tail. A.1(1)–(3) global comparison.|A multiple top zero admits signed constituents. Fixed observations miss compensated poles.|Open. Prove (5b) for the two faithful doublets first. Equations (3), (5a) compute the orientation and diagonal separately.|
|25|A common evaluation tensor, local comparison, exact unit minimum.|Ambient bigness and moduli ramification do not see a prescribed moving point.|Paper proof under the good-prime different hypothesis, (6). Open for low ramification.|
|09|One-hit truncated counts over one common field.|Solver termination supplies no printed slice-degree price.|Paper implication (7) with 61 factors. Seek an interpolation determinant excluding grids beyond the stated size.|
|19|Simultaneous local data with fixed labels.|Matrix comparisons valid over finite constant fields cannot imply expansion.|Paper bound (12) on an ordered class. Open to recover many summands in arbitrary sets with bounded total residue loss.|

### 3.2 A common mathematical question with three distinct tests

[conjecture | unchecked | class] **HUNCH.** Retain the entire evaluation map on integral coefficients until after the target is specified. There is a common finite inequality behind several of the calculations. Let $U$ be a rank $r$ hermitian lattice over a number field, $\varphi:U\to\bigoplus_{i=1}^r L_i$ an integral generically invertible map to metrized lines. For normalized degrees, with $D_{\rm fin}$ the normalized log norm of the cokernel, the determinant product formula reads
\[
 D_{\rm fin}+\widehat{\deg}U
       =\sum_i\widehat{\deg} L_i+
          \operatorname{mean}_\sigma\log\|\wedge^r\varphi_\sigma\|.       \tag{14}
\]
This identity follows by evaluating the determinant section of $(\det U)^\vee\otimes\bigotimes L_i$. Its utility depends on **which** nonzero minor survives globally. Pointwise selection of different minors at different embeddings has no such identity. In (6) a progression supplies a globally independent set and the formal difference powers force the local length. In (10) a trace-dual lower bound supplies the independent rows and the norm taken *after* correction produces one integer polynomial.

For (5c) use the finite matrix $M$ whose rows are successive intervals between the endpoints $\log m-\Delta,\log m$, weighted by the square roots of their lengths, with a one in column $m$ before weighting exactly on $(\log m-\Delta,\log m)$. Then (5c) concerns $\|M\tilde c\|_2^2/\Delta^2$. Every nonempty column has consecutive ones before weighting. Row differencing converts the unweighted matrix to an incidence matrix of directed intervals, after adjoining a final zero row. This elementary integral structure suggests searching for short combinations in the kernel of a **coarsened** matrix. It is essential to bound the error at the discarded endpoints. A precise sufficient test is to partition the log axis into cells of width $\delta<\Delta$, write $b_I=\sum_{\log m\in I}\tilde c_m$, $a_I=\sum_{\log m\in I}|\tilde c_m|$, and prove along a subsequence
\[
 \sqrt{\Delta(\lceil\Delta/\delta\rceil+1)\sum_I|b_I|^2}
             +2\sqrt{\delta\sum_I a_I^2}<(\sqrt{9/20}-\epsilon_0)\Delta .
\]
Indeed replace each location by its left cell endpoint. At most $\lceil\Delta/\delta\rceil+1$ collapsed intervals overlap. The discrepancy consists of two endpoint pieces each bounded in norm by $(\delta\sum a_I^2)^{1/2}$ by disjointness within that family. This gives (5c). Section 4 proves this particular sufficient condition unattainable, even for genuine nontrivial one-dimensional characters.

The common direction suggested by these tests is to bound evaluation rank, integral vanishing and signed cancellation using the same labels. The finite determinant identity and the analytic Gram upper bound are different claims. No theorem identifying them, or covering all 41 archive statements, has been established.

A surviving question is whether one can bound *signed* endpoint sums on a fixed mesh. For a cell $I$ write $B_I(y)$ for its partial coefficient sum up to relative position $y\in[0,\delta]$. Replace $\delta\sum a_I^2$ in the last display by $\sum_I\int_0^\delta|b_I-B_I(y)|^2\,dy$. The same two endpoint translations prove sufficiency without the absolute-value obstruction below. Prove or disprove it first for the ordinary nontrivial quadratic Dirichlet character of conductor five. This serviceable control has no poles, admits exact local signs and does not need Artin holomorphy as an assumption. It is a test of this stronger sufficient condition, not an equivalence.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**Absolute endpoint costs.** [counterexample | unchecked | class] The sufficient cell test of §3.2 with $a_I$ cannot hold for any fixed nonzero finite-image character over $\mathbb Q$ with nonzero trace on some class. Fix $T$ and let $k$ tend to infinity. For primes $e^{10k}<p\le2e^{10k}$ in that class, $|c_p|=|\chi({\rm Fr}_p)|(p^{-b}-p^{-a})/\sqrt p\gg e^{-5k}$. Chebotarev supplies $\gg e^{10k}/k$ such primes. Their logs meet at most $3/\delta$ cells. Cauchy gives $\delta\sum a_I^2\gg \delta^2 e^{10k}/k^2$, so a bounded endpoint cost forces $\delta\ll k e^{-5k}$. But every prime $e^k<p\le2e^k$ then lies in a cell with no other integer logarithm, since the spacing there is at least $1/(3e^k)$. On that class $|c_p|\gg e^{-k/2}$, so $\sum |b_I|^2\gg1/k$. The square of the first term is $\gg\Delta^2/(k\delta)$, which diverges. This argument works already for the nontrivial quadratic character modulo five. It refutes the **particular two-term upper bound as a route**, not the signed inequality (5c). Both intervals lie far below the Euler cutoff. Allowing the common width to depend on $k$ did not help.

**Other barriers, with their scopes.**

* [counterexample | unchecked | universal] The top-level abc wrapper cannot remove the fourth tower in the retained scalar system. Equation (1) gives real witnesses after optimizing the internal parameters, not failing integer triples. The equality $S^{50}=4n+30$ would already miss the base-three comparison.
* [counterexample | unchecked | class] A uniformly cheap polynomial need not yield a small linear normal. Section 1.3 supplies both the primitive norm lower bound and a fixed quadratic on the connected circuit. This does not contradict Row 18 or assert the D14 hypotheses on all these triples.
* [counterexample | unchecked | class] The wider shell in (11) defeats that particular upper estimate. It is no lower bound on the true jet cost. Likewise the binary lower bound says nothing about existence of admissible pairs.
* [counterexample | unchecked | class] A signed virtual quotient and the formal cyclic third difference pass critical-line support or pair tests as appropriate and fail the pole criterion. The faithful $2'$ pole is compatible with positive $D_{73}$ in the two test packets. None is an arithmetic counterexample to Artin or Dedekind.
* [counterexample | unchecked | universal] Fixed-$u$ constants do not entail (13). A terminating prescription alone does not bound a slice degree at any given cap. The rate witness applies to the quantifiers, not to actual Vojta heights.
* [counterexample | unchecked | class] Ordered integer residue control in (12) can hold even when reduction to a finite constant field destroys the sumset conclusion. This identifies an indispensable hypothesis of the proof.

**Proposed register row for the integrator.** The requested output scope leaves the shared register untouched.

|Source|Claim|Status|Witness and scope|
|---|---|---|---|
|Track 1 seat 2 §§1.3, 3.2, 4|Cheap nonlinear relation implies a printed linear normal. Absolute endpoint control in (5c).|REFUTED, paper, unchecked|Connected $(a^2,ab,b(a+b))$ has a fixed quadratic and primitive price $\ge\max(a,b)$. Log primes around $10k$ force cell width $\ll k e^{-5k}$ and logs around $k$ then force divergent cost. Retain signed endpoints.|

## 5. DO-NOT-REDO & KILL CRITERIA

1. **If** abc keeps the same one-label separation test and $\epsilon\log s\ge40$, **then** stop optimizing the wrapper. The relevant object is the rank of simultaneous vanishing constraints.
2. **If** a rank-three specialization gives only the conic equation or the four-phase test only its torus equation, **then** demand independence modulo that ideal before using elimination. Do not substitute the split coloop. If a Witt proof needs a small principal generator, a prime-dependent integer label, or a short vector multiplied by the full unit-clearing denominator, discard that step.
3. **If** a proposed Euler inequality passes the negative triplet germ or the negative primitive cyclic germ, **then** it does not certify the desired orientation. If it uses the absolute endpoint allowance of §3.2, reject it even on the quadratic control. Do not add more fixed smooth measurements or static order squares.
4. **If** the point-field different is below the threshold, **then** do not quote (6). A moduli-only bound, a determinant normalized as $36h^4$ at every point, or ambient relative bigness does not fill the gap. A simple fibre and a preserved point field are essential.
5. **If** the tuple cost is paid per factor or the discriminant omits index primes, **then** (9) has lost its justification. If no numerical slice bound is supplied, retain the free constant. If a proposed sum-product reduction works unchanged after the constant-field specialization of §1.7, reject it.
6. **If** a claimed common principle gives no witness for the individual printed prices or no signed analytic estimate, **then** record the separate implications only. Gate C and Gate D stay unchanged.

**Verification boundary.** All new paper results await independent review. The first review priority is (6), specifically the unit argument, determinant slope and the normalized different in wild residue characteristic. The next mathematical test is the signed cell estimate on the conductor-five control in §3.2. The worker ran the checker and is the execution site for the three-path preflight. The self-digest below is SHA-256 of the report with its own 64 hexadecimal digits replaced by 64 zeros. The preflight gives the ordinary full-file digest.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] On the specified simple QM surfaces, every nontorsion Q with r>1 and G/(r-1)-log 2 >= eta H for 0<eta<=1 has m(Q) >= 2^-42 eta^4 H. Under ERH and the stated prime sums the two-shift Euler mass detects every pole. Equations (1), (7), (12) price the retained scalar exclusion, EV0 grid and ordered cubes. EXACT-COMPUTED 10872 checks and 58/58 mutations rejected."
  open_assumptions: "CONDITIONAL-PREPRINT ternary implication needs V obstruction, thresholds, elimination and pairing plus W substitution. Open signed product estimate (5c), printed cut prices in Rows 09 and 39, cheap linear normals, low-ramification points and unrestricted expansion."
  hunches: "Use a common surviving evaluation minor at every place. For the Euler Gram matrix test the signed within-cell endpoint bound of section 3.2."
  refuted: "The absolute endpoint upper bound cannot meet (5c) even for a genuine quadratic character. A fixed conic relation cannot impose the printed linear price. The negative doublet of the displayed spin packet contributes with other coordinates to positive D73 spin order."
  do_not_redo: "If the one-label cost remains, stop wrapper optimization. Reject static local signs, unsigned cell endpoints, unpriced exceptional degrees and the use of moduli ramification in place of point-field collisions."
  gate_c_delta: "0/6. Gate C stays 1/6 kernel and 3/41 paper. Gate D stays 0/6 and 0/41."
  research_leverage: "HIGH — Numerical ramified gap on the compact simple QM family, exact pole mass, and a connected circuit separating nonlinear from linear extraction."
  audit_needed: "Check section 1.5 determinant, period normalization and wild different first. Then (11) with the trace lattice, the EV0 spread and the Euler diagonal and short-interval threshold."
  next_attack: "Test the signed endpoint estimate of section 3.2 for the nontrivial quadratic character of conductor five."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_track1_atg_core_dissection_and_3wall_engine.md 286959e9661556075d2b7585839114be05a83ed54c11513adf6bbb8a2bbbe9d0"
    verifier: "attacks/checks/astra63_w20_track1_atg_core_dissection_and_3wall_engine_check.py fffd31dbea73b12e2316b4ad2afefce562c1e1f84383a7239a3c88f2e83fdf34"
    inbox: "wiki/inbox/20261213-095500_astra63-w20_track1-atg-dissection-3wall_71a2.md 822abd1374dd884fa6fd2ccf1194b1021faaa783756d25269e82f4f707fc4d3b"
```
