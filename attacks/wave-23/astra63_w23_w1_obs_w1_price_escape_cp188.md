# Wall 1 · OBS-W1-PRICE · A sharp bound on simultaneous contact orders

**Decision.** For a fixed homogeneous tensor polynomial of degree $D$, the limiting local approximation orders per unit of depth sum to at most $D$ across distinct marks. The same bound governs uniform savings at infinity. This holds on arbitrary finite planar layouts even for independently chosen local approximants on the arithmetic grids below. The diagonal construction attains the bound. At the Row 02 slope, the proposed direct replacement for the Witt contacts already fails at order five for $n=0$ and four for every $n\ge1$.
**Limit.** One lineage [unchecked]. Paper proofs, `exec: false`. Finite checks separately below. **Gate C +0/6, +0/41. Gate D +0/6, +0/41.** No ABC counterexample or global impossibility claim.
**Pins.** `3fb7819e` for the archive, CPs and `astra63_w23_w1_crossingprice_3pins_lean4341.md` (Pins), `8033e6cd` for Option 2. Verified the comparator and all eight interface SHA-256s against `trusted_imports/MANIFEST.json` and the sorted interface digest `7a74c0a51faa3c806525b0787459d0825ee7d79c636355bc9073a15c0fc1bf42`. CP numbers refer to `attacks/persistent/astra63_wall1_common_theory/CP-W1-*.md`. The local comparator files expose statements with `sorry`. I use the admitted declarations and prior bridge replay, with no new Lean build.

## 1. LOAD-BEARING PROVED

PROVED-FULL on paper under the specified inputs. Independent audit pending.

### A. Which threshold is missing? [equivalence | unchecked | universal] · exec: false

`statements_only/statements_only/EffectiveABC.lean` is absent. Row 02 is `AbcInequalityRationals.lean:15–18,28–30,40–49` in that directory. EA denotes `trusted_imports/openai_math_0a7d702b/ComparatorChallenges/EffectiveABC.lean:11–31,38–63,79–92`.
[trusted_external_import | openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1 | OAI.NumberTheory.ABC.Effective.optimal_multiplier]
[trusted_external_import | openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1 | OAI.NumberTheory.ABC.Effective.log_radical_bound]

Use $T_0(t)=t,\ T_{j+1}(t)=2^{T_j(t)}$, natural logs, $a,b>0$ coprime, $c=a+b$, $H=\log c$, $R=\log Q$, $Q=\operatorname{rad}(abc)$. For every integer $n\ge0$, write $\delta=1/(n+1)$, $L_n=(\log2)T_2(12n+90)$. Both tests use the same prime product and admissibility conditions. By leastness, the test is exactly
$$\mathrm{optimum}(\delta)\le T_3(12n+90)\quad\Longleftrightarrow\quad
 H-(1+\delta)R\le L_n\ \text{on every such triple}.$$
EA's cutoff is $3^{U_{64000(n+3)}}$, $U_j=T_2(3\cdot2^{50j})$. Using its log theorem directly with $\eta=1/(n+2)$ for $n>0$, or $64000/128001$ for $n=0$, leaves only
$$L_n<H<U_{j_*},\qquad R<\frac{n+1}{n+2}(H-L_n),\qquad j_*=\max(128001,64000(n+2)).$$
Row 02 excludes exactly such triples. For any real exponent increment $\delta>0$, qualitative ABC with a free multiplier, including `ABC-QUAL-FREY` on $16\mid abc$, already follows for Gate C by taking any $0<\eta<\min(1/2,\delta/(1+\delta))$ and paying $e^{U_{\lceil64000/\eta\rceil}}$ below threshold.

**Exact size of the scalar relaxation.** Over real $H>0,R\ge0$ satisfying all EA log bounds, the supremum of $H-(1+\delta)R$ is $U_{128001}$ at $n=0$ and $U_{j_*}/((j_*-1)(n+1))$ otherwise (cf. `attacks/wave-20/fable52_bedrock_w20_hostile_audit_openai_math_382_383.md:664–681`). Indeed positive excess requires $\beta=1-R/H>1/(n+2)$. Then $H<U_j$, $j=\max(128001,\lceil64000/\beta\rceil)$, using $\eta=\beta$ below $1/2$ and $\eta=64000/128001$ otherwise. Conversely this excludes all applicable tolerances $\le\beta$. At $n>0$ the last bin approaches $\beta=64000/(j_*-1)$ from below, giving the stated supremum. Earlier bins give at most $U_{j_*-1}$, smaller since $U_j/U_{j-1}>2^j$ and $2^{j_*}>(j_*-1)(n+1)$. At $n=0$ take $R=0$. Both suprema exceed $L_n$.

[trusted_external_import | openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1 | OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exists_price]
**Why 198 does not shrink this relaxation.** Apply the implication with the `W1.crossingPrice` witness over $\mathbb Q(i)$ from `Pins.unified`. At $[a:c]$, marks $X,Y,X-Y$ give exactly $H,R$, $d=1,\Psi(1)=1$, zero log discriminant and mark costs. In 198:33–54 the least $E$ at $\epsilon=1/(n+2)$ is $4n+11$ from $(E-2)\epsilon\ge4+2/E$. The log-height threshold is $T_4(4\cdot6^E)$. In fact for every allowed $E,\epsilon$, choose $\eta=\min(\epsilon,64000/128001)$. Then $\lceil64000/\eta\rceil\le\max(16000E,128001)$ and $U_{\lceil64000/\eta\rceil}<T_4(4\cdot6^E)$ by taking two base-two logs. EA already gives this specialization. The elliptic $T_5(72)$ in 198:156 uses one fixed slope. The compatible cuts of 199:15–32 and the split at $M$ in 200:8–19 change no threshold.

At variable $d$, 188:17–39 and 189:55–78 pay $B\ge W^2$ with jet weight $W\asymp_s u^{s-1}$ at width $u$. **198 already changes this** via 193:24–35,64–73 and 194:8–40. Partial output masks reduce $B$ to order $u^{s+1}\log u$ at fixed $s$, giving $\log\Psi(d)\asymp\log d\,(\log\log\log d/\log\log d)^{1/(s+1)}$ (198:50–61). Both degree factors exceed every fixed polylogarithm. At field degree one even $u=1$ leaves $B\ge s$, $k\ge e^B$, $X>k$, hence the sufficient charge $e^{10000X}>\exp(\exp(s))>L_n$ at $s=6^{4n+11}$. Saving field width alone cannot pay the rational intercept.

### B. A sharp order bound for polynomial tensors [theorem | unchecked | class] · exec: false

Fix **any** number field $K$ and the one price $\mathcal P$ of `Pins.unified` (Pins:11–13,35–47). Use a fixed finite format, a nonempty site superset of half-perimeter $w>0$ by `Pins.cauchy` (enlarge if necessary), and $\mathcal P(0)=-\infty$. Products add prices. Folding $N$ terms costs at most $w\log N$ above their maximum. The trivial valuation and `Pins.joint` allow arbitrary scalar coefficients and permutations of copies within each site. Use $F_v$ equal to the finite entry maximum or infinite Euclidean norm, $n_v=[K_v:\mathbb Q_v]/[K:\mathbb Q]$, and $\operatorname{ord}_v=-\log_p F_v$ over $p$, with order $+\infty$ at zero.

Let $T(X,Y)$ be any nonzero homogeneous tensor polynomial of degree $D\ge1$ over $\mathcal O_K$. Write $h=\sup_{x\in K^2\setminus\{0\}}\mathcal P(T(x))$, finite by folding coefficients. At finitely many distinct projective marks $[A_i]$ choose independent chart pairs $A_i,B_i\in\mathcal O_K^2$. Put
$$T_i(z)=T(A_i+zB_i)=\sum_l B_{il}z^l,\qquad Y_{imj}=[z^j]T_i(z)^{\otimes m},\qquad
 C_i=\sum_{v\mid\infty}n_v\log^+\sum_l F_v(B_{il}).$$
Define $\alpha_i$ as the supremum of $q\ge0$ for which some $\lambda>0$ gives $\mathcal P(Y_{imj})\le m(h-\lambda)$ for all sufficiently large $m$ and every $0\le j<qm$.

At $v\mid p$ and integer depth $k\ge1$, let $S_i(v,k)$ be the supremum of $s\ge0$ such that for some $\delta>0$, for all but finitely many positive integers $u$ prime to $p$, writing $V=T_i(p^ku)$, **arbitrarily large** $m$ admit a tensor $Z$ over $K$ with
$$\mathcal P(Z)\le m(\mathcal P(V)-\delta),\qquad \operatorname{ord}_v(V^{\otimes m}-Z)\ge sm.$$
The gap must be uniform in the units for this rate at this one depth and place. $Z$ can be nonpolynomial and the successful powers can depend on $u$. Then
$$\boxed{\ \sum_i\alpha_i\le D,\qquad
 k\alpha_i\le S_i(v,k)\le k\alpha_i+D\frac{p}{(p-1)^2}+\frac{C_i}{n_v\log p}.\ }\tag{1}$$
Thus both $k\to\infty$ at one place and $p\to\infty$ at fixed depth give $S_i(v,k)/k\to\alpha_i$. The marks may use different primes. The first inequality is sharp.

**Formal bound and attainability.** If cheap initial orders total more than $Dm$, take $Dm+1$ of them in prefixes. They determine every scalar binary form of degree $Dm$ by divisibility by the product of the distinct mark factors to those orders. Interpolate entrywise with the same scalars. Folding gives $mh\le m(h-\lambda)+w\log(Dm+1)$ with the smallest gap, impossible eventually. The identical argument at distinct values shows that for any $\eta>0$ only finitely many projective inputs have price $\le h-\eta$. For $0<q<\alpha_i$ truncate at $j<qm$. Folding loses $O(w\log m)$, the tail has order $\ge kqm$, and outside those finite exceptions one can use $\eta=\lambda/2$. This proves the lower bound, with rate zero automatic by integrality.

**Recovery at one place.** For an integral tensor $Y$ with archimedean positive log sum $\le mC_i$, suppose $\operatorname{ord}_v(Y-Z)\ge mb$ with $n_v b\log p>C_i$. Then
$$\mathcal P(Y)\le\mathcal P(Z)+O_{b,C_i,v,w}(1).$$
Indeed $Z=0$ forces $Y=0$ by the product formula. If $\mathcal P(Z)<\mathcal P(Y)$, fix $C_i/(n_v b\log p)<t<1$. In a new power $l$ of $Y$ take as error the words with at least $tl$ factors $Y-Z$ at $v$. Both letters are integral there. Elsewhere use the whole power as error, including at all remaining places above two and at infinity. The weighted rate is $\le m(C_i-tn_v b\log p)<0$. The remainder costs at most
$l((1-t)\mathcal P(Z)+t\mathcal P(Y)+2w\log2)$ by folding. `W1.Selected` forces the claimed bound with constant $2w\log2/(1-t)$, since a strict per-copy drop for all $l$ is impossible. Hold $m,Y$ fixed in this step (147:32–49).

**From arithmetic approximants back to formal orders.** Fix $i,v,k$ and a successful rate $s$ above the upper bound. Choose $q>\alpha_i$ with $s-kq>D p/(p-1)^2+C_i/(n_v\log p)$. Suppress $i$. We give the details since neither cheap Taylor coefficients nor common successful powers were assumed.

1. For any small $\epsilon>0$, at each good node choose a successful block of length $b$ with $\epsilon\delta b>4w\log2$. Write $V^{\otimes b}=Z+E$. Both are integral at $v$, $\mathcal P(E)\le bh+w\log2$. At $N=lb+r$, $0\le r<b$, retain words with at least $\epsilon l$ copies of $Z$, appending the raw $r$ factors. Price is at most $Nh-\epsilon l\delta b+2lw\log2$. Omitted words have order at least $(1-\epsilon)lbs$. Hence **all** large $N$ work at rate $(1-2\epsilon)s$ with gap $\eta=\epsilon\delta/4$ relative to $h$, simultaneously on any fixed finite grid.

2. Obtain approximants to every Taylor coefficient of $T(z)^{\otimes m}$ in this chart at each node through order $\theta m$ for small $0<\theta<1/2$. In a word with $j\le\theta m$ positive-order slots replace the other $m-j$ raw factors using step 1. Each positive-order letter is integral at $v$ and costs at most $h+w\log(D+1)$ by scalar interpolation. There are at most $\exp(m(H_2(\theta)+\theta\log D))$ words per coefficient by the binomial bound, with $H_2$ binary entropy. Choose $\theta$ so
$w(H_2(\theta)+\theta\log(D(D+1)))<(1-\theta)\eta/2$.
This leaves a uniform positive price gap and order $\ge m(1-\theta)(1-2\epsilon)s$.

3. Take $r>2D/\theta$ consecutive positive $p$-units $u_a$ beyond the exceptions. Set $J=\lceil(Dm+1)/r\rceil$. Hermite-interpolate the scaled polynomial $T(p^k U)^{\otimes m}$ from orders $0,\dots,J-1$ at these units, multiplying input order $j$ by $p^{kj}$. For $P_a=\prod_{b\ne a}(U-u_b)^J$, multiply the local series by $1/P_a$ through order $J-1$, truncate, multiply back by $P_a$, then sum. This is exact on the true data by degree $<rJ$. The inverse loses at most
$$J\sum_{b\ne a}v_p(u_a-u_b)+(J-1)\max_{b\ne a}v_p(u_a-u_b)
 \le J\left(\frac{rp}{(p-1)^2}+\log_p(2r)\right).$$
Indeed the reciprocal series spends at most $J-1$ extra inverse differences. Each residue class of a unit modulo $p^l$ contains at most $\lceil r/\varphi(p^l)\rceil$ nodes, including $a$ in its class. Sum over $l$ and use span $\le2r$.

4. Unscale order $j<qm$ at cost $\le kqm$. Folding $rJ$ terms preserves a positive linear gap. The recovered approximation has order per copy at least
$$(1-\theta)(1-2\epsilon)s-kq-(D+o(1))\left(\frac p{(p-1)^2}+\frac{\log_p(2r)}r\right).$$
Take $\epsilon$ small, then $\theta$ small, then $r$ large, **then** $m$ large. This exceeds $C_i/(n_v\log p)$ by a fixed margin. The true $Y_{imj}$ are integral with archimedean log cost $\le m C_i$ by expansion. Recovery leaves them all strictly cheap at linear scale, contradicting $q>\alpha_i$. This proves (1).

**If the rule covers the full local unit group**, even point-dependent gaps suffice for the upper bound. Assume the same error rate for each $u\in\mathbb Z_p^\times$ with $V$ evaluated in $K_v$, $Z$ still over $K$, and benchmark $h$ in place of $\mathcal P(V)$. For fixed $\epsilon$, choose one large block per unit as in step 1. The error inequality persists on a neighborhood by the ultrametric inequality. Take a finite subcover. On integer nodes step 1 now works with the minimum positive gap of these blocks and steps 2–4 apply unchanged.

**Archimedean and simultaneous version.** Write $c_v=\log^+\sum_l F_v(B_{il})$ at infinity. For rational $0<\rho\le1/2$ define $S_i^\infty(v,\rho)$ as above with real rates $s$, $V=T_i(\rho u)$ on all but finitely many rationals $u\in[1,2]$, and $F_v(V^{\otimes m}-Z)\le e^{-sm}$. Truncation gives $S_i^\infty\ge\alpha_i\log(1/(2\rho))-c_v$. In fact for any finite list of distinct places, choosing one depth per place, with $[x]_+=\max(x,0)$,
$$\boxed{\ \sum_{v\mid p<\infty}n_v\log p\,[S_i(v,k_v)-k_v\alpha_i-Dp/(p-1)^2]_+
+\sum_{v\mid\infty}n_v[S_i^\infty(v,\rho_v)-\alpha_i\log(1/\rho_v)-D\log(6e)]_+\le C_i.\ }\tag{2}$$

To prove this, suppose a finite sum exceeds $C_i$. Keep only positive brackets, choose successful rates giving a strict excess and a common $q>\alpha_i$ close enough. At each finite place steps 1–4 approximate the same $Y_{imj}$ for $j<qm$, retaining the bracket in natural logs up to arbitrarily small losses. At infinity the same construction needs two norm estimates.

* In step 1 $F_v(V)\le e^{c_v}$, $F_v(Z)\le2e^{bc_v}$ since $s>0$. The omitted sum has log norm per factor at most $-s+\epsilon(s+c_v+\log2)+(\log2)/b+o(1)$. Take small $\epsilon$ and large $b$. In step 2 positive Taylor letters cost at most $c_v+D\log2$ in log norm. The counting loss $H_2(\theta)+\theta\log D$ tends to zero, so an arbitrarily small further rate loss suffices.
* In step 3 take $r$ equally spaced rational nodes in $[1,2]$ with spacing $1/r$, translating to miss the exceptions. Then $|P_a(u_a)|^{-1}\le(2er/(r-1))^{(r-1)J}$ by the factorial bound. After factoring this out, every inverse Taylor entry of order $<J$ is bounded by $\binom{rJ}{J}r^J\le(er^2)^J$ by geometric series. Multiplying by $P_a(U)(U-u_a)^l$ for $l<J$ costs at most $3^{rJ}$ in coefficient sum. The number of additions grows polynomially in $m$ for fixed $r$. Since the inputs scale by $\rho^j\le1$, interpolation loses at most $D\log(6e)$ per copy in the successive limits $m\to\infty$ then $r\to\infty$. Unscaling costs at most $q\log(1/\rho)$.

Thus for all large $m$ each chosen place has a cheap $Z_v$ with gap linear in $m$ relative to $mh$ and residual norm $\le e^{-m g_v}$, $\sum n_vg_v>C_i$. Use recovery simultaneously. At infinity the cheap letter has norm $\le2e^{mc_v}$, so the error words in power $l$ cost at most $l[m((1-t)c_v-tg_v)+2\log2]$ in log norm. At finite chosen places the bound is $-lmtg_v$. Elsewhere take the full power as error. Choose $t<1$ sufficiently close to one, then $m$ large, to get negative weighted rate. The same folding estimate forces $\mathcal P(Y_{imj})\le\max_v\mathcal P(Z_v)+O(1)$, again contradicting $q>\alpha_i$. This proves (2) and gives the exact archimedean limiting slope as $\rho\to0$.

### C. What this rules out on the actual marks [implication | unchecked | class] · exec: false

Set $(L_1,L_2,L_3)=(X,Y,X+Y)$ and use charts $(z,1),(1,z),(z-1,1)$, all producing primitive positive sums for $z=p^k u>1$. A uniform gain $\tau_i(k-1)$, $\tau_i\ge0$, for arbitrarily deep contacts forces $\sum\tau_i\le D$ by (1). Even crediting the same slopes for the full archimedean deficits, the total credit at $x_i=a,b,c$ is at most
$$\sum_i\tau_i\big(\log(x_i/\operatorname{rad}x_i)+\log(c/x_i)\big)
=H\sum_i\tau_i-\sum_i\tau_i\log\operatorname{rad}x_i\le DH.$$
For a fixed tensor without a common zero on $x,y\ge0, x+y=1$ at any embedding, compactness gives raw archimedean log norm $DH+O_T(1)$. These credits cannot buy a positive linear surplus over that cost. In particular unit rate at all three marks needs $D\ge3$, while the desired total at a radical deficit is $3H-R$, to be compared with $2H$. This tests the proposed number-field analogue of the Wronskian in `fable52_w23_track2_dreaming_e5r3.md:123,155–165`.

**Even depth-dependent rates cannot earn a linear surplus in this model.** Credit each prime power $p^k\parallel x_i$ at most $S_i(v,k)\log p$ at $v\mid p$. Suppose $a\le b$, swapping the first two charts otherwise. At infinity credit at most $S_1^\infty(v,\min(a/b,1/2))$ measured against $D\log b$ by homogeneity. This tests rates required to work on the indicated grids, regardless of the choice of approximants. By (2) total weighted credit is at most
$$\sum_i\alpha_i\log x_i+\alpha_1\log(c/a)+D\log(6e)+\sum_i C_i+D\sum_{p\mid abc}\frac{p\log p}{(p-1)^2}
\ \le\ H\sum_i\alpha_i+O_T(\log(2+H)).$$
Indeed $p/(p-1)^2\le4/p$. For $p\le N=\max(2,\lceil H\rceil)$ use $\sum_{p\le N}(\log p)/p\le2\log(N!)/N$ by counting multiples. Larger primes contribute at most $3H/N$ before the factor four. Thus the advertised weighted residual log rate is at least $(D-\sum_i\alpha_i)H-O_T(\log(2+H))$. This excludes a uniform saving proportional to $H$ even if the prices, gaps and successful powers of local approximants differ between places. It does not bound extra gains specific to the input or to places outside this accounting.

**Sharp witness.** On two sites at distance one take $T=\operatorname{diag}(X^D,Y^D,(X+Y)^D)$. Here price is log rank by reversible reduction to a wire. For $q<D/3$ the coefficients below $qm$ are supported on words with fewer than $qm/D$ occurrences of the vanishing letter. Their number is exponentially smaller than $3^m$ by the binomial lower-tail bound. Thus all $\alpha_i=D/3$. The same example with a common diagonal tag at every site works at any positive planar width by the exact block law.

**Belyi and power pullbacks.** For a degree-$b$ morphism of projective lines over $K$ represented by two forms with no common zero, composing raises the degree to $bD$. At a $K$-rational preimage of ramification index $e$ the formal $\alpha$ is exactly $e\alpha_i$. Indeed the supremum $h$ is unchanged since the image is infinite and the low-price exceptions are finite. In local coordinates the powered composition is $U(z)^m T_i(z^e V(z))^{\otimes m}$ for unit series $U,V$. New coefficients below order $ej$ use only old orders below $j$. Conversely orders $0,e,\ldots,e(j-1)$ recover those old orders by an invertible triangular matrix. Each direction costs only one folding of $O(m)$ terms for $j=O(m)$. Clear fixed scalar denominators before (1). Each fibre has total multiplicity $b$, so ramification gives no improvement in the sum divided by degree.

**A direct substitute for 196–198.** Test whether one characteristic-zero binary tensor of degree $2A$ could earn the unrounded contact $b_e=A(e-1-e/E)$ per copy at exact depth $e\in[2,2E]$ at each mark, with a uniform price gap over units at each prime in an unbounded set. This targets the numerical weight in the $j'=1$ case of 195:25–42 and 197:21–46. By (1) it requires
$$3(1-1/e-1/E)\le2.$$
For $E=4n+11$ the first violation is $e=5$ at $n=0$ (excess $7/55$), and $e=4$ for $n\ge1$ (excess at least $1/20$). Even allowing degree $(2+1/E^2)A$ cannot cover it. At $n=0,e=4$ the difference is $-1/44$ and the diagonal witness works with a strict gap, since $b_e/(2Ae)=29/88<1/3$. This comparison is scale invariant. The actual chain uses varying characteristic, higher Witt slots and separate representatives on enlarged labels (165:19–44, 198:103–109,142–154). It assumes no uniform binary approximation over $K$.

**Finite obstruction with coefficient costs.** At $E=11,e=5$ let $\mathcal L$ be any finite set of places over $p\ge23$ where this tensor would work on all three grids. Then
$$\frac7{22}A\sum_{v\in\mathcal L}n_v\log p_v\le\sum_i C_i.$$
Indeed the required excess per place after interpolation is at least $3b_5-5(2A)-6Ap/(p-1)^2=A(7/11-6p/(p-1)^2)\ge7A/22$. Sum (2) over the marks. Thus even refitting the tensor for each finite prime list requires a proportional log coefficient cost. Over $\mathbb Q$ a single prime $p\ge23$ with $\log p>22\sum C_i/(7A)$ suffices to force failure on some grid.

### D. A second test without any grid assumption [theorem | unchecked | class] · exec: false

For a single nonzero matrix $M$ of rank $r$ over $K$ on two sites at distance one, even **arbitrary** local approximants have a sharp cost. Select all infinite places, all places above two and all finite places of nonintegrality or with $F_v(\bigwedge^r M)\ne1$. The infimum of $\sum n_v c_v$ over `Selected` approximations (residual norm $\le e^{mc_v}$, some fixed positive per-copy price gap, unbounded common powers) is
$$\boxed{\ \tfrac12\log r+\tfrac1r\sum_v n_v\log F_v(\bigwedge^r M)\ \ge\tfrac12\log r.\ }$$
Here the exterior matrix contains all maximal minors. At a finite place use integral invertible row and column operations to diagonalize, at infinity use singular values. In both cases let $l_j$ be the logs of the $r$ nonzero diagonal sizes. Their sum is the log norm of the exterior matrix (at infinity use its rank one). In a power, all but $O(r^m e^{-c m})$ of the $r^m$ log sizes lie within $m\epsilon$ of $m\bar l$ for each $\epsilon>0$, by the exponential moment bound for independent uniform letters.

A rank $\le r^m e^{-m\gamma}$ approximant cannot remove the typical block. At a finite place error below its smallest diagonal size forces full rank there after row division and reduction. At infinity restrict to the kernel of the approximant on the typical input space, retaining dimension $(1-o(1))r^m$ and Frobenius norm at least the square root of that dimension times $e^{m(\bar l-\epsilon)}$. Conversely keep just the atypically large diagonal entries. Their rank is exponentially smaller, with one gap for the finite list, and error at most $e^{m(\bar l+\epsilon)}$ times $r^{m/2}$ only at infinity. Approximate the two low-rank factors over $K$ by density with arbitrarily small slack. Send $\epsilon$ to zero. The product formula on one nonzero minor proves the inequality. This argument includes matrices chosen separately for every triple.

**Frey and powers.** Put $P=4(a^2+ab+b^2)^3$, $B=27(abc)^2$. The Frey curve $y^2=x(x-a)(x+b)$ has $j/1728=P/B$, with $P-B=((a-b)(2a+b)(a+2b))^2$. Away from $2,3$, at $p^e\parallel abc$, $\operatorname{diag}(P,B,P-B)$ has orders $(0,2e,0)$ for $a\ne b$. Its best local order is $2e/3$, hence $\sum\alpha_i=2$ against degree six. Raising all three entries to the same positive power scales both numbers equally. Arbitrary local basis changes used in computing rank cannot increase this approximation rate in the original norm.

### E. Field degree even without the quadratic budget [theorem | unchecked | class] · exec: false

Take integers $u,M\ge1$ and a common evaluation point in $F^u$, $[F:\mathbb Q]=d$. Require rational polynomials of side degrees $<M$ whose values span $F$ over $\mathbb Q$. This includes constant jets for all integral labels, with reciprocal variables counted. Allow arbitrary sparse supports. In the model charging $M f(u)$, $f\ge1$ nondecreasing, even the values require $d\le M^u$ by dimension. Thus
$$f(u)=e^{cu},\ c>0\quad\Longrightarrow\quad M f(u)\ge \exp(2\sqrt{c\log d}).$$
More generally a polylog charge for all $d$ forces $f$ polynomially bounded. Indeed $M f(u)\le C(1+\log d)^P$ forces $u\gtrsim\log d/\log\log d$. Use $d=\lceil e^{x^2}\rceil$ to bound $f(\lceil x\rceil)$ by a polynomial. This survives dropping $W^2$, the digit exponential, and all coefficient costs as long as even an exponential in the number of variables remains.

**Sharp for this model, including flat jets.** Fix order $s\ge1$. Choose an integral primitive element $\theta$, $l\ge1$, $b=\max(2,\lceil d^{1/l}\rceil)$ and $\xi=(\theta^{b^i})_{0\le i<l}$. The monomials with exponent vectors the $l$ base-$b$ digits of $0,\ldots,d-1$ form a Vandermonde matrix on the conjugate tuples. Let $R_\sigma$ be the resulting cardinal polynomials. With $g(t)=t^s\sum_{j<s}\binom{s+j-1}j(1-t)^j$ put $Q_y=\sum_\sigma\sigma(y)g(R_\sigma)$. This is rational by Galois symmetry, additive in $y$, and equals $y$ modulo order $s$ at $\xi$, since $t^s\mid g$ and $(1-t)^s\mid(1-g)$ by the truncated inverse of $t^s$. Clear denominators for an integral basis by one integer $J>0$. Then $Q_y(X)\cdot(1-(1-JW)^s)$ is integral for all integral $y$ and retains those jets at $(\xi,1/J)$. Thus $u=l+1$, $M\le 2sb+1$. Taking $l=\lceil\sqrt{\log d/c}\rceil$ for $d>1$ matches the exponential lower bound up to a fixed factor. Taking $l=\max(1,\lceil\log_2 d\rceil)$ suffices for polynomial $f$.

For $\theta^d=2$ (Eisenstein) one has $R_\sigma=d^{-1}\sum_{j<d} X^{\mathrm{digits}(j)}(\sigma\theta)^{-j}$ by roots of unity. Its coefficient $\ell^1$ norm is $\le1$ and $2dR_\sigma$ has algebraic integral coefficients. Hence $J=(2d)^{2s-1}$ works and the final log coefficient norm is $\le J_{\rm house}(y)+O_s(\log(2d))$ by the triangle inequality, with $J_{\rm house}$ the positive log house. In general this model omits the heights of generators and denominators. The full transport in 173:8–27, 186:102–111 and 193:24–35 still needs separate estimates.

### F. Missing arithmetic lift on an individual triple [equivalence | unchecked | class] · exec: false

Set $d_i=x_i/\operatorname{rad}(x_i)$, $t=d_1d_2d_3$, and seek an integer row $(x,y)$ independent of $(a,b)$ with
$$d_1\mid x,\quad d_2\mid y,\quad d_3\mid x+y,\qquad |x|/a+|y|/b\le e^{L_n}Q^{1/(n+1)}.$$
The congruences are equivalent to $t\mid ay-bx$ by coprimality and $a\equiv-b\bmod d_3$. Hence the norm is at least $t/(ab)=c/Q$. Conversely solve $ay-bx=t$ by Bézout, shifting by $(a,b)$ so $-1<x/a\le0$. The norm equals $c/Q$ when $c/Q\ge1$ and is below two otherwise. Thus existence with this cap is exactly Row 02. Independence and congruences alone are free. At $5+27=32$ the row $(-2,18)$ has determinant 144 and norm $16/15$, while the zero row fails independence. The matrix has a unit elementary divisor at each prime. For the Bézout row the base carrier $M^{\otimes 2}$ has supremal order $v_p(abc)-1$ at each hit, while §1D leaves infimal total log cost $\log2$. A new input must control the independent row at the printed cap or exploit information absent from this determinant.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**CP-W1-147–150 after Pins.** On the nonempty-site domain I find no remaining interface gap. `Selected` supplies the input to 147:32–47 at the same price. The argument at 148:42–73 still needs the proved prime supply, common rounded wire, integral crops and $S$ fixed before amplification. In 149:36–57 bounded raw lifts pay the leftover letters and the whole auxiliary polygon pays for folding. In 150:29–60 the exterior wire is fixed before the prime limit, endpoint joint maps are legal and the mixed weight halves from $z(1-z)$ with nonnegative weights. Only fixed-size indices move. These are paper deductions, beyond the statement of `Pins.unified`. Use 200:10–17 for 193:128, with no change to the target wire or helper count. See `ACTIVE_ERRATA.md:411,426` and Pins:85–88.

**Open.** An independent proof of the height cap in §1F would settle the rational target. For variable fields §1E still requires a transport whose whole width charge is polynomial. The new paper bounds need independent review of §1B, particularly the order of limits.

**EXACT-COMPUTED** [theorem | unchecked | finite_test] `exec: true`. Ran this block with `python3 -B`. It computes the order-budget differences and retained diagonal ranks at power three, checks all three Frey marks and the prime margin in §1C, inverts confluent sample matrices (four nodes, orders zero and one), and minimizes the row norm in a finite box. The calculations check boundaries only. Neither the asymptotic rates nor the absence of large deficient triples is inferred from them.

```python
from math import comb, gcd
from fractions import Fraction as F
def check(b):
    if not b: raise ValueError("boundary failure")
def v(x,p):
    if not x: raise ValueError("zero order")
    j=0
    while x%p==0: x//=p; j+=1
    return j
for n,e in [(0,4),(0,5),(1,4)]:
    E=4*n+11
    q=F(e-1,e)-F(1,E)
    rank=sum(comb(3,j)*2**(3-j) for j in range(4) if 2*j<3*q)
    print("gap,rank",3*q-2,rank)
    check((3*q>2+F(1,E*E))==(e==5 or n==1))
for a,b,p in [(25,343,5),(25,343,7),(41,80,11)]:
    t=a*b*(a+b); P=4*(a*a+a*b+b*b)**3; Q=27*t*t
    check(gcd(a,b)==1 and t%16==0 and P-Q==((a-b)*(2*a+b)*(a+2*b))**2)
    w=[v(x,p) for x in (P,Q,P-Q)]
    check(w==[0,2*v(t,p),0]); print("Frey",p,w)
for p in [19,23]:
    margin=F(7,11)-F(6*p,(p-1)**2)-F(7,22)
    check((margin>=0)==(p==23)); print("prime margin",p,margin)
for p in [2,3,0]:
    U=[i for i in range(1,10) if i%p][:4] if p else [F(i,4) for i in range(4,8)]
    M=[[F(comb(t,j)*u**(t-j) if t>=j else 0) for t in range(8)]
       for u in U for j in range(2)]
    B=[row+[F(i==j) for j in range(8)] for i,row in enumerate(M)]
    for j in range(8):
        k=next(i for i in range(j,8) if B[i][j])
        B[k],B[j]=B[j],B[k]; B[j]=[x/B[j][j] for x in B[j]]
        for i in range(8):
            if i!=j: B[i]=[x-B[i][j]*y for x,y in zip(B[i],B[j])]
    check(all(sum(M[i][k]*B[k][8+j] for k in range(8))==(i==j)
              for i in range(8) for j in range(8)))
    if not p:
        norm=max(sum(map(abs,row[8:])) for row in B)
        print("arch inverse norm",norm)
        check(norm<=F(4**3,2)**2*comb(8,2)*4**2*3**8)
        continue
    loss=max(v(x.denominator,p) for row in B for x in row[8:])
    cap=max(2*sum(ds)+max(ds) for ds in
            [[v(a-b,p) for a in U if a!=b] for b in U])
    check(loss<=cap); print("Hermite",p,loss,cap)
V=[(x,y) for x in range(-10,11) for y in range(-54,55)
   if y%9==0 and (x+y)%16==0 and 5*y!=27*x]
print(min((F(abs(x),5)+F(abs(y),27),x,y) for x,y in V))
```

Outputs in order were $(-1/44,8),(7/55,20),(1/20,20)$ out of rank 27, Frey orders $(0,4,0),(0,6,0),(0,4,0)$ at $5,7,11$, prime margins $-10/297,4/121$ at $19,23$, inverse losses versus caps $9\le10$ and $3=3$, archimedean inverse maximum row sum $44429656/27$, and $(16/15,-2,18)$. At $d=2,s=2$, the pure-field construction gives $Q_{\sqrt2}=(6X-X^3)/4$ with derivative zero at $\sqrt2$, whereas $X$ misses the flat jet.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH.** Try a common decoder only on the digit labels of the given triple and its simulation lifts. Preserve the separate $c_j^{b_j}$ representatives modulo the contact equations, and pay for the field variables only inside the transport. The test is whether the two exposed alphabets and the congruence error can be bounded independently of those hidden variables. No such cost bound is proved here.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**BARRIER · GAP | cheapest falsifier | escape.** [counterexample | unchecked | class] The direct degree-$2A$ substitution requires more total order than (1). First test $E=11,e=5$ on the three unit grids at one prime above the explicit bound in §1C over $\mathbb Q$. It demands $117A/55$ against $2A$. To escape, couple the places through the actual factorizations or lower the required contact rates by proving a separate archimedean saving. Uniformity at each fixed depth matters. A gap shrinking arbitrarily with the unit, or success confined to deficient triples, is outside (1). The field result charges the displayed cost model only. Neither result refutes the existing Witt construction.

Proposed coordinator row for `attacks/wave-20/ACTIVE_ERRATA.md`

```text
| W23 OBS-W1-PRICE (3fb7819e, 8033e6cd) | Replace Witt contacts by one binary tensor of degree 2A with uniform price gap over units at each prime and depth | BARRIER [unchecked], Gate C/D zero | Sum of asymptotic contact slopes at distinct marks is at most the degree. At E=11 and depth 5 the required sum is 117A/55. At depth 4 diagonal powers work. Triple-dependent lifts and separate Witt representatives remain open routes. | attacks/wave-23/astra63_w23_w1_obs_w1_price_escape_cp188.md §§1B–C |
```

## 5. DO-NOT-REDO & KILL CRITERIA

* If an ordinary binary polynomial proposal exceeds (1), reject it before optimizing its planar layout. If its gap depends on the unit, test uniformity before invoking (1).
* If field labels span degree $d$ and the advertised threshold still pays $M e^{cu}$ for constant $c>0$, stop tuning the monomial set. A fixed polylog requires a different width charge or a different evaluation model.
* If an independent row is obtained using the desired bound on $c/Q$, the height step is circular. Test the actual normalized norm and nonzero determinant together.

### Completion record v2

Hash the UTF-8 report including final LF with just its own digest replaced by 64 zeros. The verifier digest covers the Python block including its last LF, excluding fences.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] For every fixed degree-D binary polynomial tensor over a number field with the Pins laws and Selected, the summed limiting uniform contact rates divided by depth are at most D. Sharp by diagonal powers. Sharp two-site cost and a matching field-width bound in the stated model."
  open_assumptions: "[trusted_external_import | openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1 | OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exists_price] [trusted_external_import | openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1 | OAI.NumberTheory.ABC.Effective.log_radical_bound] [trusted_external_import | openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1 | OAI.NumberTheory.ABC.Effective.optimal_multiplier] Pins replay reused. The triple-specific arithmetic estimate and full field transport at polylog cost remain open."
  hunches: "Restrict decoding to actual labels, hiding field variables inside transport."
  refuted: "A uniform fixed degree-2A characteristic-zero binary replacement for all three contact budgets already fails at E=11 and depth five."
  do_not_redo: "Reject summed uniform slopes above degree. Do not apply this exclusion to separate Witt representatives."
  gate_c_delta: "Gate C +0/6, +0/41. Gate D +0/6, +0/41."
  research_leverage: "HIGH — Sharp exclusion of a class of direct polynomial replacements even with arbitrary local approximants."
  audit_needed: "Check synchronization, the Hermite inverse loss, the two limits, the simultaneous estimate (2) and the arithmetic scope of the grids."
  next_attack: "At E=11 and depth five test a decoder confined to actual contact labels with width-independent exposed masks."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_w1_obs_w1_price_escape_cp188.md ad2abe3bd3bd79c2936df8afe845c97e50c58c9f3905ea2c5061ae672b8123b2"
    verifier: "inline Python 5aa07ba09545aa756d7e2b375d73fee263cc53557063b1adab8d937118b871c7"
    inbox: "none"
```
