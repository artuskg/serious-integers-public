# Brox sweep at proof level and Cycle 3 reassessment

**Decision.** Preserve the cutoff correction and the two-root obstruction first. IR74b gives a global sign criterion. IR77–79 give conditional estimates. Neither closes an archive wall. The hand screen was right to read B4 once and wrong to discard B7 as administration. The alternative was right to prioritize the B7 question, but the negative theorem is in a different ref.

Single-auditor quarantine. No builds, upstream scripts, archive edits or gate promotions. References below use path stems and inclusive lines at the following frozen revisions of `JoseBrox/Absolute-shtukas-reverse-engineering`. The triage sheet at 03:38Z has SHA-256 `7987ed253a0d980c3114e6a5010def26e0b992cf0bb96ab8a0e2407b09a27027`.
- M = `0de1eb34370c979fd11f9d58a76cc00c2c22576e` (S06 at `e8d5d6a3`). I = `328e472550620b4750ca10b53ce7845e4556503f` (IR74 at `abf74834`). Default path for numbered notes is `research/independent/`.
- F = `a47b418da29840fdd2f058ee33a03018c8d219c2`. P = `48dadc331fdf00e5157b0b936763bbcf6013807e`, paths under `research/comparison-notes/`, with `R140` denoting `rounds/140/` and similarly elsewhere. The frozen sheet lists `5e22f8a2`. Seven changed paths to P include R141 and two Lean sources. The two-root obstruction already predates that delta. Scope excludes the unrelated speculative note.
- SI = frozen science cut `3b3afe4`. C = [Carbon Track 1](carbon_w20_atg_core_dissection_and_common_theory.md) at `f58f23a`, A = [Astra Track 1](astra63_w20_track1_atg_core_dissection_and_3wall_engine.md) at `dba291a`, H = [Carbon hindsight](carbon_w20_ultraa_hindsight_archaeology_persistent_dreamers.md) at `3b3afe4`. Later operational receipts are explicitly separate.

## 1. LOAD-BEARING PROVED

### 1.1 B1 · What is oriented, what is global

[implication | independent_audit | class] I `76-oriented-degrees.md` 73–109,111–143,159–187. For a splitting extension with group $G$, inertia $I_v$ and arithmetic Frobenius lift $\gamma_v$, reduction of a whole integral basis detects
$\epsilon_k(a,b)=1_{b\in I_v\gamma_v^k a}$. Indeed equality on the basis implies equality on all integral elements. Testing the prime ideal gives preservation of the prime, then trivial residue action for the quotient. The top reduces onto its residue line. The bottom reduction is its entrywise $p^k$ power because the remaining Verschiebung kernel has bottom divisible by $p$. Intersection with the prescribed second line therefore gives two-end length $f_v\epsilon_k$. Equivalently the cumulative local length $L_j=f_v\sum_{k\le j}p^{j-k}\epsilon_k$ yields $L_j-pL_{j-1}$. These length formulas are the q-Witt input to this implication.

Dividing the matrix (row $b$, column $a$) by $e_v f_v$ gives $P_{I_v}L_{\gamma_v}^k$. Averaging in characteristic zero permits even wild inertia. Thus $|G|^{-1}\sum_{v\mid p}\sum_h f_v\epsilon_k(1,h)\chi(h)$ is $\operatorname{tr}(\gamma_v^k\mid V^{I_v})$ since $\sum e_v f_v=|G|$. Reversing orientation conjugates the trace. The result recovers the ordinary Artin log derivative, with no new inequality between primes.

[equivalence | independent_audit | class] I `76b-algebraic-sign.md` 9–95,99–146,148–182. Use a genuine nonzero complex finite-image representation of the absolute Galois group of $\mathbb Q$, dimension $D$, invariant dimension $b$, conductor $f$. Assume the classical meromorphic completed Artin theory and signed explicit formula (RS3–4), with only the trivial poles removed. Write $m_z$ for **net** orders at $1/2+z$. No Artin holomorphy premise is required.

For $r\ge1$ put $w(t)=(e^{-3|t|/2}-e^{3|t|/2}/8)_+$ and
$$
 B(r)=\tfrac9{16}b(r+r^{-1})-
 \sum_{r^2/2\le n=p^k\le2r^2}\ell_p c(n)\,w(2\log r-\log n)/\sqrt n .
$$
Here $c(n)$ is the oriented trace, $\ell_p$ the downward dyadic approximation in (2) with error $\le1/p$. The weight divided by $\sqrt n$ is rational at rational $r$ by the two branches in (3). Extend by $B(1/r)=\overline{B(r)}$. Sites are $r_j=2^{j-\lfloor\sqrt j\rfloor}3^{\lfloor\sqrt j\rfloor}$ for $0\le j\le N$, plus the least maximizer of $|B(m)|$ on integers $1\le m\le 2^N$. Set $C_0=128D+3\lceil\log_2 f\rceil$ and $A_N=C_0I+(B(r_i/r_j))$. One may need prime powers through $2r_N^2$.

The proof works for the stated quantifiers. For $W(z)=3(1-2^{z-3/2})(1-2^{-z-3/2})/(9/4-z^2)$, the exact kernel is $S(t)=\sum m_z W(z)e^{zt}$. It converges absolutely on compact sets, $W$ has no strip zero and $W(i\gamma)>0$. Spacing $2\log2$ plus one site bounds the row error by $48D$ for dyadic replacement, at most $(21+6+48)D$ for gamma terms by (10), and $3\log f$ for conductor. Thus $\|S_N-(A_N-C_0 I)\|\le C_0$. Positive line weights give PSD for every $N$.

Conversely, for line support, two different ordinates give asymptotically orthogonal normalized phase vectors. Sum geometrically in each square block if $2^{2i\Delta}\ne1$, otherwise use the nontrivial phase $(3/2)^{2i\Delta}$ with linear block lengths. The absolute tail bounds the normalized operator error. Hence $\lambda_{\min}(A_N)/N$ tends to $\min(\{0\}\cup\{m_{i\gamma}W(i\gamma)\})$. Off-line support gives exponential rejection. For any $z_0$ of positive real part, kill the other finitely many low ordinates with a polynomial in differentiation applied to a modulated smooth convolution power of length $\lfloor\epsilon L\rfloor$, $L=2N\log2$. The normalized even bump has transform at $z_0$ at least one, and high-tail bound $\eta$ with $e^{1/2}\eta^\epsilon<1$. Derivatives on one factor keep the norm bounded. At $(1-2\epsilon)L$ this forces a sample of size $\gg e^{(1-2\epsilon)L\Re z_0}$ within distance $\epsilon L$. Rounding to $2\log m$ costs $O(1+L)$ by Lipschitz continuity and prime support. The extra site against 1 gives a negative two-by-two minor eventually. The upper exponent follows from the kernel bound and $\log r_N=N\log2+O(\sqrt N)$.

Thus nonnegative signed Weil form, PSD at every size, and $\lambda_{\min}\ge-o(N)$ along an unbounded subsequence are equivalent. This tests critical-line support **and** absence of net poles. A single failed test can disprove the conjunction. Finitely many passes have no converse. The global minimum involves simultaneous cancellation across many prime powers. It lies outside C 155–172 (polynomiality at each local factor iff cyclic restrictions are genuine). The length extraction alone stays inside that barrier.

**Two controls.** A 115–129,163–172 and [order calculation](astra63_w20_common_theory_of_integers_unification.md#L223-L250). The virtual $\theta=\chi_3-\chi_{3'}$ has degree zero and trace $\pm\sqrt5$ on 5-cycles, so the printed hypothesis and $|c|\le D$ fail. Extend correctly by subtracting the two **unshifted** kernels, selecting the extra site afresh for the difference and adding the two error budgets. The uniform row bounds hold for any extra site. Net divisor subtraction preserves the convergence and separation proof. The quotient has a pole since gamma and conductor cancel, an entire quotient would have finite order by Brauer, then be bounded by the functional equation and strip Phragmén–Lindelöf, contradicting a 5-cycle Euler coefficient. The extended test must eventually reject. Degree zero with zero error budget is unjustified.

On the `41959` spin model $(-1,1,0,1)$ in order $(2_a,2_b,4_s,6_s)$, a simple pole of $2_a$ contributes a negative line weight $-W(i\gamma)$, while the spin contribution to $D_{73}$ is $2a+2b+4c+2d=+2$. With ordinary part zero, $(0,0,-1,1)$ gives $-2$ instead. Run separate tests for the irreducible and the genuine permutation difference. Cancellation can hide a pole in the latter. Under A's Tier-1 ERH placement and Euler approximation, the two-shift mass is $\pi$ per simple pole with unit cutoff there, divergent for higher poles. IR74b retains the signed weight times order and additionally rejects off-line zeros. These are order controls, no claim of a zero or pole observed in the field.

### 1.2 B2 and B5 · A real dependency correction

[counterexample | independent_audit | class] M `81a-transfer-models.md` 102–143,159–173 and P R137 `Cutoff.md` 3–34. With $P=p^{s-1}$, $D=AP$ and integral $t=\omega A>0$, line 163 gives agreement through $2tP$, line 143 requires $(2ms+2)P$. Thus **require $2\omega A\ge2ms+2$**. Line 139's $4\omega A\ge2ms+2$ admits $m=1,s=2,t=2$, hence only $4P$ against $6P$. In general take $t=\lceil(ms+1)/2\rceil$ for $ms\ge1$. Even large $A$ permits fixed small $t$ with $\omega=t/A$ after strict slack in the constant term of (A2).

Sharpness for the argument follows by retracting to the diagonal. Truncate $(z+u)^{K+1}$ at $u^K$ and set $u=-z$. Full substitution gives zero, truncation leaves $-(-z)^{K+1}$ in every characteristic. Slot zero suffices. Doubling admissible $A$ at fixed $\omega$ before choosing the prime doubles the bidegrees, preserves excesses and integrality, halves the mesh and permits re-deriving (A3) from (A2). The retained exponent $(\ell_0+4\omega)D$ covers $(\ell_0A+2ms+1)P$. This repairs the numerical inference only. No counterexample to geometric existence follows.

### 1.3 B4 · Correct wildcard, narrow payoff

[theorem | independent_audit | class] F `67c-level-one-minimum.md` 6–54,56–68, using the integral structures of I `64-qwitt-slopes.md` 73–99 and `67-qwitt-planes.md` 251–291. For a Hermitian line $C$ over $\mathcal O_F$ and nonzero integral ideal $\Gamma$, let $\lambda_k$ be the least maximum archimedean norm of a nonzero integral map $C^k\to\Gamma^*$. For any nonzero rational-order-linear homogeneous comparison at level $N$, weight $b\ge1$, take **any divisibility-minimal active** $m\mid N$. Then
$$
 \mathcal L(\psi)\ge\log\lambda_{bN/m}+\log(m/\varphi(m)).
$$
Make the integral matrix primitive by rational rescaling, preserving signed cost by the product formula. In a local frame the component multiplier is $z$ on $C^{bN/m}$. Lift $\gamma\otimes\zeta_m^{-i}$ from the top marked quotient, then apply Verschiebung to $N$. Only divisors of $m$ survive, weighted by $N/m$. Only $m$ pairs nontrivially. Dividing by $N$ gives integrality of $m^{-1}\operatorname{Tr}_{\rm cyc}(\zeta_m^{-i}z)$ into the ordinary trace dual at every prime. No tame restriction or single-component assumption occurs. Inverse Fourier transformation with zero extension gives some nonzero coefficient, each bounded by $\varphi(m)\|\psi\|_\infty/m$ in the Parseval metrics. No surface inequality enters.

A nonzero integral section of norm $\le1$ at **every** embedding then permits precomposition, $\lambda_{bN/m}\ge\lambda_b\ge\lambda_1$. Level one attains the first minimum for fixed weight and the second over weights. Without minimality the identity at prime level gives $(p-1)/p$. Without the section a basis of norm 2 over $\mathbb Z$, $b=N=2$, multiplier $1+q$ costs at most $\log(2/16)<\log(1/4)$. Keep the lower bound. Defer applications until there is an actual comparison with the required section and an upper estimate for its cost.

### 1.4 B7 · The missing theorem was one link away

[implication | independent_audit | class] M `checkpoints/CP-S06-post-IR79-research-routes.md` 27–54. S06.1 really deduces a restricted cost from IR60. S06.2 proves a **cost obstruction** and then explicitly requests fixed exterior alphabets, a common kernel, joint heights, congruences and both rank bounds. With $v=\lceil d^{1/u}\rceil$, $B\asymp(1+u)^{2s-2}$, $X=nB$ and $n\gg e^{cB}$, polynomial cost in $R=1+\log(2d)$ in M `79a` (U1–2) requires $u\gg R/\log R$ and $X=O(\log R)$, hence $B=O(\log\log R)$. Incompatible for fixed $s\ge2$. This is about that budget. S06.2 supplies no successful common transport.

M `research/all-degree-vojta/CP083-normal-filtration-towers.md` 5–24 first treats exact rational offsets with fixed rational center. P R140 `Rectangle.md` 3–71 goes further. For any fields $K\subset F$, set
$$
 S=\mathrm{UT}_3(K)X(F)\cup\mathrm{UT}_3(K)Y(F)
   =\{y,z\in K\}\cup\{x,z-xy\in K\},
 \quad (x,y,z)(a,b,c)=(x+a,y+b,z+c+xb).
$$
Start with a nonempty finite uniform indexed list in $\mathrm{UT}_3(K)$. Repetitions are allowed. For each forward destination choose a word from the identity in right simple-root moves. Each nonzero occurrence requires an exact partial injection on the **same old list** by its prefix-conjugated nonzero root offset, constant over old indices, possibly different from the move. Expected sum of occurrence losses over destinations is at most $1/320$. In reverse, for each new $g$ match left translation by $g$ on the current list, with average losses summing to at most $1/16$ per consecutive reverse run. Then at least $7/8$ of the last list is in one two-sided translate of $S$.

**Proof and a stronger budget.** In any fixed vertical fibre of $S$ the central values differ in $K$. For $R'=(a,0,-av)$ and $T'=(0,b,ub)$, $ab\ne0$, put the five points $w,wR',wT',wR'T',wT'R'$ in $S$. The last two force $ab\in K$. Every corner of $\{x,x+a\}\times\{y,y+b\}$ has one coordinate in $K$, forcing at least one of $a,b$ into $K$, hence both. Now an $R'$ edge implies $y+v\in K$ by subtracting the central entries if $y\in K$ and the residuals $z-xy$ otherwise. The $T'$ edge gives $x+u\in K$ by the analogous split on $x$.

[theorem | unchecked | class] (new strengthening for review) The same conclusion holds with **$3/512$ per forward step** instead of $1/320$. Write $w=L g D$ with at most $\delta=1/8$ exceptions. The conjugator in these coordinates is $D^{-1}$ times the prefix. Keep destinations with total loss strictly below $\tau=3/32$. Markov discards at most $1/16$. Across any two kept words choose any one occurrence of each root. On the original uniform list the probability of undefined or exceptional rectangle points is at most
$$
 5\delta+2(\rho_R+\rho_T)<5/8+4(3/32)=1.
$$
There are only four domain tests, $R',T'$ at the start and $T'$ after $R'$, $R'$ after $T'$. A partial injection pulls a bad set back to at most its own size. This saves two domain charges over the union bound in R140 lines 40–44. The strict threshold matters. Each occurrence now imposes its prefix condition on mass $\ge1-2\delta-\rho>1/2$. Pairwise intersections force a single residue for each type. A point $w_0$ in one intersection of opposite types satisfies them all. The first move makes at least one simple coordinate of $w_0D^{-1}$ rational over $K$, so choose a single central translate placing that start in $S$. Each subsequent X move has second coordinate in $K$ and preserves membership, each Y move has first in $K$ and preserves $z-xy$. With only one root across all kept words the destinations already lie in $S$. Thus forward loss resets to at most $1/16$. A reverse step adds at most its mean loss by averaging over $(g,h)$ and fixing a good old $h$ in $LghD$. This proves the induction, also for the original smaller budget.

Every matched central translation outside $K$ consumes an exceptional endpoint, so at most $1/4$ can match. An independent central digit uniform on two or more distinct $K$-cosets is impossible. In a fixed number field, central translation by a fixed integral irrational element in the full house ball matches a fraction tending to one. This kills the proposed **integer-start exact matching** route. M `79a` 52–56 starts with variable central polynomials, and P R138 `Leakage.md` 5–20 distinguishes dense packet maps from permutation matches. Neither is excluded. Dropping one order fails at $w=(0,0,0),a=1,b\notin K,u=v=0$.

**An independent obstruction at the newer pin.** P R141 `Horizontal.md` 5–35,37–58. For two fixed polynomial maps over a number field satisfying $dz=x\,dy$, coordinate degrees $\le D$, $D\ge2$, exact central differences at equal simple coordinates have degree $\le(D-1)^2$, or $\le D-1$ for graphs $(Q'(t),t,Q(t))$. Indeed $dx\wedge dy=0$ gives image dimension at most one. A nonconstant line restriction covers the image curve since the parameter is integral over any nonconstant coordinate algebra. Two varying simple degrees sum to $\deg z$, otherwise reparametrize the line. The two equality equations have degrees $\le m=D-1$. A gcd of degree $e$ gives at most $e$ curve components and at most $(m-e)^2$ residual points. Identically zero equations only reduce the bound. On every component the difference has zero differential, hence is constant in characteristic zero. Count conjugates. Graphs use the critical points of $Q_1-Q_2$. Equality examples use $t^{m^2}=2t+2$ and $c=2t^m((m-1)t+m)$ for $m\ge2$. Eisenstein and strict dominance of the positive root give degree $m^2$. Thus a schedule obtaining both $\lambda$ and $\lambda v$ for $\lambda\ne0$, $[K(v):K]=p$ prime, needs some $D\ge1+\lceil\sqrt p\rceil$ unless another step supplies that prime factor. This does not cover unrelated multipliers or arbitrary packet operators.

### 1.5 B5 · Local arithmetic worth retaining

[theorem | independent_audit | class] P `LocalComparison.md` 9–21. On $\mathbb Z_{(p)}[x,y]/(xy-p^r)$, $r\ge1$, special-fibre Frobenius lifts to an ordinary ring endomorphism modulo $p^n$ precisely for $1\le n\le r$. Powers work there. At $r+1$ set $x=0$. The image of $y$ is regular modulo $p^r$ by passing to the first nonzero $p$-adic layer. Hence the image of $x$ is $xU$ and similarly $yV$ for $y$. Then $UV=1\bmod p$ by flatness, impossible since on the two branches $U,V$ reduce to $x^{p-1},y^{p-1}$ respectively at the common origin. Distinguish fixed-chart lifts from comparing two endpoints.

[implication | independent_audit | class] P `phase2/Report.md` 9–41. With primitive semistable gaps $L+R=H$, let $B$ be $LRH$ stripped of 2 and 3. In the prescribed base-splitting experiment the three midpoint congruences for an interior admissible lift $u$ amount to $B^2\mid F'(u)$, $F(U)=U(U-L)(U-H)$. At $p^d\Vert n$ in a gap, $p\ge5$, translate colliding roots to $0,n$ with third root $b$ a unit. The grid gives $p\mid v$ for the translated point. In $(2v-n)(v-b)+v(v-n)$ an order $0<e<d$ for $v$ gives distinct orders $e,2e$. Otherwise divisibility is exactly $2v\equiv n\bmod p^{2d}$. Also $|F'(u)|<H^2$. Vanishing would give $H\mid u(3u-2L)$, hence $H\mid 2u$ by the grid at primes of $H$ (including $4\mid u$ when $H$ is even). But $F'(H/2)=-H^2/4$. Thus $B<H$ is necessary for this experiment.

[implication | independent_audit | class] P R096 `Sharp.md` 13–17, R097 `Price.md` 3–17. In the imaginary quadratic family $A=4p^{2n}-b^2$ squarefree, $n\ge2$, $0<b\le p^n$ odd prime to large odd $p$, $P=(p,\sqrt{-A}-b)$ the sole mark above $p$, fix $k=[E:F]<p$. Charge the recomputed Hom lattice $P^{-1}\mathcal O_E(\mathfrak D')^{-1}$ with $\mathfrak D'$ the relative different stripped of marked tame exponents. Set $J=N_{E/F}\mathfrak D'$, $\chi=\log NJ/(2k)$ and $s=\log\|u\|_{\max}+\chi-g$ for a nonzero integral comparison with reference degree $g$. The zero ideal norm $Z$ has $\log NZ\le2ks$ and $[Z]=[P]^k[J]$. Hence $J\bar Z P^k=(a)$. If $a$ is rational, tameness at $\bar P$ gives $v_{\bar P}(J)\le k-1$, hence $P\mid Z$. Otherwise $|a|^2\ge A/4$. This gives
$$
 s\ge\log p/(2k)\quad\text{or}\quad \chi+s\ge\log(A/(4p^k))/(2k).
$$
This implication charges an ideal obstruction. It gives no upper bound on $g$.

[equivalence | independent_audit | class] P R122 `Radical.md` 3–43. Put $Q(x)=x/\operatorname{rad}(x)$, $4\mid n>0$, $D=3^n$, $A=(D-1)/2$, $B=(D+1)/2$, $C=(D^2+3)/4$. Then
$$
 8 Q(ABC)=Q(3^{2n}-1)Q(3^{2n-1}+1).
$$
The two arguments are $4AB,4C/3$. The factors $A,B,C$ are pairwise coprime, $8\mid A$, $C$ odd and $3\Vert C$. Powers of 2 contribute factors 4 and 2. Therefore $\log Q(ABC)=o(n)$ on this family iff $\log Q(3^m-1)=o(m)$ over **all** positive integers. Use $n=4m$ one way and $3^{2n-1}+1\mid3^{4n-2}-1$ the other, with monotonicity of $Q$ under divisibility. Restricting to $n=4\bmod8$ loses this direct argument.

### 1.6 Exact replay and boundaries

[theorem | independent_audit | finite_test] [Independent verifier](../checks/astra63_w20_cycle3_and_brox_sweep_pilot_check.py), run with `python3 -B`. **21,547 checks passed and 11/11 false variants rejected.** The 29 quartic traces through 72 include inertia averaging at the tamely ramified prime 5 of $\mathbb Q(\zeta_5)$. For $\chi(2)=i$ the two site lists are $(1,3,2)$ and $(1,3,6,2)$. All 25 Hermitian comparisons and seven strict diagonal-dominance tests pass. Three spin sums, 40 cutoff gaps, 4,560 threshold comparisons, 3,492 rescalings, 60 first omissions, six conductor-6 Fourier coefficients and six pairs of cubic tests pass. Over $\mathbb F_4/\mathbb F_2$ all 9,216 offset rectangles, 4,096 translated central fibres and the budget arithmetic pass. One order alone admits 128 false positives.
The negative controls catch inverse Frobenius, ignored inertia, ordinary transpose, conflated spin sign, printed cutoff, doubled jet weight, nonminimal conductor, missing section, one-order matching, forgotten reverse accumulation and factor four in the cubic identity. These are explicit false predicates, not mutations of a Lean kernel or a replay of Brox scripts.

### 1.7 A correction to the controlling erratum for Row 17

[counterexample | independent_audit | class] [Errata 174](ACTIVE_ERRATA.md#L174) and [Coach 4 lines 57,186](../coach_reviews/review_04_carbon_20261213.md#L57) misidentify the complete linear system. For every smooth projective geometrically integral curve of genus $g\ge2$ over a number field, $L=4K_C$ is very ample, including on hyperelliptic curves. For any geometric length-two divisor $Z$, Serre duality gives $H^1(L(-Z))^\vee=H^0(-3K_C+Z)=0$ by degree. Hence sections separate all such subschemes. Already $3K_C$ works. On a genus-two double cover of the line, $H^0(4K)$ contains the extra summand $H^0(\mathcal O(1))$ besides $H^0(\mathcal O(4))$ by the double-cover splitting. Using only pulled-back sections loses separation. The [actual D16 brief](../wave-21/w21_step2_12x6pro_puremath_blueprint_v2.md#L101-L111) correctly distinguishes genus-two $2K$ from $3K$. Preserve it.

**A constructive replacement** [implication | unchecked | class] (new paper deduction). On such a curve over $F$, given an $F$-basis of a complete very ample system of degree $D\ge2$, dimension of sections $N$, and its ordinary two-hyperplane Chow form $R$ in that frame, the [Row 17 model](../../statements_only/statements_only/EffectiveShafarevich.lean#L25-L27) has degree $D$ and sum of absolute coefficient heights at most
$$
 \left(\binom{D+2}{2}-1\right)
 \left[h_{\rm proj}(R)+2\log\binom{N+D-1}{D}
       +D\log\left((D+1)(1+\tbinom D2)\right)\right].
$$
Here $h_{\rm proj}$ uses local coefficient maxima. Take $s_0$ a basis element. Choose $s_1$ with coordinates in $\{0,\ldots,D\}$ avoiding zeros at the at most $D$ geometric zeros of $s_0$. This uses the product of the nonzero linear forms and elementary grid interpolation. Then $x=s_1/s_0$ has degree $D$. Over $F(x)$ the $D$ embeddings of $F(C)$ are separated pairwise by some section ratio because the complete system embeds. Avoiding the product of their pairwise difference forms on $\{0,\ldots,\binom D2\}^N$ gives $s_2$ with $y=s_2/s_0$ primitive over $F(x)$. Both choices are over $F$.

The morphism given by the three sections has no base point and is birational onto a plane curve of degree $D$. The polynomial $R(s_1-Xs_0,s_2-Ys_0)$ vanishes exactly on its affine image, since a common zero cannot have $s_0=0$. It is nonzero and has $Y$-degree at most $D$, so is just one copy of the irreducible equation up to scalar, by $[F(x,y):F(x)]=D$. At finite places substitution does not increase the coefficient maximum. At infinity use at most $\binom{N+D-1}{D}^2$ monomials of bidegree $(D,D)$ and the indicated linear-factor one-norms. Normalize one nonzero coefficient to 1. Each other scalar height is bounded by the projective height by the product formula. For $4K$, $(N,D)=(7g-7,8g-8)$. The **missing** arithmetic estimate is the height of the Chow form in an actual descended frame, including twists. An invariant moduli height alone does not provide it.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.1 B2 · The exact dependency chain and rates

[implication | unchecked | class] M `research/all-degree-vojta/README.md` 5–57, `79-growing-degree.md` 5–31, `81-effective-degree.md` 5–39. Fix a smooth proper integral positive-dimensional variety over a number field, reduced geometric normal crossings divisor $D$, big $A$, fixed models, heights and omitted places, and tolerance $\epsilon>0$ (positive rational with finite presentations for effectivity). One proper base-field closed locus containing $D$ is sought for all finite extensions $F$, including nonminimal point fields, with
$$
 h_{K_X+D}(x)-N^{(1)}_S(D,x;F)-\epsilon h_A(x)\le\mathcal E(F).
$$
The count uses each contact prime once, divided by $d=[F:\mathbb Q]$. In the IR47 convention the pre-tolerance defect equals $\widehat{\deg} C^-+\delta_F$ up to fixed height choices, $\delta_F=\log|\operatorname{disc}F|/d$. IR77 chooses the locus before $S$ and height representatives. Its constants may depend on them.

1. **Analytic and tensor input.** I `55-uniform-obstruction.md` 314–318 and M `research/all-degree-vojta/CP083-external-foundation-audit.md` 3–11. The December pin is `openai/math@0a7d702b`. ACH A.1(1–3) on placed tensors over a fixed totally imaginary field (extend to $F(i)$), W Theorem 9.1, Propositions 9.3–4, 10.1 and Corollary 10.3 supply residue approximation, joint convexity, copying and the rectangle comparison. Fix fields, placements and tensors before the final split prime tends to infinity. CP-083 checks this order and the residue interface. It leaves A.1's blocked comparison, spectral extension, estimates and selection, and V's activation and geometry open to full proof audit.
2. **Packets and chart data.** M `81a` 24–79 and `79a-uniform-transport.md` 52–119,145–194,375–456. W §§5–7 sign, polarization, normal forms, packet projections, line and interpolation identities, V Witt substitution, invariant derivatives, derivative ideals, distinguished-position argument and the numerical exclusion are required. M `checkpoints/CP-S04-IR77-uniform-transport.md` 7–13,31ff and `checkpoints/CP-S05-IR77-79-reviewed-transfer.md` 7–26 support a common indexed refinement with multiplicities, common input-kernel and separate individual rank estimates, integrality and congruences at every place over simulation primes, joint row heights and one decoder across labels. Congruence does not assert invertibility modulo those primes. The audit covers the new interface. Full inherited transfer remains conditional.
3. **Geometry.** M `81a` 81–173 needs the rational-pair modification, full cotangent flag, positive/negative very ample presentations, hyperplane tree and cohomology bounds, resolutions, symbol filtration, section and retraction with nonzero pullback and compatible jets. Use §1.2 above. IR47–49 supply marked degree, degree-eight contact lift with controlled discriminant and no forbidden points, and transfer via minors, characteristic-zero resolution and weak toroidalization. M `81` 74–164 and `81b-simulation-scales.md` 58–239 require adjacent coefficient thresholds of equal transcendence degree, and transport uniform at the varying tolerances.
4. **Effectivity.** M `81a` 7–22, `81c-review-and-refinements.md` 76–138 use a fixed sufficiently rich recursive fragment of ZFC, full Separation and bounded-complexity Replacement, with universally quantified matrix, packet, derivative, arithmetic and geometric sentences. Reflection/soundness for standard success codes, compactness and combination of cuts underwrite conditional proof enumeration. This is neither an executed search nor an explicit archive price. Revalidate the supplied witnesses and success implications under the stronger cutoff before use.
5. **Circularity check.** No dependency on Alpöge's conclusion or the final December ABC/Vojta inequalities appears in these deductions. Their intermediate machinery is substantial and shared. Moriwaki C1 belongs to I `44-two-modifications.md` 153 and [frontier 20,99](FIVE_BIN_FRONTIER.md#L20), the separate IR42–44 surface branch. CP-083's fixed-fibre IR17 mask audit and its dispatch list provide no proof of these inputs. The S04/S05 checks cannot certify upstream geometry.

**Equation (13).** Write $R=1+\log(2d)$, $E=R+\delta_F$, $L_0(R)=R$, $L_{j+1}(R)=1+\log(2+L_j(R))$. IR77 has $\mathcal E=C'E\exp(CR/L_1(R)^{1/(2s-2)})$ with fixed maximum Witt length $s\ge2$. IR79 has $CE\exp(R/L_{2n-1}(R)^{1/b})$ for dimension $n>0$ and computable positive integers $b,C$ on the inputs. These are common subpower envelopes, stronger than disconnected fixed-exponent choices. After dividing by $1+\delta_F$, $1\le E/(1+\delta_F)\le R$. Each envelope dominates every fixed power of $R$ since $R/L_j(R)^\alpha\gg\log R$ with ratio tending to infinity. For $u=1/\log(2d)$, $d^{-u}\ge e^{-1}$. Thus no fixed $b'$ bounds $u^{b'}$ times the **envelope** constant as $u\downarrow0$. A 453–460 needs the best constants for actual normalized positive defects on the same priced cut. Failure of these majorants does not refute that bound. Effective equations, coefficient costs and the archive modulus also remain unpaid.

**A genuine restricted exception.** S06.1, CP083-T 3–20 and P R139 `Subfields.md` 3–19. If $F=L^H$ inside a Galois extension with filtration $G_i$ normal in **all** of $G$, then
$[HG_i:HG_{i+1}][H\cap G_i:H\cap G_{i+1}]=[G_i:G_{i+1}]$ by the order formula. Remove repetitions. After prepending the fixed base there are at most $\log_2 d$ nontrivial steps. On the short-generator lemma $h_\square=O(E)$ inside $F$ and the IR60 tensor/geometry premises, bounded steps $\le M$ cost $O((1+M)ER^2)$. Thus $M=O(R^\alpha)$ gives the rate test with exponent $\alpha+3$ on this subclass, including exponent 3 for intermediate fields of fixed-prime bounded-rank division composita over a fixed base. No ambient discriminant charge. The geometric specialization, uniform archive cut and arbitrary prime-degree fields remain separate.

### 2.2 IR78 · What the single point buys

M `80-single-point.md` 11–89,139–209,211–270 and `81c` 7–53. Require two balanced blocks $Y,Z$ of lengths at least two with all coordinates nonzero, both heights $O(H)$ and $h_Y-h_Z\le-\gamma H$. Use bounded-degree charts $Y=c_Y\theta_Y(x), Z=c_Z\theta_Z(x)$ with integral parameters and coefficient log houses $O(H)$. At arbitrarily large split primes require the omitted-pair polynomials of (1), their prescribed weighted bidegrees, full omitted-coordinate divisibilities, scaling character, jet agreement through $(2ms+2)P$ and a nonzero **polynomial** pullback $\Psi$. None of this assumes its value at the chosen point is nonzero.

The price is in (2)–(3). Starting with $\deg\Psi\le a_0P$, iterate $a_{j+1}=a_j(1+a_j)$ to $e=a_{m(s-1)}$. Every nonzero $F$-relation among the parameter monomials through $e$, under **every common rescaling**, must have maximum coefficient height at least $8\sigma H$, $0<\sigma\le\min(1/16,\gamma/100)$, $1/K=o(\sigma)$ and $KE=o(\sigma H)$. The permitted small bidegree excess satisfies $\delta(h_Y+h_Z)\le\gamma H/4$.

On those data the derivative ideal moves a parameter equation to ambient jets with both chart denominators cleared. When derivatives all vanish at the target, the parameter equation vanishes there. The trace-dual short rows and congruence $V\equiv uB+tW$ give a nonzero corrected value. Multiplying by the **whole** coordinate product and splitting at the base-slot monomial $t$ preserves both signed representatives and one certificate across places. Output includes disjoint probes with $\sum_v n_v\min_i\log\|S_i\|_v\le-\sigma TH$ and helper congruences. The missing step for Row 18 is an affordable parameter separation or a linear output in the original coordinates.

C 108–112 and A 77–87. In the range $1024<h(y)<2cH$ the short multiple obstructs the required **lower bound** in Lemma 7.1. A full-rank discrete dual lattice has positive first minimum. On the connected circuit $(a^2,ab,b(a+b))$, $XZ-XY-Y^2=0$ at constant cost. A primitive normal $(u,v,w)$ has $b\mid u$, $a\mid w$ for coprime $a,b$, and even the zero outer-coefficient cases cost at least $\max(a,b)$ in house. Ambient degree-two separation fails outright. Reparametrizing the conic can avoid that particular input relation but gives no independence modulo its ideal and no cheap ambient normal. IR78 repairs vanishing **after** separation. It does not remove this obstruction.

### 2.3 B5 · What still has to be supplied

- P `Synthesis.md` 7–15 and R138 `Cohomology.md` 12–36 separate an affordable marked line, variation surviving the relation and a global norm bound on the same nonzero map. Missing are integral compatibility at both endpoints, multiplicative Cartier lift, horizontality, unsplit thick exceptional descent and simultaneous conductor/size control. At $p=5,e=1,m=5$ the two clearing costs are $5^4$ and $5$. Inverting 5 hides the torsion. No integral supported comparison follows.
- P R122 `Radical.md` 20–43 assumes IR30's metric/lift expansion and IR31 spacing for $L=B^3,R=A^3,H=DC$ in §1.5. Put $T=\log Q(ABC)$, $b=\max(0,\log N-2h_F)$. Under these inputs $2h_F=3\log D+O(1)$, $\log N-2h_F=\log D-T+O(1)$ and $s+b\le-\min(T,\log D)+O(1)$. Conversely $T=o(n)$ gives $N=D^{4-o(1)}$, so spacing $4N/H$ isolates the indicated lift at distance $\asymp D^{-1}$ and $s+b=-T+O(1)$. The coefficient-one repair $s+b\ge-\epsilon h_F$ eventually for every $\epsilon>0$ is thus equivalent on this family to the open radical condition. Even IR44.2's multiplicity/tail consequences leave low multiplicities including squares unpaid (P `README.md` 33–45). No uniform Row 09 cubic-field estimate follows.
- P R097 `Price.md` 19ff and R098 `Tower.md` 3–33 propose attainment to leading order in fixed even degree, with a squarefree sieve, changed different and a **trace-zero** final map. R098 `Odd.md` 3–23 assumes unramified marks for the direct odd-degree bound. These stronger families need separate review of the sieve, local differents and descent. R131 `Ramified.md` 7–20,116–122 concerns an HQ1 depth-two lattice index for $2\le e\le p$ where $\pi^p/p$ is integral. No extrapolation to larger $e$ or abelian-surface point heights.
- A 175–183,465–468 needs a geometrically simple discriminant-six QM surface with specified endomorphisms and good-place **point-field** different $G$ for $F=k(Q)$, $r=[F:k]>1$, satisfying $G/(r-1)-\log2\ge\eta H$. Its proposed $m(Q)\ge2^{-42}\eta^4H\ge H(\eta/(2[F:\mathbb Q]))^{43}$ and the DS-RD comparison concern canonical heights. The marked-ideal price neither produces that different nor relates a surviving map to $m(Q)$. Low ramification and degree one remain open.
- **Lean boundary.** Read P `formal/JetCutoff.lean` 5–16 (integer threshold and gap), `CubicRadical.lean` 8–48 (recovery, divisibility, coprime splitting, factor 8), `RootRectangle.lean` 10ff (vertical/rectangle identities), `HorizontalDegree.lean` 7–26 (degree sum, collision value, stationarity). No kernel replay here. These statements do not cover geometric existence, averaging, field-degree descent, Hodge asymptotics or global arithmetic bounds.

### 2.4 Empirical funnel deliberation · 18 lines

1. Scale the method after one change in the unit of review. Track each mechanism and its dependencies across refs.
2. The pinned sheet gave falsifiable tests. Four admissions exposed no complete wall break, but all four supplied something worth retaining.
3. B1 was a good audit. The sign matrix escapes the local equivalence as a criterion, while positivity is still the missing theorem.
4. B2 was a good audit. Split its common-cut result, restricted tower rate and geometric dependencies into separate claims.
5. B5 was overclassified as a direct QM lead. Keep the correction and obstructions, with no blanket clearance for the bundle.
6. B4 goes to the hand screen on admission. A short, general minimal-conductor proof survives ramification and multiple active components.
7. The alternative was right to withhold sustained B4 compute. The all-level minimum needs the small section and the minimum itself is unpaid.
8. B7 goes to the alternative on attention. Dropping it as planning lost a restricted theorem, a quantitative obstruction and a precise test.
9. Scope that win. S06.2 poses the construction, CP-083 obstructs one version, P R140–141 obstruct two broader versions. No positive transport.
10. A title, PR file preview or fork-main comparison cannot settle coverage. Diff complete trees, pin both heads and follow incoming proof links.
11. A false positive for wall closure can be a true positive for custody. Record both outcomes and charge each proof once.
12. The disputed pair was selected for disagreement. It estimates neither recall nor precision. Leave the other drops to the independent audit.
13. **(a) KEEP** S0-W, S0-C and S0-X. They describe intake and avoid any collision with archive Gates B/C/D.
14. **(b) KEEP** custody without compute. Include dependency corrections such as Cutoff and JustRH #48, the latter unreviewed here.
15. **(c) KEEP** scoped kills. Refute the numerical implication, preserve the conditional geometric route and test its repaired input.
16. **(d) KEEP** DEFERRED with a named trigger, distinct from DROPPED. Twenty commits on one mechanism get one candidate and linked deltas.
17. **(e) MODIFY** retain at most two S0-X and a 5–10% compute ceiling for independent foundations. Require one test and stop on a priced obstruction.
18. Do not fill empty slots or require an immediate wall application from a wildcard. For arXiv, group versions and check errata and cited dependencies first.

### 2.5 Cycle 3 · Block 1 · 41-file board (11 lines)

1. Science through `3b3afe4`, [frontier 3–7,31–57,61–71](FIVE_BIN_FRONTIER.md#L3-L71), [errata 174–177](ACTIVE_ERRATA.md#L174-L177). Gate C **1/6 kernel**, 1/41 kernel (20), **3/41 Tier-1 paper** (20,27,31). Gate D **0/6**, 0/41. Unmodified-file delta zero.
2. All other 38 by primary obstruction, as at [C2](astra63_w20_4h_cycle2_reassessment_and_ee_metareview.md#L9-L21). Heights 01–03,06–08,11–18,22–23,26,30,36–39. Signs 04,10. Models 05,24,25,28–29,33–35,40–41. Primes 09,19,21,32.
3. [`1ad91d1` lines 3–8,126,198](astra63_w20_lean4341_kernel_compile_row31_row27.md#L3-L8) replays 163 and 134 declarations. Row 31 clauses 1/2/8 pass. `EVTailPort` and `BoundedPhases` remain.
4. Row 27 gets quadratic slope and progression obstruction. `TVOne → OutsideCount` and `TVOne → SectionDescent` remain. Neither whole type passed. Prioritize these four ports for Lean.
5. Δ1 Move 22/23 from decision queue to conditional shelf under the operator's Tier-1 lock. Five V/W paper inputs remain. Keep 05 first proof audit and 18 first quantitative attack.
6. Δ2 Raise 04/10 global signed tests above further local refinements. Compare a true doublet and join character separately, with H Gem 3 as a control only.
7. Hold 25 at the geometrically simple orbit minimum. Use the ramified estimate only with its point-field hypothesis. Keep 09/19/28 global mechanisms and freeze floor increments per log 70.
8. **Forced dissent** against C 291. The moderate-height `KILL-CT1-SMALL-H` misses [Row 18 lines 33–40,61–68](../../statements_only/statements_only/EffectiveSubspace.lean#L61-L68), including strict `hlt` above `singleBound` times the full height, discriminant and support charge.
9. It also tests four finite forms instead of selected independent triples with all infinite factors, multiplicities and field-degree normalization. It can kill an overstrong auxiliary claim only.
10. Premises at risk include L174's Row 17 complete-system error (§1.7), Row 05 unsaturated pullback and RCF degree seam, and C1, A.1, packets and geometric witnesses (§2.1).
11. Also fence A (5c) signed cancellation, QM (6), H Gems 1–5 pending review and B7 exact-match hypotheses. L176 controls the spin sign. H 135–144 retires the naive doubling tuple. Other ranks hold.

### 2.6 Cycle 3 · Block 2 · Protocol v1.1 and ratification

**AMBER, provisional at log line 78.** *Protocol 61–89* *(private archive)*, *log 62–78* *(private archive)*. Two unresolved measurements (S8–9). Empty denominators below receive no positive credit. No new S5/S6 incident evidenced. Do not infer full-fleet verification from a quiet log.

- **S1 GREEN on recorded cases.** No timed affected P0 pair or overdue dispatch logged for this cut. No measured latency. Route §1.7 to the coordinator for dependency matching.
- **S2 GREEN in sample.** No stale input identified in the four landings at their starts. L175's doublet error was corrected by L176. Check any Row 17 consumer separately.
- **S3 GREEN on compliance, yield N/A.** Zero logged mid-turn packets or missing acknowledgments in this window. No percentage from zero trials.
- **S4 GREEN on observed traffic.** Log 74 records zero persistent contacts since v1.1 and zero mid-turn steers. QUIET honored, keep through C4. No independent median from censored spans.
- **S5 GREEN.** No new BUILD-ON packet subsequently withdrawn in the log. L174 is a source correction, with no evidenced packet adoption. Keep the C2 six-cycle triple-only restriction.
- **S6 GREEN.** Lines 66,71,78 show recovery, 403/403 verified live, 449 seeded custody rows at 71, blind isolation pass, zero leaks reported. No non-operational blind contact observed.
- **S7 GREEN on board.** Two evidence-backed changes, no unmotivated reversals. Consumer risks named above. This is one family's vote.
- **S8 AMBER.** No completed cycle or Block 3 stopwatch in this slice. The avoided synchronous import is measurable, the 24-hour compute saving is unpriced.
- **S9 AMBER.** Line 75 gives `retrieval_instant` 5/5 in 0.37–0.65 s. It pins `f58f23a` while the science snapshot includes two later landings. Live headers alone cannot establish indexed freshness. Line 78 subsequently passes at `570b3e1` (5/5 in 0.38–0.67 s). Eligible feedback denominator and complete newest-query coverage are unreported.
- **RATIFY L63 on cut two, MAJOR.** Confirm the supplied 3/3 C2 consensus, [Fable C2 134,160](fable52_bedrock_w20_4h_cycle2_reassessment_and_ee_metareview.md#L134-L160) and log 64,69. This is my second-cut assent. The inspected L63 still lacks the hunk.
- At each landing reread durable roster lines. Only for multi-round lanes beyond $\max(45\text{ min},2\times\text{median round})$ allow one logged recovery, no repeat, subject to protected seats, QUIET and caps. No status ping or timer. Predict detection at first eligible landing, review C5 and revert on two false recoveries or unmet effect. No second protocol diff.

### 2.7 Cycle 3 · Block 3 · EE quick check

One requested instant query, 4,000 nominal tokens. `repo-fast-sqlite` reported **0.28 s**, shell total **0.322 s**, no degradation or CASS. Section 0 returned L175,167,164 then compact newest L177,176. The spin correction was visible, while direct source reads were needed for IR74/77/79.
- *Renderer 576–612,667–699* *(private archive)* assigns 16,000 characters, reserving 25% for evidence even here. The five newline-terminated item strings total **2,553/12,000 = 21.28%**, inside 2,640. With header and separators Section 0 occupies 2,644 characters, 16.53% of total budget. The limit covers item characters, with a 240-character floor, not an exact tokenizer guarantee.
- *Quickstart §3* *(private archive)* and log 75,78 support decoupling. The optional import took 21m20s for one session and zero spans. Preserve the later rebuild and isolation checks, with distinct repo and CASS receipts.
- **YES, sole proposed EE change.** Demote only move/receipt-table chunks of `wiki/pages/09-changelog.md` at *export 470–480* *(private archive)* for ordinary theorem search. Preserve exact provenance lookup, mixed mathematical prose and all live overrides. Line 75 reports this noise. This probe did not reproduce it.
- Before rollout compare fixed theorem and provenance queries at the same pin. Expect fewer move tables in the first five with unchanged exact receipts and 5/5 retrieval. Review C4, revert if either regresses. Treat the already-installed cap and asynchronous import as baseline. No edits or sync initiated.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH.** On an inert degree-prime input, try a dense common packet operator with neither exact index matching nor exact low-degree horizontal shifts. The first test is simultaneous helper congruence and a common small input quotient at two roots with joint row-height control. Small individual leakage alone cannot authorize this bridge. No such operator has been constructed here.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

- **B1.** Local orientation alone cannot supply an all-size Hermitian bound. Naive substitution of a virtual character violates the dimension bound. The negative doublet does not force a negative join order.
- **B2/B5.** The printed cutoff implication fails at $(m,s,t)=(1,2,2)$. Fixed constants in the present transport budget cannot reach the all-field rate. No disproof of Vojta or of better constants for the actual heights.
- **B4/B7.** Arbitrary active conductors lose integrality and the section-free minimization fails already at level two. Exact two-root matching with the stated budgets cannot fill the central box. No general impossibility of a dense operator.
- **SI.** Moderate height alone is ineligible for Row 18. A blanket hyperelliptic objection to complete $4K$ fails for every $g\ge2$.

**Coordinator-ready errata rows, unfiled under the no-tracked-edits instruction.**

| Source | Claim | Verdict | Replacement | Audit |
|---|---|---|---|---|
| Coach 4 L57,186 and L174 D16 | All hyperelliptic complete $4K$ maps are double covers | REFUTED | $H^0(-3K+Z)=0$ for length two. Retain the descended-frame height charge and the current D16 brief. | §1.7 |
| C L112,291 | Zero dual minimum or moderate-height refutation of literal Row 18 | QUALIFY | Lower bound fails, minimum stays positive. Require selected frames, normalized `hle` and strict `hlt`. | §§2.2,2.5 |
| M IR79a L139–163 | $4\omega A$ test suffices for required jets | REFUTED | Require $2\omega A\ge2ms+2$ before choosing split primes. Preserve conditional status. | §1.2 |
| Brox B4 and B7 screening | Unrestricted level minimum or simple-root matching from integer masks | BARRIER | Require a small section and minimality for the corollary. Test both orders on the same list under R140 losses. | §§1.3–1.4 |

## 5. DO-NOT-REDO & KILL CRITERIA

1. IF the proposed proof of IR74b uses only local Euler termination, absolute endpoint costs or PSD at finite sizes, THEN stop the global inference. Require an arithmetic lower bound along unbounded sizes for the actual signed character.
2. IF IR78 requires the desired separation on the original conic, THEN require an independent equation modulo its ideal and price the elimination. IF IR79 uses the old cutoff, THEN recompute the numerical witness first.
3. IF B4 is offered as a height saving, THEN identify the integral section and bound the level-one minimum from above. IF the terms are trace-zero after base change, THEN demonstrate descent before claiming a point-field estimate.
4. IF a fixed-alphabet transport meets the rectangle hypotheses, THEN test a nonrational central translation. IF it uses exact bounded-degree horizontal collisions instead, THEN test two commonly scaled outputs of prime-degree ratio. Do not extend either kill to arbitrary dense packet maps.

Digest convention follows the zero-slot convention. Hash this report with only its report digest replaced by 64 ASCII zeros. The other two digests cover raw bytes.

```yaml
completion_record:
  proved: "Under meromorphic Artin theory IR74b detects signed net line support for each nonzero finite-image representation over Q. Audited minimal-conductor, cubic radical and exact-offset implications. Independent finite controls passed 21547 checks and rejected 11 of 11 false variants."
  open_assumptions: "Arithmetic Hermitian lower bound, A.1, Witt packets, geometric witnesses after cutoff repair, actual all-field rate on the archive cut, supported Hodge transport, and a descended Chow height bound."
  hunches: "A dense common packet operator outside exact matching and bounded-degree horizontal collisions might pass the two-root test."
  refuted: "The printed IR79a cutoff implication, complete 4K hyperelliptic veto and sufficiency of the moderate-height Row 18 test fail. The integer-start small-loss two-root architecture cannot reach a full central box."
  do_not_redo: "Stop purely local sign deductions, unpriced separation, section-free minimization and one-order rectangles. Require a common quotient and simultaneous congruences."
  gate_c_delta: "0/6 change. Gate C remains 1/6 kernel, 1/41 kernel and 3/41 Tier-1 paper. Gate D remains 0/6."
  research_leverage: "MEDIUM — a repairable dependency gap, corrected Row 17 premise and precise separation between restricted and global mechanisms."
  audit_needed: "Independent check of sections 1.4 and 1.7 for the stronger loss threshold and explicit plane projection, and of the repaired geometric sentence before any use."
  next_attack: "Try a dense common two-root packet at prime degree with simultaneous helper congruence and controlled common quotient outside the R140 matching hypotheses."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_cycle3_and_brox_sweep_pilot.md 5af3b0d36ccbc44ad8004fa29f4cf49375744c823a03f2c1747688cc9d1fe914"
    verifier: "attacks/checks/astra63_w20_cycle3_and_brox_sweep_pilot_check.py 49007053df4b679495b3fc6298f7e257ed5ae68c2b6fd3443b8851a83a832301"
    inbox: "wiki/inbox/20261213-110000_astra63-w20_cycle3-brox-sweep-pilot_c3a2.md 2ba130561fd82cb9fe8ebc6a8adf0e03a0692a095459737eea64c3b47f1f2cde"
```
