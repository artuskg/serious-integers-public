# Round 11 · What the signed Toeplitz matrix can detect

**Archive rows 04 and 10 remain open in the class being tested.** The main result is a conditional lower bound for the original matrix. If a genuine scalar-at-infinity doublet has no matching form, an index of order at least $(\log\log m)^{3/2}/\log\log\log m$ must occur on positive lower logarithmic mass in **every** sufficiently long conductor block. Thus a sublinear bound relative to this rate in probability on **one** sequence would suffice. The proof uses the all-composita location premise and the specified R10 wave results. I have no such upper bound for the full genuine matrix. The positive band in §1.10 uses location alone. The virtual quotient in §1.5 and two models show how the sign can change beyond this band.

**Custody.** The scientific baseline is `d871562a8679ee9e4a8a76c2b01aadfa886f9991`. See [the literal Artin quantifier](../../../statements_only/statements_only/ArtinHolomorphy.lean#L31-L51), [the two Dedekind quantifiers](../../../statements_only/statements_only/DedekindConjecture.lean#L8-L23) and [R10 (257)–(263)](ROUND10_REPORT.md#L4936-L5044). Every new argument here awaits independent review. No new kernel certification or universal anchor. Gate C movement 0/6, 0/41. The supplied Tier-1 ledger remains 1/6 kernel and 3/41 paper, Gate D 0/6 and 0/41.

## 1. LOAD-BEARING PROVED

**Reading rule.** Each paper result below is submitted as a proof of its stated implication or as a construction on its stated class, with verification status `unchecked`. A premise imported in a proof remains a premise even when repeated in abbreviated form. An exact-computation label concerns a finite identity or finite domain. No downstream use as an audited premise is requested. The open estimates and possible extensions are separated in §§2–3. Section 4 records the precise failures and proposed errata entries. Section 5 gives stop rules.

### Results at a glance

|Question|Strongest conclusion in this report|What it uses|
|---|---|---|
|Can we reduce the required upper estimate on genuine twists?|[§§1.54–62](#L2497) give (160), (179), (184) and (186). On common rows all three detectors see at least a constant times the stated rate. The eigenvalue threshold is raised in [§1.11](#L510).|Location, and the specified R10 wave nonvanishing or scalar comparison. The Brox claim also uses (73).|
|What part can already be controlled?|[§1.10](#L475) gives one positive semidefinite approximant on every diagonal of distance at most $L/(2J_0)$ on all but $o(X^2)$ twists in a dyad. Here $J_0\asymp\log L/\log\log L$. The interpolation exponent is sharp under the count information in [§1.12](#L550).|Location and short moments for the band. Formal integer spectra for sharpness.|
|Can the sign be proved in average tests?|[§§1.1–5](#L41) give the sharp infimum $d-R\sqrt k$. The virtual fifth Adams operation gives a linear negative index. [§§1.48–50](#L2288) give positivity for the larger mixed test class at the genuine parameters, and the cost $2q-n$ for changing a simple positive circle spectrum while hiding the first $q-1$ moments and the phase.|Location for arithmetic limits. Actual virtual Artin Euler products in (17). The circle examples concern finite moment data.|
|Can a one-sided reading or IR74b replace the matrix?|[§§1.6–9](#L294), [§§1.25–29](#L1207) and [§1.62](#L2892) locate the resolution loss. Arbitrary fixed multiples of $(\log m)^{-5/4}$ suffice in the conditional test. The finite first-prime version keeps the conductor subtraction.|Independent Poisson and site estimates. The matching implication uses the wave input.|
|Can the prime data or the required accuracy be reduced?|[§§1.13–19](#L584) allow fixed absolute moment tolerance with integral masses on an arc. [§§1.33–47](#L1569) use a common completion and a signed terminal sum. For every sufficiently small fixed $\delta>0$, (143) only needs labels through $m^{2-\delta/5}$.|Different tests with their own phase, variation and terminal constraints. Sufficiency of the latter uses the specified R10 transfer without location. Necessity uses location.|
|Without location, can movements cancel?|[§§1.30–32](#L1373) and [§§1.51–53](#L2384) give a quadratic signed test including off-line moves and a charge for *every* remaining pole. One sequence with tight price suffices.|The R10 wave and limiting-law inputs listed at (81). Exact signed examples separate these prices from absolute assignment.|
|Can one keep exact local classes and still produce a large index?|[§§1.63–68](#L2932) use one selection of prime classes for all twists, even a single list for all conductors. The altered Euler products preserve unitary local polynomials from the group, rational characters and top zetas. [§§1.69–71](#L3183) instead keep the exact reflection and proper positivity on the original Hecke zero sets.|Location on the original fields. The Euler model loses exact reflection and proper induction. The reflection model loses the individual Euler identity. Neither is a counterexample on genuine irreducibles.|
|Does the exact archive observable admit a signed lift?|[§§1.20–22](#L1005) attain the two-against-two bound at both simple-base failures, retaining the factor seven and the square columns. [§§1.23–24](#L1130) evaluate the same marked lattice on the connected conic and on general primitive four-term units.|Integral identities on the stated lattices, including a direct cut proof. Only the isolated-order interpretation of the limiting prime windows uses the earlier explicit-formula hypothesis.|

### Conventions and dependency boundaries

Use natural logarithms. Write $l=\log m$ for one conductor parameter and $L=\log X$ on $X\le m<2X$. The logarithmic mass used throughout is
$$
 \mathcal M_{Z,Y}(\mathcal E)=\frac1{\log(Y/Z)}
 \sum_{\substack{Z\le m<Y\\(m,M)=1}}m^{-2}
 \sum_{\psi\bmod m}^{*}\mathbf1_{\mathcal A}(\psi)\mathbf1_{\mathcal E}(m,\psi),
 \qquad Z,\;Y/Z\longrightarrow\infty .
$$
The star means primitive. The fixed event $\mathcal A$ is one parity and finitely many open phase prescriptions, as in [R10 (185)](ROUND10_REPORT.md#L3798-L3805). Its mass is bounded above and bounded away from zero on these blocks. No uniformity over shrinking prescriptions is used. Tightness on a sequence means the upper limiting mass above a fixed threshold tends to zero as that threshold increases. A little-oh in measure means vanishing mass above every fixed positive multiple of the indicated scale. Net orders are signed, including coincident zero and pole copies. Any pairing uses distinct copies on the receiving side. A count of positions and a count of copies are specified separately.

In the genuine case **match** means a matching cuspidal automorphic representation for [the R10 input](ROUND10_REPORT.md#L2285-L2318) in the sense of [R10 §1.44](ROUND10_REPORT.md#L3179-L3187), with the prescribed parity, conductor, determinant and local factors. All nonmatching converses here are class statements for this input. The location hypothesis is specified in §1.1. Even where a broader archive result may supply it, the implication is stated with its mathematical input visible. We make no inference from a local Euler test to global holomorphy. Section 1.6 derives its own one-sided identity. No uniform estimate is borrowed from the single-function proposal. For the imported Brox error comparison we keep the diagonal allowance and the full prime-power rule.

Displayed numbers without a round prefix label this report. In references to previous wave, filter, support, assignment and transfer results, the numbers refer to [R10](ROUND10_REPORT.md), in particular its (82)–(90), (147)–(148), (155)–(168), (185), (198)–(208), (219), (221)–(263). The standing label (185) always denotes the earlier prescription. Equations (185a)–(185b) below are new. The tensor price (30) is R10's, while (30) in §1.9 bounds a contour. Local letters in unrelated proofs are reset explicitly or by their displayed definitions. The signed order measure, wave discrepancy and local conductor weights are used in their indicated sections only.

The proofs of a theorem can span several subsections. An untagged proof subsection inherits the header of its theorem. For the new finite proofs and control cases see [§1.72](#L3280), [the replay](replay_r11.txt) and [the verifier](scripts/verify_r11.py). Satisfying, excluded and boundary witnesses are given at the statements or their proof ends. A negative control on a formal spectrum is never an assertion of an unmatched arithmetic example.

### 1.1 Which degree two inputs does the matrix distinguish?

**PROVED-FULL [implication | unchecked | class], conditional throughout §§1.1–1.7 on the stated location input.** Let $K/\mathbb Q$ be fixed finite Galois, $G$ its group. Use an integral virtual character $\chi$ supported **in the irreducible basis** on nonlinear irreducibles, with
$$
                 d=\chi(1)>0,\qquad k=\langle\chi,\chi\rangle_G .
$$
Support here rules out every one-dimensional constituent, even with a negative coefficient. Use Artin formalism at every place. The results apply to a genuine irreducible doublet and to the signed comparison below. Our location assumption is ERH for top fields $K(\zeta_h)$ for **all** $h\ge1$, including auxiliary moduli. One can enlarge K first. Only the latter condition or an appropriate substitute authorizes the prime cancellation used below. No holomorphy of nonlinear irreducibles in the open strip is assumed.

Write $L=\log X$ for $m\in[X,2X]$. Restrict to $(m,M)=1$, with M any fixed multiple of the ramified primes and the specified primes of [R10 (185)](ROUND10_REPORT.md#L3798). Use primitive Dirichlet characters $\psi$ of these moduli, any one parity, and $\psi(\ell_i)\in U_i$ for any fixed distinct primes and nonempty open arcs. Use a fixed nonnegative smooth weight $w(m/X)$ supported in $(1,2)$, not identically zero. Write $\mathbb E$ for the weighted mean on these rows, and $\mathbb E_0$ for that before parity and angle prescriptions. The mass is $\asymp X^2$ in both cases, as shown below. All uniform integrability estimates hold also with bounded nonnegative weights dominated by a constant times the unweighted dyadic measure $X^{-2}$ per row, without requiring a lower bound for the mass in that convention.

Denote by $D_\psi(\gamma)$ the **net signed order** of the completed $L(\chi\otimes\psi)$ at $1/2+i\gamma$. The conductor on these coprime twists is $N m^d$ for fixed positive N (an Artin conductor ratio), and the gamma product is fixed on each parity. In a fixed Brauer list use primitive Hecke lines twisted by the norm. At primes of m the fields are unramified, norm maps on units preserve conductor exponent, and every inducing character becomes ramified there. Thus for large X the lines are nonprincipal and the rational Euler coefficients of each line are twisted by the same $\psi$, with zero at primes of m. The hypothesis puts all their completed zeros on the line. For instance each line factors over $K(\zeta_m)$ as a character of a subgroup, and in the abelian zeta factorization above its fixed field the other factors have no poles in the strip. Equivalently use cyclic restriction of the top-field order character. When applying this to a subgroup H with a linear character, use first the zeta of the fixed field of its kernel, which divides the top zeta in the strip by Aramata–Brauer for the normal extension over that field. Endpoints cause no orders, by Hecke nonvanishing and reflection. Consequently $|D_\psi|$ is dominated by a **positive** sum of zero measures with the fixed absolute Brauer coefficients.

Here are two bounds that keep the test on actual twists. For $g\in C_c^\infty(0,\infty)$ put
$$
 S_g(t)=\sum_p' \frac{\log p}{L\sqrt p}\,g(\log p/L)\,
                 \chi(\mathrm{Fr}_p)\psi(p)p^{-it}.                         \tag{1}
$$
Omit only a fixed finite set containing the bad primes. For every fixed positive integer h, uniformly on the real axis,
$$
 \left\|\sum_{|\gamma-t|\le1/L}|D_\psi(\gamma)|\right\|_h+
 \|S_g(t)\|_h \ll_{h,g} 1+\log(2+|t|).                                    \tag{2}
$$
The first estimate also holds for the positive Brauer majorant. For the latter apply the explicit formula to each line with a nonnegative Schwartz function of $L(\gamma-t)$ bounded below by one on $[-1,1]$. Choose Fourier support $[-b,b]$ with b as small as needed, by dilating a square. The conductor and gamma terms cost $O_b(1+\log(2+|t|))$. The powers $p^v$, $v\ge2$, cost $O_b(1)$ by $\sum_{p\le x}(\log p)/p\ll\log(2x)$. Each remaining prime sum has squared coefficient sum $O_b(1)$ by partial summation. Choose $2j\ge h$, $bj<2$. Its jth power has length at most $X^{bj}$ and squared coefficient sum at most $j!$ times the jth power of that bound, by unique factorization. Apply the multiplicative large sieve to this power over all primitive characters through $2X$, with its factor $m/\varphi(m)\ge1$. This proves the local count bound. Now use the one-sided explicit formula with transform g after rescaling, for the signed product itself. The inverse transform has Schwartz decay on the same scale. Summing (2)'s count estimate over consecutive cells with these weights, and paying the same gamma and power costs, bounds (1) with **any fixed** support. This second use needs no short-length restriction.

In particular for a fixed polynomial P in finitely many such $S_g(t)$, its absolute moments cost at most fixed powers of $1+\log(2+|t|)$. On each cell of length $1/L$ one can put the supremum in these bounds. Indeed $S'_g(t)/L=-i S_{u g}(t)$, with $u$ the argument of g. Apply the fundamental theorem of calculus and Minkowski on that cell. Thus for any such polynomial,
$$
 \mathbb E_0\!\sum_{\gamma\in I}|D_\psi(\gamma)|\,|P(\gamma)|^h
       \ll_h (1+L|I|)(1+\log(2+|t|))^{C_h}                                \tag{3}
$$
on intervals I of length at most one about t, including before the additional prescriptions. The same bound holds for the $L^h$ norm of the sum with $|P|$ in place of $|P|^h$. Use Hölder on each cell. These are moment bounds and allow high multiplicity and clustering.

### 1.2 The length-two calculation, including the complementary divisors

**PROVED-FULL [theorem | unchecked | class], under §1.1.** We give the off-diagonal argument because using Gaussian independence past the elementary orthogonality range without it could change the sign.

Use a fixed number of prime slots to form two positive integers A, B, with fixed positive multipliers allowed. A singleton slot has coefficient
$$
             \chi(\mathrm{Fr}_p)\frac{\log p}{\sqrt p}p^{it}
$$
or its conjugate, times a smooth weight on a dyadic range with a bounded number of derivatives in $p/P$ bounded by powers of L. One may use smooth weights in $\log p/L$ and the normalization $1/L$. Allow also slots of powers $p^v$, $v\ge2$, with coefficients bounded by $C(\log p)p^{-v/2}$, or fixed-prime factors of that size with $v\ge1$. The good-prime powers use traces at $\mathrm{Fr}_p^v$. Frequencies may vary by slot. Suppose both sides have length $\le X^{2-\epsilon}$ throughout the boxes, with $\epsilon>0$ fixed. For either sign $\xi=\pm1$, average
$$
                \psi(A)\overline{\psi(B)}\psi(\xi)
$$
over $\mathbb E_0$, with these weights, omitting $A=\xi B$. The result is $O(X^{-c}(1+\log(2+\max|t|))^C)$ for some $c>0$. The bound tolerates powers of L and a logarithmic number of smooth dyadic subdivisions in each variable. Implicit constants depend on the fixed data, including the multiplier pair. In particular the masks obtained from **fixed** Fourier polynomials on the phase coordinates are allowed.

**Single prime input.** For every Dirichlet character $\eta$ of modulus Q, including principal and imprimitive ones, a singleton sum with the extra factor $\eta(p)$ costs at most
$$
                    O\big((L+\log(Q(2+|t|)))^C\big).                         \tag{4}
$$
Indeed replace $\eta$ by its primitive character, removing the primes dividing Q at logarithmic cost. Apply the smoothed explicit formula to the twist over the fixed Brauer list, with weight $p^{-1/2+it}$ times the dyadic cutoff. The conductors are $\ll (2Q)^C$ by the fixed fields and norm twist. Poles at one from inducing lines cancel in the signed sum, since no irreducible in $\chi$ can become trivial on twisting. The same holds at zero for the completed factors. Mellin integration by parts bounds a zero contribution by a power of L times $(1+|\gamma+t|)^{-3}$, using location, and the absolute list has $O(\log(2Q(2+|y|)))$ zeros per unit at y. The gamma integral has the same logarithmic bound by the digamma estimate. Equivalently use a positive log-ray transform, supported away from zero, so the reciprocal prime term vanishes. Treat bounded primes separately. Higher powers and bad factors cost powers of L absolutely. This proves (4), including uniformity for additional Mellin frequencies of either sign. A one-dimensional constituent could introduce a term of size $\sqrt P$ here.

**Measure and the small divisors.** The total row mass divided by $X^2$ before prescriptions tends to
$$
 \int_0^\infty xw(x)\,dx\ \prod_{p\mid M}(1-1/p)
                               \prod_{p\nmid M}(1-1/p^2)^2>0 .
$$
This follows from $\varphi^*=\mu*\mu*\mathrm{id}$ for primitive counts, summing the last factor first and using absolute convergence of both inverse-square sums. Orthogonality of primitive characters gives the unnormalized kernel
$$
 \sum_{d,r\ge1}\mu(r)\varphi(d) w(dr/X)
       \mathbf1_{(dr,MAB)=1}\mathbf1_{d\mid A-\xi B}.                       \tag{5}
$$
For fixed $A\ne\xi B$ this is $O_{A,B}(X)$. Fourier approximation thus gives uniform independent phases and half mass per parity asymptotically. The boundaries of the arcs have measure zero.

In (5) split d by a smooth cutoff on $d/X^{1-\eta}$ which is one up to 1 and zero from 2 on, with $0<\eta<\min(\epsilon/2,1/2)$. In the lower part sum r by Mellin inversion. Besides the transform of w the integrand is
$$
          (X/d)^s \zeta(s)^{-1}\prod_{p\mid MAB}(1-p^{-s})^{-1}.
$$
Shift to $\Re s=3/4$. RH follows from the hypothesis. A polynomial bound on $1/\zeta(s)$ here suffices and follows for large imaginary part by applying Borel–Carathéodory to $\log\zeta$ on disks about $2+i\Im s$ with radii strictly between $5/4$ and $3/2$. The transform of w decays rapidly. For fixed d use character orthogonality modulo d for the congruence and the unit restriction, as a normalized average. Split slots according to equality of primes, including the primes in the fixed multipliers and M. Slots with repeated primes or powers are summed absolutely at polylogarithmic cost, since two occurrences cost at most $(\log p)^C/p$. Remaining singletons get the one local factor $(1-p^{-s})^{-1}$. It differs from one by $O(p^{-3/4})$, which costs a bounded sum with the basic prime weight. Enforce remaining distinctness by inclusion-exclusion, again charging collisions absolutely. Thus (4) applies separately to every surviving singleton. The same bound holds for the subtracted diagonal, on which there are no free singletons. Up to the logarithmic factors the total before normalizing is
$$
           \ll \sum_{d\le2X^{1-\eta}} d (X/d)^{3/4}
                  \ll X^{2-5\eta/4}.                                       \tag{6}
$$
This step needs cancellation in r as well as in the prime sums.

**Large divisors.** Here $r\le2X^\eta$. Fix r and again first fix repeated primes, powers and coincidences with fixed prime labels at absolute cost. Then $G_0=(A,B)$ is fixed on each pattern. Write $A=G_0 a,B=G_0 b$, so $(a,b)=1$. Require $(r,MAB)=1$ by exclusion, and $(d,MG_0)=1$ by inclusion-exclusion on $e\mid MG_0$, $e\mid d$. There are boundedly many squarefree e, even for high powers. The rest of $(d,ab)=1$ follows automatically when $d\mid a-\xi b$. On this off-diagonal put
$$
       q=|a-\xi b|/d,\qquad
       \varphi(d)=d\sum_{h\mid d}\frac{\mu(h)}h.
$$
The remaining divisibility is **$q\,\mathrm{lcm}(h,e)\mid a-\xi b$**, not separate divisibilities by q and h. Use normalized character orthogonality for this modulus. Its unit conditions are automatic since $(a,b)=1$. This identity is applied on the distinctness pattern before removing any remaining inequalities by inclusion-exclusion. A new coincidence in that expansion has at least two weights, and may be summed absolutely after separation. All moduli are polynomial in X.

Take N comparable to the larger of the two box scales for a and b, after fixing the repeated labels. Thus $N\ll X^{2-\epsilon}$, $q\ll Nr/X$ and $h\le 2X/r$. Write $\lambda=qX/(rN)$. Separate the smooth remaining amplitude
$$
               d\, w(rd/X)\left(1-\mathrm{cutoff}(d/X^{1-\eta})\right),
                  \qquad d=|a-\xi b|/q,
$$
by two Mellin transforms in a and b. Insert smooth cutoffs equal to one on the respective boxes with fixed enlarged supports in their log coordinates. In those coordinates the amplitude is supported on area $O(\lambda)$, since the derivative of the larger variable has magnitude $\asymp N$, and vanishes near $a=\xi b$. Its derivatives of order j are $O_j((X/r)\lambda^{-j})$ with adjusted constants for bounded $\lambda>1$. Integration by parts bounds the transform by
$$
                \ll_j (X/r)\lambda(1+\lambda(|v_1|+|v_2|))^{-j}.
$$
Thus the integral of its modulus costs $O((X/r)/\lambda)=O(N/q)$, up to logarithms even with the factors from (4). In fact $\lambda^{-1}$ is at most polynomial in X. This estimate covers very close a and b. The character and Mellin factors now separate in the original prime slots, so (4) applies. Consequently the upper part before normalization costs, up to logarithms,
$$
         \ll \sum_{r\le 2X^\eta}\ \sum_{q\ll Nr/X}
                       \sum_{h\le2X/r}\frac{N}{hq}
                   \ll X^{2-\epsilon+\eta}\log^2(2X).                       \tag{7}
$$
The estimate uses the upper bound on N uniformly if the fixed labels vary. All absolute collision costs already noted are polylogarithmic. Together (6) and (7) prove the claimed saving. The proof makes **no** claim at the endpoint of the length interval.

**Small controls.** The parity obstruction with $A=B=1,\xi=1$ has full mass, while the other sign has zero limiting mass. For $A=18,B=6,d=4$ the congruence alone holds and units fail. At $q=h=2,e=1,a=3,b=1,\xi=1$ the separate conditions hold but $qh\nmid a-b$. With $a=5$ the product condition holds. These cases detect the two coprimality and divisibility pitfalls.

### 1.3 A sharp signed mean on the original Euler labels

**PROVED-FULL [theorem | unchecked | class], under §1.1.** Fix $0<R\le2$. Use a holomorphic polynomial $P_\psi(t)$ in the sums (1), allowing a constant. In each monomial require that the **sum** of the upper support endpoints of its factors be strictly less than R. In particular the polynomial has length $\le X^{R'}$ for some fixed $R'<R$. Let $Z(g)$ be centred circular complex Gaussian linear coordinates with covariance
$$
     \mathbb E_G Z(g)\overline{Z(h)}
         =\int_0^R g(u)\overline{h(u)}\,d\mu(u),\qquad d\mu(u)=ku\,du .
$$
Set $P_G=P(Z)$ with exactly the same coefficients, and $Z_*=Z(\mathbf1_{(0,R)})$. The inner product below is linear in its first argument. For every real Schwartz f of integral one with compactly supported Fourier transform,
$$
 \begin{split}
   \mathbb E |P_\psi(t)|^2 &\longrightarrow \|P_G\|_2^2,\\
   \frac{2\pi}{L}\mathbb E\sum_\gamma D_\psi(\gamma)
                    f(\gamma)|P_\psi(\gamma)|^2
      &\longrightarrow d\|P_G\|_2^2-
                         2\Re\langle Z_* P_G,P_G\rangle .                    \tag{8}
 \end{split}
$$
The first limit holds for fixed t. The same holds after translating f. One does not have to assume any statistical independence of orders and Euler coefficients. In fact the second term on the right records a correlation of main-term size.

Expand in monomials, first on the full dyadic family with a fixed Fourier monomial in the prescriptions. By §1.2 only exact equalities of positive products can remain, so the odd sign in the parity projection has zero contribution. Without an extra prime, the phase multipliers force the constant Fourier mode because all window primes tend to infinity. Nonrepeated primes must be paired across the two sides. A prime occurring more than twice costs $o(1)$ by absolute summation since it is $\ge X^{c_0}$ for some fixed $c_0>0$. The row mass lost by imposing $(m,AB)=1$ on any one such paired product is $O(\sum_{p\mid AB}1/p)=o(1)$ relatively, using the trivial count $\varphi^*(m)\le m$. Each pair costs
$$
   \sum_p'\frac{|\chi(\mathrm{Fr}_p)|^2(\log p)^2}{pL^2}
                   g(\log p/L)\overline{h(\log p/L)}
          \longrightarrow \int g\overline h\,d\mu
$$
by fixed-field Chebotarev and partial summation. The pairings give exactly the complex Gaussian second moment of the polynomial, including the factorials for repeated factors. The archimedean part of the signed explicit formula then contributes just $d\|P_G\|_2^2$, since $\log(Nm^d)=dL+O(1)$ and the gamma term costs $O(1/L)$ after normalization by (2).

For the prime part take $\widehat f(x)=\int f(t)e^{-ixt}dt$. For prime power $p^v$ the first half uses
$$
   -\frac{\log p}{L p^{v/2}}\operatorname{tr}
       (\mathrm{Fr}_p^v\mid\chi^{I_p})\ \widehat f(\log(p^v A/B))
$$
times the coefficients of the two monomials and $\psi(p^v A)\overline{\psi(B)}$. Here A, B denote just their products before the phase multipliers. The other half gives its conjugate after swapping the monomials. At primes dividing m the displayed twist vanishes. Use a smooth dyadic partition in the integers carried by the slots, in particular in the full power for a power slot. Only boxes with $p^v A\asymp B$ somewhere on the box can contribute, so both enlarged sides throughout such a box have length $O_f(X^{R'})$, also with fixed phase multipliers. Undo the transform of f on that box, then use §1.2 and integrate the polylogarithmic bound against $|f(t)|$. In the diagonal, a prime in the fixed multiplier set costs $O(1/L)$ after summing even all its powers. For a growing prime the only surviving phase mode is constant. If $v\ge2$ the other side must contain v copies of that prime, so these diagonals vanish in the limit as well. The remaining equalities have $\widehat f(0)=1$. They give exactly the pairings for multiplication by $Z_*$ on the left. This argument **retains** the powers and the two signs of the explicit formula. It does not discard prime squares from any individual matrix.

Finally pass from fixed Fourier polynomials to the prescribed arcs. The normalized readings, also in the archimedean integral, have bounded second moments by (2)–(3). Use continuous approximation in squared mean on the torus with boundaries of measure zero, the phase convergence proved from (5), and Cauchy–Schwarz. The parity and phase density cancels in the conditional mean. This proves (8).

**Exact boundary of this test.** Among nonzero $P_G$ in (8) the infimum of the second limit divided by $\|P_G\|_2^2$ is
$$
                           d-R\sqrt{k}.                                     \tag{9}
$$
Here the infimum can use more and more factors, but each individual test is fixed before $X\to\infty$. To see this, write the degree-j symmetric kernel as $H_j(u_1,\ldots,u_j)$, symmetrizing the products of the functions in each monomial, without a factorial in the polynomial. It is supported on $\sum u_i<R$. By Gaussian pairing,
$$
 \|P_G\|_2^2=\sum_j j!\int |H_j|^2\,d\mu^j,\qquad
 \langle Z_*P_G,P_G\rangle=\sum_j(j+1)!\int
            H_j(U)\overline{H_{j+1}(U,u)}\,d\mu^j(U)d\mu(u).
$$
In the second integral use only $u<R-\sum U$ and bound twice the real product by
$$
             \frac{|H_j(U)|^2}{(j+1)\sqrt{k}\,u}
                   +(j+1)\sqrt{k}\,u\,|H_{j+1}(U,u)|^2.
$$
Integration gives a cost $\sqrt{k}(R-\sum U)$ in the first term. Symmetry gives $\sqrt{k}\sum U$ on reindexing the second term at the same degree. These add to $R\sqrt k$. For sharpness restrict each coordinate to $u>\delta$ and put
$$
          H_j(U)=\frac{\mathbf1_{\sum U<R}}{j!}
                         \prod_{u\in U}\frac{\mathbf1_{u>\delta}}{\sqrt{k}\,u}.
$$
Only finitely many degrees occur and $H_0=1$. Equality holds on every allowed addition, with loss at most $\sqrt k\,\delta$ per unit squared norm from omitted upward intervals. Approximate these kernels in $L^2$ by symmetrized sums of products of smooth functions on open boxes of total upper endpoint below R, first staying inside the simplex. Both quadratic forms are continuous for these finitely many degrees. Let $\delta\downarrow0$ after taking the infimum. Using just one fixed degree cap in this step would not justify sharpness.

The same upper bound on the prime pairing has a direct arithmetic version for **arbitrary** complex coefficients $b_n$, $n\le Y$, before taking the off-diagonal error. With $a(p,v)$ the inertia trace, allowing any twist of modulus coprime to the fixed conductor, one has
$$
  2\Re\!\sum_{p^v n\le Y}\frac{a(p,v)\log p}{p^{v/2}} b_n\overline{b_{p^v n}}
         \ \le\ (\sqrt k\log Y+O_\chi(1))\sum_n|b_n|^2.                       \tag{10}
$$
Charge $\sqrt k\log p$ to the upper vertex and $|a(p,v)|^2\log p/(\sqrt k p^v)$ to the lower. At a vertex n the first sum is at most $\sqrt k\log n$ by unique factorization, and the second at most $\sqrt k\log(Y/n)+O(1)$ by fixed-field Chebotarev with a summable remainder, paying $v\ge2$ absolutely. Twisting cannot increase any absolute trace. No assertion about general off-diagonal cancellation for arbitrary coefficients is made. In particular (9) rules out negativity **in this family of signed means** for a genuine doublet, even though the open-length infimum when $R=2$ is zero. It does not prove tightness of a rowwise index.

**Controls.** At $P=1$ the second limit is d. At $d=k=2$ use smooth cutoffs approaching the indicators of $(0,1)$ and $(1,2)$ from the inside, denoting the two sums by U, V. Take
$$
                         P=1+(U+V)/2+U^2/4 .                                \tag{11}
$$
The limiting variances of U,V are 1 and 3. The squared norm is $17/8$, the doubled pairing is $9/2$, and the signed limit is $-1/4$. For finite smooth tests it remains negative. For example take values in $[0,1]$ equal to one after removing $1/1000$ from each end, and zero very near the endpoints. In the pairing each covariance with $Z_*$ is at least its corresponding variance. If the variances are x,y, a sufficient upper bound on the signed limit is $2-(x+y)/2-x^2/4<0$ at the resulting lower bounds. At $k=1,d=2$ (9) forbids this sign. The transition for a negative mean is exactly $R=d/\sqrt k$, with strict inequality needed for this argument.

### 1.4 Linear negative index on actual twist matrices for $d<2\sqrt k$

**PROVED-FULL [implication | unchecked | class], under §1.1.** Fix any real centre a. Use exactly the signed Toeplitz construction in [R10 (257)–(260)](ROUND10_REPORT.md#L4936), using the actual conductor $Nm^d$ and actual gamma product when the input is virtual. In detail $l=\log m$, $n=\lceil Bl\rceil$, $z(t)=e^{it/2}$,
$$
 K_n(t)=c_n(\sin t/t)^{2n},\qquad \int K_n=1,\qquad
 W_n=\mathbf1_{[-2,2]}*K_n .
$$
Use entries indexed by $0\le j,h<n$,
$$
 (T_\psi)_{jh}=\sum_\gamma D_\psi(\gamma)W_n(\gamma-a)z(\gamma-a)^{h-j}.     \tag{12}
$$
These are the finite prime-power entries of (258), with the indicated conductor and gamma factors. Indeed the Fourier support of $W_n z^{h-j}$ lies in $[-2n-|h-j|/2,2n+|h-j|/2]$, so $m^{3B}$ suffices for all large m. The explicit formula applies by multiplying by smooth band-limited squares tending to one with bandwidth tending to zero, using the summable real tail and the finite union of prime-power ranges for fixed m. Thus no uniform numerical approximation of the zero sum is a premise.

If $d<2\sqrt k$, then for **every** $B>2d/\sqrt k$ there is $c>0$ such that on $\ge cX^2$ of the prescribed rows on every sufficiently large dyadic block,
$$
                   \#\{\lambda(T_\psi)<-c\log m\}\ \ge c\log m .             \tag{13}
$$
The assertion is stable under Hermitian entry errors $o(1)$, in particular at both precisions of R10. It implies failure of tightness even at the larger eigenvalue threshold (263) and on **every** sequence of long logarithmic blocks. Indeed the dyadic count gives a fixed lower bound after weighting by $m^{-2}$ on each full dyadic piece. This proof does not use R10's analytic nonmatching converse.

**A positive test operator.** Choose $d/\sqrt k<R<\min(2,B/2)$ and P in (8) with strictly negative signed limit. Take nonnegative f of integral one concentrated about a, obtained by dilating a nonnegative band-limited Schwartz function about a by a large **fixed** factor A. Write
$$
       F_\psi(t)=\sum_{r\in\mathbb Z} f(t+4\pi r)|P_\psi(t+4\pi r)|^2 .
$$
By the Fourier support of f and the differences of the polynomial frequencies, this is a nonnegative trigonometric polynomial in $z(t-a)$ of degree at most $D=\lceil 2R L\rceil$ for all large X. Here the strict support gap $R'<R$ absorbs the bandwidth of f. Also
$$
          \mathbb E \int_{\rm per} F_\psi(t)^2\,\frac{dt}{4\pi}\ll_A 1
$$
by (2) and Minkowski on a period about a. For sufficiently large A, (8) implies
$$
        Y_\psi=\sum_\gamma D_\psi(\gamma)W_n(\gamma-a)F_\psi(\gamma),
         \qquad \mathbb E Y_\psi\le-c_1 L,\qquad
                     \mathbb E |Y_\psi|\ll_A L .                            \tag{14}
$$
For details, $0\le W_n\le1$, $1-W_n(x)\ll e^{-c_2 n}$ for $|x|\le1$, and $W_n(x)\ll e^{-c_2 n}(1+|x|)^{-4}$ for $|x|\ge3$, by $c_n\ll\sqrt n$ and the strict sinc bound away from zero. In $|x|\le3$ all noncentral translates have arguments separated from the centre by $\gg 1+|r|$. The central test outside $|x|\le1$ has correspondingly small tails. By (3), also for $P(\gamma+4\pi r)$ using the translated cell estimate and Hölder, the total expected loss there and from the original outer tail is $O_j(L A^{-j})$ for each j, plus $O_A(L e^{-c_2 n})$. Beyond $|x|=3$ the periodized weight times $W_n$ costs $O_A(L e^{-c_3 L})$ by summing the unit-interval bounds. The main term of (8) is independent of A.

Write $F_\psi=|Q_\psi(z)|^2$ by Fejér–Riesz. For $0\le j<n-D$ take the coefficient vectors $u_j$ of $z^jQ_\psi(z)$ padded in the **original** monomial space. Put $C_\psi=\sum_j u_j u_j^*$. Then
$$
     \operatorname{tr}(T_\psi C_\psi)=(n-D)Y_\psi,\qquad
     \mathbb E\operatorname{tr}(C_\psi^2)\ll L .                             \tag{15}
$$
For the second bound the quadratic form of C on a polynomial v is bounded by $\int_{\rm per} F_\psi |v|^2\,dt/(4\pi)$ by Bessel. For a nonnegative multiplier H the trace of power $b\ge1$ of its compression to these n monomials is at most $n\int_{\rm per} H^b dt/(4\pi)$, by Jensen in an eigenbasis and the constant sum n of squared basis values. Use monotonicity of ordered eigenvalues and $b=2$. Summing the shifts in (15) preserves the signed reading exactly. Simply truncating a convolution matrix could taper the high frequencies.

**A fourth moment on the row spectrum.** For $S=T_\psi/L$,
$$
                         \mathbb E\operatorname{tr}|S|^4\ll L.              \tag{16}
$$
Indeed for every polynomial v of degree below n on this circle,
$$
 |v(z(x))|^2\ll n\int_{\rm per}|v(z(t))|^2
              (1+n\,{\rm dist}_{4\pi}(t,x))^{-4}\,\frac{dt}{4\pi}.
$$
Use convolution with the Fourier multiplier $\theta(j/n)$, smooth, one on $[-1,1]$ and zero off $[-2,2]$. Its kernel is $O(n(1+n\,{\rm dist}_{4\pi})^{-4})$ by summation by parts, and Cauchy–Schwarz gives the bound. Hence both S and $-S$ are dominated by the compression of the nonnegative multiplier
$$
           C_B\sum_\gamma |D_\psi(\gamma)| W_n(\gamma-a)
                   (1+n\,{\rm dist}_{4\pi}(t,\gamma-a))^{-4}.
$$
Its fourth moment is bounded uniformly in t and X. In each period cover by cells of length $1/L$ starting at the nearest translate of t, sum (2) with the fourth-power decay in the cell index, then sum the periods with the decay of $W_n$. Here $n\asymp_B L$ uniformly, including across rows. Use the compression bound above on the two signs to get (16).

By $n-D=(B-2R)L+O(1)$, (14)–(15) give $\mathbb E\operatorname{tr}(-S C_\psi)\gg L$. In an eigenbasis of S the eigenvalues in $[-\tau,0]$ contribute at most $\tau\,\mathbb E\operatorname{tr} C_\psi=O(\tau L)$ and positive eigenvalues cannot increase the reading. For $I_\tau=\#\{\lambda(S)<-\tau\}$ the remaining contribution is bounded by
$$
   (\mathbb E\operatorname{tr}|S|^4)^{1/4}
   (\mathbb E\operatorname{tr} C_\psi^2)^{1/2}(\mathbb E I_\tau)^{1/4}
$$
by Hölder, since the squared diagonal sum is at most the squared Frobenius norm. Take $\tau>0$ small and fixed. Thus $\mathbb E I_\tau\gg L$. As $I_\tau\le n\ll L$ and the weight is bounded, this proves (13). Entry errors as stated have norm $o(L)$.

**Non-vacuity and boundary.** A single positive unit order gives a positive semidefinite rank-one reading if its weight is positive. A single negative one gives one eigenvalue $-n W_n$, with the transition at weight zero. Two opposite equal orders at the same ordinate have net rank zero. The spectral step needs a persistent negative **mean** plus moment bounds. A rank-one matrix $-L^2 e_1e_1^*$ paired with $C=I$ would pass the mean comparison alone, while violating (16). At the arithmetic boundary $d=2,k=1$, (9) reaches zero only in the limit of tests. For $d=k=2$ even (11) gives (13) for $B\ge4$, and the full calculation gives every $B>2\sqrt 2$.

### 1.5 A degree-two comparison with every power, root number and twist

**PROVED-FULL [counterexample | unchecked | class], under §1.1 for the index conclusion.** Let $G=\mathrm{SL}_2(\mathbb F_5)$ and let a denote one defining complex doublet in $\mathrm{SU}_2$, with $c=4_s=\mathrm{Sym}^3 a,\ d_s=6_s=\mathrm{Sym}^5 a$. Use the [nine-class table](../../wave-20/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L168-L188). Consider the *input to the L-function*
$$
      \chi=\Psi_{73}=d_s-c,\qquad \chi(g)=\operatorname{tr} a(g^5),
                   \qquad d=2,\quad k=2.                                   \tag{17}
$$
The trace identity follows by subtracting the two strings of torus weights. Both higher symmetric powers are irreducible and distinct by the table. On every cyclic subgroup the input is the sum of the fifth powers of the two eigencharacters and has determinant one. More strongly, on a proper subgroup of order prime to five its character agrees with a, since $5\equiv\pm1$ modulo each element order $1,2,3,4,6$ separately. Every proper subgroup of order divisible by five lies over a subgroup of the dihedral normalizer of a 5-cycle in $A_5$. Indeed six Sylow fives would force order at least 30 downstairs, impossible for a proper subgroup by simplicity. A proper surjection onto $A_5$ would split the double cover, impossible by the unique involution in G. Upstairs the binary normalizer has presentation $x^{10}=1$, $y^2=x^5$, $yxy^{-1}=x^{-1}$. On it (17) is the sum of the two lines $x\mapsto-1,\ y\mapsto\pm i$, as is checked on the two cosets of $\langle x\rangle$. This explains the [75/75 check](../../wave-20/ACTIVE_ERRATA.md#L186) without projecting away the centre.

Use the [41959 binary lift](../../wave-20/astra63_w20_audit_w20_big5_turn1_and_theorems.md#L94-L110), with tame inertia $C_3$, decomposition inside $C_6$, and complex conjugation $-I$. These are inherited arithmetic input data. The proof works for any realization with these local properties. At the bad finite prime the local representations in (17) and a coincide, and the dimension of inertia invariants is zero. Equivalently the two symmetric powers each have two such invariants with the same Frobenius. The conductor is $41959^2$, gamma product $\Gamma_{\mathbb R}(s+1)^2$, and at all good primes every power comes from a genuine local rank-two polynomial with determinant one. At fresh primes dividing m the tensor with $\psi$ has no inertia invariants, and the conductor becomes $41959^2m^2$. The gamma parity changes exactly as for a. Even the global root numbers agree with those for a on each such twist. At old ramification and infinity this follows from the local equality. At each fresh ramified prime the formula for the epsilon factor of a ramified line twisted by an unramified line depends on the latter only through its value on a uniformizer raised to the conductor exponent for the standard additive character. Multiplication over the two eigenlines cancels this dependence by determinant one. All other finite factors are unramified. Thus one cannot rescue a proof from just the local positivity tests by adjoining the common conductor, parity, root numbers, actual Euler unfolding, all twist reflections and the location input.

By (13) this signed input has linear negative index for **every** $B>2\sqrt2$, with negative eigenvalues of order at least $\log m$ in modulus on a positive proportion in every prescribed product. It cannot satisfy an upper decomposition of the prime excess by a positive correction of tight rank and an $o(\log m)$ operator error there. Indeed intersect the kernel of the correction with the negative spectral subspace. This assertion also holds for any pullback whose pulled-back error has that bound. Conversely, an exact match to a cuspidal form gives a positive semidefinite matrix by (12). The control a has $k=1$, and (9) does **not** yield the desired rowwise positivity for a. The distinction is forced at the level of global characters. On a perfect group with no trivial coefficient in a degree-two virtual input, $k=1$ means an actual irreducible doublet, since it means exactly one coefficient $\pm1$ and the degree is positive. For every other such input $k\ge2$ and the obstruction applies. An order-five element gives a further small witness. Its fifth power has trace two, so a genuine unitary realization of (17) would kill all its conjugates, inconsistent with the spin central character.

The use of (17) as a **target character** here is different from inserting the vector of its coefficients as a formal **divisor** on the original field. The second use gives $D_{73}=-2$ and is considered below. The first constructs actual meromorphic Artin quotients, with possibly complex Dirichlet twists. It is outside the irreducibility quantifier of [row 04](../../../statements_only/statements_only/ArtinHolomorphy.lean#L31-L51) and outside the genuine permutation differences of [row 10](../../../statements_only/statements_only/DedekindConjecture.lean#L8-L23). No negative order of a genuine irreducible has been deduced.

### 1.6 A conductor-uniform one-sided detector

**PROVED-FULL [implication | unchecked | class], under §1.1.** We independently derive the comparison used here, keeping the [single-function proposal](../../wave-21/progress_validation_wall2.md#L174) fenced. With completed function $\Lambda_\psi$, let
$$
 \Pi_\epsilon(x)=\frac{\epsilon}{\pi(\epsilon^2+x^2)},\qquad
 M_\epsilon(J)=\int_J[-(\Pi_\epsilon*D_\psi)(t)]_+\,dt,\qquad
 (\Pi_\epsilon*D_\psi)(t)=\frac1\pi\Re\frac{\Lambda_\psi'}{\Lambda_\psi}
                                         (1/2+\epsilon+it).                 \tag{18}
$$
The identity holds under location for all positive $\epsilon$. For each nonprincipal completed Hecke line, order one and the genus-one product give the sum of the indicated real Cauchy kernels plus a real constant. Indeed the real parts of the convergence terms sum absolutely by the unit count. Conjugate reflection about the line gives zero real logarithmic derivative on it away from the divisors. Taking the limit there forces the constant to vanish. Add with the signed Brauer coefficients. No self-duality of the twist is needed.

One can read (18) at a **fixed fraction of the mean spacing** on the counterexample. If $\epsilon=c/L$ for a fixed sufficiently small $c>0$ and $d<2\sqrt k$, then for any fixed nonempty open bounded J there are constants $b>0$ and $\gg X^2$ prescribed rows with
$$
                                  M_\epsilon(J)\ge b L .                     \tag{19}
$$
The assertion includes $\epsilon=c/\log m$ by the same estimates, or via the semigroup comparison below. It also holds for the nonnegative band-limited smoothing described below with a sufficiently small scale constant.

To verify this, take a negative test in (8), with f nonnegative and concentrated inside J. In (8) replace the signed measure by $\Pi_{c/L}*D_\psi$. The right side changes only by replacing $Z_*$ with $Z(e^{-cu}\mathbf1_{(0,R)})$. Indeed convolve the test $f|P|^2$ before applying the explicit formula. The normalized conductor integral is unchanged, the gamma integral is $o(1)$ in mean by (2) and the logarithmic growth of the digamma, and the prime coefficients acquire $e^{-cv\log p/L}$. The transform stays compactly supported. Smooth approximation by multiplication in t by a band-limited Schwartz square tending to one works at each fixed m, by the quadratic tail of the convolved test and unit zero counts. The extra factor is harmless in (4), and the surviving diagonal has exactly the indicated multiplier. Continuity as $c\downarrow0$ gives a strictly negative mean. For (11), $c=1/100$ works with the stated trims, since the positive pairing is decreased by a factor at worst $e^{-2c}\ge1-2c$.

Here are the details converting that mean to (19). For each fixed h, the $L^h$ norm over the rows of $(\Pi_{c/L}*|D_\psi|)(t)$ is $\ll_{h,c} L(1+\log(2+|t|))$ by (2), summing inverse-square weights on cells of size $1/L$. Hence the contribution of the complement of J to the normalized integral against $f|P|^2$ can be made arbitrarily small by concentrating f, independently of the new limit. By Hölder, the part on J with $|P|^2>H$ costs $O(1/H)$ after normalization, with a constant depending on the test. Choose H large and fixed. The remaining negative contribution is at most $H\|f\|_\infty M_\epsilon(J)$. Thus $\mathbb E M_\epsilon(J)\gg L$, and the same cell bound gives second moment $O(L^2)$. This proves (19). It forces linearly many pole copies on a fixed enlargement of J, by integrating the positive kernel and using the deterministic unit bounds outside. For $c/\log m\le c/L$, use $\Pi_{c/L}=\Pi_{c/\log m}*\Pi_{c/L-c/\log m}$ on an inner interval. The negative part is convex and the leakage from outside J costs $O(1)$ by the fixed gap, the semigroup and the unit count. This justifies the variable scale assertion.

There is a sharper separation for a genuine doublet in this **mean test**, for any fixed $c>0$. In the proof of (9) use the weight $(j+1)\lambda\sqrt k\,u$ on the higher vertex for a constant $\lambda>0$. The damped pairing per unit norm is bounded above by
$$
 \sqrt k\,\max_{0\le s\le R}
     \left\{\lambda s+\frac{1-e^{-2c(R-s)}}{2c\lambda}\right\}.             \tag{20}
$$
At $\lambda=1$ the maximum occurs only at $s=R$ and equals $R$. For $\lambda<1$ sufficiently close to one the maximum is strictly smaller. Indeed the derivative in $\lambda$ is strictly positive near $(s,\lambda)=(R,1)$, and on the remaining compact interval one has strict slack at $\lambda=1$. Thus at $d=2,k=1,R=2$ every fixed positive damping leaves a **uniform** positive gap in the limiting normalized mean, for every such polynomial. This says nothing about arbitrary twist-dependent choices of the test or uniformity of convergence in its degree.

**Compact prime support.** Let $K\ge0$ be Schwartz of integral one, with smooth Fourier transform supported in $[-1,1]$, obtained as a square. Either use $K_\epsilon(t)=\epsilon^{-1}K(t/\epsilon)$ or use $\Pi_\epsilon*K_\epsilon$ as smoothing kernel in place of $\Pi_\epsilon$. Each is a rescaling of a nonnegative density bounded by $C/(1+t^2)$. Its transform at $v\log p$ vanishes for $p^v>\exp(1/\epsilon)$. In (19) the diagonal multiplier becomes $\widehat K(cu)$ or $e^{-cu}\widehat K(cu)$, taking K even, and remains close to one for small c. Thus the **virtual** obstruction already occurs in one-sided tests with a polynomial prime cutoff. All the new estimates use the archimedean term and both halves of the explicit formula. No conductor-uniform error from a separate fixed-L-function truncation is presumed.

**Control at the smoothing scale.** On the finite divisor $2\delta_\delta-\delta_0$ with $\delta>0$ the Poisson reading before taking negative part has the sign of
$(t+\delta)^2+\epsilon^2-2\delta^2$. There is no negative part at $\epsilon=2\delta$, but there is an open negative interval around $-\delta$ at $\epsilon=\delta$. Thus one cannot drop the small-scale qualification from the proof of (19) by using only the sign of a smoothed pair.

### 1.7 Tightness at one scale, with a first-prime grid and no optimization

**PROVED-FULL [implication | unchecked | class], under §1.1.** Let $I\Subset J$ be fixed nonempty bounded open intervals, so the closure of I lies in J. Take $l=\log m$, $0<\epsilon\le C/l^2$. In (18) one may use **any** nonnegative probability kernel $H_\epsilon(t)=\epsilon^{-1}H(t/\epsilon)$ with $H(u)\ll (1+u^2)^{-1}$. Write $M_{\epsilon,H}(J)$ for its negative-part integral. One can alternatively sum the negative part on any translated grid of step $\epsilon$ in J, weighted by $\epsilon$, provided $\sum_{j\in\mathbb Z}H(j+x)=1$ for all x. This last condition holds for both compact-frequency kernels of §1.6 by Poisson summation, since their transforms vanish at every nonzero multiple of $2\pi$. Equivalently the continuous periodization has only the constant Fourier coefficient, by absolute convergence of its tails.

Count signed orders as integer copies. Assign a pole copy in I either to a zero copy anywhere at cost $l|\gamma-\gamma'|$, each zero usable once, or to omission at cost one. Let $P_\psi^{\rm copies}(I)$ be the least cost. Then in either convention
$$
                 P_\psi^{\rm copies}(I)\le
                   2 M_{\epsilon,H}(J)+E_\psi,\qquad
      E_\psi\ge0,\qquad \mathbb E E_\psi\ll_{I,J,H,C}1.                    \tag{21}
$$
The error estimate also holds in unweighted dyadic means divided by $X^2$ and hence in the logarithmic measures with weights $m^{-2}/\log(Y/Z)$ for $Z\le m<Y$ and $Z,Y/Z\to\infty$. For this assertion and the proof one only needs location of the Brauer list for the original rows, its elementary zero counts, and (2)'s small-band argument.

**Proof.** Start with a regular mesh of size $1/l$ covering an intermediate compact interval, extended slightly at the ends so its selected cells cover I and lie in J. Move each boundary in a strip of radius $1/(10l)$ to be at distance at least $c/[l(1+N_j)]$ from every order, where $N_j$ counts absolute orders within $3/l$ of the original boundary. Indeed the forbidden subintervals have total length less than the strip for sufficiently small absolute c. Include the two outer boundaries in this rule. Grid sampling atoms, if used, can be allocated at boundary ties either way. Mesh indices and counts using variable l can be controlled in (2) by covering with boundedly many fixed cells of length $1/L$ per index, since $l=L+O(1)$ and the region is bounded.

Call the resulting cells A. Each kernel column has total mass one and tail beyond distance r of size at most $C_H\min(1,\epsilon/r)$, also on the sampling grid. The total mass of absolute columns crossing out of their own cells, and from the exterior into the selected cells, is bounded by
$$
             O\left(l\epsilon\sum_j(1+N_j)^2+l\epsilon\right)
$$
up to enlarging $N_j$ to count the nearest bounded number of mesh cells. For the interior count the columns once, charging escape through either adjacent boundary by its distance rule. For exterior points in a fixed bounded enlargement, those within $2/l$ of the ends use the same rule. The others there cost $O(l\epsilon)$ per column, also bounded by the sum upon extending the mesh through that enlargement. More distant points contribute $O(l\epsilon)$ in total by inverse-square decay into the bounded target and the unit bound $O(l+\log(2+|t|))$. The displayed cost has bounded mean by (2). This estimate integrates escape, without summing a column once per distant cell.

In a cell with n copies join successive distinct locations with gap at most $A_0(1+n)\epsilon$ and use the resulting components. Make all possible opposite-sign pairs within each component. Their total distance cost over the cells is
$$
                         \ll A_0 l\epsilon\sum_{\rm cells}(1+n)^3 ,
$$
of bounded mean by (2). Drop assignments for poles outside I. To bound remaining omissions, partition each cell by the midpoints between successive components. On the pieces belonging to components of negative signed total, integrate the **negative** of the smoothed signed measure. With no smearing the answer would be the sum of the integer deficits. The loss from crossings of cell boundaries has already been charged. Across internal midpoints the error per negative piece is at most $C'_H n/[A_0(1+n)]$, by the tail bound and the distances to its neighboring components, including the loss from its own columns. This bound applies to the union of all other components in the cell. Choose $A_0$ to make it at most $1/2$. Each negative component costs at least **one** omitted copy, so this error is absorbed by half the deficit. The integral over the selected pieces is at most $M_{\epsilon,H}(J)$, proving (21). Positivity of H, integer charges and the bounded local third moment are all used. A direct Lipschitz approximation by a Cauchy kernel could instead lose a logarithm.

**Application conditional on the R10 converse.** For a genuine scalar-at-infinity doublet keep (185) and the all-twist location premise. By [R10 (250)](ROUND10_REPORT.md#L4817), if that still unaudited converse holds, no matching form implies a common positive lower mass above **every** threshold for the distinct-location version of the price, hence also for the copies price in (21). A bounded-mean error is tight. Thus by (21) tightness of **one** such one-sided statistic on one sequence of long logarithmic blocks would force a match. Conversely a match gives identically zero one-sided readings under location. This implication is conditional on R10 only in its use of the nonmatching theorem. No bound on the actual upper tail in the open cases is inferred.

Here is a finite variant. Use $\epsilon=l^{-2}$, the step-$\epsilon$ grid and the even compact-frequency H of §1.6. Sum with weight $\epsilon$ on the grid in J the positive parts of
$$
 \frac1\pi\Re\sum_{p\le e^{l^2}}'
        \frac{\chi(\mathrm{Fr}_p)\psi(p)\log p}{\sqrt p}
               p^{-it}\widehat H(\epsilon\log p)
            -\frac{\log(Nm^d)}{2\pi}.                                       \tag{22}
$$
This costs $O_J(l^2)$ real samples, no maximization. Its difference from the grid reading in (21) has bounded second mean. To see this, first apply the explicit formula with all powers to $H_\epsilon(t-\cdot)$ as in §1.6. The omitted gamma, fixed bad and $v\ge3$ terms are bounded on J by decay of H and absolute convergence. For squares use the elementary argument of [R10 (255)](ROUND10_REPORT.md#L4849). At each fixed m and grid point extend the nonnegative squared modulus to all characters. After division by $\varphi(m)$ split first at $\sqrt m$ by the squared triangle inequality. The short part is diagonal by $p^2\equiv q^2\bmod m$ and costs $O(\sum_p(\log p)^2/p^2)$. For larger q, given p there are at most $2^{\omega(m)+1}$ residue classes of q on units by the prime-power roots of one, including the two-part. Dyadic summation even on integers through $e^{l^2}$ bounds their $\log q/q$ weight by $O(2^{\omega(m)+1}(l/\sqrt m+l^4/m))$. Multiplication by $O(l^4)$ for p still gives $o(1)$. Apply the Lipschitz property of positive part and Cauchy–Schwarz on the weighted grid of bounded total length. This proves the asserted error bound. The finite statistic therefore has precisely the same tightness consequence conditional on the R10 converse. The removal of powers from (22) is a **family estimate for tightness**, and is not an entrywise approximation at (263).

**Capacity check.** At $l=4$ put a pole at zero and one positive copy at $1/16$. The price in (21) is $1/4$. Doubling the pole makes it $5/4$, while reusing the zero would wrongly give $1/2$. At distance $1/4$ the costs of assignment and omission coincide.

### 1.8 Narrow rectangles with a first-moment bound on their edges

**PROVED-FULL [theorem | unchecked | class], under §1.1 for a genuine irreducible doublet.** Write $F_\psi(s)=L(s,\chi\otimes\psi)$ for the raw Artin function in this subsection. Put
$$
       J_0=\left\lceil A\frac{\log L}{\log\log L}\right\rceil,\qquad
       w_0=J_0/L .                                                         \tag{23}
$$
Take A a sufficiently large fixed constant. Except on $o(X^2)$ rows, one can cover the critical strip orders through height $L^2$ by contiguous rectangles centred on the line, of horizontal half-width $w_0$ and heights between $w_0/2$ and $2w_0$. On every boundary
$$
       |F_\psi(s)|\le L^{C},\qquad
       |s-(1/2+i\gamma)|\ge c/L
$$
for all orders of the positive Brauer majorant. Each interval of length $w_0$ in this range has $O(J_0)$ absolute orders. For every fixed compact interval I, the sum of the boundary integrals of $|F_\psi|\,|ds|$ on the rectangles meeting I is at most
$$
                                L^{1/4} \exp(C J_0) .                        \tag{24}
$$
Constants can depend on the fixed input, I and A. This is a bound on the sum, not a maximum with exponent $1/4$.

**Local counts.** In the proof of (2) use a smooth square of $((\gamma-t)L/J_0)$ with Fourier support in $[-1/2,1/2]$ in this scaled variable and value at least one on $[-2,2]$. The conductor, gamma and powers above one cost $O(J_0)$ through $2L^2+2$. The squared prime coefficient sum is bounded independently of $J_0$ because the coefficients now have the factor $J_0/L$ and the cutoff is at $X^{1/(2J_0)}$. Use the $2J_0$th moment by the large sieve. On one mesh interval of size $w_0$ the probability of an enlarged count exceeding $C_1 J_0$ is at most
$$
                           (C_2/J_0)^{J_0}.                                \tag{25}
$$
This is Markov applied to $J_0! C^{J_0}$ with the deterministic terms first removed. The moment constant comes from the ordinary length-$X^{1/2}$ large sieve, with no dependence on the growing moment other than the displayed factorial and a fixed base. A union bound through $2L^2+2$ suffices, increasing A. This sharper occupancy estimate will also be used for the matrix.

**A logarithm on the right edge.** For this calculation use an auxiliary nonnegative even Schwartz density K of integral one, with $\widehat K(u)=\int K(t)e^{-itu}\,dt$ smooth and supported in $[-1,1]$. Put $K_w(t)=K(t/w)/w$. Uniformly on the count event and for $|t|\le L^2+2$,
$$
 \log |F_\psi(1/2+w_0+it)|
   =\Re\sum_{p^v\le X^{1/J_0}}
         \frac{a(p,v)\psi(p)^v\widehat K(w_0 v\log p)}
                  {v p^{v(1/2+w_0+it)}}+O(J_0),                            \tag{26}
$$
with $a(p,v)$ the actual fixed inertia trace. To verify this identity, convolve the log modulus in t against $K_{w_0}$. The result is the sum on the right exactly. This follows first for $\Re s>1$ by absolute convergence and then by analytic continuation of the convolved branch of $\log F_\psi(s)$ on $\Re s>1/2$. There is such a branch by location and the exterior properties of these nonprincipal twists. On each closed vertical substrip a positive distance to the right of the line the logarithm has polynomial growth for each fixed row. Indeed integrate its logarithmic derivative horizontally from 2, using the difference of the two Hadamard sums at s and $2+i\Im s$, with quadratically summable tails. This justifies the analytic convolution. To remove the convolution, the second derivative of the real logarithm in t is bounded by
$$
            C+\sum_\gamma \frac{|D_\psi(\gamma)|}{w_0^2+(t-\gamma)^2}
                       \ll J_0/w_0^2
$$
on the slightly enlarged height range, by the counts on $w_0$ cells, the unit count farther out, and the gamma bound. The linear term integrates to zero. Outside that range the same second derivative costs $O((L+\log(2+|t|))/w_0^2)$, harmless against the Schwartz tail for shifts exceeding a unit. This proves (26) for signed orders as well.

Let U be the first-prime part in (26) through $X^{1/(\log L)^2}$. Its squared coefficient sum is at most $\log L+O(1)$ by fixed-field Chebotarev, using $k=1$ and $|\widehat K|\le1$. The larger first primes have squared sum $O(\log\log L)$ and the prime squares have bounded squared sum. Powers at least three cost $O(1)$ absolutely. For a prime or fixed-power sum P of length at most $X^{1/j}$ and squared coefficient sum V the large sieve gives
$$
        \mathbb E_0 |P(t)|^{2j}\ll j! V^j
$$
and the same for $P'(t)/L$, since the differentiated coefficient multiplier has modulus at most one. The supremum on an interval of length $1/L$ is bounded in this norm by twice the corresponding root bound by integration. For the larger primes and for squares use $j=J_0$ and threshold a constant times $J_0$. The tail per cell is at most $(C\log\log L/J_0)^{J_0}$. For U use $j=\lceil\log L\rceil$ and threshold $C_3\log L$ with $C_3$ large. All three bounds allow the union over $O(L^3)$ cells. Thus outside $o(X^2)$ rows we have uniformly
$$
      \log|F_\psi(1/2+w_0+it)|=\Re U(t)+O(J_0),\qquad |U(t)|\ll\log L.        \tag{27}
$$

For fixed $p>0$ and any fixed compact I, on these good rows in mean,
$$
   \mathbb E_0\mathbf1_{\rm good}\int_I |F_\psi(1/2+w_0+it)|^p\,dt
                         \ll_{p,I} L^{p^2/4} e^{C_p J_0}.                   \tag{28}
$$
Indeed approximate $\exp(p U/2)$ there by its Taylor polynomial through $\lceil C_p'\log L\rceil$, with error $O(L^{-10})$ by the factorial bound, increasing $C_p'$. Its length is $X^{o(1)}$. The squared coefficient sum is at most $\exp(p^2 V/4)$ because different homogeneous degrees have disjoint support by unique factorization, and degree j before dividing by $j!$ has the factorial bound above. Apply the large sieve on all rows to this square and (27) on the good rows. Markov at $p=1$ costing a further $e^{J_0}$ gives the desired integral bound in probability on the right side. The argument applies equally to the unweighted dyadic measure $X^{-2}$.

**Crossings.** Move each horizontal boundary by at most $w_0/8$ from a regular grid of spacing $w_0$. On its interval of choice the mean of
$$
        \sum_\gamma |D_\psi(\gamma)|
                        \log(1+w_0^2/(t-\gamma)^2)
$$
is $O(J_0)$ by integrability of the log at zero and inverse-square summation on the other cells. Exclude distances below $c/L$ to all nearby Brauer orders, costing a small fraction for c small by (25). Choose t also making the displayed quantity at most a fixed multiple of its mean and $|F_\psi(1/2+w_0+it)|$ at most a fixed multiple of its mean on that interval. This is possible by two applications of Markov. Along this crossing the change in the log modulus of the completion from the right side is bounded by half the displayed quantity, integrating (18), and reflecting to the other half. Restoring the conductor and gamma terms costs $O(J_0)$ in log modulus. On the left vertical edge reflection itself costs $O(J_0)$ in log modulus. Thus each crossing costs at most $e^{C J_0}$ times the integral on its interval of choice, and these intervals are disjoint. The boundary supremum follows from (27). Use (28) on a fixed enlargement of I to finish (24).

**Controls.** Already on a single pair of nodes, a crossing through a pole has infinite supremum even though the averaged logarithm is finite. The log kernel integrated near zero is finite by $\int_0^1-\log x\,dx=1$. The factor $1/4$ in (24) comes from squaring the series for $\exp(U/2)$. For one linear coordinate $U=b\psi(p)$ the degree-one term contributes $|b|^2/4$ in the independent phase norm, while using $\exp(U)$ would contribute $|b|^2$. The test requires a nonlinear irreducible with $k=1$ here. The input (17) has $k=2$ and the same calculation in (28) gives exponent $p^2/2$ instead.

### 1.9 Replacing a total transport budget by a maximum pairing distance

**PROVED-FULL [implication | unchecked | class].** Retain §1.8. For this result the exact R10 dependencies are the radial residue identity and filtered tail control [R10 (84)–(85), R10 (160)–(168)](ROUND10_REPORT.md#L3569), and the following **input from the limiting law argument**, [R10 (203)–(204), (219) and §1.74](ROUND10_REPORT.md#L4316). We state it explicitly because it is not an audited external theorem.

* On any sequence of the long logarithmic blocks in (259), after extraction the primitive twists admit a joint limiting wave and phase law, also after adjoining any indicator. Filtered readings with fixed compact frequency support pass to this law with truncation as in R10 (168). The uniform tail estimate R10 (166) suffices for that passage.
* Almost surely the frequency support for each of a countable dense set of angles has no isolated point in a given open interval I. Under nonmatching there is a common positive lower mass, independent of the sequence and of the additional indicator, for (185) and some one of the limiting readings in I to be nonzero.

The implications below use this input, **not** the bound on the transport price (240) or (250). They are conditional on that wave result as well as location. All finite-packet estimates are separate from the wave input.

Put $l=\log m$ and retain $L=\log X$ on each dyad. In this subsection $D_\psi$ as a measure means the signed order of §1.1. Use $N_\eta$ for the minimum count below and J for the enlarged test interval. Fix a bounded nonempty open interval I and $\eta>0$. In I allow each pole copy to be assigned to a different zero copy of the same function, including zero copies just outside I, at distance at most
$$
                                 r_m=l^{-5/4-\eta}.                          \tag{29}
$$
Count the least number of distinct unassigned pole locations, with no cost at all for the assigned copies. Under nonmatching this number is **not tight** in the sense of (259), with a common positive lower mass above every fixed threshold. One can replace (29) by $l^{-5/4}\exp(-C\log l/\log\log l)$ for a sufficiently large fixed C. In particular the allowed aggregate distance can be much larger than $1/l$.

**Proof of the local step.** Retain the good rows of §1.8. For a fixed subinterval of I with closure in I and no unassigned pole location, use any smooth Fourier test supported strictly inside it. As in R10 (160)–(168), the radial kernel is $K(v)(1-(v/B_0)^2)_+^{\lfloor c_0 B_0\rfloor}$ with $B_0=C_0\log L$, $c_0>0$ small depending on the frequency gap. Its multiplier is uniformly bounded inside $|\Re s-1/2|\le w_0$ since $B_0 w_0=o(1)$. At distance bounded below from the Fourier support it costs $O_K(B_0 e^{-c_1 B_0})$ by integration by parts as in R10 (162). Choose $C_0$ large to absorb every fixed power of L on the outside packets. The outer segments closing back to the absolutely convergent verticals use the same crossing estimate at the last heights. More explicitly take those heights also at distance $c/L$ from Brauer orders. Integrating the Hadamard derivative from 2 gives $\exp(O(L\log L))$ even for the inverse factors on the horizontal segments by the unit counts and the distance cutoff. This is absorbed by angular decay $\exp(-c_Z L^2)$ on a compact set of wave arguments Z. The original direct and reflected tails on the absolute lines have at most polynomial conductor losses and the same decay.

It remains to handle rectangles meeting a fixed small enlargement of the test support. They lie entirely inside the subinterval for large m. No pair can cross one of their horizontal sides, since $r_m=o(1/L)$ and the sides avoid all orders by $c/L$. In one such rectangle put
$$
                   C_{\rm loc}(s)=\prod_{(\rho,\zeta)}
                                       \frac{s-\rho}{s-\zeta}.
$$
Use the pairs in that rectangle, with multiplicities. The original integrand times $C_{\rm loc}$ is analytic there, by the zero capacities and the absence of unassigned poles. On its boundary
$$
                   |1-C_{\rm loc}(s)|\ll L J_0 r_m ,
$$
by the product inequality $\prod(1+x_i)\le e^{\sum x_i}$ for nonnegative $x_i$ and (23)–(25). Thus in the original contour integral one may insert $1-C_{\rm loc}$. In the normalization R10 (84) the conductor powers cancel exactly on writing the integrand with the **raw** $F_\psi$ and the factor $r^{1/2-s}$ for the radial variable r. The other fixed factors are bounded on the compact packets. By (24) the total absolute price at these packets is at most
$$
                       O(L^{5/4} J_0 e^{C J_0}r_m)=o(1).                    \tag{30}
$$
This bound sums **whole** contour readings. It uses neither individual Laurent coefficients nor a bound on the separation of poles within a rectangle. The proof of vanishing on the indicated rows is complete before taking a limiting law.

For any fixed H adjoin the indicator of at most H distinct unassigned pole locations using a chosen minimizing assignment. Among $H+1$ subintervals with pairwise disjoint closures in I, one has no such location. For one fixed reading in each, the minimum of their absolute values capped at one thus tends to zero on the indicator event, with R10 (166) removing the truncations. In a limiting law use a countable family of rational intervals and dense smooth tests, as in §1.74. The distributional support must have at most H points in I on this event, hence none by the no-isolated-point input. The common positive mass of nonzero readings on (185) lies in the complementary event. This proves the claim. An exceptional set of $o(X^2)$ on dyadic blocks has vanishing logarithmic mass, including after the phase prescription. Matching gives zero omissions.

**Application to the two one-sided readings.** In (18), (21) and (22) one can now take
$$
         \epsilon=l^{-5/4-\eta},\qquad
         \text{prime cutoff }\exp(l^{5/4+\eta}),\qquad
         O_J(l^{5/4+\eta})\ \text{grid samples}.                             \tag{31}
$$
For (22) use $1/\epsilon$ in place of $l^2$ throughout. The bounded-second-mean square estimate there works for any fixed power of l. The conclusion is the same tightness implication conditional on the wave input. This does **not** assert (21)'s bounded-mean total-cost error at the new scale.

Here are the new details. Use (25) to arrange $O(J_0)$ orders per cell of size $1/l$ throughout an enlargement of J. In the partition from §1.7 join components at gap $A_0(1+n)\epsilon$ as there. The maximum diameter is $O(J_0^2\epsilon)$, admissible in (29) with $\eta/2$. To bound unassigned copies charge leakage **per negative piece**. Inside its cell the cost is at most $C_H/A_0$, except for crossing the outer cell boundaries. Its own columns lost across those boundaries, and the incoming columns of a bounded number of adjacent cells, cost $O(\epsilon l(1+J_0)^2)$ by the chosen boundary distances. A cell h steps farther away costs $O(\epsilon l J_0/h^2)$ by the pointwise kernel bound integrated over a cell of length $O(1/l)$, also for the grid. Outside a fixed enlargement the unit count gives $O(\epsilon)$ per piece. These errors total $o(1)$ **per piece**, even though summing over all cells without regard to the sign would not suffice. Each integer deficit thus pays at least half its value into the negative-part reading for large m. Apply (29). The same argument gives (31) with $1/\epsilon=l^{5/4}\exp(C'\log l/\log\log l)$ for large fixed $C'$, absorbing the factor $J_0^2$.

**Controls.** In one packet a pole and a zero separated by $\delta$ give exactly $|1-C_{\rm loc}(s)|=|\delta|/|s-\zeta|$. At a double pole with just a single zero the corrected integrand can still have a pole, so the capacity rule is essential. For l integer, l disjoint pairs displaced by $l^{-3/2}$ satisfy (29) for $0<\eta\le1/4$ but assigning them all costs $\sqrt l$ in (250) if these are the nearest available zeros. Omitting a pair also costs at least $l^{-1/2}$ when the poles are distinct. This tests the distinction between the two budgets on a finite signed spectrum.

### 1.10 A positive part of the genuine matrix, with the original metric

**PROVED-FULL [theorem | unchecked | class], under §1.1.** There is an upper estimate **without assuming a match**. It applies also to (17), since the proof of the local count (25) uses only the positive Brauer majorant and a fixed number of lines. Use (23) with A sufficiently large. For all except $o(X^2)$ rows simultaneously, each of the following holds.

1. The real completed logarithmic derivative is positive throughout any fixed compact interval at shift $C J_0/L$ for a sufficiently large fixed C. One can also keep all larger positive shifts up to one on that compact interval.
2. In (12) with fixed B, there is a single positive semidefinite Toeplitz matrix on the original n labels whose entries differ from (12) by
$$
                          O_B(\exp(-c_B L/J_0^2))                            \tag{32}
$$
on **every** diagonal $|h-j|\le L/(2J_0)$. In particular every principal block on that many consecutive labels has no negative eigenvalue reaching the threshold (263), or the larger threshold below.
3. If (12) is instead formed from scratch with $n_0=\lfloor L/(8J_0)\rfloor$ and $W_{n_0}$, it is positive definite. This last assertion uses lower bandwidth and a different weight. It cannot replace the second assertion on the original labels.

To prove these facts, take a real even smooth multiplier $\theta$ supported on $[-1,1]$, equal to one on $[-1/2,1/2]$, with modulus at most one. Denote its inverse Fourier transform by V. Put $D^0=V_{w_0}*D_\psi$, using the rescaling of §1.7. The kernel need not be positive. On the same type of good set as in (25), uniformly through $|t|\le L^2$,
$$
                             D^0(t)=dL/(2\pi)+o(L).                          \tag{33}
$$
Indeed apply the explicit formula at t. The gamma term costs $O(\log L)$, and the powers above one $O(L/J_0)$. The first-prime squared coefficient sum is $O((L/J_0)^2)$ and the length is $X^{1/J_0}$. The moment of order $2J_0$ by the large sieve, also for the derivative divided by L, gives a tail at $L/J_0^{1/4}$ at most $(C/\sqrt{J_0})^{J_0}$ per $1/L$ cell, sufficient after increasing A. This calculation uses fixed constants even as $J_0$ grows. In all of $\mathbb R$ we also have the deterministic bound $O(L(L+\log(2+|t|)))$ on $D^0(t)$ by the unit count and Schwartz decay.

For assertion 1 convolve (33) with $\Pi_\epsilon$, $C w_0\le\epsilon\le1$, on the fixed interval. The omitted far tail costs $O(1)$ by the deterministic bound. To replace $\Pi_\epsilon*V_{w_0}$ by $\Pi_\epsilon$ use
$$
 |\Pi_\epsilon*V_{w_0}(x)-\Pi_\epsilon(x)|
       \ll (w_0/\epsilon)^2\,\epsilon^{-1}(1+|x|/\epsilon)^{-2}.
$$
This follows by Taylor to first order and evenness, using the second derivative with the weight $(1+|x|/\epsilon)^{-2}$ at a shift y at cost $O((1+|y|/\epsilon)^2)$. Integrate the bound against $|D_\psi|$. The rescaled tail kernel contributes $O(L)$ by (25) on cells of size $w_0$, and by the unit bound well outside the interval. Hence the replacement costs $O(L/C^2)$, proving the uniform sign by (18).

For assertion 2 take the moments of $W_n(t-a)[D^0(t)]_+dt$. The cost of positive part is exponentially small in n by (33) and the far tail. For $g(t)=W_n(t-a)z(t-a)^j$, $|j|\le L/(2J_0)$, the inverse transform of $(1-\theta(w_0\xi))\widehat g(\xi)$ is bounded by
$$
                      O_B(e^{-c_B L/J_0^2}(1+|t-a|)^{-2}).
$$
Here are details of the Fourier tail estimate. The transform of $K_n$ of (12) is the density of the sum of $2n$ independent uniforms on $[-1,1]$ divided by its value at zero. This denominator is $\gg n^{-1/2}$ by Fourier inversion and integration over $|x|\le n^{-1/2}$ of the nonnegative power of sinc. Reserve six variables so their density and first two derivatives are bounded, compactly supported and continuous. For the other variables Hoeffding gives an exponential $e^{-c L/J_0^2}$, with c depending on B, at distance $\ge L/(4J_0)-6$ from zero. On the support of the multiplier difference the shifted frequency is that far out. The transform of $\mathbf1_{[-2,2]}$ and its first two derivatives are bounded. After centring, polynomial factors from the normalization and total support length are absorbed in the exponential. Two integrations by parts prove the claim. Integrate against the absolute unit counts. This gives (32), and multiplying by n for an operator bound still suffices.

For assertion 3 the whole Fourier support of every entry lies in the constant region of $\theta(w_0\xi)$ since $2n_0+(n_0-1)/2<L/(2J_0)$. The entries are exactly the moments using $D^0$. For a polynomial Q of degree below $n_0$, unit coefficient norm, its squared integral on $|t-a|\le1$ is at least $\exp(-C' n_0)$. Indeed choose one point with at most the corresponding root-mean-square bound on each of $n_0$ separated intervals of length $1/(2n_0)$ inside that arc. In Lagrange interpolation the denominator at the jth point, counting from zero, is at least $(c/n_0)^{n_0-1}j!(n_0-1-j)!$, while each numerator has coefficient sum at most $2^{n_0-1}$. This gives the stated exponential bound. On this arc $W_{n_0}\ge1/2$ eventually and (33) applies. The possible negative tail at $|t|>L^2$ costs $\exp(-c n_0\log L)$ by the actual sinc power and $\|Q\|_\infty^2\le n_0$. Thus the matrix is positive definite.

**Checks on the quantifiers.** In degree one with a single positive unit mass the matrix is positive semidefinite, with no lower bound on its null space from this alone. In dimension two the Toeplitz matrix with diagonal one and off-diagonal two has positive one-label restrictions but eigenvalue $-1$. On the arithmetic examples the same proof of (32) works for a and for (17), yet (17) violates full-index tightness for every fixed $B>2\sqrt2$. The ordinary estimate has therefore isolated a strip of diagonals on which there is a common positive extension. The missing comparison is with the **actual** more distant diagonals.

### 1.11 The index at larger eigenvalues

**PROVED-FULL [implication | unchecked | class].** For fixed $a,B$ as in (12) put
$$
              \Xi(l)=\frac{(\log l)^2}{\log\log l},\qquad l=\log m .
$$
Use sufficiently large m. On rows with the cell count (25), form components of distinct ordinates with nonzero net order in $|t-a|\le3$ by joining successive ordinates at gap $\le l^{-4}$. Let q count components meeting $|t-a|<1/2$ with **negative net integer total**. There is a fixed $B_0$ depending on the count constants such that for $B\ge B_0$,
$$
                    \#\{\lambda(T_\psi)<-2 e^{-B\Xi(l)}\}\ \ge q .          \tag{34}
$$
This is a deterministic interpolation assertion given the counts. Consequently [R10 (259)](ROUND10_REPORT.md#L4936) holds for genuine scalar doublets with $-e^{-B\Xi(l)}$ in place of (263), **conditional on the wave input** of §1.9. Hermitian entry errors $\le e^{-2B\Xi(l)}$ are allowed in the latter comparison. The number of labels and the cutoff $m^{3B}$ are unchanged. Since $\Xi(l)=o((\log l)^2)$ this tests larger negative eigenvalues. Neither (34) nor (32) bounds this number from above on the full space.

Here is the complete change in the interpolation argument. We have $O(l)$ copies in the interval, component diameters $O(l^{-3})$, and counts $O(l r+J_0)$ on every interval of length r there by (25). For each negative component choose a member $t_*$, put $y=t-t_*$ and $j=\lfloor l/\Xi(l)\rfloor$. Use the nodes $z=e^{ijy/2}$ for $|y|\le3/j$, at most $C\Xi(l)$ of them. The map from $jy$ to z is bi-Lipschitz on this arc. The selected nodes are separated from all other local nodes by $\gg j l^{-4}$.

There is a polynomial P of degree below the node count, value one on the selected nodes and zero on the others, with coefficient sum in absolute value at most $e^{C_1\Xi(l)}$. Indeed let $D(z)$ be the monic polynomial of distinct local nodes. Integrate
$$
                 \frac{1}{2\pi i}
                 \frac{D(w)-D(z)}{(w-z)D(w)}\,dw
$$
around the oriented boundary of the union of disks of a common generic radius between $l^{-5}$ and $2l^{-5}$ about selected nodes. This gives the required interpolation by evaluation. The numerator after divided difference has coefficient sum at most $\exp(O(\Xi(l)))$ by expansion. The boundary length is bounded by the sum of the circumferences. Every boundary point is at least $l^{-5}$ from every node. At radii $l^{-5}\le r\le1$ there are $O(\Xi(l)r+J_0)$ nodes within r of it by (25) in the original coordinate and the arc estimate. Hence
$$
             \log|D(w)|^{-1}
                   \le\int_{l^{-5}}^1 O(\Xi(l)r+J_0)\frac{dr}{r}
                   =O(\Xi(l)).
$$
This is where the stronger count saves the $\log\log l$ factor, without separating any two nodes of the chosen component.

Use the polynomial with values
$$
              P(e^{ijy/2})
              \left(\frac1j\sum_{h=0}^{j-1}e^{ihy/2}\right)^{\lceil A_1\Xi(l)\rceil}.
$$
It lies in the original n labels for $B>C+A_1+2$, with the same coefficient-sum bound. On the chosen nodes its value differs from one by $O(\Xi(l)j l^{-3})=O(l^{-2})$. On all other local nodes it vanishes. For $3/j\le|y|\le5$ the geometric average has modulus bounded by a fixed constant below one for all large j. Use the sinc limit on $3\le j|y|\le20$ and $1/(j|\sin(y/4)|)$ farther out. Choose $A_1$ to give a bound $e^{-4\Xi(l)}$ on the entire product there.

For all q polynomials the inner contribution of (12) has diagonal at most $-1+O(l^{-1})$, by integer deficit and $W_n=1+O(e^{-c n})$ on the selected components, and off-diagonal $O(l e^{-4\Xi(l)})$. The outer absolute cost per entry is $O(l e^{2C_1\Xi(l)-c n})$. Since $q=O(l)$ this Gram form is at most $-\tfrac12$ times the identity, also implying independence. The coefficient Gram norm is at most $q e^{2C_1\Xi(l)}$. Taking $B>2C_1+2$ as well proves (34) by min-max. The error claim follows from the operator error at most $n e^{-2B\Xi(l)}$.

For the conditional population assertion it suffices to record the indicator that q is below a fixed integer H. In each nonnegative component meeting the inner interval match all pole copies there to distinct zero copies, with distances $O(l^{-3})$. Among H subintervals with disjoint closures one eventually avoids all negative components meeting that interval. In this subinterval the packet proof of §1.9 applies, because it needs only paired poles there, not a uniform bound on the number of copies in other components. Use the same finite-minimum argument and the same common lower mass. This proves the stated implication directly from the wave input. In the other direction matching gives positivity.

**Controls.** Two opposite copies at a common point give no node after netting. Two distinct copies at separation $l^{-5}$ can share a component, and no separate interpolation is claimed for them. A component with charges $+1,-2$ does contribute. The tests below demonstrate that replacing the last integral estimate by an estimate uniform in the number of nodes would fail even for very regular signed data.

### 1.12 Sharpness of the interpolation exponent among signed order configurations

**PROVED-FULL [counterexample | unchecked | class].** The scale $\Xi$ in (34) cannot be replaced by $o(\Xi)$ using the count hypothesis alone. This holds with integer orders, conjugate reflection, a regular net density, small transport clusters in physical coordinates, and even when (29) and the total-cost test both have **unbounded** prices. It is a counterexample to a stronger deterministic interpolation implication. It has no claimed Artin Euler realization.

Take constants $0<\alpha<1/4$ and $\alpha<\beta<1$. With $l\to\infty$ set
$$
       r=l^{-1-\alpha},\qquad N_0=\left\lfloor c\frac{\log l}{\log\log l}\right\rfloor ,
              \qquad M_0=\lfloor l^\beta\rfloor
$$
for a fixed $c>0$. Start with a positive lattice of ordinates spaced $\pi/l$. Choose $M_0$ of its points inside $|t-a|<1/3$, separated by $\gg 1/M_0$. At each replace the unit mass by the translated signed measure
$$
   \mu=\sum_{h=0}^{N_0}\delta_{r\cos(h\pi/N_0)}
       -\sum_{h=0}^{N_0-1}\delta_{r\cos((h+1/2)\pi/N_0)} .                  \tag{35}
$$
It has net mass one. These are the divisors of an actual meromorphic function satisfying conjugate reflection. In the variable $x=(s-1/2)/i$ start with $\sin(l(x-x_0))$ with $x_0$ a lattice origin. Replace each selected zero at b by multiplying by $R(x-b)/(x-b)$ where
$$
        R(z)=\frac{(z^2-r^2)U_{N_0-1}(z/r)}{r T_{N_0}(z/r)}.
$$
Here $T_n,U_n$ are the two Chebyshev polynomial families. The quotient is monic at infinity, of net degree one, and has exactly the divisor (35). All expressions are real on the real x-axis where finite. For $N_0\ge2$ the coefficient of $z^{-1}$ in R is $-r^2/2$, so even each local exterior expansion retains a polar part.

Absolute counts on intervals of length t are $O(lt+N_0)$, because $N_0 M_0=o(l)$. They obey the deterministic count in (25). If a law is wanted, apply a uniform translation in a small fixed interval, choosing the initial centres further inside the inner interval. A cell of length $1/l$ meets a cluster with probability $O(M_0/l)$, so every fixed local moment is bounded. Even a tail $\ll e^{-c' h\log h}$ for occupancy at least h holds for a suitable $c'>0$ by $N_0\log N_0=O(\log l)$. A pole is separated from the nearest positive point by $\gg r/N_0^2$, by the sine difference formula. All pole nodes are separate negative components for the gap in (34), and cannot be assigned at (29) for large l. In the central half of the angular grid the distance is $\gg r/N_0$, so omission or transport at cost l per unit distance costs at least $\gg lr$ per cluster, in total $\gg l^{\beta-\alpha}$. There is no claim of the all-twist wave input in this model.

Yet the signed measure (35) agrees with $(\delta_{-r}+\delta_r)/2$ on **every** polynomial of degree below $2N_0$. In the basis $T_j(z/r)$ this is the sum of the cosines on the endpoint grid with half endpoint weights minus the sum on the midpoint grid. Both have equal sum $N_0$ at degree zero and zero for $1\le j<2N_0$ by geometric summation. At $j=2N_0$ their difference is $2N_0$, so this agreement is exact in degree. Expanding the logarithm of R at infinity now gives $\log(R(z)/z)=-r^2/(2z^2)+O(z^{-3})$ for $N_0\ge2$, proving the coefficient claim.

Replace every cluster by these **positive half masses**. The resulting matrix is positive semidefinite. An entry of (12) tests a function of Fourier support $[-3n,3n]$ and Fourier $L^1$ norm $O(n)$, since $\int W_n=4$. Taylor's formula at the cluster centre bounds the operator norm of the difference of the two matrices by
$$
              O\left(n^2 M_0 N_0
                             \frac{(3nr)^{2N_0}}{(2N_0)!}\right)
                   \le \exp\big(-(2\alpha c-o(1))\Xi(l)\big).               \tag{36}
$$
This holds for every fixed B. In particular a threshold $-e^{-o(\Xi)}$ can see **no** negative eigenvalue despite $M_0N_0$ negative components. Conversely (34) applies for sufficiently large B. Thus the order of the exponent is sharp for these hypotheses, without any claim of a sharp numerical coefficient or of optimality for genuine Artin twists.

**Small witnesses and an integrality guard.** At $N_0=1,r=1$ one has $\delta_{-1}+\delta_1-\delta_0$. It agrees with the positive endpoint average through degree one but gives 2 instead of 1 at $x^2$. At $N_0=2$ the signed first three nonconstant moments are $0,1,0$, with total one, impossible for a nonnegative **integer** measure of total one. The fractional representative is unique among positive measures on $[-1,1]$ by equality of the second moment with one and zero first moment. The same holds at every $N_0\ge2$. Applying $\sum(1-\cos(2\pi w_j))$ to the two half weights gives 4 instead of zero. It is the weights of a *representative* in the truncated moment problem that fail integrality. Every actual order in (35) is integral.

### 1.13 Long coefficient sums needed for a fixed-precision integral test

**PROVED-FULL [theorem | unchecked | class], under the all-composita location assumption of §1.1.** We prove a quantitative estimate used for the new integral test below. It is useful independently of the wave converse. Let $\lambda_n$ be the coefficients of the raw Artin L-function of a fixed **genuine nonlinear irreducible doublet**, including inertia factors. Either dual is allowed. Use $L=\log X$ and fix any large constant F, for example 40. Put
$$
       H=\frac{L}{(\log L)^F},\qquad
       \exp H\le N_1\le X^2\exp(-H),\qquad
       W_\psi(N_1)=\sum_{n\ge1}
               \frac{\lambda_n\psi(n)}{\sqrt n} f(\log n-\log N_1).           \tag{37}
$$
The letter $N_1$ is a length. The functions f may run over a bounded set of Schwartz functions satisfying $|f^{(j)}(v)|\ll_j e^{-v}$ for $v>0$ and each fixed $j\ge0$, uniformly over the set. On primitive twists in a dyadic block, without further restrictions,
$$
                  X^{-2}\sum_{X\le m\le 2X}\sum_\psi^*
                        |W_\psi(N_1)|\ \ll\ (\log L)^{-1/1000}.              \tag{38}
$$
A fixed smooth shift $\log N_1\mapsto\log N_1+2\log(m/X)$ is allowed, using the unshifted range in (37). This is a first **absolute** mean. The second moment at these lengths need not tend to zero. We give the proof, including the uniformity in the length near the upper end, in §§1.13–1.15.

**Auxiliary conductor averages.** Write $A_\eta(s)=\sum \lambda_n\eta(n)n^{-s}$ initially on the right of one, allowing imprimitive characters $\eta$ modulo q. Let
$$
          w=(\log L)^{-F-5},\qquad \sigma=1/2+w .
$$
For any fixed $p>0$, $X^{1/10}\le Q\le X^{10}$ and $|t|\le X^{50}$, we claim
$$
        \sum_{Q\le q<2Q}\frac1{\varphi(q)}
           \sum_{\eta\bmod q}|A_\eta(\sigma+it)|^p
                    \ \le Q\exp(O_p(\sqrt L)).                              \tag{39}
$$
The same applies throughout $\sigma\le\Re s\le2$. For $q\le 2X^{10}$ and all t we also have the individual bound $(X(2+|t|))^{o(1)}$ there.

First reduce to primitive characters. At the fixed bad primes a primitive twist can have extra invariants if both input and twist ramify. Omit their factors when needed, at bounded cost to the value or its reciprocal on this strip. At the primes of an imprimitive modulus not in the conductor, deleting Euler factors costs at most $\exp(C\sum_{p\mid q}p^{-1/2})\le\exp(C'\sqrt L)$, since there are $O(L)$ distinct primes. The same corrections on prime sums at the fixed bad primes are bounded. For primitive conductors the nontrivial strip orders are on the line and there are no endpoints, since the doublet remains nonlinear irreducible on twisting. In the fixed Brauer presentation an inducing line can be principal for only boundedly many primitive characters. Indeed if the norm pullback coincides with a fixed line, the quotient of any two solutions is trivial on a subgroup of fixed finite index in the absolute Galois group. It factors through the finite quotient by the normal core. In using a positive count for the finitely many exceptions, include the usual endpoint terms of the principal lines, which cancel in the signed completion. The local conductor bounds are polynomial in q with fixed exponents, including at bad primes, by the norm pullback or by the Artin conductor inequality.

For the individual bound put $L'=L+\log(2+|t|)$ and $h=1/\log L'$. The nonnegative count test as in (25), now used deterministically at width h, gives $O(L' h)$ zeros in each such cell around heights within $(L')^2$ of t. The cutoff is at most $L'$ and trivial summation on primes, powers and possible pole terms costs $O(\sqrt{L'}\log(2L'))$. At shift $\max(h,w)$ to the right of the critical line (or any larger shift up to $3/2$), smooth the logarithm as in (26) on scale h. Its size in real part is $O(L'h+\sqrt{L'}\log(2L'))$, using the same short length. Moving in to shift w when $w<h$ costs
$$
                       O(L'h(1+\log(h/w)))
$$
by integrating (18). Each zero in the central cells costs $O(\log(h/w))$ and the other cells cost an inverse-square sum. The conductor and gamma costs are $O(L'h)$. Since $\log_+(h/w)=O_F(\log\log L)$ this is $o(L')$. This proves the individual assertion.

For primitive characters in $Q'\le q<2Q'$ with $X^{1/20}\le Q'\le 2X^{10}$ use their unweighted measure divided by $(Q')^2$. At a level $\sqrt L\le V\le L$ put
$$
              j=\lfloor V/(\log\log L)^2\rfloor,\qquad h=1000j/L .
$$
Except on mass $\ll\exp(-c j\log L)$ the positive count on every h-cell within $L^2+2$ of t is $O(j)$. Use (25) with moment j, here meaning the $2j$th absolute moment, and prime cutoff $X^{1/(1000j)}$. The jth powers fit the $(Q')^2$ large sieve and $j\ge L^{1/3}$. The deterministic terms are $O(j)$ even at $|t|\le X^{50}$. The union costs a polynomial in L. As before use the smoothed log at shift at least h, moving to w if needed. The comparison costs $O(j(1+\log_+(h/w)))=o(V)$. Prime powers from the second one cost $O(\log L)$ absolutely. The remaining prime sum has squared coefficient sum $O(\log L)$ and the probability of absolute value exceeding $V/2$ is
$$
                     \ll (C j\log L/V^2)^j\ll e^{-c' j\log L}.
$$
These estimates hold for each t with uniform constants. They give a tail for $\log|A_\eta|$ above V which beats $e^{-2p V}$ for large X. The individual bound covers levels beyond L. Integrating proves the primitive moment bound $\exp(O_p(\sqrt L))$.

Finally count imprimitive extensions of a primitive conductor d to $q\sim Q$ by $O(Q/d)$ and use $1/\varphi(q)\ll L^C/Q$. Sum the primitive bound over dyadic d, using the individual bound for $d<X^{1/20}$. Include the deleted Euler factors paid for above. This proves (39).

**Boundary controls.** At a prime dividing q the coefficient series of an imprimitive principal character has factor one. Using the primitive inducing character without the deletion would retain the original unramified factor, for instance $(1-z)^{-2}$ at a split unramified prime. A linear constituent twisted by its inverse can give an actual pole at one, precluding the log continuation used here. A nonzero irreducible doublet does not have that obstruction. The width w is chosen so $wL=o(H)$ and $\log(1/w)=O_F(\log\log L)$. Neither estimate as used here gives uniform inverse moments **on** the line.

### 1.14 The weighted diagonal for a near-endpoint length

First take f supported on $[-10\log L,10\log L]$ with bounded Schwartz seminorms. Use any fixed smooth nonnegative modulus weight $\omega(m/X)$ supported in $(1/2,3)$ and at least one on $[1,2]$. There is no modulus restriction in this argument. Use the measure
$$
         \mathcal A U=X^{-2}\sum_m\omega(m/X)\sum_{\psi\bmod m}^* U .
$$
Let $a,b\le\exp(L^{1/4})$ be positive integers. Under the conditions of (37), the terms $a n\ne b n'$ in
$$
                   \mathcal A\, \psi(a)\overline{\psi(b)}
                                         |W_\psi(N_1)|^2
$$
have total $O(e^{-cH})$, uniformly in those multipliers. Here and in this calculation positive constants in $e^{-cH}$ can decrease from line to line.

**Proof.** Use (5) with products $a n,b n'$, sign one and $M=1$. Split d as in (6) at $X e^{-H/10}$. In the lower part sum r by the same Mellin shift to $3/4$. For each character $\eta$ modulo d from the congruence the two Mellin sums in $n,n'$ can be shifted to real parts $\sigma=1/2+w$ for the Dirichlet series, hence a factor $N_1^{2w}=\exp(o(H))$. To see this directly, the product with the extra local weight
$$
                     \prod_{p\mid abnn'}(1-p^{-s})^{-1},
                            \qquad \Re s=3/4 ,
$$
is $A_\eta(s_1)\overline{A_\eta(\overline{s_2})}$ times an absolutely convergent correction and fixed multipliers of modulus at most one from the character values at a and b. At $p\nmid ab$ the local correction is $1+O(p^{-3/4-1/2})$, because the extra factor affects only positive total powers. At $p\mid ab$ it is $(1-p^{-s})^{-1}$. The product on these latter primes costs $\exp(O(\sqrt L))$. We used $|\lambda_{p^v}|\le v+1$ and the polynomial reciprocals of the local factors. The two transforms of f decay rapidly with constants $\exp(o(H))$ on the shifted lines. In the diagonal subtraction itself use $\sum_{n\le X^3}|\lambda_n|^2/n\ll L^4$, by $|\lambda_n|\le d(n)$ with $d(n)$ the divisor count, and Cauchy–Schwarz along $a n=b n'$. The local weight costs $\exp(O(\sqrt L))$ on every term.

At fixed Mellin frequencies sum on dyadic d using (39), or the individual bound if $d<X^{1/10}$. The latter range contributes $O(X^{3/4+1/8+o(1)})$ before normalization. The range above it is bounded by
$$
  \exp(o(H)) X^{3/4}\big(X e^{-H/10}\big)^{5/4}\ll X^2 e^{-cH}
$$
by the same d weights as (6). Rapid decay and the individual bound cover frequencies above $X^{50}$, also in the r integral. This proves the lower part.

**Complementary modulus, with its common factor.** For the upper part $r\le3 e^{H/10}$. Fix the common factor $g=(a n,b n')$ and write $u=a n/g,\ v=b n'/g$. Thus $(u,v)=1$. Retain $(r,abnn')=1$. As in §1.2 let
$$
           k=|u-v|/d,\qquad e\mid g,\quad e\mid d,\qquad h\mid d,
                  \qquad q=k\,\mathrm{lcm}(h,e).
$$
Use $\mu(e)$ to enforce $(d,g)=1$ and $\mu(h)/h$ in $\varphi(d)/d$. The remaining congruence gives the normalized character average modulo q applied to $u,v$. Here $h\le3X/r$ and
$$
                    k\le K_{\max}=
                \frac{N_1 r}{g X}\exp(L^{1/4}+O(\log L)).                   \tag{40}
$$
In particular all character moduli are $\le X^{10}$. For fixed g and a character $\eta$ modulo q, the two Dirichlet series variables again give $A_\eta(s_1)\overline{A_\eta(\overline{s_2})}$ with a correction bounded for both real parts $\ge\sigma$ by
$$
              \exp(O(\sqrt L))\, w^{-C}\,
                                d(g)^2\frac{\sqrt{ab}}g.                    \tag{41}
$$
To check this, at primes outside $abgr$ the restriction on the minimum of the two exponents only removes terms having both exponents positive. The local ratio is $1+O(p^{-1-2w})$, whose product costs at most a fixed power of $1/w$. At a prime in $abgr$ the two exponents must be at least
$$
        i_0=(v_p(g)-v_p(a))_+,\qquad j_0=(v_p(g)-v_p(b))_+ .
$$
Bound the allowed local sum absolutely, including character values at the now integral u and v, by
$$
       (i_0+1)(j_0+1)p^{-(i_0+j_0)/2}(1+O(p^{-1/2})).
$$
The product of the powers of p is at most $\sqrt{ab}/g$, and the inverse of the original two local factors costs only another $1+O(p^{-1/2})$ at each such prime. This proves (41), including primes dividing r or q. No factor of the pointwise maximal divisor function at $g\le X^3$ is being absorbed into $\exp(o(H))$.

A sharper Mellin bound than in (7) is useful here. Split n and $n'$ into dyadic boxes, with corresponding larger scale P for u and v. Put $y=\log u$, $z=\log(u/v)$, and $\delta=k X/(rP)$. After removing the factor $X/r$, the smooth amplitude from $d\omega(rd/X)$ and the upper cutoff depends on
$$
                       \frac{e^y}{P}\,\frac{|1-e^{-z}|}{\delta}.
$$
For small $\delta$ the support has z-width $O(\delta)$ near zero with $e^y\asymp P$. Derivatives in y are bounded and each z derivative costs $O(\delta^{-1})$. For $\delta\gg1$ use the bounded log widths of the boxes and ordinary derivatives, since the summand vanishes unless $\delta=O(1)$. All bounds hold for the product with the smooth cutoffs and normalized Mellin weights of n and $n'$. Thus the transform has $L^1$ cost
$$
                       O(X/r)\exp(o(H)),
$$
uniformly with a **common integrable majorant** on each dyadic k range. Indeed after removing the same factors use $C_j\delta(1+|\xi|)^{-j}(1+\delta|\nu|)^{-j}$ in the two dual coordinates for small $\delta$, replacing $\delta$ by one in the other case. Derivatives of the upper cutoff cost only constants on its transition. This also proves that frequencies beyond $X^{50}$ give arbitrary fixed polynomial savings since $\delta^{-1}\le X^{O(1)}$ (one may take $X^5$ here). These estimates justify the shifted Mellin integrations by the individual bound and absolute convergence on the starting lines.

For $k\le 2X^{1/10}$ use the individual bound and sum h harmonically. The total before normalization is $\ll X^{1+1/10+o(1)}$ by (41), the sum of $1/r$, and $\sum_{g\le X^3}d(g)^C/g\ll L^{O_C(1)}$. This last bound for each fixed C follows from the Euler product majorant. For $k\asymp K\ge X^{1/10}, h\asymp U$ there is a useful averaged bound at each pair of Mellin heights in range
$$
 \sum_{k\asymp K,\,h\asymp U}\frac1h
       \frac1{\varphi(q)}\sum_{\eta\bmod q}
                  |A_\eta(s_1) A_\eta(\overline{s_2})|
                  \ll K e\,d(e)\exp(O(\sqrt L)).                             \tag{42}
$$
Indeed $KU\le q\le4 K U e$ with the dyadic lower endpoints used. For given q there are at most $d(q)d(e)$ choices of k and h, by choosing k and then $\gcd(h,e)$. Cauchy–Schwarz on each modulus block uses $\sum_{q\le Y}d(q)^2\ll Y(1+\log Y)^3$ and (39) with fourth powers. Divide by U to obtain (42). The common transform majorant permits taking this sum inside the integral.

Now $\sum_{e\mid g}e\,d(e)\le g\,d(g)^2$. Multiplication by (41) and $X/r$, followed by summing the dyadic K up to (40), costs $\ll N_1 d(g)^4\exp(o(H))/g$ per g and r, including the dyadic subdivisions. The factors $\sqrt{ab}$ are harmless at this scale. Sum g, then the $O(e^{H/10})$ choices of r, and use $N_1\le X^2 e^{-H}$ to finish the off-diagonal claim.

**The exact limiting diagonal used at growing ranges.** Put
$$
       \sigma_p=\sum_{j\ge0}|\lambda_{p^j}|^2 p^{-j},\qquad
       M_p(v,z)=\frac1{\sigma_p}
           \left|\sum_{j\ge0}\lambda_{p^j} z^j p^{-j/2+ijv}\right|^2 .
$$
For given m and real v use independent phases $z_p$ of density $M_p(v,z)$ relative to unit Haar at $p\nmid m$ and set $z_p=0$ at $p\mid m$. Extend completely multiplicatively, with $z_1=1$. Denote this expectation by $\mathbb E_{v,m}$. There is a positive fixed constant $c_\chi$ such that
$$
 \mathcal A\,\psi(a)\overline{\psi(b)} |W_\psi(N_1)|^2 =
 c_\chi\,\mathcal A\!\left[
       \prod_{p\mid m}\sigma_p^{-1}
       \int_{\mathbb R}|\widehat f(v)|^2
              \mathbb E_{v,m}(z_a\overline{z_b})\,\frac{dv}{2\pi}
                       \right]+O(e^{-cH}).                                  \tag{43}
$$
The $\mathcal A$ on the right uses only its modulus marginal including the primitive row count. The estimate is uniform for the stated a,b. In particular it does not require treating $z_p=0$ as a unit phase.

To prove (43), if $(m,ab)>1$ both diagonal expressions are zero. Otherwise put $a_0=a/(a,b), b_0=b/(a,b)$. The equality forces $n=b_0 j,n'=a_0 j$. Sum the coefficients $\lambda_{b_0 j}\overline{\lambda_{a_0 j}}$ over $(j,m)=1$ by Mellin inversion. Their Dirichlet series is the Artin L-function of $\chi\otimes\bar\chi$ times a correction regular in $\Re s>1/2$. Away from $abm$ and fixed bad primes this follows by matching the first coefficients, with absolutely convergent ratios on $\Re s\ge3/4$. At all other primes bound the series directly by the divisor factors of $a_0 b_0$ times $\prod_{p\mid abm}(1+O(p^{-3/4}))$, with fixed costs at bad primes. The reciprocal Euler factors of the Artin product are polynomials bounded by the same type of product there. Top-field ERH gives no strip poles on the shifted line $3/4$ or between it and one, and there is a simple pole at one from the unique trivial summand. The fixed product has polynomial growth on $3/4$ by the Hadamard derivative bound away from the line, or by the preceding log argument on fixed input after removing the endpoint. The Mellin error is $O(N_1^{-1/4}\exp(O(\sqrt L+L^{1/4})))$ by the smooth support and multiplier ranges. If the two shifted supports are disjoint the same calculation gives zero.

Let $c_\chi$ be the residue for $a=b=m=1$. It is positive by the simple pole, the nonvanishing of the remaining factors at one and the positive local ratios there. At each prime dividing m the new factor in the residue is $1/\sigma_p$. The other changes in the residue, including $1/\sqrt{a_0 b_0}$, multiply by the phase expectation in (43) with the height factor $e^{iv(\log b_0-\log a_0)}$ suppressed. This follows by expanding the local squares and equating the powers of $z_p$. Finally Plancherel on $f(x+\log b_0)\overline{f(x+\log a_0)}$ restores precisely that height factor. This proves (43).

**Boundary controls.** For $a=b=p$ the phase factor is zero at $p\mid m$ and one otherwise. For $a=p,b=1$ the first available term in the phase expectation has $\overline{\lambda_p}p^{-1/2-iv}$, not $\lambda_p p^{-1/2+iv}$. At $g=p^2,a=p,b=1$ the two forced exponents in (41) are one and two. Treating the two lengths separately without the factor $1/g$ in (40) would lose the harmonic sum over g.

### 1.15 A quantitative separation between the two phase laws

Here we finish (38). Use the positive measure $\mathcal A$ of §1.14, of bounded mass. Put $S=(\log L)/100$. At the levels
$$
     s_j=\sqrt S\,10^{4j}\le S,\qquad j=0,1,\ldots,
     \qquad P_s=\exp(e^s),
$$
test
$$
          Y_s(v)=\Re\sum_{p\le P_s}\lambda_p\psi(p)p^{-1/2+iv}.
$$
Use a grid of spacing at most $S^{-6}e^{-s}$ through $|v|\le S^5$ at level s, with $O(S^{11}e^s)$ points. On the ordinary rows, except for $\mathcal A$-mass $O(S^{-4})$, all these tests obey
$$
                         |Y_s(v)|\le s+C_0\log S                            \tag{44}
$$
for a sufficiently large fixed $C_0$. Indeed use the complex polynomial before the real part, moment $2r$ with $r=\lfloor s\rfloor$. Its rth power has length $\le\exp(s e^s)=X^{o(1)}$ and squared coefficient sum at most $r!(s+C)^r$, by Chebotarev with $k=1$. The ordinary large sieve and Stirling bound the tail at one point by $O(\sqrt{s}e^{-s} S^{-2C_0+o(1)})$, using $s\ge\sqrt S$. Sum over the grids. The constant one in the variance is essential.

We transfer this **whole grid** with the square weight in (43). For each coordinate x take the periodic indicator of $|x|\le s+C_0\log S+1$ centred in a period $P=10S^2$, convolved with the probability kernel proportional to $\cos^{2\lceil S^8\rceil}(\pi x/P)$. The kernel has mass $O(e^{-c S^4})$ beyond periodic distance one, by the elementary Gaussian bound on cosine and integration on a central interval of length $\asymp P/S^4$ for the normalization. Take the product G of the resulting functions of the grid coordinates. Then $0\le G\le1$, $G\ge1/2$ on (44) for large S, while G is exponentially small if any coordinate exceeds its bound by more than two in absolute value in the central period.

We claim (43) remains valid with the factor $\psi(a)\overline{\psi(b)}$ replaced on the left by G, and $z_a\overline{z_b}$ replaced on the right by the same G of the independent phases, with total error $O(S^{-10})$. Indeed each periodic factor has trigonometric degree $O(S^8)$ with coefficients of modulus at most one. The full expansion has coefficient sum in absolute value at most $\exp(L^{.01+o(1)})$, since the number of coordinates is $L^{.01+o(1)}$ at most. Each term apart from its coefficient is $e^{iU}$ where U is a real linear combination of the $Y_s(v)$ with coefficient sum at most $L^{.01+o(1)}$ in absolute value. Choose an even $M\sim L^{.04}$. Use the Taylor polynomial through degree $M-1$ and the real-argument error bound $|U|^M/M!$. Both the polynomial and this **nonnegative remainder majorant** expand in phase monomials with multipliers and absolute coefficient sums at most $\exp(L^{.05+o(1)})$. Indeed one factor uses primes with $\log p\le L^{.01}$, and the conjugates use the separate second multiplier in (43). This argument never inverts a phase which could be zero.

Use (43) term by term. The error with all coefficients charged is still $O(e^{-c'H})$. In the independent tilted laws the mean of U is $O(L^{.01+o(1)})$, since $\mathbb E_{v,m}z_p=O(p^{-1/2})$. The sum of squared ranges of its independent prime summands is $O(L^{.02+o(1)})$. The subgaussian moment bound by Hoeffding and integration gives
$$
   \mathbb E_{v,m}|U|^M/M!
       \le (L^{.01+o(1)}\sqrt M)^M/M!\le e^{-c M\log L}.
$$
It holds uniformly in v and m. It pays for all the Fourier coefficients above. This proves the claimed transfer, including the error on the **actual** rows by applying the diagonal comparison to the even majorant itself.

Now fix the height $v_*$ in the tilted law of (43), first with $|v_*|\le S^5$. At this height the tilted means and variances are
$$
       \mathbb E_{v_*,m}Y_s(v_*)=s+O(\log S),\qquad
       \operatorname{Var}_{v_*,m} Y_s(v_*)=s/2+O(\log S).                   \tag{45}
$$
In the local square the linear term is $2\Re(\lambda_p z_p p^{-1/2+iv_*})$. Thus the local contributions to these two formulas are $|\lambda_p|^2/p$ and $|\lambda_p|^2/(2p)$ up to $O(p^{-3/2})$. Missing primes cost $O(1+\log\log L)=O(\log S)$ by summing reciprocals up to $L^2$ and using the number of factors of m above it. This proves (45) uniformly. At the nearest grid point the mean difference is $O(S^{-6})$ and the variance of the difference is $O(S^{-12})$, by summing $(\log p)/p$ and $(\log p)^2/p$ up to $P_s$ with the grid spacing. Chebyshev bounds the probability of discrepancy above one on any of the levels by $O(S^{-10})$. The probability of leaving the central period there is $O(S^{-2})$ by (45). Thus up to $O(S^{-2})$ in expectation, G is bounded by the indicator of
$$
                 Z_j=\frac{Y_{s_j}(v_*)-\mathbb E_{v_*,m}Y_{s_j}(v_*)}
                              {\sqrt{s_j}} \le 1/10
                             \quad\text{at every level}.                   \tag{46}
$$
We used $\log S=o(S^{1/4})$.

The lacunary levels make the last probability small by elementary independence. In fact
$$
                 Z_j=.01 Z_{j-1}+\xi_j,
$$
where the fresh increments are independent of the past, centred, with variance $(1-10^{-4})/2+o(1)$ for $j\ge1$. For large X they have variance at most one and probability at least $1/4$ of exceeding $1/5$. This follows uniformly by the Lindeberg central limit theorem along any sequence of parameters, since the largest normalized prime summand tends uniformly to zero and (45) applies. The corresponding normal tail exceeds $1/4$, already by bounding its density from above between zero and $1/5$. For $z\le1/10$ use $B(z)=1+(z_-)^2/20$ with $z_-=\max(0,-z)$. Then
$$
     \mathbb E\big[\mathbf1_{\{.01z+\xi_j\le1/10\}}B(.01z+\xi_j)\big]
                   \le .9 B(z).
$$
For $-4\le z\le1/10$ the bound on the left is $3/4+(1+.0001 z^2)/20$. Below $-4$ use $1+(1+.0001 z^2)/20$. Both suffice. Since $\mathbb E B(Z_0)$ is bounded, iteration gives probability $O(S^{-.005})$ in (46), using $\log(.9)/(8\log 10)<-.005$.

The part $|v_*|>S^5$ in (43) is negligible by uniform Fourier decay. Thus $\mathcal A\,G|W_\psi|^2\ll S^{-.005}$. Without G the second moment is bounded by (43) at $a=b=1$. Use Cauchy–Schwarz on the success event in (44) and on its complement to obtain (38), with room in the stated exponent. For shifts depending on $m/X$, apply the fundamental theorem of calculus on $[1,2]$ to the free shift parameter, using the same bounds on the translated shape and its derivative.

For a shape satisfying the right-tail condition of §1.13 remove the restriction on support by cutting off at $|\log n-\log N_1|\le 9\log L$ with a smooth transition. On each remaining unit interval the coefficient square sum without the shape is bounded since $\sum_{n\le x}|\lambda_n|^2\ll x$ by the nonnegative Tauberian theorem on the fixed square series of §1.14. For the very long **positive** tail the ordinary large sieve alone would cost $e^{v/2}$ at log offset v. Here we use the uniform exponential bound of §1.13. This is the case for the Bessel shapes used here. With this condition summation of the large-sieve root bound $O(1+e^{v/2})$ times the shape supremum is negligible. On the negative tail Schwartz decay suffices. This proves the estimate on that stated shape class.

**Scope and controls.** The height is sampled in the second law from $|\widehat f|^2$, not chosen independently at each level. At $p\mid m$ the local variable equals zero deterministically. With Haar phase and local coordinate $\Re(bz)$ the unweighted mean is zero and its variance is $|b|^2/2$. Multiplication of the density by its first perturbation $1+2\Re(bz)$ gives mean $|b|^2$. Reversing just the phase of the linear perturbation need not give that value. The Fourier transfers and the contraction require the **same** height at every level.

In particular under location the Bessel shapes of the reflected doublet wave satisfy, on each dyadic block, a first mean tending to zero at rate $O((\log L)^{-1/1000})$ uniformly when their log length lies between $H$ and $2L-H$ as in (37). This gives a dyadic quantitative version of the middle part of [R10 (241)](ROUND10_REPORT.md#L4634), at the price of the location premise. It does not by itself give (219), which takes a different order of limits.

### 1.16 An integral condition on the same moments at fixed absolute precision

**PROVED-FULL [implication | unchecked | class], using location and the R10 wave input isolated in §1.9.** For the genuine scalar-at-infinity doublet, fix any centre a, and use (12) with sufficiently large fixed B. Write $b_h$ for its hth moment, including **all** prime powers through $m^{3B}$ and the conductor and gamma terms. There is a sufficiently small **fixed** $\eta>0$ for which the following test suffices. The small constant does not shrink with m, the number of exceptional positions, or the length of a conductor block.

On the circle with coordinate $z=e^{ix/2}$ and real period $4\pi$ use the arc
$$
                            \mathcal I=\{x:\Re z>9/10\}.
$$
Seek a real signed measure $\nu$ of total variation at most $n^2$, with integer point masses and no other part on $\mathcal I$, satisfying
$$
       \left|\int z^h\,d\nu-b_h\right|\le\eta,
                              \qquad 0\le h<n,\quad n=\lceil B\log m\rceil .
                                                                            \tag{47}
$$
Outside $\mathcal I$ even signed nonintegral weights are allowed. Let $i_{\rm int}(\psi)$ be the minimum number of **distinct negative positions inside** $\mathcal I$, ignoring their multiplicities. Use infinity if infeasible. No choice of angle, phase or logarithmic derivative from uncomputed zeros is part of the data of the test.

Then a match implies $i_{\rm int}=0$ for all sufficiently large m. Under nonmatching, on each fixed choice of (185) the population lower bound of (259) holds with $i_{\rm int}$ in place of its eigenvalue count. In particular tightness on **one** sequence would suffice. The same is true with Hermitian moment errors at most $\eta/2$ after choosing $\eta$ with slack. One can test just the rationally rounded values at that constant error. For any fixed row this is a finite problem over the reals. Indeed the exterior is compact and the signed exterior moments with the mass budget belong to the scaled convex hull of zero and the two signs of the moment curve there. Its real dimension is at most $2n-1$, so $2n$ exterior atoms suffice by Carathéodory. Use at most $n^2$ signed unit copies in the open arc, enforce coincidences or count distinct negative positions after netting, and represent every z by its real and imaginary coordinates on the unit circle. These are polynomial constraints with bounded integer choices. This gives no claim of efficient decision at large n.

For the necessary direction and feasibility, let $\mu$ be the actual signed measure of (12) folded onto the circle, except that **on the inner arc** it consists of the exact integer orders at $a+x$, with weight one and no aliases. Its total variation is $O(l)$ by the unit bound, where $l=\log m$. Its moments differ from the data by $O(l e^{-c n})$ by the sinc tail, since this arc has $|x|<1$ in the central period. If matched all its masses are nonnegative. The other direction will be proved by constructing a meromorphic correction from $\sigma=\nu-\mu$ on an arc avoiding the exceptional negative positions. Three features matter. First the integrated discrepancy of integer orders can only have integer jumps. Second this enforces the correct **phase on the reflected side**. Third the remaining positive and negative frequency corrections act on the two radial waves in the short direction for each of them. Fixed entry tolerance in (47) is obtained by treating all three.

**Controls.** The positive integer mass $2\delta_0$ is admissible with no negative positions for its own exact moments and $n\ge2$. The signed mass $-\delta_0$ cannot admit a positive representative on the full circle even at tolerance below one by its zeroth moment. With signed exterior allowed, a stronger exclusion holds for all large n and sufficiently small tolerance. Test the moments by $((1+\Re z)/2)^{n-1}$, whose coefficient sum in absolute value is one and whose value is one at the centre. It is at most $(19/20)^{n-1}$ outside. Thus a nonnegative interior with total exterior variation at most $n^2$ cannot give a reading within $1/2$ of $-1$. The fractional endpoint representative of (35) inside the arc fails the integer requirement despite its positive semidefinite moment matrix. No inference of integrality from the Toeplitz sign is made.

This comparison is separate from (34). It uses the **same moments** with much less numerical precision but an additional geometric restriction on a representative of them. The open upper estimate now has an integral formulation on the original labels. A positive semidefinite moment extension with arbitrary real weights cannot simply be substituted for (47).

### 1.17 Why the reflected phase is forced

**PROVED-FULL [theorem | unchecked | class].** Take a good row of (25) and let $\nu$ meet (47). Work in a fixed open subinterval U of the inner arc on which $\nu$ has no negative atom. Write
$$
        \sigma_j=\int e^{ijx/2}\,d\sigma(x),\qquad
              \|\sigma\|_{\rm TV}\ll l^2,\quad |\sigma_j|\le 2\eta
                                              \quad(|j|<n).
$$
Let f be a smooth real cutoff compactly supported in U and identically one on a smaller interval about $\tau$. It can be taken by rescaling a fixed shape. Put $\alpha=f\sigma$, $a_j=\int e^{ijx/2}d\alpha(x)$. For B sufficiently large and $\eta$ sufficiently small, **independently of U**, we have
$$
 \begin{split}
   \|\alpha\|_{\rm TV}&\ll_f l,\qquad
   |a_j|\le C_*\eta\quad (|j|\le n/2),\\
   \left(\sum_{|j|\le n/2}\frac{|a_j|^2}{(1+|j|)^2}\right)^{1/2}
                         &\ll_f \frac{\log l}{\sqrt l},\\
   \left|\exp\left(i\int h(x-\tau)\,d\alpha(x)\right)-1\right|
                         &\ll_f\frac{\log l}{\sqrt l},
            \qquad h(x)=x/2-\pi\,\operatorname{sgn}(x)
                                  \quad (-2\pi<x<2\pi).
 \end{split}                                                               \tag{48}
$$
Extend h periodically and take either one-sided value at zero. Here $C_*$ is absolute for the fixed cutoff shape. Constants with subscript f may also depend on fixed buffers in U. All statements are for large l after these intervals are fixed.

**Counting locally.** Let $R=\lceil\log l\rceil$. Every interval of radius $R/l$ on a compact subinterval of U contains $O(R)$ total absolute mass of $\sigma$, with a leading bound independent of the subinterval. This holds for $\mu$ by (25). Test (47) with the periodization of $K((x-t)l/R)$ for a nonnegative Schwartz function K bounded below by one on $[-1,1]$ with smooth transform supported in $[-1,1]$. It has degree at most $2l/R$, with bounded sum of absolute Fourier coefficients. Against $|\mu|$ the reading is $O(R)$ by (25) and inverse-power summation. A fixed positive distance away, the test costs $O_{U,j}((R/l)^j)$ for any j, absorbing even the $O(l^2)$ total variation there. Positivity of $\nu$ on U proves the count. Covering the support of f proves the first assertion. Also the Fourier coefficients of a rescaled smooth cutoff of width b are bounded by $C_k b(1+b|j|)^{-k}$ for a fixed shape. Their absolute sum is uniformly bounded. Thus convolution with $\sigma_j$ gives the individual bound in (48), using rapid decay against $O(l^2)$ for $|j|\ge n$. This last assertion does not yet give the square-sum or phase bound.

**A periodic primitive.** Put
$$
   V(t)=\frac1{2\pi}\int h(x-t)\,d\sigma(x),\qquad
        V'= \sigma-\frac{\sigma_0}{4\pi}\,dt
$$
in distributions. It has mean zero, and its low Fourier polynomial $V_0$ on $|j|< n$ has coefficients of modulus $\le 2\eta/(2\pi |j|)$ for $j\ne0$. Since $\sigma$ has integer jumps as a measure on U, for some real c,
$$
            V(t)-c+\sigma_0 t/(4\pi)\in\mathbb Z\quad (t\in U)
$$
with one-sided representatives at atoms. Write $D(t)=V_0(t)-c+\sigma_0 t/(4\pi)$. For t on any fixed compact subinterval of U we claim
$$
       \operatorname{dist}(D(t),\mathbb Z)
           \le\int_{|y-t|\le R/l}|D'(y)|\,dy+l^{-10}.                        \tag{49}
$$

To prove this, subtract the integral on the right from the left and suppose the difference is positive. On $y=t+(R/l)x$, $|x|<1$, the function $V-V_0$ has modulus at least this difference and can change sign only at the integer jumps of V. There are at most $C_0 R$ sign changes there, counting **distinct** points, by the count just proved. Let $p(x)$ be the product of $x-x_i$ at those sign changes, with a global sign making it agree with $V-V_0$ on this interval. Multiply p by
$$
              (\sin(\pi x)/(\pi x))^{2m_0},\qquad m_0=\lceil D_0 R\rceil
$$
for a sufficiently large fixed $D_0$. The integral of this product against $(V-V_0)(t+(R/l)x)$ over the real axis is zero. In fact the test has Fourier support $[-2\pi m_0,2\pi m_0]$ by convolution and differentiation, and $2\pi m_0<n R/(2l)$ if B is large enough. Periodize the integrable test after the change of variable to see the exact orthogonality. The power can be chosen with $2m_0>\deg p+4$, so the periodization is continuous.

On $|x|\le1/4$ the integral of the absolute test is at least
$$
                \tfrac12 e^{-C_1 R}
                            \left(\frac{\sin(\pi/4)}{\pi/4}\right)^{2m_0}.
$$
Indeed each $\log|x-x_i|$ has an absolute lower bound on its **average** there by local integrability uniformly over $|x_i|\le1$. Apply Jensen. On $|x|\ge1$ the tail against $V-V_0$ is $O(l^2 2^{C_0 R}\pi^{-2m_0})$ since $|p(x)|\le(2|x|)^{C_0 R}$ and $\|V-V_0\|_\infty\ll l^2$. Choose $D_0$ so the ratio is below $l^{-10}$. This proves (49). The constants needed in B depend on the count bound, not the subinterval length. This is a local use of **integer** jumps. With fractional weights even the assertion that the primitive runs in one translate of the integers need not hold.

**One common integer.** The $L^2$ norm of $D'$ on a bounded interval is $O(\eta\sqrt l)$, with constants depending on B. By Young's inequality and (49), on a fixed compact interval slightly larger than the support of f we have
$$
  \int |D(t)-N(t)|^2dt\ll \eta^2 u+l^{-20},\qquad
                   u=R^2/l ,
$$
where N is the nearest integer with any tie rule. Also
$$
         \int |D(t+v)-D(t)|^2dt\ll\eta^2 |v|\qquad(|v|\le1)
$$
on this interval, by Parseval and $\sum_{j\ge1}j^{-2}\min(1,j|v|)^2\ll |v|$, including the linear term. Thus for $|v|\le2u$ the corresponding integral for N, away from the ends, is $O(\eta^2 u+l^{-20})$.

Partition the interior into consecutive cells of length u covering the support with a buffer. The mean squared difference of N at two points of any one cell or pair of adjacent cells is $O(\eta^2+l^{-20}/u)$ by integrating the translation bound. Choose $\eta$ sufficiently small in terms of the fixed constants. Since N is integer, each cell has one value on more than $9/10$ of it, and these values agree across adjacent cells. Denote that common integer by $N_*$. To sum the errors, on each cell E use
$$
       \int_E |N-N_*|^2
            \le \frac{2}{u}\int_{E\times E}|N(x)-N(y)|^2dx\,dy .
$$
Sum first and integrate the translation estimate over $|v|\le u$. The result is $O(\eta^2 u+l^{-20})$ **in total**, with no factor for the number of cells. Consequently
$$
                        \|D-N_*\|_{L^2(\operatorname{supp}f)}
                                      \ll (\log l)/\sqrt l .                \tag{50}
$$
The argument applies as well on the entire compact buffer. In particular the constant in the smallness required of $\eta$ is independent of its length.

**Returning to the moments.** On U the measure $\sigma$ is the derivative of
$$
                  E=V-c+\sigma_0t/(4\pi)-N_*=(D-N_*)+(V-V_0).
$$
Integrate against $f(t)e^{ijt/2}$ by parts. For $|j|\le n/2$ the high-frequency term $V-V_0$ costs $O_{f,A}(l^{-A})$ for every fixed A, by the smooth Fourier tails of f and $f'$ and the polynomial bound on total variation. Parseval and (50) applied to $f(D-N_*)$ and $f'(D-N_*)$ give the square-sum assertion of (48). To compute the saw phase integrate by parts against $h(t-\tau)f(t)$. The jump contributes $2\pi$ times an **integer**, since E has integer one-sided values there. Equivalently perform the integration separately on the two open sides and include any atom at $\tau$ with the chosen endpoint convention. The remaining multiplier is $f/2+h(t-\tau)f'$, smooth since f is constant there. It costs $O_f((\log l)/\sqrt l)$ by (50) and the same smooth-tail argument. This proves (48).

**Small controls.** A primitive jumping by $1,-1$ about a small interval has integer interior levels after subtracting its constant, whereas jumps $1/2,-1/2$ produce two incompatible residue classes. Moving the cut across one atom multiplies the exponential by its jump phase in addition to the linear drift. The integer gives factor one, the half-integer gives $-1$. The local sign test in (49) with no changes has $p=1$, and with one change at zero has $p=x$ up to sign. Both tests have zero pairing with a pure high-frequency exponential above their support. A constant term instead has positive pairing with the first test, showing why projection off the low frequencies is essential.

### 1.18 Transferring the integral moment comparison to the two radial waves

We complete §1.16. Use $s=1/2+ia+z$ here, so the order at $a+x$ is at $z=ix$. On the right half-plane take
$$
 Q(z)=\exp\int\log(1-e^{(ix-z)/2})\,d\alpha(x)
      =\exp\left(-\sum_{j\ge1}a_j e^{-jz/2}/j\right),                     \tag{51}
$$
using the branch from the series. This is a finite product of powers, since $\alpha$ is supported on the inner arc and is atomic there. Its continuation to the left through the plateau $f=1$ is
$$
 Q(z)=
  \exp\left(-\tfrac12(z-i\tau)a_0+i\int h(x-\tau)d\alpha(x)\right)
     \exp\left(-\sum_{j\ge1}a_{-j}e^{jz/2}/j\right).                        \tag{52}
$$
Indeed $1-w=-w(1-w^{-1})$. At the crossing $\Im z=\tau$, the continuous change of logarithms gives $\log(-w)=i h(x-\tau)$ for $w=e^{i(x-\tau)/2}$. On moving the crossing inside the plateau a branch jump contributes $2\pi i$ times an integer. At nodes of the plateau the local orders of Q are the masses of $\nu-\mu$ there, with the original orders in $\mu$ **unweighted**. Thus multiplying the completion by Q gives a holomorphic function across the plateau, including at nodes. We need an actual meromorphic correction on a connected window of the line, not a separate choice of left phase at each crossing.

Take a Fourier test strictly inside the plateau and the radial filter in §1.9. Use verticals $\Re z=\pm w_0$ with $w_0$ as in (23) **enlarged here to** $w_1=C_1\log L/L$ for a fixed large $C_1$. The good-row estimates in §1.8 at these verticals give $|F_\psi|\le L^{C_2}$ up to $|t|\le L^2+1$ for the raw function. For example integrate (18) from $w_0$ to $w_1$ using the cell counts. The absolute kernel sum is $O(L)$ at each intervening width by (25), and restoring the conductor and gamma terms costs $O(L)$ per unit. This gives constants independent of B. On the two verticals truncate the **logarithmic series** in (51) and (52) at $\lfloor n/2\rfloor$. Their omitted parts are $O_f(l e^{-nw_1/4}/(1-e^{-w_1/2}))$ by (48). Choose B large enough after $C_1,C_2$ so that the errors after exponentiation are negligible against all vertical costs. In fact the retained series have absolute value at most $O(1)+C_*\eta\log n$ there. The real-exponential part of the prefactor (52) has modulus $1+o(1)$. Only fixed powers of L must be beaten.

To close the rectangle choose two crossings in fixed buffer intervals, inside the plateau but a positive distance from the Fourier support. They can be chosen with $|F_\psi|\le L^{C_3}$ along each whole horizontal segment by the crossing argument of §1.8, or the same argument at width $w_1$, using (25). We also need $|Q|\le L^{C_4}$ there. Uniformly over $0\le r\le1$, the absolute tail
$$
        \left|\sum_{j>n/2} r^j e^{ijy/2}/j\right|
$$
is bounded by $C/(n|y|)$ for $1/n\le|y|\le2\pi$ and by $C(1+\log(1/(n|y|)))$ for $0<|y|<1/n$. Use summation by parts, splitting first at $1/|y|$ in the smaller range. This majorant has integral $O(\log n/n)$ over a period. The mean of its integral against $|\alpha|$ at a crossing height in either buffer is therefore $O_f(\log l)$, by (48). By Markov, avoiding finitely many individual nodes as well, both the Hecke and Q requirements hold on a positive fraction of each buffer. This proves the horizontal bound. Now choose the length constant $C_0$ in R10 (160)–(168) last to overwhelm all outside powers on those crossings and outside the buffers. This choice may depend on the test and the intervals. The radial length is $B_0=C_0\log L$, with $w_1 B_0=o(1)$.

The contour integral of the filtered integrand times Q around this rectangle is zero. Replace Q on the two verticals by the truncated expressions just obtained and extend them to the whole verticals. Indeed from the buffers through height $L^2$ the separated filter gives arbitrary fixed logarithmic savings by increasing $C_0$ as above. Beyond $L^2$ use angular exponential decay from R10 (85) and a crude raw bound
$$
                   |F_\psi(s)|\le\exp\{C(L+\log(2+|\Im s|))\log L\}
$$
on these verticals, by integrating the Hadamard derivative from the exterior using the unit bound and distance $w_1$ in the real direction. Use reflection on the left. With the truncated **entire** expressions shift each line separately back to the absolute line on its own side. No divisor is crossed by location. On strips from the inner verticals to the absolute lines the truncated series remain bounded in modulus after exponentiation by fixed powers of L, since each exponential mode contracts in the direction of the shift. For these last shifts arbitrary fixed polynomial conductor losses in the other factors are harmless at remote heights.

**The smallness after shifting.** Denote the original direct wave at $e^v Z$ by $U_\psi(v)$ and the original opposite wave at $e^{-v} Z$ by $V_\psi(v)$, with the root number included, for fixed Z in the upper half-plane. Use the normalization in R10 (82)–(84). A term with index j in the exponential series **after exponentiation** on the right evaluates, up to a unit phase, at
$$
             U_\psi(v+j/2).
$$
The term on the left evaluates at
$$
             V_\psi(j/2-v-a_0/2)
$$
up to unit phases, including (52)'s saw phase and the recentering by a. These signs follow from the factor $e^{(1/2-s)v}$ in the original Mellin formula. The right constant term is the original direct wave. The j-zero term on the left has coefficient $1+O_f((\log l)/\sqrt l)$ by (48), and displacement of the same size. The resulting error tends to zero in absolute first mean after radial integration. Indeed use the first-derivative estimate in R10 (166) on the original interval and its bounded enlargement, and integrate $O((1+|v|)^2)$ against the Schwartz weight. First derivatives are allowed there by the same compact angular and radial bounds. We use the same convention for the small displacement in the other terms, taking suprema over displacements at most one by integrating one more derivative.

For clarity, the estimates on the individual terms used next are as follows. All means in these estimates are dyadic normalized by $X^2$, and one may restrict rows. The cutoff $|v|\le B_0$ remains in place.
* The direct terms at $v+j/2$ have bounded second moment for $j\ge0$ by R10 (148), since the length is at most a fixed power of L. They decay superexponentially in positive log argument.
* The opposite terms at $w=j/2-v$ have bounded second moment for $w\ge0$, again by R10 (148), since their length is $\asymp X^2 e^{-w}$. For $w<0$ the needed first mean is $O((1+|v|)^2)$ by R10 (166) after subtracting the direct term. These estimates hold on bounded translates with adjusted constants. For $w>2L$ there is also superexponential decay in $w-2L$.
* Put $H=L/(\log L)^{40}$. On $H\le w\le 2L-H$ the opposite terms have first mean $O((\log L)^{-1/1000})$ by (38), with fixed factors in the length handled as translations of the shape. Indeed the Bessel shapes and fixed derivatives are Schwartz in the log variable with right tail $O(e^{-v})$ and left tail $O((1+|v|)^C e^{v/2})$. Use both parity signs, either dual and the modulus shift in (38). The small row-dependent displacement is harmless by the same estimate for derivatives and a bounded integral of them. Unit phases never cost anything.

One must pay for the **row dependence** of the coefficients of Q. Split either truncated logarithmic series at
$$
                  j_*=\lfloor L/(\log L)^{10}\rfloor .
$$
Treat the coefficients at the boundary $\Re z=0$, without using any vertical damping. For the low part with $1\le j\le j_*$ the $\ell^2$ norm is at most $A_L=C_f(\log L)/\sqrt L$ by (48), and the $\ell^1$ norm at most $\sqrt{j_*}A_L=O_f((\log L)^{-4})$. For the high part use the **same deterministic majorant on every row**
$$
            b_j=C_*\eta/j \quad
                    (j_*<j\le \lceil B(L+\log 2)\rceil),
$$
zero elsewhere. For the exponential of this majorant in the convolution algebra, denote the coefficients by $d_j^*$, including $d_0^*=1$. They satisfy
$$
 \sum d_j^*\ll_B (\log L)^\xi,\qquad
   \max_{j>0} d_j^*\ll_B(\log L)^{10+\xi}/L,\qquad
                  \xi=10C_*\eta<1/2000 .                                   \tag{53}
$$
Use the sum of the logarithmic majorant and, for the second estimate, keep one factor in maximum norm. The nonconstant part starts beyond $j_*$. Fix $\eta$ this small as well as meeting §1.17.

The rth convolution power of the low part, $r\ge1$, has support through $r j_*$ and $\ell^2$ norm at most $A_L(\sqrt{j_*} A_L)^{r-1}$. For **each fixed shift** k from the exponential of the high part, pair this power by Cauchy–Schwarz with the $rj_*$ wave terms at indices $k+j$. In first mean the cost is at most
$$
                C \sqrt{rj_*}\, A_L(\sqrt{j_*}A_L)^{r-1}
$$
on the portions with bounded second moments. This uses the sum of the actual second moments, and requires no independence. The other portion $w<0$ is possible only at $k=0$ with $j\le2|v|+2$. By the coefficient maximum bounded by the same $\ell^2$ norm and the first means above it costs at most $C(1+|v|)^3 A_L(\sqrt{j_*}A_L)^{r-1}$. Integrate against the absolute Schwartz weight. Sum with $1/r!$ and (53) over k. The total tends to zero.

The terms with **only** the high part and positive index use (53) directly. The direct side is negligible by decay. On the opposite side use (38) for $j_*<j\le 4L-4H$, since $|v|\le B_0=o(H)$ and $j_*/2-B_0\gg H$. This costs $O_B((\log L)^{\xi-1/1000})$. The $O(H)$ indices within $4H$ of $4L$ cost $O_B((\log L)^{-30+\xi})$ by the maximum in (53) and the bounded first means. Farther out use superexponential decay. These estimates justify all sums, or one may first work with the absolutely convergent exponential series on the outer lines. In particular a bound on the $\ell^1$ norm of unspecified row-dependent coefficients was **not** used to multiply a supremum of separate first means.

We have proved that the original filtered wave discrepancies vanish in dyadic first mean on the good selected rows with no negative position of $\nu$ in U. In this assertion one can equivalently cap the absolute reading at one and ignore $o(X^2)$ exceptional rows. For the uncapped estimates only the good rows were needed. As in §1.9, remove truncations using R10 (166), pass to logarithmic blocks and the limiting laws, and take the minimum of the readings from any $H_0+1$ subintervals with pairwise disjoint closures inside the arc. On $i_{\rm int}\le H_0$ one subinterval has no negative position. Choose one admissible representative per such row. The local argument applies to that subinterval and a smaller plateau around the chosen test support. The no-isolated-point and common lower mass assertions in §1.9 give the conclusion of §1.16. The constant $\eta$ did not depend on $H_0$, since the coefficient majorant in (53) used the **uniform** cutoff bound in (48). Only rates of convergence and buffer choices can depend on the fixed tests and $H_0$.

**Controls.** For one factor of exponent one, $1-w=-w(1-w^{-1})$ forces exactly the phase in (52). For exponent one half, continuation around the node changes the sign. Omitting the phase in (52) would give a wrong value even for $w=i$ at the crossing. The shifted indices $v+j/2$ and $j/2-v-a_0/2$ also test the orientation. At $v=0$, reversing the high left shift would send its length from $X^2e^{-j/2}$ to $X^2e^{j/2}$, outside (38).

### 1.19 First primes alone in short moving log intervals

**PROVED-FULL [implication | unchecked | class], conditional on the same wave input and location.** There is also a version of (47) with $O(l)$ signed real or complex measurements using first primes only, and no per-row recovery of a zero. It uses the **same** monomial labels but a different analytic window. In the original (12) and (34) keep all powers and the original metric.

Take $r=\lceil C\log l\rceil$ for a sufficiently large fixed C, and $W_r$ as in (12). Put $j_0=\lfloor\sqrt l/(\log l)^2\rfloor$ and, for $0\le j<n$, write $g_j(t)=W_r(t-a)e^{ij(t-a)/2}$. Replace $b_j$ by
$$
  \begin{split}
  y_j={}&\frac{d l}{2\pi}\int g_j(t)\,dt\\
  &-\frac{\mathbf1_{j>j_0}}{2\pi}
     \sum_{\substack{p\ {\rm good}\\|\log p-j/2|\le2r}}
         \frac{\log p}{\sqrt p}
       \left(A_p\widehat g_j(\log p)+\overline{A_p}\widehat g_j(-\log p)\right),
        \qquad A_p=\chi(\mathrm{Fr}_p)\psi(p).
  \end{split}                                                              \tag{54}
$$
The second prime half is zero once $j>4r$, by support. Keep the factor $e^{-ia\xi}$ in $\widehat g_j(\xi)=e^{-ia\xi}\widehat W_r(\xi-j/2)$. The largest prime is $\le m^{B/2} l^{O(1)}$. Neither a long overlapping sum of all earlier primes at each j nor any small-prime main term besides the conductor is needed. Use the same fixed $\eta$ with slack. Under matching the minimum count in (47) for these measurements is **tight** on every sequence. It need not be identically zero on exceptional rows in this variant. Under nonmatching the same uniform lower mass above every threshold holds.

**Permitted errors for the integral test.** First use the exact signed moments with $W_r$ in place of $W_n$. In the inner arc replacing $W_r$ by one and omitting aliases there costs $O(l e^{-c r})$ by the sinc estimates. Take C large. All the physical count and measure conditions for (48) are unchanged. In addition to the fixed entry tolerance in (47) one may allow errors $E_j$, extended Hermitianly, satisfying
$$
      \sum_{|j|<n}|E_j|^2=o(l/(\log l)^2),\qquad
         \max_{j_*/2\le|j|<n}|E_j|=o(1),\qquad
                  j_*=\lfloor L/(\log L)^{10}\rfloor.                      \tag{54a}
$$
In fact the count test in §1.17 pays $O(\sqrt{R/l}\|E\|_2)$ more by Parseval. In (49) the high-pass argument is unchanged. The additional derivative norm for $V_0$ and the linear correction is $O(\|E\|_2)$. For $|v|\le2u$ in (50) the translation bound now pays $O(v^2\|E\|_2^2)=o(u)$, enough for both the adjacent-cell argument and its sum. The $\ell^2$ conclusion in (48) is therefore unchanged, including the control of the localized total mass and the phase. The individual bound there is needed only on $j_*\le |j|\le n/2$, and convolution with the cutoff uses the second part of (54a), with rapid decay for the leakage from $|j|< j_*/2$. In the contour proof the contribution of the **low** part of each logarithmic series is bounded by its $\ell^1$ estimate following (53), so no uniform individual bound on that part was needed. The same reasoning works for errors satisfying (54a) outside a set of dyadic mass tending to zero.

**Verification of (54a).** The archimedean remainder after keeping $d l$ has bounded total coefficient square sum and individual coefficients $O(1/(1+|j|))$, by periodization and integration by parts. Indeed the gamma derivatives have logarithmic growth and bounded first derivative on the line, while $W_r$ has uniform weighted real tails and $W_r'=K_r(\cdot+2)-K_r(\cdot-2)$ has bounded logarithmically weighted $L^1$ norm. All fixed bad and $v\ge3$ terms are absolutely summable before taking these Fourier coefficients. The sum of their squared coefficients is bounded by Parseval applied to their periodized product with $W_r$. Their uniform high tail tends to zero by taking a finite set first and using the same variation bound on each fixed exponential.

For the squares restrict to $p^2\le\exp(n/2+2r)$ once for all entries. The difference between a high coefficient cutoff and the exact per-entry support contributes zero. Apply the argument following (22) to the corresponding square polynomial in t. Its second mean over all characters modulo m is bounded uniformly in t, and the part with $p>P$ has limsup at most $C\sum_{p>P}(\log p)^2/p^2$ in this mean as m grows. The same statements hold for the **sum of squared Fourier coefficients** after multiplication by $W_r(t-a)$ and periodization, by Parseval and Cauchy–Schwarz over the periods using the uniform weight tails. For $p\le P$ fixed the Fourier support misses $|j|\ge j_*/2$ eventually. Let P tend to infinity after taking the limsup. This proves (54a) in probability for squares.

Finally the omitted first primes at $0\le j\le j_0$ may be cut off once at $\log p\le j_0/2+2r$. For large m this is $p<m$. Character orthogonality over all characters at m is diagonal and the resulting second mean is $O((j_0+r)^2)$ by the prime sum with weights $(\log p)^2/p$. The same periodization gives this bound for the sum of the squared errors, and the omitted indices are below $j_*/2$. Since $(j_0+r)^2=o(l/\log^2 l)$, Markov proves (54a) on a set of full limiting mass. In using all characters for nonnegative squares one multiplies by $\varphi(m)/X^2$ and sums, allowing any restrictions on the primitive family. The matching case uses the exact integer measure with the window $W_r$, but (54a) alone would not make every low entry accurate to $\eta$. We give the needed additional step next.

**Necessary direction for noisy low modes.** To have an immediate necessary direction, use (54) with the following explicit error budget on the fit. For $j<j_*/2$ allow a vector of squared norm at most $l/(\log l)^3$ in addition to the fixed entry tolerance, and use the fixed tolerance alone elsewhere. Use $j_*=\lfloor l/(\log l)^{10}\rfloor$ for this per-row rule, harmless by adjusting the dyadic split by a factor of two. The second moments just proved are $O(1+l/(\log l)^4)$, so on a set of full limiting mass the extra low error is allowed and the high error is $o(1)$. Thus matching gives zero negative positions there. Conversely the budget itself satisfies (54a), so the same proof excludes tightness under nonmatching. This low-mode budget is part of the **definition** of the first-prime test. It is not needed for (47) on the actual all-power matrix.

**Controls.** Dropping the conductor as well would cost order l already at $j=0$, violating even this budget. The positive log ray at $j>4r$ is active and the negative one is empty. At $j=0$ a raw prime-power formula with this window needs both rays before the low-mode error argument. For $m=8$ the four unit classes all square to one, so using only $2^{\omega(m)}$ classes to estimate the omitted squares would fail.

### 1.20 A signed determinant of two nonnegative orders on the archive labels

**PROVED-FULL [theorem | unchecked | class].** Return to the two quantifiers in [Dedekind](../../../statements_only/statements_only/DedekindConjecture.lean#L8-L23). In a normal closure the first tests the permutation character minus one, and the second the sum for the intersection and generated subgroup minus both individual permutation characters. They are genuine by the two fixed spaces formula. In particular two distinct subgroups of order five in $G=A_5$ or $2.A_5$ meet trivially and generate G. Downstairs this follows from the Sylow count as in §1.5, upstairs from nonsplitting. With $H$ either subgroup and $\pi=\mathrm{Ind}_H^G1$, take the **two marks in this order**
$$
 B=\mathrm{Reg}_G-1,\qquad R=\mathrm{Reg}_G+1-2\pi .
$$
B here is a character. Denote the orders by $b,r$ respectively, unrelated to the earlier bandwidth. Use ordinary labels $(1,3,3',4,5)$ and append $(2,2',4_s,6_s)$ upstairs. Then $R$ is the degree-37 or degree-73 row respectively. At the identity, at nonidentity elements of order five, and elsewhere its values are
$$
                       (37,-3,1)\quad\text{or}\quad(73,-7,1).
$$
Indeed $\pi$ has value $|N_G(H)|/5$ on nontrivial elements of H. For $A_5$, this particular character suffices to control all exceptional join–meet pairs by [R13 (1)](../../wave-20/astra63_w20_r13_deg37_a5_and_scale_deriv_artin.md#L15-L36). No analogous assertion about *all* pairs upstairs is needed.

There are two **entire** monomial products $U,V$, with no trivial summand, for which
$$
 \binom{B}{R}=H_2\binom{U}{V},\qquad
 H_h=\begin{pmatrix}h&1\\ h&-1\end{pmatrix},\qquad
 rb=\det\begin{pmatrix}2u&v\\v&2u\end{pmatrix}=4u^2-v^2,                     \tag{55}
$$
where $u,v$ are their orders in the strip. In particular $u,v\ge0$ and
$r\ge0$ iff $v\le 2u$. The four-window sign has a two-by-two **marked** determinant, even though the unmarked metric below cannot give the determinant sign.

For the proof let $\xi$ generate the characters of H. Inversion is realized by conjugation. Thus $U=\mathrm{Ind}_H^G(\xi+\xi^2)$ satisfies $2U=\mathrm{Reg}-\pi$. Also $V=\pi-1$ is $3+3'+5$ downstairs and adds $2\cdot6_s$ upstairs. This follows by the character table, or by averaging on H. In $A_5$, $3+3'$ is induced from the sign on the dihedral normalizer and 5 from a nontrivial cubic line of $A_4$. Upstairs inflate these and use the line on the binary normalizer $x\mapsto-1,y\mapsto i$ of §1.5. It occurs once in $6_s$ by counting the weights $\pm5$ paired by y, hence induces exactly that six. This proves the assertions by abelian Hecke holomorphy, including the local factors at ramified primes by inertia invariants. The same proof works over any number field. In fact $U,V$ can also be defined by induction and fixed spaces without any choice of the generator. The identity (55) needs no hypothesis about locations.

Write an ordinary formal divisor as $(m,x,y,z,w)$, put $p=x+y$, and use the seven [Hecke inequalities](../../wave-20/astra63_w20_r13_deg37_a5_and_scale_deriv_artin.md#L15-L31)
$$
               m,\ m+z,\ p,\ p+z,\ w,\ x+z+w,\ y+z+w\ \ge0 .
$$
The four readings are $r=p+4z+3w,\ b=3p+4z+5w,\ u=p+2z+2w,\ v=p+w$. With extra spin entries $(s,t,f,g)$ they increase by $2s+2t+4f+2g,\ 2s+2t+4f+6g,\ s+t+2f+2g,\ 2g$. On the unrestricted integral divisor lattice the image $(u,v)$ is all of $\mathbb Z^2$ by the columns for x and w, of determinant $-1$. Thus the **order** image in $(b,r)$ is exactly $b+r\equiv0\bmod4$.

At $m=1$ the negative ordinary cases are exactly $W=(1,1,1,-1,0)$ and $W$ plus either triplet. To see this, $z\ge-1$ forces $z=-1$, and $w\ge1$ would give $r\ge0$ by $p\ge1$. Now $x,y\ge1$ and $p<4$. Equivalently the first case is detected by $b=2$ alone and the second by $b=5$ and $u=1$. Indeed $z\ge-1$, $p,w\ge0$ leave just $p=2,z=-1,w=0$ in the first case. For $b=5$ there is also $p=0,z=0,w=1$ with $u=2,r=3$. A change $-1\mapsto1$ at fixed $b=5$ would violate the integral image. A change $-2\mapsto2$ at $b=2$ respects it but fails the Hecke test. In particular one should not assume that independently flipping the sign is an admissible divisor operation.

|Formal test|$b$|$r$|$u$|$v$|$rb^3$|
|---|---:|---:|---:|---:|---:|
|$W$|2|$-2$|0|2|$-16$|
|$W+3$ or $W+3'$|5|$-1$|1|3|$-125$|
|$1+5$|5|3|2|1|375|
|D19 ordinary part|4|0|1|2|0|
|D19 full|10|2|3|4|2000|
|Zero ordinary, spin $(-1,1,0,1)$|6|2|2|2|432|
|Zero ordinary, spin $(0,0,-1,1)$|2|$-2$|0|2|$-16$|

[D19](../../wave-21/astra63_w21_d13_d23_10x6pro_hostile_triage.md#L126-L141) is $(2,0,1,-1,1\,;\,1,-1,0,1)$. Its six-site test $48-24\sqrt5<0$ is consistent with these entries. The spin divisor of the last row gives the opposite sign to the preceding row, despite both passing proper restrictions. These are formal tests. In particular neither $W$ nor the last row is asserted to occur as an arithmetic divisor. The example $1+5$ means a formal vector with one copy each of the trivial and degree-five characters. At $m=0$ there is no ordinary failure since $z\ge0$.

### 1.21 An integral four-leg lift attaining the two-against-two bound

**PROVED-FULL [theorem | unchecked | class].** Here the lift means an integral multilinear form on the actual input labels, with a specified complex evaluation and all scalar denominators. No algebraicity of logarithms of primes or phase values is needed. Keep the input order $B,R$ on each leg. In the notation of [R10 (E)](ROUND10_REPORT.md#L122-L168) use **both** responses in each of the same four disjoint windows. Write $z_j$ for a complex input with real and imaginary axes, and put
$$
 Q(z)=\Re(z_0\bar z_1\bar z_2 z_3),\qquad
 T_{\epsilon\delta}= e_{1000}+\epsilon e_{0100}+\delta e_{0111}
                                  -\epsilon\delta e_{1011},\qquad
 \Gamma_{\epsilon\delta}=T_{\epsilon\delta}\otimes Q .                         \tag{56}
$$
Here $e$ denotes a coordinate monomial, $0=B,1=R$, $\epsilon,\delta\in\{1,-1\}$. Group a channel and an axis on each leg. The signs in Q are **fixed**. For completely independent samples, averaging the four evaluations with coefficients $1/4$ recovers (E) exactly. The four-by-four change of rows has orthogonal rows of squared length four and Smith factors $(1,2,2,4)$ (sign and permutation changes of the binary Hadamard square). Thus the denominator four for extraction from this basis is sharp on independent monomials. If one wants **only** the original four responses with no extra readings, use Q by itself selecting just $R,B,B,B$.

At an isolated ordinate the four pairs equal $(b,r)$ times the common local response on their respective legs up to errors tending to zero, by the explicit formula of R10 under the location hypothesis. The phases cancel. At the ordinate, or at a nearest common grid point as there, the limiting evaluations are
$$
       \Gamma_{+\delta}\longrightarrow 2rb^3,\qquad
       \Gamma_{-\delta}\longrightarrow 2\delta r^3 b.                         \tag{57}
$$
In particular **one** balanced lift at half weight suffices for the limiting (E). Replacing the fourth sign by $+\epsilon\delta$ would insert a nonzero $2\delta r^3 b$ in the first formula when $rb\ne0$. The controls $-32,-250,750$ for the first formula use the first three rows of the table. The D19 readings are $0,4000$ downstairs and upstairs respectively, and the last two spin tests give $864,-32$.

On the cut $02|13$, $T$ is a signed permutation matrix of size four. Its singleton densities after unit normalization are $I_2/2$, by disjoint support of the sections and equal counts. Q has eight entries $\pm1$, singleton densities $I_2/2$, and singular values $2,2$ on this cut. Indeed with signs $\sigma=(1,-1,-1,1)$, put
$$
 F_j=\begin{pmatrix}1&1\\ \sigma_j i&-\sigma_j i\end{pmatrix},\qquad
 \Delta=e_{0000}+e_{1111}\quad\text{on the axes}.
$$
Then $Q=\tfrac12(\bigotimes F_j)\Delta$ and $F_j/\sqrt2$ is unitary. This gives norm $\sqrt{32}$ for $\Gamma$, singleton densities $I_4/4$ and eight identical nonzero singular values 2. **Over $\mathbb Q(i)$** the adjugates on the axes send Q to $8\Delta$, giving the integral representative
$$
          W=T\otimes\Delta,\qquad \|W\|_F=\sqrt8,\quad H_p(02|13)=\log8
                   \quad(1\le p\le\infty).                                   \tag{58}
$$
Use the actual pullback $Q=(\otimes F_j)\Delta/2$ in evaluations. With $U=\psi=W/\sqrt8$, $l=0$, trivial finite data and $\delta$ of [R10 (30)](ROUND10_REPORT.md#L1385-L1408) taken to zero, both sides are zero. One can also take a whole-leg lift with $\nu=1$ at a prime. Thus the price after optimal transformations is exactly $\tfrac12\log8$. Q alone gives $\tfrac12\log2$. Zero rank on any nonzero primitive reduction is excluded, and the stronger full slice assertion follows next.

**Direct proof of optimality, including the residue characteristic two.** This case of the price and the exact-witness slice comparison does not need R10's tensor-power theorem. Allow a channel of dimension $q=2$ with T above, or $q=1$ with the scalar 1. Write $n=2q^2$, so $n=8$ or 2. On either side of the cut take arbitrary invertible leg maps $g,h$ of size $2q$ and let $D(g,h)$ be the ordered $n$ columns of $g\otimes h$ whose two phase labels agree. The exterior volume is at least $|\det g\det h|^q$ in the Hilbert norm at infinity or the maximum norm on minors at a finite place. To see this, write the first phase subspaces as A and C in the two legs. Use orthonormal adapted bases at infinity and unimodular bases adapted to the saturated intersections at finite places. The minor using rows $A\otimes C$ and the two quotient blocks tensored together is block triangular. Its determinant is the product of the four diagonal determinants to the power q by the Kronecker determinant formula. This proves the bound even over a finite local extension. For the algebraic closure only finitely many coordinates are involved.

The transformed flattening of W is $D_{02} P D_{13}^{\,t}$ where P is a signed permutation matrix of size n. The exterior power of order n therefore has norm exactly the product of the two exterior volumes. At infinity, AM–GM on singular values gives
$$
       \|(\otimes g_j)W\|_F\ge \sqrt n\prod_j|\det g_j|^{1/(2q)} .
$$
At a finite place the largest minor norm is at most the $n$th power of the largest entry norm. Hence the finite gain $c_v$ of [R10 (29a)](ROUND10_REPORT.md#L1222-L1244) is at most zero for W. Both bounds are attained by the identity. In particular, for integral W lifted modulo $\pi^t$ after scaling by $\pi^a$, take bases adapted to all the indicated slice spaces. Multiply the distinguished coordinates by $\pi^t$ on each leg. Every entry then has valuation at least $t-a$, paying $t\sum s_i/(2q)$ from determinants. Identity gives at least $-a$ instead. Thus $t(1-\nu)_+-a\le0$ separately, exactly the finite side of (30) with zero archimedean slack. In particular **every reduction of W has full slice rank $2q$**, including over the algebraic closure of the residue field. A slice description there can be lifted by lifting adapted bases and the coefficients in them. No sign of a marked contraction was used.

For $\Gamma$ the infinite optimum is $\log\sqrt{32}$. At $(1+i)$ the adjugates give minimum valuation six and total normalized determinant valuation four. The gain two contributes $\log2$ after division by $[\mathbb Q(i):\mathbb Q]=2$. At all other places use the identity. Optimality follows by composing arbitrary competitors with the change to W and its inverse. For the pullback on integral two-channel bases by $H_h^t$ on the coefficient tensors, the infinite optimum increases by $2\log(2h)$. At each finite place compose with the inverse channel map to add $2v(2h)$ to the optimal gain. These additions cancel globally. In particular taking a quotient with no determinant charge can change the comparison.

### 1.22 Pullback through the actual prime labels, including the square column

**PROVED-FULL [theorem | unchecked | class].** Work over $\mathbb Q$ for this explicit version. At site j take one column for each good prime on the window support and one correction column. With $l_j=T+3jW$ and the bump and transform of [R10 (E)](ROUND10_REPORT.md#L130-L167), the integral matrix and the complex evaluation vector are
$$
 \begin{array}{c|c|c}
    & M_j & t_j\\ \hline
 p & (2B(\mathrm{Fr}_p),2R(\mathrm{Fr}_p))^t &
      (\log p)p^{-1/2-iy}w((\log p-l_j)/W)/W\\
 * & (\nu_B,\nu_R)^t & e^{-il_jy}H(Wy).
 \end{array}                                                               \tag{59}
$$
The input is $-M_jt_j/2$, with the same map on the two axes. Indeed the two Frobenius–Schur pairs are $(15,9)$ and $(1,-1)$, from the ordinary real and faithful quaternionic rows, or by counting squares in the group. This includes the full square main term in **every** slot. The exact analytic limit uses the fixed-field explicit formula under top-field ERH. On the positive log ray the dual ray has empty support, higher and bad powers are exponentially small, squares give $\nu e^{-il_jy}H(Wy)/2$ up to $O_{A,D}(T^{-D})$ by partial summation with fixed-field Chebotarev, and the digamma kernel decays exponentially away from zero. Thus the response is the sum of signed orders times $e^{il_j(\gamma-y)}H(W(\gamma-y))$ up to that error on each fixed compact. The omitted ordinates near a fixed mark cost $O_D(W^{-D})$ by discreteness and the absolute Brauer count. This explains both the sign and the common phase used in (57). At $y=0$ omitting the correction would shift the ordinary pair by $(15/2,9/2)$.

In the ordinary case, the [two four-site squares](../../wave-20/carbon_w20_ultrab_seat6_fourterm_n7_deg37_artin_polyval.md#L70-L75) first give a **marked** reading $7R$. Explicitly, convolve the two weight vectors $(7,5,-7,-5),(5,7,-7,-5)$ against their inverses on each support, sum with factors $3/8,4/8$ and average over conjugation. On the five classes the resulting coefficients per element are $(259,7,7,-21,-21)$. The scalar identity is $3Q_2+4Q_3=420r$ since the group has size 60. For the marked version of (59) use $\mathrm{diag}(1,7)M_j$, so its square column is $(15,63)^t$. Divide each one-R monomial by 7 and each three-R monomial by $7^3$ **before** summation, as well as the common $2^4$ denominator. This is a coordinate change with determinant seven, not a gain of seven on the sign. No choice of a noncentral Frobenius representative is used.

Here are exact integral prices. Every class occurs in each window for all sufficiently large T by fixed-field Chebotarev on a fixed inner subinterval where w is positive. The ordinary image of $M_j$ is $H_4\mathbb Z^2$, the binary one $H_8\mathbb Z^2$. These have indices 8 and 16 respectively, distinct from the order index four. For example the ordinary columns are $(118,74),P=(-2,2),F=(-2,-6),S=(15,9)$. They all satisfy $b+r\equiv0\bmod8$, and
$$
              (4,4)=-P-F,\qquad (1,-1)=S-3(4,4)+P .
$$
Upstairs use $(238,146),P, F=(-2,-14), S=(1,-1)$ with $(8,8)=P-F+8S$. Thus there are actual integral sections using at most three columns per basis vector, coefficient house at most eight, with the marked sections given by the same combinations. The kernel is taken out only by the quotient onto the **image**, with no saturation to $\mathbb Z^2$ for free.

On the $02|13$ channel cut, pulling (56) back by $H_h$ on the inputs gives
$$
 (H_h\otimes H_h)^t\,T\,(H_h\otimes H_h)=2 D_h C D_h,\qquad
             D_h=\mathrm{diag}(h^2,h,h,1),                                  \tag{60}
$$
where $C$ is a sign Hadamard matrix. Indeed expanding with $h=1$ gives a sum of four signs of product $-1$, hence entries $\pm2$ and orthogonality by (56). The Smith factors are
$$
                  2,\quad4h^2,\quad4h^2,\quad8h^4.
$$
Before the outer factor two the entry gcd is one. The two-minor gcd is $2h^2$ since at least one minor using the last coordinate and one middle coordinate on both sides is nonzero. Otherwise two middle rows normalized on the last column would each agree with the normalized last row in three places, contradicting orthogonality. The three-minors of C all have modulus four and $|\det C|=16$, proving the remaining entries. Q has Smith factors $1,1$ on its image by its two disjoint parity blocks of rank one. Hence the nonzero list for the whole cut is the channel list repeated twice. This holds on the raw labels as well by the integral sections. The uncorrected change of mark $\mathrm{diag}(1,7)H_4$ in (60) would give $(14,448,21952,702464)$ on the channels by the same minors or direct enumeration. Undoing the mark is essential. The squared channel norm in (60) is $4(h^2+1)^4$. In particular $\Gamma$ on the integral columns of (59) has content two before the common $1/16$ evaluation scalar. Q alone on the four selected labels has content one, as each unmarked row is primitive. A factor of two cannot be saved there by ignoring the Walsh extraction cost.

For clarity, put $S_j=M_j M_j^t$ in the unmarked formula. The squared norm of the original coefficient tensor, before the common scalar, is **exactly**
$$
          8\,\langle T,(\otimes S_j)T\rangle .
$$
The real quotient metric on a channel vector y has squared norm $y^t S_j^{-1}y$ by the minimum-norm lift $M_j^t S_j^{-1}y$. For $N_j$ primes on the support, $S_j\preceq O(N_j+1)I$. The lower bound $e^{T-o(T)}I$ follows already by counting two independent classes on an inner interval, since $W=o(T)$. As $N_j\le e^{T+o(T)}$, the uncontracted log norm on all labels is $2T+o(T)$. There is no bounded-height assertion about this uncompressed array. The evaluation itself has $\|t_j\|^2\ll1+T/W$ by the prime number theorem, including the correction. All of these costs belong to the map (59). None is a consequence of the sign to be proved.

The cut equality (58) is therefore available with an explicit signed readout and an authenticated pullback. It holds for the negative, zero and positive examples alike. Reversing the **functional** multiplies the whole form by $-1$ and preserves every unmarked norm, local gain and slice test in R10 (30), even on the original labels. This statement about the functional does not require a sign flip to preserve the admissible divisor lattice. If all legs are evaluated on rational marks, any nonzero rational scalar also has projective height zero by the product formula. A proof using these heights still needs arithmetic control of the **marked** value, for example the inequality in (55).

**The factor two on the diagonal is optimal for integral balanced channels.** More precisely, let A be any nonzero integer tensor on the four *unrestricted* two-dimensional channel spaces, with even one of its singleton marginals a scalar matrix. If its equal-input polynomial is $c\,rb^3$, then c is even. Its squared norm is twice the integral squared norm of one singleton section. Modulo two the squared norm equals the sum of its entries, which is c by evaluating at $(b,r)=(1,1)$. The same proof works for equality on all of the order lattice, since this would be a polynomial identity by full rank. The first tensor in (57) attains two and has *all* singleton marginals scalar and a flat full-rank channel cut. Dropping the balance condition, $e_{1000}$ attains one. The argument concerns integer tensors in the original channel coordinates. The Smith calculation (60) says more on the true image lattices. There $\Gamma_{+\delta}/2$ is already primitive integral, including on the actual corrected prime columns before the common evaluation scalar. Thus precisely the apparent parity charge can be recovered there. A further factor of two cannot be taken uniformly. This is independent of the order signs. Also, the sharp denominator four on **independent** inputs remains sharp as a Walsh inversion over these lattices. Their rational spans are full, so equality on them forces the same four coefficients. This sharpness concerns scalar extraction from those four readings, not the content of a tensor after pulling it back.

### 1.23 A common integral evaluation and its exact image on the connected conic

**PROVED-FULL [theorem | unchecked | class].** The third target needs a map defined before looking at the signs. On an integral order functional use the fixed coordinates $(a,b)=(-r,b)$, for **all** marks including positive r. On the left side $02$ of the very same cut take the map
$$
 \mathcal P((a,b),(c,d))=(ac,ad,b(c+d),-(a+b)(c+d)).                         \tag{61}
$$
The first three coordinates give an integral surjection of the ordered tensor product onto $\mathbb Z^3$, with kernel generated by $e_b\otimes(e_c-e_d)$. The fourth is minus their sum. This is a map of marked lattices. Precisely, a map of character lattices carrying B and R to the new marks acts contravariantly on integral order functionals by restriction. Evaluation, tensor product and (61) commute with this restriction. The diagonal map is the divided square followed by the same projection, so this naturality includes base change of coefficients. For inflation of the ordinary characters upstairs, restricting the full tests to divisors with zero spin entries gives precisely the ordinary readings by (55). One must specify the marks. Inflation alone does not carry a regular representation to the regular representation of a larger group.

On the symmetric invariant sublattice the first three coordinates send the two pure squares and the **sum** of the mixed words, ordered as $aa,ab+ba,bb$, to $(1,0,0),(0,1,1),(0,0,1)$. This is unimodular, with no implicit division by two. On $\Lambda_k=\{(a,b):b-a\equiv0\bmod k\}$ the corresponding three columns are $(1,1,2),(0,k,3k),(0,0,k^2)$ in the basis $(1,1),(0,k)$ before taking the divided square. The Smith factors are $1,k,k^2$, in particular for $k=4,8,16$ of §§1.20–22. The saturated computation does not erase the index $k^3$.

For equal marks the output begins
$$
 X=a^2,\quad Y=ab,\quad Z=b(a+b),\qquad XZ-XY-Y^2=0,
 \qquad rb^3=-Y(Z-Y),\qquad r^3b=-XY .                                      \tag{62}
$$
Thus (57) evaluates two integral quadratic forms on precisely the connected conic of [Wall 1](../../wave-21/progress_validation_wall1.md#L183-L230). The two simple-base failures give $(4,4,8,-16)$ and $(1,5,30,-36)$, the first of content four. The primitive points are nondegenerate four-term units on primes in $\{2,3,5\}$. The safe $(b,r)=(5,3)$ gives $(9,-15,10,-4)$, outside the positive branch. D19 downstairs gives $X=Y=0$, an excluded degeneration. No sign was changed to select these outcomes.

There is a converse with exact costs. On the seven ordinary Hecke inequalities the integral image on $a>0$ consists exactly of
$$
               b\ge a,\qquad a\equiv b\bmod4,\qquad(a,b)\ne(1,1).
                                                                            \tag{63}
$$
Indeed set $u=(b-a)/4,\ v=(a+b)/2$, so $v>2u$. The complete possibilities for the last coefficient w and the base lower bound are
$$
 \begin{split}
 w&\equiv u-v\bmod2,\qquad 0\le w\le (u+v)/3,\\
 p&=v-w,\qquad z=(u-v-w)/2,\qquad m\ge(v-u+w)/2 .
 \end{split}                                                               \tag{64}
$$
Here the upper bound on w is exactly $p+z\ge0$. The last two Hecke readings can be split as $\lfloor u/2\rfloor,\lceil u/2\rceil$, determining x and y and satisfying all the rows. Conversely their sum must be u and the equations force (64). Parity permits $w=0$ or $1$ except for $u=0,v=1$, proving (63). The minimum m is $\lceil(v-u)/2\rceil=\lceil(3a+b)/8\rceil$. In particular the small-$m$ failures have exactly the scale found in §1.20.

Even imposing **pointwise class nonnegativity** the image (63) is unchanged if m is free. Its minimum becomes
$$
              \min_{w\ {\rm in}\ (64)}
                 \max\{v-2w,(v-u+3w)/2\}.                                  \tag{65}
$$
The two constraints come from the involutions and order-three elements. At the two order-five classes the smaller value for the displayed split is at least $m+p/2-z-\sqrt5/2>0$, since $-z\ge1$ and $m\ge-z$. This proves sufficiency, including every virtual-square test by averaging the pointwise product with $|\xi|^2$. The seven inequalities also give genuine restrictions to the proper subgroups, by the monomial maximal subgroup checks of [R13](../../wave-20/astra63_w20_r13_deg37_a5_and_scale_deriv_artin.md#L29-L36). At $(2,2)$ and $(1,5)$ the new minima are 2 and 3, respectively. For $(5,9)$ the two choices of w give 7 and 6. Free m is essential.

Consequently **every** coprime positive pair $a\le b$ occurs after multiplying both coordinates by $4/\gcd(4,b-a)$, except that $(1,1)$ needs multiplier two. One can always take four. After dividing out the squared multiplier this produces every primitive positive conic point with $X\le Y$. Indeed if $X=d a,Y=d b$ in lowest ratio then $aZ=db(a+b)$ forces $a\mid d$, and primitivity gives $d=a$. The upper multiplier four is necessary already at $(1,2)$. This is surjectivity on formal admissible labels, with no assertion about realizing an arbitrary label by zeros.

The [literal Row 18](../../../statements_only/statements_only/EffectiveSubspace.lean#L33-L68) price remains intact. For the primitive pair put $M=\max(X,Y,Z)$ and use $X,Y,Z,X+Y+Z$, any three unimodular. At infinity take the coordinates, at primes of $ab(a+b)$ omit a unit. The product is $1/(M^3(a+b)^2)\le M^{-4}$, and all integral normals are
$(bt,-at-(a+b)s,as)$ for integers $s,t$ by reduction modulo a and b. The minimum nonzero house is $\max(a,b)$, attained at $(t,s)=(1,0)$, with the lower bound following from the outer coefficients or, when one vanishes, the middle one. The strict entrance condition still requires
$$
 \log M>\mathrm{singleBound}(3,4,1,0)\,(1+\log\operatorname{rad}(ab(a+b))).
$$
In particular none of the small witnesses is a counterexample. The conic lift contains arbitrary coprime pairs from [Row 02](../../../statements_only/statements_only/AbcInequalityRationals.lean#L13-L43) up to order. It does not supply that row's exponent $1+1/(n+1)$ or its specified tower-three multiplier.

### 1.24 Two crossing products suffice for primitive four-term scale, and one cannot

**PROVED-FULL [theorem | unchecked | class].** The same pair of orientation coordinates has a second use when the two inputs of (61) are independent. Take a primitive nonzero integer quadruple with $\sum x_i=0$ and no vanishing proper subsum. This is the rational [four-term unit test W1](../../wave-20/fable52_bedrock_w20_dream_v2_atg_core_and_common_theory.md#L363-L375) with the last sign reversed. The primes T can vary. Each ordered pair of entries, after an explicitly recorded signed permutation, is a positive pair in increasing absolute value times its content. Taking four times the **raw** pair ensures (63), even for equal entries. Choose (64)–(65), then undo the signed permutation on its readings. This uses formal order functionals with $m=O(\max |x_i|)$, and the fixed common factor 16 on their tensor product. All maps after the readings are integral with the coefficients specified below. In particular no large alphabet of free copies is being assumed.

A **crossing product** for $ij|kl$ means a linear map on $(x_i,x_j)\otimes(x_k,x_l)$ with fixed integral coefficients. It is allowed to use only these four products. For instance (61) on $(-x_k-x_l,x_k),(x_i,x_j)$, with the first basis change unimodular, gives
$$
                       (x_i+x_j)(x_i,x_j,x_k,x_l).                            \tag{66}
$$
For primitive input pairs separately, write $g_{ij}=\gcd(x_i,x_j)$, $g_{kl}=\gcd(x_k,x_l)$. These two contents are coprime and the absolute content of (66) is then $D_{ij}=|x_i+x_j|/(g_{ij}g_{kl})$. The formula is unchanged up to the ordering of the coordinates.

Suppose a **single** such product gives a nonzero vector proportional to x on every primitive admissible tuple. On $\sum x_i=0$ the scalar must be a homogeneous linear polynomial. Indeed the cross-multiplied identities hold on a Zariski dense set by homogeneity, and in $\mathbb Q[x_1,x_2,x_3]$ the three coordinates are relatively prime, so the common denominator is constant. The linear polynomial vanishes on $x_i=x_j=0$ and on $x_k=x_l=0$ by the crossing condition. It is therefore a multiple of $x_i+x_j$. In particular **no such universal formula can keep the scalar supported on T up to fixed primes**. Even allowing an adaptive choice among the three formulas (66) does not suffice in general. At $(2,5,9,-16)$ the three $D$'s are $7,11,7$ with $T=\{2,3,5\}$. To avoid any fixed auxiliary set choose three distinct large primes outside it, and prescribe at each a vector congruent, in the appropriate order, to $(1,-1,1,-1)$ on the chosen partition. Use CRT on the first three coordinates and the exact sum for the fourth. Avoid the finitely many zero coordinate and subsum hyperplanes by varying the lifts. Dividing by the common gcd retains a prime outside T in each pair sum, since the three prescribed primes divide no entry. This obstruction concerns fixed linear readouts that work identically for each partition in use.

With **two** crossing products we obtain
$$
                \boxed{\quad\sum_{j\ne i} x_i x_j(e_j-e_i)=x_i x.\quad}       \tag{67}
$$
One partition separates i from two of the other indices and a different one separates it from the third. Use each displayed product once. The resulting identity is equivariant under permutations with the marked index i transported. It is a primitive integral formula with coefficients $0,\pm1$. With the factor 16 for the two formal readings restored, its exact content is $16|x_i|$. No division by an unmarked prime is needed. With **all three** untailored products (66) their sum after restoring the order gives $2x_i x$, providing a second realization. Identity (67) keeps the same three-dimensional circuit and avoids the extra two.

There is also an optimality statement for fixed quadratic maps of *any* number of these products which recover the direction and introduce no new primes outside any one fixed auxiliary set, for **all** primitive inputs. The linear scalar above must be a nonzero integer multiple of an individual coordinate. Its integer coefficients follow by inspecting $x_1$ times the scalar after eliminating $x_4$. Unless the scalar is proportional to some coordinate, at every sufficiently large prime its plane in $\sum x_i=0$ has a point with all four coordinates units. Each coordinate removes at most a line of that plane. Lift as in the CRT proof to contradict the support requirement. Thus choosing a smallest coordinate in (67) gives the best possible absolute content among menus of individually valid such polynomial formulas on the raw pairs. This need not hold for arbitrary piecewise maps or if restricted in advance to a fixed T.

**Scale for three primes [implication | unchecked | class].** Using [Yu, p-adic logarithmic forms and group varieties II, p. 337](https://matwbn.icm.edu.pl/ksiazki/aa/aa89/aa8944.pdf#page=1) for rational bases associated with a fixed set $T$ of at most three primes, we obtain the following bound for the smallest entry.
$$
           \log\min_i |x_i|\ll_T \log\log(3H),\qquad H=\max_i|x_i|.            \tag{68}
$$
The precise outside input used here is $v_p(\prod_{q\in T-\{p\}}q^{e_q}-1)\ll_T\log(2+\max |e_q|)$ for a nonzero difference and integer exponents. For each $p\in T$ at least two entries are units at p by primitivity and the sum. If two entries are divisible by p, their smaller valuation is at most that of the sum of the other two, say $x_k+x_l$. The latter is bounded by $v_p((x_k/x_l)^2-1)$, with exponents $O(\log(3H))$. If $x_k=x_l$ use $v_p(2)$ directly, and $x_k=-x_l$ is excluded. Thus apart from at most one distinguished coordinate per prime, every valuation at p is $O_T(\log\log(3H))$. One coordinate survives all three exceptions. For smaller T the same proof works, including the empty case. This is a sublogarithmic **scalar** charge for (67), with no bound on the two separate tensor norms. The unmarked output for a large tuple may involve cancellation of large products.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** On $T=\{2,3,5\}$ through $H=10^6$ the replay gets 1,612 tuples up to permutation and common sign. Of these $34,\ 174,\ 792,\ 612$ have respectively $0,1,2,3$ partitions with a prime outside T in $D$. At $(1,1,2,-4)$ at least one partition succeeds even with $D=1$. In the excluded case $(1,-1,2,-2)$, (66) can vanish. The count uses the split into three positive terms against one, or two terms on each side with all copies of the smallest entry on the first side. In the latter case ordering the first pair with its smaller entry strictly below both opposite entries forces its other entry to be the largest. Repeated smallest entries on opposite sides would be a vanishing subsum. Requiring gcd one and looking up pair sums is exhaustive. At $T=\{2,3\}$ the same program reproduces 62 through $10^9$.

These results couple the oriented evaluated lattice to scale, with an exact support price. They do not promote arbitrary formal Hecke packets to simultaneous arithmetic zeros. Nor does (68) give an effective bound on the **largest** entry at $T=\{2,3,5\}$. In particular this is a Row 18 unit test. The [separate Row 21](../../../statements_only/statements_only/FourTermEquation.lean#L21-L36) asks for heights of inputs to powers with specified coefficients. No change of its floor or inference about its constants is involved.

### 1.25 Uniform resolution on the actual Brox sites

**PROVED-FULL [theorem | unchecked | universal].** Here is a quantitative property of the [IR74b sites](../../wave-20/astra63_w20_cycle3_and_brox_sweep_pilot.md#L19-L36). It will allow a conductor-dependent matrix size, including the substantial diagonal allowance in that test. Put
$$
 h=2\log2,\quad \alpha=\log_2(3/2),\quad
 s_j=h(j+\alpha\lfloor\sqrt j\rfloor),\quad
 \mathcal J_P=\{\lfloor P/2\rfloor,\ldots,P-1\},\quad n_P=|\mathcal J_P|,
 \qquad
 K_P(x)=\left|\frac1{n_P}\sum_{j\in\mathcal J_P}e^{is_jx}\right|^2 .          \tag{69}
$$
For real $L\to\infty$, $P\ge L$, take bins of length $1/L$ outside $(-1/L,1/L)$ with endpoints in $L^{-1}\mathbb Z$. Denote by E the sum over them of the supremum of
$K_P(x)\log(2+|x|)/(1+x^2)$. Then
$$
 \lim_{C\to\infty}\limsup_{L\to\infty} E(L,\lfloor CL\rfloor)=0,\qquad
 E(L,P)\ll_\epsilon L^{-c(\epsilon)}\qquad (P\ge L^{1+\epsilon}) .            \tag{70}
$$
Also the sum including the two omitted bins is $O(1)$ uniformly when $P\ge L$. Shifting the grid by a fraction of a bin is harmless if bins meeting $(-1/L,1/L)$ are excluded. The second assertion uses only the standard fixed-two-logarithm bound $|k\log3-r\log2|\gg (2+|k|+|r|)^{-A}$ for nonzero linear forms, by [Baker–Wüstholz in the form of Beukers, Theorem 5.2.3](https://webspace.science.uu.nl/~beuke106/diophantine/LinearForms.pdf#page=2) with fixed positive bases 3 and 2. The first needs just irrationality.

**Proof.** For frequencies $\lambda_j$ mutually separated by $\Delta>0$, the integral of $|\sum b_j e^{i\lambda_j x}|^2$ over an interval of length Y is $\ll(Y+\Delta^{-1})\sum|b_j|^2$. Majorize by a translated rescaled squared sinc whose Fourier support is strictly narrower than $\Delta$ and whose central lobe covers the interval. For the original sum and its derivative use $\Delta=h$ and the bounds $s_j=O(P)$. On intervals of length $1/P$ Sobolev gives a squared supremum bounded by a constant times P times the integral of the square plus $P^{-1}$ times the integral of the derivative square. Subdivide, or cover by a regular grid at scale $1/P$. Summing the suprema of $K_P$ over the coarser bins in any unit interval costs $O(1)$. This proves the uniform assertion and a tail $O(\log(2+T)/T)$ beyond $|x|>T$.

Write $M=\sqrt P$, $\theta=h x=2\pi k+y$ with $|y|\le\pi$, and let S be the unnormalized sum. For $|y|\ge D/M$ with $D\ge2$, telescope $(1-e^{i\theta})S$. There are two endpoints and
$$
              (e^{i\alpha\theta}-1)
             \sum_{r} e^{i\theta(r^2+\alpha(r-1))}
$$
up to an overall sign, with consecutive block boundaries $r^2$ inside the sum, $r\asymp M$. These new frequencies have separation $\gg M$. On a dyadic piece $Y\le|y|\le2Y$, $Y\ge D/M$, apply the integral and derivative estimates to the numerator on a fixed enlargement of length $O(Y)$. The squared integral costs $O(MY)$ and the derivative costs $O(P^2 MY)$, meaning the integral of its square. Cover the piece by the fine bins meeting it and use the lower bound $\gg Y$ on the denominator on the piece. The sum of coarse suprema for $K_P$ on this piece is then $O(1/(M Y))$. Taking suprema on the intersection of each bin with the piece suffices, even for bins crossing pieces. Summing gives $O(1/D)$ per harmonic.

Inside $|y|\le D/M$ about $k=0$, partial summation against $e^{iyj}$ gives $|S|\ll (1+M|y|)/|y|$ by the total variation of the other factor. Outside the two omitted bins this costs
$$
                        O\big((L/P)^2+(1+LD/M)/P\big).
$$
About $k\ne0$ let $d_k=\|\alpha k\|_{\mathbb R/\mathbb Z}$. Apart from two partial blocks of length $O(M)$ use
$$
                     \sum_{r\asymp M}
           e^{i(yr^2+\alpha(2\pi k+y)r)}\sum_{j=0}^{2r}e^{iyj}.
$$
The inner sums have maximum and total variation $O(M)$. If $|y|\le c d_k/M$ the derivative of the outer phase stays at distance $\gg d_k$ from $2\pi\mathbb Z$ for small absolute c. The monotone first derivative bound gives $O(1/d_k)$ on each partial sum of the outer exponentials. Otherwise the second derivative estimate gives $O(M\sqrt{|y|}+1/\sqrt{|y|})$. This latter estimate follows also by deleting the intervals where the derivative is within $\sqrt{|y|}$ of a multiple of $2\pi$, costing $O((1+M|y|)(1+1/\sqrt{|y|}))$ points, and using the first derivative bound between them. For the first derivative estimate sum first differences of exponentials divided by the exponential of the phase increment minus one. The reciprocal has variation $O(1/d_k)$ off that gap by monotonicity of the increment and the cotangent formula. This proves
$$
       K_P(x)\ll \frac1{M^2d_k^2}+\frac{D+1/d_k}{M},
              \qquad 0<|k|,\quad |y|\le D/M .                              \tag{71}
$$
There are $O(1+LD/M)$ bins here. For fixed T and D take $P=\lfloor CL\rfloor$, then the limsup costs $O_{T,D}(1/C)$ on these pieces. Let C grow, then D and T. For $P\ge L^{1+\epsilon}$ take $\epsilon\le1$ by decreasing it and $T=D=L^\eta$ with $(2A+4)\eta<\epsilon/2$. Apply the two-logarithm bound to $|k|\ll T$ in (71) and use the summable weights over k. The far pieces and the tail have a power saving too. This proves (70).

Two local facts will be useful. For $P=\lfloor CL\rfloor$ and $y$ bounded, $K_P(y/L)$ tends uniformly to $\operatorname{sinc}^2(hCy/4)$, with $\operatorname{sinc}(x)=\sin(x)/x$. More generally
$$
 K_P(y/P)=\operatorname{sinc}^2(hy/4)+O((1+|y|)/\sqrt P)
                                                                            \tag{72}
$$
for $|y|$ bounded by any fixed power of $\log P$. Use the Riemann sum over the last half and the $O(\sqrt P)$ site perturbation. At zero the value is exactly one. With the perturbation deleted, $x=\pi/\log 2$ gives one as well for every P, violating (70). Thus the estimate is specific to the actual long grid. A bounded number of sites such as $j=0,1$ alone cannot separate the alias $x=\pi/\log3$.

### 1.26 Linear-size IR74b rejection on the fully Eulerian comparison

**PROVED-FULL [implication | unchecked | class].** Use the [Brox comparison](../../wave-20/astra63_w20_cycle3_and_brox_sweep_pilot.md#L19-L36) in its audited role. At site ratios $r_i/r_j$ with $r_j=e^{s_j/2}$, retain the arithmetic entries using prime powers through $2r_P^2$, the dyadic log prices, and the diagonal allowance. For the virtual test, subtract the two **unshifted** kernels, charge the sum of the two diagonal budgets and use the same sites, choosing the single extra site afresh if required. More generally decompose any fixed $\chi$ of §1.1 into genuine parts and pay both budgets. On the principal subset $0\le j<P$ of the original sites $0,\ldots,P$ (with site P and any extra site retained in the full comparison), under location this gives a Hermitian matrix
$$
  A_P=\left(\sum_\gamma D_\psi(\gamma)\,w(\gamma)e^{i\gamma(s_i-s_j)}\right)_{ij}
               +E_P,\qquad
  w(\gamma)=\frac{3|1-2^{-3/2+i\gamma}|^2}{9/4+\gamma^2},\qquad
                       0\preceq E_P\preceq O_\chi(L)I .                    \tag{73}
$$
Here the display for the principal sites is all that is needed for the lower bound. In the cited comparison before adding $C_0 I$ the error norm is at most $C_0=128\,\dim+3\lceil\log_2\mathrm{cond}\rceil$, by the spacing of the sites and at most one extra site. All components used here have no trivial constituent and fixed degree with log conductor $O_\chi(L)$ after twisting. Thus (73) includes the insurance on the diagonal and permits the use of the same extra site in the separate error estimates. If the convention conjugates the entire matrix, conjugate all testing vectors too.

If $d<2\sqrt k$, for **every sufficiently large fixed C** at $P=\lfloor C\log X\rfloor$ there is $c>0$ such that on $\ge cX^2$ prescribed rows in each sufficiently large dyadic block,
$$
                         \#\{\lambda(A_P)<-c P\}\ge c\log X .                \tag{74}
$$
The same is true for $P=\lfloor C\log m\rfloor$ by using a common shorter principal block. Thus on the input (17) there is already rejection on a **polynomial** prime range, even with this diagonal cost. Qualitative rejection eventually in P at each fixed m would not by itself prove (74).

**Proof.** Work with the last half of the P principal sites. For the unit vector $u(t)=(e^{is_j t}/\sqrt{n_P})$ on them, the response divided by $n_P$ is
$$
 \frac{\langle A_P u(t),u(t)\rangle}{n_P}
        =\sum_\gamma D_\psi(\gamma)w(\gamma)K_P(\gamma-t)+O_\chi(L/P).         \tag{75}
$$
Use a fixed negative test of (8), writing $F(t)=f(t)|P_\psi(t)|^2$ with the f there nonnegative. In the present argument the letter P without subscript counts sites. By (3) the part of $\sum D_\psi F$ outside a sufficiently large fixed compact costs less in mean absolute value than half the negative margin times L. Partition by smooth nonnegative translates of a function $\phi$ compactly supported inside $(-1,1)$, with sum one at step one, in the coordinate $L t$. Retain the $O(L)$ centres $t_j=j/L$ up to a sufficiently large fixed height. Then the sum of the means of
$$
              Z_j=\sum_\gamma D_\psi(\gamma)\phi(L(\gamma-t_j))F(\gamma)
$$
is at most $-c_0 L$. The variables
$$
 M_j=\sum_{|\gamma-t_j|\le3/L}|D_\psi(\gamma)|
                  +\sup_{|t-t_j|\le 3/L} (|F(t)|+|F'(t)|/L)
$$
have bounded moments of every fixed order by (2)–(3). Thus for fixed $\delta>0$ small and some fixed H large, in mean at least $c_1 L$ patches have $Z_j\le-\delta$ and $M_j\le H$. Indeed the large-$M_j$ contribution can be made arbitrarily small compared to L by Hölder, and on the retained set $|Z_j|\le H^2$.

First restrict (75) to its nodes within $3/L$ of one such centre. In the coordinate $y=L(t-t_j)$ integrate this restricted sum against $\phi(y)F(t_j+y/L)/w(t_j+y/L)$. This nonnegative test is bounded and Lipschitz with uniform constants and support in $(-1,1)$. After multiplication by C the integral is
$$
                     (4\pi/h)Z_j+o_{C\to\infty}(1)+o_{L\to\infty;C}(1).
$$
Here take L large first. This follows uniformly from (72) and the approximate identity $C\operatorname{sinc}^2(hC y/4)$, whose tails outside $|y|>R/C$ have mass $O(1/R)$. Outside the union of such neighborhoods of the at most H nodes the absolute integral with the factor C is $O_H(1/R)+o_{L\to\infty;C}(1)$. Choose R large and fixed. The union has length at most $2HR/C$. Hence somewhere on the patch the restricted response is $\le-c_2$ with $c_2>0$ independent of large C. This localization avoids losing the margin against the diagonal in (73).

The mean supremum on the patch of the omitted absolute sum is $o_{C\to\infty}(1)$ after a limsup in L. Indeed bin the remaining ordinates relative to $t_j$ in intervals of length $1/L$ and use (2). Varying t within the patch covers a bounded number of bins per interval, all outside $(-1/L,1/L)$. Now apply (70), using $w(x)\ll1/(1+x^2)$ and bounded $t_j$. Thus for C sufficiently large we still have $\gg L$ patches in mean with a reading $\le-c_2/2$ in (75), absorbing $O_\chi(1/C)$ too. Select disjoint patches with centres spaced by at least $4/L$ by a residue class of j, on each row.

These steering vectors have uniformly bounded frame operator. In fact for separated t's in a compact interval, at gaps $\ge1/P$, apply Sobolev on disjoint intervals of length $1/P$ to $\sum v_j e^{is_jt}$. The separated-frequency integral bound in §1.25 on the enlarged compact and the derivative version give $\sum_t|\langle v,u(t)\rangle|^2\ll\|v\|^2$. On the principal matrix the expected trace of the negative part is therefore $\gg P L$. Also
$$
                     \mathbb E\operatorname{tr}|A|^2\ll_C P^2 L             \tag{76}
$$
on the last-half compression A. To see this, divide the square trace of the kernel part by $n_P^2$. The absolute double sum has summands
$|D_\psi(\gamma)D_\psi(\lambda)| w(\gamma)w(\lambda) K_P(\gamma-\lambda)$.
Bin both variables at scale $1/L$ and use (2) and Cauchy–Schwarz on the counts. For each first bin the sum of second-bin suprema of the kernel on each unit interval is bounded by §1.25. The logarithms from (2) are absorbed by the summable weights in both variables, giving $O(L)$ in total. The error matrix contributes $O(P L^2)$ before division. This proves (76). Removing a small fixed interval $[-cP,0]$ still leaves expected negative trace $\gg_C PL$, taking c small depending on C. Cauchy–Schwarz and (76) give expected count $\gg_C L$ below this interval. Its deterministic upper bound is P on the compression. Return to the full matrix by interlacing to prove (74).

A positive signed measure in (73) gives PSD with every nonnegative allowance. For a single mass $-1$ at zero the unshifted matrix on P sites has just the eigenvalue $-P w(0)$ off zero. Adding $D I$ changes its sign exactly at $D=P w(0)$. Thus paying the full allowance before claiming rejection matters even for the smallest example.

### 1.27 A conductor-size prescription for IR74b on genuine doublets

**PROVED-FULL [implication | unchecked | class] under location, the wave input of §1.9 and the audited IR74b error comparison.** For a scalar-at-infinity doublet put $l=\log m$. At
$$
           P=\left\lceil l^{5/4+\epsilon}\right\rceil,\quad\epsilon>0,
      \qquad i_{\rm IR}=\#\{\lambda(A_P)<-P/(\log l)^4\}                    \tag{77}
$$
the tightness criterion of (259) holds. Matching gives PSD on every row and every size. Without matching there is a common positive lower logarithmic mass on (185) above **every** fixed count in (77). It suffices even to use the last half of the prescribed sites, dropping the extra site, for this detection. The prime range is $\exp(O(P))$, longer than the polynomial range of (12). The benefit is a large negative threshold on the existing IR74b rule with its original diagonal. No clearing of the allowance by hand is involved.

**Proof.** Use the good rows from §1.8, with $J=J_0$ there. We may take $0<\epsilon\le1/4$ first. Work near a fixed bounded open I. Group ordinates with successive gaps at most $g=J^2/P$, using all orders on a fixed enlargement. Every component in this range has $O(J)$ copies and diameter $O(J^3/P)=o(1/l)$. Indeed otherwise a string of $C J$ nodes would already violate (25) within one interval of length $J/L$. On a component of nonnegative total order all pole copies can be assigned within its diameter, an admissible distance in (29) with exponent margin $\epsilon/2$.

For each fixed q, a common positive lower mass of rows has q negative components meeting I at mutual distances $>6/l$. Here are details for the separation assertion. If not, record the indicator of rows on which a maximal such list has size $<q$. Cover its centers by intervals of radius $10/l$. On the indicator event these cover all unassigned poles in I after assigning the nonnegative components as above. Among q rational subintervals with pairwise disjoint closures inside I at least one then misses all unassigned poles for large m. Apply the proof of §1.9 on that subinterval, taking the minimum of q capped readings. The limiting support has at most $q-1$ points on the event, so is empty there. The same common lower mass in §1.9 applies to its complement. This argument uses the shrinking diameters of the covering intervals, without summing the multiplicities on them.

For each chosen negative component take the interval from its first to its last node enlarged by $g/3$ at both ends. Integrate (75) on this interval. A member node contributes kernel integral
$$
                         \frac{4\pi/h+O(J^{-2})}{P}.
$$
Indeed use (72) on the interval of scaled length $O(J^3)$ and the squared sinc tail beyond distance $J^2/3$ on both sides. The weight $w(\gamma)$ varies there by $O(J^3/P)$ and stays bounded below. For other nodes within $2/l$ of the component the integrated leakage is $O(1/(P J^2))$ each by the central bound
$K_P(x)\ll(P|x|)^{-2}+1/P$ in §1.25 and distance at least $2g/3$. There are $O(J)$ such nodes. At any t of the interval the entire absolute contribution from $|\gamma-t|\ge1/l$ is $O(J l^{-c}+1/l)$ for some $c>0$. Use (70) and (25) up to height $L^2$ and the deterministic unit count against w beyond, with $K_P\le1$. Taking $L$ or l as the bin parameter is harmless, using $l=L+O(1)$. The allowance costs $O(l/P)$ pointwise. All errors are $o(1/P)$ **after integration**, so the negative integer deficit gives an integrated response $\le-c_1/P$. Some $t_i$ on that interval has response at most $-c_2/J^3$.

For two such centres the regions $|\gamma-t_i|<1/l$ are disjoint. By Cauchy–Schwarz in the absolute measure $|D_\psi|w$, the mixed entry between the normalized vectors, after division by $n_P$, is $O(J l^{-c'}+l/P)$ for some $c'>0$. Use the preceding tail at one centre or the other and $O(J)$ for the total kernel bound there. This is $o(J^{-3})$. Thus for fixed q the Hermitian form of these q vectors is negative definite with margin $\gg n_P/J^3$. Their coefficient Gram matrix has norm at most q, so min–max gives q eigenvalues below the threshold in (77). The same proof works for any larger fixed exponent, since the sums in (70) are uniform for $P\ge l^{1+\epsilon'}$ and all radii and costs above only improve. This proves the assertion. Alternatively one can use $P=\lceil l^{5/4}\exp(C\log l/\log\log l)\rceil$ with C sufficiently large by the stronger version of (29).

**Controls.** A component containing orders $-2,1$ has a deficit and must pay for at least one copy. With $-1,1$ the zero assignment is feasible at the diameter and the deficit disappears. A single continuous negative mass of size $o(J^{-4})$ would not give the integrated margin above. Section 1.28 distinguishes (77) from fixing a constant multiple of l in a model with exact integer masses.

### 1.28 Separation of three resolutions on exact integer divisors

**PROVED-FULL [counterexample | unchecked | class].** This tests hypotheses, not an arithmetic realization. Put $l=\log m$, $M=\lfloor4l\rfloor$, $h_0=4\pi/M$. On the line put net order $-1$ at every $t_j=a+jh_0$ and $+2$ at $t_j+\delta$, $0<\delta\le1/(10l)$. These are the **exact** orders of
$$
          i\,\frac{\sinh^2(M(s-1/2-i(a+\delta))/4)}
                        {\sinh(M(s-1/2-ia)/4)} .
$$
It has order one and obeys conjugate reflection about the critical line with sign plus, since the individual conjugate-reflected sinh has sign minus. Unit counts are $O(l)$, microscopic occupancy is bounded and there are no multiple poles. The real logarithmic derivative is the Poisson sum by the argument of (18).

* For the one-sided detector, $2\Pi_\epsilon(x-\delta)-\Pi_\epsilon(x)\ge0$ for every x exactly when $\delta\le\epsilon/\sqrt2$. The numerator after removing positive factors is $(x+\delta)^2+\epsilon^2-2\delta^2$. This sharp assertion is for one pair. Summing proves a sufficient condition for **zero** reading on the entire lattice, even with further nonnegative smoothing. In any fixed interval of positive length the minimum in (250) is $\asymp l^2\delta$, since the nearest positive copy is at distance $\delta$ and all such assignments are feasible. In (240) the same lower bound holds on a fixed inner interval if $l\delta=o(1)$, and $\delta=l^{-2}$ gives bounded price in (250) only. In (240) this choice gives total price $\asymp\log l$ since the movement charge $1/l$ applies across all but bounded end pieces of the growing interval and always bounds the cost from above. For (240) one can instead use $\delta=l^{-2}/\log l$, assigning every copy at total cost $O(1)$.
* For (12) on these orders take $B>8$. Write $z=e^{i(t-a)/2}$. The polynomials
$$
                 P(z)=Q(z)(1-e^{-iM\delta/2}z^M),\qquad\deg Q<M
$$
  are in the original space and kill every positive location. Choose Q by the discrete Fourier transform so its values on the Mth roots are supported on the nodes with $|t_j-a|\le1$ in the central period. This is a space of dimension $\gg M$. The squared coefficient norm doubles. The unnormalized squared values sum to M times the coefficient norm squared of Q, and $W_n\ge1/2$ there. Thus the Rayleigh quotients on this space are at most $-cM^3\delta^2$. At either tight-price choice just given these eigenvalues are already well below (263). When $\delta=0$ the net measure is positive and the factor vanishes on both sets.
* For the exact spectral sum in (73) with a positive diagonal allowance $c_0 l I$, $c_0>0$, the matrix is PSD whenever
$$
                         C(P+l)P^2\delta^2\le c_0 l                         \tag{78}
$$
  for a sufficiently large absolute C. This includes a single additional site anywhere in the permitted range. For a coefficient vector v put $f(t)=\sqrt{w(t)}\sum v_j e^{-is_jt}$. Then $2|f(t+\delta)|^2-|f(t)|^2\ge-2|f(t+\delta)-f(t)|^2$. The sum of the squared differences over $t=t_j$ is $\ll\delta^2 (P+l)P^2\|v\|^2$. To see this, integrate the derivatives over the shifts and apply Cauchy. At each shift sample $f'$ by Sobolev on disjoint intervals of length a small constant times $1/(P+l)$. The global squared integrals of $f',f''$ are $O(P^2\|v\|^2),O(P^4\|v\|^2)$ by the unit-interval bound in §1.25, since $\sqrt w$ and its first two derivatives are $O(1/(1+|t|))$. Treat the one extra site separately by the triangle inequality. This proves (78).

For example $\delta=1/(l\log l)$, for all sufficiently large l, gives diverging price even on a fixed interval, zero negative part at $\epsilon=2\delta$, PSD with the allowance for **every fixed** $P/l$ range, and linear negative index at (263). Even without the allowance the bottom eigenvalue on these Brox sites divided by l is bounded below by $-o(1)$ in that range. The comparison uses only the indicated spectral sum. No arithmetic approximation errors have been posited for the artificial spectrum, and it has no prescribed Artin archimedean factor or prime coefficients.

### 1.29 What even a full initial Euler segment cannot certify on its own

**PROVED-FULL [counterexample | unchecked | class].** Here there is an actual moving Euler factor and the original completed functional equations. Take any genuine doublet as in §1.1, assuming location, and fix A. On each block $m\sim X$ take **one** new prime $q\in(X^u,2X^u)$ for $u>A+1$ sufficiently large and fixed. On every row multiply the original L-function by
$$
                     \left(\frac{1+\psi(q)q^{1/2-s}}
                                      {1-\psi(q)q^{1/2-s}}\right)^2.        \tag{79}
$$
All imprimitive deletions use the usual zero convention. The reflected contragredient replaces the argument of the fraction by its reciprocal, changing the sign before squaring. Hence all root numbers and the conductor and gamma products are unchanged, along with the normalization on the far right. All Euler data through $m^A$ are exactly unchanged. The new divisor is on the line, with double poles at $t_j=(\arg\psi(q)+2\pi j)/\log q$ and double zeros half a step later. It adds $O_u(1)$ absolute orders per microscopic cell. Every signed explicit-formula test with Fourier support strictly inside $(-\log q,\log q)$ is unchanged by Poisson summation on these two translates. At the first new frequency the added trace is $4\psi(q)\sqrt q$ and at odd v the additional power trace is $4\psi(q)^v q^{v/2}$, zero for even v. This is also the logarithmic expansion of (79).

Nevertheless for $B=C u$ with C large fixed (round up if necessary) the matrix (12) for these modified rows has $\gg u\log m$ eigenvalues below $-c B\log m$ on **every** row of each sufficiently large block. To prove this first use just the comb. Take its pole sites $|t_j-a|\le1/2$, $D=\lfloor n/2\rfloor$, and use the polynomials with values
$$
                  p_j(t)=\sqrt D\left(\frac1D\sum_{v=0}^{D-1}
                                      e^{iv(t-t_j)/2}\right)^2.
$$
These have degree $<n$ in (12). Their modulus is at most $C_1\sqrt D/(1+D\,\mathrm{dist}_{4\pi}(t,t_j))^2$ by the geometric sum. On the selected poles the evaluation matrix divided by $\sqrt D$ is the identity plus a matrix of norm $O(C^{-2})$. On all zero sites with $|t-a|\le3$ the same scaled matrix has norm $O(C^{-2})$. Indeed the absolute row and column sums of the errors are bounded by the convergent inverse-square sums, with nearest off-site distance at least $\pi/\log q$ and $D/\log q\gg C$. On the selected poles $W_n\ge1/2$, and elsewhere unselected poles can be discarded for an upper bound. The tail beyond three costs $O(n^3 e^{-c_1 n})$ per unit input norm squared by the absolute unit count and Cauchy. The coefficient norm of $\sum b_j p_j$ is at most $O(\|b\|_2)$. For example, use the bounded sum over j of $(1+D\,\mathrm{dist}_{4\pi}(t,t_j))^{-2}$ at every t, Cauchy with these weights and integration on one period. This proves the claimed negative bound on a subspace of dimension $\gg\log q$ before restoring the original matrix.

The latter has trace norm $O_\chi(n\log m)$ by summing the rank-one terms in (12) absolutely on unit intervals. Intersect the constructed space with the orthogonal complement of the original eigenvectors of eigenvalue $>c_2 n$ for a small fixed $c_2$. At most $O_\chi(\log m)$ dimensions are lost, so taking u large proves the assertion. Coincident orders need no exception by linearity. This example is triangular, with a base depending on X. The inverse local factor at q is no longer a polynomial and the unitary trace bound fails there. For the unmodified input a split good prime has trace bounded by two even after twisting, which excludes (79). In contrast §1.5 passes the full local tests for a **fixed** input but has $k=2$. Neither example is a counterexample for a genuine irreducible in the archive.

### 1.30 A signed transport criterion without a location hypothesis

**PROVED-FULL [implication | unchecked | class].** In §§1.30–32 no ERH, Selberg zero statistics, zero spacing or sign of any nontrivial Artin order is assumed. The conditional inputs from R10 are specified here to separate the new analytic comparison from the inherited matching theorem.

Use the genuine scalar-at-infinity doublet, a fixed choice (185), $l=\log m$ and [the long logarithmic measures (221)](ROUND10_REPORT.md#L4350). Let $D_\psi$ here denote the divisor of the completed twist in $0<\Re s<1$, with positive signs for zeros. For a finitely supported **integral** signed measure $\alpha=\sum_z\alpha_z\delta_z$ in that strip with $\sum_z\alpha_z=0$, set
$$
 \begin{split}
 E_\pm(v)&=-\frac1v\sum_z\alpha_z e^{\pm(z-1/2)v}\qquad (v>0),\\
 \mathcal N_{p,l}(E)&=
    l^{1-1/p}\sup_{j\ge0,\ j\ {\rm integer}}
     \left\| E(v)e^{-(v-2l)_+/2}\right\|_{L^p([jl,(j+1)l])}.
 \end{split}                                                                \tag{80}
$$
The value at zero is by continuity. Fix $2<p\le\infty$ and put
$$
 T_l=\frac{\log l}{2\pi},\qquad \lambda_0=\frac{\pi}{1+2/16},\qquad
 w_l(t)=\exp\{-2\pi\min(|t|,T_l)-\lambda_0(|t|-T_l)_+\}.
$$
The new price is the infimum over these $\alpha$ of
$$
 \boxed{\quad
 \sum_z \big(-(D_\psi+\alpha)(z)\big)_+w_l(\Im z)
                +\mathcal N_{p,l}(E_+)+\mathcal N_{p,l}(E_-).
 \quad}                                                                     \tag{81}
$$
For a conventional assignment take $\alpha=\sum(\delta_\rho-\delta_\zeta)$ over assigned pole and zero copies. More generally **no assignment** is necessary. The modified divisor can contain newly placed zeros, or even new poles if charged. One may restrict the finite moves to any chosen height cap, including (222). The sum over the full remaining divisor is essential.

If matched the price is zero. Under nonmatching the uniform lower mass of (221) holds with (81) in place of the absolute count, independently of the fixed required threshold H. In particular tightness on one sequence suffices. This is a strictly weaker upper test than [R10 (240)](ROUND10_REPORT.md#L4634) on formal signed spectra obeying the original unit bound. For the implication from bounded (240), a pair with $\delta=\zeta-\rho$ has
$$
 |E_\pm(v)|e^{-(v-2l)_+/2}\le
       |\delta|\,m^{|2\Re\zeta-1|}e^{2l|\delta|}.
$$
Indeed integrate the exponential along the connecting segment, use $|\Re z-1/2|\le1/2$ past $2l$, and pay for the change of real part up to that point. Thus (240) at most H gives each norm $\le H e^{2H}$. Through $T_l$ the remaining pole price agrees with the original one. Above $T_l$ even all original pole copies cost $O(1)$ by summing the unit bound against $l^{-1}\exp(-\lambda_0(|t|-T_l))$. The fixed-width difference of the two caps costs $O_C(1)$ by the same calculation. An assignment only removes signed copies and creates no new negative orders. Section 1.32 gives a strict separation.

**Dependencies.** For the inference to matching we use these unaudited R10 inputs, with the same normalizations as there.

1. The Bessel waves R10 (82)–(85), the large sieve R10 (147)–(148) with the fixed coefficient bound R10 (95), and the compact limiting laws of R10 (203)–(204). In particular the opposite term at the input multiplied by $e^{-w}$ is $V_\psi(w)$ of §1.83 there. On $0\le w\le2\log X$ it has bounded dyadic second moment, and its logarithmic mean absolute value averaged in w tends to zero by [(241)](ROUND10_REPORT.md#L4650-L4679).
2. Under those laws a wave filtered by a deterministic smooth compactly supported frequency test has vanishing expected absolute value at the negative radial end by [(219)](ROUND10_REPORT.md#L4301-L4314). Under nonmatching the event (185) and nonzero limiting wave has mass bounded below over all such laws, as in [R10 §1.81](ROUND10_REPORT.md#L4600-L4623). This last input uses the global cusp and Hecke transfer. It is separate from the estimates for the correction.
3. We use the elementary conformal maps and absolute-line estimates of [R10 §§1.77–79](ROUND10_REPORT.md#L4390). The estimates used are specified below. **Neither** the signed theorem (240) **nor** the long-end estimate (237) is an input.

**Laplace factors.** Put $L=\log X$ on a dyadic block $X\le m<2X$, $b=1/16$, $d_0=L^{-1/4}$ and $\lambda=s-1/2$. Work on rows admitting (81) with value $\le H$, choosing just one witness on each. Infima can be handled by increasing H by one. The correction is the rational function
$$
       C(s)=\prod_z (s-z)^{\alpha_z},\qquad
       C(s)-1=\int_0^\infty c_\pm(v)e^{\mp\lambda v}\,dv,\qquad
       c_\pm=\sum_{j\ge1} E_\pm^{*j}/j!.                                   \tag{82}
$$
Use the plus sign on $\Re s>1$ and the minus sign on $\Re s<0$. Indeed for the logarithm subtract one common base exponential by total mass zero and use the Frullani integral on each half-plane. On the left the constant signs cancel by the same total mass condition. Exponentiate in the convolution algebra, with absolute convergence after the indicated damping, for each row. The corrected raw function is $C F_\psi$ with $F_\psi=L(s,\rho_0\otimes\psi)$. It is meromorphic, with the corrected orders. Its reflection is **not** being assumed.

Put $\nu=1-1/p$ and $q=1/\nu$. There is a fixed $A_H$ for which
$$
  \left\|c_\pm(v)\exp(-(v-2L)_+/2-A_H v/L)\right\|_{L^p(0,\infty)}
                                      \ll_{H,p} L^{-\nu}.                   \tag{83}
$$
Indeed $l=L+O(1)$ so the change of lengths in (80) costs a bounded factor. The weight in (83) is submultiplicative under addition, since $(v-2L)_+$ is superadditive for $v\ge0$. The weighted $E_\pm$ have $L^p$ norm $O_H(L^{-\nu})$ and $L^1$ norm $O_H(1)$ by summation on the intervals of (80), even with $A_H=1$. Apply Young's inequality to each convolution power, keeping one factor in $L^p$. Thus the proof even accepts (83) itself as a hypothesis on the **rational correction** for some fixed $A_H$, provided the remaining-order charge in (81) is still bounded. All estimates allow row dependence. At zero move $C=1$, and for a single pair the right coefficient is $(\zeta-\rho)e^{(\zeta-1/2)v}$ while the left one is its negative with the exponent reversed. This tests the orientation in (82).

### 1.31 The direct prefix and the two contour edges

**PROVED-FULL [implication | unchecked | class].** This is the new estimate for the right side of (81). It also takes care of multiple or coincident poles without pricing an inverse gap. All large-sieve bounds below concern the original coefficients before a row-dependent witness is chosen.

Use (223)–(227) of R10 with $d_0$ in place of d and
$$
         T_*=\frac{\log L}{2\pi},\qquad T=T_*-C_0,\qquad
                         \lambda_0=\frac{\pi}{1+2b}.
$$
Use just the **remaining negative orders of the corrected divisor** in both the wide Blaschke product $Q_0$ on $-b<\Re s<1+b$ and the moving one $B_\psi$ on $-h(y)<\Re s<1/2+h(y)$. Here $s=\sigma+iy$, $h\ge d_0/4$, $h(y)\gg e^{-|y|/2}$ and $h(y)\gg e^{-(T-|y|)_+/2}$ through $|y|\le T+2$. With $p_z=(-(D_\psi+\alpha)(z))_+$ we have
$$
 \sum_z p_z e^{-2\pi|\Im z|/(1+d_0)}\ll_H 1,\qquad
 \sum_z p_z e^{-\lambda_0|\Im z-y|}
       \ll_H L e^{-\lambda_0(T_*-|y|)}
                                      \quad(|y|\le T+1).                    \tag{84}
$$
Indeed through $T_*$ use the first branch of the price and $d_0 T_*=o(1)$. Beyond use its second branch and $2\pi/(1+d_0)>\lambda_0$. Changing $l$ to L costs a bounded factor. In particular the moving disk products have a common lower bound on their maximum on the circle of radius $1/2$ by the disk mean in R10 (226). Arbitrarily many newly introduced remote poles would require care here. A pure weight $e^{-2\pi|\Im z|}$ beyond $T_*$ would **not by itself** justify the second bound. With the ordinary unit bound there, or all moves confined below the cap up to a fixed additive constant, one can use just that pure weight.

Write $S(s)=\sum_{n\le X^2}a_n\psi(n)n^{-s}$, $S_u$ for the same prefix through $X^2 e^{-u}$, $A=X^{2s-1}S$ and
$$
 \begin{split}
   P_0(s)&=X^{2s-1}\int_0^{2L} c_+(u)e^{-\lambda u}S_u(s)\,du ,\\
   J(s)&=X^{2s-1}(C(s)F_\psi(s)-S(s))-P_0(s).
 \end{split}                                                               \tag{85}
$$
Thus $P_0$ is entire and $Q_0J$ holomorphic in the wide strip. We have cut in the **logarithmic argument** at $u=2L-\log n$ before doing any pole algebra. In particular on $1+b$,
$$
 J=X^{2s-1}(F_\psi-S)C+
       \int_0^\infty c_+(u)
        \sum_{\substack{n\le X^2\\u_n<u}}
        a_n\psi(n)n^{-1/2} e^{\lambda(u_n-u)}\,du,\qquad u_n=2L-\log n .     \tag{86}
$$
The suffix has the good sign of the exponent. On $-b$, the retained prefix in (85) has that sign. At equality of endpoints the convention on the inner sum does not affect Lebesgue integration.

Outside $o(X^2)$ original rows we have, for $|y|\le 2L^2$,
$$
        \max_{a\le X^2}
             \left|\sum_{n\le a}a_n\psi(n)n^{-1/2-iy}\right|
                                   \le L^{C_1}.                              \tag{87}
$$
To see this, decompose a prefix into at most $O(L)$ disjoint binary intervals, at most one per scale, and square by Cauchy. At each scale sum the large-sieve second moment over the disjoint intervals. Their total squared coefficient norm is $O(1+L)$ by (95) of R10. The same argument for a y derivative costs at most $2L$ before squaring. One-dimensional Sobolev on unit intervals, summation and Markov prove (87). Use also the same outer right bound for $X^{2s-1}(F_\psi-S)$ as in the proof of R10 (228), costing a further power of L outside $o(X^2)$ rows.

By partial summation on the real monotone weights, the inner sum of (86) on $1+b$ is bounded by
$O(L^{C_1} e^{-(1/2+b)(u-2L)_+})$. On $-b$ the prefixed inner sum in (85), including both displayed exponentials there, is $O(L^{C_1})$. By (83) and Hölder both integrals are bounded by a power of L. The same norm gives $|C|\ll_H 1$ on both outer lines and on $-d_0/8$, since $A_H/L<d_0/16$ eventually. On $-b$ use the original functional equation and absolute convergence, giving $|X^{2s-1} F_\psi|\ll (2+|y|)^{O(1)}$. Thus $J$ costs at most a fixed power of L on the two sides through $2L^2$. Above that height the trivial coefficient bounds and (83) cost at most $e^{O_H(L)}(2+|y|)^{O(1)}$, absorbed by a Gaussian.

Apply the maximum principle to $e^{(s-1/2)^2}Q_0J$. For each fixed row take horizontal heights to infinity above the finite correction, on the usual admissible edges for the finite Brauer list as in R10 (154). The rational C is then bounded there and the Gaussian absorbs the other factors. The result is
$$
        |Q_0 J|\le \exp\{O_H((1+\log L)^2)\}
          \quad(-b<\sigma<1+b,\ |y|\le T+2).                               \tag{88}
$$
No bound on the height or degree of the finite correction has entered the right side.

On the curved edge $s_*=1/2+h(y)/2+iy$, $|y|\le T+1$, divide (88) by $Q_0$ on a circle of radius between $h(y)/16$ and $h(y)/8$. The Green-function argument in R10 (231) with (84) gives a choice with
$$
      -\log|Q_0|\ll_H (1+\log(1/h(y))) L e^{-\lambda_0(T_*-|y|)}
                         \le h(y)L/8
$$
on the circle, for large fixed $C_0=C_0(H)$, since $\lambda_0>1/2$. On the disk $B_\psi X^{1-2s}J$ is holomorphic. Its value at the centre is therefore $O(e^{-c h(y)L})$. For the remaining term in (85) use Hölder and (83). With $h=h(y)$,
$$
  |X^{1-2s_*} P_0(s_*)|
       \ll_H L^{-\nu}
          \left(\int_0^{2L}e^{-qhu/2}|S_u(s_*)|^qdu\right)^{1/q}.
$$
Each deterministic prefix has dyadic root mean square $O(h^{-1/2})$ by the large sieve and R10 (95). Since $1\le q<2$, this gives in dyadic first mean
$$
   \left|B_\psi(s_*)\big(C(s_*)F_\psi(s_*)-S(s_*)\big)\right|
                     \ll_H e^{-c h L}+ L^{-\nu}h^{-\nu-1/2}=o(1).           \tag{89}
$$
Here and below the means include the restrictions already imposed and are normalized by $X^2$. The expression is read by cancellation at a pole. This estimate is uniform in y, with a deterministic curve.

For the two horizontal choices between absolute heights T and $T+1$, use (88) **again**. On the compact horizontal segments $-d_0/8\le\sigma\le1/2+h(y)/2$, the mean over either unit interval of the supremum in $\sigma$ of $-\log|Q_0|$ is $O_H(L)$. The separated part follows from (84). For a nearby pole use $O(1+\log^+(1/|y-\Im z|))$ and integrate. Select a height by Markov. Since $|P_0|+|A|\le e^{O_H(L)}$ in this region, one obtains $|CF_\psi|\le e^{O_H(L)}$ along each chosen segment. This avoids selecting a height far from *all the moved points*. With the large fixed constant in the exponential of R10 (227) chosen last, (235) there absorbs this loss and the whole outer left tail, including C. The rest of the right integral moves to $1/2$ after (89) using just S as in R10 §1.79. Completion cancels possible trivial gamma singularities at zero, and C has no order at zero.

**Controls.** In (85) a single coefficient $n=X^2$ has empty positive-length prefix and a full suffix. The constant coefficient has prefix length $2L$. Interchanging the cut on $1+b$ would retain the factor $X^{1+2b}$ already at $n=1,u=0$. For (84), a remote cluster of multiplicity $\lfloor e^{2\pi t}\rfloor$ at height t would have bounded pure charge but unbounded wide-strip loss as $t\to\infty$ at fixed L. The second price branch excludes it. A single ordinary remote pole obeys both bounds.

### 1.32 The reflected correction and a mean-spacing separation

**PROVED-FULL [implication | unchecked | class].** Write $K_\psi$ for the kernel of R10 (232) with the *new* moving disk product. Uniformly in the selected rows, for every fixed n,
$$
       |K_\psi(u)|\ll_n (1+|u|)^{-n}
                                  e^{-(1/2+d_0/8)u_+}.                      \tag{90}
$$
Indeed on **both** verticals $1/2$ and $-d_0/8$ the distance to the moving boundary is $\gg e^{-|y|/2}$ by (224)–(225) and the slope bound of R10, since $h-d_0/8\ge h/2$. Apply Cauchy on disks of a small constant times that radius to the Gaussian bound on the entire moving strip. Every fixed derivative costs $O_n(e^{-y^2/2+n|y|/2})$. Shift to the second line for $u>0$ and integrate by parts there as well. In particular the extra rapid decay on this end proves R10 (236) directly. For $u>0$ the ordinary dyadic second-mean bound for the opposite wave costs $O(e^{u/2})$ before multiplication by the kernel. For $u<0$ both the truncated direct wave and the opposite wave cost $O(1)$, as in the first paragraph of R10 §1.80. This argument uses neither the bilinear tail estimate (237) nor an improvement of the large sieve.

The constant 1 in the expansion of C from (82) gives the original reflected side. In the remaining whole left integral the second formula of (82), reflection of the original completion and R10 (232) give
$$
       \int_0^\infty c_-(v)\int_{\mathbb R}K_\psi(u)V_\psi(v-u)\,du\,dv .    \tag{91}
$$
For each row absolute convergence on $-d_0/8$ follows from (83), the gamma and angular factors and absolute convergence of the reflected series. For using R10 (232) there, one may first take the line a little farther to the left for the kernel bound at positive infinity. The multiplier still has its original argument. In particular $e^{(s-1/2)v}$ acts by $e^{-v}$ on the radial variable. The sign of the shift in (91) is important.

Set $w=v-u$. By (83) the absolute cost is bounded by $O_H(L^{-1/q})$ times the $L^q(dv)$ norm on $v\ge0$ of
$$
     e^{(v-2L)_+/2+A_H v/L}
       \int_{\mathbb R}|K_\psi(v-w)|\,|V_\psi(w)|\,dw .
$$
On $0\le v,w\le2L$ use Young and (90). The resulting bound is
$$
       O_H\left(\left(L^{-1}\int_0^{2L}|V_\psi(w)|^qdw\right)^{1/q}\right).
$$
Its long logarithmic mean tends to zero by the R10 input (241) and interpolation against the bounded second moment on this same normalized product space. At $q=1$ no interpolation is needed.

Here are bounds for the remaining regions. The dyadic $L^q$ norm over rows of $V_\psi(w)$ is bounded by the three lines of R10 (248), since its first two estimates hold in second mean and the last is pointwise. Apply Minkowski in the row and v spaces after replacing (90) by its deterministic majorant.
* For $w<0$, the growth $e^{-w/2}$ cancels the w exponential of the kernel. What remains is bounded by $C_{H,n}(1+v-w)^{-n}$, since $A_H/L<d_0/16$. Integrating w leaves bounded $L^q(dv)$ norm.
* For $0\le w\le2L<v$, the same operation leaves $C_{H,n} e^{-(2L-w)/2}(1+v-w)^{-n}$. This has the same conclusion.
* For $w>2L$ split the weight by $v=w+u$ as in R10 (247)–(248). The u factor including the kernel is $O_{H,n}((1+|u|)^{-n})$. The w factor is integrable with uniform norm by the bound $\exp(-c e^{w-2L})$.
These parts cost $O_H(L^{-1/q})$ in dyadic first mean. Thus (91) is negligible in logarithmic first mean. This proves the analogue of R10 (234) for the **original** truncated discrepancy on the selected rows.

For completeness, adjoin the indicator of a chosen witness with price $\le H$ and the moving disk product to the limiting law. Take the indicator to be one on all rows of price $<H$ for which the dyadic estimates hold. The disk mean from (84) prevents the limiting multiplier from vanishing identically there. The moving maps converge on compacts as in R10 §1.81. By (90) and the tail bound just proved, pass first on bounded radial intervals, then on the whole line. For each of a countable dense set of angles the Fourier transform of the limiting discrepancy is annihilated by a function analytic near the frequency line with isolated zeros. Its support is discrete. A smooth frequency cutoff around any isolated support point gives an exponential times a polynomial. On an event of positive mass this contradicts the absolute first mean at the negative radial end in R10 (219), by Fatou and a countable choice of cutoffs. Therefore the original limiting discrepancy vanishes on the indicator event. The common positive mass under nonmatching from §1.30 proves the claim for (81), using $H+1$ in place of H to avoid any infimum issue.

**A strict finite-spectrum separation [theorem | unchecked | class].** Put $\delta=1/l$, $M=\lfloor l\rfloor$ and use the following sum of signed packets of orders on the line, specified by ordinates,
$$
       \mu_l=\sum_{j=0}^{M-1}
          \big(\delta_{2j\delta}-2\delta_{(2j+1)\delta}
                                  +\delta_{(2j+2)\delta}\big).               \tag{92}
$$
It has $O(l)$ total variation on a fixed interval and obeys reflection about the critical line. It can be realized as the divisor of the rational product with these orders in $s-1/2-i\gamma$, with a constant functional equation under conjugate reflection by total degree zero. For a real even ordinate model add the image at $-\gamma$. The price (240) is $\asymp l$ since every negative copy has nearest positive distance $\delta$, and all omission prices are bounded below on this compact. With $\alpha=-\mu_l$, the remaining charge is zero. In (80) the absolute numerator of either transform is
$$
  |1-e^{i\delta v}|^2\left|\sum_{j=0}^{M-1}e^{2ij\delta v}\right|
                  \le 2|\tan(\delta v/2)| \ll v/l
                                   \quad(0<v\le5l/2).
$$
Above that range bound the numerator by $4M$ and use the weight. Thus (81) is bounded, even for $p=\infty$. The assertion concerns the price on signed spectra, not a construction of a genuine Artin divisor.

For the opposite control take l negative unit copies at ordinate zero for integral l and no positive orders. If only transfers to existing positive copies were allowed, no transfer would be possible. Even with arbitrary signed moves, a bounded price would be impossible.

In fact the price is at least a constant times $\sqrt l$ in that example. For $|\Re z-1/2|<1/2$ put
$$
       h_0(z)=\int_{\mathbb R}
             \frac{e^{-t^2}\,dt}{\cos(\pi(z-1/2-it))}.
$$
The real part is strictly positive. Uniformly in that strip it is $O(e^{-\pi|\Im z|})$. To see this, for $x=\Re z-1/2$ the real kernel at vertical distance y is
$$
           \frac{\cos(\pi x)\cosh(\pi y)}
                {\cos^2(\pi x)+\sinh^2(\pi y)} .
$$
It has integral one by substitution and is $O(e^{-\pi |y|})$ for $|y|\ge1$. Convolve with the Gaussian. The bound is $\ll\sqrt l$ times the price weight of (81), with equality in order at $T_*$. By the Fourier transform of the hyperbolic secant and continuation, $h_0$ is an integral of $\exp((z-1/2)v)$ against a constant times $e^{-v^2/4}/\cosh(v/2)$ over real v. Consequently $|\sum_z\alpha_z h_0(z)|$ is at most a constant times $l^{-\nu}(\mathcal N_{p,l}(E_+)+\mathcal N_{p,l}(E_-))$ by Hölder. Thus every price in (81) is at least
$$
       \frac{c}{\sqrt l}
           \left(-\sum_z D_\psi(z)\Re h_0(z)\right)_+ .                     \tag{93}
$$
Here the original unit bound suffices for absolute convergence. The same argument works on finite spectra with $D_\psi$ replaced by the input. This gives the stated exclusion. On (92) the numerator is only $O(1/l)$ by a second difference. The test (93) does not give the desired **upper** estimate on genuine twists.

### 1.33 A completion test with arbitrarily short authenticated prime input

**PROVED-FULL [implication | unchecked | class].** Here is a different answer to the question of which information must be retained. Only the low primes have to come with their genuine traces. The auxiliary traces at larger primes are **unknowns** in a joint problem. There is a norm restriction on the unknowns, and a small additional set of conditions on the representative of the moments at the end of the frequency range. Both have concrete roles. The test uses the full archimedean factor, the determinant and twisted root number, one parity and any fixed product of local prescriptions. The proof of sufficiency uses **no location hypothesis**. It uses the specified harmonic-analysis and Hecke arguments of R10 with one change of coefficients which is proved below. The converse uses location.

Take the genuine scalar doublet with coefficients $a_n$, conductor N, determinant $\Delta$ and root number as in [R10 (82)–(90)](ROUND10_REPORT.md#L2319). On a sequence of blocks $Z\le m<Y$, $Z,Y/Z\to\infty$, fix a threshold $P=P(Z,Y)\to\infty$, however slowly, with $P\le Z$. Let $M$ be as in §1.1. Use (185) of R10 with these exclusions. Enlarge the genuine prefix if necessary to include the finitely many bad primes. At every $p>P$ choose a pair of unit roots with product $\Delta(p)$, writing $b_p$ for their sum. There must be **one choice for the entire block**, including both members of every comparison between moduli. Choices can vary from block to block. At $p\le P$ use the genuine local polynomial. Write $b(p,v)$ for the sum of vth powers of the local roots, $b_n$ for the multiplicative coefficients of the resulting reciprocal Euler factors. Require
$$
       \sum_{u<p\le v}|b_p|^2\log p\le v-u+\frac{v}{(\log v)^2}
                         \qquad (P\le u\le v\le2u).                         \tag{94}
$$
The notation v for a real endpoint in (94) is independent of the power index. The infinite-looking convention needs only a finite list. Beyond the last prime needed for the block set the trace zero. The right side increases with v for large v. Between primes it suffices to test the tight endpoint limits. Fixed-field Chebotarev with mean square one gives (94) for the genuine choices for all large P, also with any independent signs on the large traces, flipping both roots at once. An interval of traces all of modulus two filling $(u,2u]$ fails at large u by the prime number theorem. An all-zero tail is allowed. This last case is a useful negative control in §1.41.

Here are all the per-row measurements. Fix a real centre a. Put
$$
       l=\log m,\qquad D_l=\sqrt l/\log l,\qquad
       n_l=\lfloor4l-D_l\rfloor,\qquad I=(-1/2,1/2).
$$
Use the $4\pi$ circle in x and $z=e^{ix/2}$. Take a real smooth $0\le g\le1$ supported in $(-2,2)$ and equal to one on $[-1,1]$. Fix a real smooth $f_0$ supported in $(-1,1)$ and one near $\bar I$. Take $\varphi\in C^\infty(\mathbb R)$ between zero and one, one below $-1$ and zero above 0. With $e_\psi\in\{0,1\}$ the common twisted gamma shift and $W_\psi$ the **completed** root number (before the sign in the Bessel wave), set
$$
 \begin{split}
  G_c(s)&=\sum_{p^v}
       \frac{b(p,v)\psi(p)^v}{v p^{vs}}\,
                  \varphi(\log(p^v)-2l+c),\\
  H_{c,+}(s)&=(Nm^2)^{s/2}\Gamma_{\mathbb R}(s+e_\psi)^2\exp G_c(s),\\
  \theta_c(x)&=\Im\log H_{c,+}(1/2+i(a+x)),\qquad D_c(x)=\theta_c'(x)/\pi .
 \end{split}                                                               \tag{95}
$$
Use the continuous log from the positive real gamma axis, with the displayed polynomial for the Euler log. Use $c=D_l/4$ for the data. Thus the largest prime power is at most
$$
                       m^2\exp(-\sqrt{\log m}/(4\log\log m)).                \tag{96}
$$
In particular the same formula with the actual input at **all** primes gives a test below $m^2$ with no unknown labels. In that version the one-sided norm condition is automatic. The common choice version allows a smaller *authenticated* list, at the cost of an existence problem. The formula for $W_\psi$ is computable from the fixed input and the twisting character by the primitive formula of R10 §1.45. No unknown large trace is needed to determine this phase.

At a fixed budget $H\ge1$ ask for a real signed atomic measure $\nu$ on the circle of total variation $\le Hl$, integral in I, with at most H **distinct negative positions** there. All signs refer to net masses. Outside I real weights of either sign are allowed. Write $\nu_j=\int z^j\,d\nu$. Require
$$
 \begin{split}
    &\left|\nu_j-\int z^j g(x)D_c(x)\,dx\right|
                   \le H/\log l\qquad (0\le j\le n_l),\\
    &\left|W_\psi^{-1}
       \exp\left(i\int h(x) f_0(x)\,d\nu(x)
          +\frac i\pi\int (f_0/2+h f_0')\theta_c(x)\,dx\right)-1\right|
                   \le H/\log l ,
 \end{split}                                                               \tag{97}
$$
where $h(x)=x/2-\pi\operatorname{sgn}(x)$ as in (48), with either one-sided value at zero. The possible jump in the first phase integral costs an integer multiple of $2\pi$. The second integrand has a **smooth** factor multiplying $\theta_c$. Finally require
$$
 \begin{split}
     E_l&=\{j\in\mathbb Z:4l-2D_l\le j\le4l+(\log l)/10\},\\
     \sum_{j\in E_l}
       \left(|\nu_j|-\frac{l}{(\log l+(4l-j)_+)^2}\right)_+^2
             &\le H^2 D_l l\sqrt{\log l}.
 \end{split}                                                               \tag{98}
$$
Only the candidate enters (98). In particular there is **no reading of the large primes omitted in (96)**. There are $O(\log m)$ real or complex moment and phase coordinates. Finitely many exterior atoms suffice by the same real convex-hull argument as in §1.16, including the functional $h f_0$ which is continuous on the closed exterior. This is no assertion of polynomial complexity. In particular searching the common prime variables can be expensive.

**Conclusion.** Under nonmatching there is a common $c_*>0$, independent of every fixed H and of the admissible completions, such that
$$
 \liminf\frac1{\log(Y/Z)}
    \sum_{\substack{Z\le m<Y\\(m,M)=1}}m^{-2}
      \sum_{\psi\bmod m}^{*}\mathbf1_{(185)}
                    \mathbf1_{\text{no fit at budget } H}\ \ge c_* .         \tag{99}
$$
It suffices to find tight budgets on **one** sequence with one coherent choice per block. Under location a match gives this, using the genuine choice, even with zero negative positions. In fact the genuine choice outside the data can be replaced by any admissible continuation without changing a reading. For (99) the same proof works if the failure of matching is replaced by a uniform strict loss in the available squared norm at the opposite cusp, made explicit in §1.40. In §1.41 we exhibit a coherent completion for which the lower moments and phase alone admit positive integer representatives on almost every row, yet (99) holds for the full test.

This is a change of the information problem. It does **not** show that the large actual diagonals in (12) are positive, that coherent completions with tight budgets exist, or that one may fit the prime labels independently on different twists. It separates the near-terminal frequency information from the need to identify each large Frobenius trace.

### 1.34 Why a one-sided prime bound is enough

**PROVED-FULL [theorem | unchecked | class].** Work with arbitrary choices in (94). Let $S$ be a fixed finite set of primes, possibly empty. Put $g_b(n)=|b_n|^2$ with coefficients divisible by a member of S set to zero, and $g_a$ for the genuine list with the same convention. Use the fixed coefficient theorem (95) of R10, also with those primes removed. Write its residue as
$$
          c(S)=c_a\prod_{p\in S}
                     \left(\sum_{j\ge0}|a_{p^j}|^2p^{-j}\right)^{-1}.
$$
This follows by applying the same positive Tauberian argument with the missing local factors. We claim, uniformly along all sequences with $P,x\to\infty$,
$$
 \begin{split}
       &\sum_{n\le x}g_b(n)\ll x,\qquad
                 \limsup x^{-1}\sum_{n\le x}g_b(n)\le c(S),\\
       &\limsup x^{-1}\sum_{x<n\le\kappa x}g_b(n)\le(\kappa-1)c(S)
                                         \qquad(1<\kappa\le2\text{ fixed}).
 \end{split}                                                               \tag{100}
$$
The first bound holds also for bounded x. In particular every vague limit of $\sum_n g_b(n)n^{-1}\delta_{\log n-\log x}$ is dominated by $c(S)$ times Lebesgue measure. This local assertion needs proof. An upper bound for initial segments cannot just be differenced.

Write $\preceq$ for comparison of every initial sum, $*$ for Dirichlet convolution and $\exp_*$ for its exponential with identity $\delta_1$. Convolution with a nonnegative list preserves $\preceq$ by summation against its decreasing cumulative weight at $x/n$. For $p>P$ set $\mu_b(p)=|b_p|^2$ and zero elsewhere, likewise $\mu_a$. By summing (94) on successive halved intervals down to P, and using Chebotarev for $a_p$, we have
$$
       \sum_{P<p\le y}(\mu_b(p)-\mu_a(p))\log p\ll y/(\log y)^2
                                                \qquad(y\ge P).
$$
This is a one-sided inequality throughout. Partial summation dividing by $\log p$ gives upper bound $C y/(\log y)^3$. Consequently $\mu_b\preceq\mu_a+e$, with
$$
          e(n)=C'\mathbf1_{n>P/2}/(\log(2n))^3,
                      \qquad \sum_n e(n)/n\ll1/(\log P)^2 .
$$
The sum from $y/2$ to y suffices. The inequality propagates to $\exp_*$ by nonnegativity. At the prime powers $p^j$, $p>P,j\ge2$, let $e_2$ be $(j+1)^2+4^j/j!$, zero elsewhere. Now
$$
                          g_b\preceq g_a*\exp_*(e+e_2).                    \tag{101}
$$
Indeed first majorize the part of $g_b$ above P by the convolution exponential of $\mu_b$ and the list $(j+1)^2$ on those powers, coefficientwise. Replace $\mu_b$ by $\mu_a+e$ under the initial-sum order. At $p>P$ the extra repeated terms in $\exp_*(\mu_a)$ are at most $4^j/j!$, so this exponential is coefficientwise dominated by the part of $g_a$ above P convolved with the exponential of these extra powers. The common factors at $p\le P$ are positive. This proves (101). The harmonic sum of $e_2$ is $O(1/P)$. Hence the harmonic mass of $\exp_*(e+e_2)-\delta_1$ tends to zero. Apply the fixed genuine upper bound to its convolution, giving the first line of (100).

For the local assertion expand $\log n$ by exact prime powers and drop coprimality after extracting them
$$
 \log x\sum_{x<n\le\kappa x}g_b(n)
       \le\sum_{d\le\kappa x}g_b(d)
              \sum_{x/d<p^j\le\kappa x/d}g_b(p^j)j\log p .                  \tag{102}
$$
For $d>x/U$, with U fixed and large, this costs $O_U(x)$ by the first bound. Otherwise the inner sum costs $\le(\kappa-1+o_{U\to\infty}(1))x/d$ uniformly. For $j=1$ split the interval at P if necessary and use (94) and the fixed Chebotarev estimate. The powers with $j\ge2$ are $O(\sqrt{x/d}(1+\log(x/d))^4)$ by the root bounds. Partial summation on the first line of (100) gives $\sum_{d\le x/U} g_b(d)/d\le(c(S)+o(1))\log x$ as $P,x\to\infty$. Let U increase after the limsup. This proves (100), and weighted log intervals follow by subdivision.

We also need the sieve bound of R10 (157) uniformly for b. For $u<v$ we have
$$
             \sum_{u<p\le v} |b_p|^2/p
             \le \log\left(\frac{\log v}{\log u}\right)+O(1)
                                                       \quad(2\le u<v).
$$
Use the same prime upper bound against $1/(t\log t)$ by partial summation on dyadic intervals, with summable errors. Keeping just $p<P_0$ and $p\ge P_1$ up to x therefore gives an Euler harmonic product $\ll\log(2x)\log P_0/\log P_1$ for $2\le P_0<P_1\le x$. Apply the logarithm argument (102) to the full sum through x with these omissions, using the elementary upper bound $O(y)$ for the prime-power sum through y. Split off $n\le\sqrt x$ by (100). Thus
$$
       \sum_{\substack{n\le x\\p\mid n\Rightarrow p\notin[P_0,P_1)}}
                  |b_n|^2\ll x\log P_0/\log P_1 .                           \tag{103}
$$
Endpoint conventions change only bounded factors. No lower bound for the large-prime variance has been assumed.

**Controls.** The genuine choices and their independent sign changes give equality in the limiting coefficients of (100) because the full absolute coefficient lists agree. A vanishing trace still leaves $b_{p^2}=-\Delta(p)$, so simply deleting every multiple of that prime from the norm calculation would give a wrong answer. If all primes of modulus above P have trace zero, $(103)$ is still a valid upper estimate but equality at the cusp can be lost, as quantified below.

### 1.35 Necessity, and the observable reflected phase

**PROVED-FULL [implication | unchecked | class].** We prove necessity in (99) under location. First use genuine coefficients throughout. Let $\theta(x)$ be the boundary imaginary part of the log of the completed twist from the right, taking the Euler branch of the raw logarithm there and the same gamma convention as in (95). With $D=\sum D_\psi(\gamma)\delta_{\gamma-a}$ the actual divisor in these coordinates,
$$
                d\theta=\pi D,\qquad e^{2i\theta}=W_\psi
                       \quad\text{off the nodes}.                          \tag{104}
$$
Indeed conjugate reflection on the line gives the phase equation, and at a node of order j the jump from the right is $j\pi$. Both one-sided values give the same exponential. All statements use net orders, including at a coincidence.

The raw boundary logarithm is a tempered distribution given by a locally integrable function. Its absolute integral on each unit interval about t is $O(l+\log(2+|t|))$. To see this integrate the logarithmic derivative horizontally from 2 using the signed Hadamard sums of the fixed Brauer list. Subtract the derivative at $2+it$ in each sum for summable distant errors. For every nearby node the integral costs $O(1+\log^+(1/|t-\gamma|))$, and the absolute unit count is $O(l+\log(2+|t|))$. The bound holds also in approach from the right, and passage to the boundary against Schwartz tests follows by this majorant. On compact Fourier support its transform is the Euler log distribution. Indeed this is true by absolute convergence on the right of one. Continue the tested equality in the real shift by holomorphy on $\Re s>1/2$, using polynomial bounds there and the finite frequency support. Equivalently take the convolution against a band-limited Schwartz function and continue in its argument on the half-plane. Then take the boundary limit. Thus the Euler part of (95) on the line is exactly the Fourier cutoff with multiplier $\varphi(|\xi|-2l+c)$ on the real or imaginary part of that logarithm. Differentiating gives the corresponding assertion for the order distribution after subtracting the archimedean density.

Take $\nu=gD$, a finite atomic measure of total variation $O(l)$, integral on I. If matched it has no negative positions. For the low moments of (97) the gap from $j/2$ to the omitted band is at least $D_l/4-O(1)$. Multiplying the transform of $g(x)z^j$ by the complementary smooth multiplier and taking inverse transforms costs $O_A((1+x^2)^{-1} D_l^{-A})$ for every fixed A, by differentiating the smooth transform up to order two and using its rapid tails. Pair against $D$ minus the archimedean density. The moment error is $O_A(l D_l^{-A})$. This argument does not sum the absolute prime coefficients on a long transition interval.

For the phase, if $f=1$ near $\tau$ and smooth with compact support inside $(-1,1)$, then
$$
       \exp\left(i\int h(x-\tau) f(x)\,dD(x)
        +\frac i\pi\int (f/2+h(x-\tau)f')\theta(x)\,dx\right)=W_\psi .         \tag{105}
$$
Use integration by parts with (104), noting the jump $-2\pi$ in h. At a node take a one-sided limit of the crossing. The second integrand tests $\theta$ by a smooth compactly supported function, so the same high-pass estimate permits replacing $\theta$ by $\theta_c$ with error $O_A(l^{1-A})$. In fact for this **one phase reading alone** a smooth cutoff at $\log(p^v)\le l^\epsilon$ with any fixed $\epsilon>0$ suffices with arbitrary power accuracy in l. Take $f=f_0,\tau=0$ to prove the second part of (97). The sign of the root number here is the one in (104). The extra parity sign of the wave has not yet been applied.

**The terminal budget.** Use $L=\log X$ on a dyadic block and smooth the actual order distribution as above, now up through $\log(p^v)=2L+(\log L)/5$. For $j\in E_l$ the ignored tail against $g z^j$ costs
$$
              O_A\big(l(\log l+(4l-j)_+)^{-A}\big)
$$
by the same argument. For large l this is paid by the subtracted envelope in (98). The remaining archimedean part is negligible at these positive j by smoothness. For the prime-power part the sum of the dyadic second means of the readings over the union of these j ranges is
$$
                           O(LD_L+L^{6/5}) .                               \tag{106}
$$
Here and below $D_L=\sqrt L/\log L$. To verify (106), at frequency $\log(p^v)$ the two transform multipliers have bounds $C_A(1+|\pm\log(p^v)-j/2|)^{-A}$. On each unit interval of log frequency through $2L+(\log L)/5$ the squared coefficient sum before these weights is $O(L)$ by Chebyshev on primes with weights $(\log p)^2/p$ and the convergent sum over $v\ge2$. Through $2L$ use the primitive large sieve, with total squared multiplier per j summable in the unit offsets. Above $2L$ its loss is at most $O(L^{1/5})$ and one can keep the exponential dependence on the log offset from $2L$. In fact the sum over j at **each** unit interval of the squared transform weights is bounded. For these latter intervals take the square root in row and j space, sum the resulting geometric progression and square. This gives the second term in (106). The fixed shift a changes only phases. Normalized dyadic means here and in what follows use $X^{-2}$, so any further restriction or partial block is allowed. Markov and $L^{6/5}=o(LD_L)$ prove (98) outside $o(X^2)$ rows. Summing over dyadic blocks gives the claim for (99). When using the genuine choices in the displayed data, no true trace beyond (96) is extracted by this proof of necessity.

**Controls.** For a single local log $j\log(s-1/2-i\gamma)$ with $j=\pm1$ the jump is $\pm\pi$. It is the *double* phase that has no ambiguity. A half order would produce a sign change in the exponential. For a constant nonzero phase increment $\delta$ added to $\theta_c$ the first line of (97) stays unchanged and the second exponential is multiplied by $e^{2i\delta}$, since $\int(f_0/2+h f_0')=2\pi$. Thus a shift by $\pi$ passes, and one by $\pi/2$ fails for large l for the same representative that previously passed. In the conditional arithmetic test every matched row has an admissible representative away from the exceptional set of (106).

### 1.36 Gluing the two finite logarithms

**PROVED-FULL [implication | unchecked | class].** From now on $b_n$ may vary with the block, and we use **only** the finite logarithm of (95) with $c=D_l/4$. In particular we do not need a meromorphic continuation of its infinite Euler product, or any estimate for primes missing from (96). Use a dyadic block $X\le m<2X$, $L=\log X$, and put
$$
                  w_1=C_1(\log L)/L .
$$
The constants below can vary with H and with fixed smooth tests. We may first discard a set of arbitrarily small upper dyadic mass, uniformly in b, for an auxiliary fixed constant $H_1$ chosen sufficiently large. Each retained row has all the properties below.
$$
 \begin{split}
  &\int_{-2}^2 |D_c(x)|\,dx\le H_1 L,\qquad
        \sum_{j\in E_l}\left|\int z^j gD_c\,dx\right|^2
                      \le H_1^2 L D_L\sqrt{\log L},\\
  &\sup_{|t|\le L^2+1}|G_c(1/2+w_1+it)|\le C_2\log L,\qquad
    \int_{-2}^2 \sup_{0\le w\le w_1}
                       |G_c(1/2+w+i(a+x))|\,dx\le H_1\log L .
 \end{split}                                                               \tag{107}
$$
All estimates hold on any family of rows as here, without measuring the success of a moment fit. The first assertion follows by the large sieve since $\sum_{p^v\le4X^2}(\log p)^2/p^v\ll L^2$. The second is (106) with just the shorter lengths. For these estimates the moving cutoff can be handled by one-dimensional Sobolev on $\lambda=m/X\in[1,2]$ before sieving. The free cutoff and its derivative are bounded since $D_{\log m}$ has bounded derivative with respect to $\log m$. The last bound uses the same sieve on the log at $w=0$, costing $O(\sqrt{\log L})$ for its prime part, and integration of its w derivative, costing $O(\int_0^{w_1}\min(L,1/w)\,dw)$. Higher powers cost $O(\log L)$ absolutely even before damping. Take Markov.

For the supremum through $L^2+1$ take $J$ a power of two between $\log L$ and $2\log L$. The first primes up to $\exp(2L/J)$ have squared coefficient sum $O(\log L)$. Their Jth power has length at most $X^2$, so the supremum on one interval of length $1/L$ in t has $2J$ norm $O(\log L)$, by the factorial bound of §1.8 and integration of the derivative divided by L. There is no moving cutoff there for large X. For the other intervals take dyadic $j=1,2,\ldots,J/2$ (powers of two) and $L/j<\log p\le2L/j$. The $2j$ norm on a cell is
$$
                         \ll\sqrt j\,e^{-C_1\log L/j}.
$$
Indeed the squared coefficient sum without damping is $O(1)$, the jth power fits the sieve and the smallest exponent gives the damping displayed. For $j=1$ also take the free $\lambda$ derivative, and its t derivative divided by L, at bounded cost. By Markov on $O(L^3)$ cells and these dyadic intervals, taking $C_1$ large, the latter readings are all $O(\sqrt j)$ outside $o(X^2)$ rows. For the first range use a sufficiently large constant times $\log L$ for the same conclusion. Sum the geometric series in $\sqrt j$ and pay higher powers absolutely. This proves (107).

Now take a fit at budget H. In a fixed interval $U\Subset I$ containing no negative position of $\nu$, take a real smooth cutoff f supported in U and one on a smaller plateau about $\tau$. Put
$$
       \sigma=\nu-gD_c\,dx,\qquad \alpha=f\sigma,\qquad a_j'=\int z^j d\alpha .
$$
We use primes on $a_j'$ to distinguish these from genuine Dirichlet coefficients. Total variation is $O_{H,H_1,f}(L)$, and (97) convolved with the rapid Fourier coefficients of f gives
$$
          |a_j'|\ll_{H,f,H_1} 1/\log L
                        \qquad (|j|\le4L-3D_L/2).                           \tag{108}
$$
Indeed leakage beyond $n_l$ is $O_{f,A}(L D_L^{-A})$. At the crossing put
$$
        \Omega_f=\frac{e^{2i\theta_c(\tau)}}{W_\psi}
                  \exp\left(i\int h(x-\tau)d\alpha(x)\right).
$$
Then $\Omega_f=1+O_{f,H,H_1}(1/\log L)$. For $f_0$ at zero this is exactly (97), by integration by parts. Moving the crossing from zero to $\tau$ with $f_0$ changes the argument, modulo $2\pi$, by $-\tfrac12\tau\int f_0d\sigma$ because the derivative away from atoms has that constant value and every jump is an integer multiple of $2\pi$. The integral is small by the low moment bound. Replacing $f_0$ by f then costs the integral of a smooth function against $\sigma$ since both are one near $\tau$. This also costs $O(1/\log L)$. These estimates hold for any fixed choices of smaller plateaux and buffers.

In the coordinate $\zeta=s-1/2-ia$ define
$$
 Q_+(\zeta)=\exp\left(-\sum_{j\ge1}a_j'e^{-j\zeta/2}/j\right),\qquad
 Q_-(\zeta)=\exp\left(-\sum_{j\ge1}a_{-j}'e^{j\zeta/2}/j\right)
$$
on the right and left, respectively. Put $H_{c,-}(s)=W_\psi\overline{H_{c,+}(1-\bar s)}$. On the rectangle with imaginary parts of $\zeta$ in the plateau and real parts between $-w_1$ and $w_1$, we have a holomorphic gluing of
$$
 \boxed{\quad
       H_{c,+}(s) Q_+(\zeta),\qquad
       H_{c,-}(s) Q_-(\zeta)\,
                \Omega_f\,\exp\big(-a_0'(\zeta-i\tau)/2\big).
       \quad}                                                               \tag{109}
$$
In fact the ratio of boundary values before the last two factors is $e^{2i\theta_c(x)}W_\psi^{-1}\exp(i\int h(y-x)d\alpha(y))$ by the two logarithms of $1-e^{i(y-x)/2}$ in (51)–(52). Its argument has derivative $-a_0'/2$ between atoms, since the smooth part $-D_c$ cancels $\theta_c'/\pi$, and jump $2\pi\nu(\{x\})$ at an atom. This proves the equality on the boundary. For the smooth density in $\alpha$ the log kernels have continuous integrals up to the boundary, by local integrability with uniform small-interval estimates or by rapid decay of the coefficients of that density for each row. Near a plateau atom each side has the corresponding integral power of a linear zero times a continuous nonvanishing factor up to the boundary. Since $\nu$ is nonnegative there the expressions are continuous across the nodes. Morera gives the claim by splitting triangles along the line. No analytic continuation across the **ends** of the support of f is asserted.

On each vertical side the logarithmic series is bounded by $O_{H,H_1,f}(1)$ by (108) and exponential damping of the remaining $O(L)$ moments, increasing $C_1$ once. On each of two fixed buffer intervals in the plateau one can choose a crossing with both expressions, after the common normalizing factor of R10 (84), bounded by a fixed power of L along the horizontal segment. For the log series tails use the bound after (52), integrated against $|\alpha|$, now with cutoff $\lfloor4L-3D_L/2\rfloor$ in place of $n/2$. Its mean over the buffer is $O_{H,H_1,f}(\log L)$. For $G_c$ use (107), and for the conductor powers use $m^{O(w_1)}=L^{O(1)}$ after normalization. Select by Markov avoiding the finitely many atoms. This proves the horizontal estimate. Nonintegral positive mass would still obstruct (109) by monodromy. With a single negative integral mass the calculation would give a pole. For a positive unit mass both the phase jump and the local zero have the required values.

### 1.37 Bounds for the waves of the finite Euler exponential

**PROVED-FULL [theorem | unchecked | class].** In the right half-plane of absolute convergence write
$$
                 \exp G_c(s)=\sum_{n\ge1} d_{n,m}\psi(n)n^{-s}
$$
by formally expanding at each prime before inserting $\psi$. These coefficients may depend on m. Use $U^d_\psi(v)$ and $V^d_\psi(w)$ for the corresponding direct wave at $e^v Z'$ and opposite wave at $e^{-w} Z'$ as in §1.18, including the same root phase and Fricke scale. Here $Z'$ is the argument in the upper half-plane. Use superscript b for the two waves with the common coefficients $b_n$. All bounds below on compact sets include any fixed number of derivatives. The three lines of R10 (248) hold in dyadic root mean square for both opposite waves. For fixed $C>0$ we have the additional first-mean assertion
$$
      X^{-2}\sum_{X\le m<2X}\sum_\psi^*
             |V^d_\psi(-v)|\ll_C (1+v)^2 \qquad (0\le v\le C\log L).        \tag{110}
$$
For $V^b$ the same bound holds in the limsup for every fixed v, uniformly in that sense with one polynomial bound. In the latter assertion the weight and the finite label polynomial in the proof of R10 (170) may also be inserted at the cost stated there.

We give the details since the polynomial length on this end can exceed $X^2$. In a free parameter $\lambda=m/X$ all cutoff changes occur at prime powers above $Q=X^2\exp(-D_L/2)$. Unitarity gives $|d_{p^r,m}|\le r+1$ by majorizing the exponential at the prime by $(1-t)^{-2}$. A $\lambda$ derivative costs at most a fixed polynomial in $r+1$, by differentiating the exponential once and using the bounded cutoff derivative. For $n\le X^{2+1/16}$ at most one exact prime power dividing n can exceed Q. If it is $p^r$ with $r\ge2$ then the difference from $b_n$, including its derivative, has squared sum on $n\asymp W$ bounded by
$$
           C W\sum_{p^r\ge Q,\ r\ge2}(r+1)^C/p^r \ll W Q^{-1/8}.             \tag{111}
$$
Use (100) on the cofactor, and extract $Q^{-1/8}$ before summing the convergent series. All remaining differences are at single primes $p>Q$, with factor $\varphi(\log p-2l+c)$ in front of $b_p$. Thus on this length range we may work with the multiplicative coefficients $b_n$ multiplied by these factors for the distinct large primes, at the cost (111). Their squared sums on a dyadic interval, and those of their parameter derivatives, are $O(W)$. Above $X^{2+1/16}$ the pointwise divisor bound suffices in the Bessel tails for the stated range of v.

Apply R10 (148), using one-dimensional Sobolev in the free parameter or Mellin separation with that derivative. This proves the second-moment bounds including (248), the analogous ordinary bounds on $U^d,U^b$ and the negligibility of (111). Beyond $w=2L$ the superexponential estimate follows directly by the divisor bound. In fact for $w\ge0$ we have
$$
                   \| V^d_\psi(w)-V^b_\psi(w)\|_{2,\mathrm{dyad}}=o(1)
                       \qquad\text{uniformly}.                              \tag{112}
$$
This holds also for any fixed bounded negative enlargement. Through $W\le X^2 L^{C'}$ the extra square loss compared with $O(W)$ is at most
$$
                O\left(Q^{-1/8}
                        +\sum_{Q<p\le 2 X^2 L^{C'}}1/p\right)
                    \ll_{C'} D_L/L
$$
by Chebyshev and (100), and above that range take a Bessel tail with $C'$ large. Fixed direct compact readings likewise have negligible difference.

For (110) apply the proof of R10 (156) and (166) to the modified multiplicative coefficients just described. Here are the uniform estimates that are needed for this application. Put $u=e^v$ and $N'=X^2u$. At $W<X^2$ use R10 (148) directly. At $W\ge X^2$ omit a harmless common factor
$$
                 A_W=\sqrt{W/N'}(1+|\log(W/N')|)e^{-c' W/N'} .
$$
Take $P_0\asymp u^2$ above the fixed bad primes. If $v\le(\log L)/20$, take $\log P_1\asymp u^2$ with $P_1>2P_0$, both dyadic as needed. Otherwise take $P_1\asymp X^{1/4}$. Classify by the first occupied dyadic block $[R,2R)\subset[P_0,P_1)$ of prime factors. For $n=pb$ sum over the primes p of this block dividing n with the denominator $1+\omega_R(b)$ in R10 (158), and require b to avoid earlier blocks. Repeats cost $O(\sqrt{(1+W/X^2)/P_0})$ by the argument of (111) with the sum restricted to primes $\ge P_0$ and powers at least two. For the classified product the two ordinary sieves and (103) give a first mean at scale R of at most
$$
          C\frac{\sqrt{\log P_0}}{\log R}
                        \sqrt{1+\frac{W}{RX^2}} .
$$
To see the separation, use Mellin inversion of the smooth weight in $pb/W$ and Cauchy on the resulting two polynomials. Their squared coefficient sums before removing $\sqrt W$ are $O(R/\log R)$ and $O((W/R)\log P_0/\log R)$ by (103). Smooth dependence on $\lambda$ can instead be removed by one derivative and integration on $[1,2]$. Here and in the next products this only differentiates fixed smooth weights or the bounded factor at at most one prime, preserving the same square bounds. In the small-v range the no-hit part costs $O(\sqrt{(1+W/X^2)\log P_0/\log P_1})$ by (103). Sum as in R10 (159), using $\sum_R1/\log R\ll1+v$ for the indicated dyadic ranges.

In the larger-v range the no-hit integers with all factors below $P_0$ have squared sum
$$
              \ll W^{1-\xi}\exp(O_C(1+P_0^\xi))
$$
by Rankin's inequality and the prime-power bound, with $0<\xi<1/(8C+8)$. For the rest use the same denominator trick over **all** prime divisors above $P_1$, and pay repeated powers at cost $O(\sqrt{(1+W/X^2)/P_1})$. There is no single prime above $X^2$ for large X in the modified coefficients, since the end of (96) is smaller than $X^2$ throughout the block. For a dyadic range $R\ge P_1/2$ of such primes, two sieves, now with (103) applied to the cofactor of length $\asymp W/R$, give
$$
       \ll L^{-1/2}
          \min\left(1,
           \sqrt{\frac{\log P_0}{\log\min(P_1,\max(2,W/R))}}\right).
$$
Indeed both lengths are $O(X^2)$ on the retained range, and the cofactor still avoids $[P_0,P_1)$. Summing above and below $W/R=P_1$ costs $O(\sqrt{\log P_0})$, by the sum of inverse square roots of the dyadic indices. Finally sum $A_W$ times the bounds, using $W/X^2=u W/N'$ and $P_0\gg u^2$. This proves (110), with room in the exponent. In particular **no long-prime estimate like R10 (167) is being assumed for the auxiliary traces**.

For b at any fixed v use the small-v proof, with parameters fixed before the conductor limit. It does not cut the no-hit primes at $X^2$. The weighted finite-label variant follows as in R10 (170) by putting the label polynomial on the first prime factor after requiring $P_0$ larger than the fixed label range D, so that the products $pk$, $1\le k\le D$, are distinct, and use the weighted short sieve there. With $P_0\asymp (2D+2)u^2$ and $\log P_1\asymp(2D+2)u^2$ the bound is $O((1+v+\log(2D))^2)$. Formula (103) supplies all the same omission costs.

**Checks.** At $n=p^2$ the coefficient of $\exp G_c$ before the twist is $(b_p^2\varphi_p^2+b(p,2)\varphi_{p^2})/2$, where the two cutoff values can differ. At $p$ fully retained but $p^2$ discarded this need not be $b_{p^2}$. This necessitates (111). On a single large prime above (96) the exponential gives coefficient zero exactly. Allowing an unbounded first-power tail here would reintroduce the issue of R10 (167).

### 1.38 A harmonic average at the critical length

**PROVED-FULL [implication | unchecked | class].** We will use the first-moment mechanism of R10 §§1.66 and 1.71–73 in a different weighting. With the unnormalized-to-probability convention $\mathcal A_{Z,Y}$ of R10 (241), for any fixed Z' in the upper half-plane,
$$
     \mathcal A_{Z,Y}
       \left(\frac1{\log l}\int_0^{2l}
                         \frac{|V^b_\psi(w)|}{1+w}\,dw\right)\ \to0 .        \tag{113}
$$
It holds for d as well by (112), and includes fixed derivatives and bounded translations, with the small negative enlargement treated separately. The normalization is by $\log l$, not l. This permits logarithmic entry tolerance in (97). We give the changes to the cited arguments, including the dependence on the common coefficient list.

Take first a fixed smooth compactly supported shape $f$ in $\log n-2\log m+w$ with coefficient $b_n\psi(n)/\sqrt n$ or the conjugate version. Fix a finite small-prime set consisting of the primes through B. For large blocks all these labels are genuine. The conditional second moment over independent phases after fixing the small ones has the formula in R10 (199) with coefficient $b_n$ on the part prime to this set. For log length tending to infinity the limsup of this moment is at most the same expression with the genuine constant $c_a$ and the original local factors
$$
     c_a\|f\|_2^2
       \int\frac{|\widehat f(t)|^2}{\int|\widehat f|^2}
          \prod_{p\le B}\frac{\left|\sum_{j\ge0}a_{p^j}
                           z_p^j p^{-j/2+ijt}\right|^2}
                              {\sum_{j\ge0}|a_{p^j}|^2p^{-j}}\,dt .          \tag{114}
$$
Indeed after taking the independent square mean on the cofactor the integrand tested against its translated square measure is the square modulus of the small-prime sum in the proof of R10 (199). It is nonnegative, uniformly Schwartz in the log variable for fixed B. Use (100) with these primes deleted and the uniform unit bound, then Plancherel. This proves the upper assertion uniformly in the fixed small phases and compact shift parameters by compactness. For the ordinary direct wave in a limiting law the coefficients at every fixed n are exactly genuine for large blocks.

In using (114) on actual twists, condition on a deletion pattern S at $p\le B$ and multiply by a fixed trigonometric polynomial in the nondeleted phases. Clear negative powers only on those phases. For $\lambda=m/X$ apply R10 (213) to the resulting ordinary coefficient list and its $\lambda$ derivative exactly as in (214). The main upper bound after integration is a constant times the density $\alpha_S$ there times the integral of the squared polynomial against (114), with the extra weight $1+t^2$ in the normalized density from the derivative. The excluded factors integrate to one in this coefficient calculation because the polynomial does not involve them. Fixed lengths near the two ends of the w interval cost $o(1)$ after normalization by the harmonic weight, using the ordinary sieve. Thus the limsup bound of (114) suffices, first working a fixed large distance from the ends.

For clarity, bound the **other** term of (213) with the new weight. Cover by the integral of dyadic-scale estimates as in (214). Put $a_*=\log(Z/2), b_*=\log Y$, $y=\log X$ and $v=2y-w$. Take $0\le w\le2y+2\log 2$ with weight $1/((1+w)\log y)$. At the same $v,\lambda$ and additive variable x the coefficient lists, including their derivatives, are identical for every y, since the **whole** array b is common on the conductor block. For sufficiently large w the exceptional condition of (211) puts y in an interval of bounded length by
$$
                   c_1 e^{2y-v}\le\mathcal H(x,e^v)\le c_2 e^{2y-v}.
$$
The energy integral in x is bounded uniformly in v by (100), with a constant depending on the finite choices. After changing variables and dividing by $\log(Y/Z)$ the exceptional cost is therefore
$$
    \ll_{B,f,\mathrm{polynomial}}
       \frac1{\log(Y/Z)}
       \int_{-2\log 2}^{2b_*}
          \frac{dv}{(1+(2a_*-v)_+)\log a_*}
       \ll \frac1{\log(Y/Z)}+\frac1{\log a_*}=o(1).                         \tag{115}
$$
This argument is uniform even for very slowly increasing log block lengths. It would be invalid for labels chosen separately at each conductor. As in R10 (218), apply Cauchy with a polynomial approximating the inverse fourth root of the positive conditional variance, then use the tilted log estimates R10 (200)–(201) on the undeleted factors. The harmonic time mass is bounded. The deletion average is bounded by the sum against $\alpha_S$. Almost surely the deleted prime reciprocals sum to a finite number. The genuine variance coefficient one on the primes left in the limit is exactly what the tilted calculation uses. It gives the vanishing of the integral of the square root in (218) as B increases. This proves (113) for these shapes. The Bessel shapes and their fixed derivatives follow by the unit-interval large-sieve tail argument of R10 §1.73, with (100).

We need two further forms of the argument.

* The same conclusion holds for $\sum_{1\le j\le4L}|V^d_\psi(j/2-r)|/(j\log L)$ for each fixed real r. For nonnegative shifts of the wave argument, use one derivative and integrals over intervals of length one about the sample points. The weights are comparable after omitting bounded endpoint ranges. Bounded endpoint ranges cost $o(1)$ by (110) and (248). The same proof takes suprema over an additional displacement of size at most one using one more derivative. The sum is bounded in first mean by a fixed polynomial in $1+|r|$ for $|r|\le C\log L$, directly from (110) and (248).
* For limiting laws of the **common** b waves as in R10 (203), the conclusion (219) holds at the negative radial end after filtering. In (214) take any fixed number of separated shifts with ordinary rather than harmonic averaging, and use (114) for the main term. The exceptional ranges are disjoint by (215) at fixed log length, again by common coefficients. The proof of (216)–(219) is unchanged, including the order of limits. In particular one applies the separated-shift bound to a subsequence defining the law, for which each fixed-shift bounded-compact reading has a limit. The second moments from (100) and the fixed-v bound of §1.37 give R10 (204) and justify the tails. The genuine direct part uses the original independent-phase first moment.

**Controls.** The coefficient cutoff $n=d b$ for a multiplier supported on the fixed primes gives the mixed coefficient $\sum_{dk=n}g_d b_k k^{-1/2}f(\log k-v)$ in (115). This really is a single list at fixed v. Changing just $b_q$ between two y values changes that list already at $n=q$ for $g_1=1$ and a nonzero shape there. With $a_*\to\infty$ and $b_*-a_*$ fixed the first term of (115) need not tend to zero. These are two separate reasons for the quantifiers of (99).

### 1.39 What has to be paid at the terminal frequencies

**PROVED-FULL [implication | unchecked | class].** Use the gluing (109) on the good rows of (107) admitting a fit. As in §1.18 take a smooth Fourier test with support strictly inside the smaller plateau, with frequency translated by a. Use the filter of R10 (160)–(162), with radial support $|v|\le B_0=C_0\log L$, kernel bounded by a fixed Schwartz majorant. In the integral of (84) of R10 insert the corresponding multiplier and use the two sides of (109). The archimedean factor outside $H_{c,\pm}$ is precisely the one in that formula, with conductor $Nm^2$. The sum on the rectangle is zero. The horizontal edges and the extensions of the vertical edges through heights $\pm L^2$ cost $o(1)$ by (107)–(109) and the exponential gap bound R10 (162), taking $C_0$ sufficiently large after all outer powers are fixed. Here $w_1 B_0=o(1)$.

At $\pm L^2$ move **outward before going to infinity**. We may take $|G_c(1/2+w\pm iL^2)|\le L^{3/2}$ throughout $w_1\le w\le5/4$ outside $o(X^2)$ rows. Use the value at $w_1$ and integrate the derivative as in (107) for the primes, with cost $O(\log L)$ in first mean. Higher powers cost $O(\log L)$ directly. The conjugate side uses the same heights. Thus the angular decay in R10 (85) absorbs even the exponential of this bound, all conductor factors and the growth of the filter. On $7/4$ and $-3/4$ use absolute convergence on the appropriate side and the same angular decay to extend to infinity. We have not assumed a uniform polynomial bound on the exponential of a finite Euler log at arbitrary height on a near-central line.

Expand $Q_\pm$ on the absolute sides. By the Mellin formula, exactly as for (51)–(52), the terms after exponentiating have the two respective readings
$$
             U^d_\psi(v+j/2),\qquad
                     V^d_\psi(j/2-v-a'_0/2)                                 \tag{116}
$$
up to unit phases. For the second the constant phase includes $\Omega_f e^{i(a+\tau)a'_0/2}=1+O(1/\log L)$. There is no demand that the full synthetic Euler exponential satisfy a functional equation. On the left we have explicitly used its reflected conjugate. The angular parity in passing to the Bessel wave converts $W_\psi$ to $(-1)^{e_\psi}W_\psi$. Interchanging series and integrals is valid on these absolute lines by the local bound for $d_{p^r,m}$ and the convergence of the log series of $Q_\pm$ there.

We bound the nonconstant terms. Use either sign of the coefficients in each of the following bounds.

1. Through $j\le 4L-3D_L/2$ the absolute log coefficients are bounded by $C/(j\log L)$ by (108). This deterministic list has bounded sum A. In its rth convolution power at index k, one index is at least $k/r$, so the coefficient is at most $C r^2 A^{r-1}/(k\log L)$. Thus its convolution exponential has constant one, bounded total sum, and coefficients $\ll 1/(k\log L)$ at $k\ge1$. Constants can depend on the fixed budgets and cutoffs. The terms with no higher log coefficient are negligible in logarithmic first mean by (113) and its discrete version. For the extra indices above $4L$ use superexponential decay beyond $2L$ in (248), with at most $O(1+|v|)$ exceptions at each v. On the direct side the decay is already in $v+j/2$ for positive argument. These estimates are dominated by a polynomial in $1+|v|$ throughout the filter range by §1.37, so first truncate v and then use Schwartz decay.
2. For $4L-3D_L/2<j\le4L+(\log L)/20$, (98) and (107) give a bound
$$
        |a'_{\pm j}|/j\ \le t_j+e_j,\qquad
        t_j=\frac{C}{(\log L+(4L-j)_+)^2},\qquad
        \sum e_j^2\ll_{H,H_1,f}\frac{D_L\sqrt{\log L}}{L}.                  \tag{117}
$$
Indeed convolve with the rapidly decreasing coefficients of f. The squared paid part uses Young. For the deterministic envelope one can lose a factor $O((1+|k|)^2)$ at displacement k. Beyond the upper endpoint of $E_l$ use the total variation bound and a distance $\gg\log L+(4L-j)_+$. Below its lower endpoint use distance $\gg D_L$. This proves (117) even for the changing row endpoints. The sum of $t_j$ tends to zero. For every fixed further nonnegative shift k in the index, all the corresponding wave values have bounded second moment in (116), uniformly for $|v|\le B_0$, also on taking suprema over displacements at most one. The $e_j$ part therefore costs in first mean at most
$$
                 O_{H,H_1,f}\big(D_L(\log L)^{1/4}/\sqrt L\big)=o(1)
$$
by Cauchy on the $O(D_L)$ indices before averaging. Sum k with the deterministic exponential majorant from part 1. No independence of $\nu$ and the short opposite wave has been used.
3. For all other log coefficients use $|a'_{\pm j}|/j\ll_{H,H_1,f}1$ beyond this range. Through index $7L$ after exponentiation there can be at most **one** log coefficient above the cutoff of part 1. For one beyond the upper cutoff of part 2, the sum over j at fixed v costs $O(1+|v|)$ by superexponential decay and (248). At fixed v it tends to zero by the growing gap $(\log L)/20$. The same conclusion holds with the extra k from part 1. Beyond index $7L$ the exponential coefficients are bounded by $\exp(j+C L)$ by evaluating the absolute series at $e^{-1}$. The pointwise Bessel tail at $j/2-2L-O(\log L)$ absorbs this. Thus all interchanges and truncations above have summable majorants.

The only surviving terms in (116) are the two constant ones. The phase error and the displacement $a'_0/2$ are negligible by (108), the derivative form of (110) and the Schwartz majorant. These estimates show that the filtered discrepancy vanishes in logarithmic first mean on the indicated rows. We can pass to the two **common** b waves at each fixed truncation by (112) and the direct compact comparison. The tails for d are controlled by (110) and the ordinary bound on the direct wave. For the common b waves after taking compact limits, the fixed-v bound in §1.37 suffices. Thus for any fixed U as above every limiting filtered reading on its plateau vanishes, in the sense of the capped first-mean argument of §1.9. In this last use the auxiliary exceptional mass in (107) can be decreased to zero by increasing $H_1$ after passing to a limsup. The support and test can be kept fixed while varying the radial cutoff constant.

**Boundary checks.** A log coefficient at $j=4L$ reaches a wave of length comparable to one at bounded v. It does not receive a small factor merely from having large index. At $j=4L+2A$ the length decreases by $e^{-A}$, giving the tail for $A\to\infty$. Reversing the sign in the second part of (116) would give a length of order $X^4$ at the first of these indices. One unrestricted coefficient of order one there would incur an order-one bound by this proof. Section 1.41 shows why relying on unmeasured coefficients to be small can fail.

### 1.40 The common coefficients transfer to the genuine Hecke labels

**PROVED-FULL [implication | unchecked | class].** We finish (99), specifying the dependence on R10. Write $\mathcal D^b$ for a limiting discrepancy of the common b waves, with the twisted phases determined in (95). We use R10 (146)–(148), (169)–(196), (203)–(204) and the harmonic arguments of §§1.38–39. In particular the geometric projection, rational-translation bound R10 (191) and Hecke transfer here are paper inputs from that unchecked report. None of R10's positive-proportion conclusions for a **fixed** input are invoked for the changing arrays.

**Laws.** Use probability weights up to the same fixed total normalization as R10 (203), and adjoin the finite-label phases, parity and the positive weights there. The compact smooth wave laws are tight by (100), the ordinary wave sieve and the divisor bounds. All moments of each fixed totient weight remain bounded. Local phase marginal identities are unchanged, being independent of the coefficient lists. The estimates R10 (204) hold in these limits by §§1.37–38, with the same estimates for fixed derivatives on compact sets of angles. At the negative radial end (219) holds by §1.38. In particular no limiting radial frequency support has an isolated point almost surely, by the countable-filter argument of §1.32. All these assertions apply to any fixed countable dense set of angles.

For a fixed H include the indicator of success in (97)–(98) with all the measure requirements of §1.33. In the limiting law on this event the radial frequency support in $a+I$ has at most $\lfloor H\rfloor$ points. Indeed among $\lfloor H\rfloor+1$ subintervals with disjoint closures, for every successful row some one has no negative position. Use fixed smaller plateaux and take the minimum of the corresponding capped readings. Section 1.39 gives zero in the limit. Vary through a countable dense family of tests as in §1.9. Thus the support is **empty** in $a+I$ on this event. This uses the indicator only after selecting the common b for all rows.

**The opposite cusp.** Suppose one limiting law has zero discrepancy readings on (185) for all translates of a fixed nonzero smooth Fourier test supported inside $a+I$, at the dense angles. We prove that matching and full transfer of its filtered norm are necessary. Take the further joint subsequences of R10 §§1.55–63, using the same b for every shifted block, even when the lower endpoint moves out of the original block. For each fixed positive integer J the endpoint changes in R10 (203) cost $O_J(1/\log(Y/Z))$ in total mass, so the wave and phase marginal agrees with that for $J=1$. The original hypothesis on the readings is sufficient for the masked fixed-label identity R10 (172) there
* Insert the waves with coefficients b in R10 (146), including $b_{r/l}$ in the imprimitive operator. The identity is **algebraic**, since $b_{p^j}=\Delta(p)^j\overline{b_{p^j}}$ for good primes, including at every auxiliary prime. The primitive Gauss phase uses the prescribed root, conductor and determinant. It does not require a functional equation for the auxiliary product. For each fixed J all the divisor labels of J are eventually genuine. The uniform absolute bounds for large J use just $|b_n|\le d_2(n)$.
* Use R10 (171) and the mask R10 (186) before taking limits. For fixed additive labels and J, the zero readings survive each fixed dilation by the hypothesis and continuity in radial shift and angle from R10 (204). They survive multiplication by the phase and totient factors by the fixed compact second moments and truncation, with the weighted bound of §1.37 for the filtered tails. The bounds of R10 (170) and the summation after R10 (171) still hold. Indeed $J^{-2+\epsilon}$ for fixed label range on compacts uses R10 (148), and $J^{-3/2+\epsilon}(1+|s|+\log(2D)+\log(2J))^2$ after the limits uses the weighted finite-label estimate of §1.37. The mask remains a bounded multiplier. Thus R10 (172) holds for every smooth mask supported in (185), with derivatives. We have used the **common** list to expand all the imprimitive sums before fixing J.
* In R10 (174), R10 (188)–(190) use the varying opposite cusp wave
$$
          W_b(u,t)=\varepsilon F_b^\vee(u+i e^{-t})
$$
and its two derivatives. Here $\varepsilon$ is the fixed base wave phase. The uniform bounded period means required to extract $H_R$ and its weak derivatives follow from (100). The unfolding R10 (175)–(177) has exactly the same Jacobian. On the direct side the compact wave and all fixed derivatives converge to the genuine $F$ since $P\to\infty$, by exponential decay. On the other side after extraction one has honest quotient sections $H_R$, uniformly bounded in norm and with zero constant part as in R10 (190). The latter follows from the zero period means and truncation at the cusp. No approximate group action of the finite Euler polynomials was assumed.
* Thus R10 (189) and R10 (193) hold in the conductor limit. The level-independent contraction in R10 (191) applies to the extracted sections, with the determinant fixed. For direct frequencies divisible by $\ell^r$ use R10 (194) on the genuine limit. For the tails in R10 (193) use R10 (170) just verified. Hence R10 (195) for the supported masks implies R10 (196) by the one-sided Fourier coefficient decay and Cauchy continuation there. This step matters for an arbitrary small product of open arcs. A conclusion merely for the unmasked sum would lose this information.

Use the angular derivative $j=0$ or 1 which retains the prescribed parity on the direct axis as in R10 (190). For nonzero radial filter K let $c_K>0$ be the genuine limiting direct squared norm R10 (179) on that axis, using this derivative, after parity projection. Let $H_{b,K}$ be the filtered section at $R=1$ from $H_1$ or $X_+ H_1$ as in R10 §§1.57, 1.63. With the opposite average $\mathbb E_Y$ of R10 (174), the chain is
$$
       c_K\ \le\ \|H_{b,K}\|_2^2
          \ \le\ \liminf\mathbb E_Y|W_{b,K}|^2
          \ \le\ \limsup\mathbb E_Y|W_{b,K}|^2
          \ \le\ c_K .                                                      \tag{118}
$$
Here $W_{b,K}$ means the convolution in t of $W_b$ or $e^{-t}\partial_u W_b$, **after** the indicated derivative. The first inequality is the box and projection argument of R10 (180), using R10 (196), since the direct limit is genuine. The second follows by weak projection and equidistribution against compact smooth tests. For the last, use Parseval over the integer number of periods $M/N$ in u and the upper bound (100) on the translated square measures against the nonnegative squared convolved Bessel shapes. Unit masses on log intervals are bounded uniformly, justifying the Schwartz tails. The reversed convolution has the same norm for the real axis shape, also after the scaled derivative. This proves the sharp upper bound without a convergence assumption on the high-prime variance. The Mellin transform giving $c_K$ is nonzero on the real frequency line, as in R10 (183).

All are equal. Hence R10 (184) holds with the varying $W_{b,K}$ and this one nonzero section. Apply each **fixed** Hecke correspondence as in (100) of R10 after the cusp switch of §1.58 there. For every fixed good prime $\ell\nmid M$, $b_\ell=a_\ell$ eventually and the recurrence at that prime holds on the entire series, also for terms with other large primes. Each slot change of the compact approximation error costs at most a fixed multiple of its mean square by the fixed density of the slot substitution. The $t$ endpoint error vanishes by the period bounds. The scaled horizontal derivative, when needed, commutes with the slots since the horizontal multiplier equals the height ratio. Thus the extracted nonzero section has all the genuine eigenvalues. By the same spectral argument and restoration as R10 §§1.27, 1.58 this gives matching. In particular if there is a uniform upper deficit in the last norm in (118), even this one-band vanishing is impossible.

**Uniformity in H.** The collection of limiting laws of the common b discrepancies, phases and parity is compact by the uniform bounds and diagonal extraction as in R10 §1.74. This collection allows all arrays and thresholds tending to infinity as specified. Take any one nonzero K as above. Expectations of capped readings at fixed translates and angles, multiplied by a continuous phase cutoff positive on (185) and zero elsewhere, are continuous on the collection by R10 (204) with uniform tails. Under nonmatching their positivity sets cover the collection by the preceding argument. A finite subcover and the positive minimum of the maximum of those expectations give a common positive lower mass for some nonzero reading on (185). The same holds on any subcollection with a fixed strict upper deficit in (118) along every generating subsequence. But on every success indicator event these readings vanish. Taking limits for each fixed H with that indicator proves (99), restoring the fixed factor of R10 (203). The minimum concerns the original laws without the indicator. Thus it need not deteriorate as the allowed number of bad positions increases.

**Controls.** For $j=1$ the two axis derivatives have opposite signs in cusp coordinates and identical squared norms. Inserting the unscaled derivative instead would give factors $1/p,p$ left over in the Hecke equation. For genuinely matched b with true labels equality of (118) follows from the genuine transformation law. A coherent all-zero large trace choice in §1.41 has strict loss even when all fixed Hecke equations eventually hold. This is why an upper bound independent of the normalization of $c_K$ would not suffice.

### 1.41 An explicit false positive if the terminal budget is omitted

**PROVED-FULL [counterexample | unchecked | class].** Keep **any** genuine input and take $Y=Z^2$, $P=(\log\log Z)^6$ enlarged past the bad primes. Use the genuine labels through P and trace zero at every prime above P, with the correct determinant, on the whole block. Such a pair of roots is $\{\alpha,-\alpha\}$ with $\alpha^2=-\Delta(p)$. In the binary determinant-one example even the local trace is in the actual group alphabet. No common Galois realization of this moving tail is claimed. This array satisfies (94). It has the following two properties simultaneously for each choice of R10 (185).
* On all but a vanishing fraction of rows the lower moments **and phase** (97) admit positive interior unit copies at bounded total variation per l. Even the measured moments themselves have a positive continuous representative on those rows.
* For this array, (98) prevents tightness of the budgets in (99). Indeed at the opposite cusp the last norm of (118) tends to zero. This exclusion concerns **all** possible fits for these labels.

To see the second property first, the full harmonic mass of the coefficients satisfies
$$
                        \sum_n |b_n|^2/n\ll\log(2P) .                        \tag{119}
$$
The prefix Euler product has this bound by genuine Chebotarev and the prime-power estimates. The remaining local sums are $(1-p^{-2})^{-1}$. Integrate the squared filtered Bessel shapes over t, using Parseval in u. The last expectation in (118) is $O_K(\log(2P)/\log(Y/Z))=o(1)$. This proves the exclusion by §1.40. A variant at each fixed B in (12) that uses just local trace, determinant and a growing **finite** prefix cannot identify the coefficient mass at the opposite cusp by those tests alone.

For the positive readings write $\theta_0^*(x)$ for the phase of (95) with only $p\le P$ retained, keeping **all** their powers without the cutoff. On $[-2,2]$ one has, deterministically,
$$
        {\theta_0^*}'(x)=l+O((\log l)^{C}),\qquad
     \partial_x^j(\theta_0^*(x)-lx)\ll_j (\log l)^{C_j}\quad(j\ge1).
$$
These follow by absolute summation at the prefix and the fixed gamma factor. Thus the phase is strictly increasing there eventually. Moreover on the dyadic rows
$$
 \|\theta_c-\theta_0^*\|_{C^1([-2,2])}=o(1/\log l)
                                       \quad\text{in probability}.         \tag{120}
$$
Indeed all omitted terms at $p>P$ are powers of exponent at least two. Apply the large sieve to the logarithm and its first two derivatives with the free cutoff parameter as in (107), then Sobolev on the compact x interval. The squared mean costs
$\ll\sum_{p>P,\,v\ge2}(v\log p+1)^4p^{-v}\ll (1+\log P)^4/P$
by summing even over integers. The very long powers of primes $\le P$ beyond the cutoff cost $O(\exp(-c' l))$ absolutely with these derivatives. This proves (120). In particular $gD_c$ is nonnegative with high probability, so the actual finite moment matrix of this density is positive semidefinite on every polynomial, before approximation.

Choose $\gamma_*\bmod 1$ by $-e^{2\pi i\gamma_*}=W_\psi$, and take
$$
                   \nu=\sum_{\theta_0^*(x)/\pi\in\mathbb Z+\gamma_*}
                                       g(x)\delta_x                           \tag{121}
$$
on the support of g. Its total variation is $O(l)$ and the inner weights are one. Write $\theta=\theta_0^*$ temporarily. Poisson summation after the change of variable $\theta/\pi$ gives the jth moment as the sum over $k\in\mathbb Z$ of
$$
        \int g(x)\frac{\theta'(x)}{\pi}
              \exp\big(i jx/2+2ik(\theta(x)-\pi\gamma_*)\big)\,dx .           \tag{122}
$$
The constant term is the moment for the small-prime density. For $0\le j\le n_l$, the linear frequency $j/2+2kl$ for $k\ne0$ has modulus $\gg |k|D_l$. Using repeated integration by parts in the **full phase** gives total $O_A(l^{-A})$ for each A. More explicitly, the first derivative has the same lower bound since the correction is polylogarithmic, each higher derivative costs $O_j(|k|(\log l)^{C_j})$, and the amplitude and its fixed derivatives cost $O_j(l(\log l)^{C_j})$. Each application of the inverse phase derivative and differentiation gains at least $1/(|k|D_l)$ up to fixed log powers. Sum after sufficiently many integrations. This proves the moment assertion by (120).

For the phase put
$$
     B(x)=\pi\left(\left\lfloor\theta(x)/\pi-\gamma_*\right\rfloor
                             -\theta(x)/\pi+\gamma_*+1/2\right).
$$
Its distributional derivative on $(-1,1)$ is $\pi\nu-\theta'(x)dx$. Integrate by parts using $h f_0$. For the $\theta$ reading of (97) the exponent before division by $W_\psi$ is equivalent modulo $2\pi$ to
$$
           2\theta(0)+2B(0)
                           -\frac1\pi\int(f_0/2+h f_0')B\,dx .
$$
Use either one-sided value if necessary. The integral is $o(1/\log l)$ by the mean-zero saw Fourier series in $\theta/\pi-\gamma_*$ and the same integrations by parts, or by one integration against its bounded periodic primitive. The first two terms give exactly $-e^{2\pi i\gamma_*}$ after exponentiation. Now use (120) again. The root sign in (121) is essential.

One can see the failure directly on this particular representative. In the band $E_l$ only $k=-1$ can contribute in (122) up to $O_A(l^{-A})$. Its squared coefficient sum there is
$$
                       \left(\frac4\pi\int g^2+o(1)\right)l^2               \tag{123}
$$
in probability. Indeed Parseval on the $4\pi$ period gives this asymptotic for all j. The sum with the extra factor $(j/2-2l)^2$ costs $O(l^2(1+\log P)^2)$ in dyadic first mean. Differentiate the amplitude after removing the linear phase, using $\theta'=l+O((\log l)^C)$ and the large sieve for the prime part of $\theta'-l$ with squared coefficient sum $O((1+\log P)^2)$. The higher powers in this derivative cost $O(1+\log P)$ absolutely and $\theta''$ has the deterministic polylogarithmic bound. Outside $E_l$ the extra factor is $\gg(\log l)^2$, and $\log P=o(\log l)$. This proves (123). The allowed squared energy in (98), including the squared envelope, is $o(l^2)$. Thus an actual harmonic of the integer grid is present exactly where a positive representative with the right total mass and reflected phase can hide it from (97).

**Boundary control.** For the exactly linear phase $\theta(x)=l x$ on a full $4\pi$ period with $4l$ integral, a uniform grid of $4l$ points has zero readings at $1,\ldots,4l-1$, and modulus $4l$ at $4l$. Rotating it sets the phase without reducing that modulus. Formula (123) is a localized, weighted and prime-perturbed version of this endpoint. The example leaves the true large-prime arithmetic and the original genuine Toeplitz tightness question open.

### 1.42 Recovering the coefficients carried by the unknown labels

**PROVED-FULL [implication | unchecked | class].** There is also a rigidity assertion on the other side of this example. Suppose the minimum budgets in (97)–(98) are tight on one sequence for one coherent choice of traces per block as in §1.33. Then
$$
       \frac1{\log(Y/Z)}\sum_{Z^2\le n\le Y^2}
                               \frac{|a_n-b_n|^2}{n}\ \longrightarrow 0,
             \qquad
       \boxed{\quad\sum_{p\le Y^2}\frac{|a_p-b_p|^2}{p}\longrightarrow0.\quad} \tag{124}
$$
Here for primes above (96) at the upper endpoint use any admissible extension. In particular two successful coherent lifts must agree asymptotically in this *signed* norm. The assertion does not require that their signs agree at every individual large prime. No general auxiliary strong multiplicity-one theorem is used.

We first prove the coefficient statement. Along any subsequence extract the laws of §1.40, including the success indicators at all positive integer budgets by diagonalization. For each indicator the readings inside $a+I$ vanish on success. The weighted mass of failure tends to zero as the budget increases by tightness. Thus on (185) every fixed reading used in §1.40 vanishes almost surely. We have matching and equality (118) for a fixed nonzero filter K. In particular the **genuine** wave has its exact transformation law. Here we use the local restoration to entire twists and the finite-list argument at the original level from R10 §§1.23–27. Equivalently the genuine b choice has identically zero radial discrepancies by shifting its entire completed twists. Use simultaneous weak projections in R10 (174) for these two waves on the same subsequence.

The two filtered sections on the right of (118) agree. Here is a detail that rules out a hidden component of the same length with a different direction. Take the fixed angle interval J in R10 (193) about $\pi/2$ and the boxes $t\in[A,A+1]$ as there. For each choice of coefficients the projection to the indicated parity and the finite frequencies $1\le |k|\le D_A$ of the filtered opposite section differs in norm by $o(1)$ from the *same* projected genuine direct vector, by R10 (196). The direct squared norm tends to a continuous angular average $c(J)$ with limit $c_K$ as J shrinks. Use first a **fixed** truncation of the radial integral on the quotient section. By the box domination and horocycle equidistribution in R10 (181), the full squared norm of that truncation on the boxes tends to the angular average of the truncated section's quotient norm squared. This applies also to the difference of the two sections. On the projected coordinates, as the truncation grows, the limsup norm of the discarded tail tends to zero by the argument of R10 (193), using R10 (170) for the very remote part and R10 (181) for the rest. On the quotient the truncation converges in norm by unitarity. Thus, denoting the two angular mean squared quotient norms by $c_a(J),c_b(J)$ in this paragraph, the difference of the selected filtered sections has angular root mean square norm at most
$$
                      \sqrt{c_a(J)-c(J)}+\sqrt{c_b(J)-c(J)} .
$$
Indeed for each fixed truncation use the orthogonal complement of the finite parity projection on the box and Pythagoras, then take the indicated limits. This reasoning never evaluates an arbitrary $L^2$ function on a single specified horocycle. Both expressions under the square roots tend to zero by continuity and (118). This proves the equality of the axis sections, including the scaled derivative version.

Apply the norm identity (184) of R10 to both sequences with the **same** compact smooth approximants to that section. The triangle inequality gives
$$
                       \mathbb E_Y|W_{b,K}-W_{a,K}|^2\to0 .                  \tag{125}
$$
Parseval in u makes the left side an average on $2\log Z\le t\le 2\log Y$ of a sum of nonnegative terms proportional to
$$
                \frac{|b_n-a_n|^2}{n}|q_K(\log n-t)|^2
$$
with the corresponding nonzero convolved Bessel shape from (118). Take a fixed central interval of its argument with positive squared integral. The sum in (124) follows after dropping fixed endpoint ranges and then restoring them by (100) at cost $O(1/\log(Y/Z))$. This works on a further subsequence of every subsequence. In particular tightness forces the conclusion along the original sequence.

**Why the second assertion is different.** At the scale of the first assertion, even the *entire* prime contribution is negligible per unit log length, by the uniform bound and Chebyshev. Restricting that assertion to primes would lose all information. What recovers the signed prime labels is multiplicativity, the real inner product at **every** coefficient, and saturation on a terminal log interval. The next proof uses only these features and the norm bounds.

**Norm controls.** In a two-dimensional real space the projection to the first coordinate sends both $(1,1)$ and $(1,-1)$ to 1. The conclusion of equality requires that the projected squared norm exhaust the available upper bound, as in (118). With upper bound one both vectors would have to be $(1,0)$. This is also the reason for the absolute normalization of the upper bound in (100).

### 1.43 A terminal interval determines the real prime signs in harmonic mean

**PROVED-FULL [theorem | unchecked | class].** In the arithmetic setting of (94) and (100) it suffices for the prime conclusion in (124) to know
$$
             \sum_{e^T\le n<e^{T+1}}\frac{|a_n-b_n|^2}{n}=o(1)
                                \quad\text{for one }T\sim2\log Y .           \tag{126}
$$
The first part of (124) supplies such an interval by averaging over the last small fraction of the log block, letting this fraction go to zero sufficiently slowly that its length still tends to infinity and absorbs the mean error. In this subsection (126) itself is a sufficient hypothesis, independent of any contour or limiting law.

Write $h_n=a_n\overline{b_n}$. These numbers are **real** because at good primes both lists obey $a_{p^j}=\Delta(p)^j\overline{a_{p^j}}$ with the same determinant, and the bad factors are common. The list is multiplicative. Define real measures on the nonnegative log axis
$$
   A=\sum_{n\ge1}\frac{h_n}{c_a n}\delta_{\log n},\qquad
   B=\sum_p\frac{h_p\log p}{p}\delta_{\log p}.
$$
By Cauchy and (100) the absolute mass of A on $[r,r+d)$ is at most $d+o(1)$ for each fixed $d>0$ as $P,r\to\infty$. For B use Cauchy and partial summation of (94) and the prime theorem for $|a_p|^2$ on the same log interval, subdividing at P and into ratios at most two. Its absolute mass satisfies the identical upper estimate. Unit masses are uniformly bounded at all heights. With
$$
        F(r)=A([r,r+1)),\qquad G(r)=\epsilon^{-1} B([r,r+\epsilon)),
$$
we have $F(T)\to1$ by (126) and the genuine coefficient asymptotic. We claim that for some $\epsilon\to0$ sufficiently slowly,
$$
        \sup_{0\le r\le T}
        \left| rF(r)-\int_0^r F(t)G(r-t)\,dt\right|=o(T).                   \tag{127}
$$

Indeed on any unit interval the measure $x\,dA(x)$ differs from $A*B$ in total variation by $O(1)$, where convolution is now ordinary addition of log arguments. Expand $\log n$ by exact prime powers. The powers of exponent $j\ge2$ have cost bounded by a constant times $\sum_{p,j\ge2}(j+1)^2 j\log p/p^j<\infty$ by the unit bounds on the cofactor. When dropping the coprimality restriction after extracting a single prime, group the cofactor by its exact power of that prime. The same convergent bound, with at most one extra fixed polynomial in j, covers the resulting terms. This proves the comparison, including signs. The integral in (127), if extended over all t, is exactly
$$
                     \epsilon^{-1}\int_0^\epsilon
                                (A*B)([r+x,r+x+1))\,dx .
$$
This follows by Fubini with the two interval kernels. The omitted ends $t<0$ and $t>r$ cost $O_\epsilon(1)$ by the support and uniform unit bounds. Replace the convolution measure by $x\,dA(x)$ in this smoothed formula. Moving the endpoints back costs at most $r(2\epsilon+o(1))+O(1)$ at large r by the fixed-length upper bounds. For bounded r the cost is bounded at fixed $\epsilon$. Thus one may let $\epsilon$ tend to zero sufficiently slowly along the arrays. Arrange also
$$
       \int_0^T (|F|-1)_+ + (|G|-1)_+\,dr=o(T),
$$
where both summands are integrated. For fixed $\epsilon$ this follows from the same interval upper bounds, then use the same diagonal choice. Both F and G may now be clipped to $[-1,1]$ on the convolution side at cost $o(T)$ uniformly, clipping G first and using the uniform bound for F.

At $r=T$ this clipped convolution is $(1-o(1))T$. Hence each clipped function has absolute value tending to one in normalized first mean. Use their signs $f(t),g(t)$ after rescaling the argument by T to $[0,1]$, with either choice at zero. Replacement by signs has $o(1)$ cost in scaled $L^1$, including after clipping and unscaling in (127). In particular
$$
    \int_0^1 f(u)g(1-u)\,du\to1,\qquad
    \int_0^1\left|r f(r)-\int_0^r f(u)g(r-u)\,du\right|dr=o(1).
$$
Because the functions take only the values $\pm1$, outside a set of area $o(1)$ on the triangle $u,v>0,\ u+v<1$,
$$
                             f(u+v)=f(u)g(v).                               \tag{128}
$$
In fact twice the exceptional area is the last integral. Swapping u and v shows $f(u)g(u)=f(v)g(v)$ there up to the same error. Thus $f=c g$ up to $o(1)$ in measure for some sign c possibly depending on the array. To see this pair the interval $(0,1-\delta)$ with $(0,\delta)$ and choose one good second coordinate, then take $\delta\downarrow0$ slowly. It follows that $g(u+v)=g(u)g(v)$ up to $o(1)$ area. In passing from one-variable errors to the sum coordinate use its bounded density.

There is no need to infer anything from a null diagonal. For $0<r<s<1/2$, apply this approximate identity to the three pairs $(s+r,s-r)$, $(s,r)$, $(s-r,r)$. Each linear change has nonzero determinant. Thus except for area $o(1)$,
$$
               g(2s)=g(s+r)g(s-r)=g(s)g(r)g(s-r)=g(s)^2=1 .                 \tag{129}
$$
Integrate in r and then discard arbitrarily small s. This proves $g\to1$ in measure. The terminal convolution forces $c=1$ eventually. In particular
$$
          \sum_{n\le e^T} h_n/n\sim c_a T,\qquad
                   \sum_{n\le e^T}|a_n-b_n|^2/n=o(T).                      \tag{130}
$$
For the first statement integrate F, paying bounded endpoint masses. For the second use (100) and partial summation.

Finally fix C large and put $s=1+C/T$. Denote the Dirichlet series for the three lists $h_n,|a_n|^2,|b_n|^2$ by $L_h,L_a,L_b$. By (130) and Cauchy the initial sums through $e^T$ for all three at s differ by $o_C(T)$. By (100) the tails cost $O(e^{-C}T/C)$ for fixed C as $T\to\infty$, with an absolute implied constant for the fixed input, by summing unit intervals. Since $L_a(s)\sim c_a T/C$ this gives
$$
       \log\frac{L_h(s)}{\sqrt{L_a(s)L_b(s)}}
              =O(e^{-C})+o_C(1)
              =-\frac12\sum_{p>P}\frac{|a_p-b_p|^2}{p^s}+O(1/P).           \tag{131}
$$
The last equality uses the real Euler logarithm. All small factors are common, all remaining first-power coefficients are bounded, and localized errors sum absolutely. For $p\le e^{(1-\delta)T}$ the limsup harmonic distance is thus $O(e^{-\delta C})$. Let C tend to infinity at fixed $\delta>0$. The omitted portion up to $Y^2$ costs $O(-\log(1-\delta))+o(1)$ by the prime harmonic sum and the trace bound. Let $\delta\downarrow0$. This proves (124).

**Sharp sign guard.** One cannot replace the same-determinant reality in this argument by the two squared norms. For a nontrivial test use $b_n=a_n n^{2\pi i/T}$, temporarily without the genuine-prefix condition. This has exactly the same squared coefficients and satisfies (126) with error $O(T^{-2})$, but the prime sum on $e^{T/4}<p<e^{T/2}$ stays bounded below by Chebotarev. To keep the prefix as well set the phase to one on all $p\le P$, extending multiplicatively, with $\log P=o(T)$. At a typical n in (126) the expected log of its P-smooth part against $|a_n|^2/n$ is $O(1+\log P)$, by the prime-power expansion and the bounded unit-interval mass of the coprime remainder. Thus the changed list still passes (126) by $|1-e^{ix}|^2\ll|x|$. It changes the determinants at high primes. On real signs the three maps of (129) have determinant magnitudes $2,1,1$ and retain the assertion even when an exact diagonal has been removed. The genuine common list passes all the hypotheses. Flipping both genuine roots at every $e^{T/4}<p<e^{T/2}$ preserves the determinant and the squared norms, yet violates the conclusion and hence cannot pass (126). These are distinct tests of phase and norm.

### 1.44 Keeping the sign of the missing prime range

**PROVED-FULL [implication | unchecked | class].** The square root in the gap (96) is a loss from Cauchy in (117). One can go substantially farther by retaining the **signed** interaction of a candidate with a short Dirichlet polynomial. There is a fixed-power consequence in §1.47. This extension uses the same dependencies as (99). It also shows what short arithmetic data to pair with the frequencies of a proposed representative.

Use fixed dyads $X=2^j\le m<2X$, $L=\log X$. Choose a width D on each dyad satisfying
$$
            \sqrt L/\log L\le D\le L/100,\qquad D/L\to0.                    \tag{132}
$$
The limit condition need only hold uniformly on the dyads meeting the chosen blocks. Use the same common b and (94). In (95)–(97) **now** take $c=D/4,\ n_l=\lfloor4L-D\rfloor$, replacing $D_l$ in the construction, and retain the budget, integrality, sign constraint and reflected phase exactly as before. We replace (98) by a signed test. Its only coefficient inputs are the data already available through $m^2 e^{-D/4}$. In particular it applies with no unknowns to the genuine array through that cutoff. The allowable loss from exponent two can tend to zero arbitrarily slowly.

Let $\phi$ be a fixed smooth nonnegative function supported inside $(-1,1)$ with $\sum_{r\in\mathbb Z}\phi(x-r)=1$. Take a smooth bump positive on $[-1/2,1/2]$ and divide by its periodization. Define
$$
 \begin{split}
      J &= \{j\in\mathbb Z: 4L-3D/2<j\le4L+(\log L)/20\},\\
      \sigma_s&=\nu_s-\int e^{isx/2}g(x)D_c(x)\,dx,\qquad
      x_{nj}=\log n-2l+j/2,\\
      B(h,t,r)&=
       \sum_{j\in J}\frac{e^{-iaj/2}}j\,\sigma_{h-j}
           \sum_{n\le X^{1/4}}\frac{\overline{b_n\psi(n)}}{\sqrt n}
               \phi(x_{nj}-r)e^{i\pi t(x_{nj}-r)/2}.
 \end{split}                                                               \tag{133}
$$
Here $h,t,r$ are integers with $|h|,|t|\le L$, $-2L\le r\le(\log L)^2$. The real coefficient variable a is the centre. In particular $B$ uses the **conjugate** short labels. Take one scalar bound
$$
 \begin{split}
    \omega_L(r)&=(1+|r|)^{-8}+
                     \frac{\mathbf1_{r<0}}{(1+|r|)\log L},\\
    \mathfrak B&=\sum_{h,t,r}
          \frac{\omega_L(r)|B(h,t,r)|}{(1+|h|)^{12}(1+|t|)^{12}}
               \ \le\ \frac{H}{1+\log(L/D)} .                              \tag{134}
 \end{split}
$$
The number of terms used to evaluate this bound can exceed $O(L)$. Only $O(L)$ different moments of the candidate and of $gD_c$ are needed, through $6L$ in absolute value, and the additional short sums require no new prime powers. The exterior atom reduction still works with this enlarged moment list. The signed sum in (133) is taken **before** modulus in (134). No sign is imposed on an unobserved prime.

Then (99) holds for the modified problem and the same conclusions including (124) follow. Under a match and location the genuine choice passes on a set of full limiting mass at some fixed H, with no negative positions. As before this is a test for a genuine irreducible scalar-at-infinity doublet. The negative-index estimate for the virtual input (17) does not conflict with it.

**A small arithmetic control.** The two factorizations $35=7\cdot5=5\cdot7$ give identical $\overline{\psi(p)}\overline{\psi(n)}$, whereas in general they have different $\overline{\psi(p)}\psi(n)$. Take modulus 13 and send 2 to a primitive twelfth root. Indeed $7=2^{11},5=2^9$ modulo 13. In (133)'s large-prime range only one such factorization is possible because $p$ exceeds the square root of the product. At the normalizing endpoint $j=4l$, $n=1$ gives $x_{nj}=0$ and can contribute at $r=0$. An extra index displacement $k$ moves the effective shape by $+k/2$, so a bound only at positive r would lose the negative r tail in (134).

### 1.45 The signed terminal estimate on genuine twists

**PROVED-FULL [theorem | unchecked | class], under location.** On the actual candidate $\nu=gD_\psi$ with the ordinate translated as in (104) and true coefficients in the measured ranges, the dyadic first mean satisfies
$$
               X^{-2}\sum_{X\le m<2X}\sum_\psi^* \mathfrak B
                     \ll (1+\log(L/D))^{-4}.                              \tag{135}
$$
Here keep the fixed exclusions of §1.1. This estimate is uniform over the entire interval of widths in (132), even without $D/L\to0$. The candidate can have either sign for this estimate. Take the genuine coefficients also in the short sum of (133). We prove (135) next.

For each $j,t,r$ the short sum has bounded second moment times $O((1+|t|)^2)$, by the large sieve, the unit log square mass and one derivative in the free parameter $m/X$. Its length is actually below $X^{1/16}$ since
$$
           \log n\le 3D/4+(\log L)^2+O(1).
$$
The cutoff $X^{1/4}$ is inactive. The second norm of $\sigma_s$ for **any** s is $O(L)$ by the unit counts and the first estimate of (107) in second norm. The latter second norm follows by Minkowski on the fixed interval. Thus $|h|>L/64$ contributes $O(L^{-8})$ to the weighted first mean, even using the $O(L)$ individual pairs in j without cancellation.

For the remaining h, express the genuine moments via the boundary log of §1.35 with a smooth cutoff at $2L+(\log L)/4$ and transition of width one. For $|h|\le(\log L)/8$ the omitted band against $g z^{h-j}$ costs
$$
                 \ll_A L(\log L+(4L-j)_+)^{-A}                             \tag{136}
$$
for arbitrary A by the proof after (104). For larger $|h|\le L/64$ first bound the indices $j>4L-4|h|-\log L$ by the crude second norms above, at total first cost $O((1+|t|)(|h|+\log L))$ at that h, t and r. On the other indices (136) holds again. Both errors in (134) cost $O((\log L)^{-6})$ in first mean by summing the weights, including $\sum_r\omega_L(r)=O(1)$. Thus we may restrict J correspondingly when $|h|>(\log L)/8$.

Subtracting $gD_c$ leaves only a smooth difference of Euler cutoffs supported between $2l-D/4-1$ and $2L+(\log L)/4$. All archimedean terms cancel. Prime powers of exponent $\ge2$ there cost $O(X^{-c_0})$ for some $c_0>0$ in second norm, uniformly per frequency. Indeed the sum of their squared weights $(\log p)^2/p^v$ is $O(X^{-c_1})$ by extracting a small power first, and the large sieve costs at most $O(L^{1/4})$ on squares of norms. A free cutoff derivative has the same estimate. This also covers fixed bad primes. The first prime with the wrong Fourier sign has multiplier $O_A(L^{-A})$ from g, since $j-h$ is large and positive. The same sieve bounds that error after summation. For the term with the other sign the trace and twist are **conjugated**, giving $\overline{a_p\psi(p)}$ times
$$
       -\frac{\log p}{2\pi\sqrt p}e^{ia\log p}
                    \widehat g\big((j-h)/2-\log p\big)
$$
times the difference of cutoffs. These phases follow directly by integrating $e^{i(a+x)\log p}z^{h-j}g(x)$.

The portion $p>X^2$ through the upper cutoff costs $O((1+|t|)L^{-3/8}\log L)$ in first mean at fixed h, t, r. Indeed per unit log interval of p the squared coefficient sum including $1/j$ is $O(1/L)$ by Chebyshev, the long sieve loss is $O(L^{1/4})$ in the square, and the transform gives summable decay in the displacement of j from the interval. Pair with the short sum by Cauchy and sum these $O(\log L)$ intervals. In the portion $p\le X^2$, group by the integer
$$
                     o=\lfloor\log p-(j-h)/2\rfloor.
$$
Terms $|o|>L/64$ are negligible by the same transform decay. For a fixed remaining o every p uses at most three j. After removing constants the summands are now of the form
$$
  \frac{\overline{a_p a_n\psi(p n)}}{\sqrt{p n}}\,
                A_{p,j}(m/X)\,
          \phi(x_{nj}-r)e^{i\pi t(x_{nj}-r)/2},
       \quad |A_{p,j}|+|A_{p,j}'|\ll_A (1+|o|)^{-A}.                        \tag{137}
$$
The factor $(\log p)/j$ is bounded. The cutoff derivative is bounded as well. Define $R=r-h/2+o$. We have
$$
         p n\asymp X^2 e^R,\qquad p>X^{19/10}.
$$
We will bound the first mean of the sum (137), **apart from**
$C_A (1+|t|)^2 (1+|o|)^{-A}$, by
$$
    \ll \sqrt{D/L}\sqrt{1+e^R},\qquad
    \text{and for }R>0\text{ also by }\ll (1+R)^2.                         \tag{138}
$$

For the first bound each integer product determines p uniquely since $n<X^{1/16}$. At each p and j the n sum of squared coefficients after removing the p weight is bounded by the unit log mass. The sum of $1/p$ on this p range is $O(D/L)$ by Chebyshev. The same statements hold with a free parameter derivative at the indicated t cost. Apply the ordinary large sieve to the product. This is the gain from retaining the sign inside (133).

Here are details of the second bound, where $R$ can grow but is $<L/25$ for large X. Use dyadic endpoints $P_0\asymp e^{2R}$ above all bad primes and $P_1$ as in §1.37 with v replaced by R, using $P_1\asymp X^{1/5}$ for $R>(\log L)/20$. In particular $P_0<P_1$ eventually, choosing the constants in the small-R range as there. On **n alone** use the first occupied block $[P,2P)$ in $[P_0,P_1)$ as in (158) of R10. The squared coefficient error from repeats in the product list costs $O(1/P_0)$. For each p and j use the proof of R10 (158) on the unit log interval of n, with $1/n$ included by its upper bound there, and then sum $1/p$. The prime p remains unique. The resulting cost is $O(\sqrt{(1+e^R)/P_0})$. For the no-hit part at small R, the sieve (103) if the n length exceeds $P_1$ gives the expected saving, but n can be **shorter** than $P_1$. We give one treatment of the no-hit part valid for all R just below.

In the occupied sum write $n=q b$ with q prime in the chosen block. Group the second polynomial by the integer $p b$. Smoothly separate q from the bump by Fourier inversion in $\log(q/P)$, first inserting a smooth function there equal to one on this dyad. For each p, j keep b in a fixed enlarged unit log interval for $q b$, determined by $P,X,j,r$ and independent of $m/X$ and q, since $1\le m/X\le2$. Thus the integrated multipliers are bounded uniformly in $p,b,j$ after paying the displayed t cost. Explicitly, the transform of the translated bump with the smooth dyadic cutoff is $O_A((1+|\xi-\pi t/2|)^{-A})$, with a further $O(1+|t|)$ for the free parameter derivative. One may also use an enlarged fixed interval and the transform of the bump alone. The denominator $1+\omega_P(b)$ and all earlier-prime exclusions stay on b. Since $b<X^{1/8}$ on these enlarged intervals, p is still unique. The two squared coefficient sums are bounded respectively by
$$
              O(1/\log P),\qquad O(\log P_0/\log P).
$$
For the second, when the b length exceeds P use (103), then sum $1/p$ as above. When b is shorter, replace the second bound by
$O(\min(1,\log P_0/\log\max(2,B'))) $ **per p after removing $1/p$**, with $B'$ the b scale. To retain the displayed bound after summation, use the following detail. For fixed P, h, o, r the scale is $B'\asymp X^2e^R/(pP)$. On each unit interval of $\log B'$ the p weights sum to $O(1/L)$ by Chebyshev. Summing below P costs
$$
             \ll \frac{\log P_0}{L}\big(1+\log\log(3P)\big).
$$
For large P this estimate alone can lose a logarithm. The refinement in the next paragraph avoids this loss. The two-sieve Cauchy cost with the displayed squared sums would be
$\ll \sqrt{\log P_0}\sqrt{1+e^R/P}/\log P$, whose sum up to $P_1$ is $O((1+R)^2)$.

For the part with $B'<P$ make the split **before choosing q**. In the first occupied block isolate the case where the entire n scale is $<C P^2$ with C a fixed sufficiently large constant, taking for that scale $X^2e^{r-j/2}$ before the bounded dyad changes. Treat this case together with the no-hit part using the original p and n polynomials and no extraction. For each fixed p log cell there are $O(1)$ possible j for this o and a single n scale $N'$ up to constants. The condition on the first block implies n avoids all primes from $P_0$ up to a constant times $\min(P_1,\sqrt{N'})$, by the definition of that block. The resulting two-sieve estimate for this cell is therefore
$$
      \ll L^{-1/2}
       \min\left(1,\sqrt{\frac{\log P_0}
                     {\log\max(2,\min(P_1,\sqrt{N'}))}}\right).              \tag{139}
$$
Indeed group by j, with the range of possible first blocks in this short case simply a restriction on n depending on j. The p and n sums separate in (137) for that j. In the remaining extracted part $B'\ge P$ by construction, so the preceding displayed squared sums apply without loss.

For large R, $P_1\asymp X^{1/5}$ and $N'<X^{1/16}$ on the contributing scales. Summing (139) over n scales with bounded overlap costs $O(\sqrt{\log P_0})$ by summing inverse square roots. For small R use (139) only through $N'\le C'P_1^2$ with C' a sufficiently large constant, at cost $O(\sqrt{\log P_0})$ by the same bound. On the rest only the original no-hit part remains, with $N'\ge P_1$, so (103) and the product sieve give $O(\sqrt{(1+e^R)\log P_0/\log P_1})$. All partitions by n scale here are on the fixed j scale, and the original support bound $n\le X^{1/4}$ never cuts an active bump. This proves (138).

Finally put $Q_0=\log(L/D)$. For $R\le Q_0/2$ the first estimate of (138) is $O(e^{-Q_0/4})$. For larger R use the second estimate, observing that $r_++|h|+|o|\ge Q_0/2$. The weight in (134), the t cost and the rapid o decay then sum to $O((1+Q_0)^{-4})$, because the sixth moment of $r_+$ and the sixth absolute moments of h and o in these weights are bounded. The negative-r weights have bounded sum. The preceding errors are smaller since $Q_0\le\log L$. This proves (135).

**Controls.** With $n=1$ the p sum pays only its own weight. When $n=q$ is a prime in a very large first block, the cofactor is one, so estimating its unsieved reciprocal square mass by $O(\log P_0/\log P)$ can be false. This explains the split at $C P^2$. With $n=q_1 q_2$ two distinct primes in one block, the two copies each have denominator two. If n is a square the simple-prime identity need not be correct, which is why repeats were charged separately.

### 1.46 Transferring the signed test through the two exponentials

**PROVED-FULL [implication | unchecked | class].** We prove the sufficiency assertion in §1.44. The argument of (107)–(109) applies with the new D. Only the first integral and the second line of (107) are needed. For the individual log bounds in (108) use $|j|\le4L-3D/2$. The separation from the last moment in (97) is $\ge D/2-O(1)$, and the basis for the phase calculation is unchanged. The required positivity is still only on the chosen smaller plateau.

The proof of (110)–(112) works with $Q=X^2e^{-D/2}$. Indeed $Q^2>X^{2+1/16}$ and the prime powers above Q are still unique as exact factors in that range. In (112) the loss in squared coefficients is now $O(D/L)$ uniformly for $W\le X^2 L^{C'}$, which tends to zero by (132). For (110) the single primes occurring in the modified coefficients all lie below $X^2$, exactly as required. Thus (113) and its discrete version follow for both waves. The period-mean calculations at the opposite cusp concern the common b only.

Keep parts 1 and 3 of the estimates after (116), changing the two cutoffs to the endpoints of J and including its integer points in part 2. The first cutoff still exceeds $7L/2$ so through index $7L$ at most one higher logarithmic coefficient occurs. The relevant **direct** terms with one coefficient from J are negligible by the superexponential decay in $j/2-|v|$. We detail the signed calculation on the other side.

For the remaining case the exponential coefficient is **linear in the selected high log coefficient** times a coefficient of index $k\ge0$ of the low exponential. It may be summed with all k through $7L$, ignoring the combined-index cutoff in this linear term at exponentially negligible cost as in part 3. The low coefficient is independent of j, with a deterministic majorant
$$
                  C\left(\mathbf1_{k=0}+
                       \frac{\mathbf1_{k\ge1}}{k\log L}\right).
$$
The high coefficient with its centre phase is
$$
               -\frac{e^{-iaj/2}}j \sum_{h\in\mathbb Z} f_h \sigma_{h-j},
                      \qquad f(x)=\sum_h f_h e^{ihx/2}.
$$
Indeed (109) expands $Q_-(s-1/2-ia)$, so the centre phase has the displayed sign. Use the left argument in (116). Up to fixed scalars, unit factors independent of j and the same coefficient $\overline{d_{n,m}\psi(n)}/\sqrt n$, the opposite wave is given by a fixed Bessel shape
$$
                          q(x_{nj}+k/2-v-a'_0/2) .                          \tag{140}
$$
This follows directly by substituting $w_{Nm^2}Z'$ into R10 (82), with the fixed $N,Z'$ absorbed in the shape. It is a sum of at most two such terms. Angular and radial derivatives change the shapes but retain Schwartz decay, superexponential on the right and exponential times a polynomial on the left. Here $a'_0$ is from (108), in particular bounded. All terms with $n>X^{1/4}$ are negligible pointwise by the right tail and divisor bound even after summing j and k, since $j/2\ge2L-3D/4$ and $|v|\le C_0\log L$. Below this length $d_{n,m}=b_n$ **exactly**.

Insert $\sum_r\phi(x_{nj}-r)=1$ in (140). Below $r=-2L$ there is no contributing n for large L. Above $(\log L)^2$ the right tail makes the result negligible even with the crude sum of the absolute coefficient bounds through $X^{1/4}$. Indeed there the argument in (140) is $\ge(\log L)^2-O(\log L)$, and $\exp(-c\exp((\log L)^2/2))$ beats every fixed power of X. For each remaining r expand the shape as a function of $y=x_{nj}-r$ in a Fourier series of period four, using a smooth cutoff supported on $(-2,2)$ and equal to one on $[-1,1]$. The coefficient at t is bounded by
$$
              C_A(1+|t|)^{-A}(1+|r+k/2-v|)^{-A}.                           \tag{141}
$$
The actual coefficient can depend on the row through $a'_0$, but it is the **same for all j and n** in this sum. Together with the $f_h$ this gives exactly (133).

The cost of $|h|>L$ or $|t|>L$ tends to zero in first mean. Use $|\sigma_{h-j}|\ll L$ on the good rows, the first short-polynomial bound of §1.45 with (100) for b, rapid h decay and (141), even summing $O(L)$ values of j before saving any cancellation. For the retained indices, sum (141) against the low exponential majorant after integrating in v against the Schwartz bound for the radial kernel. The result is
$$
                           \ll (1+|t|)^{-12}\omega_L(r).                     \tag{142}
$$
Indeed the $k=0$ term has rapid decay in r, as does the rest for $r\ge0$ by the bounded sum of the majorant. For $r<0$ separate $k\asymp1+|r|$ with $k\ge1$, where the decaying translates in $r+k/2$ have bounded sum, and use rapid decay for the rest. All estimates hold for the fixed compact angle tests and their derivatives. Since $|f_h|\ll(1+|h|)^{-12}$, (134) now makes the **whole** remaining cost $o(1)$ for each fixed H. In particular (142) does not charge an $L^1$ norm of a different sequence of maximizing terminal indices on each twist.

This replaces (117) in the proof of §1.39. Section 1.40 and the uniqueness argument (124)–(131) are unaffected, proving sufficiency. For necessity take $\nu=gD_\psi$ with genuine coefficients in (133). On a match, (104)–(105) prove (97) with the new frequency gap. The variation condition holds at some fixed H and the negative count is zero. By (135) and Markov the excess over (134) has vanishing mass. This proves the two directions claimed in §1.44.

**Boundary checks.** For a single high and a single low formal variable A and B, the coefficient of $A B^k$ in $\exp(A+B)$ is $1/k!$. Omitting the permutations of A in the exponential series would incorrectly give $1/(k+1)!$. With two high factors the least index exceeds $7L$ here. At the lower endpoint $n=1$ and $j/2=2l$, the sign of k in (140) takes a large positive k into the superexponential tail. The reverse sign would exchange the two tails and put the harmonic weight on the wrong side.

### 1.47 A fixed-power statement and the order of the limits

**PROVED-FULL [equivalence | unchecked | class], with location for the forward direction and the transfer inputs for the converse.** There is a version of this result with a **fixed exponent strictly below two**. The size of the admissible saving here is ineffective. It concerns the signed representative problem (133)–(134), not the entries of the original Toeplitz matrix (12).

On every dyad put $D=\delta L$ with fixed $0<\delta<1/100$. Use the definitions of §§1.44–46 without requiring the limit in (132). Use the genuine labels, the indicated parity and any one of the fixed products (185). Only labels through $m^{2-\delta/5}$ occur eventually, since $L/l\to1$ uniformly on the dyad. Fix a **constant** H sufficiently large to pay the genuine variation bound. It is also permissible to require zero negative positions in I. Let $F_\delta(Z,Y)$ be the weighted failure fraction of (99), with the same normalization there, for the signed test at this fixed budget. Then for all sufficiently small fixed $\delta>0$,
$$
 \begin{array}{ll}
  \text{match}:&
     \displaystyle \limsup_{Z,Y/Z\to\infty} F_\delta(Z,Y)
                         <(1+\log(1/\delta))^{-1},\\[3pt]
  \text{no match}:&
     \displaystyle \liminf_{Z,Y/Z\to\infty} F_\delta(Z,Y)
                         >(1+\log(1/\delta))^{-1}.
 \end{array}                                                               \tag{143}
$$
The second conclusion also holds with the best coherent completion at each block for any prescribed growing authentic prefix. Here the failure fraction is optimized **after summing** the indicators, not separately for each twist. The first conclusion still uses the genuine assignment of the measured labels. The test may therefore use the genuine labels or solve the common completion problem.

Indeed the matched upper bound is $O_H((1+\log(1/\delta))^{-3})$ by (135) and the preceding necessity argument, summing dyadic estimates with the positive weights, including partial dyads. The unit-count bound for the actual variation can be fixed independently of $\delta$ from the Brauer list. For the other direction take the uniform constant $c_*>0$ in the version of (99) just proved. If along a sequence $\delta_i\downarrow0$ the liminf were $<c_*/2$, select one block for each i, with $Z_i,Y_i/Z_i\to\infty$ as rapidly as needed and failure below $3c_*/4$. In particular ensure $\delta_i L\ge\sqrt L/\log L$ everywhere in those blocks. These data obey (132), contradicting (99). This gives the lower bound $c_*/2$ simultaneously for all sufficiently small fixed $\delta$, which proves (143). A varying growing prefix in this contradiction must still tend to infinity on the chosen sequence, which one can ensure by the block selection. For optimization choose an assignment within $c_*/8$ of the relevant infimum, reducing the preliminary failure threshold if needed.

One can also formulate the result with a **uniform tightness** requirement. For each fixed budget H consider the fraction at that H for a specified coherent array (or the actual one). Under nonmatching its conductor liminf, then its lower limit as $\delta\downarrow0$, is at least the same $c_*/2$ for every H. Thus this bound persists after letting H increase last. Under matching with the genuine array, zero negative positions suffice and the corresponding upper limits give zero, already at one H. There is no assertion of a single interval of fixed $\delta$ working simultaneously for all H. Nor does the diagonal proof supply a numerical exponent such as $1.99$ for a particular doublet.

**Checks.** The nonnegative matched candidate can be taken at the actual signed orders under location. For the coherent variant the zero-tail test of §1.41 fails the signed test on a uniform positive mass for all sufficiently small fixed $\delta$, by exactly the same diagonal argument using the zero upper norm in (118) along the selected sequence. The grid there still passes (97) with the larger gap. This tests the signed terminal condition independently of a failure of the low fit. As a limit-order control, $F(H,\delta)=\mathbf1_{\{H\delta<1\}}$ has lower limit one as $\delta\downarrow0$ at each H and tends to zero at each fixed $\delta$ as H increases. This explains the qualification on tightness in (143).

### 1.48 The mixed first-moment obstruction is a positive measure

**PROVED-FULL [theorem | unchecked | class], using §1.1 for the arithmetic limit only.** There is a larger obstruction than (9). Allow a polynomial F in the same finitely many prime sums **and their conjugates**, with the total upper endpoints below R on each side separately, monomial by monomial. Assume $F\ge0$ on the whole complex coordinate space. For $d\ge R\sqrt k$, the signed mean with F in place of $|P|^2$ in (8) is still nonnegative in the limit. The finite-dimensional model below is simultaneous for all these tests. No decomposition of F into squares respecting the budget is needed.

In fact the two limits for F are
$$
             \mathbb E_G F,\qquad
             \mathbb E_G [(d-Z_*-\overline{Z_*})F].                           \tag{144}
$$
Use the same expansion as in (8). Cross terms follow also by polarization of holomorphic polynomials, since each side separately obeys the budget. The random weight in the second expectation can be negative. A positive extension on the **tested subspace** will therefore matter.

Take $n\ge1$, $h=R/n$, and a Haar unitary U of size n. Put $T_j=\operatorname{tr}U^j$ and, for $0<j\le n$, use
$$
         X_j=-\sqrt k\, h\, T_j,\qquad
         X(g)=\sum_{j=1}^n g(jh)X_j .
$$
Give $X_j$ degree j and $\overline X_j$ degree j in the other grading. At degrees $\le n$ separately, the Haar expectations of polynomials F agree exactly with those of independent circular Gaussians $G_j$ of variances $k h^2 j$. Indeed scalar rotation kills unequal degrees. At equal degree $r\le n$, products of positive traces labelled by a partition $\alpha$ of r are the traces of $U^{\otimes r}$ times a permutation with those cycle lengths. By Schur–Weyl duality and Haar orthogonality, their pairings for $\alpha,\beta$ are sums of the products of the symmetric-group characters at those classes. All partitions occur since $r\le n$. Column orthogonality gives
$$
       \mathbf1_{\alpha=\beta}\,z_\alpha,\qquad
            z_\alpha=\prod_j j^{m_j(\alpha)}m_j(\alpha)! ,                   \tag{145}
$$
with $m_j$ the multiplicities. This proves the Gaussian assertion, with the indicated scaling.

Write $u_i$ for the eigenvalues of U. A second positive functional, pinning an eigenphase, is given by
$$
 \begin{split}
 &(d-R\sqrt k)\mathbb E_U F(X(U))
       +\sqrt k\,h\,\mathbb E_U\sum_{i=1}^n F(X(\overline u_i U))\\
 &\hspace{1.5cm}=
       \mathbb E_G\!\left[\left(d-\sum_{j=1}^n(G_j+\overline G_j)\right)F(G)\right].
                                                                            \tag{146}
 \end{split}
$$
For bidegree $(a,b)$ the eigenphase sum inserts $T_{b-a}$, with $T_0=n$ and $T_{-j}=\overline T_j$. This insertion raises the smaller degree to the larger, so (145) applies. In the Gaussian sum only that balancing term, or the constant when $a=b$, can contribute. This proves (146). On the left even nonnegativity just on the relevant trace image suffices at finite n. The covariances for $X(g)$ on the Gaussian side converge by Riemann sums to those in (8), including the constant function one. Thus (146) proves the assertion about (144).

The finite sign boundary is sharp. The coefficient polynomial
$$
             P(X)=[t^n]\frac1{1-t}
                     \exp\left(\sum_{j=1}^n\frac{X_jt^j}{\sqrt k\,h\,j}\right)
                                                                            \tag{147}
$$
is $\det(1-U)$ on the trace image, by the logarithmic expansion. Its square modulus kills the pinned term identically and its unpinned mean is $n+1$. For the latter use (145) and $\sum_{\alpha\vdash r}1/z_\alpha=1$ by counting permutations, including $r=0$. Thus the ratio on this square is exactly $d-R\sqrt k$. At $n=1$ the polynomial is $1-U$. At $n=2$, taking $k=1,\ h=1$, it is $1+X_1+(X_1^2+X_2)/2$. The constant test still has signed value d. The degree cap matters already for $n=1$, since $\mathbb E|T_1|^4=1$ instead of two. The open supports in the arithmetic theorem require the separate approximation in (9).

### 1.49 A sharp inertia budget for indistinguishable integer spectra

**PROVED-FULL [counterexample | unchecked | class].** The positive extension above does not fix the sign at the higher modes. Here the lower readings can even be given **pointwise**, including the entire trace vector on each row and a reflection phase.

Use a positive spectrum of n points on the circle, counted with multiplicity, with
$$
      A(t)=\prod_{u}(1-u t).
$$
Compare any signed integer spectrum of total mass n, with r negative copies after cancellation, written as $B(t)/D(t)$ by the same rule with $n+r$ positive and r negative points. Require equality of moments of orders $1,\ldots,q-1$ for some $q>n$, and equality of the determinant phase, i.e. the top coefficients of B and $E=AD$ agree. The latter equality is exactly the common reflection multiplier for $B/D$ and A under $t\mapsto1/\overline t$ with conjugation and the common factor $t^n$. For a genuine change one necessarily has
$$
                            r\ge 2q-n.                                      \tag{148}
$$
Indeed the power sums are the coefficients of the negative logarithmic derivative multiplied by t. Hence $B-E$ vanishes through order $q-1$. For each polynomial of the product type with degree b and leading coefficient e, its coefficient at $b-j$ is e times the conjugate of its coefficient at j. The difference therefore vanishes in the last q slots too. If $n+r<2q$ this covers all slots and there is no change. At equality only the middle slot remains.

This bound is exact for **every simple** A. Take $r=2q-n$, $D(t)=1-t^r$, first rotating this regular polygon if needed so it avoids the old roots. Write $\sigma^2=E_{2q}$ for either unit square root of the leading phase. Set
$$
                  B(t)=E(t)+c\,\sigma\, t^q                                \tag{149}
$$
with c nonzero real and sufficiently small. Then $\overline\sigma e^{-iqx}E(e^{ix})$ is real with $2q$ simple zeros per circle. Adding c leaves at least one zero on each of $2q$ disjoint small intervals straddling them. This supplies **all** roots, simple and on the circle. The perturbation is nonzero at every old root. Thus no new pole is cancelled and every required moment and the phase agree. In particular the first $q\times q$ Toeplitz block is positive semidefinite of rank n in both models. Moment q changes by $-q c\sigma$. These rational functions have unimodular spectral points. They make no assertion about unitary local parameters at rational primes.

In fact for $1\le j\le q-n$ the Toeplitz matrix of the signed spectrum on powers $0,\ldots,q+j-1$ has **exactly j negative eigenvalues**. The difference from the positive matrix is supported in two opposite $j\times j$ corners, strictly above and below the middle block, with triangular off-diagonal block and nonzero diagonal $-qc\sigma$. Thus it has j negative eigenvalues and addition of the positive matrix can only decrease that count. To prove the reverse put $P(z)=z^n A(z^{-1})$. Use the two groups of j polynomials
$$
              z^a P(z),\qquad z^{q-n+a}P(z),\qquad 0\le a<j .
$$
Each vanishes at every old spectral point. Within each group the signed Gram matrix is zero by the initial moments. Between the groups it is triangular with nonzero diagonal $-\overline{A_n} q c\sigma$, since $|P(z)|^2=\overline{A_n}z^n A(z^{-1})^2$ on the circle. The polynomials are independent. The Gram form on their span has j negative eigenvalues, proving the assertion. With powers all the way through $n+2r-1$ Vandermonde interpolation recovers all r negative directions.

**Small cases.** With $n=1,\ q=2,\ A=1-t,\ D=1+t^3$, the normalized real function is $2(\sin(2x)-\sin x)$ up to a sign. Take $x=-\pi/6,\pi/6,\pi/2,7\pi/6,11\pi/6$ in that order. The four changes of sign persist for $c=1/4$. Here three negative points suffice and two cannot work. With the phase **removed**, take $1,-1$ against $i,-i$ as the two equal-size positive lists for E and B. Their first sums agree but the top coefficients disagree. This gives one negative point after transferring $-1$ to D. At $c=0$ the entire perturbation cancels. These also test the equality case in (148).

### 1.50 The hidden index can be linear at polynomial precision

**PROVED-FULL [counterexample | unchecked | class].** Take $q=\lceil(1+\eta)n\rceil$, $\eta>0$ fixed, and A from the Haar law in §1.48. There is a choice of (149) such that with probability tending to one, the signed Toeplitz matrix of size $2q-n$ has at least $(q-n)/2$ eigenvalues below $-n^{-32}$. It still preserves the initial moments of §1.49 **exactly**. The determinant phase, the positivity of the shorter block and every rowwise polynomial in those shorter entries remain unchanged. For $n\asymp\log m$ this is far above the precision requirement of (263) in modulus. This is a model for the spectral and mixed-moment constraints alone.

Here are bounds making the construction uniform. Use $D=1-t^r$ and let u and v run over the points of A and D respectively. With probability tending to one,
$$
        \|A\|_{\mathrm{coeff},1}\le n^2,\qquad
        \min_u |A'(\overline u)|\ge n^{-1},\qquad
        \min_{u,v}|u-v|\ge n^{-4}.                                         \tag{150}
$$
For the first use $\mathbb E\sum|A_i|^2=n+1$ from (145). For the second,
$\mathbb E\sum_u |A'(\overline u)|^{-2}=1$ by the Haar eigenangle density. In the integral pick one point in n ways and cancel its Vandermonde factors, leaving $(n-1)!$ in normalized circle measure against the original $1/n!$. The third bound is a union bound using the uniform first intensity. At a root of A we have $|D|\gg r n^{-4}$ by taking the nearest regular root. At a root of D, partial fractions for $1/A$ and (150) give $|1/A|\le n^6$. Consequently $\min_{E(t)=0}|E'(t)|\ge n^{-6}$ for large n. The second derivative in x of the real normalized function in §1.49 is bounded by $q^2\|E\|_{\mathrm{coeff},1}\le n^5$. The intervals of radius $n^{-12}$ about its zeros are disjoint by Rolle's theorem, with absolute endpoint values at least $n^{-18}/2$. Thus $c=n^{-20}$ works. On the exceptional set one may simply leave the input unchanged.

Take $j=q-n$ and the two groups in §1.49. For offset $s=b-a\ge0$ the cross entry between the a-th and b-th vectors is exactly
$$
                 -c\sigma\overline{A_n}\,(q-s)A_s,                         \tag{151}
$$
where the coefficient is zero past the degree. Indeed put $d_j$ equal to the signed moment minus the old moment of order j. For degrees $<2q$ their positive generating series is
$-c\sigma\, t\,\partial_t(t^q/E)$, by (149). For negative degrees used in the product with $|P|^2$ the corresponding differences vanish. The entry is therefore $-c\sigma\overline{A_n}$ times coefficient s in
$A^2(q+t\partial_t)(1/E)$. Since $s<r$, this is the same coefficient in $q A-t A'$. This proves (151), with triangular zeros on the other side.

Divide the cross matrix by its diagonal. Its operator norm is at most $n^2$ by the row and column sums in (150) and (151), and the product of its singular values is one. Hence at least half are $\ge n^{-3}$. The off-diagonal Hermitian form in the two groups has the corresponding negative eigenvalues of modulus $\ge q n^{-23}$. The map from the group coefficients to the original monomials has norm at most $\|A\|_{\mathrm{coeff},1}$ by convolution, since the two sets of shift indices are disjoint. Min-max gives the claimed lower count, with room for the stated threshold.

In the genuine mean case $d=R=2,\ k=1$, define the model's signed angular reading of a polynomial F to be h times the sum over spectral points w with their signed orders of F evaluated at the **rotated shorter traces** $-\!h\overline w^{\,j}T_j$. Replacing A by the signed spectrum preserves these readings row by row on every tested bidegree of (146), since the phase powers being summed have absolute exponent at most n. For example the rowwise pinned reading of (147) is still zero. The unrotated low trace law is the same Haar law. This matters because the unconditional unweighted Gaussian limit alone says less than (8). The positive model has no negative eigenvalue at any size, and the signed model has the linear count just proved. Neither matches all the arithmetic constraints. In particular no conclusion about the signs of actual doublets can be drawn by just inserting this model into the higher modes of (258).

### 1.51 A rowwise square estimate at the critical length

**PROVED-FULL [implication | unchecked | class].** The strict restriction $p>2$ after (80) can be removed. The useful improvement is **where** one takes the square root. This argument uses (100), the lattice counting and the small-prime conditional variance argument in §1.38. It needs no location hypothesis. It applies to either the original coefficients or the common b arrays with (94), including fixed derivatives of the opposite wave.

Write $\mathcal A=\mathcal A_{Z,Y}$, $l=\log m$ and $V=V^b_\psi$. For either probability density up to bounded total mass
$$
       \lambda_l(w)=\frac1{2l},\qquad
       \lambda_l(w)=\frac1{(1+w)\log l},\qquad 0\le w\le2l,
$$
one has
$$
       \boxed{\qquad
       \mathcal A\left(\int_0^{2l}|V(w)|^2\lambda_l(w)\,dw\right)^{1/2}
                        \longrightarrow0 .
       \qquad}                                                               \tag{152}
$$
Here and below $\mathcal A$ acts on the **root**, separately on each row. This is stronger than the corresponding first-mean estimates in (113) and R10 (241). There is no claim of a vanishing second moment after averaging rows. We also have (152) with
$$
      \lambda_l(w)=l^{-1/2}\mathbf1_{\{2l-C\sqrt l\le w\le2l\}}               \tag{153}
$$
for each fixed $C>0$. The assertion remains true for the d waves of §1.37 using (112) in the regimes with $D/L\to0$.

Here is a proof. First use a fixed nonzero compact smooth shape in the log coordinate as in (114), denoting the resulting sum by V. For the harmonic density use the proof through (115) **before taking Cauchy**. For every fixed B, deletion pattern S and trigonometric polynomial g as in §1.38 this gives
$$
 \limsup\mathcal A\,\mathbf1_S |g|^2
                         \int_0^{2l}|V(w)|^2\lambda_l(w)\,dw
             \ \ll_f\ \alpha_S\int |g|^2 V_{B,S}\,dz .                      \tag{154}
$$
Here $V_{B,S}$ is the normalized tilted variance of R10 (214), with its derivative weight, and Haar mass is one. Indeed on fixing the small phases (114) bounds the full coefficient square sum. The arguments of (213)–(215) of R10, including the free parameter derivative and common multiplicative labels, give the first term with a constant independent of B, S and g. The exceptional term vanishes by (115). This proof also works for the constant density. In the notation of (115) its exceptional term is bounded by
$$
       \frac{O_{B,f,g}(1)}{b_*-a_*-\log 2}
                \int_{-2\log2}^{2b_*}\frac{dv}{\max(a_*,v/2)}
                                         =o(1).
$$
For example the integral costs $O(1+\log(b_*/a_*))$. In (153) bound the density on each moving dyad by $C' y^{-1/2}$ and restrict v to $[-2\log2,C'\sqrt y]$ for a fixed $C'$, using $y=\log X$, $v=2y-w$. This avoids differentiating a moving indicator. In the bounded y-interval selected by the exceptional lattice height, the density is bounded by $O_C(1)/\max(\sqrt{a_*},1+v)$ on the positive v range. The integral through $C'\sqrt{b_*}$ is again $O_C(1+\log(b_*/a_*))$. For (153) constants may depend on C. For all three weights a bounded w range at either end contributes $o(1)$ directly by the ordinary sieve, and the integrated mass of the dyadic upper envelopes is bounded. This proves (154).

Choose g approximating $V_{B,S}^{-1/4}$ to relative error at most $1/2$, and use Cauchy on **rows** on the product
$$
       \mathbf1_S |g|
                  \left(\int |V|^2\lambda_l\right)^{1/2}
                      \quad\text{times}\quad \mathbf1_S/|g|.
$$
The same g works for the entire w integral, since the translating factor in the Fourier transform of the shape has modulus one. The second square mean has limsup at most $\alpha_S\int |g|^{-2}dz$ by the phase marginal. Therefore the limsup in (152), restricted to the pattern, is $\ll_f\alpha_S\int \sqrt{V_{B,S}}dz$ by (154). Sum over the finitely many patterns, then let B increase. The tilted argument of R10 (200)–(201), (218) gives zero, as in §1.38. The Bessel tails can be removed in the row root mean square by Cauchy on rows and the ordinary second moment on each unit interval of the log shape, with the same summable majorant as in R10 §1.73. Use (112) in precisely this second-moment step for d. This establishes (152)–(153). Discrete samples with mesh $1/2$ and a supremum over any fixed bounded shifts follow by one derivative and integration on fixed neighborhoods. For such a neighborhood past $2l$ the tail is superexponential in $w-2l$, and just below zero the fixed second moment is bounded.

This order of operations does matter. On n rows and n equal time cells with uniform measures, use the table $v_{ij}=\sqrt n\,\mathbf1_{i=j}$. Its averaged first absolute moment tends to zero but every row has root mean square one. Conversely $\sqrt n\,\mathbf1_{i=1}$ has average row norm $1/\sqrt n$ and global second moment one. Both examples work starting at $n=2$ and test two distinct invalid exchanges of the powers.

**A consequence for the unsigned cap.** In §§1.33–40 one can take $D_l=\sqrt l$ and replace the right side of (98) by $H^2 D_l l$. Necessity now gives tight budgets, using (106) and Markov instead of convergence at one fixed H. In detail the mean paid squared mass is $O(LD_L+L^{6/5})=O(LD_L)$, and the analogous auxiliary bound in (107) uses $H_1^2 L D_L$ after discarding at most $O(H_1^{-2})$ mass. For sufficiency (117) now has $\sum e_j^2\ll D_L/L$. The direct side is negligible. At bounded v, for any $k\ge0$ from the lower exponential and all j in part 2, the arguments on the opposite wave lie in $[2l-C\sqrt l,\infty)$ for fixed C. At each k their mesh is $1/2$ up to a common displacement. Thus (153) and the derivative bound above give $o(1)$ in logarithmic first mean for their Euclidean norm divided by $\sqrt{D_L}$, uniformly in k, even taking the supremum over k before averaging. The bound for this supremum uses the integral of the squared wave and its squared first derivative on that one enlarged interval. Since $D_L/\sqrt L=1$, Cauchy in j proves the required vanishing. For all $|v|\le C_0\log L$ the same width suffices, so the Schwartz tail causes no loss. The other arguments are unchanged. The signed condition of (133) still reaches much farther.

### 1.52 Quadratic signed transport, including off-line moves

**PROVED-FULL [implication | unchecked | class].** With the stated R10 inputs, no location hypothesis and the remaining-charge convention of (81), the conclusions there hold for **$p=2$**, even using (83) directly with $\nu=1/2$ instead of the two logarithm norms. Indeed (83), (85)–(88) use Young and Hölder with the same bounds at this endpoint. In (89) $q=2$ is permitted, and the bound there is $O(L^{-1/2}h^{-1})=O(L^{-1/4})$ for the prefix. On the reflected side the compact-range root mean square after (91) now tends to zero in logarithmic first mean by (152). All three tail estimates in §1.32 hold for $q=2$ in the actual second norm. This proves the upgrade.

There is a concrete sufficient price using only **pair distances**. For a partial assignment as in R10 (240) use the same unassigned charge on poles through (222). Group the assigned pairs $(\rho_j,\zeta_j)$ into bins b by the integer $\lfloor l\Im\zeta_j\rfloor$ and let $N_b$ count them with multiplicities. Replace the entire movement term in (240) by
$$
           \mathcal Q_l=
             l\left(\sum_b N_b\!
                    \sum_{j\in b}
                        |\zeta_j-\rho_j|^2 m^{2|2\Re\zeta_j-1|}\right)^{1/2}.
                                                                            \tag{155}
$$
One may also take the minimum of this price and the old one **separately on two parts of the list**, adding their prices, and minimize over the partition. Tightness on a single sequence with one fixed phase prescription and either chosen parity suffices for a match. Moving to existing positive copies is required here, so the remaining remote poles still have the ordinary unit bound. The new estimate gives no permission to move arbitrarily far in the real direction at the cost on the line.

To see the quadratic estimate, first record a continuous large-sieve fact. If $\tau_j$ are arbitrary real numbers, $d_j\ge0$, $0<B\le2l$, then
$$
  \int_0^B\left|\sum_j c_j e^{i\tau_j v-d_j v}\right|^2dv
          \ll l\sum_b N_b\sum_{j\in b}|c_j|^2 .                             \tag{156}
$$
It suffices for the $\tau_j$, after a common choice of sign, to lie within $H/l$ of their respective bins of length $1/l$, with constant depending on H. For a dual test $f\in L^2[0,B]$ let F be its Fourier transform, with either consistent sign. The damped transform is $\Pi_{d_j}*F$, with the identity convention at zero width, since f is supported on positive v. Insert a smooth reproducing multiplier on the Fourier side equal to one on $[-2l,2l]$, of support $[-3l,3l]$. In the frequency variable its kernel is bounded by a fixed multiple of $\Pi_{1/l}$. By the semigroup identity the absolute value at $\tau_j$ is thus at most $C(\Pi_{d_j+1/l}*|F|)(\tau_j)$. This is bounded by $C_H$ times the uncentred Hardy–Littlewood maximal function of $|F|$ at **each** point of the original bin, by dyadic summation. Consequently the sum of the squared suprema over bins is $O_H(l\|f\|_2^2)$ by the maximal inequality and Plancherel. Pair these suprema with $\sum_{j\in b}|c_j|$ and use Cauchy twice. This proves (156), allowing a separate damping parameter for each point. The same bound works for a common translation or reversal of the v interval, with the corresponding coefficients after translation.

For (155) of size at most H put $\delta_j=\zeta_j-\rho_j$. In particular $|\delta_j|\le H/l$. For $E_+$ in (80) the summands are
$$
                \delta_j\int_0^1
                        \exp((\zeta_j-t\delta_j-1/2)v)\,dt ;
$$
for $E_-$ negate both the prefactor and the exponent. At fixed t the imaginary frequencies have the required bin property. On $0\le v\le 2l$ separate the signs of the real exponents and for the growing ones reverse the interval, paying in coefficient modulus at most
$$
                   e^{2H}|\delta_j|m^{|2\Re\zeta_j-1|}.
$$
On $v\ge2l$ the extra damping in (80) makes all real exponents nonpositive after shifting to $2l$, so each length-l block there has the same upper bound on initial coefficients. Apply (156) on each of these intervals and integrate in t by Minkowski. This gives $\mathcal N_{2,l}(E_\pm)\ll_H\mathcal Q_l$. Together with (81) this proves the assertion, including the split version by the triangle inequality. Counting bins only by distinct points without multiplicities would invalidate the dual Cauchy estimate.

**Controls.** At integral l place one pole at $j/l$ and its zero at $j/l+l^{-3/2}$ for $j=1,\ldots,l$, all on the line. For large l the bin count is one and (155) equals one. The old optimized price diverges at least as $\sqrt l$ since the nearest positive is at exactly that displacement and every omission costs at least a fixed positive constant. In contrast l identical pairs with the pole at zero have $\mathcal Q_l=\sqrt l$ at that displacement, and the transform norm has the same order already on $0\le v\le l$. Indeed the absolute value is $2l|\sin(v l^{-3/2}/2)|/v$. One pair of separation $1/l$ has bounded price on the line, while with both real parts $3/4$ and the same imaginary separation it incurs a factor $\sqrt m$ in (155). All examples concern the orders used as input, with no asserted realization by a twist.

### 1.53 The endpoint is a different price even after minimization

**PROVED-FULL [counterexample | unchecked | class].** For the following separation allow all integral finite moves of mass zero **within** $|\Re z-1/2|\le 1/l$, or just moves on the line, or just partial assignments between existing copies. For any fixed $1<p<s\le\infty$, define the two prices by (80)–(81), whether or not a matching implication was proved for that p. There are signed integer line spectra on a fixed compact, with $O(1)$ copies per interval of length $1/l$, for which the price with p is bounded and the one with s is $\asymp l^{1/p-1/s}$. Thus the new endpoint $p=2$ reaches configurations missed at **every** fixed larger exponent. For $1<p<2$ this is only a separation of prices.

Take l a large integer and
$$
      t_j=2\pi j/l\quad (0\le j<l),\qquad
      \delta=l^{-2+1/p},\qquad
      D=\sum_{j=0}^{l-1}(\delta_{t_j}-\delta_{t_j+\delta}),                  \tag{157}
$$
with coordinates denoting ordinates. For the move $\alpha=-D$ the absolute transform is bounded by
$\delta|\sum_{j=0}^{l-1} e^{2\pi i j v/l}|$. On every length-l interval this geometric sum has $L^r$ norm $\ll_r l^{1-1/r}l^{1/r}=O_r(l)$ for $1<r\le\infty$, by the bound $\min(l,1/|\sin(\pi v/l)|)$. Thus the price at r is $\ll_r l^{1/p-1/r}$, proving both upper bounds.

To prove the lower bound use the test
$$
       J(t)=(\cosh t)^{-8}(10+\sin(lt)).
$$
On $|\Im t|\le1/l$ the real part is positive for large l. Indeed the argument of $\cosh t$ in modulus is at most $1/l$ there, and $|\sin(lt)|\le\cosh 1$. Also $|J|\ll e^{-8|\Re t|}$, bounded by a constant times the charge weight in (81). On the indicated compact real range,
$$
                 -\int J\,dD\gg l^2\delta=l^{1/p},
$$
by the mean value theorem on the weight and $\sin(l\delta)\sim l\delta$. Consequently any allowed witness has this last quantity bounded above up to a constant by its remaining charge plus $|\int J((z-1/2)/i)d\alpha(z)|$.

The Fourier transform of $(\cosh t)^{-8}$ costs $O(e^{-|v|})$ by shifting to imaginary part $\pm1$. Thus by Fourier inversion, also in the thin strip, the latter move reading is at most a constant times
$$
   \sum_{\pm}\int_0^\infty
      v |E_\pm(v)|\big(e^{-v}+e^{-|v-l|}\big)\,dv
          \ \ll_s\ l^{1/s}\big(\mathcal N_{s,l}(E_+)+\mathcal N_{s,l}(E_-)\big).
$$
Use Hölder on the length-l intervals. The sum of the conjugate norms of $v(e^{-v}+e^{-|v-l|})e^{(v-2l)_+/2}$ there is $O_s(l)$, also at $s=\infty$. This proves the desired lower bound on the optimized price. The zero move at $\delta=0$ costs nothing. At $p=2$ the unit bin occupancy gives (155) of order one, and the test still forces price $\gg\sqrt l$ at infinity. The width restriction is used for positivity of the analytic test on the **corrected** divisor. We make no claim of this separation after allowing arbitrary new points through the whole critical strip.

### 1.54 A rate for the actual negative index

**PROVED-FULL [implication | unchecked | class].** There is an explicit diverging count in place of the arbitrary fixed count of (259). The substantive estimate is an upper bound on the mass of *any small collection of contours*, even chosen after seeing the twist. We give the proof below. It works directly with the pole integrals, without first passing to the limiting support. All uses of the wave nonvanishing argument remain conditional on the R10 input. In particular this does not turn nonmatching into a known event.

Use the genuine irreducible doublet and location of §1.8, scalar at infinity as in R10. For large m write
$$
       l=\log m,\qquad S_m=\log l,\qquad
                  R_m=\frac{S_m^{3/2}}{(\log S_m)^2}.                        \tag{158}
$$
In each statement keep one fixed prescription (185), M and the logarithmic measure of (259). For any fixed bounded open interval I of positive length, take a fixed $\eta>0$ and define $N_\eta$ as in §1.9, counting **distinct unassigned pole locations** with assignment radius $l^{-5/4-\eta}$. Assume the following part of the R10 wave input under nonmatching.

* For each such I there are finitely many fixed points Z in the upper half-plane and kernels K with $\widehat K$ smooth and supported on compact subsets of I, and constants $b,\beta>0$. With lower logarithmic mass at least $\beta$ on the prescribed rows,
$$
         \max_{K,Z}\left|\int K(v)\,b_{m,K}(v)D_\psi(e^v Z)\,dv\right|>b .    \tag{159}
$$
Here $D_\psi(e^v Z)$ is the **wave discrepancy** of R10. In (12) that symbol denotes the signed order measure. Use the truncations of §1.9, with length a sufficiently large fixed multiple of $\log\log m$ and inner exponent a sufficiently small fixed fraction of that length. A fixed translate of the weight can equally be absorbed in Z.

This is precisely the finite subcover step at the end of R10 §1.74 applied to the capped continuous readings of the limiting laws. A positive mean for a function between zero and one gives a positive lower probability above a small fixed threshold. If (159) failed on a sequence, extract a joint limiting law. Estimates R10 (166), R10 (204) and truncation on a fixed compact set followed by its enlargement pass the capped readings to that law. The finite-subcover lower bound would fail there too. This use of the earlier converse does not require any lower bound on distances between limiting support points or the no-isolated-point assertion of §1.9.

Then **if there is no match**, some $c>0$ satisfies
$$
      \liminf_{Z_0,Y/Z_0\to\infty}
       \frac{1}{\log(Y/Z_0)}
        \sum_{\substack{Z_0\le m<Y\\(m,M)=1}}\frac1{m^2}
          \sum_{\psi\bmod m}^{*}\mathbf1_{(185)}
               \mathbf1_{\{N_\eta\ge c R_m\}}\ \ge c .                      \tag{160}
$$
The conclusion holds also with the following counts on a common set of rows, shrinking the working interval and c as needed. Use the fixed centre a of (12) and place I strictly inside $|t-a|<1/2$ for the matrix conclusion.

* The number of components in (34) with negative net total, hence the number of eigenvalues below $-\exp(-B\Xi(l))$ of the **original** (12) for sufficiently large fixed B, with the allowed Hermitian errors there. In particular this applies at (263) with the archimedean metric and prime powers retained.
* The one-sided reading in (31) on a fixed larger interval, with $\eta$ there replaced by $2\eta$. This includes the permitted grid and the finite first-prime statistic with its conductor subtraction.
* The negative index in (77) with exponent $5/4+2\eta$ on the indicated Brox sites, subject to that kernel comparison.

In particular $o(R_m)$ in probability on one sequence suffices in any of these tests. It is enough, for example, to have a bounded first mean of the count divided by $R_m^\alpha$ on one sequence for any fixed $\alpha<1$. Under matching the genuine signed-order, exact matrix and exact positive-kernel obstructions vanish. The first-prime statistic with its indicated omissions has bounded second mean. We do not have the required upper estimate on the full matrix for a general unmatched input. The rate in (158) does not purport to be optimal.

**The estimate behind the rate.** For a compact interval J use dyads $X\le m<2X$, $L=\log X$, $S=\log L$, so $S_m=S+o(1)$. For every $\epsilon>0$ there is a constant $C_\epsilon$ such that outside a set of at most $\epsilon X^2$ rows, for all large X, there are rectangles covering J as in §1.8, now of variable sizes. Their ordinate intervals partition an enlargement of J. All horizontal edges avoid all Brauer orders by $c_0/L$ and each height and half-width is between $c_0/L$ and $C S/(L\log S)$. Put
$$
                   A_i=\int_{\partial \mathrm{rect}_i}|F_\psi(s)|\,|ds|
$$
for the raw Artin function of §1.8. There is a partition into high and low rectangles such that
$$
    \sum_{\rm all} A_i\le C_\epsilon L^{1/4},\qquad
    \max_{\rm low} A_i\le S^{-4},\qquad
    \sum_{\rm high} A_i^2\le C_\epsilon\,\frac{(\log S)^2}{S^{3/2}} .         \tag{161}
$$
These are statements about the original twists. In particular any r selected rectangles cost in total at most
$$
                 rS^{-4}+\sqrt{C_\epsilon r(\log S)^2/S^{3/2}} .             \tag{162}
$$
Two ingredients are important. On the rare large integrals the short prime logarithm must respect a one-sided bound at **all earlier scales** and finish close to that bound. The later primes and local counts are paid separately without multiplying the estimate by a growing power of S.

**Use of (161).** Apply §1.9 simultaneously to the finite list (159), taking J to contain a fixed enlargement of the Fourier supports inside I. The boundaries of J can be chosen in fixed buffers, as specified below. No pole-zero pair at the allowed distance can cross a horizontal side. In a rectangle containing no unassigned pole, insert $1-C_{\rm loc}$ as in (30). There are $O(S/\log S)$ orders by (25), so the total price of these rectangles is $O_\epsilon((S/\log S)L^{-\eta})$ by (161), including the bounded wave and filter factors **after** the conductor cancellation. On each remaining rectangle use the direct bound by a constant times $A_i$. There are at most $N_\eta$ such rectangles, irrespective of orders at an unassigned location. All contours outside J contribute $o(1)$ by the same fixed frequency gap and the §1.8 polynomial bounds. Different horizontal half-widths on consecutive rectangles are permitted, since each integral is the sum of the enclosed residues. This establishes (162) as an upper bound up to a fixed multiplier and a vanishing error for (159) with $r=N_\eta$. Take $\epsilon$ small compared to $\beta$ and then the coefficient of $R_m$ sufficiently small. Dyadic exceptional sets of size $\epsilon X^2$ cost at most $O(\epsilon)$ on the logarithmic blocks, including the two end pieces. This proves (160).

For the index a direct argument avoids losing a factor for large multiplicities. On the rectangles with no component of **negative** total for the gap $l^{-4}$ all poles are assignable within that component. Even the largest diameter is $O(l^{-3})$, and the components do not cross a boundary. Thus the number of rectangles containing a negative component is at least $c R_m$, taking the radius in the proof with a smaller $\eta$ if necessary. Use (34). For the one-sided test take the clusters in §1.9 after (31), of diameter $O((S/\log S)^2 l^{-5/4-2\eta})$. The proof there charges at least half of each negative integer deficit on disjoint pieces. Without such a component a rectangle again allows the assignment. The dropped terms in the finite statistic cost $O(1)$ in second norm, hence $o(R_m)$ in probability.

For (77) use its component rule. Again at least $c R_m$ rectangles contain negative components. Choose one in each and retain a fixed positive proportion with centres separated by more than $6/l$, by the lower length bound of the rectangles. In (75)–(77) the q under consideration can now be chosen of order $R_m$. The off-diagonal errors have a power saving in l times at most fixed powers of S, sufficient even after summing q of them. In the final min–max step the coefficient Gram norm is bounded by an **absolute constant depending on the compact interval**, using the separated steering-vector estimate after (75), since $6/l>1/P$. Thus one keeps the margin in (77), without dividing it by q. This proves the stated consequences.

**Controls.** At a single weighted negative site, a contour cost one can carry a reading of size one. With square budget $1/r$ for r high contours, equal individual costs $1/r$ can do the same. Replacing that budget by $o(1/r)$ prevents this for every choice of r, regardless of phases. Repeating one pole at a fixed ordinate cannot evade the count by splitting its order among many disjoint rectangles. A genuine matched dihedral doublet with both infinite signs the same gives the zero-obstruction direction. For instance use the degree-two irreducible of the splitting field of $x^3-4x+1$ over the rationals. The polynomial is irreducible by the rational root test with discriminant $229>0$ nonsquare, its roots are all real, and induction from a nontrivial cubic line gives entire twists. For the zero-order conclusion under location it is enough to use this Hecke factorization. No unmatched genuine doublet is claimed as an example. The excluded spectral configurations and the analytic comparison (17) test separate steps of this implication.

### 1.55 A constrained prime logarithm on the early scales

This and §§1.56–58 prove (161). We use ordinary character orthogonality at a **fixed** m. In an upper estimate of a nonnegative expression extend from primitive to all characters modulo m and use their probability measure. The cost of summing this estimate is at most $\sum_{m\asymp X}\varphi(m)/X^2=O(1)$. In the independent model take unit Haar variables $z_p$ at primes $p\nmid m$, and zero at the others. All averages of polynomials in these labels and their conjugates are exact on the characters whenever every monomial corresponds to two positive integers less than m. Indeed the congruence is then equality. This rule also applies to products of real polynomials. In estimating lengths it suffices to bound the total length on both sides together. We can discard moduli with $\sum_{p\mid m}1/p>B_0$, for $B_0$ a sufficiently large fixed number depending on the requested exceptional mass. The total weighted mean of this sum is bounded by summing $1/p$ on multiples of p. The bound on the discarded mass then follows by Markov.

Fix an enlarged compact ordinate range. Use
$$
 n=\lfloor S-100\log S\rfloor,\quad
 Y_j(t)=\Re\sum_{\log p\le e^j}
          \frac{a_p\psi(p)}{\sqrt p}\,p^{-it},\qquad 1\le j\le n,             \tag{163}
$$
using only good primes, with $a_p=\chi(\mathrm{Fr}_p)$. For every desired exceptional mass, on all remaining rows after a discard of that size one has
$$
            |Y_j(t)|\le j+C_0\log(2+j)\quad(1\le j\le n)                    \tag{164}
$$
**uniformly in t** in this range. Indeed the squared sum of coefficients in the complex sum is at most $j+C$ by fixed-field Chebotarev with $k=1$, and the same bound holds for the derivative divided by $e^j$. The moment of order $2r$ at a point is at most $r!(j+C)^r$ by orthogonality if $r e^j<L$. This also bounds the mean of the $2r$th power of the supremum on an interval of length $e^{-j}$ up to a factor $1+2r$. Integrate the derivative of the power of the modulus from one endpoint and apply Hölder. With $b=j+C_0\log(2+j)$ take $r=\lfloor b^2/(j+C)\rfloor$. The length condition holds uniformly for fixed large $C_0$. The union over $O(e^j)$ intervals costs $O((1+r)^2\exp(j-b^2/(j+C)))$. This is summable and its sum tends to zero with increasing $C_0$. Thus (164) holds. A union over L ordinates at the **first** scale would lose the assertion.

For fixed t in the independent model tilt by $e^{2Y_n(t)}$ normalized to a probability. The new variables are still independent. The normalizer is $\asymp_{B_0} e^n$ by expansion of the individual integrals and the prime sum. The mean and variance at each level under this tilt satisfy
$$
          {\bf E}_*Y_j=j+O_{B_0}(1),\qquad
          \operatorname{Var}_*Y_j=j/2+O_{B_0}(1).                           \tag{165}
$$
In fact each nondeleted summand before tilt has mean zero, second moment $|a_p|^2/(2p)$ and modulus at most $2/\sqrt p$. The tilted mean and variance are $|a_p|^2/p+O(p^{-3/2})$ and $|a_p|^2/(2p)+O(p^{-3/2})$. These estimates also show that each level increment after centring has subgaussian tails with a fixed parameter by the bounded summand inequality, since $\sum_{e^j<\log p\le e^{j+1}}1/p\ll1$.

For any fixed $D>0$, allowing fixed enlargements of the barriers in (164), the following probability under the tilted law satisfies
$$
 \Pr_*\left(Y_j\le j+C_0\log(2+j)+2\ (j\le n),\
                       Y_n\ge n-D\log S-2\right)
                    \ll_D \frac{(\log S)^2}{S^{3/2}} .                      \tag{166}
$$
Here and in this proof constants can depend on the fixed cutoffs and $B_0$. We supply the details of this path estimate.

**A maximum estimate.** For independent centred real summands bounded by a common constant, with total variance V, the probability that all partial sums stay below $b\ge0$ is
$$
                     \ll \min(1,(1+b)/\sqrt V) .                            \tag{167}
$$
Use the elementary Berry–Esseen inequality for independent summands, which gives a distribution-function error at most $C/\sqrt V$ from the normal law of variance V, since the sum of third absolute moments is bounded by a constant times V. For some fixed A, the probability that any terminal partial sum of the independent summands exceeds A is at most $1/2$, where the terminal segment is fixed in advance. Indeed use Chebyshev if its variance is at most $A^2/4$, and otherwise use the normal bound with its error, since the normal mass between zero and A is at least $c A/\sqrt V$ for that segment's variance $V>A^2/4$. Choose A sufficiently large. At the first crossing of b the overshoot is at most the bound M on one summand. Conditional on that crossing and the past, the probability that the final sum exceeds $b+M+A$ is at most $1/2$. Yet the unconditional probability is at least $1/2-O((1+b)/\sqrt V)$ by the same normal bound. This proves (167), including strict or non-strict versions by limits.

For the first $\lfloor n/3\rfloor$ levels let $X_j=Y_j-{\bf E}_*Y_j$. We need
$$
  q(r)=\Pr_*\{X_j\le a\log(2+j)\text{ for }1\le j\le r\}
                                   \ll_a (1+r)^{-1/2}                       \tag{168}
$$
for a fixed a absorbing the constants in (165). First one has the same bound times $\log(2+r)$. Within each of the first r levels, every partial centred increment over primes is $O(\log(2+r))$ except with probability $O((1+r)^{-3})$ over the union. Indeed the squared ranges sum to a constant per level, so the exponential martingale bound applies also to the maximum, by stopping at the first crossing or by the exponential submartingale maximal inequality. Enlarge the constant at small r. Apply (167) in prime order with (165). This proves the preliminary bound.

Write $\tau$ for the first level exceeding the barrier of (168). Optional stopping of the centred sum at $\tau\wedge r$ gives
$$
    {\bf E}_*\big[(X_r)_-\,;\,\tau>r\big]
      ={\bf E}_*\big[(X_r)_+\,;\,\tau>r\big]
             +{\bf E}_*\big[X_\tau\,;\,\tau\le r\big]\ll_a 1 .
$$
The first term costs at most $a\log(2+r)q(r)$. On $\tau=j$ the overshoot is at most the modulus of the last increment. Its part above $C\log(2+j)$ has summable expectation by the bounded ranges, and the remaining cost is bounded since $\sum_{j\ge1}q(j)/(1+j)<\infty$. Now condition at $r_0=\lfloor r/2\rfloor$ and apply (167) over the remaining prime increments, allowing $C\log(2+r)$ again for the intra-level maxima. Their total variance is $\gg r$ for large r by (165). The resulting upper bound on $q(r)$ is
$$
       O_a\left(r^{-1/2}\left[(1+\log(2+r))q(r_0)
              +{\bf E}_*((X_{r_0})_-\,;\,\tau>r_0)\right]+r^{-3}\right).
$$
This proves (168). In particular the logarithmic barrier does not cost a logarithm in the forward probability.

Use (168) on the first third. For the last third, in reverse order the centred sums $X_{n-j}-X_n$ must stay below $O_D(\log S)$ because of the last constraint in (166). Apply the preliminary bound from (167), including the gaps within levels, to the reversed **negated** increments. This costs $O_D((\log S)/\sqrt S)$. These events are independent. Given these two sets of variables the middle third must lie in an interval of length $O_D(\log S)$, with conditional probability $O_D((\log S)/\sqrt S)$ by Berry–Esseen and (165). This proves (166).

**Small controls.** For a walk of $2r$ independent signs, the probability to stay at or below zero and finish at zero is $\binom{2r}{r}/((r+1)4^r)$, by reflection at the first visit to one. For $r=2$ there are two such walks out of sixteen, versus six ending at zero without the barrier. In (166) the independent middle interval and the reverse restriction are both imposed. If the last constraint is dropped there is no reason for either factor to occur. A deterministic zero increment at a deleted prime contributes zero variance, as accounted for in (165).

### 1.56 Polynomial majorants that leave room for a local count

Continue with the dyads and variables of §1.55. In this proof k is a **scale**, not the character norm in §1.1. Use dyadic k from a sufficiently large fixed dyadic $k_0$ through $k_{\rm top}=2^{\lceil\log_2(L/e^n)\rceil}$. At an ordinate t write
$$
   U_k(t)=\Re\!\!\sum_{ e^n<\log p\le L/k}
            a_p\psi(p)p^{-1/2-it},\qquad Y(t,k)=Y_n(t)+U_k(t)
                                                                            \tag{169}
$$
with the same prime convention. The late blocks are $Z_h(t)=U_h(t)-U_{2h}(t)$ for dyadic $h\ge k_0$. Only nonempty blocks matter. The letter h here is an integer. The squared coefficient sum per block is bounded, by $\sum_{z<\log p\le2z}1/p\ll1$. Call the tail from k controlled at t if $|Z_h(t)|\le h^{3/4}$ for all $h\ge k$. We only use Y at $k\ll S$, hence $L/k>e^n$ eventually.

For $q=1,2$, on (164) and the controlled tail, the average over characters at m of $e^{qY(t,k)}$ restricted to this event is
$$
                                 \ll (L/k)^{q^2/4}.                         \tag{170}
$$
In case $q=2$ and $k\le\log S$, on further imposing $Y(t,k)\ge S-C_1\log S$ it is
$$
                         \ll_{C_1} \frac Lk\frac{(\log S)^2}{S^{3/2}}.       \tag{171}
$$
At **any** ordinate $t'$ we can also impose the failure $|Z_b(t')|>b^{3/4}$ or
$$
   |P_b(t')|>c b,\qquad
   P_b(t')=\sum_{e^n<\log p\le C_2 L/b} d_p\psi(p),
               \qquad |d_p|\le C_3 b\log p/(L\sqrt p).                      \tag{172}
$$
The coefficients can depend on $t',b,m$ independently of the character. The sum may include unramified prime traces of any fixed inducing line. They are bounded at the first prime. For each such extra event, (170) and (171) gain a factor $\ll\exp(-c' b\log b)$ for dyadic $b\ge k_0$, with fixed positive constants in the event. We can take a finite union by addition. The bound for $Z_b$ uses its actual coefficients, which need only be $O(1/\sqrt p)$ on that block. No disjointness of the failure from the late prime ranges of Y is required. Without the weights, (172) or a block failure has the same small probability.

**Early polynomial.** For (170), replace $\exp(qY_n/2)$ by its real Taylor polynomial through degree $\lceil S^2\rceil$ and use four times its square, a majorant for $\exp(qY_n)$ on (164). The same device works for $q=3$ when needed. Under the independent phases its mean is $O(\exp(q^2 n/4))$. Indeed real centred sums of independent bounded variables have subgaussian tails with variance parameter $O(S)$ here. The Taylor remainder is bounded by $e^{|u|}|u|^{d+1}/(d+1)!$ in degree d. By Cauchy and the moment estimate $\|Y_n\|_r\ll\sqrt{r S}$ for $r\ge2$, the error in every fixed norm is $\ll \exp(-c S^2\log S)$, also after multiplying by $e^{C|Y_n|}$ for fixed C. The exponential moment itself is at most $C\exp(q^2 n/4)$ by expansion at each prime, including the deletion convention. The event $|Y_n|\ll S$ is used for majorization on the characters. The independent expectation bound uses the full polynomial.

Here are details of the further early restriction for (171). In (164) impose also $Y_n\ge n-D\log S$ for a sufficiently large fixed D. There is a nonnegative polynomial in $Y_1,\ldots,Y_n$ of total degree $O(S^{12})$ majorizing the indicator on this box, of tilted expectation $\ll (\log S)^2/S^{3/2}$. In fact use $A=S^8$ and transform $x=A\cos\theta$. For each required interval for x enlarge it by $1/2$ on each side and convolve its even periodic indicator in $\theta$ with a Fejér probability kernel of degree $\lceil S^{10}\rceil$. A single convolution has tail probability $O(A/S^{10})$ beyond angular distance $1/(2A)$ by integrating the squared sine quotient. To obtain a smaller error with the same order of degree, use instead the **tenth power** of this kernel normalized to integral one. For degree parameter d the normalized power has tail $O((d/A)^{-19})$, by the pointwise bound $C\min(d,1/(d\theta^2))$ on $[-\pi,\pi]$ for the original kernel and its lower bound $\gg d$ at $|\theta|<c/d$. The resulting even trigonometric polynomial is a real polynomial in $x/A$. It lies in $[0,1]$ for $|x|\le A$, is at least $1-O(S^{-38})$ on the desired interval and at most $O(S^{-38})$ outside its enlargement by one there. Take twice the **squared product** over all j. It is globally nonnegative even off the cube, and its lower bound on the constrained set is still greater than one for large S. On the cube $|Y_j|\le A$ its tilted expectation has the desired bound by (166).

Outside the cube, the Chebyshev expansion with bounded Fourier coefficients bounds the product by
$$
              (C S^{10})^{O(S)}
                   (2+2\max_j |Y_j|/A)^{O(S^{11})}.
$$
There is no difficulty with the exponential Taylor factors there. The maximum has tail at most $C S\exp(-c u^2/S)$ beyond $u\ge S^8$ in the original and tilted independent measures. Summing on doubled intervals from $S^8$ shows that the contribution even to the fixed moments of the product times $e^{C|Y_n|}$ is $\ll\exp(-c S^{15})$. On the cube the product is bounded by two. Thus multiplying this polynomial by the squared Taylor majorant of $e^{2Y_n}$ costs at most $C e^n(\log S)^2/S^{3/2}$ in independent mean. All lengths here are at most $\exp(O(S^{12}e^n))=X^{o(1)}$. This gives a transfer inequality for a whole **path**, with no inversions at the deleted primes.

**Late polynomials.** For each block $h\ge k$ use the squared Taylor polynomial for $\exp(q Z_h/2)$ of degree $d_h=\lceil C_4 h^{3/4}\rceil$ before squaring, with a sufficiently large fixed $C_4$ and $1\le q\le3$. On the controlled event the relative error per factor is $O(e^{-c d_h})$ by the same remainder bound and Stirling. The reciprocal of the product of the lower factors is bounded uniformly, so a fixed constant times the product majorizes $e^{q U_k}$. Under the independent measure tilted by $e^{q U_k}$ each block has subgaussian tails with a fixed parameter and bounded mean by the prime bounds. The ratio of its squared polynomial to $e^{q Z_h}$ has $L^2$ norm at most $1+O(\exp(-c d_h\log d_h))$ by the Taylor remainder estimate in fourth norm after division by the exponential. The product of these norms is bounded by independence. The normalizer of the tilt is
$$
                         \ll \exp\big((q^2/4)(S-\log k-n)\big)
$$
by Chebotarev, since $k\ll S$. Thus the late independent expectation is at most this order, even with a further multiplier of bounded second norm under the tilt.

For a failure use the multiplier $(|P_b|/(c b))^{2r}$ or $(Z_b/b^{3/4})^{2r}$ with $r=\lfloor c_4 b\rfloor$ for a sufficiently **small** fixed $c_4>0$. Under the late tilt each sum has mean $O(1)$, since the phase mean costs $O(p^{-1/2})$ and $\sum_{\log p\le C_2 L/b}\log p/p\ll L/b$ in (172). The squared coefficient sum is $O(1)$ as well. Thus the $4r$ norm is $O(\sqrt r)$ by the bounded independent summand inequality applied to real and imaginary parts. This gives second norm of the multiplier at most $C\exp(-c' b\log b)$. The same proof works without the tilt. It is essential that these failures use only the **late** primes, to retain (166) independently.

The log of the length used by the late products is at most $C L\sum_{h\ge k_0} h^{-1/4}$, with h dyadic, plus $O(c_4 C_2 L)$ for the failure. Choose $k_0$ sufficiently large and $c_4$ sufficiently small. Then all polynomial averages including the early tests are exact by character orthogonality. The early and late ranges are independent on the model side. This proves (170), along with the gain for (172).

For (171) the imposed lower bound on $Y_n$ gives the result immediately on that part. Otherwise $U_k>(100+D-C_1)\log S$. Pay for the latter event by the $q=3$ majorant on the late range alone and the factor $S^{-100-D+C_1}$. In comparison with the $q=2$ bound its extra cost is at most $S^{125+o(1)}$ before this factor, since $S-n\le100\log S+1$. Choose $D>C_1+50$. This also proves (171) with the extra failure gain. All the degrees, even $d_h$ on the first late block, have been charged.

**Checks.** If $m=7$ the product of the two character labels 2 and 4 has the same average as the constant one, while the corresponding independent moment is zero. With 2 and 3 the averages both vanish. This illustrates the strict length rule. A deleted p has zero contribution on both sides of it. A single Taylor square alone cannot majorize the exponential on the whole real line. The block restrictions and the entire treatment of the exceptional rows in the next two sections are needed.

### 1.57 Contours at the locally required width

We prove the link between the finite prime tests and the boundary integral. Use a grid $t_i=i/L$ on the enlarged fixed compact. We can enlarge the compact by any further fixed distance as needed. Consider dyadic
$$
             k_0\le k\le 32 k_*,\qquad
          k_* = 2^{\lceil\log_2(C_5 S/\log S)\rceil},\qquad w=k/L ,
$$
with $C_5$ sufficiently large. All constants in the compact and local comparisons can depend on the fixed input and the exceptional-mass budget. There are finitely many tests of type (172) at each centre and scale such that if these tests do not fail, then, outside a preliminary global exceptional set,
$$
 \begin{split}
    &\sum_\gamma\frac{D_{\rm abs}(\gamma)}
                           {1+((t_i-\gamma)/w)^2}\le C k,\\
    &\log |F_\psi(1/2+w+it)|\le Y(t_i,k)+C k
                                      \qquad(|t-t_i|\le 10w).
 \end{split}                                                               \tag{173}
$$
Here $D_{\rm abs}$ denotes the positive Brauer majorant of §1.1, including all original and dual factors needed in the contour. For dual factors use the corresponding reflected heights, or use just the conjugate-reflection identity of the given completion. The preliminary exceptional set can have arbitrarily small fixed dyadic mass. We now describe the tests, including the treatment of squares.

For the first assertion use a positive function of $(\gamma-t_i)/w$ comparable above and below to $(1+x^2)^{-1}$ with bounded Fourier transform of compact support. For instance add the squares of $\sin x/x$ and its translate by $\pi/2$. The comparison follows from $\sin^2 x+\cos^2 x=1$ at large x and the absence of common zeros on compacts. Apply the explicit formula separately on the actual Hecke lines. Smoothing by extra band-limited Schwartz factors tending to one, as in §1.6, allows this function. The conductor and gamma terms cost $O(k)$. Higher powers cost $O(1)$ by $w\sum_{\log p\le C/w}\log p/p\ll1$ and convergence from exponent three on. First-prime coefficients have precisely the bound in (172), before the early cut. The two signs can be tested separately by conjugating a whole sum. At bad primes the finitely many local coefficients cost $O(1)$. Thus bounding the indicated prime sums proves the first assertion.

Let $A(t)=\log|F_\psi(1/2+w+it)|$. From the signed product and the first inequality of (173),
$$
      |A''(t_i+u)|\ll (1+|u|/w)^2 k/w^2 .
$$
Indeed the second derivative of the logarithm of a factor costs the inverse square of the distance to its zero, the gamma second logarithmic derivatives are bounded and the conductor has no second derivative. Compare the distance kernels by the triangle inequality. With the even density K used in (26), the two values $A(t_i)$ and $w A'(t_i)$ therefore differ from their convolutions on scale w by $O(k)$. This uses Taylor to first order and evenness for A, and the fundamental theorem of calculus for its derivative. As in (26), the convolutions are exactly the prime sums with multiplier $e^{-w v\log p}\widehat K(w v\log p)$ and, for the derivative, the additional factor $-i w v\log p$ before taking real parts. For first primes, subtract the sharp sum at $L/k$ from the first expression. The residual weights and the differentiated weights are $O(w\log p/\sqrt p)$ and vanish at $\log p>C/w$. These are the other tests. A bound $O(k)$ on both residuals proves the second line of (173) by Taylor over $|u|\le10w$.

The early part in every one of these tests has squared coefficient sum $O((k e^n/L)^2)$ by the elementary prime bound. Its moment of order $2\lceil S\rceil$ on all characters is at most $\lceil S\rceil!$ times that sum to the power $\lceil S\rceil$, by the strict length rule. Thus all early parts are at most one simultaneously off a set of $o(X^2)$ rows, after summing on $O(L\log S)$ points and scales. Only the late primes need to be tested in (172).

For A the terms of order at least three cost $O(1)$ absolutely, including after differentiation. For the differentiated squares use $w\sum_{\log p\le C/w}\log p/p\ll1$. For the undifferentiated squares use the single common polynomial on $2\log p\le L/k_0$ with coefficients $a(p,2)\psi(p)^2/(2p)$ and phases $p^{-2it}$. Its supremum on our compact has bounded second mean at each m over **all** characters by the integral first-derivative estimate in t and orthogonality, since $p^2<m$ and $\sum(1+\log p)^2/p^2<\infty$. The difference of its weights from the damped smooth weights at w costs $O(w\log p/p)$, also when $2\log p>1/w$ within the common polynomial. Thus the mean of the squared supremum of the error is $O(w^2)$ by the same estimate. The sum over dyadic k tends to zero. The whole square contribution is therefore bounded by a fixed constant except on a set of arbitrarily small mass. This places no independence condition on the small squares. We have proved (173).

Call scale b failed at grid point i if a test (172) fails there for $b\le32k_*$ or the late block $|Z_b(t_i)|>b^{3/4}$ fails, with the latter tested up to $k_{\rm top}$. Empty late blocks are zero. The unweighted estimates of §1.56 and a union bound over this grid imply that there are **no** failures at $b\ge k_*$ on all but $o(X^2)$ rows, increasing $C_5$ once. From now on work on the surviving rows, including (164) and (25). Define in the scaled coordinate $x=L t$
$$
   e_i=\max\big(\{k_0\}\cup\{2b:\ b\text{ failed at }i\}\big),\qquad
   d(x)=\max\big(\{k_0\}\cup\{e_i-|x-i|/100:\ i\text{ on the grid}\}\big).
                                                                            \tag{174}
$$
Thus $k_0\le d(x)\le k_*$ and d is $1/100$-Lipschitz. At integer i round $2d(i)$ up to a dyadic k. Then (173) holds, the tail from k is controlled, and $2d(i)\le k\le4d(i)$. If $k>4k_0$, there is a failure at b at some grid point $i'$ with
$$
                         b\ge k/8,\qquad |i-i'|\le200 b .                  \tag{175}
$$
In particular we have retained the evidence for the increased scale, even if its cause was a **different** short sum.

Partition an enlargement of J using consecutive integers $i$ with steps $\lfloor d(i)\rfloor$ in x, starting a fixed positive distance to the left and stopping after passing a fixed right endpoint beyond J. Take these as the nominal left endpoints of the intervals with centre for the tests at i. Their consecutive lengths are comparable within a factor two. Use the assigned half-width $k/L$ in the complex plane. Move each shared boundary in a buffer of radius one tenth the smaller neighboring length, in scaled coordinates. All adjusted intervals have length comparable to their width in unscaled coordinates. The first and last external boundaries can use the same rule with just one neighbor. Horizontal distances from a testing ordinate remain below $10k/L$.

On each vertical side the modulus of the raw function is at most $\exp(Y(t_i,k)+C k)$ by (173) and reflection, the latter costing $O(k)$ in log modulus on this compact. At a shared buffer the mean of
$$
        \sum_\gamma D_{\rm abs}(\gamma)
                          \log(1+w^2/(t-\gamma)^2)
$$
is $O(k)$ for either neighbor. Use (173) for both near and far points, integrating the logarithmic singularity for the former and summing inverse squares for the latter. Choose the boundary with this bound for both neighbors and distance at least $c_0/L$ from every Brauer order. The excluded lengths total a small fraction for sufficiently small $c_0$ since the number of nearby orders is $O(k)$. Markov permits both mean conditions simultaneously. Integrate (18) horizontally and use reflection, restoring the conductor and gamma terms as in §1.8. The same bound on the raw modulus, with a larger fixed C, holds on these entire sides. Consequently at each used grid point
$$
                    A_i\le C \frac{k}{L}\exp(Y(t_i,k)+C k).                 \tag{176}
$$
The choices may depend on the row. They are deterministic existence statements, with only finitely many rows at each conductor.

For (159), the new mesh is needed only on a fixed compact strictly enclosing the frequency supports inside I. To join to the mesh of §1.8 one can take the two **external** crossings there first in fixed buffer bands, retaining the next old crossing to the exterior on either side. Here are explicit safeguards for that step. The bands and a fixed enlargement can be taken inside I. Use an old crossing in each such band and a new crossing in the same band but a fixed positive distance farther **in** than the old one. Fill each intervening gap by one rectangle at the old width. For its shorter-scale horizontal end impose in addition the old crossing bound $O(\log L)$ on the log penalty at old width. To see this is possible, choose that new end among the boundaries in a fixed sub-band, using buffers of a fixed fraction of the local spacing. These buffers are disjoint and occupy at least a fixed fraction of the band. At old width the displayed log sum has mean $O(J_0)$ on the entire band by (25) and inverse-square decay, so the additional discard can have arbitrarily small fixed relative length. Use (27) for the old right vertical over the band. The gap rectangle and all old exterior rectangles have polynomial bounds in L and receive the fixed frequency-gap suppression. If the large compact J is used just for (161), no join is necessary. This completes the local construction.

**Small controls.** An isolated failure at b forces width at least $2b$ at its own site in (174). It cannot force an increase at distance exceeding $200b$. A second failure can do so. At a crossing a single pole has unbounded log penalty on its ordinate but bounded mean penalty on a buffer of size comparable to w. The buffer length condition cannot be dropped by prescribing a crossing through that ordinate.

### 1.58 Paying for the variable widths, and a refinement of the count

Apply (170) at each possible centre i and each possible dyadic k. Upper-bound selected terms by all terms satisfying the stated local constraints, using (175) when $k>4k_0$. Summing over $i'$ and b in (175) in the failure version of (170) or (171) costs, for some $c_1>0$,
$$
             \sum_{b\ge k/8} O(1+b)\exp(-c'b\log b)
                            \ll \exp(-c_1 k\log k).
$$
Call this last factor $P(k)$ and set it equal to one for the finitely many $k\le4k_0$. We use $\ll$ with constants independent of k. The argument is valid despite the choice of widths depending on **all** the tests. It does not estimate the sum as if selected centres were independent.

There are $O(L)$ possible centres. The first moment bound for the total cost on the surviving rows is
$$
       \ll L\sum_{k}\frac{k}{L}e^{Ck}(L/k)^{1/4}P(k)
         \ll L^{1/4}.                                                       \tag{177}
$$
Declare all $k>\log S$ high. Their total expected **squared** costs, meaning the expectation of the sum of squares, are
$$
       \ll L\sum_{k>\log S}\left(\frac kL\right)^2
                                  e^{2Ck}(L/k)P(k)\ll S^{-10} .
$$
On the remaining scales declare a rectangle high if $Y(t_i,k)\ge S-C_1\log S$. Choose $C_1>C+7$. Every low cost is at most $S^{-4}$ by (176). On high rectangles apply (171), giving the expectation bound
$$
            \ll \sum_k k e^{2C k}P(k)\frac{(\log S)^2}{S^{3/2}}
                         \ll\frac{(\log S)^2}{S^{3/2}}.                     \tag{178}
$$
In these arguments take an indicator of surviving rows, so no contour is charged on the exceptional set. Markov and the earlier discards chosen with sufficient slack give (161). In fact any fixed additional power of k on the left of (177) or (178) is harmless by the same summability. This proves §1.54.

There is a useful refinement. The rate in (160) holds even if the assignment distance is **$c_\eta l^{-5/4}$ for any fixed constant $c_\eta>0$**. Here is the additional argument needed at the endpoint. First, a weaker statement follows immediately with radius $c_0' l^{-5/4}$ for some sufficiently small $c_0'>0$. The number of orders on each small rectangle is $O(k)$ by (173). For paired rectangles the price of the correction on its boundary is at most $C k L r_m$, since every segment has distance at least $c/L$ from the paired orders. Taking the extra factor k in (177) gives a total upper bound $C_\epsilon r_m L^{5/4}$ outside the exceptional set, as needed for small $c_0'$. This argument alone gives **no** arbitrary constant at the endpoint. Sections 1.60–61 prove the improvement for every fixed constant.

**Small controls.** A single scale sequence $k=2^j$ with prices $k^a e^{Ck-c k\log k}$ is summable for every fixed a and C if $c>0$. With $c=0,C>0$ even the zeroth powers fail to sum. The probability in (175) is charged before applying Markov. There is no comparable estimate from the count of grid points alone.

### 1.59 A further logarithm from unit intervals at the terminal ordinate

**PROVED-FULL [implication | unchecked | class].** In all the conclusions of §1.54 one may replace $R_m$ by
$$
                 R_m^+=\frac{S_m^{3/2}}{\log S_m}.                           \tag{179}
$$
Here is a way of keeping the location of the terminal sum without resolving it by short intervals in each of its many blocks. Write $R^+=S^{3/2}/\log S$. The statement replacing (161)–(162) that we need is the following. For each fixed exceptional-mass budget and each fixed $a>0$, use an event of surviving rows of complement within that budget as in §§1.55–58. Then
$$
     \mathbb E_0\left[\mathbf 1_{\rm surviving}
                          \sum_{i:A_i>a/R^+} A_i\right]\ll \frac{1}{a} .       \tag{180}
$$
Use the unweighted dyadic normalization $X^{-2}$ for $\mathbb E_0$. The implicit constant depends on the budget, but is independent of a for $a\ge1$. It follows that on any prescribed rows where $r/R_m^+\to0$ in measure the sum over **any** r rectangles goes to zero in measure. Indeed the total is bounded by $ar/R^+$ plus the sum in (180). First take the budget small, then a large and finally the conductor large. The assertion also holds for long logarithmic measures. Equivalently one can take r at most a sufficiently small constant times $R_m^+$ and get any fixed small reading outside any fixed small exceptional mass. This is exactly what is needed in place of (162).

**A unit interval version of (171).** Add $|Y(t,k)-y|\le1$ to the constraints in (171), for any real y. Then the bound improves to
$$
                 \ll \frac Lk\,\frac{\log S}{S^{3/2}},                     \tag{181}
$$
uniformly in y, retaining the failure gains. In the independent model with only the early constraints of (166), the *unnormalized restriction of the tilted probability* to this event of (166) has $Y_n$-mass $O((\log S)/S^{3/2})$ in **every** unit interval. Indeed in the last step of §1.55 the middle third must now land in an interval of length one. Both survival bounds are unchanged. This holds with any of the fixed enlargements used for the early polynomial.

To transfer this estimate we must localize the **total** $Y_n+U_k$. Choose a fixed nonnegative smooth density g supported inside $(-1/4,1/4)$. On $|x|\le1$ the absolute value of $\int g(u)e^{iux}\,du$ is at least $\cos(1/4)$. In this integral with $x=Y_n+U_k-y$, replace $e^{iuY_n}$ by its Taylor polynomial of degree $\lceil S^2\rceil$ and each $e^{iuZ_h}$ by its Taylor polynomial of degree $d_h$ as in §1.56. Write $P(u)$ for the **product of late polynomials**. On the early and late controlled ranges the total absolute error of the replacements is below $1/4$ for large $k_0,S$, by the uniform factorial bounds and summability over h. Hence four times the squared modulus of the resulting integral is a nonnegative polynomial majorant for the extra unit constraint on these ranges. The factor $e^{-iuy}$ causes no degree cost. The two new products fit the same strict length estimate after increasing $k_0$ and decreasing $c_4$. The monomial inequalities concern total degree times the corresponding log lengths, before any integrations in u. Use this additional factor with the early and late majorants for (171) on $Y_n\ge n-D\log S$. On its complement just use the $q=3$ argument there, whose saving is more than enough.

After passing to independent phases, for fixed late labels put
$$
                f(x)=\int g(u)e^{iu(x-y)}P(u)\,du .
$$
Plancherel for f and its derivative and the elementary unit-interval supremum inequality give
$$
       \sum_{j\in\mathbb Z}\sup_{[j,j+1]}|f|^2
         \ll \int_{-1/4}^{1/4}|P(u)|^2\,du .
$$
Write $H^2$ for the integral on the right. In the expectation over early phases, restoring $e^{iuY_n}$ inside the integral costs $O(H^2\exp(-c S^2\log S))$ in absolute mean with the early exponential and path polynomials included. To check this, use Cauchy in u and the Taylor remainder bound in §1.56 uniformly for $|u|\le1/4$. The polynomial and exponential in the early variable have bounded or $e^{O(S)}$ fixed norms on the cube of that proof. Outside the cube use its doubled-interval bound with the extra $e^{C|Y_n|}$. The same estimates restore the early squared Taylor weight to a constant times $e^{2Y_n}$, up to the indicated error. On the cube the path polynomial is at most two and off the enlarged event there it is $O(S^{-38})$. Now apply the unit-interval early mass estimate to $|f(Y_n)|^2$. The early expectation is
$$
                \ll e^n H^2\,\frac{\log S}{S^{3/2}} .
$$
There is no supremum bound on a derivative of the **late** product in u in this proof.

Under the late tilt, H has all fixed norms uniformly bounded. Indeed the Taylor remainder bound with the subgaussian block estimate gives $\|P_h(u)\|_r\le1+O_r(e^{-c_r d_h\log d_h})$ for each block polynomial, since the exact phase has modulus one. Multiply by independence and use Minkowski. The earlier late polynomial ratio bound holds in each fixed norm by the same proof. Hölder therefore accommodates $H^2$ with this ratio and the single failure multiplier of bounded second norm, retaining its full exponential saving. This proves (181). An additive approximation error in the *indicator after averaging*, even a small fixed constant, would not give (181). The squared integral is used as a majorant **before** the average.

**From (181) to (180).** For $k>\log S$ use the squared budget of §1.58 times $R^+/a$. Otherwise a candidate must have
$$
                   Y\ge y_0=\log(a L/(C k R^+))-Ck
$$
by (176). This is inside the high range for a sufficiently large fixed $C_1$ and any fixed a for large S. On $y_0+j\le Y\le y_0+j+1$ use $e^Y\le e^{2Y-y_0-j}$ and (181). Summing the geometric series and charging (175) as before gives a bound on (180) of
$$
           O\left(\sum_{k\le\log S}
                     L\frac{k}{L} e^{Ck} e^{-y_0}\frac L{k R^+}P(k)\right)
              \ll\frac1a\sum_k k e^{2Ck}P(k)\ll\frac1a.
$$
This proves the claimed improvement. Any fixed additional power of k in (180) is harmless.

**Small checks.** With $U=0$, the square of the integral is one at the centre when the exact phase is used, while a density constant on $[-1/4,1/4]$ gives a zero at distance $4\pi$. The latter is just an elementary example of separation, with the smooth proof using only the central lower bound and Plancherel. The first-mean tail in (180) allows $R^+$ equal weights $1/R^+$ to pay for a unit reading. It excludes this for $o(R^+)$ equal weights of that size. We have not shown that any actual family attains the rate.

### 1.60 A square-integrable bound at the pairing endpoint

**PROVED-FULL [theorem | unchecked | class], under the assumptions of §1.8.** Use the same adaptive contours. For each fixed $d\ge0$ there are nonnegative random variables $G_m$ with
$$
      \sum_i k_i^d A_i\le L^{1/4} G_m,\qquad \mathbb E_0 G_m^2\ll_d1 .       \tag{182}
$$
The inequality holds outside **vanishing** exceptional mass. We use the same contours on the intersection with the surviving rows of (180). The second-moment constant in (182) does not depend on their fixed exceptional-mass budget. This distinction matters for the endpoint. The same estimate holds with any fixed nonnegative power of $m/\varphi(m)$ inserted in the expectation.

**Which exceptional sets can be removed.** The coarse mesh (25)–(27), the tests at $b\ge k_*$, and the early parts of (172) only discard $o(X^2)$ rows. For (182) we use no $B_0$ cutoff and we can replace (164) by $|Y_n(t_i)|\le C S$ at all $O(L)$ grid points. The same elementary moments with a sufficiently large fixed C give a vanishing discard. In (173) keep the following additional real sum on the right, with its sign
$$
                 Q(t_i)=\Re\sum_{2\log p\le e^n}
                         \frac{a(p,2)\psi(p)^2}{2p^{1+2it_i}} .
$$
Use the actual trace including the finite fixed bad primes. The part of the common square polynomial beyond this cutoff has supremum tending to zero in second mean by the derivative estimate there. The smooth-weight error likewise tends to zero simultaneously in k. So (176) holds with $Y(t_i,k)+Q(t_i)$ in place of Y and a fixed C outside $o(X^2)$ rows. Also $|Q|\ll S$ deterministically by the prime sum. On the earlier surviving rows one can still absorb Q as in (173), increasing the fixed constant. In defining (174) no width or test depends on the $B_0$ cutoff or this latter bound on Q. The log penalties on horizontal crossings use only the local counts. Use identical boundary choices for both estimates.

**A two-point estimate.** At any two grid centres t and u with candidate widths $k/L,h/L$, impose the two early bounds $|Y_n|\le C S$ and the two controlled tails from §1.56. On the all-character probability space at m,
$$
 \mathbb E\Big[
      e^{Y(t,k)+Q(t)+Y(u,h)+Q(u)}\,;\,\text{these constraints}
           \Big]\ll L^{1/2}(1+\min(L,1/|t-u|))^{1/2}.                       \tag{183}
$$
At coincidence take the minimum to be L. A single late failure anywhere as in (172) or of a late block again gives the factor $O(\exp(-c'b\log b))$. Here $k,h\le4k_*$.

For the normalizer in the independent model, set
$$
             b_p=a_p\left(p^{-it}\mathbf1_{\log p\le L/k}
                              +p^{-iu}\mathbf1_{\log p\le L/h}\right)
$$
at good primes. The log normalizer is at most $\sum |b_p|^2/(4p)+O(1)$ even with Q. Indeed the first harmonics give this quadratic term, all second harmonics are centred, and the extra terms are absolutely summable by $O(p^{-3/2})$. Deletion can be removed in the **combined nonnegative square**. The two unmixed terms together cost at most $S/2+O(1)$. For $z$ bounded and $2\le T\le L$ we have
$$
       \sum_{\log p\le T}\frac{|a_p|^2}{p}\cos(z\log p)
                 \le \log(1+\min(T,1/|z|))+O(1).
$$
Use fixed-field Chebotarev with its integrable remainder on the log scale, or the fixed-field prime estimate under the stated ERH. Partial summation gives the integral of $\cos(zv)/v$ starting at a fixed positive lower bound with bounded error uniformly for bounded z. Use the absolute bound through $1/|z|$ and integrate by parts thereafter. With the factor $1/2$ this gives (183) in the model before inserting any constraints.

Transfer the two exponential factors by the positive Taylor majorants of §1.56, using the early sum including Q at each point. The early centred summands including Q have total squared ranges $O(S)$ and the strict log length is still $O(S^2 e^n)$ there. The late tilt now involves the sum of two real polynomials, one for each point. Under this tilt every block at either point has bounded mean and a uniform subgaussian bound after centring. This follows as before from the $O(p^{-1/2})$ bound on the new phase mean. Across dyadic blocks the pairs remain independent. Hölder on each pair gives the required bounded norms for the product of both polynomial ratios, with summable errors in the degrees. Hölder again for a failure gives the claimed gain. No separate extension to all characters is made for one centre **conditional** on the other. Both centres and the failure fit simultaneously into the length estimate with the fixed choices enlarged or decreased once as in §1.59. This proves (183).

Apply the failure gain at the **larger** of the two widths, if it exceeds $4k_0$, with the union in (175). Repeated centres are allowed. For each possible pair of centres the scale sum is bounded after extracting the right side of (183), since
$$
             \sum_{h,k} (kh)^{1+d} e^{C(k+h)} P(\max(k,h))<\infty.
$$
On the $1/L$ grid,
$$
       \frac1{L^2}\sum_{i,j}(1+\min(L,L/|i-j|))^{1/2}\ll1 ,
$$
including the diagonal $O(L^{-1/2})$. Therefore the second moment of $L^{-1/4}\sum_i k_i^d A_i$, with zero on the vanishing discard, is bounded. The same proof applies at each m with normalization by the number $\varphi(m)$ of all characters, majorizing the nonnegative quantities after the discards on primitive rows. Sum with any fixed power of $m/\varphi(m)$ by the bounded dyadic means of these powers. This gives (182).

**Checks.** At a single undeleted prime with equal first harmonics the quadratic term is $|a_p|^2/p$, twice the sum of the two separate quadratic terms. With opposite harmonics it is zero. Dropping a prime after expanding only the cross term would not respect this upper comparison. Replacing the square-root power in the grid sum by the first power gives logarithmic divergence even away from the diagonal. The use of the first-power costs $A_i$ in (182), as opposed to (178), is essential.

### 1.61 The endpoint with arbitrary fixed constants

**PROVED-FULL [implication | unchecked | class].** Besides §1.8 this uses the scalar comparison in R10 §§1.63–68. We give its exact role below. In (160) one can use $R_m^+$ and allow assignment distance
$$
                             H l^{-5/4}                                    \tag{184}
$$
for **every fixed** $H>0$. The lower-mass constant can depend on H. More precisely, take the adaptive rectangles for a closed interval strictly inside I, working in an enlargement still inside I. Use any fixed H and $d\ge0$. On a rectangle i call a matching of its poles to distinct zero copies admissible if the distances are at most
$$
                         H(1+k_i)^d l^{-5/4}.                               \tag{185a}
$$
A rectangle with all poles assigned is good for this comparison. A failing rectangle need only contain one unassignable copy, irrespective of the multiplicity. Count the failing rectangles, setting this count to zero on the vanishing exceptional set of §1.60. Under nonmatching the conclusion of (160) holds with this count and $R_m^+$. Any prescribed compact interval with nonempty interior can be used. Only the **inner** interval is needed for the frequency test. A positive mass of failures also proves the claim for (184), since assignments at that distance cannot cross boundaries, and the rectangles lie inside I. This version will allow for resolution depending on local occupancy.

**Proof.** Suppose otherwise. By a diagonal choice there are long logarithmic blocks with the count divided by $R_m^+$ tending to zero in measure on the prescribed rows. Indeed if no positive constant works, take successive thresholds tending to zero and blocks with the mass above that threshold less than twice the threshold. Choose K as in R10 §1.53, nonzero with smooth transform supported strictly inside the inner interval. Use the limiting laws (203) of R10 as in its §1.74. Retain $G_m$ of (182) with exponent $d+1$ along with the waves, weights and labels. The same assumption on the count holds for every fixed J of that formula, since dividing the two endpoints by J changes total mass on the symmetric difference by $O_J(1/\log(Y/Z_0))$. Extract jointly for countably many J. The limiting nonnegative variable G has finite second moment by (182), by block summation and truncation.

For a radial shift t, angle $\theta$ in a fixed compact subinterval of $(0,\pi)$ and order of differentiation $j=0,1$, put
$$
          V_j(t,\theta)=\int K(v)\,\partial_\theta^j
                              \mathcal D(e^{v-t+i\theta})\,dv ,
$$
using the limiting wave $\mathcal D$ of R10 §1.67. Then on the prescribed rows,
$$
           |V_j(t,\theta)|\le C_{K,H,d}\,G
              \qquad(t\in\mathbb R),                                       \tag{185b}
$$
with a constant uniform on that angular compact. To see this, take one **fixed** shift and angle. In the contour calculation of §1.54 the sum over failing rectangles goes to zero in measure by (180). All other rectangles meet the hypotheses of the local product correction. Its boundary multiplier is bounded by $C H(1+k_i)^{d+1}L^{-1/4}$ using (173), (185a) and the boundary distances. Even the maximum of this bound tends to zero. After summing, (182) therefore gives the claimed right side at finite conductor, up to an error tending to zero in measure. The other contour factors admit a limiting upper bound independent of **which fixed shift** was taken. Indeed the shift costs at most $\exp(O(k_* |t|/L))$ on the inner contours by $r^{1/2-s}$, and an angular derivative costs a fixed factor on the compact spectral interval by the wave formula. The gap estimates on the outside contours apply for each fixed t, also with that derivative. No estimate uniform on shifts growing with m has been invoked.

The R10 truncation bound (166) permits passage to the law for these readings together with G. Explicitly, first truncate the v integral on a fixed compact set and pass by continuity. The remaining part up to the growing truncation has arbitrarily small first mean as that compact increases by the polynomial bound there and the Schwartz decay, and similarly in the limit by R10 (204). The prescribed arc boundaries have zero limiting mass. This passes the inequality by testing its positive excess with a bounded continuous cap. Use rational t simultaneously and continuity of the limiting integral on compact sets as in R10 §1.74. Alternatively each fixed angle suffices, followed by integration over angles. This proves (185b).

**The precise earlier input.** In the R10 comparison from R10 (206) to R10 (208) the consequence needed from finite frequency support was the existence of a **single square-integrable bound in t** on this prescription. For clarity, at each fixed choice of the divisors and angle in R10 (207), there is a scalar expectation on this law. Apart from fixed coefficients, the cutoff and phases of modulus at most one, it pairs $V_j(t-\log(rl),\theta)$ with a weighted direct polynomial in conjugated labels at $A\le t\le A+1$. Here r and l refer to the divisors there. By R10 (198), (202) and the conditional marginal of R10 (203), this polynomial **including the weight** tends to zero in first mean and has bounded second mean. On $G\le B$ use the first assertion and (185b). On $G>B$ use Cauchy and the second assertion to cost at most a constant times $\|G\mathbf1_{G>B}\|_2$. Let B increase. This proves vanishing of each such pairing with arbitrary dependence of G on the labels. The angular domination and the summable tail over J are exactly the ones after R10 (207). In particular the latter uses the old wave bounds before applying (185b), so a new uniformity in J is unnecessary.

Consequently R10 (206) holds. Its open-product uniqueness argument, R10 (208) and the norm implications (180), (183)–(184) **of R10** give a match. This contradicts the premise. Thus this endpoint implication does use more than the nonzero-reading input (159). It needs the scalar comparison with the direct probe. It does not require a quantitative rate of equidistribution for a growing set of labels. This proves the assertion.

**Controls.** For independent or dependent random variables the upper comparison works with a fixed $L^2$ bound in the sense of domination by a single variable, not just bounded second moments for a sequence. For example on a unit interval take $f_n=\sqrt n\,\mathbf1_{[0,1/n]}$. Its first mean tends to zero, its second norm is one and it pairs to zero with any fixed envelope in $L^2$. Yet its pairing with itself is one for every n. The nonnegative envelope $x^{-1/2}$ would give pairing two, and is outside $L^2$. These examples distinguish the two hypotheses precisely. A single pole paired to a zero at distance $2l^{-5/4}$ is admitted in (184) at $H=2$ and excluded at $H=1$. Endpoint constants cannot simply be dropped from the assertion.

### 1.62 A common endpoint for the three tests, with a larger Brox margin

**PROVED-FULL [implication | unchecked | class].** Keep the premises of §1.61 and, for IR74b, the comparison (73). For any fixed $b_1,b_2>0$ take
$$
           \epsilon=b_1 l^{-5/4},\qquad P=\lceil b_2 l^{5/4}\rceil,\qquad
               J_l=1+\frac{\log l}{\log\log l} .                            \tag{186}
$$
In every sufficiently long logarithmic block with large lower endpoint, nonmatching forces a common positive mass of prescribed rows where **each** of the following is at least $c R_m^+$, with the same choice of row.

1. The negative index at (34) and hence at R10 (263), with the stated errors and sufficiently large fixed matrix constant.
2. The one-sided reading of §1.7, continuously or with its permitted grid, on a fixed interval, and its first-prime variant (22) with $l^2$ replaced throughout by $1/\epsilon$.
3. The number of eigenvalues in (73) below $-c' P/J_l$ for sufficiently small fixed $c'>0$, even on the last-half compression.

Use the selected compact interval in $|t-a|<1/2$ inside the prescribed measurement interval, or choose the matrix centre accordingly. Constants can depend on these choices. In the third test one may replace $c'/J_l$ by any positive $o(1/J_l)$ without knowing $c'$. Thus at this endpoint even the threshold $-P/\log l$ works. The first-prime grid and full IR74b now use $\exp(O(l^{5/4}))$ as a prime cutoff. Only the first test here uses a polynomial cutoff in m. All three vanishing or small-count implications are still conditional on the indicated converse input.

**Proof.** Work on the rectangles of §1.61. Put $d=2$ in (185a), and use H sufficiently large depending on the scale constants and fixed comparison data. The number of orders within $2/l$ of any point of rectangle i is $O(k_i)$ by (173). Also $k_i\ll J_l$ and the horizontal boundaries avoid orders by $c_0/L$. The failing rectangles number at least $c R_m^+$ on the rows in question. For the first test use the components of §1.54. No component can cross a boundary, so each failure requires a negative component, since $O(l^{-3})$ is admissible.

For the second and third tests form components separately inside each rectangle by joining consecutive orders at gap at most
$$
                       g_i=A(1+k_i)l^{-5/4}
$$
for a sufficiently large **fixed** A. These too cannot cross a boundary. Each has diameter $O(A(1+k_i)^2l^{-5/4})$, admissible by the choice of H. Choose one component of negative total in each failing rectangle. Let $B_i$ be its closed span extended by $g_i/3$ on each side. These intervals are disjoint and contained in the respective rectangles in ordinate. On $B_i$ integrate the negative of the smoothed signed measure. Member columns lose at most $O(\epsilon/g_i)$ each and all other columns within $2/l$ contribute at most that much each, by the tail estimate of §1.7. There are $O(k_i)$ of these columns altogether. The remaining tails contribute $o(1)$ uniformly by (25), inverse-square decay and the unit counts farther out. For example within a fixed enlargement their sum at a point is $O(\epsilon J_l l^2)$, multiplied by length $O(J_l^2 l^{-5/4})$. These estimates hold on the grid too, with length increased by one step. Thus the loss is $O(b_1/A)+o(1)$, less than half the integer deficit if A is large. Sum on the disjoint intervals. Use the second-norm error of (22) as in §1.54 to keep the finite statistic simultaneously.

For the Brox comparison, first retain only the signed terms at distance $\le 2/l$ from the selected component. Write $A_i^{\rm near}$ for their last-half matrix, omitting the allowance. Equations (72), (75) give
$$
       \int_{B_i} \langle (A_i^{\rm near}/n_P)u(t),u(t)\rangle\,dt
                                      \le -c_1/P.                            \tag{187}
$$
Indeed the member terms have kernel integral $(4\pi/h+O(1/(P g_i))+o(1/J_l))/P$. Use the squared sinc tail and (72) on scaled lengths $O_{A,b_2}(J_l^2)$. The positive weight w is bounded away from zero and its variation on the component, even multiplied by the number of copies, tends to zero. Other retained terms have distance at least $2g_i/3$ from the integration interval. Their individual kernel integrals are $O(1/(P^2g_i)+|B_i|/P)$ by the central estimate of §1.27. The total errors are therefore $(O(1/(A b_2))+o(1))/P$. Take A sufficiently large for both comparisons.

**A rank argument in place of point selection.** Let $T_i f=\int_{B_i}u(t) f(t)\,dt$ from $L^2(B_i)$ to the coefficient space. The Hermitian operator $T_i^*(A_i^{\rm near}/n_P)T_i$ has rank $O(k_i)$ and trace equal to (187). It therefore has a unit vector $f_i$ of Rayleigh quotient at most $-c_2/(P k_i)$. Use $v_i=\sqrt P\,T_i f_i$. The synthesis operator of these vectors has bounded norm independently of the number chosen. Indeed the $f_i$ on the disjoint intervals are orthonormal in a fixed compact and the dual estimate is
$$
             P\int_{\rm compact}|\langle v,u(t)\rangle|^2\,dt\ll\|v\|^2
$$
by the separated-frequency integral bound of §1.25.

Keep $\asymp R_m^+$ of the rectangles with intervals separated by more than $6/l$, reducing the constant. This is possible by the uniform lower bound $c_0/L$ on the rectangle lengths and the small size of the chosen components. Uniformly for $t\in B_i$ the absolute response of all omitted orders in (187), divided by $n_P$ as there, is $O(J_l l^{-\delta}+1/l)$ for some $\delta>0$ by (70) and (25) just as in §1.27. The same estimate applies to the absolute tail at distance at least $1/l$ about t. The full absolute response is $O(J_l)$. Thus by Cauchy in the absolute measure, between $t\in B_i$ and $u\in B_j$, $i\ne j$, the mixed kernel divided by $n_P$ is $O(J_l l^{-\delta'} )$ for some $\delta'>0$, using that at least one distance is $\ge1/l$ for each order. For the omitted part on a single $B_i$ both factors have the tail bound. In passing to $v_i,v_j$ these bounds lose at most $P\sqrt{|B_i||B_j|}=O(J_l^2)$ by Cauchy. The allowance costs $O(l/P)$ in the scaled form on the whole synthesized space. All errors together have norm $o(1/J_l)$ on the chosen coefficients since $R_m^+=O((\log l)^2)$. The near terms on the diagonal give $-c_3/J_l$ or less. Bounded synthesis and min–max prove the third claim. This argument retains the original diagonal allowance in the final comparison.

**Controls.** A negative trace $-1/P$ in rank r forces an eigenvalue at most $-1/(rP)$. The scalar matrix $-I_r/(rP)$ meets equality and excludes an improvement by trace alone. At rank one equality occurs for a single projected negative column. If two failing rectangles were permitted to use the same positive copy across a shared boundary, the assignment conclusion could fail already for two poles and one zero. The boundary distance in §1.57 and the count of distinct zero copies rule this out.

### 1.63 A coherent Euler obstruction just beyond the square

**PROVED-FULL [counterexample | unchecked | class], conditional on the genuine top-field location hypothesis.** The example in (79) paid for its negative spectrum with a nonunitary Euler factor. We can retain **unitary roots from the very same finite group at every prime**, even with one choice shared across all twists. We can retain the actual Euler products of all permutation characters and all the top cyclotomic zetas. There is a precise cost elsewhere. The new meromorphic continuations obey reflection near the line only to a specified accuracy, and need not be holomorphic on the induced Hecke characters. This countermodel is to a list of information requirements. It is **not** an alternative Galois representation.

Use either of the following fixed inputs, with $\chi$ the indicated irreducible doublet, and (as everywhere in this paragraph) assume §1.1 on the original field.

* Use the binary group of §1.5 and the original a, for instance the 41959 input with its stated inherited local data. We do not need to assume that this doublet matches.
* For a comparison in which the original signed matrices are **provably positive semidefinite under location**, use the real dihedral construction of §1.64. This one even preserves **all absolute coefficient values** at every n.

Write $U\to\infty$, $Y=e^U$, $Z=e^{U-\sqrt U}$, $D=U^{3/4}$ (allow an increase of at most one to avoid the countable exceptional set in §1.66) and
$$
                 \Omega=2U+D,\qquad \mathcal P=\{\psi\bmod m
                    \text{ primitive}: Z\le m<Y,\ (m,M)=1\}.                \tag{188}
$$
Take M as in §1.1, including the ramified primes. Both parities and all prescriptions are included, and $\log(Y/Z)\to\infty$. For each such block there is **one** altered list of unramified conjugacy classes on the primes, used in every representation and under every twist. The bad data are unchanged. Use a tilde for the altered data.

1. All changes are at $p>e^\Omega$. Thus the genuine input through $m^2$ is untouched for **every** measured row. In particular (97)–(98), (133)–(134) as tests involving only their specified prime labels, and every shorter prime measurement are unchanged. At each modified prime the new class is obtained by raising the old element to a power coprime to its order. The finite local polynomial, determinant, gamma, conductor and twist root assignments use the original group rules. The determinant for $\chi$ is unchanged prime by prime. Every rational-valued character has the *original polynomial* at every prime. The top zeta inputs are unchanged even after adjoining arbitrary roots of unity.
2. For every fixed $b\ge0$ there is the estimate
$$
           \sum_{p:\,\mathrm{changed}}\frac{(1+\log p)^b}{p}
                                      \ll_b e^{-c D}.                      \tag{189}
$$
In particular the signed harmonic agreement of (124) by itself would not expose the example. The second-moment prime budget (94) holds with a sufficiently large growing authentic prefix as in §1.33. Twisted prime sums still have square-root cancellation with fixed powers of logarithms in the sense made precise in §1.65.
3. Use the **actual Euler products** of this list, with every prime power and the old ramified conventions. For every irreducible $\tau$ and primitive Dirichlet twist $\eta$ they continue meromorphically to $\Re s>1/2-cD/\Omega$. In this region the only changes in their divisors are signed integer combs on the line. For the measured rows the quotient of the two L-functions of the doublet has the form
$$
   \frac{\widetilde L(s,\chi\otimes\psi)}{L(s,\chi\otimes\psi)}
       =C_\psi(s)\exp E_\psi(s),\qquad
   C_\psi(s)=
      \left(\frac{1+z_\psi e^{-\Omega(s-1/2)}}
                  {1-z_\psi e^{-\Omega(s-1/2)}}\right)^{2J},\qquad
   z_\psi=\pm1 .                                                            \tag{190}
$$
Here J is a sufficiently large fixed positive integer, and $E_\psi$ is analytic in this region. There are absolute positive constants c, possibly decreased from line to line, such that on $|\Re s-1/2|\le cD/\Omega$, $|\Im s|\le e^{cD}$ the analytic factor is $1+O(e^{-cD})$, with the same error for any fixed number of derivatives on a slightly smaller region. Thus after cancellation of divisors the completed functional equation with the prescribed original root number has multiplicative error $1+O(e^{-cD})$ there. This includes its phase. Nevertheless that equation **cannot hold exactly**. These statements do not postulate analytic continuation on the whole plane.
4. For **each fixed $B>4$** and all sufficiently large U, on **every** row of (188) the prime-power Toeplitz matrix formed by R10 (258) from the new labels, and also the signed order matrix formed by (12) from the actual new divisors, each have at least $c_B l$ eigenvalues below $-c_B l$. Here $l=\log m$, and the centre a is any fixed real number. The two matrices agree entry by entry up to $O_B(e^{-cD})$. In contrast, through size $n\le4l$ both differ from the original size-n matrix by at most $O(e^{-c\sqrt U})$ per entry. These errors are smaller than $\exp(-B_0(\log l)^2)$ for every fixed $B_0$. The same J works for all fixed $B>4$. The true and altered matrices on the dihedral input thus have opposite answers to tightness at R10 (263), on these long blocks, despite the stated agreements.

The construction is triangular in the block. It preserves identities of characters at every prime, including exterior and symmetric powers, since it is defined on **classes**. No Frobenius map from a number field for the modified list is asserted. In particular the exact Hecke identities involving **global** induced L-functions are not among the retained data. Sections 1.64–67 give the construction and its precise limitations.

### 1.64 The two class changes and the positive comparison field

For the binary group use the order notation of the table in §1.5. In the dihedral case use a rotation R of order 1024 and a reflection S. There are one or two ordered pairs of classes. A switch interchanges the two classes of its own pair. Write $s_p=+1$ in the first class of each pair and $-1$ in the second. The difference of the two values of $\chi$, first minus second, is the same positive number d on each pair. The list is
$$
 \begin{array}{c|c|c|c}
   &\text{pairs}&d&\text{total density }\alpha\\\hline
   \mathrm{SL}_2(5)&(10_a,10_b),\ (5_b,5_a)&\sqrt5&48/120\\
   \mathrm{Dih}\ (|G|=2048)&([R^{128}],[R^{384}])&2\sqrt2&4/2048 .
 \end{array}                                                               \tag{191}
$$
Each switch is the cube on these classes. Every one-dimensional character is one on them, by perfectness in the first case, and the even rotation powers in the second. The two members of each pair have equal size. For every irreducible $\tau$, let $d_{\tau,i}$ be its corresponding difference on pair i. The number
$$
              c_\tau=\frac1{\alpha d}\sum_i
                  \frac{|C_{+,i}|+|C_{-,i}|}{|G|}\,d_{\tau,i}                \tag{192}
$$
is integral in these examples. Indeed on the binary list it is 1 on a, $-1$ on b, and zero elsewhere. On the ordinary triplets the two differences cancel because the lifts of order five and ten are negatives of one another with the pairing order reversed. On the remaining rows they vanish separately. In particular the surviving direction is exactly the difference of the two spin doublets. On the dihedral list take the doublet induced by the primitive character $R\mapsto e^{2\pi i/1024}$. The other two-dimensional rows correspond to exponents $j=1,\ldots,511$ with trace $2\cos(2\pi jv/1024)$ on $R^v$. On these two classes their differences are zero or $\pm2\sqrt2$. This also proves that the target trace at every switched prime has simply changed sign there. With determinant fixed, the recurrence then multiplies the coefficient at $p^v$ by $(-1)^v$ and preserves every absolute coefficient.

**Existence of the real comparison field.** Here is an elementary class-field construction to identify the positive comparison independently of the icosahedral question. Use $F=\mathbb Q(\sqrt2)$ with class number one by the real quadratic Minkowski bound $\sqrt8/2<2$, and units generated by $-1$ and $1+\sqrt2$. For the latter use the least positive unit greater than one, which is $1+\sqrt2$ by the norm equation and $u-\bar u=2b\sqrt2$. Choose a rational prime q splitting completely in the normal closure of
$$
               F(\zeta_{2048},(1+\sqrt2)^{1/1024})
$$
by Chebotarev. In the finite ray modulus $q\mathcal O_F$ take the two split residue coordinates, their ratio in $\mathbb F_q^\times$ and its quotient by the 1024th powers. This gives a cyclic quotient of order 1024 of the ray class group because the two coordinates are independent before taking units, and both images of every unit are 1024th powers by the choice of q. There is no infinite part to the modulus. By abelian class field theory the corresponding field K is totally real and cyclic of degree 1024 over F. The nontrivial automorphism of F preserves the kernel and acts by inversion on the quotient, so K is normal over the rationals. Inertia at 2 has order two and maps onto $\mathrm{Gal}(F/\mathbb Q)$ because $K/F$ is unramified there. This splits the extension and gives the stated dihedral group. This argument requires no search through finite groups.

Thus the comparison doublet is scalar at infinity. Its twists are induced from nontrivial finite-order Hecke characters over F. Even an abelian twist cannot cancel the primitive character on the commutator subgroup. They are entire, so the original (12) is PSD under §1.1. The same induction proves that producing an actual pole for this changed row rules out its being another genuine realization with the stated dihedral character.

**Exactly fixed functions.** A rational-valued character takes equal values on a group element and its cube whenever that power is prime to the order, by cyclotomic conjugation. This applies also to every power of the element in question. Newton identities therefore preserve the whole Euler polynomial even for permutation tests with no class averaging. Tensoring such a test with any Dirichlet character changes neither the assertion nor the local comparison. For $K(\zeta_h)$ one can use the regular character of the actual fiber product over $K\cap\mathbb Q(\zeta_h)$. The switched classes have the same image there, since the intersection is abelian. At a changed p unramified on both sides, the order of the pair is the least common multiple of the two orders and is unchanged. At $p\mid h$ the inertia subgroup lies wholly on the cyclotomic side since p is unramified in K. The order of Frobenius modulo that subgroup is again the corresponding least common multiple. In the regular action the local polynomial is determined by the inertia size and this order, since inertia orbits all have the same size and the cycles on them have that order. Bad data of K are untouched. This proves the asserted equality for **every** top zeta. It does not imply equality on arbitrary joint subgroups of the fiber product.

**Small class checks.** On $10_a$ the changed doublet value is $1-\phi$ instead of $\phi$, their difference having absolute value $\sqrt5$. On $5_b$ the original value is $-(1-\phi)$ and the new one is $-\phi$. Original minus new is $\sqrt5$ on each of these two starting classes. The two powers see identical fixed-space dimensions on every permutation test. Sending a generator of order ten to its **square** instead reduces its order to five, which is detected even in the regular representation. In the dihedral case $2\cos(\pi/4)$ changes to $2\cos(3\pi/4)$ and the square power trace is zero at both classes.

### 1.65 Producing the first-prime changes with one shared class list

We prove a simultaneous approximation by sparse switches. Write $\mathcal A$ for the finite group of primitive Dirichlet characters belonging to the abelian quotient of G, with products taken in primitive convention. For primitive $\eta$ put $z(\eta)=z_\psi$ if $\eta\bar\psi\in\mathcal A$ for some $\psi\in\mathcal P$, and put $z(\eta)=0$ otherwise. There is at most one such $\psi$, since their conductors are prime to the ramified primes. We will choose $z_\psi=\pm1$ constant on conjugate pairs.

For **all positive odd** r take
$$
 \begin{split}
 T&=r\Omega,\qquad x=e^T,\qquad \lambda=e^{-rD/8},\qquad
      \mathcal I_r=(x,xe^\lambda],\\
 F_r(y,t)&=\int_x^y u^{-1/2-it}\,du,\qquad
     M_r=F_r(xe^\lambda,0)\asymp e^{T/2}\lambda.
 \end{split}
$$
Use only primes in the specified classes in these disjoint intervals. For a character $\tau$ write $\delta_\tau(p)=\tau(\widetilde{\mathrm{Fr}}_p)-\tau(\mathrm{Fr}_p)$. For all irreducibles, all primitive $\eta$ of conductor $\le e^{T^2}$, every $|t|\le e^{T^2}$ and $x\le y\le xe^\lambda$ we have
$$
    \sum_{x<p\le y}\frac{\log p}{\sqrt p}
                        \delta_\tau(p)\eta(p)p^{-it}
        =4J\Omega\, c_\tau z(\eta)\,\frac{F_r(y,t)}{M_r}
                              +O(e^{-c rD}).                                 \tag{193}
$$
There is no target on even bands. Since $z_\psi$ is real and r odd, $z_\psi^r=z_\psi$. The number of changed primes in each interval can be taken to be
$$
                         O(T^{12}Y e^{T/2}).                                \tag{194}
$$

**Genuine prime estimate.** For each fixed class function R on G that is a linear combination of the indicators in (191), and any Dirichlet $\xi$ of modulus at most $e^{2T^2}$, the sum with R in place of $\delta_\tau$ in (193) is
$$
              \mathbf1_{\xi_{\rm prim}\in\mathcal A}
               \left(|G|^{-1}\sum_{g\in G} R(g)\right)F_r(y,t)+O(T^{C}).
                                                                            \tag{195}
$$
Indeed by character decomposition a main term is possible only for a linear constituent cancelled by $\xi$. All linear characters are one on the indicated classes, giving precisely this coefficient. For completeness one can obtain the error as in (4) even with sharp endpoints. Smooth the two log endpoints in widths $1/x$, enlarging outside if necessary, at cost $O(T/\sqrt x)$ per endpoint by counting integers. Alternatively convolve the interval indicator with a smooth compactly supported probability bump of that width. Its transform in the log variable is bounded by
$$
     C\min(1,1/|v|,x/|v|^2).
$$
Insert the shift t before using the log-ray explicit formula on the finitely many Hecke lines. By the unit counts and location the zero terms are $O((1+\log x)\log(2x\,\mathrm{mod}(\xi)(2+|t|)))$ up to a fixed constant. The gamma integrals satisfy the same bound by the digamma estimate. The pole at one gives the displayed integral, the one at zero is harmless. Powers of exponent at least two and omitted primes of the modulus cost powers of T by absolute summation. This proves (195), uniformly in the endpoints and shifts. This use of ERH concerns the **original** field only.

**Simultaneous signs.** Choose the signs of the conjugate pairs independently with equal probabilities and form the real sum
$$
                         S(p)=\sum_{\psi\in\mathcal P}z_\psi\bar\psi(p).
$$
There are $O(Y^2)$ terms. With a single choice, for all intervals at once one has
$$
                       |S(p)|\le Y T^4=:H_r
$$
on the primes there, and for $R_i$ the indicator of the ith pair, the sum in (195) with $R_i S$ in place of R and $\eta$ in place of $\xi$ is
$$
            z(\eta)\alpha_i F_r(y,t)+O(Y T^{C'}),\qquad
            \alpha_i=(|C_{+,i}|+|C_{-,i}|)/|G|.
                                                                            \tag{196}
$$
Indeed expand S and use (195) with $\eta\bar\psi$. Its main terms give exactly the stated expression. The errors are deterministic coefficients bounded by $O(T^C)$ before combination with the random signs. Apply the bounded independent summand inequality on real and imaginary parts, combining conjugate terms first. Choosing $C'$ sufficiently large gives failure probability $O(e^{-c_1 T^6})$ for each of the required estimates. One may discretize y and t with step $e^{-2T}$, including the two end values in y. There are $\exp(O(T^2))$ choices including characters. Interpolation in t costs at most the mesh times $O(T^{C'}Y^2e^{T/2})$ by absolute summation, and moving a y endpoint crosses at most one integer. For y use the already established bound on $S(p)$ for this single jump. The change of the continuous main term is harmless. The failure probabilities still sum to less than one over **all** odd r for large U. This proves (196). In particular using independent signs for a twist and its conjugate without making S real is unnecessary.

**Rounding to conjugacy classes.** With these signs fixed, independently switch each eligible prime with probability
$$
              \beta_r(H_r-s_p S(p)),\qquad
                      \beta_r=\frac{4J\Omega}{d\alpha M_r}.                 \tag{197}
$$
These probabilities are nonnegative and bounded above by
$C T^5\exp(-(r-1)U-3rD/8)$, hence below one. Conditional expectation of the change on pair i is
$$
               \beta_r d_{\tau,i}(S(p)-s_p H_r).
$$
The second term has no main term in (195), since the classes have equal size. Thus (196), (192) give (193) in expectation, with error $O(\beta_r Y T^{C''})=O(e^{-c r D})$. The baseline term $H_r$ in (197) is essential to keep probabilities nonnegative.

For the fluctuation at any tested tuple the sum of variances is bounded by
$$
    C T^2 e^{-T}\, e^T\lambda\,\beta_r H_r
                       \ll T^8\exp(-(r-1)U-rD/2)
$$
by counting even all the integers. Each centred summand has modulus $\ll T e^{-T/2}$. Bernstein's elementary inequality on the two real parts with threshold $e^{-rD/32}$ gives probability smaller than $\exp(-T^4)$ for all large U. Use the same net of size $\exp(O(T^2))$, including shifted t values. The union costs $\exp(O(T^2)-T^4)$ per band. The derivative bound for the switched and expected sums is $O(T^2e^{T/2})$ by counting integers. Interpolate as above, now using the absolute bound on a single switched prime for the endpoint jump. The expected number of changes is at most $C T^5 Y e^{T/2}$, so Markov also supplies (194) simultaneously by summability of $T^{-7}$. This proves (193)–(194), with a deterministic selection existing for each block.

Since $e^{-T/2}Y=e^{-(r-1)U-rD/2}$, (194) proves (189). It also bounds the change in any interval ending at v in (94) by $o(v/(\log v)^2)$ uniformly above the first altered prime. Indeed the intervals are widely separated and a ratio-two interval meets at most one, whose upper endpoint is comparable to v when it meets. Genuine Chebotarev has room in the error in (94). On any dyadic prime range $p\asymp W$ the prime changes with $\log p/\sqrt p$ weight and a Dirichlet twist of modulus and height at most $W^A$, A fixed, are $O_A(1+\log W)$ by (193), including partial intervals. Use the primitive character and remove the prime divisors of the modulus. Thus even the usual square-root upper bound with log losses on such intervals is respected by every class reading. A general class function is a fixed linear combination of irreducibles. This test retains no control of an exact zero expansion for the new Euler products outside the comparison proved below.

**Controls.** A pair of equally numerous classes with signed changes $-d,+d$ and switch probabilities $\beta(H-S),\beta(H+S)$ has mean change $d\beta S$ with the two classes given equal probability. Changing both signs of the S term to the same one gives mean zero. A real shared sign can be used even for a nonreal twist because conjugation leaves its selected pair in $\mathcal P$. If both $\psi$ and $\psi\lambda_0$ for a nontrivial $\lambda_0\in\mathcal A$ were allowed as separate targets, then their values would agree on the eligible primes and unequal prescribed changes there would be impossible. The exclusion in (188) prevents this.

### 1.66 The Euler product, its integer divisor, and the missing exact equation

Put $w=s-1/2$ in this argument. In absolute convergence the analytic logarithm of the ratio of Euler products is the sum over the changed primes of
$$
   \sum_{k\ge1}\frac{
     \tau(\widetilde{\mathrm{Fr}}_p^k)-\tau(\mathrm{Fr}_p^k)}
            {k p^{k/2}}\,\eta(p)^k e^{-k w\log p}.
$$
In particular powers use the new class **before** taking the kth power. At primes dividing the twisting conductor the zero convention is the actual omission at an unramified prime of the original input. By (194) the part $k\ge2$ converges absolutely when $\Re w\ge-c_2D/\Omega$, and is $O(e^{-c_3D})$ there. For example the total on band r is at most
$C T^{12}\exp(U-T/2+2c_2 rD)$ for $c_2<1/16$.

For the first primes, subtract on each odd band the atom
$$
          \frac{4J}{r} c_\tau z(\eta)e^{-T w}.                              \tag{198}
$$
For $\mathrm{cond}(\eta)\le e^{T^2}$ the remainder of this subtraction on $|\Re w|\le c_2 D/\Omega$ is at most
$$
             C(1+|w|)\exp(-c_4 r D) .                                      \tag{199}
$$
Use (193) at $t=0$ and partial summation with $e^{-w\log p}/\log p$. The bounded variation cost on that interval is at most $C(1+|w|)e^{c_2 rD}/T$. Replacing this weight in the main term by its value at x costs an extra factor $O(\lambda(1+|w|))$ with the same exponential upper bound. Take $c_2$ small compared with the constant in (193). These estimates hold throughout the larger half-plane $\Re w\ge-c_2D/\Omega$ with the same polynomial in $1+|w|$, by the same derivative bound. For a fixed $\eta$ the finitely many bands not covered by the modulus condition are entire finite errors, bounded on the same half-plane with constants depending on $\eta$ and U.

Therefore the remainders and the higher powers sum to a holomorphic function $E_{\tau,\eta}$ on an open half-plane containing the indicated strip after decreasing the width once. The exponential of the sum of (198) for $\Re w>0$ is
$$
     \left(\frac{1+z(\eta)e^{-\Omega w}}
                {1-z(\eta)e^{-\Omega w}}\right)^{2J c_\tau}.
$$
Indeed only odd powers occur in this logarithm and $z(\eta)\in\{0,1,-1\}$. Integrality in (192) now proves meromorphic continuation of each altered product through the line with the asserted **integer** change in order. This proves (190), and for $\eta$ in the measured range (199) gives the size estimates there, absorbing fixed derivative losses by Cauchy's integral formula. With the conjugate twist the same targets occur and $E_{\tau,\bar\eta}(\bar s)=\overline{E_{\tau,\eta}(s)}$ for these real characters.

For the target the poles added by (190) have order $2J$ at
$$
                    t_j=(\arg z_\psi+2\pi j)/\Omega
$$
on the line $s=1/2+it$, with zeros of order $2J$ at $t_j+\pi/\Omega$. As always these are *changes* and coincident old orders are added. The comb has the exact conjugate reflection $C_\psi(s)=\overline{C_\psi(1-\bar s)}$ as a meromorphic identity. Inside the fraction the variable is inverted, the sign disappears on taking an even power. All finite-dimensional determinant and conductor rules at ramified primes of twists are unchanged for the doublet since the determinant is unchanged. Hence the reflection **ratio** for its new completion with those data is precisely
$$
                     \exp(E_\psi(s)-\overline{E_\psi(1-\bar s)}) .            \tag{200}
$$
This proves the small error assertion, also at a removed common divisor by analytic evaluation of the ratio. In particular on the actual critical line the phase error has a continuous small determination on the specified range.

**Why exact reflection is excluded.** If (200) were identically one, the two analytic logarithms there would differ by a constant in $2\pi i\mathbb Z$. Reflecting the right-half-plane logarithm with this correction would continue it to an entire function bounded by $O_{U,\psi}(1+|s|)$ by (199), hence affine. On the far right the logarithm tends to zero on the real axis, so it would be zero. This is impossible. The first exponent $\Omega$ in the subtracted series has nonzero coefficient, while **every** changed prime has $\log p>\Omega$. Multiply the absolutely convergent series by $e^{\Omega w}$ and take $w\to+\infty$ to get the contradiction. Even choosing another constant root phase cannot fix this argument.

There is a second genuine obstruction. The class list has introduced poles on which a proper-subgroup induction can have negative order. For instance one can choose $\Omega$ off the countable set producing any coincidence of a nonzero $j\pi/\Omega$ with the old orders of any of these characters and their twists. One may vary D by at most one throughout (188)–(199), which has no effect on the estimates. Then at a new pole away from zero the added order functional is $-2J c_\tau$. On the binary group the corresponding virtual character is $-2J(a-b)$, whose restriction to a cyclic subgroup of order ten has both positive and negative line coefficients. In the dihedral case the pole already occurs in the induced doublet itself. Thus some nontrivial induced line has a pole. In fact at a new support point with top multiplicity zero, nonnegative restriction to **every** cyclic subgroup would force all restrictions to vanish by their common dimension zero, hence the order functional to be zero. Although the new top zetas are identical to the old ones, their use as positive **majorants for every inducing line** has been lost. This is an explicit failure and is not being attributed to a genuine top field. We can fix the change of D in advance, or omit this avoidance if only the signed matrix statement is needed.

**Boundary controls.** The even power in (190) preserves the phase. Using the first power alone at a nonzero target changes it by $-1$. Using the first-order term but dropping the higher odd bands would give the exponential of a single monomial, with no new divisor at all. The infinite list in (193) is what makes the integer poles possible.

### 1.67 Reading the added spectrum at the threshold of the original matrix

For the $g_h$ of R10 (257) Poisson summation on the two progressions of §1.66 gives exactly the signed order entry change
$$
       -\frac{4J\Omega}{2\pi}
         \sum_{\substack{r\ge1\\r\ {\rm odd}}}
          z_\psi\big(\widehat g_h(r\Omega)+\widehat g_h(-r\Omega)\big),
       \qquad
       \widehat g_h(u)=e^{-iau}\widehat W_n(u-h/2).                           \tag{201}
$$
The signs are both present even when $g_h$ is not real. At sizes $\le B l+1$ only $O_B(1)$ bands meet the Fourier support. On these bands use (193) at $t=0$ and partial summation, now against $\widehat g_h(\pm u)$ in log frequency u. Its size and first derivative for $n\ge2$ are bounded uniformly at fixed a by integrating $(1+|t|)W_n(t-a)$. Replacement on the narrow band by the value at its left endpoint costs $O(\Omega\lambda)$ per band, including one straddling the support edge. For $n=1$ the support misses the bands. Changed higher-power terms, with the full $(\log p)$ weight, are $O(e^{-cD})$ in total by (194). Thus (201) gives the change of the **prime** matrix to $O_B(e^{-cD})$ per entry as well, since the two original matrices agree exactly. The original archimedean term has not been altered or omitted.

The transform of $K_n$ divided by $2\pi c_n$ is the convolution density of $2n$ independent uniforms on $[-1,1]$. Thus for $|u|\ge2$,
$$
             |\widehat W_n(u)|\ll \sqrt n \exp(-c u^2/n).                   \tag{202}
$$
Use the last variable to bound the density by half the probability that the sum of the others is within one of u, then the bounded summand inequality and $c_n\ll\sqrt n$. For $n\le4l$ the distance in frequency to the first term of (201) is at least D. This proves the error assertion of §1.63 through those sizes. If D is varied as in §1.66 use $D\ge U^{3/4}-1$.

Let $B>4$ be fixed, $n=\lceil B l\rceil$, $b$ the nearest integer to $2\Omega$, and
$$
          d_0=\left\lfloor\min\{(n-b)/2,\ \Omega/2\}\right\rfloor .
$$
Then $d_0\gg_B l$ for large U. Compress to the two blocks of powers $0,\ldots,d_0-1$ and $b,\ldots,b+d_0-1$. By (202), up to an exponentially small operator error, only the $r=1$ term and its adjoint between blocks survive in (201), and the two diagonal blocks are zero. After a unit scalar and the factor $4J\Omega/(2\pi)$ the off-diagonal block has diagonal entries of modulus $|\widehat W_n(\Omega-b/2)|$ bounded below by an absolute positive constant. In fact $\widehat{\mathbf1}_{[-2,2]}$ has no zero on $[-1/4,1/4]$ and $\widehat K_n$ tends uniformly to one there by concentration of the sinc power. The operator norm of the off-diagonal block in this scaling is bounded absolutely. Pair two unit polynomials, integrate their product times $W_n(x)e^{i(b/2-\Omega)x}$, periodize and use Cauchy and $\sup_x\sum_j W_n(x+4\pi j)\ll1$. By the squared Frobenius norm and this operator bound, an absolute positive fraction of its singular values are bounded below by an absolute positive constant. The Hermitian matrix of the two opposite blocks therefore has at least $c_5d_0$ eigenvalues below $-c_6 J\Omega$ with fixed $c_5,c_6>0$.

On this same compression the trace norm of the **old** matrix is bounded by
$$
                 2d_0\sum_\gamma|D_\psi(\gamma)|W_n(\gamma-a)
                         \ll_{\chi,a}d_0 l
$$
by the absolute unit count and the tail of $W_n$. Thus for sufficiently large J, independent of B, fewer than $c_5d_0/2$ old eigenvalues exceed $c_6 J\Omega/2$. Intersect with their orthogonal complement. This proves the asserted linear negative count by min–max and interlacing, for both new matrices. The argument allows coincident nodes and either sign for the old orders. On the example with an entire old doublet the contrast is already with a PSD matrix at every size.

**Scope and checks.** In a single pair of blocks the matrix with zero diagonal blocks and identity between the blocks has one negative direction per coordinate. A positive identity of the same size cancels those directions at equal weight, so the strength J really matters in the comparison with an unknown old spectrum. With $b\ge n$ the two-block test need not exist. The small bound at $n=4l$ and the linear count at *every fixed* $B>4$ establish a boundary for this construction. No optimality among all possible changes is inferred. The proof does not manufacture an exact zero of the true top zeta.

### 1.68 One fixed list can defeat tightness on every long block

**PROVED-FULL [counterexample | unchecked | class], under the same location premise.** Fix $0<\epsilon\le1$ and any finite authentic prefix. The two models in §1.63 admit a version with **one list for all conductors**, independent of the later choice of blocks. At every fixed $B>4+2\epsilon$ the altered prime matrix has $\gg_B \log m$ eigenvalues below $-c_B\log m$ on all but $o(X^2)$ of the relevant rows in $X\le m<2X$. Its signed spectrum gives this count on *every* sufficiently large row. This implies failure of tightness along **every** long logarithmic sequence with the indicated one parity and any open product. The change is past the given finite prefix. There is no longer an exact growing prefix or a vanishing entry error at the precision of §1.63. The analytic continuation strip now has a fixed positive width, and (189) can be made as small as desired for any finite list of b's. Exact reflection and the Hecke induction requirements still lie outside the model.

Use dyads $2^j\le m<2^{j+1}$, $j\ge j_0$ and frequency $\Omega_j=(2+\epsilon)j\log2$. Take $j_0$ sufficiently large. The construction must account for collisions of different harmonics. Use **one interval** for each integer $r\ge j_0$, even or odd, with
$$
   U_r=r\log2,\quad T=(2+\epsilon)U_r,\quad x=e^T,\quad
                     \lambda=\exp(-\epsilon U_r/8).
$$
Let $\mathcal P_j$ be the twists of that dyad with the fixed coprimality. In the simultaneous-sign construction use one sign per conjugate pair for all time and replace S in band r by
$$
                 S_r(p)=\sum_{\substack{j\ge j_0,\ j\mid r\\r/j\ {\rm odd}}}
                     \frac jr\sum_{\psi\in\mathcal P_j} z_\psi\bar\psi(p).
                                                                            \tag{203}
$$
The number of terms is $O(2^{2r})$, the weights are bounded by one, and the total failure probabilities in the proof of §1.65 are summable with arbitrarily small sum for large $j_0$. Use $Y_r=2^r$, $H_r=Y_r T^4$, and $\beta_r=4JT/(d\alpha M_r)$ with the new $M_r$. The proofs of (193)–(194) apply with $U=U_r,D=\epsilon U_r$ and first-band estimates at each r. In particular the error bounds are exponentially small in r. Since at most one twist resonates, for a twist in dyad j the main term has weight $4J\Omega_j z_\psi$ on precisely the odd multiples of j. For an arbitrary fixed primitive twist the same holds for its resonant dyad if it has one, or with no main term otherwise. This proves (190) with $\Omega_j$, by §1.66, on a strip of fixed width $\gg\epsilon$. The assertion concerns order changes, so the argument does not require any noncoincidence. If desired, varying $\epsilon$ over any fixed open subinterval before starting avoids the countable set in §1.66. In (200) the argument excluding exact equality now uses uniqueness of the generalized Dirichlet series. At the first nonzero term either a prime already changed earlier or the first comb atom occurs. To preclude equality of that atom with a prime power, one may choose $\epsilon$ generically, or observe that all its *odd multiples* cannot be supplied by new first primes and the higher-power coefficients there are $O_J(e^{-T/2})$ before the log derivative, whereas the atom coefficients have size $4Jj/r$. Indeed there can be at most one prime power at any specified frequency. The exclusion does not require a generic choice.

The signed spectrum gives the count in the same compression as §1.67 because $2\Omega_j/l\to4+2\epsilon$. For the prime matrix all r with $T^2\ge\log(2X)$ have the uniform estimate (193) for every row in the dyad of X. Their total entry error from the main terms in (201) is $o(1)$ by summing $O(e^{-c_\epsilon r})$. For the earlier bands there is no such main term for a twist of the current dyad, since $r=O_\epsilon(\sqrt{\log X})$. The higher-power contribution of these and indeed of **all** bands has bounded operator norm. A single frequency matrix has uniformly bounded norm by the periodization argument of §1.67, and $\sum_{\rm changed}(\log p)/p<\infty$ by (194).

For first powers on these earlier bands write E for their matrix. The prime indices are below $\exp(O(\sqrt{\log X}))<m$ and the support truncation is inactive. At each fixed m extend the nonnegative squared Frobenius norm to all characters. By exact orthogonality and the squared transform bound,
$$
     \frac1{\varphi(m)}\sum_{\psi\bmod m}\|E\|_F^2
       \ll n\!\sum_{p:\,\mathrm{changed}}\!\frac{(\log p)^2}{p}
           \sup_{\nu,n}\sum_{h\in\mathbb Z}
                         |\widehat W_n(\nu-h/2)|^2\ll n .                   \tag{204}
$$
Separate the two frequency signs first. The supremum is bounded by the transform of the interval and $|\widehat K_n|\le1$. Thus $\|E\|_{\rm op}=o(l)$ outside $o(X^2)$ rows, for example by using threshold $l^{3/4}$. This proves the prime assertion. The prescribed phase rows have positive lower logarithmic mass by §1.2. Dyadic summation now proves the claimed failure of tightness.

A related bound helps distinguish the two versions of this example. On a fixed compact ordinate interval the logarithm E of the unit error in (190), restricted to the critical line, can be made arbitrarily small in dyadic second norm of its supremum by choosing $j_0$ large, in the limsup over X. For the later bands use (199), for the earlier ones the same orthogonality as in (204) on the values and first derivative of their logarithm, followed by the one-dimensional supremum bound. Higher powers cost the small absolute tail of (194). This bound need not go to zero for a given fixed $j_0$. A single earlier switched prime already has a positive second moment over all characters of a larger prime modulus, unlike a prime dividing that modulus. The bounded analytic error in this fixed-list version cannot be identified with the exponentially small one of §1.63.

**Collision checks.** If $j_0=2$ in the formal indexing, label 6 receives the dyad 2 third harmonic and dyad 6 first harmonic, but no dyad 3 second harmonic. The weights in (203) are then $1/3,1$. At label 12 they are the dyad 4 third harmonic and the dyad 12 first harmonic. Giving both resonant entries unit weight would change the $1/r$ in the analytic logarithm and hence would not justify (190). A choice with no changes retains exact reflection, while the signed changes just constructed retain the rational products but leave that class of functions.

### 1.69 A complementary obstruction on the actual Hecke zero sets

**PROVED-FULL [counterexample | unchecked | class], assuming §1.1 for the binary field.** In §§1.63–68 the exact reflection and some proper-subgroup holomorphy were lost. We now keep **both**, including the actual top-field order bounds. We change the orientation only at existing orders of two entire induced functions. The lost equality will be the individual Euler identity for the changed orientation. This answers a different question about the information needed in (259). The two models cannot be combined just by asserting that they agree on their common data.

Use the doublets a and b of §1.5. To avoid a conflict write $a_*$ for the matrix centre. Set
$$
            D=4_s+6_s,\qquad U=a+D,\qquad V=b+D                               \tag{205}
$$
in the representation ring. D here is a character of degree ten. We use $d_\gamma,u_\gamma,v_\gamma$ for its twisted order and those of U and V respectively. These three orders are nonnegative by the monomial identities in the [induced library](../../wave-20/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L191-L221). For example a and b restrict to the two-dimensional representations induced **inside the binary order-twenty normalizer** from the two respective inverse pairs of primitive rotation characters. Inducing the two pairs on to G gives U and V respectively. Indeed on $C_{10}$ each chosen weight occurs once in its own doublet and once each in the third and fifth symmetric powers. D is obtained from the fixed rotation character $-1$ extended by $i$ at the inversion generator of the order-twelve binary normalizer of $C_3$. In $4_s$ the weights $\pm3$ restrict to that character on $C_6$, and in $6_s$ so do just $\pm3$. The inversion generator pairs them with eigenvalues $\pm i$, and the two dimensions 4 and 6 exhaust the index ten. This verifies the specific inductions needed for (205).

For each sufficiently large m choose a **finite** integral movement $h_\gamma$ on the actual twist orders, with total sum zero and
$$
               -u_\gamma\le h_\gamma\le v_\gamma .
$$
Change just the two doublet orders, adding $h_\gamma$ to a and subtracting it from b. Thus ordinary characters and rational-valued characters, in particular both marks of §1.20, have the exact original divisors. The changes are realized analytically by multiplying the a-function by
$$
                    C_\psi(s)=\prod_\gamma(s-1/2-i\gamma)^{h_\gamma}          \tag{206}
$$
and the b-function by its reciprocal, for both raw and completed functions. Use the mirrored change for conjugate twists as detailed below. These changes preserve all of the following.

* The continuations are meromorphic of the same finite order bound, with exactly the prescribed integer orders and the exact completed reflection with original conductor, gamma product, root number and parity. The rational quotient tends to one at positive real infinity. In fact $\overline{C_\psi(1-\bar s)}=C_\psi(s)$ since $\sum h_\gamma=0$.
* All character-additive identities hold, defining the change on an integral virtual character by its two multiplicities. Every proper restriction remains nonnegative wherever it was, meaning that the full order character restricts to an actual character on that subgroup. In fact the only changes on the order-twenty subgroup are to the two distinct doublet multiplicities, which are $u_\gamma,v_\gamma$ by Frobenius reciprocity and remain nonnegative. All the other representations of this subgroup are monomial by the cyclic normal subgroup of index two. Every proper subgroup containing a five lies in a conjugate of this subgroup, and on those without a five the difference $a-b$ vanishes identically. Thus the proper induced functions that were entire stay entire, with no off-line changes. More generally no pole is introduced into an unchanged proper test. All proper abelian-line tests use their original conductor and root data. Their Euler products as *number-field Hecke functions* need not be preserved.
* Every top zeta, permutation product and rational character product in G, including its Dirichlet twists, is exactly unchanged. At a changed position the nonnegative Hecke column $u_\gamma$ or $v_\gamma$ already charged that position. The calculation uses no orders outside the original spectrum. The new absolute orders satisfy the local count estimates (2) by domination by the original absolute Brauer sums with the U and V columns added.

One can arrange simultaneously the following three assertions, for fixed $a_*$ and any prescribed product (185) of R10.

1. For **each sufficiently large fixed B**, on $\gg X^2$ prescribed rows of every large dyad both doublets have signed order matrices (12) with $\gg \log m$ eigenvalues below $-c\log m$. The modifications can be confined to any chosen small interval strictly inside $|t-a_*|<1$ and its reflection. The one-sided readings of (18) are also $\gg\log m$ there at a sufficiently small fixed multiple of $1/\log m$.
2. For every smooth function f on the containing compact,
$$
            \left|\sum_\gamma h_\gamma f(\gamma)\right|
                  \ll\frac1{\log m}
                         \big(\|f'\|_\infty+\|f''\|_1\big).                  \tag{207}
$$
A version with the first derivative evaluated only at the two **outer** endpoints of each working interval holds too. In particular all fixed smooth profiles on scale $\sigma$ with $\sigma\log m\to\infty$ have vanishing absolute error uniformly under translation. On both half-planes off the critical line the branch of the logarithm of (206) vanishing at real infinity satisfies
$$
           |\log C_\psi(s)|\ll \frac1{\log m\,|\Re s-1/2|}.                  \tag{208}
$$
These estimates hold for every row. No change in the original prime labels is required to compare these readings.
3. If both original doublet orders are nonnegative, there are two equiprobable choices preserving all these conclusions with the additional property that **every linear order reading has the original value in expectation, even conditional on the entire original row**. In particular this holds with arbitrary polynomial weights in the actual prime sums (including conjugates) and any prescribed right hand side of the linear explicit formula. On the two choices the new spectra can have opposite orientations on each active cell. This last strengthening has a precisely stated additional premise, not assumed in the first two assertions.

There is no assertion that either new function is a Dirichlet series. Indeed any nonconstant (206) excludes that on the changed row. For a Dirichlet series with first coefficient one absolutely convergent in some right half-plane the value at real $\sigma\to+\infty$ is $1+O(2^{-\sigma})$. Its quotient by the original L-function would have the same property. A nonconstant rational function tending to one cannot have this rate. This proves the missing identity is substantial, even though (208) tends to zero away from the line. We prove the three assertions next.

### 1.70 Moving whole copies on short intervals

Choose a fixed closed interval I of positive length inside $|t-a_*|<1$, disjoint from its reflection about zero, shrinking the given interval as needed. In a dyad use $L=\log X$, and partition I from the left into successive **pairs** of intervals of length $w=C/L$, dropping a possible last remainder. C is a large fixed number chosen below. Use a nonnegative smooth $f=|q|^2$ supported in $(-1/2,1/2)$, $f\le1$, equal to one on $[-3/10,3/10]$. Denote its translates and rescalings by $f_i(t)=f((t-t_i)/w)$ with $t_i$ the cell centre. Put $b_0=C/(2\pi)$, $k=\lfloor4 b_0\rfloor$. A usable cell must satisfy both conditions below.

* Each of U, V and D has at least k order copies on its central plateau.
* For each original doublet the integral of $f_i$ against its **signed** order is $\le 3 b_0$.

These properties hold for almost all cells in the following precise order of quantifiers. Given any small fraction first take C large. For all large X the mean fraction of unusable cells, normalized by $X^2$ over rows, is less than the given number. The same will hold for pairs with at least one unusable cell. We only need a fixed small fraction, chosen compared to the lower mass of the prescribed rows.

Here is the estimate giving this conclusion. For a fixed smooth function F supported in $(-1/2,1/2)$ and a character of degree d among the five, the signed reading of $F((t-t_i)/w)$ differs from
$$
                           d b_0 \int F(x)\,dx                              \tag{209}
$$
by a term with bounded first mean uniformly for large C, with X sufficiently large depending on C. Use a smooth cutoff multiplying $\widehat F$ at $|\xi|\le C/2$, one at $|\xi|\le C/4$. The removal costs $O_A(C^{1-A})$ in first mean by the Schwartz tail, Fourier inversion with derivatives and (2) on cells of length $1/L$. For the truncated function the explicit formula gives (209) from the conductor, up to $O(C/L)$, and a bounded gamma term. Prime powers above one cost $O_F(1)$ by partial summation with the decaying multiplier, using $w\sum_{\log p\le1/w}\log p/p\ll1$ and its dyadic enlargements. The first-prime squared coefficient sum is bounded since
$$
               w^2\sum_p\frac{(\log p)^2}{p}
                           (1+w\log p)^{-4}\ll1 .
$$
The truncated length is at most $X^{1/2}$, so the primitive large sieve gives bounded second mean of that part. This proves (209). For the plateau take a smooth function between zero and one supported in $(-3/10,3/10)$ with integral greater than $1/2$. The three relevant degrees are at least ten. For the second condition use f itself and degree two. The margins are fixed positive multiples of C, and Markov proves the asserted fraction bound. This argument does not treat signed orders as if their lower counts followed from their degree.

Keep pairs of usable cells. In each retained pair choose one of two options.

* On the first plateau take k copies of U and subtract their unit masses from the a-orders, adding them to the b-orders. On the second take k copies of V and make the reverse changes.
* Take k copies of V in the first cell, adding to a and subtracting from b, and k copies of U in the second, with the reverse changes there.

The allowable copies can be taken in increasing ordinate order, even at a multiple node. Both options respect the inequalities before (206). In either case one cell for each doublet has its $f_i$ reading at most $3 b_0-k\le-b_0/2$ for large C. No mass on an adjacent cell enters this comparison. If both doublets originally have nonnegative orders, all k choices on each plateau can instead be **the very same** D copies for both options, since $u_\gamma,v_\gamma\ge d_\gamma$. These options are then exact negatives as changes of the divisor.

**Balancing the first moment.** The total increment in a on each pair is zero. The first moment $M_j$ of this signed increment on pair j has opposite signs for the two options, with $|M_j|\le2wk$. Choose an option opposite to the sign of the running sum of the first moments, with either choice on ties. Thus every prefix of this sum has modulus at most $2wk=O_C(1/L)$. With common D copies one may also reverse all choices by a single fair sign. This gives assertion 3 of §1.69, with the same bound on every prefix. Use the construction on I for each primitive twist, and on $-I$ for its conjugate use the reflected change. For real twists this means including the reflected change on the very same row. This preserves the conjugate and dual identities and works before restricting to the selected phase product.

On a pair, Taylor-expand f of (207) about the left endpoint. The constant term cancels, the linear term uses $M_j$, and the remainder is bounded by $4kw$ times the integral of $|f''|$ on that pair. Sum the linear terms by parts with the prefix bound. This proves (207) on both intervals, evaluating the first derivative at an endpoint and paying the integral of the second derivative for any move to another endpoint. For (208) use $f(t)=\log(s-1/2-it)$ on the right, and the logarithm with opposite sign inside on the left, taking branches in the right half-plane. The total integer sum zero makes the sign immaterial for the quotient. The first derivative costs at most $1/|\Re s-1/2|$, and the full integral of the absolute second derivative is $\pi/|\Re s-1/2|$. This proves (208). In particular the exterior errors here are deterministic and simultaneous in height.

**Checks.** At the pure $6_s$ order one can subtract a and add b, or reverse, giving exactly the two orientations of the spin example. At a pure a order $u=1,v=0$ only one of those two unit changes is available. Choosing a common copy without the additional premise can fail. For a pair of distinct abscissae x and y, moving a single unit from x to y has zero constant moment and linear moment $y-x$. Orienting every pair the same way without the balancing step can give a linear moment bounded away from zero on a fixed interval. The first moment bound is a separate requirement from equality of total charges.

### 1.71 From the changed Hecke orders to a linear index

We prove assertion 1 of §1.69. For sufficiently large C a positive fraction of prescribed rows has $\gg L$ kept pairs, with constants depending on C. We transfer the smooth negative tests to (12) on those rows. In the following bounds one may always majorize the altered absolute measures by the fixed genuine Brauer sums and the positive U and V measures. The bounds then hold for **both choices** at every pair without any union over the choices.

In the notation of §1.70 approximate the compactly supported q in Schwartz space by a Schwartz Q whose transform is supported in $[-A,A]$, cutting off smoothly with A sufficiently large. For cell i use the periodization
$$
               Q_i(x)=\sum_{n\in\mathbb Z}Q((x+4\pi n-t_i)/w) .
$$
This is a trigonometric polynomial of degree $\le 2A/w$ in $e^{i(x-a_*)/2}$ in both directions. Shift to nonnegative exponents by a common unimodular monomial. For $B>4A/C+1$ the vectors lie in the required space. The absolute discrepancy of the two measurement functions
$$
               W_n(x-a_*)|Q_i(x)|^2,\qquad f_i(x)
$$
integrated against the majorant has arbitrarily small first mean **per cell** by taking A large, then X large. Indeed inside $|x-a_*|\le3$ the other translates are $O_N(w^N)$, the central approximation error is bounded by an arbitrarily small constant times $(1+|x-t_i|/w)^{-4}$, and $W_n=1+O(e^{-c n})$ on the compact containing the tests. Use (2) and sum over cells of length $1/L$. Outside use the summable exponential tail of $W_n$ as in §1.4. Hence, except on a set of arbitrarily small upper dyadic mass, a small fraction at most of the cells lose more than $b_0/4$ in this replacement, on either doublet. We retain $\gg L$ tests of negative value $\le-b_0/4$ on each doublet on a common positive fraction of prescribed rows.

After multiplying the shifted polynomials by $\sqrt L$ their coefficient vectors have bounded frame operator. Indeed $\sum_i |Q_i(x)|=O(1)$ on the period by rapid decay and spacing, while each has absolute integral $O(w)$. Apply Cauchy with these weights to any linear combination and integrate on a period. Thus for each of the two matrices the trace of the negative part is $\gg L^2$. Also the squared Frobenius norm has mean $O(L^3)$ by the absolute-measure argument of (16), using just the second moment there. Retain a positive fraction on which it is $O(L^3)$ simultaneously for both. The eigenvalues in $[-cL,0]$ contribute at most $cLn$, so take c small. Cauchy on the remaining eigenvalues proves the two linear counts.

For the one-sided reading one can instead convolve $f_i$ by the Poisson density at $\epsilon=c'/\log m$ with $c'$ sufficiently small. The rescaled smooth profile converges uniformly on compact sets to f as $c'\downarrow0$, with a common integrable inverse-square majorant. Using (2) as above gives small first mean error per cell. The cells are disjoint and $0\le f_i\le1$, so the surviving negative readings add in the integral of the negative part. The Poisson identity with the *new* completed logarithmic derivative follows either directly by (206) or by (18). This proves assertion 1. The same cell proof works with the nonnegative compact-frequency smoothing of §1.6 in that scale.

The result can be implemented with fixed rules on disjoint dyads for all large m. The cells have common supports independent of the prescriptions, chosen using all primitive rows. To make the constants uniform for every prescription simultaneously one would need an appropriate uniform version of the fraction estimate. Here the prescription, including the parity, is fixed first. A full dyadic subblock of comparable length is not needed if a different starting dyadic grid is used. One may simply use disjoint powers of two and conclude on every long logarithmic block from their full inner dyads. For the assertion with every moving interval $[X,2X)$, a fixed dyadic construction works too. The total defect bound on a partial block is bounded by that on its containing dyad, and at most two consecutive dyads suffice. Choose the original exceptional fraction sufficiently small relative to the prescribed lower mass. The same argument applies to the Frobenius bound and to the one-sided readings.

**Non-vacuity and the separation of the tests.** With k shifted unit masses and a background of at most $k-1$ in a cell, a test equal to one there and zero on the other cell gives a negative reading. With k background units at the very same positions that reading can be zero, so the degree margin in (209) is doing work. At a single line order $d=u=v=1$ the two possible changes of size one produce opposite signs with zero mean in the doublet coordinates. Under the additional premise in §1.69 even conditioning on all prime data leaves every linear statistic of these two sampled order lists with its genuine mean. A per-row identity coupling the order list to the prime list is stronger than all these first-mean tests. Without that premise, (207)–(208) still hold on each individual row. In particular uniform absolute accuracy tending to zero for smooth order tests on **all** scales larger than $1/\log m$ by a factor tending to infinity would not by itself certify tightness on this class of meromorphic data.

### 1.72 Exact computations and falsification tests

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The following are deterministic identities and counterexamples over the finite domains in the named scripts. The second column describes what to inspect. Each row has genuine satisfying tests and deliberately excluded cases. The final two columns count individual checks and negative controls, including repeated tests over a domain. They do not count independent mathematical theorems.

|Receipt and source|Positive and excluded examples|Checks|Excluded|
|---|---|---:|---:|
|[group](group_r11.json) · [code](scripts/group_r11.py)|Fifth Adams trace, subgroup restrictions, sign of each spin vector and the factor seven|30,408|338|
|[cut](cut_r11.json) · [code](scripts/cut_r11.py)|Two-leg flattening, adapted minors, Walsh denominators, loss of the square column|20,817|354|
|[scale](scale_r11.json) · [code](scripts/scale_r11.py)|Exact integer image and two-crossing formula, missing mixed word and forbidden subsums|63,442|8,247|
|[tilt](tilt_r11.json) · [code](scripts/tilt_r11.py)|Primitive congruence, complementary modulus and paired versus incorrectly signed terms|89,167|8,473|
|[circle](circle_r11.json) · [code](scripts/circle_r11.py)|Haar pairings, phase, cancellations and first visible high moment|3,997|160|
|[matrix](matrix_r11.json) · [code](scripts/matrix_r11.py)|Poisson numerator, rank, aliases, strict threshold and duplicate use of one zero|61,111|825|
|[transport](transport_r11.json) · [code](scripts/transport_r11.py)|Two Laplace signs, repeated nodes, displacement costs and normalized weights|20,587|1,367|
|[completion](completion_r11.json) · [code](scripts/completion_r11.py)|Conjugate short labels, repeated factors, aliasing and cutoff arithmetic|19,090|843|
|[growth](growth_r11.json) · [code](scripts/growth_r11.py)|Barrier, strict length, remote failures, local rank and two-point grid|55,919|87|
|[switch](switch_r11.json) · [code](scripts/switch_r11.py)|Class pairs, permutation data, orientation under conjugation and coincident harmonics|62,146|4,254|
|[packets](packets_r11.json) · [code](scripts/packets_r11.py)|Monomial columns, all proper restrictions, saturation and balanced copy changes|18,790|1,577|

[The common routines](scripts/common_r11.py) use exact integers, rational numbers and coefficient arrays. In particular the class computations enumerate the group, subgroups, central functions and inertia data. The cuts use determinantal divisors. The scale computation enumerates the stated primitive tuples, with both sign partitions and the no-proper-subsum condition. The analytic controls are finite identities inside the proofs. They make no extrapolation from a sample of twists. The verifier fixes five input hashes, twelve module hashes and eleven canonical receipt hashes, then recomputes every receipt. A change to both a stored value and its local checksum would still have to pass the recomputation. The checks run with assertions disabled.

* **445,474** checks passed. All **26,525** excluded comparisons were rejected. On the growth test, changing the strict rank margin to a weak inequality also failed at rank one in an in-memory mutation.
* All **29,820** receipt mutations were rejected. These include every single low-bit change in the 21,602 receipt bytes, 2,213 scalar changes and 2,213 type changes, key and array insertions and deletions, duplicate keys, extra data, and missing or extra terminal whitespace. The exact breakdown is in the [transcript](replay_r11.txt).
* The full replay checks the two documents and transcript after the finite stage. All **16** seal and body mutations were rejected, including changing both copies of one field and a simultaneous exchange of the two seals. This checks binding and arithmetic reproducibility only.

From the repository root the first command reproduces the finite transcript byte for byte. The second also validates the sealed documents, verifier and transcript. No installation or network access is needed.

```sh
python3 -B -O attacks/persistent/astra63_phase2_unified_lab/scripts/verify_r11.py --self-test --receipts-only
python3 -B -O attacks/persistent/astra63_phase2_unified_lab/scripts/verify_r11.py --self-test
```

**Replay SHA-256** `replay_r11.txt 5217f9b57fb57e675852f5a0570cd8a0c87f744aeb43ee9e5bbfd2dc98c00c24`. The report and inbox use the same record. For each document, replace the final 64 hex digits inside the report field and inside the inbox field by 64 zeroes **in that same document**, keeping the verifier field unchanged. Hash its complete UTF-8 bytes including the final LF. The verifier digest is the ordinary file digest. The three append-only lab entries are independent of this sealing convention.

## 2. CONDITIONAL / PARTIAL / NUMERIC

1. **Full upper bound [conjecture | unchecked | class].** One sufficient upper estimate from §§1.54–62 is a sequence $Z_i,Y_i/Z_i\to\infty$ on which the negative eigenvalue count below $-\exp(-B\Xi(l))$, divided by $R_m^+$, tends to zero in the prescribed measure for one sufficiently large fixed B. The matrix must include the actual two Fourier signs, the conductor and gamma integral and all prime powers. Section 1.10 covers a band of width $o(l)$, leaving the rest open. Even a bound on its mean after division by $R_m^+$ would suffice by Markov. Neither the converse nor the signed means supply that bound.
2. **Arithmetic transfer [implication | unchecked | class].** Audit the earlier wave input independently before applying any nonmatching conclusion. For the count with fixed positive extra exponent it suffices to verify (159) and its stated truncation. For arbitrary fixed constants at $(\log m)^{-5/4}$ the additional check is the weighted comparison against the limiting wave in §1.61, particularly R10 (198), (202)–(208), frequency support, angular derivatives and the summable tail. For §1.52 the separate dependency is the no-location passage from the disk multiplier to the limiting law specified at (81). The Poisson proof did not require the proposed finite rational truncation. The IR74b conclusions need the indicated operator error bound on the actual sites, with the allowance included.
3. **Completion [conjecture | unchecked | class].** Producing one successful coherent choice in (143) is open for the unmatched case. The exponent saving is existential. No numerical value of $\delta$ is certified. For the inference to a match, review the common coefficient norm ceiling (100), the two cusp projections reaching equality (118), the repeated-power denominators in (135), conjugation in (133), and the order of limits in (143). A proof or disproof of feasibility must test the terminal budget on the very same representative. The phase calculation by itself has a false positive.
4. **Domain of the examples [implication | unchecked | class].** The arithmetic input at 41959 uses the inherited binary field and local data of §1.5. The proofs depending on it can also be read with those data as explicit hypotheses. In the switch constructions the original top-field location is imposed throughout. What remains open is using **simultaneously** exact Euler continuation, exact reflection, proper induction and irreducibility to force the desired upper estimate. No model here satisfies all four with an unbounded index.
5. **Archive transfer [conjecture | unchecked | class].** The marked evaluation (61) is functorial for maps preserving the two marks, and gives an orientation-to-scale result on the indicated lattice. Realizing a specified negative formal order by simultaneous arithmetic zeros would require a separate existence argument. Conversely, a constraint excluding those simultaneous orders would have to use information lost by unmarked norms. Neither an effective height for arbitrary primitive inputs nor a coupling to a ground-field marked curve follows. There is no change to any archive degree, order or field-size cutoff.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH [conjecture | unchecked | class].** One place to look for an upper bound is the signed interaction in (133) conditioned on the actual inducing orders. The changes of §1.70 can have zero conditional first moment on an entire row, even after multiplying by prime tests. A conditional *second* moment might distinguish a candidate integral measure from the actual explicit formula at the missing frequencies. The test would first have to control a quadratic correlation of the conjugated short labels on a given row. There is no independence assumption available for those labels.

**HALF-PROOF [conjecture | unchecked | class].** A weak limit of the opposite cusp sections on a tower of covers might retain a square-summable Hecke defect. A vector in the old space could still have errors of size $p^{-1/2}$ in new directions at infinitely many primes. Bounded harmonic distance alone does not identify two proposed coefficient systems or imply a cross-category orthogonality theorem. The restriction to the upper triangular coordinates alone supplies neither rotation invariance nor a fixed archimedean parameter. The exact norm saturation in §1.40 avoids making those inferences. It would be useful to test this weak projection independently.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**Proposed errata rows for coordinator integration.** The entries below restrict specific mechanisms. None alleges a counterexample to either archive statement. These proposals leave the shared register unchanged. All are [counterexample | unchecked | class] unless a narrower scope is stated.

|Proposed ID|Failed implication|Witness and scope|
|---|---|---|
|R11-MIX|Local rank two on all proper subgroups, actual Euler unfolding and all true twist reflections would suffice to bound the index without genuine global character input.|The virtual target (17) has $d=k=2$ and (13) for every $B>2\sqrt2$ under location. Its global character norm differs from that of a doublet. In the genuine case every fixed nonnegative mixed test with the per-side budget in (144) has nonnegative limit.|
|R11-BAND|The signed count hypothesis alone could upgrade (34) to an exponent $o(\Xi)$, or the short positive moment block and reflection phase would determine the higher index.|Use (35) for the count-only claim. For finite circle data (148) is sharp for every simple positive spectrum. The Haar example of §1.50 hides linearly many negative directions. No genuine Euler realization is asserted.|
|R11-ORDER|A one-sided reading at every fixed mean-spacing constant, or a fixed multiple of $l$ Brox sites with allowance, would see all large signed-index obstructions by order bounds alone.|In §1.28 take $\delta=1/(l\log l)$. For each fixed positive scale constant the negative part eventually vanishes, and (78) gives positivity with allowance. The high Toeplitz index is still linear. This is a spectral separation.|
|R11-TRANSPORT|Absolute pair distance is necessary for the signed test, or the quadratic endpoint after minimization is equivalent to some larger fixed exponent.|Use (92) against R10 (240) and (157) for $p=2<s$. The latter minimization is restricted to the stated strip or smaller move class. No claim is made for a larger class of moves.|
|R11-TAIL|A growing authentic prefix, determinant, norm ceiling and integral low moments including the phase already enforce the opposite coefficient mass.|The coherent zero-trace tail of §1.41 passes those conditions and fails the terminal test. This rules out dropping the budget in that completion argument.|
|R11-WORD|The optimal two-against-two cost selects the sign, or the prime-column lattice is automatically the order lattice.|Equations (55)–(60) give opposite signs at equal optimal cost. The three indices are $4,8,16$. The $7R$ readout changes the marked lattice. For a single universal crossing, $(2,5,9,-16)$ gives contents $7,11,7$. The two-crossing formula (67) removes that obstruction.|
|R11-SWITCH|A shared list of true group classes, unchanged rational products and top zetas, plus exponentially accurate reflection on the indicated strip, would force tightness.|The switch (188)–(202) gives a linear index for every row for $B>4$. With a single fixed list, §1.68 has a weaker approximation and density-one prime-matrix conclusion for $B>4+2\epsilon$. The reflection ratio in (200) fails to be identically one, and proper induction is lost.|
|R11-ORIENT|Exact completed reflection and proper nonnegative restrictions on actual zero sites, plus agreement in the smooth tests (207)–(208), would suffice.|The whole-copy changes (205)–(209) retain these data and give a linear index for both doublets on positive mass. Under the additional positivity premise even conditional linear expectations agree. The changed functions fail the individual Euler identity.|

## 5. DO-NOT-REDO & KILL CRITERIA

* If an upper proof is invariant under substituting (17), stop at (13) and identify the exact use of global irreducibility.
* If only the degrees allowed in (144) are used to force negative signed mean at $d=R=2,k=1$, stop at (146). If a proposed pointwise argument only reads the shorter moments and phase, test (149).
* If the switched Euler products pass a proposed reflection test, that test is insufficient on the stated model. If the whole-copy alternatives both pass an Euler test, it has lost the individual identity.
* If a completion uses different large prime labels for adjacent rows of one block, or distinct candidates for (97) and (134), the transfer through (118) no longer follows. Check the zero tail before expanding the prime cutoff.
* If a transport argument charges only the newly moved labels, restore the unassigned charge at every remaining pole before using the disk estimate. If a zero pays twice, the local contour cancellation already fails at a double pole.
* If a four-window argument changes under a unit rephasing but claims an unmarked norm gain, test both functional signs and the exact square columns. If a claimed integral section lands only after saturation, test the missing indices in (60)–(63).

**Next attack.** For the genuine doublet at a fixed small $\delta$, try to construct a positive-arc representative satisfying (97) with the genuine labels and test (134) on that representative. Resolve the mean square of its signed terminal sum against the short conjugated polynomial *before* taking absolute values over j. Check the zero tail and both choices in (206) against the proposed estimate. The labels in (190) already agree through the measured range, so a final transfer from these short readings to the full matrix must use a genuine global identity.

EE Feedback · The instant lookup took 0.44 s and surfaced the landed R10 and spin corrections at lines 189 and 176.
It returned the Wall 2 hunch paragraph without the actual detector and omitted the IR74b proof. Prefer a matched theorem heading to an empty hunch.

```yaml
completion_record:
  proved: "[implication | unchecked | class] For a genuine irreducible scalar doublet under all-composita location and the stated R10 wave inputs, nonmatching forces at least c S^(3/2)/log S eigenvalues below -exp(-B S^2/log S) on positive lower logarithmic mass in every long block for all sufficiently large fixed B, with S=log log m and fixed parity and open local arcs. [theorem | unchecked | class] The marked four-window cut is attained and maps integrally to the connected conic."
  open_assumptions: "A sub-rate upper estimate on one sequence for each genuine doublet remains open. Location, the prior wave and cusp inputs and the IR74b operator bound apply as specified. No realization of arbitrary formal order data is known."
  hunches: "Test the conditional second moment of (133) on a phase-compatible integral candidate. A weak projection on the tower may carry a nonzero Hecke defect even at bounded harmonic distance."
  refuted: "R11-MIX, BAND, ORDER, TRANSPORT, TAIL, WORD, SWITCH and ORIENT in Section 4. Actual virtual input (17) and two complementary models defeat specified relaxations. None refutes the genuine irreducible case."
  do_not_redo: "Stop a sign-blind proof at (55)-(60). Stop a low-moment proof at (148)-(151). Reject a completion that changes labels between rows or omits the terminal test."
  gate_c_delta: "0/6 anchors, 0/41 files. Supplied Tier-1 Gate C 1/6 kernel and 3/41 paper. Gate D 0/6 and 0/41."
  research_leverage: "HIGH — quantifies the required upper estimate and separates global Euler and proper-induction information through explicit countermodels."
  audit_needed: "Start with (159)-(187), including exact lengths, moving contours, the one-interval estimate, second moments and the R10 scalar transfer. Separately audit (4)-(16), (55)-(68), (81)-(93), (100)-(143), (152)-(157) and (188)-(209)."
  next_attack: "At fixed small delta seek a positive-arc fit (97) using the genuine labels, then bound its signed terminal interaction (134) before taking absolute values in j."
  deliverables_sha256:
    report: "attacks/persistent/astra63_phase2_unified_lab/ROUND11_REPORT.md e4e0671bc38d476bd6cf126c249f4f9dfbb9a912423fc89e269be22ef6ee8e67"
    verifier: "attacks/persistent/astra63_phase2_unified_lab/scripts/verify_r11.py 2b077149d68cced5e6c5bea0a7ce804f406b6114db4ca5385a9da584c5bdd48d"
    inbox: "wiki/inbox/20261213-175206_astra63-phase2-lab_round11_b43f.md ac710db2b13bea7046b6d5a9efd133bc8fc06c83f17674e07ccbc7f3af7c2f12"
```
