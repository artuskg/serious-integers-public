# A conductor section, integral sign windows and pole-directed jets

**Astra discovery lab · Phase 2, Round 1 · 12 December 2026. Gate C 0/6. Research leverage HIGH (proposed; cross-family review pending).**

There are three different advances. First, an entire rectangular orbit of cusp rows can be shortened *integrally*, even at 2. Its primitive response is known; the size of its representatives is a different question. Second, a logarithmic derivative on a fixed cover gives a **pointwise inequality from a designated genuine Frey Petersson minimum to a specific element of the inverse different**, even at power one. Third, a deformation of the exact 5/3 saddle changes the sufficient arithmetic estimate for the 41959 pair: weak decay at each of a prescribed countable set of rays suffices. The two random models that obstruct the old short filter pass the new test. **None** of these three statements supplies the missing global arithmetic bound.

## List B — deductions and finite certificates

Throughout, “proved” means an argument here using the stated mathematical inputs, not an independent re-audit or a formalization. “Computed” gives the exact finite scope; the data and scripts are local to this directory. The following earlier results are inputs, not my new claims:

* [BIG4 §§3–4,9](../../wave-20/astra63_w20_audit_w20_big4_turn1_and_b01_divisibility.md#L52-L90): B01 for integral rows, squarefree elliptic congruence equality (Agashe–Ribet–Stein), Manin unit and primitive tangent (Česnavičius), old-block action; [§9](../../wave-20/astra63_w20_audit_w20_big4_turn1_and_b01_divisibility.md#L177-L189) gives the unrestricted exponential comparison. [Earlier partial-sign products](../../wave-20/astra63_w20_short_hecke_frames_and_congruence_crucible.md#L239-L271) already exploited incompatible signs. [Sparse distance §6](../../wave-20/astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md#L293-L309) is real, not integral. [Coach §§1.2–1.3](../../coach_reviews/review_01_carbon_20261212.md#L56-L117) motivates the quotient and Laguerre normalizations. No general-position assertion about the tilted complement is needed.
* [Fixed quartic B2–3](../../wave-20/astra63_w20_fixed_curve_e1_f4_d8_crucible.md#L53-L124), [depth-two local ledger](../../wave-20/astra63_w20_laguerre_booker_excess_and_ideal_class.md#L178-L224), [period comparison](../../wave-20/astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L95-L113). The general conductor-section proof below is independent of the Coach's ideal-class optimization.
* [Hecke inductions, Booker consequences, random barrier and spin data](../../wave-20/astra63_w20_laguerre_booker_excess_and_ideal_class.md#L14-L117); [one-sided principal-part input](../../wave-20/astra63_w20_audit_w20_big5_turn1_and_theorems.md#L61-L82); [polar-class proposal and rival worlds](../../wave-20/carbon_w20_twin_a_twin_b_crossmining_synthesis.md#L25-L90). I do not assume the even Artin packet is automorphic or a coherent holomorphic form of weight one.

### B1. Integral subgroup Sturm theorem — no factor lost at 2

Let $N$ be squarefree, $V=S_2(\Gamma_0(N);\mathbf Q)$, $\psi=\prod_{p\mid N}(p+1)$, $T=2^{\omega(N)}$, $B=\lfloor\psi/6\rfloor$. Use differential-normalized Atkin–Lehner involutions; they act rationally and form a group $W$ of order $T$ on the cusp labels. For any subgroup $U$ of size $C$, set

$$\Lambda_U=\{h\in V: a_n(h|w)\in\mathbf Z\quad(w\in U,n\ge1)\},\qquad b_U=\left\lfloor\frac{B-T+C}{C}\right\rfloor.$$

**Theorem.** The rows $a_n(\cdot|w)$ for $w\in U$, $1\le n\le b_U$ span $\Lambda_U^*$ over **the integers**. Equivalently they have exactly the same integral image as all such rows with no truncation. The same assertion holds after translating the whole alphabet by a fixed involution, with the translated lattice. If $V=0$ it is vacuous.

**Proof.** The infinite rows generate a full lattice by bounded denominators and the first-coefficient pairing (or intersect the finitely many translates of the infinity lattice and dualize). Suppose the rectangular span is deficient. For some prime $l$ there is a nonzero common kernel on $\Lambda_U/l\Lambda_U$. This kernel is $U$-stable because the truncation is rectangular. The commuting involutions admit a common eigenvector in it: take successive nonzero eigenspaces since $X^2-1$ splits even at $l=2$. They need **not** be diagonalizable. Lift the vector to $h\in\Lambda_U$. Some complete expansion is primitive modulo $l$ by the definition of this lattice; hence *every* $U$ expansion is primitive, with identical first surviving index $k>b_U$.

Take the product of $h|_2\gamma$ over the $\psi$ cosets down to level one. A cusp of width $Q$ contributes, up to a scalar, the $Q$ translates of $(h|W_Q)(\zeta_Q^j q^{1/Q})$, one per residue $j$; this follows by writing $W_Q=\gamma_Q\left(\begin{smallmatrix}Q&r\\0&1\end{smallmatrix}\right)$. Strip the $l$-content from each *packet* separately, also at cusps outside $U$. This only rescales the level-one form. The packet product has rational, $l$-integral coefficients (translate and Galois invariance); in a cyclotomic valuation ring the product of the leading reduced monomials is nonzero, even if roots of unity coalesce. A first surviving index $j_Q$ contributes exactly $j_Q$, not $Q j_Q$. The product is primitive of weight $2\psi$, reduced order at least $Ck+T-C>B$, impossible by level-one Sturm. This proves the assertion, including any level prime. The same norm argument with a nonzero characteristic-zero expansion gives the rational rank test. ∎

**Corollaries.** Fix a rational normalized elliptic new target $f$ of conductor $N$, full Petersson complement, and optimal modular degree $m$. Infinity-integral forms have projected coefficients $a_1(e_f h)$ exactly $m^{-1}\mathbf Z$ by the squarefree congruence theorem. Thus the smallest positive row response is $m$ for the infinite infinity alphabet; every integer all-cusp row annihilating the complement has response divisible by $m$ by B01. The subgroup rectangle therefore has primitive response **exactly $m$**, also when translated. All bad indices are permitted. This concerns $a_1((g|W_Q)|T_n)$, not commutation of the operators or an equality of endomorphisms. In the full rectangle $b=\lfloor\psi/(6T)\rfloor$, total length $Tb\le B$. E.g. at 53130 the rectangle ends at **432**, not 27648. This is a *rectangular* length, not $n\le\kappa Q$: the width-one cusp would require $\kappa\ge432$. A translate by $W_N$ of a subgroup generated by primes dividing $D\mid N$ fits the weighted alphabet if $\lfloor\kappa N/D\rfloor\ge b_U$.

On the $U$-sign space of $f$, use the lattice integral at infinity and let $d_U$ be the least response selecting the target there. The same product proof works directly on that lattice, since every chosen expansion is the same up to sign. Restriction of the primitive full row, then lifting by $\sum_{w\in U}\epsilon(w)w$, gives

$$d_U\mid m\mid C d_U.\tag{1}$$

The second lift costs **one** Walsh sum, with no change in entrywise height. Restriction of arbitrary rows does not preserve height one-for-one. In particular at odd primes this sign restriction has *exactly* the right denominator. No assertion that $W$ preserves the infinity lattice is needed.

### B2. A completed bad Euler coordinate and a non-circular first-prime bound

Take $U=W$ and put $d=d_W$, $s=\dim V^\epsilon$. Each compatible primitive embedding $h$ of conductor $D\mid N$ supplies one normalized simultaneous sign line $h_\epsilon=\sum_{t\mid N/D}\epsilon(t)t h(tz)$, counted once. Different packets/embeddings are Petersson orthogonal by good Hecke operators. For $p\mid N$ define $x_p=a_p(h)$ if $p\nmid D$, $x_p=-\epsilon_p(p+1)$ otherwise. With $c_n=a_n(h_\epsilon)$ one has

$$\sum_{r\ge0}c_{p^r}X^r=\frac{1+\epsilon_p pX}{1-x_pX+pX^2},\qquad c_p=x_p+\epsilon_p p.$$

On a raised packet this is degeneracy; on a primitive one the numerator cancels exactly. At good primes use the usual numerator 1. Thus all coefficient vectors are products of monic integral one-prime polynomials in the $c_p$, and conversely their additive span is a ring under **pointwise** multiplication, by triangular change of basis and coprime multiplicativity. This does not assert $U_p$ preserves the slice. On it the matrix that implements $c_p$ is $(U_p+W_p U_p W_p)+\epsilon_p I$ at a level prime, as follows by adding the two swapped degeneracy matrices, or by the primitive scalar. This also works in the Betti realization, with conjugation by $W_p$ independent of the action convention.

For each competitor $i$, let $p_i$ be its first differing prime. B1 and the recurrence give $p_i\le b$. Form the product $\prod_i(X_{p_i}-c_{p_i}(i))$, one factor per embedding. Galois invariance and integrality give integer coefficients. Evaluation kills all competitors and takes a nonzero integer $q$ on the target; the ring assertion places this in the integral first-row span and B1 compresses it to $b$. Deligne and the local formula imply $|q|\le\prod_i 4p_i$ (at a good prime even $4\sqrt{p_i}$). Hence $d\mid q$, $m\mid Tq$. Neither a prior degree bound nor an unknown lifted height is used.

**Filtration gain.** If a packet agrees on primes $<y$, its row through $b$ is determined *linearly* by the entries indexed by numbers with no prime factor $<y$: strip the small-prime part using the common recurrences. The matching rows, including the target, are independent by sign Sturm. Thus $\#\{i:p_i\ge y\}\le\#\{2\le n\le b:P^-(n)\ge y\}$, where $P^-$ is least prime factor. Sorting gives

$$ m\le T\,4^{s-1}\prod_{n=2}^{b}P^-(n),\qquad \log m\ll \log T+b\log\log(3b).\tag{2}$$

For completeness the rough count is $O(b/\log y)$ for $2\le y\le b$. For large $y$ put $D_0=\lfloor\min(y/2,b^{1/6})\rfloor$, $G=\sum_{k\le D_0}\mu^2(k)/\varphi(k)\gg\log D_0$ (in the harmonic sum remove multiples of prime squares, losing at most $\sum_{j\ge2}j^{-2}<1$ times the sum). Take $z_k=\mu(k)/(\varphi(k)G)$, $\lambda_d=d\sum_{d\mid k\le D_0}\mu(k/d)z_k$ (sum over multiples). Then $\lambda_1=1$, $\sum|\lambda_d|\le D_0^2$. Sum $(\sum_{d\mid n}\lambda_d)^2$ over $n\le b$; it is one on rough numbers. The main term divided by $b$ is $\sum_k\varphi(k)z_k^2=1/G$ by expanding the gcd, error $\le D_0^4$ before dividing. Integrate the count against $dy/y$ and include $b\log2$. This proves (2). As $g\sim\psi/12$ it beats $(4B)^{g-1}$ on the logarithmic scale. It is **not** polynomial, does not beat the strongest general analytic modular-degree estimates, and gives no comparable height bound for the rewritten short row.

**A Petersson check on the filtration.** Use unnormalized $dx\,dy$ in weight two. For $X\le N$ the embedded strip $y>1/N$ gives, on the span of packets agreeing through $X$,

$$\sum_{i\ \mathrm{matching}}\frac1{\|h_i\|^2}\le\frac{4\pi}{\sum_{j\le X}|a_j(f)|^2 e^{-4\pi j/N}/j}.$$

Indeed apply Parseval on the strip to $\sum h_i/\|h_i\|^2$ and use orthogonality. This is a positive truncated trace estimate; the exact full coefficient Gram is the weight-two Poincaré/Petersson kernel of [BIG4 §8](../../wave-20/astra63_w20_audit_w20_big4_turn1_and_b01_divisibility.md#L154-L176). Each good $p\le\sqrt X$ and $p^2$ contribute together at least $e^{-4\pi}(t+(t-1)^2)\ge 3e^{-4\pi}/4$, $t=|a_p|^2/p$. The all-cusp upper estimate $\|h_i\|^2\ll T^2\psi\log^3(3N)$ follows from the untruncated strip cover at fixed height, Cauchy on at most $T$ degeneracies, and $\sum_{n\le x}\tau(n)^2\le\sum_{n\le x}\tau_4(n)\ll x\log^3(3x)$: a dilation $t$ contributes $\ll t\sum_j\tau(j)^2 e^{-c t j/Q}\ll Q\log^3(3N)$ per cusp. This gives a separate power tail in $X$ past the logarithmic losses, not a lower bound for an arbitrary individual nonzero integral pairing. The latter is $\delta_f=\|f\|^2/m$ by the rank-one quotient above. Equation (2) supplies a genuine, though weak, lower bound.

### B3. Betti planes and exact short selectors on actual levels

**What was measured.** For $J_0(N)\to E$ optimal, connected kernel gives surjection on integral homology by the exact period sequence. Hence $H^1(E,\mathbf Z)$ pulls back to the saturated rank-two plane in absolute cohomology, and the alternating cup on a basis has absolute cross entry $m$ by degree. Combining with B1 gives the true **normalized** minimum $1/m$. No floating approximation to a Petersson integral, and no selected isogenous curve's modular degree, defines these numbers.

[census.py](scripts/census.py) enumerated every represented isogeny class from GP elldata at squarefree $30\le N\le2534$ (952 nonempty levels, 3045 classes; not a new proof of database completeness). GP 2.15.4 `msfromell` supplies the rational plane; `mslattice` is applied to its span, not the relative coefficient axes. We check the expanded path relations and $T_2$ then `mspetersson`. The independent [verifier](scripts/verify.py) recomputes traces and signs by point counting, and for nine levels recomputes the degree without either lattice or cup routine. It corrects each oriented Farey edge by paths from a base cusp to representatives of its two endpoint classes, making a closed period $v_g$. The corrected edges span the period group (triangulate, telescope tree corrections; finite stabilizers have zero rational periods). For the cyclic triangle rotation $R:z\mapsto 1/(1-z)$ use

$$m=\frac{|\sum_g\det(v_g,v_{gR})|}{6\,\operatorname{covol}\langle v_g\rangle}.$$

Each triangle is counted three times and has half the parallelogram area; alternatively descend the formula from a torsion-free cover by degree. This checks the sign/relative-lattice normalization with the same GP eigenplane input. In 162 classes independently primitive **relative** axes had a different index from independently primitive absolute axes. The latter may themselves miss a factor two. Both shortcuts are unsafe.

**Results.** The smallest normalized pairing was $1/1447680$ at 2130n ($g=425$); the largest $m/N^2=5936/9245$ and largest $m/g^2=1068480/66049$ both occurred at 1290h ($g=257$). All represented $m<N^2$ but **35** exceeded $g^2$. The latter refutes a constant-one genus-square rule, not $N^{2+o(1)}$. The maximum at 2310 was 46080 (2310o). The models for 2534d and 2534e have the same signs and the same traces through prime 7, but cups 1400 and 49500. The latter is the anti-dyadic control: the minimal scaled model $[1,-8194,0,14336,0]$ from $7+181^2=32768$ has conductor 2534 and matches class e through 728. No log-linear fit is used.

**Sign certificates.** [sector.py](scripts/sector.py) independently uses sign projectors on plus symbols, removing Eisenstein by $T_l-(l+1)$ for one good $l$ (Deligne excludes cuspidal loss). On each slice the B2 matrices $A_n$ act on a test vector; rank equal to the slice dimension certifies it cyclic. In HNF coordinates the vectors $A_n v$ are the columns of an integer matrix $R$ with image $\mathbf Z^s$. The target projection $e_f v=h/d$ is found by the common eigenspace and the row of target coefficients with value one at $v$; $\gcd(d,h_1,\ldots,h_s)=1$. Thus $R u=h$ gives the primitive sign response. Matrix equality $\sum u_n A_n=d e_f$ is checked on the slice. This calculation takes **no cup values**. On 210 rational targets across 34 selected levels, $Td/m$ was 1, 2, 4 in 120, 84, 6 cases. All 22 at 2310 had $Td=m$. Seventy-three initial witnesses were ternary; in 66 of them **one cusp through the same index $b$** had total target mass $<m$, so ternary there is impossible. This is not equal label count. At 2310s, for example, the signed selector is $a_1-a_{12}+a_{14}+a_{18}+a_{23}$ on the slice, lifted across 32 cusps, giving $32\cdot6=192$; the entire one-cusp prefix has mass 56.

For the full rectangle and any nonzero integer selector of height $K$ and response $q$, restriction gives $R v=(q/d)h$ with $v_n=\sum_Q\epsilon_Q u_{Q,n}$, $|v_n|\le TK$. Hence every dual $y$ gives

$$K\ge\left\lceil\frac{m}{Td}\,\frac{|y^t h|}{\|y^tR\|_1}\right\rceil.\tag{3}$$

The dual and lift are integers in [boxes.json](boxes.json). Inequality (3) is a certificate, not an LP status. The second column below is the *dual value before* multiplying by $m/(Td)$. The response of each symmetric witness is $Td$; for the two independent mixed lifts it is $m$. Brackets are bounds, not exact minima.

| Class | sign dual | $b$ | symmetric minimum | unrestricted minimum |
|---|---:|---:|---:|---:|
|1290h|50295/38|33|1324|1324|
|2130n|7822216277/9210175|54|850|850|
|1938b|1922996/2387|45|806|806|
|2310o|2035/53|36|39|39|
|2534e|48873176366333/761427795849|91|65|[33,65]|
|930f|1573/3|24|525|[263,525]|
|1218h|9548/57|30|168|168|
|2310s|325/2312|36|1|1|
|210e|6|6|6|**3**|
|222e|439/5|9|**89**|**44**|
|2310g|5741/508|36|12|12|
|2310r|50647/4839|36|11|11|

For 222e the 8-by-9 $R$ has primitive kernel $(-3,0,0,0,1,1,2,1,1)^t$. At the primitive signed response an explicit lift has coordinates 1 and 7 equal to 89 and 87; height 88 would require an integer shift both $\ge1$ and $\le0$. Higher multiples cost at least $2(439/5)$. The [mixed witnesses](mixed.json) are checked against **all** Walsh sectors, including the old packets: take the Walsh sum of the coefficient vectors with each sign and multiply by the corresponding $R$. Only the desired sign survives. Thus the unrestricted box can remove both a dyadic payment and an integer rounding obstruction. Conversely even unrestricted height can be very large at this compressed boundary. No such conclusion is transferred to the widened weighted or sparse window.

### B4. A pointwise PET-to-trace-dual inequality, with a constructed section

Let $X/\mathbf Q$ be a fixed smooth projective geometrically integral curve, $z:X\to\mathbf P^1$ finite, $u$ a rational function, and $\omega,u\omega$ regular differentials, $\omega\ne0$. For a point $P$ over $L$ with $u(P)$ finite put

$$I_1=(\mathcal O_L+u(P)\mathcal O_L)^{-1}\mathfrak D_L^{-1},\qquad \|x\|_1=\max_\sigma |\sigma x|\max(1,|\sigma u(P)|).$$

Use $I_m=I_1^m$ and weight exponent $m$. Exclude finitely many rational input values (marked fibres and zeros/poles of the displayed coordinates and ratios); for a norm bound alone choose witnesses individually on those finitely many fibres, extending to larger fields by transitivity of the different.

**Branch-form construction.** Let $F(A,C)$ be an integral homogeneous squarefree form of degree $d$ covering all branch values of $z$. For $z(P)=A/C\in\mathbf Q$ reduced, $F(A,C)\ne0$, a fixed nonzero integer $K$ suffices to put

$$x=K\frac{F(A,C)}{C^2\operatorname{rad}|F(A,C)|}\frac{\omega}{dz}(P)\in I_1,\qquad \|x\|_1\ll\frac{\max(|A|,|C|)^{d-2}}{\operatorname{rad}|F(A,C)|}.\tag{4}$$

Indeed on the finite chart $g=F(z,1)\omega/dz$ and $ug$ are regular and vanish at every point over $F=0$: the simple factor pulls back with order $e$, whereas $dz$ vanishes to order $e-1$ in characteristic zero. On the reciprocal chart take $F(1,s)\omega/ds$, $s=1/z$. The identity $C^{d-2}g=-A^{d-2}F(1,s)\omega/ds$ glues the evaluation up to sign. On either chart each regular function is integral over the affine polynomial ring over $\mathbf Q$ by finiteness, and some fixed power divided by the corresponding branch polynomial is regular too. Clear the finitely many coefficients of monic equations by scaling the functions by an integer, enlarging the same $K$ so the scaled powers divided by the polynomial are integral too. Include powers to cover the constant homogeneous factors if necessary. Thus at every place, on the chart whose denominator is a unit, **both** numerator evaluations are integral, and at a contact prime both vanish modulo every prime above it. Subtracting $v_w(p)=e_w$ leaves at least $1-e_w\ge-v_w(\mathfrak D_L)$, also at wild primes. This is precisely membership; no distribution of the different between branches was assumed. Sup norms on the two compact inverse images of the unit disks prove the stated bound.

**Aspect-free version.** Choose a fixed rational postcomposition $t=\beta(z)$ branched as a map from $X$ only over $0,1,\infty$. Such a choice depends on the fixed map, not the point. For clarity, send the nonrational part of a finite Galois-stable branch set to zero by its monic root polynomial, adjoining the critical values at each step: the number of nonrational values strictly drops. With all finite values rational, scale to $[0,1]$; an interior $a/(a+b)$ is sent to 1 by a positive multiple of $x^a(1-x)^b$ normalized there, with both endpoints sent to 0. This reduces the number of marked values after adjoining endpoints; branch values of each such step are among $0,1,\infty$. Compose. In particular this is **not** a bounded-height Belyi construction for moving curves.

Apply (4) with $F=A C(C-A)$ and now $t(P)=A/C$. Put $R=\operatorname{rad}|A C(C-A)|$, $H=\max(|A|,|C|,|C-A|)$ and $L_0=1+\log(H/\min(|A|,|C|,|C-A|))$. Then

$$x=\frac{KC}{R}\frac{\omega}{d\log(t/(1-t))}(P),\qquad \|x\|_1\ll\frac{H}{R\,L_0}.\tag{5}$$

The extra factor is real: at the nearest mark on the pertinent unit chart the ratios for both differentials vanish with positive order. In a local coordinate over a mark of index $e$ this gives $O(\mathrm{distance}^{1/e})$ uniformly on finitely many neighborhoods. Off them use compactness. On the two unit charts the minimum mark distance is comparable to the smallest absolute term divided by $H$ when this is small. This power saving absorbs $L_0$ entirely.

**The designated Frey target.** Sort the three absolute terms as a positive primitive triple $a+b=c=H$, choosing $b$ odd. If $v_2(abc)<5$, replace it by

$$4ac+b^2=(a+c)^2,\qquad R'=R\operatorname{rad}(a+c).\tag{6}$$

Here $a+c$ is odd and coprime to $abc$. This increases the dyadic order by exactly two; after at most two steps the even term has order at least five. At each step the height-to-radical ratio does not decrease, while $L'_0\le 2L_0+\log4$ since $c\le a+c\le2c$. Let $c_*,R_*,L_*$ denote the final values. Its semistable full-two-torsion Frey model has conductor $N_*=R_*$ (order the signed roots for the minimal shift at two), and let $f_*$ denote its rational newform. The period-area calculation is

$$4\pi^2\delta_{f_*}=\operatorname{area}(\mathbf C/\Lambda_{E_{\rm opt}})\asymp L_*/c_*.$$

Indeed integrate the pulled-back minimal differential $\pm2\pi i f_* dz$ using the Manin unit and degree. The Frey model's two period lengths are proportional to the reciprocals of the AGMs of $\sqrt{c_*}$ with the square roots of the two summands. Equivalently the complete integral after scaling is comparable to $\int_0^1 (v^2+t)^{-1/2}dv$ plus a bounded term for relative gap $t$; only the smaller gap can be small. Passage to the optimal curve changes area by bounded factors by the bounded cyclic rational isogeny and integral differential multipliers in the cited period comparison. No height-conductor bound occurs here. Consequently

$$\boxed{\displaystyle 0\ne x\in I_1,\quad \|x\|_1\ll_{X,t,\omega,u}\frac{1}{N_*\delta_{f_*}}=\frac{m_{f_*}}{N_*\|f_*\|^2}\le\frac{2^{\omega(N_*)}\,d_W(f_*)}{N_*\|f_*\|^2}.}\tag{7}$$

In particular $x^m\in I_m$ at the same per-power cost. This connects two *different computed objects*: an integral differential on the fixed cover and the projected integral lattice at a prescribed, generally different, modular level. It does not manufacture the needed lower bound on $\delta$.

**All fixed tower depths.** For $\phi(u)=(1-u)^2/(2(1+u^2))$, start at rational $z=z_0$, take $\phi(u_i)=z_{i-1}$, $z_i=1-u_i^4$ for $1\le i\le n$, $T_0^4=z_n$. Normalize this fixed tower. It is geometrically integral: at $z_0=0$, the successive quadratics ramify fully at $u_i=1$ and $z_i$ remains a uniformizer; finally the quartic ramifies fully. Pull back $\omega=du_n/T_0^3$, $u=u_n$ from the smooth plane quartic (the two regular forms can also be checked on its affine and infinity charts). Apart from finitely many specializations normalization does not change the point field. Thus (7) applies in the specified coordinate field, not just in a Galois closure. Since $\log H\ll_n 1+h(z)$, $N_*\ll H^4$ and $h(u_n)=2^{n-2}h(z)+O_n(1)$ by the two fixed rational degrees, Frey PET-REP implies the absolute inequality for **every fixed depth, already at power one**, and hence at $m_n=2^{n+1}$. In reverse, the known lower recursion [fixed-curve (1)](../../wave-20/astra63_w20_fixed_curve_e1_f4_d8_crucible.md#L95-L115) and product formula give qualitative rational abc from the all-depth absolute estimates with arbitrarily small slack. This last equivalence earns no Gate C credit. The new pointwise bound (7), including the chosen direction, does not require abc in either direction.

### B5. Depth two: the eighth power lands on the **rational** Θ-line

For $a+b=c$, $b$ odd, use $H=a+c$, $R=\operatorname{rad}(abc)$, $R'=R\operatorname{rad} H$, $z=-a/b$, $u=(b+2\sqrt{-ac})/H$, $y=1-u^4=\phi(v)$, $T_0^4=1-v^4$. Put

$$D=\frac{2T_0}{1+v^2}u^{-2}=\frac{T_0}{v}(1-2y)u^{-2},\qquad D^8=\Theta.$$

The identities $(dv/T_0^3)/dy=-(2T_0/(1+v^2))/(8y(1-y))$ and $dy=-4u^3du$ give

$$\frac{dv/T_0^3}{dz}=-D\frac{1-2z}{16z(1-z)}.$$

The only possible branch values of $z$ are $0,1,\infty,1/2$: $\phi$ branches at 0 and 1; at the second quadratic $1-y=u^4$ adds no odd ramification index to the function-field cover, and the final quartic can also see poles of $y$ over $u=\infty$. More explicitly, $1-v^4$ vanishes at $v=\pm1,\pm i$ over $y=0,1,\infty$, and poles at $v=\infty$ have order four. Hence $t=4z(1-z)=-4ac/b^2$ works. Formula (5) with $K=16$ gives up to sign **$x=D H^2/R'$**, so $x^8\in\Theta\mathbf Q\cap I_8$ without any ideal-class search.

**Direct verification and sharpening.** Normalize local orders by $v(p)=1$ and write $k$ for the rational contact order. At odd primes the following are the orders of $H^2D$ after subtracting the denominator cost $\max(0,-v(v))$ of the coordinate (here the second $v$ means the field element):

| Contact | corrected order | ramification index on the branch |
|---|---:|---:|
| $p\mid ac$ | $k/16$ | $16/(16,k)$ |
| $p\mid b$ | $k/8$ | $8/(8,k)$ |
| $p\mid H$, $u$ zero | $k/2$ | $2/(2,k)$ |
| $p\mid H$, $u$ pole | $k$ | 1 |
| all others | 0 | 1 |

Indeed $y=-8b\sqrt{-ac}\,u^2/H^2$; at a zero of $y$ the order of $T_0$ is one eighth of that of $y$ by the simple quadratic branch and quartic. At $H$ the split orders of $u$ are $\pm k$. On the zero side $1-y$ has order $4k$, giving $v(T_0)=k/2$; on the other side $1-2y$ has order $-4k$, $v$ is a unit, $T_0$ has order $k$. At zeros of $1-2y$ the two $v$-orders are opposite, and the pole of $T_0$ on the negative branch gives exactly the denominator cost in $D$. Tame indices follow by extracting the indicated roots after unramified extension. At 2, $u,v,1-2y$ are units; $1+v^2=2v/(1-2y)$ and $(1-v^2)^2=4y(1-y)(1+v^2)^2$ give $v_2(T_0)=9/8+v_2(ac)/16$. Thus division by $R'$ works even there.

In fact define

$$ W_0=2^{\lfloor v_2(ac)/16\rfloor}\prod_{p\mid ac b H,\ p>2}p^{\lceil k_p/d_p\rceil-1},\quad d_p=16,8,2\ \text{on }ac,b,H\text{ respectively}.$$

Then $x/W_0\in I_1$. The allowed odd denominator exponent on $H^2D$ is exactly $\lfloor k/d_p+1-(k,d_p)/d_p\rfloor=\lceil k/d_p\rceil$, taking the restrictive branch at $H$. At 2 the normalized different is bounded since $[L:\mathbf Q]\le16$. Thus this is within a constant factor of optimal on $D\mathbf Q$ at power **one**, not claimed optimal in the full lattice. At every archimedean embedding

$$ |D|\max(1,|v|)=8^{1/4}|1-2y|^{1/2}|y|^{1/8}\max(|v|^{1/2},|v|^{-1/2}),$$

where $1\le|1-2y|\le3$, $\max(|v|,1/|v|)\le1+\sqrt2$, and $|y|=4\sqrt{r(1-r)}$ for $r=b^2/H^2$. Hence $\|x/W_0\|_1\asymp H^2|y|^{1/8}/(W_0R')\ll1/(W_0 N_*\delta_{f_*})$ by (6)–(7), starting on the square-transformed triple. This inequality is unconditional with an absolute implied constant.

**An independent check of the direction of the savings.** Write $H=Q^2 s$ with $s$ squarefree, $T_1=H/(Q\operatorname{rad}H)\ge1$, $\mathfrak S_+=\prod_{p\mid s}\mathfrak p_+$ and $\mathfrak A=\prod_{p^k\parallel H}\mathfrak p_+^{8\lfloor k/2\rfloor}$. Since the numerator $b+2\sqrt{-ac}$ has divisor $\prod\mathfrak p_+^{2k}$,

$$\mathfrak A\mathfrak S_+^4=(b+2\sqrt{-ac})^2\mathcal O_F,\qquad \mu=\mu([\mathfrak A]^{-1})\le\min(Q^8,s^4).$$

In particular $\mu=1$ if $H$ is square. With $J$ the sum of $(16,k)\log p$ on odd $ac$ and $2(8,k)\log p$ on odd $b$, substituting the previously derived line/different ledger gives

$$\tfrac18\log\lambda_8^{\rm line}=\log(H^2/R')-\frac{4\log H-J}{16}-\log T_1-\frac1{16}\log(Q^8/\mu)+O(1).$$

All three subtractions are nonnegative: $e^J\le acb^2\le H^4$. This pays the absolute norm against a *different modular target*, not by pretending the surplus enters with a negative sign in the original product formula. [Finite checks](replay.txt) include 2040 triples through $c=100$, the two matched controls, anti-dyadic and wild inputs. E.g. the anti-dyadic transformed height and radical are $1074200625$ and $16610370$. Its original conductor is not the new radical. The wild input is not treated as semistable before boosting.

### B6. A 5/3-calibrated directional test for the genuine 41959 pair

Use the determinant-one, order-three-inertia lift, not the conductor-$P$ cubic twist. Write $L_i$ for the **finite** functions of its faithful doublets, $G=\Lambda(c+d)$, $U_i=\Lambda(i+c+d)$ for the entire induced completions, $c=\mathrm{Sym}^3 i$, $d=\mathrm{Sym}^5 i$. Thus $U_i/G=\gamma_i L_i$ with the true gamma/conductor factor. Use the countable, externally prescribed set

$$\Xi=\left\{\frac{w}{|w|}: w=\frac{\rho-2}{\rho+1},\ G(\rho)=0,\ \tfrac12\le\Re\rho<1\right\}.$$

No numerator vanishing tests enter the set; $1\notin\Xi$. For $|\xi|=1$, $\xi\ne1$, put

$$w_3=\frac{4\xi z}{5-z},\quad s_\xi=2+\frac{3w_3}{1-w_3}=2+\frac{12\xi z}{5-(1+4\xi)z},\quad w_4=\frac{3\xi z}{5-(1+\xi)z}.$$

With $K_j(x)=[z^j]\exp(xz/(1-z))$, define the finite observable

$$B_n^i(\xi)=\sum_{m\le32^n}\frac{d_m^i}{m^2}\,P_{n,\xi}(\log m),\quad P_{n,\xi}(x)=[z^n]\exp(-(s_\xi(z)-2)x).$$

**Directional theorem.** For either channel, entirety is equivalent to $\liminf_n|B_n^i(\xi)|=0$ **separately for every fixed** $\xi\in\Xi$. One may use any prescribed unbounded subsequence, or a different one on each ray. No uniformity over the angles is required. The same test on the two integral linear combinations $d+d'$ and $(d-d')/\sqrt5$ works if the two measurements tend to zero together on the chosen subsequence for each ray.

**Proof.** On $|z|=1/6$, $|w_3|\le4/29$, $\Re s_\xi\ge18/11$. Absolute summability at $47/44$ gives uniform error $O((6\cdot32^{-25/44})^n)$ between the observable and $[z^n]L_i(s_\xi(z))$; $6^{44}<2^{125}$. The closed disk maps to a compact subset of the closed half-plane $\Re s\ge1/2$, tangent only at $z=1$. Entirety gives exponential decay for each fixed ray by extension past the disk. Conversely a pole implies one with real part $\ge1/2$ by the genuine self-dual functional equation. In $w=(s-2)/(s+1)$ coordinates take a pole of smallest modulus $r\le1$ in this half-plane. If none is interior choose any on the boundary. The pole is among the zeros used in $\Xi$. Choose its direction $\xi$. For every competing pole in the closed disk the preimage satisfies

$$|z|=|5w/(4\xi+w)|\ge 5|w|/(4+|w|)\ge 5r/(4+r),$$

with equality only for the chosen location. The inverse is regular at that point. No pole on the left enters the disk. Local meromorphy on a neighborhood of this compact image gives a strict next-radius gap for this **fixed** pole. Removing its principal part leaves exponentially smaller Taylor coefficients than a nonzero polynomial of degree order-minus-one times $((4+r)/(5r))^n$. This forbids the stated liminf, including at a simple boundary pole. The same proof on a vector uses a nonzero leading component. ∎

**Why this is not the old fixed filter.** Expanding successively in $w_3,w_4$ gives two exact formulas:

$$P_{n,\xi}(x)=\sum_{j=1}^n \binom{n-1}{j-1}\frac{(4\xi)^j}{5^n}K_j(-3x)=\sum_{j=1}^n\binom{n-1}{j-1}\frac{(3\xi)^j(1+\xi)^{n-j}}{5^n}K_j(-4x).$$

At $\xi=-1$ this is exactly $(-3/5)^n K_n(-4x)$, with the **same** diagonal saddle $x=16n/15$. At other angles we combine up to $n$ rows, not a bounded-degree polynomial. A test at $-1$ alone misses other boundary poles. The deterministic residual is now cancellation to $o(1)$ along a subsequence at each fixed ray, rather than asking for a fixed filter to undo a $5/3$ root on the entire disk. It is not proved easier for the actual field.

**Causal Hecke-jet version.** At $z=0$ the constant of $A=G(s_\xi)\gamma_i(s_\xi)$ is nonzero. The corresponding infinite-sum coefficient is exactly the last entry of $T_{n+1}(A)^{-1}J_n(U_i(s_\xi))$ (lower triangular convolution and ordinary Taylor jet). This is the *directed quotient*, not a two-column minimum detecting excess zeros. In fact for fixed $\epsilon>0$ it needs only Hecke coefficients through $n^{6+\epsilon}$ up to $\exp(-\epsilon n\log n+O(n))$ error. To see this, use a sufficiently small common $z$ circle about 0 where $s_\xi$ stays in absolute convergence, $A$ bounded away from zero uniformly. For a degree $d\le12$ entire completion use the right vertical integral of $\Lambda(w)/(w-s)$ at $\Re w=n+3$ plus the reflected dual integral at $1-s$ with root number, both divided by $2\pi i$. This follows by the entire Hecke functional equation and vertical decay. The integrated gamma/conductor cost is $\exp((d/2)n\log n+O(n))$: for each real gamma rotate the defining ray by a fixed angle according to the imaginary sign, giving exponential vertical decay for a factor $\exp(O(n))$ and its positive-real gamma value. Absolute convergence at 2 bounds the omitted Dirichlet tail by $O((n^{6+\epsilon})^{-n-1})$. Division on that small circle and Cauchy extraction cost at most another fixed exponential. This is a coefficient-horizon statement, **not** a bit-complexity estimate, nor a reconstruction from a patched raw prefix.

**Booker calibration.** If there are no interior poles in $w$ but some boundary poles, point at a pole $\rho$ with $\xi=w(\rho)$. Write $u=1-z$, $s_\xi-\rho=-A_0u/(1+B_0u)$, $A_0=15\xi/(4(1-\xi)^2)$, $B_0=(1+4\xi)/(4(1-\xi))$. If $b_j$ are the coefficients of $u^{-j}$ in the pointed raw function, its observed main polynomial is $\sum_j b_j\binom{n+j-1}{j-1}$. Inverting the change using $u^{-1}=-A_0/(s-\rho)-B_0$ gives for $L=\max(4,\log X)$, $X=1+|\Im\rho|$,

$$J_\rho\le \frac1L\sum_j |b_j|\left[(|B_0|+L|A_0|)^j-|B_0|^j\right].$$

By [BIG5 §2.5](../../wave-20/astra63_w20_audit_w20_big5_turn1_and_theorems.md#L75-L82) the right side multiplied by $X^{3/2+\eta}$ has infinite limsup on **either** high tail for every $\eta>0$. If all high poles are simple, $|A_0|=5((\Im\rho)^2+9/4)/12$ gives the $X^{7/2+\eta}|b_1|$ version. No simple-pole assumption is used otherwise. Once interior regularity is known, testing only the high tail of one sign therefore suffices. No threshold for resolving the residues numerically follows.

### B7. Rigorous reversal of the random-phase obstruction

**Theorem.** For either true spin coefficient channel, multiply by a completely multiplicative phase whose prime values are independent uniform circle variables or independent uniform fourth roots of unity. Uniformly in $|\xi|=1$,

$$\mathbf E |B_n^i(\xi)|^2\ll n^{-1/2}.$$

Thus almost surely the two channels decay along $n=2^j$ at **all** angles of the prescribed countable set, simultaneously as a countable conjunction, not uniformly. This includes $-1$ if added to the set. This is a contrast to the [earlier random fixed-filter obstruction](../../wave-20/astra63_w20_laguerre_booker_excess_and_ideal_class.md#L48-L94), not a contradiction to it.

**Proof.** The nonnegative multiplicative function $g(m)=|d_m|^2$ has summatory function $O(X)$. Here is a short input check. On the real axis $1<s\le2$, its Dirichlet series is $O((s-1)^{-1})$: the linear local coefficient agrees off the fixed ramified set with that of $L(s,i\otimes\bar i)$, all higher log terms are uniformly absolutely summable by the divisor bound after excluding finitely many primes, and Brauer/Hecke theory gives pole order one at 1 by irreducibility. The finite discarded factors are bounded there. Hence $\sum_{m\le X}g(m)/m\ll\log(3X)$. Also $\sum_{p^k\le Y}k\log p\,g(p^k)\ll Y$ by the elementary Chebyshev bound and $g(p^k)\le(k+1)^2$. Expand $\log m$ by exact prime powers and drop coprimality after multiplicativity to get $\sum_{m\le X}g(m)\log m\ll X\log(3X)$. Splitting at $\sqrt X$ proves the assertion. No Artin holomorphy away from 1 is used.

Write $P(u)=P_{n,\xi}(u/3)$ and $F(u)=e^{-u/2}P(u)$. The first dilation formula has weights $w_j$ with $\sum |w_j|^2=O(n^{-1/2})$ by the maximum binomial mass. With ordinary Laguerre polynomials,

$$K_j(-u)=L_j(u)-L_{j-1}(u),\qquad \frac{d}{du}K_j(-u)=-L_{j-1}(u).$$

Their $e^{-u}du$ orthonormality gives $\|F\|_2^2+\|F'\|_2^2\ll\sum|w_j|^2$. This is a Sobolev version of the cusp-Laguerre idea, **not** an assumption that the unproved Maass cusp has a finite Plancherel norm. Any positive measure with bounded mass on each unit interval integrates $|F|^2$ with at most a constant times this bound, by the unit-interval fundamental theorem of calculus and Cauchy–Schwarz. The discrete measure $\sum g(m)m^{-1}\delta_{3\log m}$ has this property by the summatory estimate. Because $m^{-2}P_{n,\xi}(\log m)=m^{-1/2}F(3\log m)$ this proves the circle case and the unrandomized **diagonal** estimate.

For fourth roots the surviving pairs have identical fourth-power-free part. Write $m=a b^4$ with $a$ fourth-power-free. Cauchy with $\sum b^{-2}$ bounds the variance by a constant times

$$\sum_b b^{-2}\sum_{a}\frac{|d_{ab^4}|^2}{a}|F(3\log(ab^4))|^2,$$

where we can enlarge the nonnegative sum past the cutoff. Split $a=a_0a_1$ with $a_1\mid\operatorname{rad}(b)^3$, $(a_0,b)=1$. Then $|d_{ab^4}|\le |d_{a_0}|\tau(b^4\operatorname{rad}(b)^3)$. The shifted measure in $a_0$ has the same uniform interval bound. The remaining divisor factors, including $\sum_{a_1}1/a_1$, cost $O_\epsilon(b^\epsilon)$, hence the outer series converges. Sum expectations on the dyadic subsequence and take a countable intersection. ∎

**Concrete residual after subtracting the diagonal.** Put $k_m=m^{-2}P_{n,\xi}(\log m)$ and $D_m=(d_m+d'_m,(d_m-d'_m)/\sqrt5)$. Decompose $m=p^e h$ by its largest prime, $P^+(h)<p$, and form $D_m=D_{p^e}\star D_h$ with $(A,B)\star(C,D)=((AC+5BD)/2,(AD+BC)/2)$. The diagonal is already $O(n^{-1/2})$. It suffices that for each fixed prescribed direction

$$\liminf_{n\to\infty}2\Re\sum_{1\le m<l\le 32^n}\langle D_m,D_l\rangle k_m\overline{k_l}\le0.\tag{8}$$

The Gram lower bound forces that liminf to be nonnegative. This includes same-prime different-cofactor pairs. It is a signed arithmetic question, not a claim about typical phases or a consequence of a scalar symbol lower bound.

**Actual measurements.** [tangent.py](scripts/tangent.py) uses the earlier degree-24 certificate as a field input, recovering the order from maximal-order residue degrees at index primes and factor degrees otherwise. For order 5/10, the sign of $-\operatorname{Norm}((x^p-x)(x^{p^2}-x))$ in the quintic algebra relative to 41959 fixes orientation (at 2 use the supplied mod-4 orientation). No cubic twist: the factor at 41959 is 1. The 82025 primes through $2^{20}$ and every integer coefficient were used. A 160-bit integer scale encloses logs by a grid and $2\operatorname{atanh}$; each rational series tail is checked below one final unit and floors charged per term. Bounds on log powers and signed first moments / squared diagonal moments are outward. The verifier reconstructs the polynomial both ways and propagates the stored moment intervals, not a floating SVD.

Values below are **lower endpoints in units of $10^{-9}$**, upper endpoints one unit larger. Both integral channels are summed at $\xi=-1$. For $n\le4$ use the stated finite horizon $32^n$. At 12 the entire computation is a **partial diagnostic**, not a certified approximation to the infinite ray or the $32^{12}$ cutoff.

| $n$ and domain | signed energy | diagonal | cross |
|---|---:|---:|---:|
|1 full|411862891|955525287|−543662396|
|2 full|60279635|996752781|−936473146|
|3 full|116450147|971631908|−855181761|
|4 full|949682984|872141546|77541438|
|4 largest prime in [72,142]|278834427|53442615|225391811|
|12 through $2^{20}$|432294505|421484286|10810219|
|12 largest prime in [362218,724434]|67287|5932738|−5865452|
|12 only primes in that interval|408|4523341|−4522933|

These are $(e^{16n/15},2e^{16n/15}]$ windows. The apparent prime-only cancellation at 12 is much weaker after cofactors, and the whole measured prefix has **positive** cross term. The other two directions $i,(3+4i)/5$ are in [tangent.json](tangent.json). None was chosen using a known surviving pole.

### B8. Replay and exact evidence boundary

Run in this directory with Python, SymPy, PARI/GP with elldata; the two search programs also use NumPy/SciPy. All campaign executions of mathematical code took place on the assigned remote worker. The standalone verifier needs only the five JSON receipts, Python/SymPy and GP with elldata:

```sh
python -B scripts/verify.py --selftest
```

[Replay transcript](replay.txt): PASS, 26 mutations rejected. To regenerate in a fresh directory copy the scripts, then run `census.py`, `sector.py`, `box.py`, `mixed.py`, `tangent.py` in that order with Python `-B`. The generators retain per-level or per-moment resumption shards. Exact integer checks, not optimizer status, certify box claims. A different optimizer can give another valid witness. The frozen compact outputs are [cups](cups.json), [sectors](sectors.json), [boxes](boxes.json), [mixed](mixed.json), [tangent](tangent.json); full hashes in the transcript. The generator scripts use the same GP installation for modular-symbol input, not two independent modularity databases. The standalone verifier checks all 3045 trace/sign records, nine triangle areas, 210 integral HNFs, all stored response and bound certificates, 1536 local floors, 2040 small boosts, derivative and Laurent identities, and finite moment propagation. It does **not** rebuild every eigenplane or the million-integer moments; the generation programs do that. No finite test proves a universal statement.

## List A — residual obligations and hostile audit

1. **R-SIGN (highest priority).** For the designated semistable Frey family, bound the target-axis denominator $d_W$ in the completed sign coefficient order by $N^{2+o(1)}$ **without** using a bound for $m$. By (1) this is an equivalent order-scale problem, not an independent estimate. A genuinely sufficient stronger attack is to construct a nonzero integer selector on the slice with $N^{5/4+o(1)}$ entries through $N^{3/2}$, entrywise height $N^{o(1)}$. Its Walsh lift has subpower overhead; on the target Deligne bounds its response by $N^{2+o(1)}$. This is an unrestricted rectangular/sparse proposal, **not** a claim that the low-width labels fit the weighted cone or that one-cusp sparse rounding follows. The measured compressed prefix has severe mass losses; exploit its integral residual correction, not its raw height.
2. **R-SECTION.** Bound $(N_*\delta_{f_*})^{-1}$ with the actual vanishing credit along fixed rational images. For depth two it is enough to prove $(W_0 N_*\delta_{f_*})^{-1}\ll_\epsilon c^\epsilon$ on the square-transformed family. At arbitrary depths the elementary witnesses (4)–(7) exist, but the global upper estimate is missing. A varying-depth effective bound on all constants is also missing. In particular no printed tower intercept follows.
3. **R-RAY.** Prove (8) on the arithmetic doublets by an actual signed estimate, for each fixed angle of the external Hecke denominator. Even a different subsequence at each angle suffices. This would give the concrete 41959 pair and, via the cited Booker and functoriality chain, the corresponding ordinary constituents and subfield corrections. Not universal Artin, Dedekind or ERH.

**Hostile controls and rejected transfers.**

* **Exact T1 tilt.** The norm theorem is about the whole lattice and survives the tilt. The character annihilator and cup identification require the *actual* eigenspace. At 37 the two $T_2$ eigenvalues are $-2,0$; with $\gamma_1=b,\gamma_2=(a-b)/2$, the tilted vector $b-H\gamma_2$ has both eigencomponents for positive $H$ and is not $T_2$-stable. The genuine denominator 2 is not the artificial $H=2^{20}$. No abstract kernel or covering bound is used to infer it. The theta and ray results have no tilted complement as an input.
* **S1b.** There is no local inequality “pole implies different”. The two points can move the height from an unramified finite prime to infinity in the same field. Formula (4) uses the whole rational product $F(A,C)$; e.g. the fourth-root family with coordinate $n$ or $1/n$ has reduced branch product supported on $n^4-1$ in both orientations. At the height-carrying prime it demands no local different. The sign and ray arguments make no claim about pointwise heights over that field.
* **S-4 Frobenius.** The differential construction requires separability; after a Frobenius postcomposition $dt=0$. Even on a separable fixed curve, replacing the input by a $p$-power multiplies its height without paying new radical. There is no transfer of the mixed-characteristic Frey-area conclusion. The modular argument reduces lattices mod primes but does not identify a function-field PET or an archimedean jet theory there.
* **Virtual doublets and Euler patches.** Genuine irreducibility is used for the diagonal mean, and reflection for the left half-plane. A meromorphic virtual doublet with a pole on the right or line fails the directed test aimed at its own denominator; no automatic pole count or Booker consequence for virtual characters is assumed. A virtual degree-two character of norm four does not inherit the norm-one argument at 1. The [prefix-patched ratio](../../wave-20/astra63_w20_audit_w20_big5_turn1_and_theorems.md#L126-L136) can have only left-side interior poles: it can pass the right-ray test and still be polar, precisely because it lacks the required reflection. Random models may pass despite a natural boundary. Neither a finite prefix nor the Sobolev diagonal certifies meromorphy, symmetry or automorphy. Conversely no genuine modular curve/Betti lattice has been constructed for these decoys.
* **Circularity and scope.** B01, the squarefree congruence theorem and the Manin constant are structural inputs, not an upper bound for the degree. PET on the Frey family is already of abc strength by the period formula; substituting it in (7) is explicitly conditional. The discovery is the evaluated section and its directional savings, not a proof of that hypothesis. There is no deduction of Weil positivity from an $L^2$ frame, no control of zeros off the line from the absence of poles, no general BMY metric bound and no uniform result for moving Belyi maps. No implication to the other independent archive clusters is asserted.

**Archive scope.** [AbcInequalityRationals:15–49](../../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L49) has a prescribed intercept, not just qualitative abc. [ArtinHolomorphy:27–60](../../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L60), [DedekindConjecture:10–13](../../../statements_only/statements_only/DedekindConjecture.lean#L10-L13) and [ExtendedRiemannHypothesis:8–12](../../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L12) have broader binders or different targets. [BogomolovMiyaokaYau:242–327](../../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L242-L327) is not an assertion about this evaluated ideal. Gate C stays **0/6** (ABC, AXD, ERH, ARTIN, DED, GEOM).

## Completion record

Seal convention: for the report and inbox entries only, hash the complete UTF-8 file with the two 64-hex report/inbox values below replaced by 64 zeros. This removes self-reference. Verifier and handback hashes are ordinary SHA-256.

```yaml
completion_record:
  proved: "Squarefree integral subgroup Sturm compression at floor((B-T+C)/C), d|m|Cd and rough-prime response bound; pointwise Frey Petersson upper control of a constructed I1 section on every fixed tower; fixed-ray 41959 pole criterion and random-phase second moment O(n^(-1/2))."
  open_assumptions: "Subpower-height wide selectors and PET-REP, the global point-height-independent bound with effective depth constants, and genuine arithmetic ray cancellation remain open."
  refuted: "Constant-one genus-square cap (35 classes); symmetric Walsh lifting always preserves minimum height (222e: 89 versus 44); transport of the fixed-filter random obstruction to these pointed tests."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — pointwise transfer between distinct modular and geometric objects, and a different signed regime for the analytic benchmark."
  audit_needed: "Review B1 residual eigenvectors, B2 bad Euler coordinates, B3 dual certificates, B4–5 integral specialization and aspect, B6–7 angular localization and fourth-power coupling."
  next_attack: "Construct sparse affine corrections on nested sign subgroups, testing the dyadic Walsh compatibility defect first on 222e."
  deliverables_sha256:
    report: "attacks/persistent/astra63_phase2_unified_lab/FINAL_REPORT.md fbc5026cd8ce90cbc28d3706fb86de2800a785041063bcced83d85d7c37bf54b"
    verifier: "attacks/persistent/astra63_phase2_unified_lab/scripts/verify.py dd3cde7961d384c6bd7980744c19676a92be37767cd90d612928635ed96fbf33"
    inbox: "wiki/inbox/20261212-172952_astra63-phase2-lab_round1_ce71.md 6165c8fd3ef8a66f0dff4893e72fc20ceb66983ba8b4cd813cec7f2b39172e10"
```
